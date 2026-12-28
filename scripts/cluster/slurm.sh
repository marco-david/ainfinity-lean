#!/bin/bash
# The jobs of a manifest of klrw_cluster.py as array jobs of Slurm: a template, not tested on a
# cluster.  From the root of the repository, on a node that may submit jobs:
#
#     python3 scripts/cluster/klrw_cluster.py run setup --work DIR   # on a node with network
#     scripts/cluster/slurm.sh DIR [FIRST_WAVE [LAST_WAVE]]
#
# Each wave becomes one array (or several, if it has more jobs than an array may have), which
# starts when the wave before has succeeded.  To go on after a failure, run it again: jobs that
# are done end at once.  The assumptions are in scripts/cluster/README.md.
#
# TO EDIT for the cluster: the options for every job, the largest array, the number of tasks of an
# array that run at once, and the factors for the estimates of memory and time.
options=(--partition=CHANGE_ME --account=CHANGE_ME)
max_array=1000
max_running=100
memory_factor=2
time_factor=4
least_minutes=30

set -euo pipefail

if [ -n "${SLURM_ARRAY_TASK_ID:-}" ]; then
  # a task of an array: KLRW_WORK, KLRW_WAVE and KLRW_FIRST come from the submission below
  export LEAN_NUM_THREADS="${SLURM_CPUS_PER_TASK:-1}"
  exec python3 scripts/cluster/klrw_cluster.py run --work "$KLRW_WORK" --wave "$KLRW_WAVE" \
    --index "$((KLRW_FIRST + SLURM_ARRAY_TASK_ID))"
fi

work="$(realpath "${1:?the folder of the run is needed}")"
first_wave="${2:-1}"
last_wave="${3:-1000000}"
mkdir -p "$work/slurm"
before=""
while read -r wave count threads memory seconds; do
  if [ "$wave" -lt "$first_wave" ] || [ "$wave" -gt "$last_wave" ]; then
    continue
  fi
  minutes=$((seconds * time_factor / 60 + least_minutes))
  ids=""
  for ((first = 0; first < count; first += max_array)); do
    last=$((count - first < max_array ? count - first - 1 : max_array - 1))
    id="$(sbatch --parsable "${options[@]}" ${before:+--dependency=afterok:$before} \
      --kill-on-invalid-dep=yes --job-name="klrw-$wave" --array="0-$last%$max_running" \
      --cpus-per-task="$threads" --mem="$((memory * memory_factor))M" --time="$minutes" \
      --output="$work/slurm/%A_%a.out" \
      --export="ALL,KLRW_WORK=$work,KLRW_WAVE=$wave,KLRW_FIRST=$first" \
      scripts/cluster/slurm.sh </dev/null)"
    ids="$ids:${id%%;*}"
  done
  before="${ids#:}"
  echo "wave $wave: $count jobs, $before"
done < <(python3 scripts/cluster/klrw_cluster.py waves --work "$work")
