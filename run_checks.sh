#!/usr/bin/env bash
# 検証プログラムを並列に実行し、一つでも失敗すれば終了コード 1 を返す。
#   bash run_checks.sh         全部（4 コアで 5 分ほど）
#   JOBS=2 bash run_checks.sh  同時に動かす数を変える
set -u
cd "$(dirname "$0")"
export PYTHONPATH=. OMP_NUM_THREADS=1 OPENBLAS_NUM_THREADS=1 PYTHONDONTWRITEBYTECODE=1
JOBS="${JOBS:-$(getconf _NPROCESSORS_ONLN 2>/dev/null || echo 2)}"
logs="$(mktemp -d)"; export logs
run_one() {
  local name="${1%% *}" t0 t1; t0=$(date +%s)
  if env THIRD_SPEC=0231:1/2 python3 "tools/numerics/$name.py" >"$logs/$name.log" 2>&1; then
    t1=$(date +%s); echo "PASS  $name  ($((t1 - t0)) 秒)"
  else
    echo "FAIL  $name  (ログ: $logs/$name.log)"; touch "$logs/failed"
  fi
}
export -f run_one
xargs -P "$JOBS" -I{} bash -c 'run_one {}' <<LIST
sigma_E1_2cut
verify_column_criterion
sigma_E1_2cut_delta_summary
sigma_fixed_young_family
sigma_E1_2cut_B1_reduce
verify_sigma_compact_counterexample
verify_errata
verify_cutwise_ppt
sigma_E1_torus
verify_consistency
verify_partial_transpose_algebra
sigma_compact_pt_blocks
verify_orbit_hull
verify_pt_spectrum
verify_two_particle_reduction
verify_e1_by_hand
verify_finite_product_decomposition
verify_young_fs
verify_young_dimension
verify_young_types
verify_young_type211
verify_young_multiplicity
verify_multiplicity_construction
verify_three_qutrits
verify_activation
verify_copy_number
verify_six_ppt
verify_six_crosscheck
verify_quadratic_gme
LIST
if [ -e "$logs/failed" ]; then echo "失敗した検査があります"; exit 1; fi
echo "すべて通りました"
