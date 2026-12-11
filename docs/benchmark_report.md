# Benchmark Results

## Validated

| Benchmark | Mean | Median | P95 | Min | Max | Iterations | Throughput |
| :--- | :--- | :--- | :--- | :--- | :--- | :--- | :--- |
| `validated_map` | 2ns | 3ns | 3ns | 2ns | 13ns | 1000 | - |
| `result_map` | 3ns | 3ns | 4ns | 2ns | 47ns | 1000 | - |
| `sequence_mixed/10` | 98ns | 98ns | 104ns | 88ns | 273ns | 1000 | - |
| `sequence_mixed/100` | 684ns | 680ns | 693ns | 669ns | 1.412µs | 1000 | - |
| `iter_errors_slice/10` | 4ns | 4ns | 6ns | 3ns | 182ns | 1000 | - |
| `collect_all_valid/10` | 45ns | 41ns | 59ns | 39ns | 1.214µs | 1000 | - |
| `collect_early_error/10` | 30ns | 30ns | 36ns | 25ns | 202ns | 1000 | - |
| `collect_late_error/10` | 45ns | 43ns | 56ns | 39ns | 1.15µs | 1000 | - |
| `collect_all_valid/100` | 162ns | 156ns | 161ns | 150ns | 1.331µs | 1000 | - |
| `collect_early_error/100` | 111ns | 104ns | 171ns | 100ns | 2.214µs | 1000 | - |
| `collect_late_error/100` | 149ns | 143ns | 146ns | 140ns | 1.607µs | 1000 | - |
| `collect_early_error_1000_large_payload` | 8.012µs | 7.913µs | 8.948µs | 7.482µs | 10.518µs | 1000 | - |
| `zip3_all_valid` | 6ns | 6ns | 8ns | 6ns | 197ns | 1000 | - |
| `zip3_all_invalid` | 69ns | 66ns | 80ns | 56ns | 1.458µs | 1000 | - |
| `combine_asymmetric_small_into_large` | 68ns | 63ns | 99ns | 57ns | 1.242µs | 1000 | - |
| `combine_asymmetric_large_into_small` | 63ns | 58ns | 93ns | 52ns | 1.536µs | 1000 | - |
| `invalid_single` | 11ns | 11ns | 12ns | 6ns | 939ns | 1000 | - |
| `invalid_many_from_exact_iter_10` | 15ns | 15ns | 17ns | 13ns | 27ns | 1000 | - |
| `mem_collect_late_error_100` | 400 B | 400 B | 400 B | 400 B | 400 B | 1 | - |
| `mem_invalid_single` | 16 B | 16 B | 16 B | 16 B | 16 B | 1 | - |
| `mem_combine_small_into_large` | 1616 B | 1616 B | 1616 B | 1616 B | 1616 B | 1 | - |
| `mem_zip3_all_invalid` | 112 B | 112 B | 112 B | 112 B | 112 B | 1 | - |
| `mem_collect_early_error_1000_large_payload` | 0 B | 0 B | 0 B | 0 B | 0 B | 1 | - |

## Lens

| Benchmark | Mean | Median | P95 | Min | Max | Iterations | Throughput |
| :--- | :--- | :--- | :--- | :--- | :--- | :--- | :--- |
| `direct_borrow_baseline` | 2ns | 3ns | 3ns | 2ns | 7ns | 1000 | - |
| `view_borrow` | 3ns | 3ns | 4ns | 2ns | 7ns | 1000 | - |
| `to_value_owned` | 17ns | 18ns | 19ns | 14ns | 23ns | 1000 | - |
| `set_same_value` | 34ns | 33ns | 38ns | 25ns | 1.29µs | 1000 | - |
| `set_always_same_value` | 27ns | 29ns | 35ns | 18ns | 48ns | 1000 | - |
| `set_different_value` | 28ns | 29ns | 37ns | 19ns | 223ns | 1000 | - |
| `composed_3level_view` | 4ns | 3ns | 4ns | 2ns | 1.171µs | 1000 | - |
| `composed_3level_set_same_value` | 45ns | 43ns | 57ns | 38ns | 71ns | 1000 | - |
| `composed_3level_set_different_value` | 63ns | 60ns | 73ns | 54ns | 1.497µs | 1000 | - |
| `mem_view_borrow` | 0 B | 0 B | 0 B | 0 B | 0 B | 1 | - |
| `mem_to_value_owned` | 5 B | 5 B | 5 B | 5 B | 5 B | 1 | - |
| `mem_set_same_value` | 0 B | 0 B | 0 B | 0 B | 0 B | 1 | - |
| `mem_set_always_same_value` | 0 B | 0 B | 0 B | 0 B | 0 B | 1 | - |
| `mem_set_different_value` | 0 B | 0 B | 0 B | 0 B | 0 B | 1 | - |
| `mem_composed_3level_view` | 0 B | 0 B | 0 B | 0 B | 0 B | 1 | - |
| `mem_composed_3level_set_same_value` | 0 B | 0 B | 0 B | 0 B | 0 B | 1 | - |

## Prism

| Benchmark | Mean | Median | P95 | Min | Max | Iterations | Throughput |
| :--- | :--- | :--- | :--- | :--- | :--- | :--- | :--- |
| `direct_borrow_baseline` | 3ns | 3ns | 4ns | 2ns | 7ns | 1000 | - |
| `preview_hit` | 3ns | 3ns | 4ns | 2ns | 7ns | 1000 | - |
| `preview_miss` | 3ns | 3ns | 4ns | 3ns | 4ns | 1000 | - |
| `to_value_hit` | 18ns | 18ns | 20ns | 16ns | 25ns | 1000 | - |
| `set_same_value` | 38ns | 37ns | 41ns | 33ns | 1.331µs | 1000 | - |
| `set_always_same_value` | 36ns | 37ns | 42ns | 26ns | 53ns | 1000 | - |
| `set_hit` | 35ns | 33ns | 40ns | 26ns | 1.213µs | 1000 | - |
| `set_miss` | 12ns | 12ns | 13ns | 10ns | 184ns | 1000 | - |
| `composed_3level_preview_hit` | 3ns | 3ns | 4ns | 2ns | 7ns | 1000 | - |
| `composed_3level_set_same_value` | 34ns | 33ns | 42ns | 28ns | 60ns | 1000 | - |
| `composed_3level_set_hit` | 34ns | 33ns | 41ns | 26ns | 1.068µs | 1000 | - |
| `mem_preview_hit` | 0 B | 0 B | 0 B | 0 B | 0 B | 1 | - |
| `mem_to_value_hit` | 5 B | 5 B | 5 B | 5 B | 5 B | 1 | - |
| `mem_set_same_value` | 0 B | 0 B | 0 B | 0 B | 0 B | 1 | - |
| `mem_set_always_same_value` | 0 B | 0 B | 0 B | 0 B | 0 B | 1 | - |
| `mem_set_hit` | 0 B | 0 B | 0 B | 0 B | 0 B | 1 | - |
| `mem_composed_3level_preview_hit` | 0 B | 0 B | 0 B | 0 B | 0 B | 1 | - |
| `mem_composed_3level_set_same_value` | 0 B | 0 B | 0 B | 0 B | 0 B | 1 | - |

## Free

| Benchmark | Mean | Median | P95 | Min | Max | Iterations | Throughput |
| :--- | :--- | :--- | :--- | :--- | :--- | :--- | :--- |
| `build_then/10` | 965ns | 931ns | 1.301µs | 918ns | 2.892µs | 1000 | 10.36 M elem/s |
| `build_bind/10` | 544ns | 532ns | 547ns | 516ns | 1.858µs | 1000 | 18.38 M elem/s |
| `build_then/100` | 14.293µs | 14.141µs | 14.932µs | 13.86µs | 21.455µs | 1000 | 7.00 M elem/s |
| `build_bind/100` | 9.41µs | 9.329µs | 10.021µs | 9.123µs | 13.571µs | 1000 | 10.63 M elem/s |
| `build_then/1000` | 143.146µs | 142.255µs | 148.55µs | 140.588µs | 156.582µs | 100 | 6.99 M elem/s |
| `build_bind/1000` | 98.037µs | 97.074µs | 106.748µs | 93.278µs | 130.814µs | 100 | 10.20 M elem/s |
| `build_then/5000` | 736.619µs | 733.345µs | 758.963µs | 716.88µs | 829.137µs | 100 | 6.79 M elem/s |
| `build_bind/5000` | 494.697µs | 493.945µs | 502.964µs | 480.481µs | 639.916µs | 100 | 10.11 M elem/s |
| `run_then/10` | 675ns | 663ns | 713ns | 642ns | 2.254µs | 1000 | 14.81 M elem/s |
| `run_bind/10` | 897ns | 889ns | 909ns | 862ns | 2.208µs | 1000 | 11.15 M elem/s |
| `run_then/100` | 7.053µs | 6.997µs | 7.644µs | 6.915µs | 11.873µs | 1000 | 14.18 M elem/s |
| `run_bind/100` | 9.307µs | 9.214µs | 9.929µs | 9.101µs | 12.227µs | 1000 | 10.74 M elem/s |
| `run_then/1000` | 72.585µs | 71.891µs | 78.826µs | 71.305µs | 84.355µs | 100 | 13.78 M elem/s |
| `run_bind/1000` | 93.628µs | 92.837µs | 100.138µs | 91.936µs | 107.109µs | 100 | 10.68 M elem/s |
| `run_then/5000` | 534.06µs | 530.139µs | 575.882µs | 516.715µs | 613.037µs | 100 | 9.36 M elem/s |
| `run_bind/5000` | 634.098µs | 634.383µs | 646.747µs | 621.79µs | 655.59µs | 100 | 7.89 M elem/s |
| `memory_churn/10` | 1680 B | 1680 B | 1680 B | 1680 B | 1680 B | 1 | - |
| `memory_churn/100` | 15312 B | 15312 B | 15312 B | 15312 B | 15312 B | 1 | - |
| `memory_churn/1000` | 130128 B | 130128 B | 130128 B | 130128 B | 130128 B | 1 | - |

## Operational

| Benchmark | Mean | Median | P95 | Min | Max | Iterations | Throughput |
| :--- | :--- | :--- | :--- | :--- | :--- | :--- | :--- |
| `build_only/10` | 881ns | 870ns | 893ns | 847ns | 2.428µs | 1000 | - |
| `run_chain/10` | 374ns | 370ns | 375ns | 361ns | 1.433µs | 1000 | - |
| `drop_chain/10` | 258ns | 255ns | 260ns | 250ns | 947ns | 1000 | - |
| `mixed_build_only/10` | 1.847µs | 1.832µs | 1.873µs | 1.778µs | 2.609µs | 1000 | - |
| `mixed_run_chain/10` | 904ns | 897ns | 927ns | 858ns | 2.564µs | 1000 | - |
| `mixed_drop_chain/10` | 928ns | 921ns | 951ns | 877ns | 1.688µs | 1000 | - |
| `build_only/100` | 9.863µs | 9.784µs | 10.441µs | 9.604µs | 12.467µs | 1000 | - |
| `run_chain/100` | 3.168µs | 3.13µs | 3.192µs | 3.099µs | 6.605µs | 1000 | - |
| `drop_chain/100` | 2.547µs | 2.524µs | 2.575µs | 2.499µs | 4.16µs | 1000 | - |
| `mixed_build_only/100` | 19.48µs | 19.321µs | 20.124µs | 19.02µs | 23.801µs | 1000 | - |
| `mixed_run_chain/100` | 8.411µs | 8.326µs | 9.008µs | 8.221µs | 13.112µs | 1000 | - |
| `mixed_drop_chain/100` | 8.892µs | 8.803µs | 9.516µs | 8.711µs | 12.764µs | 1000 | - |
| `build_only/1000` | 96.867µs | 95.451µs | 102.251µs | 94.269µs | 110.814µs | 100 | - |
| `run_chain/1000` | 29.927µs | 29.533µs | 30.596µs | 29.403µs | 39.348µs | 100 | - |
| `drop_chain/1000` | 23.829µs | 23.585µs | 24.115µs | 23.464µs | 30.925µs | 100 | - |
| `mixed_build_only/1000` | 195.873µs | 194.673µs | 201.979µs | 192.926µs | 204.062µs | 100 | - |
| `mixed_run_chain/1000` | 81.408µs | 80.739µs | 86.788µs | 80.018µs | 99.748µs | 100 | - |
| `mixed_drop_chain/1000` | 87.116µs | 86.338µs | 93.218µs | 85.637µs | 98.345µs | 100 | - |
| `build_only/5000` | 527.136µs | 521.606µs | 568.541µs | 498.347µs | 598.425µs | 100 | - |
| `run_chain/5000` | 311.817µs | 290.955µs | 323.178µs | 283.55µs | 682.81µs | 100 | - |
| `drop_chain/5000` | 248.197µs | 261.551µs | 277.09µs | 200.277µs | 283.139µs | 100 | - |
| `mixed_build_only/5000` | 990.355µs | 987.626µs | 1.000341ms | 979.5µs | 1.085306ms | 100 | - |
| `mixed_run_chain/5000` | 596.946µs | 594.765µs | 615.55µs | 577.425µs | 638.445µs | 100 | - |
| `mixed_drop_chain/5000` | 614.943µs | 613.743µs | 627.339µs | 602.532µs | 640.037µs | 100 | - |
| `memory_churn/10` | 1164 B | 1164 B | 1164 B | 1164 B | 1164 B | 1 | - |
| `memory_churn/100` | 10124 B | 10124 B | 10124 B | 10124 B | 10124 B | 1 | - |
| `memory_churn/1000` | 81804 B | 81804 B | 81804 B | 81804 B | 81804 B | 1 | - |

## Choice

| Benchmark | Mean | Median | P95 | Min | Max | Iterations | Throughput |
| :--- | :--- | :--- | :--- | :--- | :--- | :--- | :--- |
| `try_each_primary_hit` | 3ns | 4ns | 4ns | 3ns | 11ns | 1000 | - |
| `try_each_alt_hit` | 9ns | 10ns | 10ns | 7ns | 21ns | 1000 | - |
| `try_each_all_fail` | 3ns | 4ns | 4ns | 3ns | 7ns | 1000 | - |
| `filter_keep_all` | 22ns | 22ns | 27ns | 19ns | 68ns | 1000 | - |
| `filter_keep_some` | 22ns | 22ns | 27ns | 19ns | 199ns | 1000 | - |

## MonadComparison

| Benchmark | Mean | Median | P95 | Min | Max | Iterations | Throughput |
| :--- | :--- | :--- | :--- | :--- | :--- | :--- | :--- |
| `free_build_and_run/10` | 1.633µs | 1.618µs | 1.64µs | 1.589µs | 3.174µs | 1000 | - |
| `program_build_and_run/10` | 1.136µs | 1.128µs | 1.141µs | 1.108µs | 2.594µs | 1000 | - |
| `dsl_loop/10` | 19ns | 17ns | 30ns | 15ns | 940ns | 1000 | - |
| `free_build_and_run/100` | 21.683µs | 21.507µs | 22.292µs | 21.299µs | 28.692µs | 1000 | - |
| `program_build_and_run/100` | 12.914µs | 12.775µs | 13.528µs | 12.64µs | 16.79µs | 1000 | - |
| `dsl_loop/100` | 109ns | 102ns | 161ns | 101ns | 1.262µs | 1000 | - |
| `free_alloc/10` | 3424 B | 3424 B | 3424 B | 3424 B | 3424 B | 1 | - |
| `program_alloc/10` | 2400 B | 2400 B | 2400 B | 2400 B | 2400 B | 1 | - |
| `dsl_loop_alloc/10` | 80 B | 80 B | 80 B | 80 B | 80 B | 1 | - |
| `free_alloc/100` | 34336 B | 34336 B | 34336 B | 34336 B | 34336 B | 1 | - |
| `program_alloc/100` | 28520 B | 28520 B | 28520 B | 28520 B | 28520 B | 1 | - |
| `dsl_loop_alloc/100` | 800 B | 800 B | 800 B | 800 B | 800 B | 1 | - |
| `free_alloc/1000` | 321952 B | 321952 B | 321952 B | 321952 B | 321952 B | 1 | - |
| `program_alloc/1000` | 247480 B | 247480 B | 247480 B | 247480 B | 247480 B | 1 | - |
| `dsl_loop_alloc/1000` | 8000 B | 8000 B | 8000 B | 8000 B | 8000 B | 1 | - |

## ContextError

| Benchmark | Mean | Median | P95 | Min | Max | Iterations | Throughput |
| :--- | :--- | :--- | :--- | :--- | :--- | :--- | :--- |
| `context_accumulation/2` | 87ns | 80ns | 120ns | 76ns | 134ns | 1000 | - |
| `context_accumulation/3` | 125ns | 114ns | 184ns | 110ns | 1.527µs | 1000 | - |
| `context_accumulation/50` | 2.414µs | 2.393µs | 2.42µs | 2.365µs | 4.19µs | 1000 | - |
| `error_chain_formatting/3` | 30ns | 31ns | 33ns | 21ns | 1.298µs | 1000 | - |
| `error_chain_formatting/50` | 193ns | 180ns | 268ns | 179ns | 1.678µs | 1000 | - |
| `happy_path_lazy` | 3ns | 4ns | 4ns | 2ns | 171ns | 1000 | - |
| `happy_path_eager` | 41ns | 38ns | 57ns | 36ns | 65ns | 1000 | - |
| `error_path_lazy` | 51ns | 49ns | 72ns | 47ns | 1.256µs | 1000 | - |
| `error_path_eager` | 50ns | 48ns | 57ns | 48ns | 239ns | 1000 | - |
| `with_contexts_batch/5` | 90ns | 88ns | 92ns | 83ns | 1.065µs | 1000 | - |
| `with_contexts_batch/20` | 355ns | 352ns | 359ns | 333ns | 1.659µs | 1000 | - |
| `with_contexts_batch/50` | 1.162µs | 1.153µs | 1.168µs | 1.135µs | 2.192µs | 1000 | - |
| `with_context_str_literal` | 34ns | 34ns | 39ns | 31ns | 212ns | 1000 | - |
| `with_context_owned_string` | 21ns | 21ns | 22ns | 20ns | 1.098µs | 1000 | - |
| `context_accumulator_invoke` | 89ns | 88ns | 91ns | 81ns | 1.148µs | 1000 | - |
| `mem_with_contexts_batch_50` | 2400 B | 2400 B | 2400 B | 2400 B | 2400 B | 1 | - |
| `mem_context_accumulator_invoke` | 235 B | 235 B | 235 B | 235 B | 235 B | 1 | - |
| `mem_error_chain_formatting_50` | 1396 B | 1396 B | 1396 B | 1396 B | 1396 B | 1 | - |
