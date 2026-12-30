# Fang Test Suite Catalog

Complete catalog of all **200 Rust tests** (**14 unit tests** in [`src/lib.rs`](../src/lib.rs) + **186 integration tests** across **50 test files** in `tests/`) as of version `2026.12.30+1513`, plus the built-in CLI test suites.

Live machine-readable CI test data is also published at [king4s.github.io/fang/data/test-report.json](https://king4s.github.io/fang/data/test-report.json).

## Quick Commands

```bash
cargo test                         # run all 182 unit + integration tests
cargo test -- --list               # list every compiled test name
fang eval                          # run the locked scorecard (20/15/4/5 + 200 fuzz)
fang port selftest --format json   # run the 10-scenario anti-cheat porting selftest
fang llm-eval demo --format json   # run the 4-bucket LLM Verification-Gap demo
```

---

## Unit Tests ([`src/lib.rs`](../src/lib.rs) — 14)

- `cert::tests::sha256_matches_nist_abc`
- `lexer::tests::lex_contracts_and_ops`
- `lexer::tests::lex_error_span`
- `parser_expr::tests::parse_if_without_struct_lit_ambiguity`
- `parser_expr::tests::parse_struct_spec_and_while`
- `prover::tests::proves_midpoint_bounds`
- `prover::tests::refutes_bad_bound_with_counterexample`
- `repair::tests::repairs_u8_div_bounds_and_sqrt`
- `self_hosted::test_calver_is_newer`
- `self_hosted::test_clamp_interval`
- `self_hosted::test_leb128_and_align`
- `self_hosted::test_sha256_hex_validation`
- `smtlib::tests::smtlib2_rewrites_mccarthy_select_store`
- `vcgen_float::tests::pretty_prints_nested_f64_expressions`

---

## Integration Tests (`tests/` — 186 tests across 50 files)

### 1. Core & Language Milestone Suites (72 tests across 11 files)

- [`tests/integration_tests.rs`](../tests/integration_tests.rs) (14)
  - `failing_demo_is_rejected`
  - `interpreter_matches_expected_outputs`
  - `native_windows_exe_build_and_run`
  - `positive_examples_verify`
  - `rejects_div_by_zero`
  - `rejects_non_decreasing_measure`
  - `rejects_out_of_bounds_index`
  - `rejects_postcondition_violation_with_counterexample`
  - `rejects_u8_overflow`
  - `smtlib2_export_is_valid_structure`
  - `total_fn_requires_decreases_clause`
  - `verified_fn_cannot_call_unproved_fn`
  - `verified_vs_unproved_codegen_differs`
  - `wasm32_cross_compile_produces_valid_module`
- [`tests/v02_tests.rs`](../tests/v02_tests.rs) (6)
  - `buffer_clamp_verifies_and_emits_get_unchecked_mut`
  - `checksum_verifies_and_rejects_unsafe_shift`
  - `cli_check_json_returns_counterexample_and_fix_hint`
  - `cli_test_runner_native_and_interp`
  - `mcp_stdio_end_to_end`
  - `multi_file_import_verifies_and_runs`
- [`tests/v03_tests.rs`](../tests/v03_tests.rs) (9)
  - `buffer_clamp_proves_full_forall_postcondition`
  - `cli_explain_json_works`
  - `mccarthy_array_read_after_write_proves`
  - `option_search_verifies_stdlib_enum_match_mul_and_struct_mut`
  - `rejects_broken_forall_postcondition`
  - `rejects_mutual_recursion_in_total_fn`
  - `rejects_non_exhaustive_match`
  - `rejects_unbounded_nonlinear_mul`
  - `stdlib_slice_verifies_cleanly`
- [`tests/v10_tests.rs`](../tests/v10_tests.rs) (8)
  - `borrow_checker_catches_move_and_mut_alias`
  - `c11_backend_and_bindgen_all_languages`
  - `cli_agent_setup_generates_universal_ai_files`
  - `cli_doctor_succeeds`
  - `incremental_cache_hits_on_second_run`
  - `lsp_stdio_diagnostics_and_symbols`
  - `v1_showcase_verifies_tests_and_runs_natively`
  - `vec_and_f64_safety_proofs`
- [`tests/v11_tests.rs`](../tests/v11_tests.rs) (5)
  - `auto_repair_synthesizes_and_proves_preconditions`
  - `batch_ndjson_worker_handles_50_requests_fast`
  - `bindgen_exports_js_go_and_llm_tool_schema`
  - `mcp_v3_10_tools_repair_cert_bindgen`
  - `proof_certificate_generates_verifies_and_detects_tampering`
- [`tests/v12_tests.rs`](../tests/v12_tests.rs) (11)
  - `all_8_stdlib_modules_verify_cleanly`
  - `eval_scorecard_is_deterministic_and_diffs_cleanly`
  - `mcp_11_tools_and_batch_witness_work`
  - `parallel_vc_verification_and_cli_bench_succeed`
  - `prover_ring_buffer_modulo_and_div_bounds`
  - `repair_v2_fixes_cast_reverse_sub_and_caller_precondition`
  - `repair_v3_fixes_offset_expr_divisor_and_missing_decreases`
  - `result_f64_compiles_natively`
  - `short_circuit_and_square_nonneg_prove`
  - `stdlib_encoding_and_fixed_verify_and_run`
  - `witness_confirms_runtime_crashes_and_emits_repro_test`
- [`tests/ergonomics_v2_tests.rs`](../tests/ergonomics_v2_tests.rs) (4)
  - `fix1_and_fix2_byte_strings_and_references`
  - `fix3_and_fix6_runtime_assertions_and_clean_rustc_tests`
  - `fix4_stdlib_crc32_ieee_matches_standard_vector`
  - `fix5_mixed_int_types_in_contract_invariants`
- [`tests/ergonomics_v3_tests.rs`](../tests/ergonomics_v3_tests.rs) (5)
  - `auto_repair_synthesizes_missing_while_loop_invariant`
  - `for_in_slice_and_stdlib_slice_helpers`
  - `rust_bindgen_is_safe_forbid_unsafe_by_default_and_supports_unchecked_opt_in`
  - `rust_bindgen_nested_while_in_if_and_bare_unsafe_tail_expr`
  - `unsigned_shr_and_bitand_bounds_prove_cleanly`
- [`tests/issue2_pack2_tests.rs`](../tests/issue2_pack2_tests.rs) (3)
  - `issue2_idea6_old_in_ensures`
  - `issue2_idea7_recursive_decreases_sum_and_gcd`
  - `issue2_idea8_exists_quantifier_goal_and_premise`
- [`tests/issue2_pack3_tests.rs`](../tests/issue2_pack3_tests.rs) (3)
  - `issue2_alpha_renaming_shadowing_parity`
  - `issue2_idea10_generic_functions_verify_and_run`
  - `issue2_idea9_general_mut_ref_scalar_and_struct`
- [`tests/usage_report_improvements_tests.rs`](../tests/usage_report_improvements_tests.rs) (4)
  - `doctor_json_lists_executed_and_skipped_targets_explicitly`
  - `grid_snap_example_proves_catches_bug_and_matches_4003_values`
  - `grid_snap_js_and_python_integration_scripts_run`
  - `port_check_json_separates_proof_and_replay_status`

### 2. Systems Gauntlet — Stages 1–11 (12 tests across 11 files)

- [`tests/gauntlet_01_json.rs`](../tests/gauntlet_01_json.rs) (1): `stage1_json_parser_verifies_and_validates`
- [`tests/gauntlet_02_http.rs`](../tests/gauntlet_02_http.rs) (1): `stage2_http11_request_parser`
- [`tests/gauntlet_03_base64.rs`](../tests/gauntlet_03_base64.rs) (1): `stage3_base64_encode_decode_roundtrip`
- [`tests/gauntlet_04_sha256.rs`](../tests/gauntlet_04_sha256.rs) (1): `stage4_sha256_pure_fang_matches_nist_abc_interp_and_native`
- [`tests/gauntlet_05_lz77.rs`](../tests/gauntlet_05_lz77.rs) (1): `stage5_lz77_compress_decompress_roundtrip`
- [`tests/gauntlet_06_minheap.rs`](../tests/gauntlet_06_minheap.rs) (1): `stage6_min_heap_priority_queue_sorts_cleanly`
- [`tests/gauntlet_07_vm.rs`](../tests/gauntlet_07_vm.rs) (1): `stage7_mini_bytecode_stack_vm`
- [`tests/gauntlet_08_glob.rs`](../tests/gauntlet_08_glob.rs) (1): `stage8_dp_glob_matcher_redos_proof`
- [`tests/gauntlet_09_bindgen_e2e.rs`](../tests/gauntlet_09_bindgen_e2e.rs) (1): `stage9_bindgen_all_7_targets_end_to_end`
- [`tests/gauntlet_10_fuzz2000.rs`](../tests/gauntlet_10_fuzz2000.rs) (1): `stage10_differential_soundness_fuzz_2000_programs`
- [`tests/gauntlet_11_jwt.rs`](../tests/gauntlet_11_jwt.rs) (2): `gauntlet_11_jwt_core_proves_and_passes_strict_audit`, `gauntlet_11_provenjwt_165_tokens_and_59_keysets`

### 3. Soundness, Fuzzers & Independent Audit Regressions — Reports 1–9 (46 tests across 12 files)

- [`tests/adversarial_soundness.rs`](../tests/adversarial_soundness.rs) (3)
  - `adversarial_ensures_differential_fuzz`
  - `cross_backend_differential_edge_cases`
  - `vacuum_check_never_proves_false`
- [`tests/float_soundness.rs`](../tests/float_soundness.rs) (8)
  - `c11_and_wasm_support_f64_mod`
  - `conservative_gt_constant_builtin_rejects_z3_proves`
  - `f64_witness_confirms_sqrt_neg`
  - `interp_f64_mod_and_cast_bounds`
  - `pretty_f64_text_cleans_real_vc_goals`
  - `proves_sound_f64_guards_and_constants`
  - `rejects_unsound_f64_contracts`
  - `smtlib2_emits_ieee754_float64_and_preserves_qf_nia`
- [`tests/soundness_fuzz.rs`](../tests/soundness_fuzz.rs) (3)
  - `auto_repair_soundness_fuzz_100_programs`
  - `differential_soundness_fuzz_500_programs`
  - `f64_ensures_soundness_fuzz`
- [`tests/specgap_4way_fuzz.rs`](../tests/specgap_4way_fuzz.rs) (3)
  - `specgap_4way_backend_differential_250`
  - `specgap_builtin_vs_z3_soundness`
  - `specgap_grammar_edge_cases`
- [`tests/raport2_soundness.rs`](../tests/raport2_soundness.rs) (6)
  - `raport2_all_16_false_proofs_rejected`
  - `raport2_c_export_rejects_unsupported_and_borrow_checks_loops`
  - `raport2_interpreter_restores_shadowed_let`
  - `raport2_js_wasm_shifts_unsigned_and_f64_mod`
  - `raport2_parser_depth_limit_prevents_stack_overflow`
  - `raport2_smtlib_uses_truncating_div_and_mod`
- [`tests/report3_soundness.rs`](../tests/report3_soundness.rs) (4)
  - `report3_all_9_false_proofs_rejected`
  - `report3_cert_relative_reprove_and_subcommand_help`
  - `report3_ffi_requires_enforced_in_python_and_js`
  - `report3_wasm_32bit_usize_and_aliasing_and_const_shadow`
- [`tests/report4_soundness.rs`](../tests/report4_soundness.rs) (3)
  - `report4_all_8_false_proofs_rejected`
  - `report4_ffi_mod_requires_arg_ranges_and_go_checks`
  - `report4_vec_field_push_rejected_and_non_copy_struct_compiles`
- [`tests/report5_soundness.rs`](../tests/report5_soundness.rs) (3)
  - `report5_borrow_checker_rustc_parity`
  - `report5_ffi_js_and_python_edge_cases`
  - `report5_interp_break_continue_return`
- [`tests/report6_c11_soundness.rs`](../tests/report6_c11_soundness.rs) (3)
  - `report6_all_4_compile_failure_cases_fixed`
  - `report6_all_6_wrong_result_cases_fixed`
  - `report6_c11_differential_fuzz_200_programs`
- [`tests/report7_c11_soundness.rs`](../tests/report7_c11_soundness.rs) (3)
  - `report7_all_7_compile_failure_cases_fixed`
  - `report7_unproved_c11_retains_runtime_checks`
  - `report7_wrong_output_cases_fixed`
- [`tests/report8_c11_soundness.rs`](../tests/report8_c11_soundness.rs) (4)
  - `report8_c11_name_prefixing_and_bindgen_validation`
  - `report8_operand_evaluation_order_proved_and_unproved`
  - `report8_str_field_in_struct_and_enum`
  - `report8_unproved_c11_integer_overflow_checks`
- [`tests/report9_soundness.rs`](../tests/report9_soundness.rs) (3)
  - `report9_borrow_if_branch_termination_semantics`
  - `report9_json_and_mcp_preserve_escaped_unicode_surrogate_pairs`
  - `report9_port_check_rejects_fractional_args_and_expectations`

### 4. Audit, Blood/Rattle Features, Porting, LLM Eval & DX (30 tests across 8 files)

- [`tests/audit_and_diff_tests.rs`](../tests/audit_and_diff_tests.rs) (4)
  - `audit_detects_trusted_unproved_assume_vacuous_and_trivial_ensures`
  - `audit_passes_cleanly_on_self_hosted_fang_kernels`
  - `contract_diff_allows_stronger_ensures_weaker_requires_and_param_rename`
  - `contract_diff_catches_weakened_ensures_strengthened_requires_and_escape_hatches`
- [`tests/blood_inspired_features.rs`](../tests/blood_inspired_features.rs) (3)
  - `effects_pure_needs_and_audit_integration`
  - `hybrid_fallback_keeps_only_unknown_checks_and_rejects_refuted`
  - `prop_test_passes_valid_and_shrinks_pagination_bug`
- [`tests/rattle_ecosystem_audit_tests.rs`](../tests/rattle_ecosystem_audit_tests.rs) (5)
  - `audit_baseline_suppression_and_sarif_v210_output`
  - `mutation_testing_catches_weak_contract_and_skips_equivalent_mutants`
  - `no_alloc_and_no_recursion_enforced_in_typecheck_and_audit`
  - `trojan_source_scanner_flags_bidi_and_zero_width_chars`
  - `uniqueness_couplet_flags_underspecified_and_proves_complete_contract`
- [`tests/rattle_antt_interop_tests.rs`](../tests/rattle_antt_interop_tests.rs) (5)
  - `rattle_audit_catches_axioms_holes_trojan_and_escape_hatches`
  - `rattle_convert_reports_unsupported_higher_order_constructs_honestly`
  - `rattle_convert_rt_to_fg_verifies_with_fang_smt`
  - `rattle_emit_antt_roundtrips_and_check_antt_invokes_binary`
  - `rattle_parses_and_audits_authentic_rt_and_antt_project`
- [`tests/lsp_bench_and_gate_tests.rs`](../tests/lsp_bench_and_gate_tests.rs) (3)
  - `agent_policy_gate_proves_one_liners_zero_survivors_and_exports_schema`
  - `bench_per_function_and_compare_regression_detection`
  - `lsp_codelens_and_enriched_hover_end_to_end`
- [`tests/port_tests.rs`](../tests/port_tests.rs) (3)
  - `port_cli_check_mine_and_selftest_json`
  - `port_mine_infers_bounds_and_relations`
  - `port_selftest_catches_all_nine_cheats_and_passes_honest`
- [`tests/llm_eval_tests.rs`](../tests/llm_eval_tests.rs) (3)
  - `llm_eval_all_ten_reference_solutions_prove`
  - `llm_eval_classifies_verification_gaps_accurately`
  - `llm_eval_demo_and_cli_json`
- [`tests/loop_tests.rs`](../tests/loop_tests.rs) (4)
  - `autonomous_loop_rejects_failing_test_gate`
  - `autonomous_loop_stops_early_on_plateau`
  - `cli_loop_plan_judge_and_mcp_13_tools`
  - `judge_round_keeps_improvements_and_rejects_regressions`

### 5. Real-World, Self-Hosted, FFI/WASM & Updater (26 tests across 8 files)

- [`tests/self_hosted_tests.rs`](../tests/self_hosted_tests.rs) (1): `self_hosted_fang_kernels_verify_match_rust_and_cert`
- [`tests/ai_broker_policy_test.rs`](../tests/ai_broker_policy_test.rs) (1): `ai_broker_policy_verifies_certifies_and_exports_all_targets`
- [`tests/real_world_tests.rs`](../tests/real_world_tests.rs) (4)
  - `real_world_ascii_parser_and_insertion_sort`
  - `real_world_binary_packet_parser`
  - `real_world_double_entry_ledger`
  - `real_world_rle_compressor`
- [`tests/overnight_real_world_tests.rs`](../tests/overnight_real_world_tests.rs) (6)
  - `repair_v4_compound_while_unsigned_add_sub_and_rem`
  - `rw2_crc8_xor_checksum_loop`
  - `rw2_csv_scanner_and_order_state_machine`
  - `rw2_dynamic_capacity_ring_buffer`
  - `rw2_hex_encoder_with_shr_and_bitand`
  - `rw2_result_try_binary_frame_reader`
- [`tests/overnight_stage3_tests.rs`](../tests/overnight_stage3_tests.rs) (4)
  - `stage3_kv_scanner_and_crc_framing`
  - `stage3_token_bucket_rate_limiter`
  - `stage3_utf8_byte_sequence_validator`
  - `stage3_witness_and_repair_hard_cases`
- [`tests/real_projects_corpus.rs`](../tests/real_projects_corpus.rs) (5)
  - `corpus_01_rarchive_bits_and_huffman`
  - `corpus_02_hyperdownload_piece_planner`
  - `corpus_03_inalterm_tab_fit_and_drop_zone`
  - `corpus_04_m100_label_protocol_and_raster`
  - `corpus_05_tobii5_dropin_rust_and_python_slice_ffi`
- [`tests/wasm_direct_and_ffi_tests.rs`](../tests/wasm_direct_and_ffi_tests.rs) (1): `direct_wasm_and_js_bindgen_with_bytes_and_structs`
- [`tests/update_tests.rs`](../tests/update_tests.rs) (4)
  - `calver_and_semver_version_comparison`
  - `offline_install_from_archive_swaps_binary_and_syncs_skill`
  - `parse_github_release_json_with_utf8_and_floats`
  - `verify_sha256_accepts_match_and_rejects_tampering`

---

## Built-in CLI Test Suites (beyond `cargo test`)

- **`fang eval`**: Locked scorecard with **20** core proof tasks, **15** auto-repair tasks, **4** real-world tasks, **5** executable witnesses, and **200** locked differential fuzz programs.
- **`fang port selftest`**: **10** built-in anti-cheat scenarios (1 honest pass + 9 deliberate cheat attempts).
- **`fang llm-eval`**: **10** built-in Verification-Gap benchmark tasks for LLM grading (`midpoint`, `clamp_u8`, `safe_div`, `abs_diff`, `ring_next`, `checked_budget`, `page_count`, `is_ascii_digit`, `max3`, `saturating_add_u16`).

---

## Optional Host Toolchains & Skipped Paths

Run `fang doctor --format json` to see exact `executed_targets` vs `skipped_targets` on your machine. Always-on built-in targets are `builtin_smt`, `interp`, and `direct_wasm` (`--backend wasm`). Optional host toolchains (`wasm32-unknown-unknown`, `z3`, `gcc`/`clang`, `node`, `python3`, `gofmt`, `antt`) emit `[FANG-SKIP]` stderr notices when skipped; set `FANG_REQUIRE_ALL_TARGETS=1` to fail closed if any optional target is missing.

For CI integration with `fang port check`, always require the full gate condition (since `verified: true` proves only the `.fg` module, while `replay_passed: true` and `ok: true` confirm the JSONL oracle):

```text
exit_code == 0 && ok == true && status == "pass" && verified == true && proof_passed == true && replay_passed == true && cases_passed >= <min_cases>
```

Ready-to-run Node.js and Python examples live in [`examples/grid_snap_js_py/`](../examples/grid_snap_js_py/).
