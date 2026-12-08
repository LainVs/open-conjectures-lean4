import FrontierMath.WowConjecture84Sharpness
import FrontierMath.WowConjecture40
import FrontierMath.HaslerA001146
import FrontierMath.CatchUpGame
import FrontierMath.FranklUnionClosed
import FrontierMath.QuantumMUB
import FrontierMath.ErdosStraus
import FrontierMath.CernyConjecture
import FrontierMath.FiniteFieldChar
import FrontierMath.HadamardConjecture
import FrontierMath.RamseyPaley
import FrontierMath.ZeroSumEGZ
import FrontierMath.ExtremalSetTheory
import FrontierMath.ChevalleyWarning
import FrontierMath.GiugaConjecture
import FrontierMath.RyserLatinSquares
import FrontierMath.LehmerTotient
import FrontierMath.OddPerfect
import FrontierMath.LonelyRunner
import FrontierMath.ErdosMoser
import FrontierMath.BrocardProblem
import FrontierMath.GracefulTrees
import FrontierMath.SingmasterConjecture
import FrontierMath.GrimmConjecture
import FrontierMath.Conway99Moore
import FrontierMath.BruckRyser

-- Audit of WOWII Conjecture 84 Theorems (Graph Theory)
#print axioms WowConjecture84.tree_ge_diam_add_one
#print axioms WowConjecture84.tree_ge_rad_add_one
#print axioms WowConjecture84.conjecture84_of_minDeg_ge_two
#print axioms WowConjecture84.conjecture84_of_diam_ge
#print axioms WowConjecture84.diam_ge_rad_add_one_of_minDeg_eq_one
#print axioms WowConjecture84.conjecture84_of_rad_le_two
#print axioms WowConjecture84.conjecture84_counterexample_necessary_conditions_strong
#print axioms WowConjecture84.conjecture84_sharp_C4_pendant

-- Audit of WOWII Conjecture 40 Theorems (Graph Theory)
#print axioms WowConjecture40.forest_add_one_of_independent
#print axioms WowConjecture40.two_mul_forest_ge_bipartite_add_two
#print axioms WowConjecture40.two_mul_forest_ge_bipartite_add_three_of_odd
#print axioms WowConjecture40.conjecture40_of_pathCover_eq_one
#print axioms WowConjecture40.conjecture40_of_pathCover_two_odd_bipartite
#print axioms WowConjecture40.conjecture40_counterexample_necessary_conditions
#print axioms WowConjecture40.conjecture40_sharp_C4

-- Audit of OEIS A001146 Hasler Conjecture Theorems (Number Theory)
#print axioms HaslerA001146.div_pow_sub_one_iff
#print axioms HaslerA001146.hasler_forward
#print axioms HaslerA001146.hasler_k_even
#print axioms HaslerA001146.hasler_k_ge_16
#print axioms HaslerA001146.hasler_mod5_mod4_dichotomy
#print axioms HaslerA001146.hasler_power_of_two_iff

-- Audit of Catch-Up Game Conjecture Theorems (Combinatorial Game Theory)
#print axioms CatchUpGame.score_shift_invariance
#print axioms CatchUpGame.no_draw_of_odd_total
#print axioms CatchUpGame.catchUp_odd_triangular_no_draw
#print axioms CatchUpGame.catchUp_N3_draw
#print axioms CatchUpGame.catchUp_N4_draw

-- Audit of Frankl's Union-Closed Sets Conjecture Theorems (Extremal Set Theory)
#print axioms FranklUnionClosed.frankl_of_singleton
#print axioms FranklUnionClosed.frankl_of_pair
#print axioms FranklUnionClosed.frankl_counterexample_min_size_three
#print axioms FranklUnionClosed.powersetTwo_nodup
#print axioms FranklUnionClosed.powersetTwo_union_closed
#print axioms FranklUnionClosed.frankl_powerset_two_sharp

-- Audit of Open Quantum Problem #13: MUB Theorems (Quantum Information Theory)
#print axioms QuantumMUB.GaussInt.normSq_mul
#print axioms QuantumMUB.dot_tensorVec
#print axioms QuantumMUB.mub_tensor_ortho
#print axioms QuantumMUB.mub_tensor_product
#print axioms QuantumMUB.mub_family_tensor_product
#print axioms QuantumMUB.qubit_three_mubs
#print axioms QuantumMUB.multi_qubit_three_mubs_exist

-- Audit of Erdős–Straus Conjecture Theorems (Additive Number Theory)
#print axioms ErdosStraus.erdos_straus_mul
#print axioms ErdosStraus.erdos_straus_even
#print axioms ErdosStraus.erdos_straus_mod4_eq3
#print axioms ErdosStraus.erdos_straus_mod3_eq2
#print axioms ErdosStraus.erdos_straus_mod8_eq5
#print axioms ErdosStraus.erdos_straus_of_not_mod24_eq1
#print axioms ErdosStraus.erdos_straus_min_counterexample_prime_mod24
#print axioms ErdosStraus.erdos_straus_le_100

-- Audit of Černý's Conjecture Theorems (Automata Theory)
#print axioms CernyConjecture.sync_iff_pair_mergeable
#print axioms CernyConjecture.cerny_n1_bound
#print axioms CernyConjecture.cerny_n2_bound
#print axioms CernyConjecture.cernyResetWord_length
#print axioms CernyConjecture.cerny_automaton_sync_upper
#print axioms CernyConjecture.cerny_n3_no_shorter_reset

-- Audit of Finite Field Quadratic Character & Jacobsthal Sum Theorems
#print axioms FiniteFieldChar.mul_invMod_eq_one
#print axioms FiniteFieldChar.prime_dvd_mul
#print axioms FiniteFieldChar.card_quadRes_eq
#print axioms FiniteFieldChar.sum_chi_zero
#print axioms FiniteFieldChar.chi_mul
#print axioms FiniteFieldChar.chi_neg_one_of_mod4_eq3
#print axioms FiniteFieldChar.jacobsthal_sum
#print axioms FiniteFieldChar.wilson_theorem
#print axioms FiniteFieldChar.chi_neg_one_of_mod4_eq1

-- Audit of Hadamard Matrix Conjecture & Paley Type I Theorems (Algebraic Combinatorics)
#print axioms HadamardConjecture.hadamard_order_nec
#print axioms HadamardConjecture.hadamard_kronecker
#print axioms HadamardConjecture.hadamard_pow_two
#print axioms HadamardConjecture.hadamard_paley_type1
#print axioms HadamardConjecture.hadamard_order_12
#print axioms HadamardConjecture.hadamard_order_20
#print axioms HadamardConjecture.hadamard_order_24
#print axioms HadamardConjecture.confMat_ortho
#print axioms HadamardConjecture.hadamard_paley_type2
#print axioms HadamardConjecture.hadamard_order_28
#print axioms HadamardConjecture.hadamard_order_36
#print axioms HadamardConjecture.hadamard_paley_all_odd_primes

-- Audit of Ramsey Theory & Paley Strongly Regular Graph Theorems
#print axioms RamseyPaley.paleyGraph_regular
#print axioms RamseyPaley.paleyGraph_self_complementary
#print axioms RamseyPaley.paleyGraph_srg_common_neighbors
#print axioms RamseyPaley.handshaking_even
#print axioms RamseyPaley.ramsey_erdos_szekeres
#print axioms RamseyPaley.ramsey_parity_bound
#print axioms RamseyPaley.ramsey_3_3_exact
#print axioms RamseyPaley.ramsey_4_4_exact

-- Audit of Additive Combinatorics & Zero-Sum Theory (Cauchy-Davenport & Full EGZ)
#print axioms ZeroSumEGZ.cauchy_davenport
#print axioms ZeroSumEGZ.egz_prime
#print axioms ZeroSumEGZ.egz_mul
#print axioms ZeroSumEGZ.erdos_ginzburg_ziv
#print axioms ZeroSumEGZ.egz_sharp

-- Audit of Linear Algebra Method in Extremal Set Theory (Oddtown, Eventown & Non-Uniform Fisher)
#print axioms ExtremalSetTheory.linIndepF2_card_le
#print axioms ExtremalSetTheory.self_ortho_f2_card_le
#print axioms ExtremalSetTheory.oddtown_bound
#print axioms ExtremalSetTheory.oddtown_sharp
#print axioms ExtremalSetTheory.eventown_bound
#print axioms ExtremalSetTheory.eventown_sharp
#print axioms ExtremalSetTheory.linIndepInt_card_le
#print axioms ExtremalSetTheory.nonuniform_fisher_inequality

-- Audit of Polynomial Method over Finite Fields (Chevalley-Warning & Olson's Theorem)
#print axioms ChevalleyWarning.fermat_little
#print axioms ChevalleyWarning.poly_roots_le_deg
#print axioms ChevalleyWarning.sum_pow_mod_p
#print axioms ChevalleyWarning.sum_monomial_mod_p
#print axioms ChevalleyWarning.chevalley_warning_system
#print axioms ChevalleyWarning.chevalley_nontrivial_zero
#print axioms ChevalleyWarning.quadratic_form_three_vars
#print axioms ChevalleyWarning.chevalley_warning_sharp
#print axioms ChevalleyWarning.olson_zero_sum
#print axioms ChevalleyWarning.olson_sharp

-- Audit of Giuga's Conjecture (OPEN, 1950)
#print axioms GiugaConjecture.giuga_prime_forward
#print axioms GiugaConjecture.giuga_counterexample_squarefree
#print axioms GiugaConjecture.giuga_counterexample_p_sub_one_dvd
#print axioms GiugaConjecture.giuga_counterexample_p_dvd_quot_sub_one
#print axioms GiugaConjecture.giuga_counterexample_odd
#print axioms GiugaConjecture.giuga_composite_iff_giuga_carmichael
#print axioms GiugaConjecture.giuga_reciprocal_sum_gt_one
#print axioms GiugaConjecture.giuga_min_nine_prime_factors
#print axioms GiugaConjecture.giuga_counterexample_gt_3billion

-- Audit of Ryser's Conjecture on Latin Squares (OPEN, 1967)
#print axioms RyserLatinSquares.cyclic_latin_odd_transversal
#print axioms RyserLatinSquares.cyclic_latin_even_no_transversal
#print axioms RyserLatinSquares.cyclic_latin_even_partial_transversal
#print axioms RyserLatinSquares.latin_isotopy_invariance
#print axioms RyserLatinSquares.latin_product_transversal
#print axioms RyserLatinSquares.ryser_order_1
#print axioms RyserLatinSquares.ryser_order_3
#print axioms RyserLatinSquares.abelian_group_odd_transversal
#print axioms RyserLatinSquares.latin_greedy_partial_transversal

-- Domain 15: Lehmer's Totient Problem (OPEN, 1932)
#print axioms LehmerTotient.totient_prime
#print axioms LehmerTotient.totient_prime_pow
#print axioms LehmerTotient.totient_mul_coprime
#print axioms LehmerTotient.lehmer_counterexample_squarefree
#print axioms LehmerTotient.lehmer_counterexample_odd
#print axioms LehmerTotient.lehmer_counterexample_carmichael
#print axioms LehmerTotient.lehmer_no_congruent_one_mod_p
#print axioms LehmerTotient.lehmer_min_four_prime_factors
#print axioms LehmerTotient.lehmer_min_seven_prime_factors_of_not_dvd_3

-- Domain 16: Odd Perfect Numbers Conjecture (OPEN, Antiquity)
#print axioms OddPerfect.sigma_prime_pow
#print axioms OddPerfect.sigma_mul_coprime
#print axioms OddPerfect.euclid_even_perfect
#print axioms OddPerfect.euler_odd_perfect_form
#print axioms OddPerfect.odd_perfect_mod_four
#print axioms OddPerfect.odd_perfect_not_div_105
#print axioms OddPerfect.odd_perfect_min_three_prime_factors
#print axioms OddPerfect.odd_perfect_min_four_prime_factors
#print axioms OddPerfect.odd_perfect_min_seven_prime_factors_of_not_dvd_3
#print axioms LonelyRunner.lonely_scaling_invariance
#print axioms LonelyRunner.lonely_runner_k1
#print axioms LonelyRunner.lonely_runner_k2
#print axioms LonelyRunner.lonely_runner_not_dvd_k_add_one
#print axioms LonelyRunner.lonely_runner_arith_prog
#print axioms LonelyRunner.lonely_runner_lacunary
#print axioms LonelyRunner.lonely_runner_lacunary_factor_three
#print axioms LonelyRunner.lonely_runner_universal_half_bound
#print axioms LonelyRunner.lonely_runner_sharpness
#print axioms ErdosMoser.erdos_moser_k1_unique
#print axioms ErdosMoser.erdos_moser_k2_no_sol
#print axioms ErdosMoser.erdos_moser_k3_no_sol
#print axioms ErdosMoser.erdos_moser_odd_k_iff
#print axioms ErdosMoser.erdos_moser_lower_bound_m
#print axioms ErdosMoser.erdos_moser_upper_bound_poly
#print axioms ErdosMoser.erdos_moser_mod_sixteen
#print axioms ErdosMoser.erdos_moser_mod_nine
#print axioms ErdosMoser.moser_prime_dvd_m_sub_one
#print axioms ErdosMoser.moser_prime_dvd_m_add_one
#print axioms BrocardProblem.brocard_brown_numbers
#print axioms BrocardProblem.brocard_ge_four_and_odd
#print axioms BrocardProblem.brocard_small_classification
#print axioms BrocardProblem.brocard_odd_prime_pow_split
#print axioms BrocardProblem.brocard_two_adic_split
#print axioms BrocardProblem.brocard_wilson_prime_bridge
#print axioms BrocardProblem.second_supplement_qr_two
#print axioms BrocardProblem.brocard_no_sol_prime_sub_two
#print axioms BrocardProblem.brocard_no_sol_prime_sub_three
#print axioms GracefulTrees.graceful_complement_symmetry
#print axioms GracefulTrees.rosa_eulerian_parity_obstruction
#print axioms GracefulTrees.cycle_not_graceful_mod4
#print axioms GracefulTrees.path_graceful
#print axioms GracefulTrees.star_graceful
#print axioms GracefulTrees.caterpillar_graceful
#print axioms GracefulTrees.complete_graph_graceful_le_4
#print axioms GracefulTrees.complete_graph_not_graceful_ge_5
#print axioms GracefulTrees.complete_graph_graceful_iff
#print axioms SingmasterConjecture.choose_symm
#print axioms SingmasterConjecture.choose_strict_mono_n
#print axioms SingmasterConjecture.choose_central_ge_two_pow
#print axioms SingmasterConjecture.singmaster_trivial_two_appearances
#print axioms SingmasterConjecture.singmaster_triangular_four_appearances
#print axioms SingmasterConjecture.singmaster_3003_eight_appearances
#print axioms SingmasterConjecture.singmaster_log_upper_bound
#print axioms SingmasterConjecture.lind_singmaster_identity
#print axioms SingmasterConjecture.singmaster_infinitely_many_six

-- Grimm's Conjecture (OPEN, 1969) — 9 theorems (total: 196)
#print axioms GrimmConjecture.grimm_k1
#print axioms GrimmConjecture.grimm_k2
#print axioms GrimmConjecture.grimm_pow2_diff_two
#print axioms GrimmConjecture.grimm_k3
#print axioms GrimmConjecture.grimm_k4
#print axioms GrimmConjecture.grimm_shared_prime_lt_k
#print axioms GrimmConjecture.grimm_composite_prime_le_half
#print axioms GrimmConjecture.grimm_distinct_primes_lower_bound
#print axioms GrimmConjecture.grimm_hall_necessary

-- Conway's 99-Graph & Hoffman-Singleton 57-Moore Graph Problems (OPEN) — 9 theorems (total: 205)
#print axioms Conway99Moore.idempotent_trace_eq_rank
#print axioms Conway99Moore.srg_param_eq
#print axioms Conway99Moore.srg_integrality_theorem
#print axioms Conway99Moore.hoffman_singleton_classification
#print axioms Conway99Moore.conway_family_even_and_triangles
#print axioms Conway99Moore.conway_family_classification
#print axioms Conway99Moore.conway99_exact_spectrum
#print axioms Conway99Moore.srg_9_4_1_2_exists
#print axioms Conway99Moore.petersen_moore_exists

-- Prime Power Conjecture for Finite Projective Planes (OPEN) & Bruck-Ryser (1949) — 9 theorems (total: 214)
#print axioms BruckRyser.lagrange_four_squares
#print axioms BruckRyser.rat_sum_two_sq_implies_int
#print axioms BruckRyser.not_sum_two_sq_of_prime_mod4_sqfree
#print axioms BruckRyser.pp_incidence_quadratic
#print axioms BruckRyser.bruck_ryser_theorem
#print axioms BruckRyser.no_projective_plane_of_prime_mod4_sqfree
#print axioms BruckRyser.no_projective_plane_order_6_14_21_22
#print axioms BruckRyser.fano_plane_exists
#print axioms BruckRyser.pg2_order3_exists
