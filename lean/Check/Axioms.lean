import BanachT

/-!
Prints the axioms of every exported theorem in `BanachT`.
Expected for every theorem: ONLY standard Lean 4 axioms
`propext`, `Classical.choice`, `Quot.sound` (or a subset thereof).
-/

-- Section 3: Geometry (`lem:coord`, `lem:kernel`, `lem:mixed`) and Section 5 matrix commutation
#print axioms BanachT.Geometry.dMat_zero
#print axioms BanachT.Geometry.dMat_mul
#print axioms BanachT.Geometry.dMat_comm
#print axioms BanachT.Geometry.dMat_mul_conjTranspose
#print axioms BanachT.Geometry.dMat_det
#print axioms BanachT.Geometry.uMat_mul_conjTranspose
#print axioms BanachT.Geometry.uMat_det
#print axioms BanachT.Geometry.uMat_eq_dMat_mul
#print axioms BanachT.Geometry.conjCircle_eq_dMat_mul
#print axioms BanachT.Geometry.conjCircle_mul_conjTranspose
#print axioms BanachT.Geometry.conjCircle_det
#print axioms BanachT.Geometry.conjCircle_conjTranspose_entries
#print axioms BanachT.Geometry.torusCoord_normSq
#print axioms BanachT.Geometry.torusCoord_height
#print axioms BanachT.Geometry.rowMat_mul_conjTranspose
#print axioms BanachT.Geometry.rowMat_det
#print axioms BanachT.Geometry.rowMat_mul_conjTranspose_entry_00
#print axioms BanachT.Geometry.left_action_dMat_torusCoord
#print axioms BanachT.Geometry.fourier_mode_shift
#print axioms BanachT.Geometry.B1_mem_Ioo
#print axioms BanachT.Geometry.cos_B1
#print axioms BanachT.Geometry.sin_B1
#print axioms BanachT.Geometry.A1_mem_Ioo
#print axioms BanachT.Geometry.cos_A1
#print axioms BanachT.Geometry.sin_A1
#print axioms BanachT.Geometry.incidence_forward
#print axioms BanachT.Geometry.incidence_converse
#print axioms BanachT.Geometry.conjCircle_conjTranspose_mul_rowMat_row0
#print axioms BanachT.Geometry.incPoint_hermInner
#print axioms BanachT.Geometry.incPoint_height
#print axioms BanachT.Geometry.hasDerivAt_incHeight
#print axioms BanachT.Geometry.abs_deriv_incHeight_eq_sqrt_D
#print axioms BanachT.Geometry.D_ge_half
#print axioms BanachT.Geometry.hasDerivAt_B1_x
#print axioms BanachT.Geometry.deriv_B1_x
#print axioms BanachT.Geometry.hasDerivAt_A1_x
#print axioms BanachT.Geometry.deriv_A1_x
#print axioms BanachT.Geometry.hasDerivAt_deriv_B1_xy
#print axioms BanachT.Geometry.deriv_deriv_B1_xy
#print axioms BanachT.Geometry.hasDerivAt_deriv_A1_xy
#print axioms BanachT.Geometry.deriv_deriv_A1_xy
#print axioms BanachT.Geometry.D_rpow_neg_three_halves_bounds
#print axioms BanachT.Geometry.abs_kappa_le_one
#print axioms BanachT.Geometry.kappa_lipschitz
#print axioms BanachT.Geometry.kappa_shift_y
#print axioms BanachT.Geometry.abs_B1_sub_B1Til_le
#print axioms BanachT.Geometry.abs_A1_sub_A1Til_le
#print axioms BanachT.Geometry.Gamma_sub_GammaTil_l1_le

-- Section 4: Scales, freezing, block Cauchy–Schwarz, fold lemma, Proposition 4.1, Theorem A
#print axioms BanachT.ScalesAndFold.eta_pos
#print axioms BanachT.ScalesAndFold.eta_lt_one
#print axioms BanachT.ScalesAndFold.scale_ell_sq_B
#print axioms BanachT.ScalesAndFold.scale_K_ell_cube
#print axioms BanachT.ScalesAndFold.scale_ell_le
#print axioms BanachT.ScalesAndFold.scale_K_ell_div_B
#print axioms BanachT.ScalesAndFold.scale_K_div_B
#print axioms BanachT.ScalesAndFold.tsum_two_rpow_neg
#print axioms BanachT.ScalesAndFold.finset_sum_away_from_fold
#print axioms BanachT.ScalesAndFold.finset_sum_dyadic_R
#print axioms BanachT.ScalesAndFold.block_op_norm_bound
#print axioms BanachT.ScalesAndFold.block_l2_norm_bound
#print axioms BanachT.ScalesAndFold.minkowski_l2_I
#print axioms BanachT.ScalesAndFold.lem_freeze
#print axioms BanachT.ScalesAndFold.lem_rect
#print axioms BanachT.ScalesAndFold.prop_pieces_a_freq_bounds
#print axioms BanachT.ScalesAndFold.prop_pieces_a
#print axioms BanachT.ScalesAndFold.Q_fold_sub_bound
#print axioms BanachT.ScalesAndFold.lem_fold
#print axioms BanachT.ScalesAndFold.prop_pieces_b_away_freq_bounds
#print axioms BanachT.ScalesAndFold.prop_pieces_b
#print axioms BanachT.ScalesAndFold.theorem_A_T_sigma
#print axioms BanachT.ScalesAndFold.theorem_A

-- Section 5: Circle distance, commutation, dyadic Littlewood–Paley split, Corollary 1.1
#print axioms BanachT.Holder.circleDist_nonneg
#print axioms BanachT.Holder.circleDist_le_pi
#print axioms BanachT.Holder.circleDist_le_abs_sub_mul_two_pi
#print axioms BanachT.Holder.circleDist_symm
#print axioms BanachT.Holder.circleDist_add_two_pi_mul_int
#print axioms BanachT.Holder.exists_circleDist_rep
#print axioms BanachT.Holder.CircleAction.conjugacy_integral_factor
#print axioms BanachT.Holder.CircleAction.S_eq_R_comp_S0
#print axioms BanachT.Holder.CircleAction.S_eq_S0_comp_R
#print axioms BanachT.Holder.CircleAction.S_periodic
#print axioms BanachT.Holder.CircleAction.opNorm_S_sub_eq
#print axioms BanachT.Holder.dyadic_LP_split_tsum
#print axioms BanachT.Holder.dyadic_LP_split_finset
#print axioms BanachT.Holder.abs_le_pi_rpow_mul_rpow_eta
#print axioms BanachT.Holder.norm_R_sub_id_comp_S0_le
#print axioms BanachT.Holder.corollary_holder
#print axioms BanachT.Holder.theorem_A_implies_holder
#print axioms BanachT.Holder.bourgain_to_holder
