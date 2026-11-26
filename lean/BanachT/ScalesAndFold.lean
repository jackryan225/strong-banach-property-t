import BanachT.Geometry

/-!
# Scales, freezing, block Cauchy–Schwarz, the fold lemma, and Theorem A

This module formalizes Section 4 of the paper:
- Exact scale inequalities (`eq:scales`) and the exponent `η = (1/8) min(1, ε)`.
- Concrete `L²([a, b]; X)` Bochner-integral utilities: triangle inequality,
  Cauchy–Schwarz, Minkowski's integral inequality, rescaling, interval partitioning,
  and `tsum` bounds.
- $J \times J$ block Cauchy–Schwarz operator norm bound (`≤ J b_*`).
- Dyadic away-from-fold geometric sum (`∑ 2^{-hε} = 1 / (1 - 2^{-ε})`).
- Explicit `DirectionalBourgainInput` hypothesis structure (Proposition 2.4, NOT an axiom).
- Lemma 4.2 (`lem:freeze`): freezing `a, Γ` to `a_{ij}, Γ̃_{ij}` using the `O(ℓ³)` bound
  from `BanachT.Geometry`.
- Lemma 4.3 (`lem:rect`): single frozen rectangle bound.
- Lemma 4.4 (`lem:fold`): the fold lemma exposing the bilinear translation `U_{v_*}(uw)`.
- Proposition 4.1 (`prop:pieces` (a) and (b)) and Theorem A (`thm:A`) frequency-decay assembly.
-/

noncomputable section

namespace BanachT.ScalesAndFold

open Real Set MeasureTheory Filter Topology BigOperators
open BanachT.Geometry

/-! ### 1. Exact scale inequalities (`eq:scales`) and exponent `η` -/

/-- The scale parameter `J = ⌈K^{3/8}⌉`. -/
def scaleJ (K : ℝ) : ℕ := Nat.ceil (K ^ (3 / 8 : ℝ))

/-- The rectangle side length `ℓ = 1 / J`. -/
def scaleEll (K : ℝ) : ℝ := 1 / (scaleJ K : ℝ)

/-- The fold bandwidth `B = K^{7/8}`. -/
def scaleB (K : ℝ) : ℝ := K ^ (7 / 8 : ℝ)

/-- The Theorem A decay exponent `η = (1/8) min(1, ε)`. -/
def eta (ε : ℝ) : ℝ := (1 / 8 : ℝ) * min 1 ε

theorem eta_pos {ε : ℝ} (hε : 0 < ε) : 0 < eta ε := by
  unfold eta; positivity

theorem eta_le_one_eighth (ε : ℝ) : eta ε ≤ 1 / 8 := by
  unfold eta
  have h : min (1 : ℝ) ε ≤ 1 := min_le_left 1 ε
  linarith

theorem eta_lt_one (ε : ℝ) : eta ε < 1 := by
  linarith [eta_le_one_eighth ε]

theorem eta_le_eps_div_eight (ε : ℝ) : eta ε ≤ ε / 8 := by
  unfold eta
  have h : min (1 : ℝ) ε ≤ ε := min_le_right 1 ε
  linarith

theorem scaleJ_ge (K : ℝ) : K ^ (3 / 8 : ℝ) ≤ (scaleJ K : ℝ) :=
  Nat.le_ceil _

theorem scaleJ_pos {K : ℝ} (hK : 1 ≤ K) : 0 < (scaleJ K : ℝ) := by
  have h1 : (1 : ℝ) ≤ K ^ (3 / 8 : ℝ) := Real.one_le_rpow hK (by norm_num)
  linarith [scaleJ_ge K]

theorem one_le_scaleJ {K : ℝ} (hK : 1 ≤ K) : 1 ≤ scaleJ K := by
  exact_mod_cast (by
    have h1 : (1 : ℝ) ≤ K ^ (3 / 8 : ℝ) := Real.one_le_rpow hK (by norm_num)
    linarith [scaleJ_ge K] : (1 : ℝ) ≤ (scaleJ K : ℝ))

theorem scaleJ_le {K : ℝ} (hK : 1 ≤ K) : (scaleJ K : ℝ) ≤ 2 * K ^ (3 / 8 : ℝ) := by
  have h1 : (1 : ℝ) ≤ K ^ (3 / 8 : ℝ) := Real.one_le_rpow hK (by norm_num)
  have hlt : (scaleJ K : ℝ) < K ^ (3 / 8 : ℝ) + 1 := Nat.ceil_lt_add_one (by linarith)
  linarith

theorem scaleEll_pos {K : ℝ} (hK : 1 ≤ K) : 0 < scaleEll K :=
  div_pos one_pos (scaleJ_pos hK)

theorem scaleEll_le_one {K : ℝ} (hK : 1 ≤ K) : scaleEll K ≤ 1 := by
  unfold scaleEll
  rw [div_le_one (scaleJ_pos hK)]
  exact_mod_cast one_le_scaleJ hK

theorem scaleJ_mul_scaleEll {K : ℝ} (hK : 1 ≤ K) : (scaleJ K : ℝ) * scaleEll K = 1 := by
  unfold scaleEll
  exact mul_one_div_cancel (scaleJ_pos hK).ne'

theorem scaleB_pos {K : ℝ} (hK : 1 ≤ K) : 0 < scaleB K :=
  Real.rpow_pos_of_pos (by linarith) _

/-- `eq:scales` (1): `ℓ² B ≥ (1/4) K^{1/8}`. -/
theorem scale_ell_sq_B {K : ℝ} (hK : 1 ≤ K) :
    (1 / 4 : ℝ) * K ^ (1 / 8 : ℝ) ≤ (scaleEll K) ^ 2 * scaleB K := by
  have hKpos : 0 < K := by linarith
  have hJle := scaleJ_le hK
  have hJpos := scaleJ_pos hK
  have hell : (2 * K ^ (3 / 8 : ℝ))⁻¹ ≤ scaleEll K := by
    unfold scaleEll
    rw [one_div]
    exact inv_anti₀ hJpos hJle
  have hell_sq : ((2 * K ^ (3 / 8 : ℝ))⁻¹) ^ 2 ≤ (scaleEll K) ^ 2 :=
    pow_le_pow_left₀ (by positivity) hell 2
  calc
    (1 / 4 : ℝ) * K ^ (1 / 8 : ℝ)
    _ = ((2 * K ^ (3 / 8 : ℝ))⁻¹) ^ 2 * K ^ (7 / 8 : ℝ) := by
        rw [inv_pow, mul_pow, show (2 : ℝ) ^ 2 = 4 by norm_num,
          ← Real.rpow_natCast (K ^ (3 / 8 : ℝ)) 2, ← Real.rpow_mul hKpos.le]
        have h1 : (K ^ (3 / 8 * (2 : ℕ) : ℝ))⁻¹ * K ^ (7 / 8 : ℝ) = K ^ (1 / 8 : ℝ) := by
          rw [← Real.rpow_neg hKpos.le, ← Real.rpow_add hKpos]
          congr 1; norm_num
        rw [mul_inv, mul_assoc, h1]
        ring
    _ ≤ (scaleEll K) ^ 2 * scaleB K := by
        unfold scaleB
        exact mul_le_mul_of_nonneg_right hell_sq (Real.rpow_nonneg hKpos.le _)

/-- `eq:scales` (3): `ℓ ≤ K^{-3/8}`. -/
theorem scale_ell_le {K : ℝ} (hK : 1 ≤ K) :
    scaleEll K ≤ K ^ (-(3 / 8 : ℝ)) := by
  have hKpos : 0 < K := by linarith
  have hK38 : 0 < K ^ (3 / 8 : ℝ) := Real.rpow_pos_of_pos hKpos _
  unfold scaleEll
  rw [one_div, Real.rpow_neg hKpos.le]
  exact inv_anti₀ hK38 (scaleJ_ge K)

/-- `eq:scales` (2): `K ℓ³ ≤ K^{-1/8}`. -/
theorem scale_K_ell_cube {K : ℝ} (hK : 1 ≤ K) :
    K * (scaleEll K) ^ 3 ≤ K ^ (-(1 / 8 : ℝ)) := by
  have hKpos : 0 < K := by linarith
  have hcube : (scaleEll K) ^ 3 ≤ (K ^ (-(3 / 8 : ℝ))) ^ 3 :=
    pow_le_pow_left₀ (scaleEll_pos hK).le (scale_ell_le hK) 3
  calc
    K * (scaleEll K) ^ 3 ≤ K * (K ^ (-(3 / 8 : ℝ))) ^ 3 :=
      mul_le_mul_of_nonneg_left hcube hKpos.le
    _ = K ^ (-(1 / 8 : ℝ)) := by
      rw [← Real.rpow_natCast (K ^ (-(3 / 8 : ℝ))) 3, ← Real.rpow_mul hKpos.le,
        ← Real.rpow_one_add' hKpos.le]
      · congr 1; norm_num
      · norm_num

/-- `eq:scales` (4): `K ℓ / B ≤ K^{-1/4}`. -/
theorem scale_K_ell_div_B {K : ℝ} (hK : 1 ≤ K) :
    K * scaleEll K / scaleB K ≤ K ^ (-(1 / 4 : ℝ)) := by
  have hKpos : 0 < K := by linarith
  have hBpos : 0 < scaleB K := scaleB_pos hK
  calc
    K * scaleEll K / scaleB K ≤ K * K ^ (-(3 / 8 : ℝ)) / K ^ (7 / 8 : ℝ) := by
      unfold scaleB
      exact div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_left (scale_ell_le hK) hKpos.le) hBpos.le
    _ = K ^ (-(1 / 4 : ℝ)) := by
      rw [div_eq_mul_inv, ← Real.rpow_neg hKpos.le, mul_assoc, ← Real.rpow_add hKpos,
        ← Real.rpow_one_add' hKpos.le]
      · congr 1; norm_num
      · norm_num

/-- `eq:scales` (5): `K / B = K^{1/8}`. -/
theorem scale_K_div_B {K : ℝ} (hK : 1 ≤ K) :
    K / scaleB K = K ^ (1 / 8 : ℝ) := by
  have hKpos : 0 < K := by linarith
  unfold scaleB
  rw [div_eq_mul_inv, ← Real.rpow_neg hKpos.le, ← Real.rpow_one_add' hKpos.le]
  · congr 1; norm_num
  · norm_num

theorem scaleB_le_K {K : ℝ} (hK : 1 ≤ K) : scaleB K ≤ K := by
  unfold scaleB
  calc
    K ^ (7 / 8 : ℝ) ≤ K ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hK (by norm_num)
    _ = K := Real.rpow_one K

theorem scale_ell_sq_K {K : ℝ} (hK : 1 ≤ K) :
    (1 / 4 : ℝ) * K ^ (1 / 8 : ℝ) ≤ (scaleEll K) ^ 2 * K :=
  (scale_ell_sq_B hK).trans (mul_le_mul_of_nonneg_left (scaleB_le_K hK) (sq_nonneg _))

theorem rpow_neg_le_neg_eta {K a ε : ℝ} (hK : 1 ≤ K) (ha : eta ε ≤ a) :
    K ^ (-a) ≤ K ^ (-eta ε) :=
  Real.rpow_le_rpow_of_exponent_le hK (neg_le_neg ha)

theorem decay_from_ell_sq_B {K ε : ℝ} (hK : 1 ≤ K) (hε : 0 < ε) :
    ((scaleEll K) ^ 2 * scaleB K) ^ (-ε) ≤ (4 : ℝ) ^ ε * K ^ (-eta ε) := by
  have hKpos : 0 < K := by linarith
  have h1 : 0 < (1 / 4 : ℝ) * K ^ (1 / 8 : ℝ) := by positivity
  calc
    ((scaleEll K) ^ 2 * scaleB K) ^ (-ε)
    _ ≤ ((1 / 4 : ℝ) * K ^ (1 / 8 : ℝ)) ^ (-ε) :=
        Real.rpow_le_rpow_of_nonpos h1 (scale_ell_sq_B hK) (by linarith)
    _ = (1 / 4 : ℝ) ^ (-ε) * (K ^ (1 / 8 : ℝ)) ^ (-ε) :=
        Real.mul_rpow (by norm_num) (Real.rpow_nonneg hKpos.le _)
    _ = (4 : ℝ) ^ ε * K ^ (-(ε / 8)) := by
        rw [one_div, Real.inv_rpow (by norm_num : (0 : ℝ) ≤ 4), Real.rpow_neg (by norm_num),
          inv_inv, ← Real.rpow_mul hKpos.le]
        congr 2; ring
    _ ≤ (4 : ℝ) ^ ε * K ^ (-eta ε) :=
        mul_le_mul_of_nonneg_left
          (rpow_neg_le_neg_eta hK (eta_le_eps_div_eight ε)) (Real.rpow_nonneg (by norm_num) _)

theorem decay_from_one_add_ell_sq_K {K ε : ℝ} (hK : 1 ≤ K) (hε : 0 < ε) :
    (1 + (scaleEll K) ^ 2 * K) ^ (-ε) ≤ (4 : ℝ) ^ ε * K ^ (-eta ε) := by
  have hpos : 0 < (scaleEll K) ^ 2 * scaleB K :=
    mul_pos (sq_pos_of_pos (scaleEll_pos hK)) (scaleB_pos hK)
  have hle : (scaleEll K) ^ 2 * scaleB K ≤ 1 + (scaleEll K) ^ 2 * K := by
    have h := mul_le_mul_of_nonneg_left (scaleB_le_K hK) (sq_nonneg (scaleEll K))
    linarith
  exact (Real.rpow_le_rpow_of_nonpos hpos hle (by linarith)).trans (decay_from_ell_sq_B hK hε)

theorem decay_from_K_div_B {K ε : ℝ} (hK : 1 ≤ K) (hε : 0 < ε) :
    (1 + K / scaleB K) ^ (-ε) ≤ K ^ (-eta ε) := by
  have hKpos : 0 < K := by linarith
  have hpos : 0 < K ^ (1 / 8 : ℝ) := Real.rpow_pos_of_pos hKpos _
  rw [scale_K_div_B hK]
  calc
    (1 + K ^ (1 / 8 : ℝ)) ^ (-ε) ≤ (K ^ (1 / 8 : ℝ)) ^ (-ε) :=
      Real.rpow_le_rpow_of_nonpos hpos (by linarith) (by linarith)
    _ = K ^ (-(ε / 8)) := by rw [← Real.rpow_mul hKpos.le]; congr 1; ring
    _ ≤ K ^ (-eta ε) := rpow_neg_le_neg_eta hK (eta_le_eps_div_eight ε)

theorem decay_from_ell {K ε : ℝ} (hK : 1 ≤ K) :
    scaleEll K ≤ K ^ (-eta ε) :=
  (scale_ell_le hK).trans (rpow_neg_le_neg_eta hK (by linarith [eta_le_one_eighth ε]))

theorem decay_from_K_ell_cube {K ε : ℝ} (hK : 1 ≤ K) :
    K * (scaleEll K) ^ 3 ≤ K ^ (-eta ε) :=
  (scale_K_ell_cube hK).trans (rpow_neg_le_neg_eta hK (eta_le_one_eighth ε))

theorem decay_from_K_ell_div_B {K ε : ℝ} (hK : 1 ≤ K) :
    K * scaleEll K / scaleB K ≤ K ^ (-eta ε) :=
  (scale_K_ell_div_B hK).trans (rpow_neg_le_neg_eta hK (by linarith [eta_le_one_eighth ε]))

/-! ### 2. Dyadic geometric sums and $J \times J$ block Cauchy–Schwarz -/

/-- Geometric sum `∑_{h ≥ 0} (2^{-ε})^h = 1 / (1 - 2^{-ε})` for `ε > 0`. -/
theorem tsum_two_rpow_neg {ε : ℝ} (hε : 0 < ε) :
    (∑' h : ℕ, ((2 : ℝ) ^ (-ε)) ^ h) = (1 - (2 : ℝ) ^ (-ε))⁻¹ := by
  apply tsum_geometric_of_lt_one (Real.rpow_nonneg (by norm_num) _)
  rw [Real.rpow_neg (by norm_num)]
  exact inv_lt_one_of_one_lt₀ (Real.one_lt_rpow (by norm_num) hε)

theorem summable_two_rpow_neg {ε : ℝ} (hε : 0 < ε) :
    Summable (fun h : ℕ => ((2 : ℝ) ^ (-ε)) ^ h) := by
  apply summable_geometric_of_lt_one (Real.rpow_nonneg (by norm_num) _)
  rw [Real.rpow_neg (by norm_num)]
  exact inv_lt_one_of_one_lt₀ (Real.one_lt_rpow (by norm_num) hε)

theorem one_sub_two_rpow_neg_pos {ε : ℝ} (hε : 0 < ε) :
    0 < 1 - (2 : ℝ) ^ (-ε) := by
  have h : (2 : ℝ) ^ (-ε) < 1 := by
    rw [Real.rpow_neg (by norm_num)]
    exact inv_lt_one_of_one_lt₀ (Real.one_lt_rpow (by norm_num) hε)
  linarith

/-- Finite dyadic away-from-fold geometric sum:
`∑_{h < N} (1 + 2^h H₀)^{-ε} ≤ H₀^{-ε} / (1 - 2^{-ε})`. -/
theorem finset_sum_away_from_fold {ε H₀ : ℝ} (hε : 0 < ε) (hH : 0 < H₀) (N : ℕ) :
    ∑ h ∈ Finset.range N, (1 + (2 : ℝ) ^ h * H₀) ^ (-ε) ≤
      H₀ ^ (-ε) / (1 - (2 : ℝ) ^ (-ε)) := by
  have hterm : ∀ h : ℕ, (1 + (2 : ℝ) ^ h * H₀) ^ (-ε) ≤ H₀ ^ (-ε) * ((2 : ℝ) ^ (-ε)) ^ h := by
    intro h
    have h2h : 0 < (2 : ℝ) ^ h := by positivity
    calc
      (1 + (2 : ℝ) ^ h * H₀) ^ (-ε) ≤ ((2 : ℝ) ^ h * H₀) ^ (-ε) :=
        Real.rpow_le_rpow_of_nonpos (mul_pos h2h hH) (by linarith) (by linarith)
      _ = ((2 : ℝ) ^ h) ^ (-ε) * H₀ ^ (-ε) := Real.mul_rpow h2h.le hH.le
      _ = H₀ ^ (-ε) * ((2 : ℝ) ^ (-ε)) ^ h := by
        rw [mul_comm, ← Real.rpow_natCast (2 : ℝ) h, ← Real.rpow_mul (by norm_num),
          mul_comm (h : ℝ), Real.rpow_mul (by norm_num), Real.rpow_natCast]
  calc
    ∑ h ∈ Finset.range N, (1 + (2 : ℝ) ^ h * H₀) ^ (-ε)
    _ ≤ ∑ h ∈ Finset.range N, H₀ ^ (-ε) * ((2 : ℝ) ^ (-ε)) ^ h :=
        Finset.sum_le_sum (fun h _ => hterm h)
    _ = H₀ ^ (-ε) * ∑ h ∈ Finset.range N, ((2 : ℝ) ^ (-ε)) ^ h := by rw [← Finset.mul_sum]
    _ ≤ H₀ ^ (-ε) * ∑' h : ℕ, ((2 : ℝ) ^ (-ε)) ^ h := by
        gcongr
        exact (summable_two_rpow_neg hε).sum_le_tsum (Finset.range N)
          (fun h _ => pow_nonneg (Real.rpow_nonneg (by norm_num) _) _)
    _ = H₀ ^ (-ε) / (1 - (2 : ℝ) ^ (-ε)) := by
        rw [tsum_two_rpow_neg hε, div_eq_mul_inv]

/-- Finite dyadic sum over high frequency pieces `K_j = 2^j D_ψ R` in Theorem A:
`∑_{j < N} (2^j D_ψ R)^{-η} ≤ (D_ψ R)^{-η} / (1 - 2^{-η})`. -/
theorem finset_sum_dyadic_R {η Dψ R : ℝ} (hη : 0 < η) (hD : 0 < Dψ) (hR : 0 < R) (N : ℕ) :
    ∑ j ∈ Finset.range N, ((2 : ℝ) ^ j * Dψ * R) ^ (-η) ≤
      (Dψ * R) ^ (-η) / (1 - (2 : ℝ) ^ (-η)) := by
  have hDR : 0 < Dψ * R := mul_pos hD hR
  have hterm : ∀ j : ℕ, ((2 : ℝ) ^ j * Dψ * R) ^ (-η) = (Dψ * R) ^ (-η) * ((2 : ℝ) ^ (-η)) ^ j := by
    intro j
    have h2j : 0 < (2 : ℝ) ^ j := by positivity
    rw [mul_assoc, Real.mul_rpow h2j.le hDR.le, mul_comm,
      ← Real.rpow_natCast (2 : ℝ) j, ← Real.rpow_mul (by norm_num),
      mul_comm (j : ℝ), Real.rpow_mul (by norm_num), Real.rpow_natCast]
  calc
    ∑ j ∈ Finset.range N, ((2 : ℝ) ^ j * Dψ * R) ^ (-η)
    _ = (Dψ * R) ^ (-η) * ∑ j ∈ Finset.range N, ((2 : ℝ) ^ (-η)) ^ j := by
        simp_rw [hterm, ← Finset.mul_sum]
    _ ≤ (Dψ * R) ^ (-η) * ∑' j : ℕ, ((2 : ℝ) ^ (-η)) ^ j := by
        gcongr
        exact (summable_two_rpow_neg hη).sum_le_tsum (Finset.range N)
          (fun j _ => pow_nonneg (Real.rpow_nonneg (by norm_num) _) _)
    _ = (Dψ * R) ^ (-η) / (1 - (2 : ℝ) ^ (-η)) := by
        rw [tsum_two_rpow_neg hη, div_eq_mul_inv]

/-- Cauchy–Schwarz on `Fin J`: `(∑ i, a_i)² ≤ J * ∑ i, a_i²`. -/
theorem sq_sum_le_card_mul_sum_sq {J : ℕ} (a : Fin J → ℝ) :
    (∑ i : Fin J, a i) ^ 2 ≤ (J : ℝ) * ∑ i : Fin J, a i ^ 2 := by
  have h := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin J)) (fun _ => (1 : ℝ)) a
  simpa using h

/-- $J \times J$ block operator norm bound via Cauchy–Schwarz (Section 4.2, lines 695–698):
if each block `(i, j)` satisfies `‖B_{ij}‖ ≤ b_* * a_i`, then
`√(∑_j ‖∑_i B_{ij}‖²) ≤ (J * b_*) * √(∑_i a_i²)`. -/
theorem block_op_norm_bound {Y : Type*} [SeminormedAddCommGroup Y]
    {J : ℕ} {b_star : ℝ} (hb : 0 ≤ b_star) (a : Fin J → ℝ)
    (B : Fin J → Fin J → Y) (hB : ∀ i j, ‖B i j‖ ≤ b_star * a i) :
    Real.sqrt (∑ j : Fin J, ‖∑ i : Fin J, B i j‖ ^ 2) ≤
      (J : ℝ) * b_star * Real.sqrt (∑ i : Fin J, a i ^ 2) := by
  have hcs : (∑ i : Fin J, a i) ^ 2 ≤ (J : ℝ) * ∑ i : Fin J, a i ^ 2 :=
    sq_sum_le_card_mul_sum_sq a
  have hrow : ∀ j : Fin J, ‖∑ i : Fin J, B i j‖ ^ 2 ≤ (b_star * ∑ i : Fin J, a i) ^ 2 := by
    intro j
    have h1 : ‖∑ i : Fin J, B i j‖ ≤ b_star * ∑ i : Fin J, a i := by
      calc
        ‖∑ i : Fin J, B i j‖ ≤ ∑ i : Fin J, ‖B i j‖ := norm_sum_le _ _
        _ ≤ ∑ i : Fin J, b_star * a i := Finset.sum_le_sum (fun i _ => hB i j)
        _ = b_star * ∑ i : Fin J, a i := by rw [← Finset.mul_sum]
    exact pow_le_pow_left₀ (norm_nonneg _) h1 2
  have hsum : ∑ j : Fin J, ‖∑ i : Fin J, B i j‖ ^ 2 ≤
      ((J : ℝ) * b_star) ^ 2 * ∑ i : Fin J, a i ^ 2 := by
    calc
      ∑ j : Fin J, ‖∑ i : Fin J, B i j‖ ^ 2
      _ ≤ ∑ _j : Fin J, (b_star * ∑ i : Fin J, a i) ^ 2 :=
          Finset.sum_le_sum (fun j _ => hrow j)
      _ = (J : ℝ) * (b_star ^ 2 * (∑ i : Fin J, a i) ^ 2) := by simp [mul_pow]
      _ ≤ (J : ℝ) * (b_star ^ 2 * ((J : ℝ) * ∑ i : Fin J, a i ^ 2)) := by gcongr
      _ = ((J : ℝ) * b_star) ^ 2 * ∑ i : Fin J, a i ^ 2 := by ring
  calc
    Real.sqrt (∑ j : Fin J, ‖∑ i : Fin J, B i j‖ ^ 2)
    _ ≤ Real.sqrt (((J : ℝ) * b_star) ^ 2 * ∑ i : Fin J, a i ^ 2) := Real.sqrt_le_sqrt hsum
    _ = (J : ℝ) * b_star * Real.sqrt (∑ i : Fin J, a i ^ 2) := by
        rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (by positivity)]

/-- Real-valued $J \times J$ block Cauchy–Schwarz bound for `L²`-norms on subintervals. -/
theorem block_l2_norm_bound {J : ℕ} {b_star : ℝ} (hb : 0 ≤ b_star)
    (a c : Fin J → ℝ) (hc : ∀ j, 0 ≤ c j)
    (hrow : ∀ j, c j ≤ b_star * ∑ i : Fin J, a i) :
    Real.sqrt (∑ j : Fin J, c j ^ 2) ≤
      (J : ℝ) * b_star * Real.sqrt (∑ i : Fin J, a i ^ 2) := by
  have hcs : (∑ i : Fin J, a i) ^ 2 ≤ (J : ℝ) * ∑ i : Fin J, a i ^ 2 :=
    sq_sum_le_card_mul_sum_sq a
  have hsum : ∑ j : Fin J, c j ^ 2 ≤ ((J : ℝ) * b_star) ^ 2 * ∑ i : Fin J, a i ^ 2 := by
    calc
      ∑ j : Fin J, c j ^ 2
      _ ≤ ∑ _j : Fin J, (b_star * ∑ i : Fin J, a i) ^ 2 :=
          Finset.sum_le_sum (fun j _ => pow_le_pow_left₀ (hc j) (hrow j) 2)
      _ = (J : ℝ) * (b_star ^ 2 * (∑ i : Fin J, a i) ^ 2) := by simp [mul_pow]
      _ ≤ (J : ℝ) * (b_star ^ 2 * ((J : ℝ) * ∑ i : Fin J, a i ^ 2)) := by gcongr
      _ = ((J : ℝ) * b_star) ^ 2 * ∑ i : Fin J, a i ^ 2 := by ring
  calc
    Real.sqrt (∑ j : Fin J, c j ^ 2)
    _ ≤ Real.sqrt (((J : ℝ) * b_star) ^ 2 * ∑ i : Fin J, a i ^ 2) := Real.sqrt_le_sqrt hsum
    _ = (J : ℝ) * b_star * Real.sqrt (∑ i : Fin J, a i ^ 2) := by
        rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (by positivity)]

/-! ### 3. Concrete Bochner `L²([a, b]; X)` norm utilities -/

section L2Utils

/-- Concrete `L²([a, b]; X)` norm `√(∫_a^b ‖F(x)‖² dx)`. -/
def l2Norm {X : Type*} [NormedAddCommGroup X] (a b : ℝ) (F : ℝ → X) : ℝ :=
  Real.sqrt (∫ x in a..b, ‖F x‖ ^ 2)

theorem l2Norm_nonneg {X : Type*} [NormedAddCommGroup X] (a b : ℝ) (F : ℝ → X) :
    0 ≤ l2Norm a b F :=
  Real.sqrt_nonneg _

theorem l2Norm_sq {X : Type*} [NormedAddCommGroup X] {a b : ℝ} (hab : a ≤ b) (F : ℝ → X) :
    (l2Norm a b F) ^ 2 = ∫ x in a..b, ‖F x‖ ^ 2 := by
  unfold l2Norm
  exact Real.sq_sqrt (intervalIntegral.integral_nonneg hab (fun x _ => sq_nonneg _))

theorem l2Norm_congr {X : Type*} [NormedAddCommGroup X] {a b : ℝ} (hab : a ≤ b) {F G : ℝ → X}
    (h : ∀ x ∈ Icc a b, ‖F x‖ = ‖G x‖) :
    l2Norm a b F = l2Norm a b G := by
  unfold l2Norm
  congr 1
  apply intervalIntegral.integral_congr
  intro x hx
  rw [uIcc_of_le hab] at hx
  dsimp only
  rw [h x hx]

theorem l2Norm_const_smul {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]
    (a b : ℝ) (c : ℂ) (F : ℝ → X) :
    l2Norm a b (fun x => c • F x) = ‖c‖ * l2Norm a b F := by
  unfold l2Norm
  have h : (fun x => ‖c • F x‖ ^ 2) = fun x => ‖c‖ ^ 2 * ‖F x‖ ^ 2 := by
    funext x; rw [norm_smul, mul_pow]
  rw [h, intervalIntegral.integral_const_mul, Real.sqrt_mul (sq_nonneg _),
    Real.sqrt_sq (norm_nonneg _)]

/-- Parameter continuity of a Bochner integral over `[a, b]` when `K` is jointly continuous
on `[a, b] × [c, d]`. -/
theorem continuousOn_intervalIntegral {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] {a b c d : ℝ} (hab : a ≤ b) {K : ℝ → ℝ → E}
    (hK : ContinuousOn (fun p : ℝ × ℝ => K p.1 p.2) (Icc a b ×ˢ Icc c d)) :
    ContinuousOn (fun y => ∫ x in a..b, K x y) (Icc c d) := by
  have hcomp : IsCompact (Icc a b ×ˢ Icc c d) := isCompact_Icc.prod isCompact_Icc
  have huc := hcomp.uniformContinuousOn_of_continuous hK
  rw [Metric.uniformContinuousOn_iff] at huc
  intro y hy
  rw [ContinuousWithinAt, Metric.tendsto_nhdsWithin_nhds]
  intro ε hε
  have hden : 0 < b - a + 1 := by linarith
  obtain ⟨δ, hδ, hdist⟩ := huc (ε / (b - a + 1)) (div_pos hε hden)
  refine ⟨δ, hδ, fun z hz hzy => ?_⟩
  have huab : uIcc a b = Icc a b := uIcc_of_le hab
  have hKz : ContinuousOn (fun x => K x z) (Icc a b) :=
    hK.comp (continuousOn_id.prodMk continuousOn_const) (fun x hx => ⟨hx, hz⟩)
  have hKy : ContinuousOn (fun x => K x y) (Icc a b) :=
    hK.comp (continuousOn_id.prodMk continuousOn_const) (fun x hx => ⟨hx, hy⟩)
  rw [dist_eq_norm, ← intervalIntegral.integral_sub
    (hKz.mono (by rw [huab])).intervalIntegrable (hKy.mono (by rw [huab])).intervalIntegrable]
  have hpt : ∀ x ∈ uIoc a b, ‖K x z - K x y‖ ≤ ε / (b - a + 1) := by
    intro x hx
    rw [uIoc_of_le hab] at hx
    have hxI : x ∈ Icc a b := Ioc_subset_Icc_self hx
    have hd : dist (x, z) (x, y) < δ := by
      rw [Prod.dist_eq, dist_self, max_eq_right dist_nonneg]; exact hzy
    exact le_of_lt (by simpa [dist_eq_norm] using hdist (x, z) ⟨hxI, hz⟩ (x, y) ⟨hxI, hy⟩ hd)
  have hbd := intervalIntegral.norm_integral_le_of_norm_le_const hpt
  rw [abs_of_nonneg (by linarith : 0 ≤ b - a)] at hbd
  calc
    ‖∫ x in a..b, (K x z - K x y)‖ ≤ ε / (b - a + 1) * (b - a) := hbd
    _ < ε / (b - a + 1) * (b - a + 1) := by gcongr; linarith
    _ = ε := div_mul_cancel₀ ε hden.ne'

/-- Cauchy–Schwarz for nonnegative continuous real functions on `[a, b]`. -/
theorem intervalIntegral_mul_le_sqrt {a b : ℝ} (hab : a ≤ b) {f g : ℝ → ℝ}
    (hf : ContinuousOn f (Icc a b)) (hg : ContinuousOn g (Icc a b))
    (hf0 : ∀ x ∈ Icc a b, 0 ≤ f x) (hg0 : ∀ x ∈ Icc a b, 0 ≤ g x) :
    ∫ x in a..b, f x * g x ≤
      Real.sqrt (∫ x in a..b, f x ^ 2) * Real.sqrt (∫ x in a..b, g x ^ 2) := by
  have hint_f2 : IntervalIntegrable (fun x => f x ^ 2) volume a b :=
    ((hf.pow 2).mono (by rw [uIcc_of_le hab])).intervalIntegrable
  have hint_g2 : IntervalIntegrable (fun x => g x ^ 2) volume a b :=
    ((hg.pow 2).mono (by rw [uIcc_of_le hab])).intervalIntegrable
  have hint_fg : IntervalIntegrable (fun x => f x * g x) volume a b :=
    ((hf.mul hg).mono (by rw [uIcc_of_le hab])).intervalIntegrable
  set A := ∫ x in a..b, f x ^ 2
  set B := ∫ x in a..b, g x ^ 2
  set C := ∫ x in a..b, f x * g x
  have hA : 0 ≤ A := intervalIntegral.integral_nonneg hab (fun x _ => sq_nonneg _)
  have hB : 0 ≤ B := intervalIntegral.integral_nonneg hab (fun x _ => sq_nonneg _)
  have hC : 0 ≤ C :=
    intervalIntegral.integral_nonneg hab (fun x hx => mul_nonneg (hf0 x hx) (hg0 x hx))
  have hquad : ∀ t : ℝ, 0 ≤ t ^ 2 * A + 2 * t * C + B := by
    intro t
    have hpt : ∀ x ∈ Icc a b, 0 ≤ t ^ 2 * f x ^ 2 + 2 * t * (f x * g x) + g x ^ 2 := by
      intro x _; nlinarith [sq_nonneg (t * f x + g x)]
    have h1 : 0 ≤ ∫ x in a..b, (t ^ 2 * f x ^ 2 + 2 * t * (f x * g x) + g x ^ 2) :=
      intervalIntegral.integral_nonneg hab hpt
    have h2 : ∫ x in a..b, (t ^ 2 * f x ^ 2 + 2 * t * (f x * g x) + g x ^ 2) =
        t ^ 2 * A + 2 * t * C + B := by
      rw [intervalIntegral.integral_add ((hint_f2.const_mul _).add (hint_fg.const_mul _)) hint_g2,
        intervalIntegral.integral_add (hint_f2.const_mul _) (hint_fg.const_mul _),
        intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]
    linarith
  have hdisc : C ^ 2 ≤ A * B := by
    by_cases hA0 : A = 0
    · by_contra hgt
      have hgt' : A * B < C ^ 2 := lt_of_not_ge hgt
      rw [hA0, zero_mul] at hgt'
      have hCpos : 0 < C := by nlinarith
      have hbad := hquad (-(B + 1) / (2 * C))
      rw [hA0, mul_zero, zero_add] at hbad
      have hsimp : 2 * (-(B + 1) / (2 * C)) * C + B = -1 := by field_simp [hCpos.ne']; ring
      linarith
    · have hApos : 0 < A := lt_of_le_of_ne hA (Ne.symm hA0)
      have hmin := hquad (-C / A)
      have hsimp : (-C / A) ^ 2 * A + 2 * (-C / A) * C + B = (A * B - C ^ 2) / A := by
        field_simp [hApos.ne']; ring
      rw [hsimp, div_nonneg_iff] at hmin
      rcases hmin with ⟨h1, _⟩ | ⟨_, h2⟩ <;> linarith
  calc
    C = Real.sqrt (C ^ 2) := (Real.sqrt_sq hC).symm
    _ ≤ Real.sqrt (A * B) := Real.sqrt_le_sqrt hdisc
    _ = Real.sqrt A * Real.sqrt B := Real.sqrt_mul hA B

/-- `L¹ ≤ √(b - a) L²` on `[a, b]` via Cauchy–Schwarz. -/
theorem integral_norm_le_sqrt_len_mul_l2Norm {X : Type*} [NormedAddCommGroup X]
    {a b : ℝ} (hab : a ≤ b) {F : ℝ → X} (hF : ContinuousOn F (Icc a b)) :
    ∫ x in a..b, ‖F x‖ ≤ Real.sqrt (b - a) * l2Norm a b F := by
  have hcs := intervalIntegral_mul_le_sqrt hab continuousOn_const hF.norm
    (fun _ _ => zero_le_one) (fun _ _ => norm_nonneg _)
  have h1 : ∫ x in a..b, (1 : ℝ) ^ 2 = b - a := by simp
  have h2 : (fun x => (1 : ℝ) * ‖F x‖) = (fun x => ‖F x‖) := by funext x; ring
  rw [h2, h1] at hcs
  exact hcs

/-- Triangle inequality for `l2Norm` on `[a, b]`. -/
theorem l2Norm_add_le {X : Type*} [NormedAddCommGroup X]
    {a b : ℝ} (hab : a ≤ b) {F G : ℝ → X}
    (hF : ContinuousOn F (Icc a b)) (hG : ContinuousOn G (Icc a b)) :
    l2Norm a b (fun x => F x + G x) ≤ l2Norm a b F + l2Norm a b G := by
  have hintF2 : IntervalIntegrable (fun x => ‖F x‖ ^ 2) volume a b :=
    ((hF.norm.pow 2).mono (by rw [uIcc_of_le hab])).intervalIntegrable
  have hintG2 : IntervalIntegrable (fun x => ‖G x‖ ^ 2) volume a b :=
    ((hG.norm.pow 2).mono (by rw [uIcc_of_le hab])).intervalIntegrable
  have hintFG : IntervalIntegrable (fun x => ‖F x‖ * ‖G x‖) volume a b :=
    ((hF.norm.mul hG.norm).mono (by rw [uIcc_of_le hab])).intervalIntegrable
  have hintSum2 : IntervalIntegrable (fun x => ‖F x + G x‖ ^ 2) volume a b :=
    (((hF.add hG).norm.pow 2).mono (by rw [uIcc_of_le hab])).intervalIntegrable
  have hcs : ∫ x in a..b, ‖F x‖ * ‖G x‖ ≤ l2Norm a b F * l2Norm a b G :=
    intervalIntegral_mul_le_sqrt hab hF.norm hG.norm
      (fun _ _ => norm_nonneg _) (fun _ _ => norm_nonneg _)
  have hpt : ∀ x ∈ Icc a b, ‖F x + G x‖ ^ 2 ≤ ‖F x‖ ^ 2 + 2 * (‖F x‖ * ‖G x‖) + ‖G x‖ ^ 2 := by
    intro x _
    have htri : ‖F x + G x‖ ≤ ‖F x‖ + ‖G x‖ := norm_add_le _ _
    nlinarith [norm_nonneg (F x + G x), norm_nonneg (F x), norm_nonneg (G x)]
  have hint_le : ∫ x in a..b, ‖F x + G x‖ ^ 2 ≤
      ∫ x in a..b, (‖F x‖ ^ 2 + 2 * (‖F x‖ * ‖G x‖) + ‖G x‖ ^ 2) :=
    intervalIntegral.integral_mono_on hab hintSum2
      ((hintF2.add (hintFG.const_mul 2)).add hintG2) hpt
  have hsplit : ∫ x in a..b, (‖F x‖ ^ 2 + 2 * (‖F x‖ * ‖G x‖) + ‖G x‖ ^ 2) =
      (l2Norm a b F) ^ 2 + 2 * (∫ x in a..b, ‖F x‖ * ‖G x‖) + (l2Norm a b G) ^ 2 := by
    rw [intervalIntegral.integral_add (hintF2.add (hintFG.const_mul 2)) hintG2,
      intervalIntegral.integral_add hintF2 (hintFG.const_mul 2),
      intervalIntegral.integral_const_mul, l2Norm_sq hab F, l2Norm_sq hab G]
  have hsq_le : (l2Norm a b (fun x => F x + G x)) ^ 2 ≤ (l2Norm a b F + l2Norm a b G) ^ 2 := by
    rw [l2Norm_sq hab]
    calc
      ∫ x in a..b, ‖F x + G x‖ ^ 2
      _ ≤ (l2Norm a b F) ^ 2 + 2 * (∫ x in a..b, ‖F x‖ * ‖G x‖) + (l2Norm a b G) ^ 2 := by
          linarith
      _ ≤ (l2Norm a b F) ^ 2 + 2 * (l2Norm a b F * l2Norm a b G) + (l2Norm a b G) ^ 2 := by
          linarith
      _ = (l2Norm a b F + l2Norm a b G) ^ 2 := by ring
  nlinarith [l2Norm_nonneg a b (fun x => F x + G x), l2Norm_nonneg a b F, l2Norm_nonneg a b G]

theorem l2Norm_sub_le {X : Type*} [NormedAddCommGroup X]
    {a b : ℝ} (hab : a ≤ b) {F G : ℝ → X}
    (hF : ContinuousOn F (Icc a b)) (hG : ContinuousOn G (Icc a b)) :
    l2Norm a b (fun x => F x - G x) ≤ l2Norm a b F + l2Norm a b G := by
  have h := l2Norm_add_le hab hF hG.neg
  have h1 : (fun x => F x - G x) = fun x => F x + (-G x) := by funext x; rw [sub_eq_add_neg]
  have h2 : l2Norm a b (fun x => -G x) = l2Norm a b G :=
    l2Norm_congr hab (fun x _ => norm_neg _)
  rw [h1, ← h2]
  exact h

/-- Finite sum triangle inequality for `l2Norm` on `[a, b]`. -/
theorem l2Norm_sum_le {X : Type*} [NormedAddCommGroup X]
    {ι : Type*} {a b : ℝ} (hab : a ≤ b) (s : Finset ι)
    (F : ι → ℝ → X) (hF : ∀ i ∈ s, ContinuousOn (F i) (Icc a b)) :
    l2Norm a b (fun x => ∑ i ∈ s, F i x) ≤ ∑ i ∈ s, l2Norm a b (F i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [l2Norm]
  | @insert k s hk ih =>
    have hFk : ContinuousOn (F k) (Icc a b) := hF k (Finset.mem_insert_self k s)
    have hFs : ∀ i ∈ s, ContinuousOn (F i) (Icc a b) :=
      fun i hi => hF i (Finset.mem_insert_of_mem hi)
    have hFsum : ContinuousOn (fun x => ∑ i ∈ s, F i x) (Icc a b) :=
      continuousOn_finsetSum s (fun i hi => hFs i hi)
    have h1 : (fun x => ∑ i ∈ insert k s, F i x) = fun x => F k x + ∑ i ∈ s, F i x := by
      funext x; exact Finset.sum_insert hk
    rw [h1, Finset.sum_insert hk]
    exact (l2Norm_add_le hab hFk hFsum).trans (add_le_add le_rfl (ih hFs))

/-- Pointwise bound on `[a, b]` implies `l2Norm` bound. -/
theorem l2Norm_le_of_pointwise_le {X : Type*} [NormedAddCommGroup X]
    {a b M : ℝ} (hab : a ≤ b) (hM : 0 ≤ M)
    {F : ℝ → X} (hF : ContinuousOn F (Icc a b)) (hpt : ∀ x ∈ Icc a b, ‖F x‖ ≤ M) :
    l2Norm a b F ≤ Real.sqrt (b - a) * M := by
  have hint : IntervalIntegrable (fun x => ‖F x‖ ^ 2) volume a b :=
    ((hF.norm.pow 2).mono (by rw [uIcc_of_le hab])).intervalIntegrable
  have hle : ∫ x in a..b, ‖F x‖ ^ 2 ≤ (b - a) * M ^ 2 := by
    calc
      ∫ x in a..b, ‖F x‖ ^ 2 ≤ ∫ _x in a..b, M ^ 2 :=
        intervalIntegral.integral_mono_on hab hint intervalIntegrable_const
          (fun x hx => pow_le_pow_left₀ (norm_nonneg _) (hpt x hx) 2)
      _ = (b - a) * M ^ 2 := by simp
  calc
    l2Norm a b F ≤ Real.sqrt ((b - a) * M ^ 2) := Real.sqrt_le_sqrt hle
    _ = Real.sqrt (b - a) * M := by
        rw [Real.sqrt_mul (by linarith), Real.sqrt_sq hM]

/-- Rescaling identity: `∫_{x₀}^{x₀ + ℓ} f(x) dx = ℓ ∫_0^1 f(x₀ + ℓ u) du`. -/
theorem intervalIntegral_affine_unit {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (x₀ ℓ : ℝ) (f : ℝ → E) :
    ∫ x in x₀..(x₀ + ℓ), f x = ℓ • ∫ u in (0 : ℝ)..1, f (x₀ + ℓ * u) := by
  by_cases hℓ : ℓ = 0
  · subst hℓ; simp
  · have h := intervalIntegral.integral_comp_mul_add (a := (0 : ℝ)) (b := 1)
      (c := ℓ) (d := x₀) (f := f) hℓ
    have h1 : (fun x => f (ℓ * x + x₀)) = (fun u => f (x₀ + ℓ * u)) := by
      funext u; rw [add_comm]
    rw [h1, mul_zero, zero_add, mul_one, add_comm ℓ x₀] at h
    rw [h, smul_smul, mul_inv_cancel₀ hℓ, one_smul]

/-- Rescaling for `l2Norm`: `l2Norm x₀ (x₀ + ℓ) F = √ℓ * l2Norm 0 1 (fun u => F (x₀ + ℓ u))`. -/
theorem l2Norm_affine_unit {X : Type*} [NormedAddCommGroup X]
    {x₀ ℓ : ℝ} (hℓ : 0 ≤ ℓ) (F : ℝ → X) :
    l2Norm x₀ (x₀ + ℓ) F = Real.sqrt ℓ * l2Norm 0 1 (fun u => F (x₀ + ℓ * u)) := by
  unfold l2Norm
  rw [intervalIntegral_affine_unit x₀ ℓ (fun x => ‖F x‖ ^ 2), smul_eq_mul, Real.sqrt_mul hℓ]

/-- Shift identity: `∫_{-1/2}^{1/2} f(y) dy = ∫_0^1 f(-1/2 + w) dw`. -/
theorem intervalIntegral_I_eq_unit {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : ℝ → E) :
    ∫ y in (-(1 / 2 : ℝ))..(1 / 2 : ℝ), f y = ∫ w in (0 : ℝ)..1, f (-(1 / 2 : ℝ) + w) := by
  have h := intervalIntegral_affine_unit (-(1 / 2 : ℝ)) 1 f
  have h1 : -(1 / 2 : ℝ) + 1 = 1 / 2 := by norm_num
  simp only [h1, one_mul, one_smul] at h
  exact h

theorem l2Norm_I_eq_unit {X : Type*} [NormedAddCommGroup X] (F : ℝ → X) :
    l2Norm (-(1 / 2 : ℝ)) (1 / 2) F = l2Norm 0 1 (fun w => F (-(1 / 2 : ℝ) + w)) := by
  unfold l2Norm
  rw [intervalIntegral_I_eq_unit]

/-- Minkowski's integral inequality for `L²` on `I × I = [-1/2, 1/2]²` (Fubini + Cauchy–Schwarz). -/
theorem minkowski_l2_I {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
    {K : ℝ → ℝ → X}
    (hK : ContinuousOn (fun p : ℝ × ℝ => K p.1 p.2) (I_set ×ˢ I_set)) :
    l2Norm (-(1 / 2 : ℝ)) (1 / 2) (fun y => ∫ x in (-(1 / 2 : ℝ))..(1 / 2), K x y) ≤
      ∫ x in (-(1 / 2 : ℝ))..(1 / 2), l2Norm (-(1 / 2 : ℝ)) (1 / 2) (fun y => K x y) := by
  set a : ℝ := -(1 / 2 : ℝ)
  set b : ℝ := 1 / 2
  have hab : a ≤ b := by norm_num [a, b]
  have huI : uIcc a b = I_set := by rw [uIcc_of_le hab]; rfl
  let f : ℝ → ℝ → ℝ := fun x y => ‖K x y‖
  let g : ℝ → ℝ := fun y => ∫ x in a..b, f x y
  let L : ℝ → ℝ := fun x => l2Norm a b (fun y => K x y)
  have hf_cont : ContinuousOn (fun p : ℝ × ℝ => f p.1 p.2) (I_set ×ˢ I_set) := hK.norm
  have hf_y : ∀ x ∈ I_set, ContinuousOn (fun y => f x y) I_set := fun x hx =>
    hf_cont.comp (continuousOn_const.prodMk continuousOn_id) (fun y hy => ⟨hx, hy⟩)
  have hcont_intK : ContinuousOn (fun y => ∫ x in a..b, K x y) I_set :=
    continuousOn_intervalIntegral hab hK
  have hcont_g : ContinuousOn g I_set := continuousOn_intervalIntegral hab hf_cont
  have hswap_maps : MapsTo Prod.swap (I_set ×ˢ I_set) (I_set ×ˢ I_set) :=
    fun p hp => ⟨hp.2, hp.1⟩
  have hK2_cont : ContinuousOn (fun p : ℝ × ℝ => f p.2 p.1 ^ 2) (I_set ×ˢ I_set) :=
    (hf_cont.comp continuous_swap.continuousOn hswap_maps).pow 2
  have hcont_L : ContinuousOn L I_set :=
    (continuousOn_intervalIntegral (K := fun y x => f x y ^ 2) hab hK2_cont).sqrt
  -- Step 1: ‖∫_I K(x, y) dx‖² ≤ g(y)²
  have hstep1 : ∫ y in a..b, ‖∫ x in a..b, K x y‖ ^ 2 ≤ ∫ y in a..b, g y ^ 2 := by
    apply intervalIntegral.integral_mono_on hab
      ((hcont_intK.norm.pow 2).mono (by rw [huI])).intervalIntegrable
      ((hcont_g.pow 2).mono (by rw [huI])).intervalIntegrable
    intro y _
    exact pow_le_pow_left₀ (norm_nonneg _)
      (intervalIntegral.norm_integral_le_integral_norm hab) 2
  -- Step 2: Fubini on μ = volume.restrict I_set
  set μ : Measure ℝ := volume.restrict I_set
  have hmu : ∀ h : ℝ → ℝ, ∫ t in a..b, h t = ∫ t, h t ∂μ := fun h => by
    rw [intervalIntegral.integral_of_le hab,
      MeasureTheory.setIntegral_congr_set MeasureTheory.Ioc_ae_eq_Icc]
    rfl
  have hprod_eq : μ.prod μ = (volume.prod volume).restrict (I_set ×ˢ I_set) :=
    MeasureTheory.Measure.prod_restrict I_set I_set
  have hfg_cont : ContinuousOn (fun p : ℝ × ℝ => f p.2 p.1 * g p.1) (I_set ×ˢ I_set) :=
    (hf_cont.comp continuous_swap.continuousOn hswap_maps).mul
      (hcont_g.comp continuousOn_fst (fun _ hp => hp.1))
  have hint_prod : Integrable (fun p : ℝ × ℝ => f p.2 p.1 * g p.1) (μ.prod μ) := by
    rw [hprod_eq]
    exact hfg_cont.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)
  have hfubini : ∫ y in a..b, g y ^ 2 = ∫ x in a..b, ∫ y in a..b, f x y * g y := by
    have h1 : ∀ y, g y ^ 2 = ∫ x in a..b, f x y * g y := fun y => by
      rw [sq, intervalIntegral.integral_mul_const]
    simp_rw [h1, hmu]
    exact MeasureTheory.integral_integral_swap hint_prod
  -- Step 3: Cauchy–Schwarz in y for each x ∈ I_set
  set G : ℝ := Real.sqrt (∫ y in a..b, g y ^ 2)
  have hG0 : 0 ≤ G := Real.sqrt_nonneg _
  have hG2 : G ^ 2 = ∫ y in a..b, g y ^ 2 :=
    Real.sq_sqrt (intervalIntegral.integral_nonneg hab (fun _ _ => sq_nonneg _))
  have hcs_x : ∀ x ∈ I_set, ∫ y in a..b, f x y * g y ≤ L x * G := by
    intro x hx
    exact intervalIntegral_mul_le_sqrt hab (hf_y x hx) hcont_g
      (fun _ _ => norm_nonneg _)
      (fun _ _ => intervalIntegral.integral_nonneg hab (fun _ _ => norm_nonneg _))
  have hcont_inner : ContinuousOn (fun x => ∫ y in a..b, f x y * g y) I_set :=
    continuousOn_intervalIntegral (K := fun y x => f x y * g y) hab hfg_cont
  have hG_sq_le : G ^ 2 ≤ (∫ x in a..b, L x) * G := by
    calc
      G ^ 2 = ∫ x in a..b, ∫ y in a..b, f x y * g y := by rw [hG2, hfubini]
      _ ≤ ∫ x in a..b, L x * G :=
          intervalIntegral.integral_mono_on hab
            (hcont_inner.mono (by rw [huI])).intervalIntegrable
            ((hcont_L.mul continuousOn_const).mono (by rw [huI])).intervalIntegrable hcs_x
      _ = (∫ x in a..b, L x) * G := intervalIntegral.integral_mul_const G L
  have hG_le : G ≤ ∫ x in a..b, L x := by
    by_cases hGpos : G = 0
    · rw [hGpos]; exact intervalIntegral.integral_nonneg hab (fun x _ => l2Norm_nonneg _ _ _)
    · have hpos : 0 < G := lt_of_le_of_ne hG0 (Ne.symm hGpos)
      nlinarith
  exact (Real.sqrt_le_sqrt hstep1).trans hG_le

/-- Splitting an integral over `ℝ` into `∑' j : ℤ, ∫_0^1 f(j + u) du`. -/
theorem integral_eq_tsum_unit_intervals {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] {f : ℝ → E} (hf : Integrable f volume) :
    ∫ s : ℝ, f s = ∑' j : ℤ, ∫ u in (0 : ℝ)..1, f ((j : ℝ) + u) := by
  have huniv : (⋃ j : ℤ, Ico (j : ℝ) ((j : ℝ) + 1)) = Set.univ := by
    ext x
    simp only [mem_iUnion, mem_Ico, mem_univ, iff_true]
    exact ⟨Int.floor x, Int.floor_le x, Int.lt_floor_add_one x⟩
  have hdisj : Pairwise (Function.onFun Disjoint (fun j : ℤ => Ico (j : ℝ) ((j : ℝ) + 1))) := by
    intro i j hij
    rw [Function.onFun, Set.disjoint_left]
    intro x hxi hxj
    rcases lt_or_gt_of_ne hij with hlt | hgt
    · have hle : (i : ℝ) + 1 ≤ (j : ℝ) := by exact_mod_cast Int.add_one_le_iff.mpr hlt
      linarith [hxi.2, hxj.1]
    · have hle : (j : ℝ) + 1 ≤ (i : ℝ) := by exact_mod_cast Int.add_one_le_iff.mpr hgt
      linarith [hxj.2, hxi.1]
  have h1 : ∫ s : ℝ, f s = ∑' j : ℤ, ∫ s in Ico (j : ℝ) ((j : ℝ) + 1), f s := by
    rw [← MeasureTheory.setIntegral_univ, ← huniv]
    exact MeasureTheory.integral_iUnion (fun _ => measurableSet_Ico) hdisj hf.integrableOn
  rw [h1]
  congr 1
  funext j
  rw [MeasureTheory.integral_Ico_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le (by linarith : (j : ℝ) ≤ (j : ℝ) + 1)]
  have hshift := intervalIntegral.integral_comp_add_left f (j : ℝ) (a := (0 : ℝ)) (b := 1)
  simp [hshift]

/-- `tsum` triangle inequality in `l2Norm 0 1` via Weierstrass M-test. -/
theorem l2Norm_tsum_le {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X] [CompleteSpace X]
    {g : ℤ → ℝ → X} {M L : ℤ → ℝ}
    (hg_cont : ∀ j : ℤ, ContinuousOn (g j) (Icc 0 1))
    (hM_nonneg : ∀ j, 0 ≤ M j) (hM_sum : Summable M)
    (hg_bound : ∀ j : ℤ, ∀ w ∈ Icc (0 : ℝ) 1, ‖g j w‖ ≤ M j)
    (hL_nonneg : ∀ j, 0 ≤ L j) (hL_sum : Summable L)
    (hg_l2 : ∀ j : ℤ, l2Norm 0 1 (g j) ≤ L j) :
    ContinuousOn (fun w => ∑' j : ℤ, g j w) (Icc 0 1) ∧
      l2Norm 0 1 (fun w => ∑' j : ℤ, g j w) ≤ ∑' j : ℤ, L j := by
  let box : ℕ → Finset ℤ := fun N => Finset.Icc (-(N : ℤ)) (N : ℤ)
  let S : ℕ → ℝ → X := fun N w => ∑ j ∈ box N, g j w
  let S_lim : ℝ → X := fun w => ∑' j : ℤ, g j w
  have hbox_tendsto : Tendsto box atTop atTop := by
    rw [tendsto_atTop_atTop]
    intro s
    obtain ⟨N, hN⟩ : ∃ N : ℕ, ∀ j ∈ s, j.natAbs ≤ N :=
      ⟨s.sup Int.natAbs, fun j hj => Finset.le_sup (f := Int.natAbs) hj⟩
    refine ⟨N, fun n hn j hj => ?_⟩
    simp only [box, Finset.mem_Icc]
    have habs : j.natAbs ≤ n := (hN j hj).trans hn
    have hpos : j ≤ (j.natAbs : ℤ) := Int.le_natAbs
    have hneg : -j ≤ (j.natAbs : ℤ) := by
      have h := Int.le_natAbs (a := -j); simpa using h
    omega
  let tailM : ℕ → ℝ := fun N => (∑' j : ℤ, M j) - ∑ j ∈ box N, M j
  have htail_lim : Tendsto tailM atTop (nhds 0) := by
    have h1 : Tendsto (fun N => ∑ j ∈ box N, M j) atTop (nhds (∑' j : ℤ, M j)) :=
      hM_sum.hasSum.comp hbox_tendsto
    have h2 : Tendsto (fun N => (∑' j : ℤ, M j) - ∑ j ∈ box N, M j) atTop
        (nhds ((∑' j : ℤ, M j) - ∑' j : ℤ, M j)) :=
      tendsto_const_nhds.sub h1
    rwa [sub_self] at h2
  have htail_bound : ∀ N : ℕ, ∀ w ∈ Icc (0 : ℝ) 1, ‖S_lim w - S N w‖ ≤ tailM N := by
    intro N w hw
    have hdiff : S_lim w - S N w = ∑' j : ℤ, if j ∈ box N then (0 : X) else g j w := by
      have h1 : (∑' j : ℤ, if j ∈ box N then g j w else (0 : X)) = S N w := by
        rw [tsum_eq_sum (s := box N) (fun j hj => by simp [hj])]
        exact Finset.sum_congr rfl (fun j hj => by simp [hj])
      have h2 : Summable (fun j : ℤ => if j ∈ box N then g j w else (0 : X)) :=
        summable_of_ne_finset_zero (s := box N) (fun j hj => by simp [hj])
      have h3 : Summable (fun j : ℤ => if j ∈ box N then (0 : X) else g j w) :=
        Summable.of_norm_bounded hM_sum (fun j => by
          split_ifs
          · simpa using hM_nonneg j
          · exact hg_bound j w hw)
      have hadd := h2.tsum_add h3
      have hfun : (fun j : ℤ => (if j ∈ box N then g j w else 0) +
          (if j ∈ box N then 0 else g j w)) = fun j => g j w := by
        funext j; split_ifs <;> simp
      rw [hfun, h1] at hadd
      exact (eq_sub_of_add_eq' hadd.symm).symm
    have hM_tail : tailM N = ∑' j : ℤ, if j ∈ box N then (0 : ℝ) else M j := by
      have h1 : (∑' j : ℤ, if j ∈ box N then M j else (0 : ℝ)) = ∑ j ∈ box N, M j := by
        rw [tsum_eq_sum (s := box N) (fun j hj => by simp [hj])]
        exact Finset.sum_congr rfl (fun j hj => by simp [hj])
      have h2 : Summable (fun j : ℤ => if j ∈ box N then M j else (0 : ℝ)) :=
        summable_of_ne_finset_zero (s := box N) (fun j hj => by simp [hj])
      have h3 : Summable (fun j : ℤ => if j ∈ box N then (0 : ℝ) else M j) :=
        Summable.of_nonneg_of_le (fun j => by split_ifs <;> [exact le_rfl; exact hM_nonneg j])
          (fun j => by split_ifs <;> [exact hM_nonneg j; exact le_rfl]) hM_sum
      have hadd := h2.tsum_add h3
      have hfun : (fun j : ℤ => (if j ∈ box N then M j else 0) +
          (if j ∈ box N then 0 else M j)) = M := by
        funext j; split_ifs <;> simp
      rw [hfun, h1] at hadd
      unfold tailM
      linarith
    rw [hdiff, hM_tail]
    have h3M : Summable (fun j : ℤ => if j ∈ box N then (0 : ℝ) else M j) :=
      Summable.of_nonneg_of_le (fun j => by split_ifs <;> [exact le_rfl; exact hM_nonneg j])
        (fun j => by split_ifs <;> [exact hM_nonneg j; exact le_rfl]) hM_sum
    have h3g : Summable (fun j : ℤ => ‖if j ∈ box N then (0 : X) else g j w‖) :=
      Summable.of_nonneg_of_le (fun _ => norm_nonneg _)
        (fun j => by split_ifs <;> [simpa using hM_nonneg j; exact hg_bound j w hw]) hM_sum
    calc
      ‖∑' j : ℤ, if j ∈ box N then (0 : X) else g j w‖
      _ ≤ ∑' j : ℤ, ‖if j ∈ box N then (0 : X) else g j w‖ := norm_tsum_le_tsum_norm h3g
      _ ≤ ∑' j : ℤ, if j ∈ box N then (0 : ℝ) else M j :=
          h3g.tsum_le_tsum (fun j => by split_ifs <;> [simp; exact hg_bound j w hw]) h3M
  have hSN_cont : ∀ N, ContinuousOn (S N) (Icc 0 1) := fun N =>
    continuousOn_finsetSum (box N) (fun j _ => hg_cont j)
  have hS_lim_cont : ContinuousOn S_lim (Icc 0 1) := by
    have hunif : TendstoUniformlyOn S S_lim atTop (Icc 0 1) := by
      rw [Metric.tendstoUniformlyOn_iff]
      intro ε hε
      filter_upwards [htail_lim.eventually (gt_mem_nhds hε)] with N hN w hw
      rw [dist_eq_norm]
      exact (htail_bound N w hw).trans_lt hN
    exact hunif.continuousOn (Eventually.of_forall hSN_cont).frequently
  refine ⟨hS_lim_cont, ?_⟩
  apply le_of_forall_pos_le_add
  intro ε hε
  obtain ⟨N, hN⟩ := (htail_lim.eventually (gt_mem_nhds hε)).exists
  have htail_nonneg : 0 ≤ tailM N := by
    unfold tailM
    linarith [hM_sum.sum_le_tsum (box N) (fun j _ => hM_nonneg j)]
  have hsplit : S_lim = fun w => S N w + (S_lim w - S N w) := by
    funext w; abel
  have htri : l2Norm 0 1 S_lim ≤ l2Norm 0 1 (S N) + l2Norm 0 1 (fun w => S_lim w - S N w) := by
    conv_lhs => rw [hsplit]
    exact l2Norm_add_le (by norm_num) (hSN_cont N) (hS_lim_cont.sub (hSN_cont N))
  have h1 : l2Norm 0 1 (S N) ≤ ∑' j : ℤ, L j := by
    calc
      l2Norm 0 1 (S N) ≤ ∑ j ∈ box N, l2Norm 0 1 (g j) :=
        l2Norm_sum_le (by norm_num) (box N) g (fun j _ => hg_cont j)
      _ ≤ ∑ j ∈ box N, L j := Finset.sum_le_sum (fun j _ => hg_l2 j)
      _ ≤ ∑' j : ℤ, L j := hL_sum.sum_le_tsum (box N) (fun j _ => hL_nonneg j)
  have h2 : l2Norm 0 1 (fun w => S_lim w - S N w) ≤ ε := by
    have hbd := l2Norm_le_of_pointwise_le (a := 0) (b := 1) (M := tailM N)
      (by norm_num) htail_nonneg (hS_lim_cont.sub (hSN_cont N)) (htail_bound N)
    simp only [sub_zero, Real.sqrt_one, one_mul] at hbd
    exact hbd.trans hN.le
  linarith

end L2Utils

/-! ### 4. Torus-translation space and `DirectionalBourgainInput` (Proposition 2.4) -/

/-- Interface for the torus-translation Banach space `X = L²(𝕋²; E)` equipped with
isometric translations `τ_w`, finite frequency bands `HasFreqs S`, and Lemma 2.3(ii)'s
Lipschitz bound on bounded frequencies. -/
structure TorusTranslationSpace (X : Type*) [NormedAddCommGroup X] [NormedSpace ℂ X]
    [CompleteSpace X] where
  tau : ℝ × ℝ → (X →L[ℂ] X)
  tau_zero : tau (0, 0) = ContinuousLinearMap.id ℂ X
  tau_add : ∀ w₁ w₂ : ℝ × ℝ, tau (w₁.1 + w₂.1, w₁.2 + w₂.2) = (tau w₁).comp (tau w₂)
  tau_isometry : ∀ (w : ℝ × ℝ) (g : X), ‖tau w g‖ = ‖g‖
  tau_continuous : ∀ g : X, Continuous (fun w : ℝ × ℝ => tau w g)
  HasFreqs : Finset (ℤ × ℤ) → X → Prop
  hasFreqs_zero : ∀ S, HasFreqs S 0
  hasFreqs_add : ∀ {S g₁ g₂}, HasFreqs S g₁ → HasFreqs S g₂ → HasFreqs S (g₁ + g₂)
  hasFreqs_smul : ∀ {S} (c : ℂ) {g}, HasFreqs S g → HasFreqs S (c • g)
  hasFreqs_tau : ∀ {S} (w : ℝ × ℝ) {g}, HasFreqs S g → HasFreqs S (tau w g)
  hasFreqs_mono : ∀ {S₁ S₂ g}, S₁ ⊆ S₂ → HasFreqs S₁ g → HasFreqs S₂ g
  tau_lip_const : ℝ → ℝ
  tau_lip_const_nonneg : ∀ c₁, 0 ≤ tau_lip_const c₁
  tau_lipschitz : ∀ (c₁ K : ℝ) (S : Finset (ℤ × ℤ)) (w w' : ℝ × ℝ) (g : X),
    0 < K →
    (∀ l ∈ S, (|l.1| + |l.2| : ℝ) ≤ c₁ * K) →
    HasFreqs S g →
    ‖tau w g - tau w' g‖ ≤ tau_lip_const c₁ * K * (|w.1 - w'.1| + |w.2 - w'.2|) * ‖g‖

/-- Directional one-parameter translation group `U_v(s) = τ_{s v}`. -/
def TorusTranslationSpace.U {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]
    [CompleteSpace X] (T : TorusTranslationSpace X) (v : ℝ × ℝ) (s : ℝ) : X →L[ℂ] X :=
  T.tau (s * v.1, s * v.2)

/-- Joint continuity of `(w, g) ↦ τ_w g`, deduced from isometry and strong continuity. -/
theorem TorusTranslationSpace.tau_jointly_continuous {X : Type*} [NormedAddCommGroup X]
    [NormedSpace ℂ X] [CompleteSpace X] (T : TorusTranslationSpace X) :
    Continuous (fun p : (ℝ × ℝ) × X => T.tau p.1 p.2) := by
  rw [Metric.continuous_iff]
  intro ⟨w₀, g₀⟩ ε hε
  have hc := Metric.continuous_iff.mp (T.tau_continuous g₀) w₀ (ε / 2) (half_pos hε)
  obtain ⟨δ, hδ, hdist⟩ := hc
  refine ⟨min δ (ε / 2), lt_min hδ (half_pos hε), fun ⟨w, g⟩ hwg => ?_⟩
  rw [Prod.dist_eq, max_lt_iff] at hwg
  have hw : dist w w₀ < δ := lt_of_lt_of_le hwg.1 (min_le_left _ _)
  have hg : dist g g₀ < ε / 2 := lt_of_lt_of_le hwg.2 (min_le_right _ _)
  have h1 : ‖T.tau w g₀ - T.tau w₀ g₀‖ < ε / 2 := by
    simpa [dist_eq_norm] using hdist w hw
  have h2 : ‖T.tau w g - T.tau w g₀‖ < ε / 2 := by
    rw [← map_sub, T.tau_isometry]
    simpa [dist_eq_norm] using hg
  rw [dist_eq_norm]
  calc
    ‖T.tau w g - T.tau w₀ g₀‖
    _ = ‖(T.tau w g - T.tau w g₀) + (T.tau w g₀ - T.tau w₀ g₀)‖ := by congr 1; abel
    _ ≤ ‖T.tau w g - T.tau w g₀‖ + ‖T.tau w g₀ - T.tau w₀ g₀‖ := norm_add_le _ _
    _ < ε / 2 + ε / 2 := add_lt_add h2 h1
    _ = ε := add_halves ε

/-- Explicit hypothesis structure encoding Proposition 2.4 (`prop:dir`, directional form
of Yao's Corollary 3.6 / Bourgain's finite Fourier estimate). Passed as a theorem
hypothesis rather than declared as an `axiom`. -/
structure DirectionalBourgainInput {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]
    [CompleteSpace X] (T : TorusTranslationSpace X) where
  ε : ℝ
  ε_pos : 0 < ε
  C_dir : ℝ → ℝ → ℝ
  C_dir_nonneg : ∀ a₀ b₀, 0 ≤ C_dir a₀ b₀
  bound : ∀ (a₀ b₀ H : ℝ) (v : ℝ × ℝ) (S : Finset (ℤ × ℤ)) (F : ℝ → X),
    0 < a₀ → a₀ < b₀ → 0 < H →
    ContinuousOn F (Icc 0 1) →
    (∀ u ∈ Icc (0 : ℝ) 1, T.HasFreqs S (F u)) →
    (∀ l ∈ S, a₀ * H ≤ |v.1 * (l.1 : ℝ) + v.2 * (l.2 : ℝ)| ∧
              |v.1 * (l.1 : ℝ) + v.2 * (l.2 : ℝ)| ≤ b₀ * H) →
    l2Norm 0 1 (fun w => ∫ u in (0 : ℝ)..1, T.U v (u * w) (F u)) ≤
      C_dir a₀ b₀ * (1 + H) ^ (-ε) * l2Norm 0 1 F

/-! ### 5. Grid decomposition on `I = [-1/2, 1/2]` and kernel operators -/

/-- Grid endpoint `x_i = -1/2 + i ℓ` for `i : ℕ`. -/
def gridPt (K : ℝ) (i : ℕ) : ℝ := -(1 / 2 : ℝ) + (i : ℝ) * scaleEll K

theorem gridPt_zero (K : ℝ) : gridPt K 0 = -(1 / 2 : ℝ) := by
  simp [gridPt]

theorem gridPt_scaleJ {K : ℝ} (hK : 1 ≤ K) : gridPt K (scaleJ K) = 1 / 2 := by
  unfold gridPt
  rw [scaleJ_mul_scaleEll hK]
  ring

theorem gridPt_succ (K : ℝ) (i : ℕ) : gridPt K (i + 1) = gridPt K i + scaleEll K := by
  unfold gridPt; push_cast; ring

theorem gridPt_le_succ {K : ℝ} (hK : 1 ≤ K) (i : ℕ) : gridPt K i ≤ gridPt K (i + 1) := by
  rw [gridPt_succ]; linarith [scaleEll_pos hK]

theorem gridPt_mem_I {K : ℝ} (hK : 1 ≤ K) {i : ℕ} (hi : i ≤ scaleJ K) :
    gridPt K i ∈ I_set := by
  have hell : 0 < scaleEll K := scaleEll_pos hK
  unfold I_set gridPt
  constructor
  · have : (0 : ℝ) ≤ (i : ℝ) * scaleEll K := mul_nonneg (Nat.cast_nonneg i) hell.le
    linarith
  · have hi' : (i : ℝ) ≤ (scaleJ K : ℝ) := by exact_mod_cast hi
    have hmul : (i : ℝ) * scaleEll K ≤ (scaleJ K : ℝ) * scaleEll K :=
      mul_le_mul_of_nonneg_right hi' hell.le
    rw [scaleJ_mul_scaleEll hK] at hmul
    linarith

theorem grid_subinterval_subset_I {K : ℝ} (hK : 1 ≤ K) (i : Fin (scaleJ K)) :
    Icc (gridPt K i.1) (gridPt K (i.1 + 1)) ⊆ I_set := by
  intro x hx
  have h1 := gridPt_mem_I hK (Nat.le_of_lt i.2)
  have h2 := gridPt_mem_I hK (Nat.succ_le_of_lt i.2)
  exact ⟨h1.1.trans hx.1, hx.2.trans h2.2⟩

theorem grid_subinterval_dist_le (K : ℝ) (i : Fin (scaleJ K))
    {x : ℝ} (hx : x ∈ Icc (gridPt K i.1) (gridPt K (i.1 + 1))) :
    |x - gridPt K i.1| ≤ scaleEll K := by
  rw [gridPt_succ] at hx
  rw [abs_of_nonneg (by linarith [hx.1])]
  linarith [hx.2]

/-- Partition of an integral over `I = [-1/2, 1/2]` into the `J` subintervals `[x_i, x_{i+1}]`. -/
theorem sum_integral_grid {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {K : ℝ} (hK : 1 ≤ K) {f : ℝ → E} (hf : ContinuousOn f I_set) :
    ∑ i : Fin (scaleJ K), ∫ x in (gridPt K i.1)..(gridPt K (i.1 + 1)), f x =
      ∫ x in (-(1 / 2 : ℝ))..(1 / 2 : ℝ), f x := by
  rw [← gridPt_zero K, ← gridPt_scaleJ hK,
    Fin.sum_univ_eq_sum_range (fun i => ∫ x in gridPt K i..gridPt K (i + 1), f x)]
  apply intervalIntegral.sum_integral_adjacent_intervals
  intro i hi
  have hsub : uIcc (gridPt K i) (gridPt K (i + 1)) ⊆ I_set := by
    rw [uIcc_of_le (gridPt_le_succ hK i)]
    exact grid_subinterval_subset_I hK ⟨i, hi⟩
  exact (hf.mono hsub).intervalIntegrable

/-- `L²` partition identity: `l2Norm (-1/2) (1/2) F ^ 2 = ∑ i, l2Norm x_i x_{i+1} F ^ 2`. -/
theorem l2Norm_sq_eq_sum_grid {X : Type*} [NormedAddCommGroup X]
    {K : ℝ} (hK : 1 ≤ K) {F : ℝ → X} (hF : ContinuousOn F I_set) :
    (l2Norm (-(1 / 2 : ℝ)) (1 / 2) F) ^ 2 =
      ∑ i : Fin (scaleJ K), (l2Norm (gridPt K i.1) (gridPt K (i.1 + 1)) F) ^ 2 := by
  rw [l2Norm_sq (by norm_num)]
  simp_rw [l2Norm_sq (gridPt_le_succ hK _)]
  exact (sum_integral_grid hK (hF.norm.pow 2)).symm

/-- Smooth bounded Lipschitz kernel weight `a(x, y) = b(x) b(y) / (2π √D(x, y))` on `I²`. -/
structure KernelWeight where
  a : ℝ → ℝ → ℝ
  cont : ContinuousOn (fun p : ℝ × ℝ => a p.1 p.2) (I_set ×ˢ I_set)
  M_a : ℝ
  L_a : ℝ
  M_a_nonneg : 0 ≤ M_a
  L_a_nonneg : 0 ≤ L_a
  bound : ∀ x ∈ I_set, ∀ y ∈ I_set, |a x y| ≤ M_a
  lip : ∀ x ∈ I_set, ∀ y ∈ I_set, ∀ x' ∈ I_set, ∀ y' ∈ I_set,
    |a x y - a x' y'| ≤ L_a * (|x - x'| + |y - y'|)

section Section4Operators

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X] [CompleteSpace X]

/-- The localized branch operator `(T_σ F)(y) = ∫_I a(x, y) τ_{σ Γ(x, y)} F(x) dx`. -/
def T_sigma (T : TorusTranslationSpace X) (kw : KernelWeight) (σ : ℝ) (F : ℝ → X) (y : ℝ) : X :=
  ∫ x in (-(1 / 2 : ℝ))..(1 / 2 : ℝ),
    (kw.a x y : ℂ) • T.tau (σ * (Gamma x y).1, σ * (Gamma x y).2) (F x)

/-- Block `(i, j)` of the localized operator `W` with multiplier `Q`. -/
def blockOp (T : TorusTranslationSpace X) (kw : KernelWeight) (σ K : ℝ)
    (Q : X →L[ℂ] X) (i : Fin (scaleJ K)) (G : ℝ → X) (y : ℝ) : X :=
  ∫ x in (gridPt K i.1)..(gridPt K (i.1 + 1)),
    (kw.a x y : ℂ) • T.tau (σ * (Gamma x y).1, σ * (Gamma x y).2) (Q (G x))

/-- Frozen block `(i, j)` of `W̃`, freezing `a` to `a(x_i, y_j)` and `Γ` to `Γ̃_{ij}`. -/
def frozenBlockOp (T : TorusTranslationSpace X) (kw : KernelWeight) (σ K : ℝ)
    (Q : X →L[ℂ] X) (i j : Fin (scaleJ K)) (G : ℝ → X) (y : ℝ) : X :=
  ∫ x in (gridPt K i.1)..(gridPt K (i.1 + 1)),
    (kw.a (gridPt K i.1) (gridPt K j.1) : ℂ) •
      T.tau (σ * (GammaTil (gridPt K i.1) (gridPt K j.1) x y).1,
             σ * (GammaTil (gridPt K i.1) (gridPt K j.1) x y).2) (Q (G x))

private lemma continuousOn_sigma_Gamma (σ : ℝ) :
    ContinuousOn (fun p : ℝ × ℝ => (σ * (Gamma p.1 p.2).1, σ * (Gamma p.1 p.2).2))
      (I_set ×ˢ I_set) := by
  have h1 : ContinuousOn (fun p : ℝ × ℝ => σ * A1 p.1 p.2) (I_set ×ˢ I_set) :=
    continuousOn_const.mul continuousOn_A1
  have h2 : ContinuousOn (fun p : ℝ × ℝ => σ * B1 p.1 p.2) (I_set ×ˢ I_set) :=
    continuousOn_const.mul continuousOn_B1
  exact h1.prodMk h2

/-- Joint continuity of the integrand of `T_σ` / `blockOp` on `I²`. -/
private lemma continuousOn_blockIntegrand (T : TorusTranslationSpace X) (kw : KernelWeight)
    (σ : ℝ) (Q : X →L[ℂ] X) {G : ℝ → X} (hG : ContinuousOn G I_set) :
    ContinuousOn
      (fun p : ℝ × ℝ => (kw.a p.1 p.2 : ℂ) •
        T.tau (σ * (Gamma p.1 p.2).1, σ * (Gamma p.1 p.2).2) (Q (G p.1)))
      (I_set ×ˢ I_set) := by
  have ha : ContinuousOn (fun p : ℝ × ℝ => (kw.a p.1 p.2 : ℂ)) (I_set ×ˢ I_set) :=
    Complex.continuous_ofReal.comp_continuousOn kw.cont
  have hQG : ContinuousOn (fun p : ℝ × ℝ => Q (G p.1)) (I_set ×ˢ I_set) :=
    Q.continuous.comp_continuousOn (hG.comp continuousOn_fst (fun _ hp => hp.1))
  exact ha.smul (T.tau_jointly_continuous.comp_continuousOn
    ((continuousOn_sigma_Gamma σ).prodMk hQG))

private lemma continuousOn_A1_comp {α : Type*} [TopologicalSpace α] {s : Set α}
    {f g : α → ℝ} (hf : ContinuousOn f s) (hg : ContinuousOn g s)
    (hfs : MapsTo f s I_set) (hgs : MapsTo g s I_set) :
    ContinuousOn (fun a => A1 (f a) (g a)) s := by
  have h1 : ContinuousOn ((fun p : ℝ × ℝ => A1 p.1 p.2) ∘ fun a => (f a, g a)) s :=
    continuousOn_A1.comp (hf.prodMk hg) (fun _ ha => ⟨hfs ha, hgs ha⟩)
  exact h1

private lemma continuousOn_B1_comp {α : Type*} [TopologicalSpace α] {s : Set α}
    {f g : α → ℝ} (hf : ContinuousOn f s) (hg : ContinuousOn g s)
    (hfs : MapsTo f s I_set) (hgs : MapsTo g s I_set) :
    ContinuousOn (fun a => B1 (f a) (g a)) s := by
  have h1 : ContinuousOn ((fun p : ℝ × ℝ => B1 p.1 p.2) ∘ fun a => (f a, g a)) s :=
    continuousOn_B1.comp (hf.prodMk hg) (fun _ ha => ⟨hfs ha, hgs ha⟩)
  exact h1

private lemma continuousOn_sigma_GammaTil_pts (σ x_i y_j : ℝ) (hxi : x_i ∈ I_set) (hyj : y_j ∈ I_set) :
    ContinuousOn
      (fun p : ℝ × ℝ => (σ * (GammaTil x_i y_j p.1 p.2).1,
                         σ * (GammaTil x_i y_j p.1 p.2).2))
      (I_set ×ˢ I_set) := by
  have hA1_x : ContinuousOn (fun p : ℝ × ℝ => A1 p.1 y_j) (I_set ×ˢ I_set) :=
    continuousOn_A1_comp continuousOn_fst continuousOn_const (fun _ hp => hp.1) (fun _ _ => hyj)
  have hA1_y : ContinuousOn (fun p : ℝ × ℝ => A1 x_i p.2) (I_set ×ˢ I_set) :=
    continuousOn_A1_comp continuousOn_const continuousOn_snd (fun _ _ => hxi) (fun _ hp => hp.2)
  have hB1_x : ContinuousOn (fun p : ℝ × ℝ => B1 p.1 y_j) (I_set ×ˢ I_set) :=
    continuousOn_B1_comp continuousOn_fst continuousOn_const (fun _ hp => hp.1) (fun _ _ => hyj)
  have hB1_y : ContinuousOn (fun p : ℝ × ℝ => B1 x_i p.2) (I_set ×ˢ I_set) :=
    continuousOn_B1_comp continuousOn_const continuousOn_snd (fun _ _ => hxi) (fun _ hp => hp.2)
  have hbilin : ∀ c : ℝ, ContinuousOn (fun p : ℝ × ℝ => c * (p.1 - x_i) * (p.2 - y_j))
      (I_set ×ˢ I_set) := fun c => Continuous.continuousOn (by fun_prop)
  have hA1Til : ContinuousOn (fun p : ℝ × ℝ => σ * A1Til x_i y_j p.1 p.2) (I_set ×ˢ I_set) :=
    (continuousOn_const (c := σ)).mul
      (((hA1_x.sub (continuousOn_const (c := A1 x_i y_j))).add hA1_y).add
        (hbilin (κ x_i y_j * (D x_i y_j) ^ (-(3 / 2 : ℝ)))))
  have hB1Til : ContinuousOn (fun p : ℝ × ℝ => σ * B1Til x_i y_j p.1 p.2) (I_set ×ˢ I_set) :=
    (continuousOn_const (c := σ)).mul
      (((hB1_x.sub (continuousOn_const (c := B1 x_i y_j))).add hB1_y).add
        (hbilin ((D x_i y_j) ^ (-(3 / 2 : ℝ)))))
  exact hA1Til.prodMk hB1Til

private lemma continuousOn_sigma_GammaTil (σ K : ℝ) (hK : 1 ≤ K) (i j : Fin (scaleJ K)) :
    ContinuousOn
      (fun p : ℝ × ℝ => (σ * (GammaTil (gridPt K i.1) (gridPt K j.1) p.1 p.2).1,
                         σ * (GammaTil (gridPt K i.1) (gridPt K j.1) p.1 p.2).2))
      (I_set ×ˢ I_set) :=
  continuousOn_sigma_GammaTil_pts σ (gridPt K i.1) (gridPt K j.1)
    (gridPt_mem_I hK (Nat.le_of_lt i.2)) (gridPt_mem_I hK (Nat.le_of_lt j.2))

/-- Joint continuity of the integrand of `frozenBlockOp` on `I²`. -/
private lemma continuousOn_frozenIntegrand (T : TorusTranslationSpace X) (kw : KernelWeight)
    (σ K : ℝ) (hK : 1 ≤ K) (Q : X →L[ℂ] X) (i j : Fin (scaleJ K))
    {G : ℝ → X} (hG : ContinuousOn G I_set) :
    ContinuousOn
      (fun p : ℝ × ℝ => (kw.a (gridPt K i.1) (gridPt K j.1) : ℂ) •
        T.tau (σ * (GammaTil (gridPt K i.1) (gridPt K j.1) p.1 p.2).1,
               σ * (GammaTil (gridPt K i.1) (gridPt K j.1) p.1 p.2).2) (Q (G p.1)))
      (I_set ×ˢ I_set) := by
  have hQG : ContinuousOn (fun p : ℝ × ℝ => Q (G p.1)) (I_set ×ˢ I_set) :=
    Q.continuous.comp_continuousOn (hG.comp continuousOn_fst (fun _ hp => hp.1))
  exact continuousOn_const.smul
    (T.tau_jointly_continuous.comp_continuousOn
      ((continuousOn_sigma_GammaTil σ K hK i j).prodMk hQG))

/-- Lemma 4.2 (`lem:freeze`): freezing `a` to `a_{ij}` and `Γ` to `Γ̃_{ij}` costs at most
`C * C₀ * (ℓ + K ℓ³) * ‖G‖_{L²(I; X)}`. -/
theorem lem_freeze (T : TorusTranslationSpace X) (kw : KernelWeight)
    {σ K c₁ C₀ : ℝ} (hσ : σ = 1 ∨ σ = -1) (hK : 1 ≤ K) (hC₀ : 0 ≤ C₀)
    (S : Finset (ℤ × ℤ)) (hS : ∀ l ∈ S, (|l.1| + |l.2| : ℝ) ≤ c₁ * K)
    (Q : Fin (scaleJ K) → Fin (scaleJ K) → (X →L[ℂ] X))
    (hQ_norm : ∀ i j, ‖Q i j‖ ≤ C₀)
    (hQ_freq : ∀ i j g, T.HasFreqs S g → T.HasFreqs S (Q i j g))
    {G : ℝ → X} (hG_cont : ContinuousOn G I_set) (hG_freq : ∀ x ∈ I_set, T.HasFreqs S (G x)) :
    Real.sqrt (∑ j : Fin (scaleJ K),
        (l2Norm (gridPt K j.1) (gridPt K (j.1 + 1))
          (fun y => ∑ i : Fin (scaleJ K),
            (blockOp T kw σ K (Q i j) i G y - frozenBlockOp T kw σ K (Q i j) i j G y))) ^ 2) ≤
      (2 * kw.L_a + 40 * kw.M_a * T.tau_lip_const c₁) * C₀ *
        (scaleEll K + K * (scaleEll K) ^ 3) * l2Norm (-(1 / 2 : ℝ)) (1 / 2) G := by
  let J := scaleJ K
  let ℓ := scaleEll K
  have hℓ : 0 < ℓ := scaleEll_pos hK
  have hKpos : 0 < K := by linarith
  have habs_σ : |σ| = 1 := by rcases hσ with rfl | rfl <;> norm_num
  let C_fr : ℝ := (2 * kw.L_a + 40 * kw.M_a * T.tau_lip_const c₁) * C₀ * (ℓ + K * ℓ ^ 3)
  have hC_fr_nonneg : 0 ≤ C_fr := by
    have := kw.L_a_nonneg
    have := kw.M_a_nonneg
    have := T.tau_lip_const_nonneg c₁
    positivity
  have hpt_j : ∀ (j : Fin J), ∀ y ∈ Icc (gridPt K j.1) (gridPt K (j.1 + 1)),
      ‖∑ i : Fin J, (blockOp T kw σ K (Q i j) i G y -
          frozenBlockOp T kw σ K (Q i j) i j G y)‖ ≤
        C_fr * l2Norm (-(1 / 2 : ℝ)) (1 / 2) G := by
    intro j y hy
    have hyI : y ∈ I_set := grid_subinterval_subset_I hK j hy
    have hyj : gridPt K j.1 ∈ I_set := gridPt_mem_I hK (Nat.le_of_lt j.2)
    have hdy : |y - gridPt K j.1| ≤ ℓ := grid_subinterval_dist_le K j hy
    have hblock_i : ∀ i : Fin J,
        ‖blockOp T kw σ K (Q i j) i G y - frozenBlockOp T kw σ K (Q i j) i j G y‖ ≤
          C_fr * ∫ x in (gridPt K i.1)..(gridPt K (i.1 + 1)), ‖G x‖ := by
      intro i
      have hsub_i : uIcc (gridPt K i.1) (gridPt K (i.1 + 1)) ⊆ I_set := by
        rw [uIcc_of_le (gridPt_le_succ hK i.1)]
        exact grid_subinterval_subset_I hK i
      have hxi : gridPt K i.1 ∈ I_set := gridPt_mem_I hK (Nat.le_of_lt i.2)
      have hint1 : IntervalIntegrable
          (fun x => (kw.a x y : ℂ) • T.tau (σ * (Gamma x y).1, σ * (Gamma x y).2) (Q i j (G x)))
          volume (gridPt K i.1) (gridPt K (i.1 + 1)) :=
        ((continuousOn_blockIntegrand T kw σ (Q i j) hG_cont).comp
          (continuousOn_id.prodMk continuousOn_const) (fun x hx => ⟨hsub_i hx, hyI⟩)).intervalIntegrable
      have hint2 : IntervalIntegrable
          (fun x => (kw.a (gridPt K i.1) (gridPt K j.1) : ℂ) •
            T.tau (σ * (GammaTil (gridPt K i.1) (gridPt K j.1) x y).1,
                   σ * (GammaTil (gridPt K i.1) (gridPt K j.1) x y).2) (Q i j (G x)))
          volume (gridPt K i.1) (gridPt K (i.1 + 1)) :=
        ((continuousOn_frozenIntegrand T kw σ K hK (Q i j) i j hG_cont).comp
          (continuousOn_id.prodMk continuousOn_const) (fun x hx => ⟨hsub_i hx, hyI⟩)).intervalIntegrable
      unfold blockOp frozenBlockOp
      rw [← intervalIntegral.integral_sub hint1 hint2]
      refine (intervalIntegral.norm_integral_le_integral_norm (gridPt_le_succ hK i.1)).trans ?_
      have hint_rhs : IntervalIntegrable (fun x => C_fr * ‖G x‖)
          volume (gridPt K i.1) (gridPt K (i.1 + 1)) :=
        ((continuousOn_const (c := C_fr)).mul (hG_cont.mono hsub_i).norm).intervalIntegrable
      have hle2 : ∫ x in (gridPt K i.1)..(gridPt K (i.1 + 1)),
            ‖(kw.a x y : ℂ) • T.tau (σ * (Gamma x y).1, σ * (Gamma x y).2) (Q i j (G x)) -
             (kw.a (gridPt K i.1) (gridPt K j.1) : ℂ) •
               T.tau (σ * (GammaTil (gridPt K i.1) (gridPt K j.1) x y).1,
                      σ * (GammaTil (gridPt K i.1) (gridPt K j.1) x y).2) (Q i j (G x))‖ ≤
          ∫ x in (gridPt K i.1)..(gridPt K (i.1 + 1)), C_fr * ‖G x‖ := by
        apply intervalIntegral.integral_mono_on (gridPt_le_succ hK i.1)
          (hint1.sub hint2).norm hint_rhs
        intro x hx
        have hxI : x ∈ I_set := grid_subinterval_subset_I hK i hx
        have hdx : |x - gridPt K i.1| ≤ ℓ := grid_subinterval_dist_le K i hx
        set w1 : ℝ × ℝ := (σ * (Gamma x y).1, σ * (Gamma x y).2)
        set w2 : ℝ × ℝ := (σ * (GammaTil (gridPt K i.1) (gridPt K j.1) x y).1,
                           σ * (GammaTil (gridPt K i.1) (gridPt K j.1) x y).2)
        set qg : X := Q i j (G x)
        have hqg_norm : ‖qg‖ ≤ C₀ * ‖G x‖ :=
          (ContinuousLinearMap.le_opNorm (Q i j) (G x)).trans
            (mul_le_mul_of_nonneg_right (hQ_norm i j) (norm_nonneg _))
        have hqg_freq : T.HasFreqs S qg := hQ_freq i j (G x) (hG_freq x hxI)
        have hsplit : (kw.a x y : ℂ) • T.tau w1 qg - (kw.a (gridPt K i.1) (gridPt K j.1) : ℂ) • T.tau w2 qg =
            ((kw.a x y - kw.a (gridPt K i.1) (gridPt K j.1) : ℝ) : ℂ) • T.tau w1 qg +
              (kw.a (gridPt K i.1) (gridPt K j.1) : ℂ) • (T.tau w1 qg - T.tau w2 qg) := by
          push_cast; rw [sub_smul, smul_sub]; abel
        rw [hsplit]
        have hLa := kw.L_a_nonneg
        have ha_diff : |kw.a x y - kw.a (gridPt K i.1) (gridPt K j.1)| ≤ 2 * kw.L_a * ℓ := by
          calc
            |kw.a x y - kw.a (gridPt K i.1) (gridPt K j.1)|
            _ ≤ kw.L_a * (|x - gridPt K i.1| + |y - gridPt K j.1|) :=
                kw.lip x hxI y hyI (gridPt K i.1) hxi (gridPt K j.1) hyj
            _ ≤ kw.L_a * (ℓ + ℓ) := by gcongr
            _ = 2 * kw.L_a * ℓ := by ring
        have hw_diff : |w1.1 - w2.1| + |w1.2 - w2.2| ≤ 40 * ℓ ^ 3 := by
          have h1 : |w1.1 - w2.1| = |(Gamma x y).1 - (GammaTil (gridPt K i.1) (gridPt K j.1) x y).1| := by
            simp only [w1, w2, ← mul_sub, abs_mul, habs_σ, one_mul]
          have h2 : |w1.2 - w2.2| = |(Gamma x y).2 - (GammaTil (gridPt K i.1) (gridPt K j.1) x y).2| := by
            simp only [w1, w2, ← mul_sub, abs_mul, habs_σ, one_mul]
          rw [h1, h2]
          exact Gamma_sub_GammaTil_l1_le hxi hyj hxI hyI hℓ.le hdx hdy
        have hterm1 : ‖((kw.a x y - kw.a (gridPt K i.1) (gridPt K j.1) : ℝ) : ℂ) • T.tau w1 qg‖ ≤
            2 * kw.L_a * ℓ * C₀ * ‖G x‖ := by
          rw [norm_smul, Complex.norm_real, Real.norm_eq_abs, T.tau_isometry]
          calc
            |kw.a x y - kw.a (gridPt K i.1) (gridPt K j.1)| * ‖qg‖
            _ ≤ (2 * kw.L_a * ℓ) * (C₀ * ‖G x‖) :=
                mul_le_mul ha_diff hqg_norm (norm_nonneg _) (by positivity)
            _ = 2 * kw.L_a * ℓ * C₀ * ‖G x‖ := by ring
        have hterm2 : ‖(kw.a (gridPt K i.1) (gridPt K j.1) : ℂ) • (T.tau w1 qg - T.tau w2 qg)‖ ≤
            40 * kw.M_a * T.tau_lip_const c₁ * C₀ * (K * ℓ ^ 3) * ‖G x‖ := by
          rw [norm_smul, Complex.norm_real, Real.norm_eq_abs]
          have hlip := T.tau_lipschitz c₁ K S w1 w2 qg hKpos hS hqg_freq
          have ha_bd := kw.bound (gridPt K i.1) hxi (gridPt K j.1) hyj
          have hlip' : ‖T.tau w1 qg - T.tau w2 qg‖ ≤
              T.tau_lip_const c₁ * K * (40 * ℓ ^ 3) * (C₀ * ‖G x‖) := by
            calc
              ‖T.tau w1 qg - T.tau w2 qg‖
              _ ≤ T.tau_lip_const c₁ * K * (|w1.1 - w2.1| + |w1.2 - w2.2|) * ‖qg‖ := hlip
              _ ≤ T.tau_lip_const c₁ * K * (40 * ℓ ^ 3) * (C₀ * ‖G x‖) := by
                  have htc := T.tau_lip_const_nonneg c₁
                  gcongr
          calc
            |kw.a (gridPt K i.1) (gridPt K j.1)| * ‖T.tau w1 qg - T.tau w2 qg‖
            _ ≤ kw.M_a * (T.tau_lip_const c₁ * K * (40 * ℓ ^ 3) * (C₀ * ‖G x‖)) :=
                mul_le_mul ha_bd hlip' (norm_nonneg _) kw.M_a_nonneg
            _ = 40 * kw.M_a * T.tau_lip_const c₁ * C₀ * (K * ℓ ^ 3) * ‖G x‖ := by ring
        calc
          ‖((kw.a x y - kw.a (gridPt K i.1) (gridPt K j.1) : ℝ) : ℂ) • T.tau w1 qg +
            (kw.a (gridPt K i.1) (gridPt K j.1) : ℂ) • (T.tau w1 qg - T.tau w2 qg)‖
          _ ≤ 2 * kw.L_a * ℓ * C₀ * ‖G x‖ +
              40 * kw.M_a * T.tau_lip_const c₁ * C₀ * (K * ℓ ^ 3) * ‖G x‖ :=
              (norm_add_le _ _).trans (add_le_add hterm1 hterm2)
          _ ≤ C_fr * ‖G x‖ := by
              have h1 := kw.L_a_nonneg
              have h2 := kw.M_a_nonneg
              have h3 := T.tau_lip_const_nonneg c₁
              have h4 : 0 ≤ ‖G x‖ := norm_nonneg _
              have h5 : 0 ≤ 2 * kw.L_a * (K * ℓ ^ 3) * C₀ * ‖G x‖ := by positivity
              have h6 : 0 ≤ 40 * kw.M_a * T.tau_lip_const c₁ * ℓ * C₀ * ‖G x‖ := by positivity
              simp only [C_fr]
              linarith
      rw [intervalIntegral.integral_const_mul] at hle2
      exact hle2
    calc
      ‖∑ i : Fin J, (blockOp T kw σ K (Q i j) i G y -
          frozenBlockOp T kw σ K (Q i j) i j G y)‖
      _ ≤ ∑ i : Fin J, ‖blockOp T kw σ K (Q i j) i G y -
            frozenBlockOp T kw σ K (Q i j) i j G y‖ := norm_sum_le _ _
      _ ≤ ∑ i : Fin J, C_fr * ∫ x in (gridPt K i.1)..(gridPt K (i.1 + 1)), ‖G x‖ :=
          Finset.sum_le_sum (fun i _ => hblock_i i)
      _ = C_fr * ∑ i : Fin J, ∫ x in (gridPt K i.1)..(gridPt K (i.1 + 1)), ‖G x‖ := by
          rw [← Finset.mul_sum]
      _ = C_fr * ∫ x in (-(1 / 2 : ℝ))..(1 / 2 : ℝ), ‖G x‖ := by
          rw [sum_integral_grid hK hG_cont.norm]
      _ ≤ C_fr * l2Norm (-(1 / 2 : ℝ)) (1 / 2) G := by
          have hcs := integral_norm_le_sqrt_len_mul_l2Norm (by norm_num : -(1 / 2 : ℝ) ≤ 1 / 2) hG_cont
          have hlen : Real.sqrt ((1 / 2 : ℝ) - -(1 / 2 : ℝ)) = 1 := by norm_num
          rw [hlen, one_mul] at hcs
          exact mul_le_mul_of_nonneg_left hcs hC_fr_nonneg
  have hsum_j : ∑ j : Fin J,
      (l2Norm (gridPt K j.1) (gridPt K (j.1 + 1))
        (fun y => ∑ i : Fin J,
          (blockOp T kw σ K (Q i j) i G y - frozenBlockOp T kw σ K (Q i j) i j G y))) ^ 2 ≤
      (C_fr * l2Norm (-(1 / 2 : ℝ)) (1 / 2) G) ^ 2 := by
    have hj_le : ∀ j : Fin J,
        (l2Norm (gridPt K j.1) (gridPt K (j.1 + 1))
          (fun y => ∑ i : Fin J,
            (blockOp T kw σ K (Q i j) i G y - frozenBlockOp T kw σ K (Q i j) i j G y))) ^ 2 ≤
          ℓ * (C_fr * l2Norm (-(1 / 2 : ℝ)) (1 / 2) G) ^ 2 := by
      intro j
      have hcont_j : ContinuousOn
          (fun y => ∑ i : Fin J,
            (blockOp T kw σ K (Q i j) i G y - frozenBlockOp T kw σ K (Q i j) i j G y))
          (Icc (gridPt K j.1) (gridPt K (j.1 + 1))) := by
        apply continuousOn_finsetSum
        intro i _
        have hsub_prod : Icc (gridPt K i.1) (gridPt K (i.1 + 1)) ×ˢ
            Icc (gridPt K j.1) (gridPt K (j.1 + 1)) ⊆ I_set ×ˢ I_set :=
          Set.prod_mono (grid_subinterval_subset_I hK i) (grid_subinterval_subset_I hK j)
        exact (continuousOn_intervalIntegral (gridPt_le_succ hK i.1)
            ((continuousOn_blockIntegrand T kw σ (Q i j) hG_cont).mono hsub_prod)).sub
          (continuousOn_intervalIntegral (gridPt_le_succ hK i.1)
            ((continuousOn_frozenIntegrand T kw σ K hK (Q i j) i j hG_cont).mono hsub_prod))
      have hbd := l2Norm_le_of_pointwise_le (gridPt_le_succ hK j.1)
        (mul_nonneg hC_fr_nonneg (l2Norm_nonneg _ _ _)) hcont_j (hpt_j j)
      have hdiff : gridPt K (j.1 + 1) - gridPt K j.1 = ℓ := by rw [gridPt_succ]; ring
      rw [hdiff] at hbd
      have hsq := pow_le_pow_left₀ (l2Norm_nonneg _ _ _) hbd 2
      rwa [mul_pow, Real.sq_sqrt hℓ.le] at hsq
    calc
      ∑ j : Fin J, _ ≤ ∑ _j : Fin J, ℓ * (C_fr * l2Norm (-(1 / 2 : ℝ)) (1 / 2) G) ^ 2 :=
        Finset.sum_le_sum (fun j _ => hj_le j)
      _ = ((J : ℝ) * ℓ) * (C_fr * l2Norm (-(1 / 2 : ℝ)) (1 / 2) G) ^ 2 := by
          simp [mul_assoc]
      _ = (C_fr * l2Norm (-(1 / 2 : ℝ)) (1 / 2) G) ^ 2 := by
          rw [scaleJ_mul_scaleEll hK, one_mul]
  exact (Real.sqrt_le_sqrt hsum_j).trans_eq
    (Real.sqrt_sq (mul_nonneg hC_fr_nonneg (l2Norm_nonneg _ _ _)))

/-- Exact vector `v_{ij} = ℓ² γ_{ij} (κ_{ij}, 1)` from Lemma 4.3 (`lem:rect`). -/
def rectVec (σ K : ℝ) (i j : Fin (scaleJ K)) : ℝ × ℝ :=
  let x_i := gridPt K i.1
  let y_j := gridPt K j.1
  let γ_ij := σ * (D x_i y_j) ^ (-(3 / 2 : ℝ))
  ((scaleEll K) ^ 2 * γ_ij * κ x_i y_j, (scaleEll K) ^ 2 * γ_ij)

private lemma GammaTil_split_affine (σ K : ℝ) (i j : Fin (scaleJ K)) (u w : ℝ) :
    let x_i := gridPt K i.1
    let y_j := gridPt K j.1
    let ℓ := scaleEll K
    let v := rectVec σ K i j
    σ * (GammaTil x_i y_j (x_i + ℓ * u) (y_j + ℓ * w)).1 =
      σ * A1 x_i (y_j + ℓ * w) + ((u * w) * v.1 + σ * (A1 (x_i + ℓ * u) y_j - A1 x_i y_j)) ∧
    σ * (GammaTil x_i y_j (x_i + ℓ * u) (y_j + ℓ * w)).2 =
      σ * B1 x_i (y_j + ℓ * w) + ((u * w) * v.2 + σ * (B1 (x_i + ℓ * u) y_j - B1 x_i y_j)) := by
  dsimp only [GammaTil, A1Til, B1Til, rectVec]
  constructor <;> ring

/-- Lemma 4.3 (`lem:rect`): single frozen rectangle bound from `DirectionalBourgainInput`. -/
theorem lem_rect (T : TorusTranslationSpace X) (dir : DirectionalBourgainInput T)
    (kw : KernelWeight) {σ K a₀ b₀ H : ℝ} (hK : 1 ≤ K)
    (ha₀ : 0 < a₀) (hab : a₀ < b₀) (hH : 0 < H)
    (i j : Fin (scaleJ K)) (Q : X →L[ℂ] X) (S : Finset (ℤ × ℤ))
    (hS : ∀ l ∈ S, a₀ * H ≤ |(rectVec σ K i j).1 * (l.1 : ℝ) + (rectVec σ K i j).2 * (l.2 : ℝ)| ∧
                   |(rectVec σ K i j).1 * (l.1 : ℝ) + (rectVec σ K i j).2 * (l.2 : ℝ)| ≤ b₀ * H)
    {G : ℝ → X} (hG_cont : ContinuousOn G I_set)
    (hQG_freq : ∀ x ∈ Icc (gridPt K i.1) (gridPt K (i.1 + 1)), T.HasFreqs S (Q (G x))) :
    l2Norm (gridPt K j.1) (gridPt K (j.1 + 1)) (frozenBlockOp T kw σ K Q i j G) ≤
      kw.M_a * scaleEll K * dir.C_dir a₀ b₀ * (1 + H) ^ (-dir.ε) *
        l2Norm (gridPt K i.1) (gridPt K (i.1 + 1)) (fun x => Q (G x)) := by
  set ℓ := scaleEll K
  set x_i := gridPt K i.1
  set y_j := gridPt K j.1
  have hℓ : 0 < ℓ := scaleEll_pos hK
  have hxi : x_i ∈ I_set := gridPt_mem_I hK (Nat.le_of_lt i.2)
  have hyj : y_j ∈ I_set := gridPt_mem_I hK (Nat.le_of_lt j.2)
  set v := rectVec σ K i j
  let shiftX : ℝ → ℝ × ℝ := fun u =>
    (σ * (A1 (x_i + ℓ * u) y_j - A1 x_i y_j), σ * (B1 (x_i + ℓ * u) y_j - B1 x_i y_j))
  let F : ℝ → X := fun u => T.tau (shiftX u) (Q (G (x_i + ℓ * u)))
  have haff_x : ∀ u ∈ Icc (0 : ℝ) 1, x_i + ℓ * u ∈ Icc x_i (gridPt K (i.1 + 1)) := by
    intro u hu
    rw [gridPt_succ]
    constructor <;> nlinarith [hu.1, hu.2, hℓ]
  have hF_cont : ContinuousOn F (Icc 0 1) := by
    have hx_cont : ContinuousOn (fun u : ℝ => x_i + ℓ * u) (Icc 0 1) :=
      Continuous.continuousOn (by fun_prop)
    have hx_sub : MapsTo (fun u : ℝ => x_i + ℓ * u) (Icc 0 1) I_set :=
      fun u hu => grid_subinterval_subset_I hK i (haff_x u hu)
    have hA1 : ContinuousOn (fun u : ℝ => A1 (x_i + ℓ * u) y_j) (Icc 0 1) :=
      continuousOn_A1_comp hx_cont continuousOn_const hx_sub (fun _ _ => hyj)
    have hB1 : ContinuousOn (fun u : ℝ => B1 (x_i + ℓ * u) y_j) (Icc 0 1) :=
      continuousOn_B1_comp hx_cont continuousOn_const hx_sub (fun _ _ => hyj)
    have hsh : ContinuousOn shiftX (Icc 0 1) :=
      (continuousOn_const.mul (hA1.sub continuousOn_const)).prodMk
        (continuousOn_const.mul (hB1.sub continuousOn_const))
    have hQG : ContinuousOn (fun u : ℝ => Q (G (x_i + ℓ * u))) (Icc 0 1) :=
      Q.continuous.comp_continuousOn (hG_cont.comp hx_cont hx_sub)
    exact T.tau_jointly_continuous.comp_continuousOn (hsh.prodMk hQG)
  have hF_freq : ∀ u ∈ Icc (0 : ℝ) 1, T.HasFreqs S (F u) := fun u hu =>
    T.hasFreqs_tau (shiftX u) (hQG_freq (x_i + ℓ * u) (haff_x u hu))
  have hpoint : ∀ w ∈ Icc (0 : ℝ) 1,
      ‖frozenBlockOp T kw σ K Q i j G (y_j + ℓ * w)‖ =
        |kw.a x_i y_j| * ℓ * ‖∫ u in (0 : ℝ)..1, T.U v (u * w) (F u)‖ := by
    intro w _
    have hsplit_tau : ∀ u : ℝ,
        T.tau (σ * (GammaTil x_i y_j (x_i + ℓ * u) (y_j + ℓ * w)).1,
               σ * (GammaTil x_i y_j (x_i + ℓ * u) (y_j + ℓ * w)).2) (Q (G (x_i + ℓ * u))) =
        T.tau (σ * A1 x_i (y_j + ℓ * w), σ * B1 x_i (y_j + ℓ * w)) (T.U v (u * w) (F u)) := by
      intro u
      obtain ⟨harg1, harg2⟩ := GammaTil_split_affine σ K i j u w
      have hpair :
          (σ * (GammaTil x_i y_j (x_i + ℓ * u) (y_j + ℓ * w)).1,
           σ * (GammaTil x_i y_j (x_i + ℓ * u) (y_j + ℓ * w)).2) =
          (σ * A1 x_i (y_j + ℓ * w) + ((u * w) * v.1 + (shiftX u).1),
           σ * B1 x_i (y_j + ℓ * w) + ((u * w) * v.2 + (shiftX u).2)) :=
        Prod.ext harg1 harg2
      rw [hpair,
        T.tau_add (σ * A1 x_i (y_j + ℓ * w), σ * B1 x_i (y_j + ℓ * w))
          ((u * w) * v.1 + (shiftX u).1, (u * w) * v.2 + (shiftX u).2),
        ContinuousLinearMap.comp_apply,
        T.tau_add ((u * w) * v.1, (u * w) * v.2) (shiftX u)]
      rfl
    have hUF_cont : ContinuousOn (fun u => T.U v (u * w) (F u)) (Icc 0 1) := by
      have hvec : ContinuousOn (fun u : ℝ => ((u * w) * v.1, (u * w) * v.2)) (Icc 0 1) :=
        Continuous.continuousOn (by fun_prop)
      exact T.tau_jointly_continuous.comp_continuousOn (hvec.prodMk hF_cont)
    have hUF_int : IntervalIntegrable (fun u => T.U v (u * w) (F u)) volume 0 1 :=
      (hUF_cont.mono (by rw [uIcc_of_le (by norm_num)])).intervalIntegrable
    unfold frozenBlockOp
    rw [gridPt_succ, intervalIntegral_affine_unit (gridPt K i.1) (scaleEll K)]
    have hsplit_tau' : ∀ u : ℝ,
        T.tau (σ * (GammaTil (gridPt K i.1) (gridPt K j.1) (gridPt K i.1 + scaleEll K * u) (y_j + ℓ * w)).1,
               σ * (GammaTil (gridPt K i.1) (gridPt K j.1) (gridPt K i.1 + scaleEll K * u) (y_j + ℓ * w)).2)
          (Q (G (gridPt K i.1 + scaleEll K * u))) =
        T.tau (σ * A1 x_i (y_j + ℓ * w), σ * B1 x_i (y_j + ℓ * w)) (T.U v (u * w) (F u)) :=
      hsplit_tau
    simp_rw [hsplit_tau']
    rw [intervalIntegral.integral_smul, ContinuousLinearMap.intervalIntegral_comp_comm _ hUF_int,
      norm_smul, norm_smul, Real.norm_of_nonneg hℓ.le, Complex.norm_real, Real.norm_eq_abs,
      T.tau_isometry]
    ring
  rw [gridPt_succ, l2Norm_affine_unit hℓ.le, gridPt_succ, l2Norm_affine_unit hℓ.le]
  have hl2_lhs : l2Norm 0 1 (fun w => frozenBlockOp T kw σ K Q i j G (y_j + ℓ * w)) =
      |kw.a x_i y_j| * ℓ * l2Norm 0 1 (fun w => ∫ u in (0 : ℝ)..1, T.U v (u * w) (F u)) := by
    have h1 := l2Norm_congr (a := 0) (b := 1) (by norm_num)
      (F := fun w => frozenBlockOp T kw σ K Q i j G (y_j + ℓ * w))
      (G := fun w => ((|kw.a x_i y_j| * ℓ : ℝ) : ℂ) • ∫ u in (0 : ℝ)..1, T.U v (u * w) (F u))
      (fun w hw => by
        rw [hpoint w hw, norm_smul, Complex.norm_real,
          Real.norm_of_nonneg (mul_nonneg (abs_nonneg _) hℓ.le)])
    rw [h1, l2Norm_const_smul, Complex.norm_real,
      Real.norm_of_nonneg (mul_nonneg (abs_nonneg _) hℓ.le)]
  have hl2_F : l2Norm 0 1 F = l2Norm 0 1 (fun u => Q (G (x_i + ℓ * u))) :=
    l2Norm_congr (by norm_num) (fun u _ => T.tau_isometry _ _)
  rw [hl2_lhs]
  have hdir := dir.bound a₀ b₀ H v S F ha₀ hab hH hF_cont hF_freq hS
  rw [hl2_F] at hdir
  have ha_le : |kw.a x_i y_j| ≤ kw.M_a := kw.bound x_i hxi y_j hyj
  have hMa : 0 ≤ kw.M_a := kw.M_a_nonneg
  have hCdir : 0 ≤ dir.C_dir a₀ b₀ := dir.C_dir_nonneg a₀ b₀
  have hrpow : 0 ≤ (1 + H) ^ (-dir.ε) := Real.rpow_nonneg (by linarith) _
  have hsqrt : 0 ≤ Real.sqrt ℓ := Real.sqrt_nonneg _
  have hl2_out : 0 ≤ l2Norm 0 1 (fun w => ∫ u in (0 : ℝ)..1, T.U v (u * w) (F u)) :=
    l2Norm_nonneg _ _ _
  have hl2_nonneg : 0 ≤ l2Norm 0 1 (fun u => Q (G (x_i + ℓ * u))) := l2Norm_nonneg _ _ _
  calc
    Real.sqrt ℓ * (|kw.a x_i y_j| * ℓ * l2Norm 0 1 (fun w => ∫ u in (0 : ℝ)..1, T.U v (u * w) (F u)))
    _ ≤ Real.sqrt ℓ * (kw.M_a * ℓ * (dir.C_dir a₀ b₀ * (1 + H) ^ (-dir.ε) *
          l2Norm 0 1 (fun u => Q (G (x_i + ℓ * u))))) := by
        have h1 : |kw.a x_i y_j| * ℓ ≤ kw.M_a * ℓ := mul_le_mul_of_nonneg_right ha_le hℓ.le
        have h2 : |kw.a x_i y_j| * ℓ * l2Norm 0 1 (fun w => ∫ u in (0 : ℝ)..1, T.U v (u * w) (F u)) ≤
            kw.M_a * ℓ * (dir.C_dir a₀ b₀ * (1 + H) ^ (-dir.ε) *
              l2Norm 0 1 (fun u => Q (G (x_i + ℓ * u)))) :=
          mul_le_mul h1 hdir hl2_out (mul_nonneg hMa hℓ.le)
        exact mul_le_mul_of_nonneg_left h2 hsqrt
    _ = kw.M_a * ℓ * dir.C_dir a₀ b₀ * (1 + H) ^ (-dir.ε) *
          (Real.sqrt ℓ * l2Norm 0 1 (fun u => Q (G (x_i + ℓ * u)))) := by ring

/-! ### 6. Proposition 4.1(a): high `n`-frequency piece -/

/-- Frequency localization for Proposition 4.1(a): `|k| ≤ K/4`, `K ≤ |n| ≤ 4K` implies
`(3/4) (ℓ² K) ≤ |v_{ij} · (k, n)| ≤ (5 · 2^{3/2}) (ℓ² K)`. -/
theorem prop_pieces_a_freq_bounds {σ K : ℝ} (hσ : σ = 1 ∨ σ = -1) (hK : 1 ≤ K)
    (i j : Fin (scaleJ K)) {k n : ℤ}
    (hk : |(k : ℝ)| ≤ K / 4) (hn1 : K ≤ |(n : ℝ)|) (hn2 : |(n : ℝ)| ≤ 4 * K) :
    (3 / 4 : ℝ) * ((scaleEll K) ^ 2 * K) ≤
      |(rectVec σ K i j).1 * (k : ℝ) + (rectVec σ K i j).2 * (n : ℝ)| ∧
    |(rectVec σ K i j).1 * (k : ℝ) + (rectVec σ K i j).2 * (n : ℝ)| ≤
      (5 * (2 : ℝ) ^ (3 / 2 : ℝ)) * ((scaleEll K) ^ 2 * K) := by
  have hxi : gridPt K i.1 ∈ I_set := gridPt_mem_I hK (Nat.le_of_lt i.2)
  have hyj : gridPt K j.1 ∈ I_set := gridPt_mem_I hK (Nat.le_of_lt j.2)
  have hkap : |κ (gridPt K i.1) (gridPt K j.1)| ≤ 1 := abs_kappa_le_one hxi hyj
  have hD := D_rpow_neg_three_halves_bounds hxi hyj
  have habs_σ : |σ| = 1 := by rcases hσ with rfl | rfl <;> norm_num
  have hgam_lo : 1 ≤ |σ * (D (gridPt K i.1) (gridPt K j.1)) ^ (-(3 / 2 : ℝ))| := by
    rw [abs_mul, habs_σ, one_mul, abs_of_pos (Real.rpow_pos_of_pos (D_pos_of_mem_I hxi hyj) _)]
    exact hD.1
  have hgam_hi : |σ * (D (gridPt K i.1) (gridPt K j.1)) ^ (-(3 / 2 : ℝ))| ≤ (2 : ℝ) ^ (3 / 2 : ℝ) := by
    rw [abs_mul, habs_σ, one_mul, abs_of_pos (Real.rpow_pos_of_pos (D_pos_of_mem_I hxi hyj) _)]
    exact hD.2
  have hdot : (rectVec σ K i j).1 * (k : ℝ) + (rectVec σ K i j).2 * (n : ℝ) =
      (scaleEll K) ^ 2 * (σ * (D (gridPt K i.1) (gridPt K j.1)) ^ (-(3 / 2 : ℝ))) *
        (κ (gridPt K i.1) (gridPt K j.1) * (k : ℝ) + (n : ℝ)) := by
    unfold rectVec; ring
  rw [hdot, abs_mul, abs_mul, abs_of_pos (sq_pos_of_pos (scaleEll_pos hK))]
  have hkn_lo : (3 / 4 : ℝ) * K ≤ |κ (gridPt K i.1) (gridPt K j.1) * (k : ℝ) + (n : ℝ)| := by
    have h1 : |κ (gridPt K i.1) (gridPt K j.1) * (k : ℝ)| ≤ K / 4 := by
      rw [abs_mul]
      calc
        |κ (gridPt K i.1) (gridPt K j.1)| * |(k : ℝ)| ≤ 1 * (K / 4) :=
          mul_le_mul hkap hk (abs_nonneg _) zero_le_one
        _ = K / 4 := one_mul _
    have hrev : |(n : ℝ)| - |κ (gridPt K i.1) (gridPt K j.1) * (k : ℝ)| ≤
        |(n : ℝ) + κ (gridPt K i.1) (gridPt K j.1) * (k : ℝ)| := by
      have htri := abs_sub_abs_le_abs_sub (n : ℝ) (-(κ (gridPt K i.1) (gridPt K j.1) * (k : ℝ)))
      simpa [sub_neg_eq_add, abs_neg] using htri
    rw [add_comm] at hrev
    linarith
  have hkn_hi : |κ (gridPt K i.1) (gridPt K j.1) * (k : ℝ) + (n : ℝ)| ≤ 5 * K := by
    have h1 : |κ (gridPt K i.1) (gridPt K j.1) * (k : ℝ)| ≤ K / 4 := by
      rw [abs_mul]
      calc
        |κ (gridPt K i.1) (gridPt K j.1)| * |(k : ℝ)| ≤ 1 * (K / 4) :=
          mul_le_mul hkap hk (abs_nonneg _) zero_le_one
        _ = K / 4 := one_mul _
    have h2 := abs_add_le (κ (gridPt K i.1) (gridPt K j.1) * (k : ℝ)) (n : ℝ)
    linarith
  have hKpos : 0 < K := by linarith
  have hell2 : 0 ≤ (scaleEll K) ^ 2 := sq_nonneg _
  constructor
  · calc
      (3 / 4 : ℝ) * ((scaleEll K) ^ 2 * K) = (scaleEll K) ^ 2 * 1 * ((3 / 4 : ℝ) * K) := by ring
      _ ≤ (scaleEll K) ^ 2 * |σ * (D (gridPt K i.1) (gridPt K j.1)) ^ (-(3 / 2 : ℝ))| *
            |κ (gridPt K i.1) (gridPt K j.1) * (k : ℝ) + (n : ℝ)| := by gcongr
  · calc
      (scaleEll K) ^ 2 * |σ * (D (gridPt K i.1) (gridPt K j.1)) ^ (-(3 / 2 : ℝ))| *
          |κ (gridPt K i.1) (gridPt K j.1) * (k : ℝ) + (n : ℝ)|
      _ ≤ (scaleEll K) ^ 2 * (2 : ℝ) ^ (3 / 2 : ℝ) * (5 * K) := by gcongr
      _ = (5 * (2 : ℝ) ^ (3 / 2 : ℝ)) * ((scaleEll K) ^ 2 * K) := by ring

/-- Explicit constant for Proposition 4.1(a). -/
def constPiecesA (T : TorusTranslationSpace X) (dir : DirectionalBourgainInput T)
    (kw : KernelWeight) : ℝ :=
  kw.M_a * dir.C_dir (3 / 4) (5 * (2 : ℝ) ^ (3 / 2 : ℝ)) * (4 : ℝ) ^ dir.ε +
    2 * (2 * kw.L_a + 40 * kw.M_a * T.tau_lip_const 5)

/-- `ℓ²(Fin J)` triangle inequality for nonnegative vectors. -/
private lemma sqrt_sum_add_sq_le {J : ℕ} (u v : Fin J → ℝ)
    (hu : ∀ j, 0 ≤ u j) (hv : ∀ j, 0 ≤ v j) :
    Real.sqrt (∑ j : Fin J, (u j + v j) ^ 2) ≤
      Real.sqrt (∑ j : Fin J, u j ^ 2) + Real.sqrt (∑ j : Fin J, v j ^ 2) := by
  have hcs_fin : ∑ j : Fin J, u j * v j ≤
      Real.sqrt (∑ j : Fin J, u j ^ 2) * Real.sqrt (∑ j : Fin J, v j ^ 2) := by
    have h1 := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin J)) u v
    have hpos : 0 ≤ ∑ j : Fin J, u j * v j :=
      Finset.sum_nonneg (fun j _ => mul_nonneg (hu j) (hv j))
    calc
      ∑ j : Fin J, u j * v j = Real.sqrt ((∑ j : Fin J, u j * v j) ^ 2) := (Real.sqrt_sq hpos).symm
      _ ≤ Real.sqrt ((∑ j : Fin J, u j ^ 2) * (∑ j : Fin J, v j ^ 2)) := Real.sqrt_le_sqrt h1
      _ = Real.sqrt (∑ j : Fin J, u j ^ 2) * Real.sqrt (∑ j : Fin J, v j ^ 2) :=
          Real.sqrt_mul (Finset.sum_nonneg (fun _ _ => sq_nonneg _)) _
  have hsq : ∑ j : Fin J, (u j + v j) ^ 2 ≤
      (Real.sqrt (∑ j : Fin J, u j ^ 2) + Real.sqrt (∑ j : Fin J, v j ^ 2)) ^ 2 := by
    have h2 : ∑ j : Fin J, (u j + v j) ^ 2 =
        (∑ j : Fin J, u j ^ 2) + 2 * (∑ j : Fin J, u j * v j) + (∑ j : Fin J, v j ^ 2) := by
      have hexp : ∀ j : Fin J, (u j + v j) ^ 2 = u j ^ 2 + 2 * (u j * v j) + v j ^ 2 :=
        fun j => by ring
      simp_rw [hexp, Finset.sum_add_distrib, ← Finset.mul_sum]
    rw [add_sq, Real.sq_sqrt (Finset.sum_nonneg (fun _ _ => sq_nonneg _)),
      Real.sq_sqrt (Finset.sum_nonneg (fun _ _ => sq_nonneg _))]
    linarith
  calc
    Real.sqrt (∑ j : Fin J, (u j + v j) ^ 2)
    _ ≤ Real.sqrt ((Real.sqrt (∑ j : Fin J, u j ^ 2) + Real.sqrt (∑ j : Fin J, v j ^ 2)) ^ 2) :=
        Real.sqrt_le_sqrt hsq
    _ = Real.sqrt (∑ j : Fin J, u j ^ 2) + Real.sqrt (∑ j : Fin J, v j ^ 2) :=
        Real.sqrt_sq (add_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))

/-- Proposition 4.1(a) (`prop:pieces` (a)): high `n`-frequency estimate
`‖T_σ G‖_{L²(I; X)} ≤ C_a K^{-η} ‖G‖_{L²(I; X)}`. -/
theorem prop_pieces_a (T : TorusTranslationSpace X) (dir : DirectionalBourgainInput T)
    (kw : KernelWeight) {σ K : ℝ} (hσ : σ = 1 ∨ σ = -1) (hK : 1 ≤ K)
    (S : Finset (ℤ × ℤ))
    (hS : ∀ l ∈ S, |(l.1 : ℝ)| ≤ K / 4 ∧ K ≤ |(l.2 : ℝ)| ∧ |(l.2 : ℝ)| ≤ 4 * K)
    {G : ℝ → X} (hG_cont : ContinuousOn G I_set) (hG_freq : ∀ x ∈ I_set, T.HasFreqs S (G x)) :
    l2Norm (-(1 / 2 : ℝ)) (1 / 2) (T_sigma T kw σ G) ≤
      constPiecesA T dir kw * K ^ (-eta dir.ε) * l2Norm (-(1 / 2 : ℝ)) (1 / 2) G := by
  set J := scaleJ K
  set ℓ := scaleEll K
  set H := ℓ ^ 2 * K
  have hKpos : 0 < K := by linarith
  have hHpos : 0 < H := mul_pos (sq_pos_of_pos (scaleEll_pos hK)) hKpos
  set Qid : Fin J → Fin J → (X →L[ℂ] X) := fun _ _ => ContinuousLinearMap.id ℂ X
  have hS5 : ∀ l ∈ S, (|l.1| + |l.2| : ℝ) ≤ 5 * K := by
    intro l hl
    obtain ⟨hk, _, hn2⟩ := hS l hl
    rw [Int.cast_abs, Int.cast_abs]
    linarith
  have hT_eq_sum : ∀ y ∈ I_set,
      T_sigma T kw σ G y = ∑ i : Fin J, blockOp T kw σ K (ContinuousLinearMap.id ℂ X) i G y := by
    intro y hy
    unfold T_sigma blockOp
    have hcont_x : ContinuousOn
        (fun x => (kw.a x y : ℂ) • T.tau (σ * (Gamma x y).1, σ * (Gamma x y).2) (G x)) I_set :=
      (continuousOn_blockIntegrand T kw σ (ContinuousLinearMap.id ℂ X) hG_cont).comp
        (continuousOn_id.prodMk continuousOn_const) (fun x hx => ⟨hx, hy⟩)
    exact (sum_integral_grid hK hcont_x).symm
  set a0 : ℝ := 3 / 4
  set b0 : ℝ := 5 * (2 : ℝ) ^ (3 / 2 : ℝ)
  have ha0 : 0 < a0 := by norm_num [a0]
  have hab0 : a0 < b0 := by
    have h1 : (1 : ℝ) ≤ (2 : ℝ) ^ (3 / 2 : ℝ) := Real.one_le_rpow (by norm_num) (by norm_num)
    dsimp only [a0, b0]; linarith
  set b_star : ℝ := kw.M_a * ℓ * dir.C_dir a0 b0 * (1 + H) ^ (-dir.ε)
  have hb_nonneg : 0 ≤ b_star := by
    have := kw.M_a_nonneg
    have := dir.C_dir_nonneg a0 b0
    have := (scaleEll_pos hK).le
    have : 0 ≤ (1 + H) ^ (-dir.ε) := Real.rpow_nonneg (by linarith) _
    positivity
  have hrect : ∀ i j : Fin J,
      l2Norm (gridPt K j.1) (gridPt K (j.1 + 1))
        (frozenBlockOp T kw σ K (ContinuousLinearMap.id ℂ X) i j G) ≤
      b_star * l2Norm (gridPt K i.1) (gridPt K (i.1 + 1)) G := by
    intro i j
    have hfreq_ij : ∀ l ∈ S,
        a0 * H ≤ |(rectVec σ K i j).1 * (l.1 : ℝ) + (rectVec σ K i j).2 * (l.2 : ℝ)| ∧
        |(rectVec σ K i j).1 * (l.1 : ℝ) + (rectVec σ K i j).2 * (l.2 : ℝ)| ≤ b0 * H := by
      intro l hl
      obtain ⟨hk, hn1, hn2⟩ := hS l hl
      exact prop_pieces_a_freq_bounds hσ hK i j hk hn1 hn2
    simpa [b_star, H] using lem_rect T dir kw hK ha0 hab0 hHpos i j
      (ContinuousLinearMap.id ℂ X) S hfreq_ij hG_cont
      (fun x hx => hG_freq x (grid_subinterval_subset_I hK i hx))
  let c_froz : Fin J → ℝ := fun j =>
    l2Norm (gridPt K j.1) (gridPt K (j.1 + 1))
      (fun y => ∑ i : Fin J, frozenBlockOp T kw σ K (ContinuousLinearMap.id ℂ X) i j G y)
  let c_err : Fin J → ℝ := fun j =>
    l2Norm (gridPt K j.1) (gridPt K (j.1 + 1))
      (fun y => ∑ i : Fin J,
        (blockOp T kw σ K (ContinuousLinearMap.id ℂ X) i G y -
         frozenBlockOp T kw σ K (ContinuousLinearMap.id ℂ X) i j G y))
  let c_tot : Fin J → ℝ := fun j =>
    l2Norm (gridPt K j.1) (gridPt K (j.1 + 1)) (T_sigma T kw σ G)
  have hfroz_row : ∀ j : Fin J,
      c_froz j ≤ b_star * ∑ i : Fin J, l2Norm (gridPt K i.1) (gridPt K (i.1 + 1)) G := by
    intro j
    have htri := l2Norm_sum_le (gridPt_le_succ hK j.1) Finset.univ
      (fun i y => frozenBlockOp T kw σ K (ContinuousLinearMap.id ℂ X) i j G y)
      (fun i _ => by
        have hsub : Icc (gridPt K i.1) (gridPt K (i.1 + 1)) ×ˢ
            Icc (gridPt K j.1) (gridPt K (j.1 + 1)) ⊆ I_set ×ˢ I_set :=
          Set.prod_mono (grid_subinterval_subset_I hK i) (grid_subinterval_subset_I hK j)
        exact continuousOn_intervalIntegral (gridPt_le_succ hK i.1)
          ((continuousOn_frozenIntegrand T kw σ K hK (ContinuousLinearMap.id ℂ X) i j hG_cont).mono hsub))
    calc
      c_froz j ≤ ∑ i : Fin J,
          l2Norm (gridPt K j.1) (gridPt K (j.1 + 1))
            (frozenBlockOp T kw σ K (ContinuousLinearMap.id ℂ X) i j G) := htri
      _ ≤ ∑ i : Fin J, b_star * l2Norm (gridPt K i.1) (gridPt K (i.1 + 1)) G :=
          Finset.sum_le_sum (fun i _ => hrect i j)
      _ = b_star * ∑ i : Fin J, l2Norm (gridPt K i.1) (gridPt K (i.1 + 1)) G := by
          rw [← Finset.mul_sum]
  have hfroz_total : Real.sqrt (∑ j : Fin J, c_froz j ^ 2) ≤
      kw.M_a * dir.C_dir a0 b0 * (1 + H) ^ (-dir.ε) * l2Norm (-(1 / 2 : ℝ)) (1 / 2) G := by
    have hblk := block_l2_norm_bound hb_nonneg
      (fun i => l2Norm (gridPt K i.1) (gridPt K (i.1 + 1)) G) c_froz
      (fun _ => l2Norm_nonneg _ _ _) hfroz_row
    rw [← l2Norm_sq_eq_sum_grid hK hG_cont, Real.sqrt_sq (l2Norm_nonneg _ _ _)] at hblk
    have hJell : (J : ℝ) * b_star = kw.M_a * dir.C_dir a0 b0 * (1 + H) ^ (-dir.ε) := by
      simp only [b_star]
      have h1 : (J : ℝ) * ℓ = 1 := scaleJ_mul_scaleEll hK
      calc
        (J : ℝ) * (kw.M_a * ℓ * dir.C_dir a0 b0 * (1 + H) ^ (-dir.ε))
        _ = ((J : ℝ) * ℓ) * (kw.M_a * dir.C_dir a0 b0 * (1 + H) ^ (-dir.ε)) := by ring
        _ = kw.M_a * dir.C_dir a0 b0 * (1 + H) ^ (-dir.ε) := by rw [h1, one_mul]
    rwa [hJell] at hblk
  have herr_total : Real.sqrt (∑ j : Fin J, c_err j ^ 2) ≤
      (2 * kw.L_a + 40 * kw.M_a * T.tau_lip_const 5) * (ℓ + K * ℓ ^ 3) *
        l2Norm (-(1 / 2 : ℝ)) (1 / 2) G := by
    have hfr := lem_freeze T kw hσ hK zero_le_one S hS5 Qid
      (fun _ _ => ContinuousLinearMap.norm_id_le) (fun _ _ _ hg => hg) hG_cont hG_freq
    simpa [c_err, Qid, mul_one] using hfr
  have htot_le : ∀ j : Fin J, c_tot j ≤ c_froz j + c_err j := by
    intro j
    have hsub_j := grid_subinterval_subset_I hK j
    have hcongr : l2Norm (gridPt K j.1) (gridPt K (j.1 + 1)) (T_sigma T kw σ G) =
        l2Norm (gridPt K j.1) (gridPt K (j.1 + 1))
          (fun y => (∑ i : Fin J, frozenBlockOp T kw σ K (ContinuousLinearMap.id ℂ X) i j G y) +
                    (∑ i : Fin J, (blockOp T kw σ K (ContinuousLinearMap.id ℂ X) i G y -
                                   frozenBlockOp T kw σ K (ContinuousLinearMap.id ℂ X) i j G y))) := by
      apply l2Norm_congr (gridPt_le_succ hK j.1)
      intro y hy
      rw [hT_eq_sum y (hsub_j hy)]
      congr 1
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl (fun i _ => ?_)
      abel
    have hcont1 : ContinuousOn
        (fun y => ∑ i : Fin J, frozenBlockOp T kw σ K (ContinuousLinearMap.id ℂ X) i j G y)
        (Icc (gridPt K j.1) (gridPt K (j.1 + 1))) :=
      continuousOn_finsetSum Finset.univ (fun i _ =>
        continuousOn_intervalIntegral (gridPt_le_succ hK i.1)
          ((continuousOn_frozenIntegrand T kw σ K hK (ContinuousLinearMap.id ℂ X) i j hG_cont).mono
            (Set.prod_mono (grid_subinterval_subset_I hK i) hsub_j)))
    have hcont2 : ContinuousOn
        (fun y => ∑ i : Fin J,
          (blockOp T kw σ K (ContinuousLinearMap.id ℂ X) i G y -
           frozenBlockOp T kw σ K (ContinuousLinearMap.id ℂ X) i j G y))
        (Icc (gridPt K j.1) (gridPt K (j.1 + 1))) :=
      continuousOn_finsetSum Finset.univ (fun i _ =>
        (continuousOn_intervalIntegral (gridPt_le_succ hK i.1)
          ((continuousOn_blockIntegrand T kw σ (ContinuousLinearMap.id ℂ X) hG_cont).mono
            (Set.prod_mono (grid_subinterval_subset_I hK i) hsub_j))).sub
        (continuousOn_intervalIntegral (gridPt_le_succ hK i.1)
          ((continuousOn_frozenIntegrand T kw σ K hK (ContinuousLinearMap.id ℂ X) i j hG_cont).mono
            (Set.prod_mono (grid_subinterval_subset_I hK i) hsub_j))))
    rw [show c_tot j = l2Norm (gridPt K j.1) (gridPt K (j.1 + 1)) (T_sigma T kw σ G) from rfl,
      hcongr]
    exact l2Norm_add_le (gridPt_le_succ hK j.1) hcont1 hcont2
  have hℓ2_tri : Real.sqrt (∑ j : Fin J, c_tot j ^ 2) ≤
      Real.sqrt (∑ j : Fin J, c_froz j ^ 2) + Real.sqrt (∑ j : Fin J, c_err j ^ 2) := by
    have h0 : Real.sqrt (∑ j : Fin J, c_tot j ^ 2) ≤
        Real.sqrt (∑ j : Fin J, (c_froz j + c_err j) ^ 2) :=
      Real.sqrt_le_sqrt (Finset.sum_le_sum (fun j _ =>
        pow_le_pow_left₀ (l2Norm_nonneg _ _ _) (htot_le j) 2))
    exact h0.trans (sqrt_sum_add_sq_le c_froz c_err
      (fun _ => l2Norm_nonneg _ _ _) (fun _ => l2Norm_nonneg _ _ _))
  have hT_cont : ContinuousOn (T_sigma T kw σ G) I_set :=
    continuousOn_intervalIntegral (by norm_num)
      (continuousOn_blockIntegrand T kw σ (ContinuousLinearMap.id ℂ X) hG_cont)
  have hLHS : l2Norm (-(1 / 2 : ℝ)) (1 / 2) (T_sigma T kw σ G) =
      Real.sqrt (∑ j : Fin J, c_tot j ^ 2) := by
    rw [← l2Norm_sq_eq_sum_grid hK hT_cont, Real.sqrt_sq (l2Norm_nonneg _ _ _)]
  rw [hLHS]
  have hd1 : (1 + H) ^ (-dir.ε) ≤ (4 : ℝ) ^ dir.ε * K ^ (-eta dir.ε) :=
    decay_from_one_add_ell_sq_K hK dir.ε_pos
  have hd2 : ℓ + K * ℓ ^ 3 ≤ 2 * K ^ (-eta dir.ε) := by
    linarith [decay_from_ell (ε := dir.ε) hK, decay_from_K_ell_cube (ε := dir.ε) hK]
  have hMa := kw.M_a_nonneg
  have hLa := kw.L_a_nonneg
  have hCd := dir.C_dir_nonneg a0 b0
  have htc := T.tau_lip_const_nonneg 5
  have hGn := l2Norm_nonneg (-(1 / 2 : ℝ)) (1 / 2) G
  have h1 : kw.M_a * dir.C_dir a0 b0 * (1 + H) ^ (-dir.ε) * l2Norm (-(1 / 2 : ℝ)) (1 / 2) G ≤
      (kw.M_a * dir.C_dir a0 b0 * (4 : ℝ) ^ dir.ε) * K ^ (-eta dir.ε) *
        l2Norm (-(1 / 2 : ℝ)) (1 / 2) G := by
    have hstep := mul_le_mul_of_nonneg_left hd1 (mul_nonneg hMa hCd)
    have hstep2 := mul_le_mul_of_nonneg_right hstep hGn
    linarith
  have h2 : (2 * kw.L_a + 40 * kw.M_a * T.tau_lip_const 5) * (ℓ + K * ℓ ^ 3) *
        l2Norm (-(1 / 2 : ℝ)) (1 / 2) G ≤
      (2 * (2 * kw.L_a + 40 * kw.M_a * T.tau_lip_const 5)) * K ^ (-eta dir.ε) *
        l2Norm (-(1 / 2 : ℝ)) (1 / 2) G := by
    have hcoef : 0 ≤ 2 * kw.L_a + 40 * kw.M_a * T.tau_lip_const 5 := by positivity
    have hstep := mul_le_mul_of_nonneg_left hd2 hcoef
    have hstep2 := mul_le_mul_of_nonneg_right hstep hGn
    linarith
  unfold constPiecesA
  linarith

/-! ### 7. The Fold Lemma (`lem:fold`) and Proposition 4.1(b) -/

/-- Schwartz-type integrable cutoff kernel `h_χ : ℝ → ℝ` with cubic decay `|h_χ(s)| ≤ M_h / (1 + |s|³)`. -/
structure FoldKernel where
  h : ℝ → ℝ
  cont : Continuous h
  M_h : ℝ
  M_h_nonneg : 0 ≤ M_h
  decay : ∀ s : ℝ, |h s| ≤ M_h / (1 + |s| ^ 3)

private lemma summable_int_inv_one_add_sq :
    Summable (fun j : ℤ => (1 : ℝ) / (1 + ((j.natAbs : ℝ) ^ 2))) := by
  have hnat : Summable (fun n : ℕ => (1 : ℝ) / (1 + (n : ℝ) ^ 2)) := by
    have h2 : Summable (fun n : ℕ => (1 : ℝ) / ((n : ℝ) ^ 2)) :=
      Real.summable_one_div_nat_pow.mpr (by norm_num)
    refine Summable.of_nonneg_of_le (fun _ => by positivity) (fun n => ?_)
      (h2.add (summable_of_ne_finset_zero (s := {0}) (f := fun n => if n = 0 then (1 : ℝ) else 0)
        (fun n hn => by simp [Finset.notMem_singleton.mp hn])))
    by_cases hn : n = 0
    · subst hn; simp
    · simp only [hn, ↓reduceIte, add_zero]
      have hpos : (0 : ℝ) < (n : ℝ) ^ 2 := by positivity
      exact one_div_le_one_div_of_le hpos (by linarith)
  rw [summable_int_iff_summable_nat_and_neg]
  constructor
  · simpa using hnat
  · simpa using hnat

/-- Uniform majorant for `|h_χ(j + u)|` on `u ∈ [0, 1]`. -/
private lemma foldKernel_unit_majorant (fk : FoldKernel) (j : ℤ) {u : ℝ} (hu : u ∈ Icc (0 : ℝ) 1) :
    |fk.h ((j : ℝ) + u)| ≤ 4 * fk.M_h / (1 + (j.natAbs : ℝ) ^ 2) := by
  have hdec := fk.decay ((j : ℝ) + u)
  have h1 : 1 + (j.natAbs : ℝ) ^ 2 ≤ 4 * (1 + |(j : ℝ) + u| ^ 3) := by
    have hj : (j.natAbs : ℝ) = |(j : ℝ)| := by
      rw [← Int.cast_natCast, Int.natCast_natAbs, Int.cast_abs]
    rw [hj]
    set t := |(j : ℝ) + u|
    have ht0 : 0 ≤ t := abs_nonneg _
    have htri : |(j : ℝ)| ≤ t + 1 := by
      have h := abs_add_le ((j : ℝ) + u) (-u)
      have hu1 : |-u| ≤ 1 := by rw [abs_neg, abs_of_nonneg hu.1]; exact hu.2
      have h2 := add_le_add (le_refl t) hu1
      simpa [t, add_neg_cancel_right] using h.trans h2
    have hsq : |(j : ℝ)| ^ 2 ≤ (t + 1) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) htri 2
    have hpoly : (1 : ℝ) + (t + 1) ^ 2 ≤ 4 * (1 + t ^ 3) := by
      nlinarith [sq_nonneg (2 * t - 1), mul_nonneg (sq_nonneg (2 * t - 1)) ht0,
        sq_nonneg (t - 1 / 2)]
    linarith
  have hden2 : 0 < 1 + (j.natAbs : ℝ) ^ 2 := by positivity
  have hMh := fk.M_h_nonneg
  calc
    |fk.h ((j : ℝ) + u)| ≤ fk.M_h / (1 + |(j : ℝ) + u| ^ 3) := hdec
    _ = 4 * fk.M_h / (4 * (1 + |(j : ℝ) + u| ^ 3)) := by field_simp
    _ ≤ 4 * fk.M_h / (1 + (j.natAbs : ℝ) ^ 2) :=
        div_le_div_of_nonneg_left (by positivity) hden2 h1

theorem FoldKernel.integrable_abs (fk : FoldKernel) : Integrable (fun s => |fk.h s|) volume := by
  have hMh := fk.M_h_nonneg
  have hbound : ∀ s : ℝ, |fk.h s| ≤ (2 * fk.M_h) * (1 + s ^ 2)⁻¹ := by
    intro s
    have hs : 0 ≤ |s| := abs_nonneg s
    have h1 : 1 + s ^ 2 ≤ 2 * (1 + |s| ^ 3) := by
      rw [← sq_abs s]
      nlinarith [sq_nonneg (|s| - 1), mul_nonneg (sq_nonneg (|s| - 1)) hs]
    have hd2 : 0 < 1 + s ^ 2 := by positivity
    calc
      |fk.h s| ≤ fk.M_h / (1 + |s| ^ 3) := fk.decay s
      _ = (2 * fk.M_h) / (2 * (1 + |s| ^ 3)) := by field_simp
      _ ≤ (2 * fk.M_h) / (1 + s ^ 2) := div_le_div_of_nonneg_left (by positivity) hd2 h1
      _ = (2 * fk.M_h) * (1 + s ^ 2)⁻¹ := div_eq_mul_inv _ _
  have hint : Integrable (fun s : ℝ => (2 * fk.M_h) * (1 + s ^ 2)⁻¹) volume :=
    integrable_inv_one_add_sq.const_mul (2 * fk.M_h)
  exact hint.mono' (fk.cont.abs.aestronglyMeasurable)
    (Eventually.of_forall (fun s => by rw [Real.norm_of_nonneg (abs_nonneg _)]; exact hbound s))

theorem FoldKernel.integrable_mul_abs (fk : FoldKernel) :
    Integrable (fun s : ℝ => |s * fk.h s|) volume := by
  have hbound : ∀ s : ℝ, |s * fk.h s| ≤ (2 * fk.M_h) * (1 + s ^ 2)⁻¹ := by
    intro s
    have hs : 0 ≤ |s| := abs_nonneg s
    have h1 : |s| * (1 + s ^ 2) ≤ 2 * (1 + |s| ^ 3) := by
      rw [← sq_abs s]
      nlinarith [sq_nonneg (|s| - 1), mul_nonneg (sq_nonneg (|s| - 1)) hs]
    have hd1 : 0 < 1 + |s| ^ 3 := by positivity
    have hd2 : 0 < 1 + s ^ 2 := by positivity
    calc
      |s * fk.h s| = |s| * |fk.h s| := abs_mul s (fk.h s)
      _ ≤ |s| * (fk.M_h / (1 + |s| ^ 3)) := mul_le_mul_of_nonneg_left (fk.decay s) hs
      _ ≤ (2 * fk.M_h) * (1 + s ^ 2)⁻¹ := by
          rw [← div_eq_mul_inv, mul_div_assoc', div_le_div_iff₀ hd1 hd2]
          nlinarith [fk.M_h_nonneg]
  have hint : Integrable (fun s : ℝ => (2 * fk.M_h) * (1 + s ^ 2)⁻¹) volume :=
    integrable_inv_one_add_sq.const_mul (2 * fk.M_h)
  have hcont : Continuous (fun s : ℝ => |s * fk.h s|) := (continuous_id.mul fk.cont).abs
  exact hint.mono' hcont.aestronglyMeasurable
    (Eventually.of_forall (fun s => by rw [Real.norm_of_nonneg (abs_nonneg _)]; exact hbound s))

/-- The fold multiplier `Q_κ g = ∫_ℝ h_χ(s) τ_{(s/B)(κ, 1)} g ds`. -/
def Q_fold (T : TorusTranslationSpace X) (fk : FoldKernel) (B κ_val : ℝ) (g : X) : X :=
  ∫ s : ℝ, (fk.h s : ℂ) • T.tau ((s / B) * κ_val, s / B) g

theorem Q_fold_integrable (T : TorusTranslationSpace X) (fk : FoldKernel) (B κ_val : ℝ) (g : X) :
    Integrable (fun s : ℝ => (fk.h s : ℂ) • T.tau ((s / B) * κ_val, s / B) g) volume := by
  have hcont : Continuous (fun s : ℝ => (fk.h s : ℂ) • T.tau ((s / B) * κ_val, s / B) g) := by
    have h1 : Continuous (fun s : ℝ => (fk.h s : ℂ)) := Complex.continuous_ofReal.comp fk.cont
    have h2 : Continuous (fun s : ℝ => T.tau ((s / B) * κ_val, s / B) g) :=
      (T.tau_continuous g).comp ((continuous_id.div_const B |>.mul_const κ_val).prodMk
        (continuous_id.div_const B))
    exact h1.smul h2
  exact (fk.integrable_abs.mul_const ‖g‖).mono' hcont.aestronglyMeasurable
    (Eventually.of_forall (fun s => by
      rw [norm_smul, Complex.norm_real, Real.norm_eq_abs, T.tau_isometry]))

/-- Continuity of `(x, y) ↦ Q_fold T fk B (κ x y) (G x)` on `I²`. -/
theorem continuousOn_Q_fold (T : TorusTranslationSpace X) (fk : FoldKernel) (B : ℝ)
    {G : ℝ → X} (hG : ContinuousOn G I_set) :
    ContinuousOn (fun p : ℝ × ℝ => Q_fold T fk B (κ p.1 p.2) (G p.1)) (I_set ×ˢ I_set) := by
  obtain ⟨MG, hMG⟩ := (isCompact_Icc : IsCompact I_set).exists_bound_of_continuousOn hG
  intro p₀ hp₀
  apply MeasureTheory.tendsto_integral_filter_of_dominated_convergence (fun s => |fk.h s| * MG)
  · refine Eventually.of_forall (fun p => ?_)
    have hcont : Continuous (fun s : ℝ => (fk.h s : ℂ) • T.tau ((s / B) * κ p.1 p.2, s / B) (G p.1)) :=
      (Complex.continuous_ofReal.comp fk.cont).smul
        ((T.tau_continuous _).comp ((continuous_id.div_const B |>.mul_const _).prodMk
          (continuous_id.div_const B)))
    exact hcont.aestronglyMeasurable
  · refine eventually_nhdsWithin_of_forall (fun p hp => Eventually.of_forall (fun s => ?_))
    rw [norm_smul, Complex.norm_real, Real.norm_eq_abs, T.tau_isometry]
    exact mul_le_mul_of_nonneg_left (hMG p.1 hp.1) (abs_nonneg _)
  · exact fk.integrable_abs.mul_const MG
  · refine Eventually.of_forall (fun s => ?_)
    have h1 : ContinuousWithinAt (fun p : ℝ × ℝ => ((s / B) * κ p.1 p.2, s / B))
        (I_set ×ˢ I_set) p₀ := by
      unfold κ; fun_prop
    have h2 : ContinuousWithinAt (fun p : ℝ × ℝ => G p.1) (I_set ×ˢ I_set) p₀ :=
      (hG p₀.1 hp₀.1).comp continuousWithinAt_fst (fun _ hp => hp.1)
    exact ((T.tau_jointly_continuous.continuousAt.comp_continuousWithinAt (h1.prodMk h2)).const_smul
      (fk.h s : ℂ))

/-- Replacement bound at the fold (paper lines 735–743):
`‖Q_{κ_1} g - Q_{κ_2} g‖ ≤ (C_lip * ∫ |s h_χ(s)| ds) * (R * |κ_1 - κ_2| / B) * ‖g‖`. -/
theorem Q_fold_sub_bound (T : TorusTranslationSpace X) (fk : FoldKernel)
    {c₁ R B : ℝ} (hR : 0 < R) (hB : 0 < B) (κ₁ κ₂ : ℝ)
    (S : Finset (ℤ × ℤ)) (hS : ∀ l ∈ S, (|l.1| + |l.2| : ℝ) ≤ c₁ * R)
    {g : X} (hg : T.HasFreqs S g) :
    ‖Q_fold T fk B κ₁ g - Q_fold T fk B κ₂ g‖ ≤
      (T.tau_lip_const c₁ * ∫ s : ℝ, |s * fk.h s|) * (R * |κ₁ - κ₂| / B) * ‖g‖ := by
  unfold Q_fold
  rw [← MeasureTheory.integral_sub (Q_fold_integrable T fk B κ₁ g) (Q_fold_integrable T fk B κ₂ g)]
  have hpt : ∀ s : ℝ,
      ‖(fk.h s : ℂ) • T.tau ((s / B) * κ₁, s / B) g -
        (fk.h s : ℂ) • T.tau ((s / B) * κ₂, s / B) g‖ ≤
      (T.tau_lip_const c₁ * (R * |κ₁ - κ₂| / B) * ‖g‖) * |s * fk.h s| := by
    intro s
    rw [← smul_sub, norm_smul, Complex.norm_real, Real.norm_eq_abs]
    have hlip := T.tau_lipschitz c₁ R S ((s / B) * κ₁, s / B) ((s / B) * κ₂, s / B) g hR hS hg
    have hdiff : |(s / B) * κ₁ - (s / B) * κ₂| + |s / B - s / B| = |s| * |κ₁ - κ₂| / B := by
      rw [sub_self, abs_zero, add_zero, ← mul_sub, abs_mul, abs_div, abs_of_pos hB]
      ring
    rw [hdiff] at hlip
    calc
      |fk.h s| * ‖T.tau ((s / B) * κ₁, s / B) g - T.tau ((s / B) * κ₂, s / B) g‖
      _ ≤ |fk.h s| * (T.tau_lip_const c₁ * R * (|s| * |κ₁ - κ₂| / B) * ‖g‖) :=
          mul_le_mul_of_nonneg_left hlip (abs_nonneg _)
      _ = (T.tau_lip_const c₁ * (R * |κ₁ - κ₂| / B) * ‖g‖) * |s * fk.h s| := by
          rw [abs_mul]; ring
  calc
    ‖∫ s : ℝ, ((fk.h s : ℂ) • T.tau ((s / B) * κ₁, s / B) g -
        (fk.h s : ℂ) • T.tau ((s / B) * κ₂, s / B) g)‖
    _ ≤ ∫ s : ℝ, ‖(fk.h s : ℂ) • T.tau ((s / B) * κ₁, s / B) g -
          (fk.h s : ℂ) • T.tau ((s / B) * κ₂, s / B) g‖ :=
        MeasureTheory.norm_integral_le_integral_norm _
    _ ≤ ∫ s : ℝ, (T.tau_lip_const c₁ * (R * |κ₁ - κ₂| / B) * ‖g‖) * |s * fk.h s| :=
        MeasureTheory.integral_mono
          ((Q_fold_integrable T fk B κ₁ g).sub (Q_fold_integrable T fk B κ₂ g)).norm
          (fk.integrable_mul_abs.const_mul _) hpt
    _ = (T.tau_lip_const c₁ * (R * |κ₁ - κ₂| / B) * ‖g‖) * ∫ s : ℝ, |s * fk.h s| :=
        MeasureTheory.integral_const_mul _ _
    _ = (T.tau_lip_const c₁ * ∫ s : ℝ, |s * fk.h s|) * (R * |κ₁ - κ₂| / B) * ‖g‖ := by ring

/-- Explicit constant `∑' j : ℤ, ‖h_χ(j + ·)‖_{L²(0, 1)}` appearing in Lemma 4.4 (`lem:fold`). -/
def foldL2Sum (fk : FoldKernel) : ℝ :=
  ∑' j : ℤ, Real.sqrt (∫ u in (0 : ℝ)..1, |fk.h ((j : ℝ) + u)| ^ 2)

private lemma summable_fold_majorant (fk : FoldKernel) :
    Summable (fun j : ℤ => 4 * fk.M_h / (1 + (j.natAbs : ℝ) ^ 2)) := by
  have h := summable_int_inv_one_add_sq.mul_left (4 * fk.M_h)
  convert h using 1
  funext j; ring

theorem foldL2Sum_summable (fk : FoldKernel) :
    Summable (fun j : ℤ => Real.sqrt (∫ u in (0 : ℝ)..1, |fk.h ((j : ℝ) + u)| ^ 2)) := by
  have hMh := fk.M_h_nonneg
  refine Summable.of_nonneg_of_le (fun _ => Real.sqrt_nonneg _) (fun j => ?_)
    (summable_fold_majorant fk)
  have hcont : ContinuousOn (fun u : ℝ => |fk.h ((j : ℝ) + u)| ^ 2) (Icc 0 1) :=
    ((fk.cont.comp (continuous_const.add continuous_id)).abs.pow 2).continuousOn
  have hbd : ∫ u in (0 : ℝ)..1, |fk.h ((j : ℝ) + u)| ^ 2 ≤
      (4 * fk.M_h / (1 + (j.natAbs : ℝ) ^ 2)) ^ 2 := by
    calc
      ∫ u in (0 : ℝ)..1, |fk.h ((j : ℝ) + u)| ^ 2
      _ ≤ ∫ _u in (0 : ℝ)..1, (4 * fk.M_h / (1 + (j.natAbs : ℝ) ^ 2)) ^ 2 :=
          intervalIntegral.integral_mono_on (by norm_num)
            (hcont.mono (by rw [uIcc_of_le (by norm_num)])).intervalIntegrable
            intervalIntegrable_const
            (fun u hu => pow_le_pow_left₀ (abs_nonneg _) (foldKernel_unit_majorant fk j hu) 2)
      _ = (4 * fk.M_h / (1 + (j.natAbs : ℝ) ^ 2)) ^ 2 := by simp
  calc
    Real.sqrt (∫ u in (0 : ℝ)..1, |fk.h ((j : ℝ) + u)| ^ 2)
    _ ≤ Real.sqrt ((4 * fk.M_h / (1 + (j.natAbs : ℝ) ^ 2)) ^ 2) := Real.sqrt_le_sqrt hbd
    _ = 4 * fk.M_h / (1 + (j.natAbs : ℝ) ^ 2) := Real.sqrt_sq (by positivity)

theorem foldL2Sum_nonneg (fk : FoldKernel) : 0 ≤ foldL2Sum fk :=
  tsum_nonneg (fun _ => Real.sqrt_nonneg _)

/-- Lemma 4.4 (`lem:fold`, the fold lemma): for every `x ∈ I` and every `g` with
`k`-frequencies in `[a_ψ R, b_ψ R]`,
`(∫_I ‖Q_{κ(x, y)} g‖² dy)^{1/2} ≤ C_fold (1 + R / B)^{-ε} ‖g‖`. -/
theorem lem_fold (T : TorusTranslationSpace X) (dir : DirectionalBourgainInput T)
    (fk : FoldKernel) {a_ψ b_ψ R B : ℝ}
    (ha : 0 < a_ψ) (hab : a_ψ < b_ψ) (hR : 0 < R) (hB : 0 < B)
    (x : ℝ) (S : Finset (ℤ × ℤ))
    (hS : ∀ l ∈ S, a_ψ * R ≤ |(l.1 : ℝ)| ∧ |(l.1 : ℝ)| ≤ b_ψ * R)
    {g : X} (hg : T.HasFreqs S g) :
    l2Norm (-(1 / 2 : ℝ)) (1 / 2) (fun y => Q_fold T fk B (κ x y) g) ≤
      (dir.C_dir (a_ψ / 2) (b_ψ / 2) * foldL2Sum fk) * (1 + R / B) ^ (-dir.ε) * ‖g‖ := by
  rw [l2Norm_I_eq_unit]
  set κ₀ : ℝ := κ x (-(1 / 2 : ℝ))
  set v_star : ℝ × ℝ := (1 / (2 * B), 0)
  set H : ℝ := R / B
  have hH : 0 < H := div_pos hR hB
  let F : ℤ → ℝ → X := fun j u =>
    (fk.h ((j : ℝ) + u) : ℂ) • T.tau ((((j : ℝ) + u) / B) * κ₀, ((j : ℝ) + u) / B) g
  let piece : ℤ → ℝ → X := fun j w =>
    T.tau ((j : ℝ) * w / (2 * B), 0) (∫ u in (0 : ℝ)..1, T.U v_star (u * w) (F j u))
  have hF_cont : ∀ j : ℤ, ContinuousOn (F j) (Icc 0 1) := by
    intro j
    have h1 : Continuous (fun u : ℝ => (fk.h ((j : ℝ) + u) : ℂ)) :=
      Complex.continuous_ofReal.comp (fk.cont.comp (continuous_const.add continuous_id))
    have h2 : Continuous (fun u : ℝ => T.tau ((((j : ℝ) + u) / B) * κ₀, ((j : ℝ) + u) / B) g) :=
      (T.tau_continuous g).comp
        ((((continuous_const.add continuous_id).div_const B).mul_const κ₀).prodMk
          ((continuous_const.add continuous_id).div_const B))
    exact (h1.smul h2).continuousOn
  have hQ_eq_tsum : ∀ w : ℝ, Q_fold T fk B (κ x (-(1 / 2 : ℝ) + w)) g = ∑' j : ℤ, piece j w := by
    intro w
    unfold Q_fold
    rw [integral_eq_tsum_unit_intervals (Q_fold_integrable T fk B (κ x (-(1 / 2 : ℝ) + w)) g)]
    congr 1
    funext j
    have hintegrand : ∀ u : ℝ,
        (fk.h ((j : ℝ) + u) : ℂ) •
          T.tau ((((j : ℝ) + u) / B) * κ x (-(1 / 2 : ℝ) + w), ((j : ℝ) + u) / B) g =
        T.tau ((j : ℝ) * w / (2 * B), 0) (T.U v_star (u * w) (F j u)) := by
      intro u
      have harg1 : (((j : ℝ) + u) / B) * κ x (-(1 / 2 : ℝ) + w) =
          (j : ℝ) * w / (2 * B) + ((u * w) * v_star.1 + (((j : ℝ) + u) / B) * κ₀) := by
        rw [kappa_shift_y]; simp only [κ₀, v_star]; ring
      have harg2 : ((j : ℝ) + u) / B =
          0 + ((u * w) * v_star.2 + ((j : ℝ) + u) / B) := by
        simp only [v_star]; ring
      have hpair :
          ((((j : ℝ) + u) / B) * κ x (-(1 / 2 : ℝ) + w), ((j : ℝ) + u) / B) =
          ((j : ℝ) * w / (2 * B) + ((u * w) * v_star.1 + (((j : ℝ) + u) / B) * κ₀),
           0 + ((u * w) * v_star.2 + ((j : ℝ) + u) / B)) := Prod.ext harg1 harg2
      rw [hpair,
        T.tau_add ((j : ℝ) * w / (2 * B), 0)
          ((u * w) * v_star.1 + (((j : ℝ) + u) / B) * κ₀, (u * w) * v_star.2 + ((j : ℝ) + u) / B),
        ContinuousLinearMap.comp_apply,
        T.tau_add ((u * w) * v_star.1, (u * w) * v_star.2) ((((j : ℝ) + u) / B) * κ₀, ((j : ℝ) + u) / B)]
      simp only [F, TorusTranslationSpace.U, ContinuousLinearMap.comp_apply, map_smul]
    simp_rw [hintegrand]
    have hUF_cont : ContinuousOn (fun u => T.U v_star (u * w) (F j u)) (Icc 0 1) :=
      T.tau_jointly_continuous.comp_continuousOn
        ((Continuous.continuousOn (by fun_prop : Continuous fun u : ℝ =>
          ((u * w) * v_star.1, (u * w) * v_star.2))).prodMk (hF_cont j))
    have hUF_int : IntervalIntegrable (fun u => T.U v_star (u * w) (F j u)) volume 0 1 :=
      (hUF_cont.mono (by rw [uIcc_of_le (by norm_num)])).intervalIntegrable
    exact ((T.tau ((j : ℝ) * w / (2 * B), 0)).intervalIntegral_comp_comm hUF_int)
  have hfreq_v : ∀ l ∈ S,
      (a_ψ / 2) * H ≤ |v_star.1 * (l.1 : ℝ) + v_star.2 * (l.2 : ℝ)| ∧
      |v_star.1 * (l.1 : ℝ) + v_star.2 * (l.2 : ℝ)| ≤ (b_ψ / 2) * H := by
    intro l hl
    obtain ⟨h1, h2⟩ := hS l hl
    have h2B : 0 < 2 * B := by positivity
    have hval : |v_star.1 * (l.1 : ℝ) + v_star.2 * (l.2 : ℝ)| = |(l.1 : ℝ)| / (2 * B) := by
      simp only [v_star, zero_mul, add_zero, one_div, inv_mul_eq_div]
      rw [abs_div, abs_of_pos h2B]
    rw [hval]
    constructor
    · rw [le_div_iff₀ h2B]; simp only [H]; field_simp [hB.ne']; linarith
    · rw [div_le_iff₀ h2B]; simp only [H]; field_simp [hB.ne']; linarith
  let L : ℤ → ℝ := fun j =>
    dir.C_dir (a_ψ / 2) (b_ψ / 2) * (1 + H) ^ (-dir.ε) *
      Real.sqrt (∫ u in (0 : ℝ)..1, |fk.h ((j : ℝ) + u)| ^ 2) * ‖g‖
  have hpiece_l2 : ∀ j : ℤ, l2Norm 0 1 (piece j) ≤ L j := by
    intro j
    have hnorm_eq : l2Norm 0 1 (piece j) =
        l2Norm 0 1 (fun w => ∫ u in (0 : ℝ)..1, T.U v_star (u * w) (F j u)) :=
      l2Norm_congr (by norm_num) (fun w _ => T.tau_isometry _ _)
    have hF_freq : ∀ u ∈ Icc (0 : ℝ) 1, T.HasFreqs S (F j u) := fun u _ =>
      T.hasFreqs_smul _ (T.hasFreqs_tau _ hg)
    have hF_l2 : l2Norm 0 1 (F j) =
        Real.sqrt (∫ u in (0 : ℝ)..1, |fk.h ((j : ℝ) + u)| ^ 2) * ‖g‖ := by
      unfold l2Norm
      have h : (fun u => ‖F j u‖ ^ 2) = fun u => |fk.h ((j : ℝ) + u)| ^ 2 * ‖g‖ ^ 2 := by
        funext u
        simp only [F, norm_smul, Complex.norm_real, Real.norm_eq_abs, T.tau_isometry, mul_pow]
      rw [h, intervalIntegral.integral_mul_const,
        Real.sqrt_mul (intervalIntegral.integral_nonneg (by norm_num) (fun _ _ => sq_nonneg _)),
        Real.sqrt_sq (norm_nonneg _)]
    rw [hnorm_eq]
    have hdir := dir.bound (a_ψ / 2) (b_ψ / 2) H v_star S (F j)
      (half_pos ha) (by linarith) hH (hF_cont j) hF_freq hfreq_v
    rw [hF_l2] at hdir
    simpa [L, mul_assoc] using hdir
  let M : ℤ → ℝ := fun j => (4 * fk.M_h / (1 + (j.natAbs : ℝ) ^ 2)) * ‖g‖
  have hM_sum : Summable M := (summable_fold_majorant fk).mul_right ‖g‖
  have hpiece_cont : ∀ j : ℤ, ContinuousOn (piece j) (Icc 0 1) := by
    intro j
    have hK_cont : ContinuousOn (fun p : ℝ × ℝ => T.U v_star (p.1 * p.2) (F j p.1))
        (Icc 0 1 ×ˢ Icc 0 1) := by
      have hvec : ContinuousOn (fun p : ℝ × ℝ => ((p.1 * p.2) * v_star.1, (p.1 * p.2) * v_star.2))
          (Icc 0 1 ×ˢ Icc 0 1) := Continuous.continuousOn (by fun_prop)
      exact T.tau_jointly_continuous.comp_continuousOn
        (hvec.prodMk ((hF_cont j).comp continuousOn_fst (fun _ hp => hp.1)))
    have hint_cont := continuousOn_intervalIntegral
      (K := fun u w => T.U v_star (u * w) (F j u)) (by norm_num : (0 : ℝ) ≤ 1) hK_cont
    have hshift_cont : ContinuousOn (fun w : ℝ => ((j : ℝ) * w / (2 * B), (0 : ℝ))) (Icc 0 1) :=
      Continuous.continuousOn (by fun_prop)
    exact T.tau_jointly_continuous.comp_continuousOn (hshift_cont.prodMk hint_cont)
  have hpiece_bd : ∀ j : ℤ, ∀ w ∈ Icc (0 : ℝ) 1, ‖piece j w‖ ≤ M j := by
    intro j w _
    simp only [piece, T.tau_isometry]
    have hpt : ∀ u ∈ uIoc (0 : ℝ) 1, ‖T.U v_star (u * w) (F j u)‖ ≤ M j := by
      intro u hu
      rw [uIoc_of_le (by norm_num)] at hu
      rw [TorusTranslationSpace.U, T.tau_isometry]
      simp only [F, norm_smul, Complex.norm_real, Real.norm_eq_abs, T.tau_isometry, M]
      exact mul_le_mul_of_nonneg_right (foldKernel_unit_majorant fk j (Ioc_subset_Icc_self hu))
        (norm_nonneg _)
    have hbd := intervalIntegral.norm_integral_le_of_norm_le_const hpt
    simpa using hbd
  have hL_sum : Summable L := by
    have h := ((foldL2Sum_summable fk).mul_left
      (dir.C_dir (a_ψ / 2) (b_ψ / 2) * (1 + H) ^ (-dir.ε))).mul_right ‖g‖
    simpa [L, mul_assoc] using h
  have hMh := fk.M_h_nonneg
  have htsum := (l2Norm_tsum_le hpiece_cont (fun j => by dsimp [M]; positivity) hM_sum hpiece_bd
    (fun j => by
      dsimp [L]
      have := dir.C_dir_nonneg (a_ψ / 2) (b_ψ / 2)
      have : 0 ≤ (1 + H) ^ (-dir.ε) := Real.rpow_nonneg (by linarith) _
      positivity) hL_sum hpiece_l2).2
  have hL_tsum : ∑' j : ℤ, L j =
      (dir.C_dir (a_ψ / 2) (b_ψ / 2) * foldL2Sum fk) * (1 + H) ^ (-dir.ε) * ‖g‖ := by
    simp only [L]
    rw [tsum_mul_right, tsum_mul_left]
    unfold foldL2Sum
    ring
  simp_rw [hQ_eq_tsum]
  linarith

/-- Frequency localization for the away-from-fold dyadic pieces in Proposition 4.1(b). -/
theorem prop_pieces_b_away_freq_bounds {σ R : ℝ} (hσ : σ = 1 ∨ σ = -1) (hR : 1 ≤ R)
    (i j : Fin (scaleJ R)) (h : ℕ) {k n : ℤ}
    (h1 : (2 : ℝ) ^ h * scaleB R ≤ |κ (gridPt R i.1) (gridPt R j.1) * (k : ℝ) + (n : ℝ)|)
    (h2 : |κ (gridPt R i.1) (gridPt R j.1) * (k : ℝ) + (n : ℝ)| ≤ 4 * (2 : ℝ) ^ h * scaleB R) :
    (1 : ℝ) * ((scaleEll R) ^ 2 * (2 : ℝ) ^ h * scaleB R) ≤
      |(rectVec σ R i j).1 * (k : ℝ) + (rectVec σ R i j).2 * (n : ℝ)| ∧
    |(rectVec σ R i j).1 * (k : ℝ) + (rectVec σ R i j).2 * (n : ℝ)| ≤
      (4 * (2 : ℝ) ^ (3 / 2 : ℝ)) * ((scaleEll R) ^ 2 * (2 : ℝ) ^ h * scaleB R) := by
  have hxi : gridPt R i.1 ∈ I_set := gridPt_mem_I hR (Nat.le_of_lt i.2)
  have hyj : gridPt R j.1 ∈ I_set := gridPt_mem_I hR (Nat.le_of_lt j.2)
  have hD := D_rpow_neg_three_halves_bounds hxi hyj
  have habs_σ : |σ| = 1 := by rcases hσ with rfl | rfl <;> norm_num
  have hgam_lo : 1 ≤ |σ * (D (gridPt R i.1) (gridPt R j.1)) ^ (-(3 / 2 : ℝ))| := by
    rw [abs_mul, habs_σ, one_mul, abs_of_pos (Real.rpow_pos_of_pos (D_pos_of_mem_I hxi hyj) _)]
    exact hD.1
  have hgam_hi : |σ * (D (gridPt R i.1) (gridPt R j.1)) ^ (-(3 / 2 : ℝ))| ≤ (2 : ℝ) ^ (3 / 2 : ℝ) := by
    rw [abs_mul, habs_σ, one_mul, abs_of_pos (Real.rpow_pos_of_pos (D_pos_of_mem_I hxi hyj) _)]
    exact hD.2
  have hdot : (rectVec σ R i j).1 * (k : ℝ) + (rectVec σ R i j).2 * (n : ℝ) =
      (scaleEll R) ^ 2 * (σ * (D (gridPt R i.1) (gridPt R j.1)) ^ (-(3 / 2 : ℝ))) *
        (κ (gridPt R i.1) (gridPt R j.1) * (k : ℝ) + (n : ℝ)) := by
    unfold rectVec; ring
  rw [hdot, abs_mul, abs_mul, abs_of_pos (sq_pos_of_pos (scaleEll_pos hR))]
  have hell2 : 0 ≤ (scaleEll R) ^ 2 := sq_nonneg _
  have hBpos : 0 < scaleB R := scaleB_pos hR
  have h2B : 0 ≤ (2 : ℝ) ^ h * scaleB R := by positivity
  constructor
  · calc
      1 * ((scaleEll R) ^ 2 * (2 : ℝ) ^ h * scaleB R)
      _ = (scaleEll R) ^ 2 * 1 * ((2 : ℝ) ^ h * scaleB R) := by ring
      _ ≤ (scaleEll R) ^ 2 * |σ * (D (gridPt R i.1) (gridPt R j.1)) ^ (-(3 / 2 : ℝ))| *
            |κ (gridPt R i.1) (gridPt R j.1) * (k : ℝ) + (n : ℝ)| := by gcongr
  · calc
      (scaleEll R) ^ 2 * |σ * (D (gridPt R i.1) (gridPt R j.1)) ^ (-(3 / 2 : ℝ))| *
          |κ (gridPt R i.1) (gridPt R j.1) * (k : ℝ) + (n : ℝ)|
      _ ≤ (scaleEll R) ^ 2 * (2 : ℝ) ^ (3 / 2 : ℝ) * (4 * (2 : ℝ) ^ h * scaleB R) := by gcongr
      _ = (4 * (2 : ℝ) ^ (3 / 2 : ℝ)) * ((scaleEll R) ^ 2 * (2 : ℝ) ^ h * scaleB R) := by ring

/-- Dyadic away-from-fold decomposition of `Id - Q_{ij}` on a finite frequency set `S`
(corresponding to `Id - χ(L_{ij}/B) = ∑_{h < H_max} d(L_{ij}/(2^h B))` in paper line 722). -/
structure AwayFoldDecomp (T : TorusTranslationSpace X) (fk : FoldKernel) (R : ℝ)
    (S : Finset (ℤ × ℤ)) where
  Q_fold_op : Fin (scaleJ R) → Fin (scaleJ R) → (X →L[ℂ] X)
  Q_fold_eq : ∀ i j g, Q_fold_op i j g =
    Q_fold T fk (scaleB R) (κ (gridPt R i.1) (gridPt R j.1)) g
  C₀ : ℝ
  C₀_nonneg : 0 ≤ C₀
  away_norm : ∀ i j, ‖ContinuousLinearMap.id ℂ X - Q_fold_op i j‖ ≤ C₀
  away_freq : ∀ i j g, T.HasFreqs S g →
    T.HasFreqs S ((ContinuousLinearMap.id ℂ X - Q_fold_op i j) g)
  H_max : ℕ
  D_dyad : Fin (scaleJ R) → Fin (scaleJ R) → ℕ → (X →L[ℂ] X)
  C_d : ℝ
  C_d_nonneg : 0 ≤ C_d
  D_norm : ∀ i j h, ‖D_dyad i j h‖ ≤ C_d
  D_sum : ∀ i j g, T.HasFreqs S g →
    (ContinuousLinearMap.id ℂ X - Q_fold_op i j) g =
      ∑ h ∈ Finset.range H_max, D_dyad i j h g
  D_band : ∀ i j h, ∃ S_h : Finset (ℤ × ℤ),
    (∀ l ∈ S_h, (2 : ℝ) ^ h * scaleB R ≤ |κ (gridPt R i.1) (gridPt R j.1) * (l.1 : ℝ) + (l.2 : ℝ)| ∧
                |κ (gridPt R i.1) (gridPt R j.1) * (l.1 : ℝ) + (l.2 : ℝ)| ≤ 4 * (2 : ℝ) ^ h * scaleB R) ∧
    (∀ g, T.HasFreqs S g → T.HasFreqs S_h (D_dyad i j h g))

/-- Explicit constant for Proposition 4.1(b). -/
def constPiecesB (T : TorusTranslationSpace X) (dir : DirectionalBourgainInput T)
    (kw : KernelWeight) (fk : FoldKernel) (a_ψ b_ψ c₁ C₀ C_d : ℝ) : ℝ :=
  kw.M_a * C_d * dir.C_dir 1 (4 * (2 : ℝ) ^ (3 / 2 : ℝ)) *
      ((4 : ℝ) ^ dir.ε / (1 - (2 : ℝ) ^ (-dir.ε))) +
    2 * (2 * kw.L_a + 40 * kw.M_a * T.tau_lip_const c₁) * C₀ +
    kw.M_a * (T.tau_lip_const c₁ * ∫ s : ℝ, |s * fk.h s|) +
    kw.M_a * (dir.C_dir (a_ψ / 2) (b_ψ / 2) * foldL2Sum fk)

/-- Proposition 4.1(b) (`prop:pieces` (b)): low `n`-frequency estimate (combining
away-from-fold dyadic decomposition + freezing + fold replacement + Minkowski + `lem_fold`). -/
theorem prop_pieces_b (T : TorusTranslationSpace X) (dir : DirectionalBourgainInput T)
    (kw : KernelWeight) (fk : FoldKernel)
    {σ R a_ψ b_ψ c₁ : ℝ} (hσ : σ = 1 ∨ σ = -1) (hR : 1 ≤ R)
    (ha : 0 < a_ψ) (hab : a_ψ < b_ψ)
    (S : Finset (ℤ × ℤ))
    (hS_k : ∀ l ∈ S, a_ψ * R ≤ |(l.1 : ℝ)| ∧ |(l.1 : ℝ)| ≤ b_ψ * R)
    (hS_tot : ∀ l ∈ S, (|l.1| + |l.2| : ℝ) ≤ c₁ * R)
    (dec : AwayFoldDecomp T fk R S)
    {G : ℝ → X} (hG_cont : ContinuousOn G I_set) (hG_freq : ∀ x ∈ I_set, T.HasFreqs S (G x)) :
    l2Norm (-(1 / 2 : ℝ)) (1 / 2) (T_sigma T kw σ G) ≤
      constPiecesB T dir kw fk a_ψ b_ψ c₁ dec.C₀ dec.C_d * R ^ (-eta dir.ε) *
        l2Norm (-(1 / 2 : ℝ)) (1 / 2) G := by
  set J := scaleJ R
  set ℓ := scaleEll R
  set B := scaleB R
  have hRpos : 0 < R := by linarith
  have hBpos : 0 < B := scaleB_pos hR
  have hℓpos : 0 < ℓ := scaleEll_pos hR
  set Q_aw : Fin J → Fin J → (X →L[ℂ] X) := fun i j =>
    ContinuousLinearMap.id ℂ X - dec.Q_fold_op i j
  let W_aw : Fin J → ℝ → X := fun j y => ∑ i : Fin J, blockOp T kw σ R (Q_aw i j) i G y
  let W_aw_froz : Fin J → ℝ → X := fun j y =>
    ∑ i : Fin J, frozenBlockOp T kw σ R (Q_aw i j) i j G y
  let W_fold : Fin J → ℝ → X := fun j y =>
    ∑ i : Fin J, blockOp T kw σ R (dec.Q_fold_op i j) i G y
  let Z : ℝ → X := fun y =>
    ∫ x in (-(1 / 2 : ℝ))..(1 / 2 : ℝ),
      (kw.a x y : ℂ) • T.tau (σ * (Gamma x y).1, σ * (Gamma x y).2)
        (Q_fold T fk B (κ x y) (G x))
  have hT_split : ∀ j : Fin J, ∀ y ∈ Icc (gridPt R j.1) (gridPt R (j.1 + 1)),
      T_sigma T kw σ G y = W_aw j y + W_fold j y := by
    intro j y hy
    have hyI : y ∈ I_set := grid_subinterval_subset_I hR j hy
    unfold T_sigma
    have hcont_x : ContinuousOn
        (fun x => (kw.a x y : ℂ) • T.tau (σ * (Gamma x y).1, σ * (Gamma x y).2) (G x)) I_set :=
      (continuousOn_blockIntegrand T kw σ (ContinuousLinearMap.id ℂ X) hG_cont).comp
        (continuousOn_id.prodMk continuousOn_const) (fun x hx => ⟨hx, hyI⟩)
    rw [← sum_integral_grid hR hcont_x]
    simp only [W_aw, W_fold, blockOp, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl (fun i _ => ?_)
    have hsub_i : uIcc (gridPt R i.1) (gridPt R (i.1 + 1)) ⊆ I_set := by
      rw [uIcc_of_le (gridPt_le_succ hR i.1)]; exact grid_subinterval_subset_I hR i
    have hint1 : IntervalIntegrable
        (fun x => (kw.a x y : ℂ) • T.tau (σ * (Gamma x y).1, σ * (Gamma x y).2) (Q_aw i j (G x)))
        volume (gridPt R i.1) (gridPt R (i.1 + 1)) :=
      ((continuousOn_blockIntegrand T kw σ (Q_aw i j) hG_cont).comp
        (continuousOn_id.prodMk continuousOn_const) (fun x hx => ⟨hsub_i hx, hyI⟩)).intervalIntegrable
    have hint2 : IntervalIntegrable
        (fun x => (kw.a x y : ℂ) • T.tau (σ * (Gamma x y).1, σ * (Gamma x y).2)
          (dec.Q_fold_op i j (G x)))
        volume (gridPt R i.1) (gridPt R (i.1 + 1)) :=
      ((continuousOn_blockIntegrand T kw σ (dec.Q_fold_op i j) hG_cont).comp
        (continuousOn_id.prodMk continuousOn_const) (fun x hx => ⟨hsub_i hx, hyI⟩)).intervalIntegrable
    rw [← intervalIntegral.integral_add hint1 hint2]
    apply intervalIntegral.integral_congr
    intro x _
    dsimp only
    rw [← smul_add, ← map_add]
    simp [Q_aw]
  -- PART 1: Away from the fold
  set b0_aw : ℝ := 4 * (2 : ℝ) ^ (3 / 2 : ℝ)
  have hb0_aw : (1 : ℝ) < b0_aw := by
    have h1 : (1 : ℝ) ≤ (2 : ℝ) ^ (3 / 2 : ℝ) := Real.one_le_rpow (by norm_num) (by norm_num)
    dsimp only [b0_aw]; linarith
  set b_star_aw : ℝ := kw.M_a * ℓ * dec.C_d * dir.C_dir 1 b0_aw *
      ((ℓ ^ 2 * B) ^ (-dir.ε) / (1 - (2 : ℝ) ^ (-dir.ε)))
  have hb_aw_nonneg : 0 ≤ b_star_aw := by
    have := kw.M_a_nonneg
    have := dec.C_d_nonneg
    have := dir.C_dir_nonneg 1 b0_aw
    have := one_sub_two_rpow_neg_pos dir.ε_pos
    have : 0 ≤ (ℓ ^ 2 * B) ^ (-dir.ε) := Real.rpow_nonneg (by positivity) _
    positivity
  have hrect_aw : ∀ i j : Fin J,
      l2Norm (gridPt R j.1) (gridPt R (j.1 + 1)) (frozenBlockOp T kw σ R (Q_aw i j) i j G) ≤
        b_star_aw * l2Norm (gridPt R i.1) (gridPt R (i.1 + 1)) G := by
    intro i j
    have hsub_i : uIcc (gridPt R i.1) (gridPt R (i.1 + 1)) ⊆ I_set := by
      rw [uIcc_of_le (gridPt_le_succ hR i.1)]; exact grid_subinterval_subset_I hR i
    have hdeq : ∀ y ∈ Icc (gridPt R j.1) (gridPt R (j.1 + 1)),
        frozenBlockOp T kw σ R (Q_aw i j) i j G y =
          ∑ h ∈ Finset.range dec.H_max, frozenBlockOp T kw σ R (dec.D_dyad i j h) i j G y := by
      intro y hy
      have hyI : y ∈ I_set := grid_subinterval_subset_I hR j hy
      unfold frozenBlockOp
      rw [← intervalIntegral.integral_finsetSum]
      · apply intervalIntegral.integral_congr
        intro x hx
        dsimp only
        have hxI : x ∈ I_set := hsub_i hx
        rw [show Q_aw i j (G x) = ∑ h ∈ Finset.range dec.H_max, dec.D_dyad i j h (G x) from
            dec.D_sum i j (G x) (hG_freq x hxI), map_sum, Finset.smul_sum]
      · intro h _
        exact ((continuousOn_frozenIntegrand T kw σ R hR (dec.D_dyad i j h) i j hG_cont).comp
          (continuousOn_id.prodMk continuousOn_const) (fun x hx => ⟨hsub_i hx, hyI⟩)).intervalIntegrable
    rw [l2Norm_congr (gridPt_le_succ hR j.1) (fun y hy => by rw [hdeq y hy])]
    have htri := l2Norm_sum_le (gridPt_le_succ hR j.1) (Finset.range dec.H_max)
      (fun h y => frozenBlockOp T kw σ R (dec.D_dyad i j h) i j G y)
      (fun h _ => continuousOn_intervalIntegral (gridPt_le_succ hR i.1)
        ((continuousOn_frozenIntegrand T kw σ R hR (dec.D_dyad i j h) i j hG_cont).mono
          (Set.prod_mono (grid_subinterval_subset_I hR i) (grid_subinterval_subset_I hR j))))
    have hterm_h : ∀ h ∈ Finset.range dec.H_max,
        l2Norm (gridPt R j.1) (gridPt R (j.1 + 1)) (frozenBlockOp T kw σ R (dec.D_dyad i j h) i j G) ≤
          (kw.M_a * ℓ * dec.C_d * dir.C_dir 1 b0_aw *
            l2Norm (gridPt R i.1) (gridPt R (i.1 + 1)) G) *
            (1 + (2 : ℝ) ^ h * (ℓ ^ 2 * B)) ^ (-dir.ε) := by
      intro h _
      obtain ⟨S_h, hS_h_bd, hS_h_freq⟩ := dec.D_band i j h
      set H_h : ℝ := (2 : ℝ) ^ h * (ℓ ^ 2 * B)
      have hH_h_pos : 0 < H_h := by positivity
      have hfreq_h : ∀ l ∈ S_h,
          1 * H_h ≤ |(rectVec σ R i j).1 * (l.1 : ℝ) + (rectVec σ R i j).2 * (l.2 : ℝ)| ∧
          |(rectVec σ R i j).1 * (l.1 : ℝ) + (rectVec σ R i j).2 * (l.2 : ℝ)| ≤ b0_aw * H_h := by
        intro l hl
        obtain ⟨h1, h2⟩ := hS_h_bd l hl
        have hb := prop_pieces_b_away_freq_bounds hσ hR i j h h1 h2
        simpa [H_h, b0_aw, mul_assoc, mul_left_comm, mul_comm] using hb
      have hrec := lem_rect T dir kw hR zero_lt_one hb0_aw hH_h_pos i j (dec.D_dyad i j h) S_h
        hfreq_h hG_cont (fun x hx => hS_h_freq (G x) (hG_freq x (grid_subinterval_subset_I hR i hx)))
      have hD_l2 : l2Norm (gridPt R i.1) (gridPt R (i.1 + 1)) (fun x => dec.D_dyad i j h (G x)) ≤
          dec.C_d * l2Norm (gridPt R i.1) (gridPt R (i.1 + 1)) G := by
        unfold l2Norm
        have h1 : ∫ x in (gridPt R i.1)..(gridPt R (i.1 + 1)), ‖dec.D_dyad i j h (G x)‖ ^ 2 ≤
            dec.C_d ^ 2 * ∫ x in (gridPt R i.1)..(gridPt R (i.1 + 1)), ‖G x‖ ^ 2 := by
          rw [← intervalIntegral.integral_const_mul]
          apply intervalIntegral.integral_mono_on (gridPt_le_succ hR i.1)
            ((((dec.D_dyad i j h).continuous.comp_continuousOn hG_cont).norm.pow 2).mono
              hsub_i).intervalIntegrable
            ((continuousOn_const.mul ((hG_cont.norm.pow 2).mono hsub_i)).intervalIntegrable)
          intro x _
          have hn : ‖dec.D_dyad i j h (G x)‖ ≤ dec.C_d * ‖G x‖ :=
            (ContinuousLinearMap.le_opNorm _ _).trans
              (mul_le_mul_of_nonneg_right (dec.D_norm i j h) (norm_nonneg _))
          have hsq := pow_le_pow_left₀ (norm_nonneg _) hn 2
          rwa [mul_pow] at hsq
        calc
          Real.sqrt (∫ x in (gridPt R i.1)..(gridPt R (i.1 + 1)), ‖dec.D_dyad i j h (G x)‖ ^ 2)
          _ ≤ Real.sqrt (dec.C_d ^ 2 * ∫ x in (gridPt R i.1)..(gridPt R (i.1 + 1)), ‖G x‖ ^ 2) :=
              Real.sqrt_le_sqrt h1
          _ = dec.C_d * Real.sqrt (∫ x in (gridPt R i.1)..(gridPt R (i.1 + 1)), ‖G x‖ ^ 2) := by
              rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq dec.C_d_nonneg]
      have hcoef : 0 ≤ kw.M_a * ℓ * dir.C_dir 1 b0_aw * (1 + H_h) ^ (-dir.ε) := by
        have := kw.M_a_nonneg
        have := dir.C_dir_nonneg 1 b0_aw
        have : 0 ≤ (1 + H_h) ^ (-dir.ε) := Real.rpow_nonneg (by linarith) _
        positivity
      calc
        l2Norm (gridPt R j.1) (gridPt R (j.1 + 1)) (frozenBlockOp T kw σ R (dec.D_dyad i j h) i j G)
        _ ≤ kw.M_a * ℓ * dir.C_dir 1 b0_aw * (1 + H_h) ^ (-dir.ε) *
              (dec.C_d * l2Norm (gridPt R i.1) (gridPt R (i.1 + 1)) G) :=
            hrec.trans (mul_le_mul_of_nonneg_left hD_l2 hcoef)
        _ = (kw.M_a * ℓ * dec.C_d * dir.C_dir 1 b0_aw *
              l2Norm (gridPt R i.1) (gridPt R (i.1 + 1)) G) *
              (1 + (2 : ℝ) ^ h * (ℓ ^ 2 * B)) ^ (-dir.ε) := by ring
    have hgeom := finset_sum_away_from_fold dir.ε_pos (by positivity : 0 < ℓ ^ 2 * B) dec.H_max
    have hcoef_pos : 0 ≤ kw.M_a * ℓ * dec.C_d * dir.C_dir 1 b0_aw *
        l2Norm (gridPt R i.1) (gridPt R (i.1 + 1)) G := by
      have := kw.M_a_nonneg; have := dec.C_d_nonneg; have := dir.C_dir_nonneg 1 b0_aw
      have := l2Norm_nonneg (gridPt R i.1) (gridPt R (i.1 + 1)) G
      positivity
    calc
      l2Norm (gridPt R j.1) (gridPt R (j.1 + 1))
        (fun y => ∑ h ∈ Finset.range dec.H_max, frozenBlockOp T kw σ R (dec.D_dyad i j h) i j G y)
      _ ≤ ∑ h ∈ Finset.range dec.H_max,
            l2Norm (gridPt R j.1) (gridPt R (j.1 + 1)) (frozenBlockOp T kw σ R (dec.D_dyad i j h) i j G) := htri
      _ ≤ ∑ h ∈ Finset.range dec.H_max,
            (kw.M_a * ℓ * dec.C_d * dir.C_dir 1 b0_aw *
              l2Norm (gridPt R i.1) (gridPt R (i.1 + 1)) G) *
              (1 + (2 : ℝ) ^ h * (ℓ ^ 2 * B)) ^ (-dir.ε) := Finset.sum_le_sum hterm_h
      _ = (kw.M_a * ℓ * dec.C_d * dir.C_dir 1 b0_aw *
            l2Norm (gridPt R i.1) (gridPt R (i.1 + 1)) G) *
            ∑ h ∈ Finset.range dec.H_max, (1 + (2 : ℝ) ^ h * (ℓ ^ 2 * B)) ^ (-dir.ε) := by
          rw [← Finset.mul_sum]
      _ ≤ (kw.M_a * ℓ * dec.C_d * dir.C_dir 1 b0_aw *
            l2Norm (gridPt R i.1) (gridPt R (i.1 + 1)) G) *
            ((ℓ ^ 2 * B) ^ (-dir.ε) / (1 - (2 : ℝ) ^ (-dir.ε))) :=
          mul_le_mul_of_nonneg_left hgeom hcoef_pos
      _ = b_star_aw * l2Norm (gridPt R i.1) (gridPt R (i.1 + 1)) G := by ring
  let c1 : Fin J → ℝ := fun j => l2Norm (gridPt R j.1) (gridPt R (j.1 + 1)) (W_aw_froz j)
  let c2 : Fin J → ℝ := fun j =>
    l2Norm (gridPt R j.1) (gridPt R (j.1 + 1)) (fun y => W_aw j y - W_aw_froz j y)
  let c3 : Fin J → ℝ := fun j =>
    l2Norm (gridPt R j.1) (gridPt R (j.1 + 1)) (fun y => W_fold j y - Z y)
  let c4 : Fin J → ℝ := fun j => l2Norm (gridPt R j.1) (gridPt R (j.1 + 1)) Z
  let c_tot : Fin J → ℝ := fun j => l2Norm (gridPt R j.1) (gridPt R (j.1 + 1)) (T_sigma T kw σ G)
  have hGn := l2Norm_nonneg (-(1 / 2 : ℝ)) (1 / 2) G
  have hc1_bound : Real.sqrt (∑ j : Fin J, c1 j ^ 2) ≤
      (kw.M_a * dec.C_d * dir.C_dir 1 b0_aw * ((4 : ℝ) ^ dir.ε / (1 - (2 : ℝ) ^ (-dir.ε)))) *
        R ^ (-eta dir.ε) * l2Norm (-(1 / 2 : ℝ)) (1 / 2) G := by
    have hrow : ∀ j : Fin J,
        c1 j ≤ b_star_aw * ∑ i : Fin J, l2Norm (gridPt R i.1) (gridPt R (i.1 + 1)) G := by
      intro j
      have htri := l2Norm_sum_le (gridPt_le_succ hR j.1) Finset.univ
        (fun i y => frozenBlockOp T kw σ R (Q_aw i j) i j G y)
        (fun i _ => continuousOn_intervalIntegral (gridPt_le_succ hR i.1)
          ((continuousOn_frozenIntegrand T kw σ R hR (Q_aw i j) i j hG_cont).mono
            (Set.prod_mono (grid_subinterval_subset_I hR i) (grid_subinterval_subset_I hR j))))
      calc
        c1 j ≤ ∑ i : Fin J, l2Norm (gridPt R j.1) (gridPt R (j.1 + 1))
            (frozenBlockOp T kw σ R (Q_aw i j) i j G) := htri
        _ ≤ ∑ i : Fin J, b_star_aw * l2Norm (gridPt R i.1) (gridPt R (i.1 + 1)) G :=
            Finset.sum_le_sum (fun i _ => hrect_aw i j)
        _ = b_star_aw * ∑ i : Fin J, l2Norm (gridPt R i.1) (gridPt R (i.1 + 1)) G := by
            rw [← Finset.mul_sum]
    have hblk := block_l2_norm_bound hb_aw_nonneg
      (fun i => l2Norm (gridPt R i.1) (gridPt R (i.1 + 1)) G) c1
      (fun _ => l2Norm_nonneg _ _ _) hrow
    rw [← l2Norm_sq_eq_sum_grid hR hG_cont, Real.sqrt_sq hGn] at hblk
    have hJell : (J : ℝ) * b_star_aw =
        kw.M_a * dec.C_d * dir.C_dir 1 b0_aw *
          ((ℓ ^ 2 * B) ^ (-dir.ε) / (1 - (2 : ℝ) ^ (-dir.ε))) := by
      have h1 : (J : ℝ) * ℓ = 1 := scaleJ_mul_scaleEll hR
      calc
        (J : ℝ) * b_star_aw
        _ = ((J : ℝ) * ℓ) * (kw.M_a * dec.C_d * dir.C_dir 1 b0_aw *
              ((ℓ ^ 2 * B) ^ (-dir.ε) / (1 - (2 : ℝ) ^ (-dir.ε)))) := by
            simp only [b_star_aw]; ring
        _ = _ := by rw [h1, one_mul]
    rw [hJell] at hblk
    have hd := decay_from_ell_sq_B hR dir.ε_pos
    have hden := one_sub_two_rpow_neg_pos dir.ε_pos
    have hcoef : 0 ≤ kw.M_a * dec.C_d * dir.C_dir 1 b0_aw := by
      have := kw.M_a_nonneg; have := dec.C_d_nonneg; have := dir.C_dir_nonneg 1 b0_aw; positivity
    have hdiv : (ℓ ^ 2 * B) ^ (-dir.ε) / (1 - (2 : ℝ) ^ (-dir.ε)) ≤
        ((4 : ℝ) ^ dir.ε / (1 - (2 : ℝ) ^ (-dir.ε))) * R ^ (-eta dir.ε) := by
      rw [div_mul_eq_mul_div]
      exact div_le_div_of_nonneg_right hd hden.le
    calc
      Real.sqrt (∑ j : Fin J, c1 j ^ 2)
      _ ≤ (kw.M_a * dec.C_d * dir.C_dir 1 b0_aw *
            ((ℓ ^ 2 * B) ^ (-dir.ε) / (1 - (2 : ℝ) ^ (-dir.ε)))) *
            l2Norm (-(1 / 2 : ℝ)) (1 / 2) G := hblk
      _ ≤ (kw.M_a * dec.C_d * dir.C_dir 1 b0_aw *
            (((4 : ℝ) ^ dir.ε / (1 - (2 : ℝ) ^ (-dir.ε))) * R ^ (-eta dir.ε))) *
            l2Norm (-(1 / 2 : ℝ)) (1 / 2) G := by
          gcongr
      _ = _ := by ring
  -- PART 2: Away-from-fold freezing error via lem_freeze
  have hc2_bound : Real.sqrt (∑ j : Fin J, c2 j ^ 2) ≤
      (2 * (2 * kw.L_a + 40 * kw.M_a * T.tau_lip_const c₁) * dec.C₀) *
        R ^ (-eta dir.ε) * l2Norm (-(1 / 2 : ℝ)) (1 / 2) G := by
    have hfr := lem_freeze T kw hσ hR dec.C₀_nonneg S hS_tot Q_aw dec.away_norm dec.away_freq
      hG_cont hG_freq
    have heq : ∀ j : Fin J, c2 j = l2Norm (gridPt R j.1) (gridPt R (j.1 + 1))
        (fun y => ∑ i : Fin J,
          (blockOp T kw σ R (Q_aw i j) i G y - frozenBlockOp T kw σ R (Q_aw i j) i j G y)) := by
      intro j
      apply l2Norm_congr (gridPt_le_succ hR j.1)
      intro y _
      congr 1
      simp only [W_aw, W_aw_froz, Finset.sum_sub_distrib]
    simp_rw [heq]
    have hd : ℓ + R * ℓ ^ 3 ≤ 2 * R ^ (-eta dir.ε) := by
      linarith [decay_from_ell (ε := dir.ε) hR, decay_from_K_ell_cube (ε := dir.ε) hR]
    have hcoef : 0 ≤ (2 * kw.L_a + 40 * kw.M_a * T.tau_lip_const c₁) * dec.C₀ := by
      have := kw.L_a_nonneg; have := kw.M_a_nonneg; have := T.tau_lip_const_nonneg c₁
      have := dec.C₀_nonneg; positivity
    have hstep := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hd hcoef) hGn
    exact hfr.trans (by linarith)
  -- PART 3: Fold replacement W_fold - Z (lines 735–746)
  set C_rep : ℝ := kw.M_a * (T.tau_lip_const c₁ * ∫ s : ℝ, |s * fk.h s|)
  have hC_rep_nonneg : 0 ≤ C_rep := by
    have := kw.M_a_nonneg; have := T.tau_lip_const_nonneg c₁
    have : 0 ≤ ∫ s : ℝ, |s * fk.h s| := MeasureTheory.integral_nonneg (fun _ => abs_nonneg _)
    positivity
  have hZ_integrand_cont : ContinuousOn
      (fun p : ℝ × ℝ => (kw.a p.1 p.2 : ℂ) •
        T.tau (σ * (Gamma p.1 p.2).1, σ * (Gamma p.1 p.2).2) (Q_fold T fk B (κ p.1 p.2) (G p.1)))
      (I_set ×ˢ I_set) := by
    have ha : ContinuousOn (fun p : ℝ × ℝ => (kw.a p.1 p.2 : ℂ)) (I_set ×ˢ I_set) :=
      Complex.continuous_ofReal.comp_continuousOn kw.cont
    exact ha.smul (T.tau_jointly_continuous.comp_continuousOn
      ((continuousOn_sigma_Gamma σ).prodMk (continuousOn_Q_fold T fk B hG_cont)))
  have hZ_cont : ContinuousOn Z I_set :=
    continuousOn_intervalIntegral
      (K := fun x y => (kw.a x y : ℂ) • T.tau (σ * (Gamma x y).1, σ * (Gamma x y).2)
        (Q_fold T fk B (κ x y) (G x)))
      (by norm_num) hZ_integrand_cont
  have hc3_bound : Real.sqrt (∑ j : Fin J, c3 j ^ 2) ≤
      C_rep * R ^ (-eta dir.ε) * l2Norm (-(1 / 2 : ℝ)) (1 / 2) G := by
    have hpt3 : ∀ j : Fin J, ∀ y ∈ Icc (gridPt R j.1) (gridPt R (j.1 + 1)),
        ‖W_fold j y - Z y‖ ≤ C_rep * (R * ℓ / B) * l2Norm (-(1 / 2 : ℝ)) (1 / 2) G := by
      intro j y hy
      have hyI : y ∈ I_set := grid_subinterval_subset_I hR j hy
      have hdy : |y - gridPt R j.1| ≤ ℓ := grid_subinterval_dist_le R j hy
      have hZ_sum : Z y = ∑ i : Fin J, ∫ x in (gridPt R i.1)..(gridPt R (i.1 + 1)),
          (kw.a x y : ℂ) • T.tau (σ * (Gamma x y).1, σ * (Gamma x y).2)
            (Q_fold T fk B (κ x y) (G x)) :=
        (sum_integral_grid hR (hZ_integrand_cont.comp
          (continuousOn_id.prodMk continuousOn_const) (fun x hx => ⟨hx, hyI⟩))).symm
      rw [hZ_sum]
      simp only [W_fold, blockOp, ← Finset.sum_sub_distrib]
      have hi_le : ∀ i : Fin J,
          ‖(∫ x in (gridPt R i.1)..(gridPt R (i.1 + 1)),
              (kw.a x y : ℂ) • T.tau (σ * (Gamma x y).1, σ * (Gamma x y).2)
                (dec.Q_fold_op i j (G x))) -
            (∫ x in (gridPt R i.1)..(gridPt R (i.1 + 1)),
              (kw.a x y : ℂ) • T.tau (σ * (Gamma x y).1, σ * (Gamma x y).2)
                (Q_fold T fk B (κ x y) (G x)))‖ ≤
          (C_rep * (R * ℓ / B)) * ∫ x in (gridPt R i.1)..(gridPt R (i.1 + 1)), ‖G x‖ := by
        intro i
        have hsub_i : uIcc (gridPt R i.1) (gridPt R (i.1 + 1)) ⊆ I_set := by
          rw [uIcc_of_le (gridPt_le_succ hR i.1)]; exact grid_subinterval_subset_I hR i
        have hint1 : IntervalIntegrable
            (fun x => (kw.a x y : ℂ) • T.tau (σ * (Gamma x y).1, σ * (Gamma x y).2)
              (dec.Q_fold_op i j (G x)))
            volume (gridPt R i.1) (gridPt R (i.1 + 1)) :=
          ((continuousOn_blockIntegrand T kw σ (dec.Q_fold_op i j) hG_cont).comp
            (continuousOn_id.prodMk continuousOn_const) (fun x hx => ⟨hsub_i hx, hyI⟩)).intervalIntegrable
        have hint2 : IntervalIntegrable
            (fun x => (kw.a x y : ℂ) • T.tau (σ * (Gamma x y).1, σ * (Gamma x y).2)
              (Q_fold T fk B (κ x y) (G x)))
            volume (gridPt R i.1) (gridPt R (i.1 + 1)) :=
          (hZ_integrand_cont.comp
            (continuousOn_id.prodMk continuousOn_const) (fun x hx => ⟨hsub_i hx, hyI⟩)).intervalIntegrable
        rw [← intervalIntegral.integral_sub hint1 hint2]
        refine (intervalIntegral.norm_integral_le_integral_norm (gridPt_le_succ hR i.1)).trans ?_
        have h2 : ∫ x in (gridPt R i.1)..(gridPt R (i.1 + 1)),
              ‖(kw.a x y : ℂ) • T.tau (σ * (Gamma x y).1, σ * (Gamma x y).2)
                  (dec.Q_fold_op i j (G x)) -
                (kw.a x y : ℂ) • T.tau (σ * (Gamma x y).1, σ * (Gamma x y).2)
                  (Q_fold T fk B (κ x y) (G x))‖ ≤
            ∫ x in (gridPt R i.1)..(gridPt R (i.1 + 1)), (C_rep * (R * ℓ / B)) * ‖G x‖ := by
          apply intervalIntegral.integral_mono_on (gridPt_le_succ hR i.1)
            (hint1.sub hint2).norm
            (((continuousOn_const (c := C_rep * (R * ℓ / B))).mul
              (hG_cont.mono hsub_i).norm).intervalIntegrable)
          intro x hx
          have hxI : x ∈ I_set := grid_subinterval_subset_I hR i hx
          have hdx : |x - gridPt R i.1| ≤ ℓ := grid_subinterval_dist_le R i hx
          have hkap_diff : |κ (gridPt R i.1) (gridPt R j.1) - κ x y| ≤ ℓ := by
            calc
              |κ (gridPt R i.1) (gridPt R j.1) - κ x y|
              _ ≤ (|gridPt R i.1 - x| + |gridPt R j.1 - y|) / 2 := kappa_lipschitz _ _ _ _
              _ = (|x - gridPt R i.1| + |y - gridPt R j.1|) / 2 := by rw [abs_sub_comm, abs_sub_comm y]
              _ ≤ (ℓ + ℓ) / 2 := by gcongr
              _ = ℓ := by ring
          rw [← smul_sub, ← map_sub, norm_smul, Complex.norm_real, Real.norm_eq_abs,
            T.tau_isometry, dec.Q_fold_eq]
          have hsub := Q_fold_sub_bound T fk hRpos hBpos (κ (gridPt R i.1) (gridPt R j.1))
            (κ x y) S hS_tot (hG_freq x hxI)
          have ha_bd := kw.bound x hxI y hyI
          have hcoef_int : 0 ≤ T.tau_lip_const c₁ * ∫ s : ℝ, |s * fk.h s| :=
            mul_nonneg (T.tau_lip_const_nonneg c₁) (MeasureTheory.integral_nonneg (fun _ => abs_nonneg _))
          have hsub' : ‖Q_fold T fk B (κ (gridPt R i.1) (gridPt R j.1)) (G x) -
                Q_fold T fk B (κ x y) (G x)‖ ≤
              (T.tau_lip_const c₁ * ∫ s : ℝ, |s * fk.h s|) * (R * ℓ / B) * ‖G x‖ := by
            calc
              _ ≤ (T.tau_lip_const c₁ * ∫ s : ℝ, |s * fk.h s|) *
                    (R * |κ (gridPt R i.1) (gridPt R j.1) - κ x y| / B) * ‖G x‖ := hsub
              _ ≤ (T.tau_lip_const c₁ * ∫ s : ℝ, |s * fk.h s|) * (R * ℓ / B) * ‖G x‖ := by
                  gcongr
          calc
            |kw.a x y| * ‖Q_fold T fk B (κ (gridPt R i.1) (gridPt R j.1)) (G x) -
                Q_fold T fk B (κ x y) (G x)‖
            _ ≤ kw.M_a * ((T.tau_lip_const c₁ * ∫ s : ℝ, |s * fk.h s|) * (R * ℓ / B) * ‖G x‖) :=
                mul_le_mul ha_bd hsub' (norm_nonneg _) kw.M_a_nonneg
            _ = (C_rep * (R * ℓ / B)) * ‖G x‖ := by simp only [C_rep]; ring
        rw [intervalIntegral.integral_const_mul] at h2
        exact h2
      calc
        ‖∑ i : Fin J, _‖ ≤ ∑ i : Fin J, ‖_‖ := norm_sum_le _ _
        _ ≤ ∑ i : Fin J, (C_rep * (R * ℓ / B)) * ∫ x in (gridPt R i.1)..(gridPt R (i.1 + 1)), ‖G x‖ :=
            Finset.sum_le_sum (fun i _ => hi_le i)
        _ = (C_rep * (R * ℓ / B)) * ∫ x in (-(1 / 2 : ℝ))..(1 / 2 : ℝ), ‖G x‖ := by
            rw [← Finset.mul_sum, sum_integral_grid hR hG_cont.norm]
        _ ≤ C_rep * (R * ℓ / B) * l2Norm (-(1 / 2 : ℝ)) (1 / 2) G := by
            have hcs := integral_norm_le_sqrt_len_mul_l2Norm (by norm_num : -(1 / 2 : ℝ) ≤ 1 / 2) hG_cont
            have hlen : Real.sqrt ((1 / 2 : ℝ) - -(1 / 2 : ℝ)) = 1 := by norm_num
            rw [hlen, one_mul] at hcs
            exact mul_le_mul_of_nonneg_left hcs (by positivity)
    have hsum3 : ∑ j : Fin J, c3 j ^ 2 ≤
        (C_rep * (R * ℓ / B) * l2Norm (-(1 / 2 : ℝ)) (1 / 2) G) ^ 2 := by
      have hj3 : ∀ j : Fin J, c3 j ^ 2 ≤
          ℓ * (C_rep * (R * ℓ / B) * l2Norm (-(1 / 2 : ℝ)) (1 / 2) G) ^ 2 := by
        intro j
        have hsub_j := grid_subinterval_subset_I hR j
        have hcont3 : ContinuousOn (fun y => W_fold j y - Z y)
            (Icc (gridPt R j.1) (gridPt R (j.1 + 1))) :=
          (continuousOn_finsetSum Finset.univ (fun i _ =>
            continuousOn_intervalIntegral (gridPt_le_succ hR i.1)
              ((continuousOn_blockIntegrand T kw σ (dec.Q_fold_op i j) hG_cont).mono
                (Set.prod_mono (grid_subinterval_subset_I hR i) hsub_j)))).sub
            (hZ_cont.mono hsub_j)
        have hbd := l2Norm_le_of_pointwise_le (gridPt_le_succ hR j.1)
          (by positivity) hcont3 (hpt3 j)
        have hdiff : gridPt R (j.1 + 1) - gridPt R j.1 = ℓ := by rw [gridPt_succ]; ring
        rw [hdiff] at hbd
        have hsq := pow_le_pow_left₀ (l2Norm_nonneg _ _ _) hbd 2
        rwa [mul_pow, Real.sq_sqrt hℓpos.le] at hsq
      calc
        ∑ j : Fin J, c3 j ^ 2 ≤ ∑ _j : Fin J, ℓ * (C_rep * (R * ℓ / B) * l2Norm (-(1 / 2 : ℝ)) (1 / 2) G) ^ 2 :=
          Finset.sum_le_sum (fun j _ => hj3 j)
        _ = ((J : ℝ) * ℓ) * (C_rep * (R * ℓ / B) * l2Norm (-(1 / 2 : ℝ)) (1 / 2) G) ^ 2 := by
            simp [mul_assoc]
        _ = _ := by rw [scaleJ_mul_scaleEll hR, one_mul]
    have hd3 := decay_from_K_ell_div_B (ε := dir.ε) hR
    calc
      Real.sqrt (∑ j : Fin J, c3 j ^ 2)
      _ ≤ Real.sqrt ((C_rep * (R * ℓ / B) * l2Norm (-(1 / 2 : ℝ)) (1 / 2) G) ^ 2) :=
          Real.sqrt_le_sqrt hsum3
      _ = C_rep * (R * ℓ / B) * l2Norm (-(1 / 2 : ℝ)) (1 / 2) G :=
          Real.sqrt_sq (by positivity)
      _ ≤ C_rep * R ^ (-eta dir.ε) * l2Norm (-(1 / 2 : ℝ)) (1 / 2) G := by gcongr
  -- PART 4: Bound Z via Minkowski's integral inequality + lem_fold!
  have hc4_bound : Real.sqrt (∑ j : Fin J, c4 j ^ 2) ≤
      (kw.M_a * (dir.C_dir (a_ψ / 2) (b_ψ / 2) * foldL2Sum fk)) *
        R ^ (-eta dir.ε) * l2Norm (-(1 / 2 : ℝ)) (1 / 2) G := by
    rw [← l2Norm_sq_eq_sum_grid hR hZ_cont, Real.sqrt_sq (l2Norm_nonneg _ _ _)]
    have hmink := minkowski_l2_I
      (K := fun x y => (kw.a x y : ℂ) • T.tau (σ * (Gamma x y).1, σ * (Gamma x y).2)
        (Q_fold T fk B (κ x y) (G x))) hZ_integrand_cont
    have hx_bound : ∀ x ∈ I_set,
        l2Norm (-(1 / 2 : ℝ)) (1 / 2) (fun y =>
          (kw.a x y : ℂ) • T.tau (σ * (Gamma x y).1, σ * (Gamma x y).2)
            (Q_fold T fk B (κ x y) (G x))) ≤
        (kw.M_a * (dir.C_dir (a_ψ / 2) (b_ψ / 2) * foldL2Sum fk) * (1 + R / B) ^ (-dir.ε)) * ‖G x‖ := by
      intro x hx
      have h1 : l2Norm (-(1 / 2 : ℝ)) (1 / 2) (fun y =>
            (kw.a x y : ℂ) • T.tau (σ * (Gamma x y).1, σ * (Gamma x y).2)
              (Q_fold T fk B (κ x y) (G x))) ≤
          kw.M_a * l2Norm (-(1 / 2 : ℝ)) (1 / 2) (fun y => Q_fold T fk B (κ x y) (G x)) := by
        unfold l2Norm
        have hint_lhs : IntervalIntegrable
            (fun y => ‖(kw.a x y : ℂ) • T.tau (σ * (Gamma x y).1, σ * (Gamma x y).2)
              (Q_fold T fk B (κ x y) (G x))‖ ^ 2) volume (-(1 / 2 : ℝ)) (1 / 2) :=
          (((hZ_integrand_cont.comp (continuousOn_const.prodMk continuousOn_id)
            (fun y hy => ⟨hx, hy⟩)).norm.pow 2).mono (by rw [uIcc_of_le (by norm_num)]; rfl)).intervalIntegrable
        have hint_rhs : IntervalIntegrable
            (fun y => kw.M_a ^ 2 * ‖Q_fold T fk B (κ x y) (G x)‖ ^ 2) volume (-(1 / 2 : ℝ)) (1 / 2) :=
          ((continuousOn_const.mul
            ((((continuousOn_Q_fold T fk B hG_cont).comp (continuousOn_const.prodMk continuousOn_id)
              (fun y hy => ⟨hx, hy⟩)).norm.pow 2))).mono
              (by rw [uIcc_of_le (by norm_num)]; rfl)).intervalIntegrable
        have hle : ∫ y in (-(1 / 2 : ℝ))..(1 / 2 : ℝ),
              ‖(kw.a x y : ℂ) • T.tau (σ * (Gamma x y).1, σ * (Gamma x y).2)
                (Q_fold T fk B (κ x y) (G x))‖ ^ 2 ≤
            kw.M_a ^ 2 * ∫ y in (-(1 / 2 : ℝ))..(1 / 2 : ℝ), ‖Q_fold T fk B (κ x y) (G x)‖ ^ 2 := by
          rw [← intervalIntegral.integral_const_mul]
          apply intervalIntegral.integral_mono_on (by norm_num) hint_lhs hint_rhs
          intro y hy
          rw [norm_smul, Complex.norm_real, Real.norm_eq_abs, T.tau_isometry, mul_pow]
          exact mul_le_mul_of_nonneg_right
            (pow_le_pow_left₀ (abs_nonneg _) (kw.bound x hx y hy) 2) (sq_nonneg _)
        calc
          Real.sqrt _ ≤ Real.sqrt (kw.M_a ^ 2 * ∫ y in (-(1 / 2 : ℝ))..(1 / 2 : ℝ),
              ‖Q_fold T fk B (κ x y) (G x)‖ ^ 2) := Real.sqrt_le_sqrt hle
          _ = kw.M_a * Real.sqrt (∫ y in (-(1 / 2 : ℝ))..(1 / 2 : ℝ),
              ‖Q_fold T fk B (κ x y) (G x)‖ ^ 2) := by
              rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq kw.M_a_nonneg]
      have hfold := lem_fold T dir fk ha hab hRpos hBpos x S hS_k (hG_freq x hx)
      calc
        l2Norm (-(1 / 2 : ℝ)) (1 / 2) _
        _ ≤ kw.M_a * ((dir.C_dir (a_ψ / 2) (b_ψ / 2) * foldL2Sum fk) * (1 + R / B) ^ (-dir.ε) * ‖G x‖) :=
            h1.trans (mul_le_mul_of_nonneg_left hfold kw.M_a_nonneg)
        _ = (kw.M_a * (dir.C_dir (a_ψ / 2) (b_ψ / 2) * foldL2Sum fk) * (1 + R / B) ^ (-dir.ε)) * ‖G x‖ := by
            ring
    have hcont_L : ContinuousOn (fun x => l2Norm (-(1 / 2 : ℝ)) (1 / 2) (fun y =>
          (kw.a x y : ℂ) • T.tau (σ * (Gamma x y).1, σ * (Gamma x y).2)
            (Q_fold T fk B (κ x y) (G x)))) I_set := by
      have h2 : ContinuousOn (fun p : ℝ × ℝ => ‖(kw.a p.2 p.1 : ℂ) •
            T.tau (σ * (Gamma p.2 p.1).1, σ * (Gamma p.2 p.1).2)
              (Q_fold T fk B (κ p.2 p.1) (G p.2))‖ ^ 2) (I_set ×ˢ I_set) :=
        ((hZ_integrand_cont.comp continuous_swap.continuousOn (fun _ hp => ⟨hp.2, hp.1⟩)).norm.pow 2)
      exact (continuousOn_intervalIntegral
        (K := fun y x => ‖(kw.a x y : ℂ) • T.tau (σ * (Gamma x y).1, σ * (Gamma x y).2)
          (Q_fold T fk B (κ x y) (G x))‖ ^ 2) (by norm_num) h2).sqrt
    have huI : uIcc (-(1 / 2 : ℝ)) (1 / 2) = I_set := by rw [uIcc_of_le (by norm_num)]; rfl
    have hint_le :
        (∫ x in (-(1 / 2 : ℝ))..(1 / 2 : ℝ),
          l2Norm (-(1 / 2 : ℝ)) (1 / 2) (fun y =>
            (kw.a x y : ℂ) • T.tau (σ * (Gamma x y).1, σ * (Gamma x y).2)
              (Q_fold T fk B (κ x y) (G x)))) ≤
        ∫ x in (-(1 / 2 : ℝ))..(1 / 2 : ℝ),
          (kw.M_a * (dir.C_dir (a_ψ / 2) (b_ψ / 2) * foldL2Sum fk) * (1 + R / B) ^ (-dir.ε)) *
            ‖G x‖ :=
      intervalIntegral.integral_mono_on (by norm_num : -(1 / 2 : ℝ) ≤ 1 / 2)
        (hcont_L.mono (by rw [huI])).intervalIntegrable
        ((continuousOn_const.mul hG_cont.norm).mono (by rw [huI])).intervalIntegrable hx_bound
    rw [intervalIntegral.integral_const_mul] at hint_le
    have hcs := integral_norm_le_sqrt_len_mul_l2Norm (by norm_num : -(1 / 2 : ℝ) ≤ 1 / 2) hG_cont
    have hlen : Real.sqrt ((1 / 2 : ℝ) - -(1 / 2 : ℝ)) = 1 := by norm_num
    rw [hlen, one_mul] at hcs
    have hcoef : 0 ≤ kw.M_a * (dir.C_dir (a_ψ / 2) (b_ψ / 2) * foldL2Sum fk) := by
      have := kw.M_a_nonneg; have := dir.C_dir_nonneg (a_ψ / 2) (b_ψ / 2)
      have := foldL2Sum_nonneg fk; positivity
    have hd4 : (1 + R / B) ^ (-dir.ε) ≤ R ^ (-eta dir.ε) := decay_from_K_div_B hR dir.ε_pos
    have hrpow0 : 0 ≤ (1 + R / B) ^ (-dir.ε) := Real.rpow_nonneg (by positivity) _
    calc
      l2Norm (-(1 / 2 : ℝ)) (1 / 2) Z
      _ ≤ (kw.M_a * (dir.C_dir (a_ψ / 2) (b_ψ / 2) * foldL2Sum fk) * (1 + R / B) ^ (-dir.ε)) *
            ∫ x in (-(1 / 2 : ℝ))..(1 / 2 : ℝ), ‖G x‖ := hmink.trans hint_le
      _ ≤ (kw.M_a * (dir.C_dir (a_ψ / 2) (b_ψ / 2) * foldL2Sum fk) * (1 + R / B) ^ (-dir.ε)) *
            l2Norm (-(1 / 2 : ℝ)) (1 / 2) G :=
          mul_le_mul_of_nonneg_left hcs (mul_nonneg hcoef hrpow0)
      _ ≤ (kw.M_a * (dir.C_dir (a_ψ / 2) (b_ψ / 2) * foldL2Sum fk)) *
            R ^ (-eta dir.ε) * l2Norm (-(1 / 2 : ℝ)) (1 / 2) G := by
          gcongr
  -- PART 5: Combine all four pieces in ℓ²(Fin J)
  have htot_j : ∀ j : Fin J, c_tot j ≤ c1 j + c2 j + c3 j + c4 j := by
    intro j
    have hsub_j := grid_subinterval_subset_I hR j
    have hc_froz : ContinuousOn (W_aw_froz j) (Icc (gridPt R j.1) (gridPt R (j.1 + 1))) :=
      continuousOn_finsetSum Finset.univ (fun i _ =>
        continuousOn_intervalIntegral (gridPt_le_succ hR i.1)
          ((continuousOn_frozenIntegrand T kw σ R hR (Q_aw i j) i j hG_cont).mono
            (Set.prod_mono (grid_subinterval_subset_I hR i) hsub_j)))
    have hc_aw : ContinuousOn (W_aw j) (Icc (gridPt R j.1) (gridPt R (j.1 + 1))) :=
      continuousOn_finsetSum Finset.univ (fun i _ =>
        continuousOn_intervalIntegral (gridPt_le_succ hR i.1)
          ((continuousOn_blockIntegrand T kw σ (Q_aw i j) hG_cont).mono
            (Set.prod_mono (grid_subinterval_subset_I hR i) hsub_j)))
    have hc_fold : ContinuousOn (W_fold j) (Icc (gridPt R j.1) (gridPt R (j.1 + 1))) :=
      continuousOn_finsetSum Finset.univ (fun i _ =>
        continuousOn_intervalIntegral (gridPt_le_succ hR i.1)
          ((continuousOn_blockIntegrand T kw σ (dec.Q_fold_op i j) hG_cont).mono
            (Set.prod_mono (grid_subinterval_subset_I hR i) hsub_j)))
    have hc_Z : ContinuousOn Z (Icc (gridPt R j.1) (gridPt R (j.1 + 1))) := hZ_cont.mono hsub_j
    have hcongr : c_tot j = l2Norm (gridPt R j.1) (gridPt R (j.1 + 1))
        (fun y => ((W_aw_froz j y + (W_aw j y - W_aw_froz j y)) + (W_fold j y - Z y)) + Z y) := by
      apply l2Norm_congr (gridPt_le_succ hR j.1)
      intro y hy
      rw [hT_split j y hy]; congr 1; abel
    rw [hcongr]
    have t1 := l2Norm_add_le (gridPt_le_succ hR j.1)
      (F := fun y => (W_aw_froz j y + (W_aw j y - W_aw_froz j y)) + (W_fold j y - Z y))
      (G := Z)
      ((hc_froz.add (hc_aw.sub hc_froz)).add (hc_fold.sub hc_Z)) hc_Z
    have t2 := l2Norm_add_le (gridPt_le_succ hR j.1)
      (F := fun y => W_aw_froz j y + (W_aw j y - W_aw_froz j y))
      (G := fun y => W_fold j y - Z y)
      (hc_froz.add (hc_aw.sub hc_froz)) (hc_fold.sub hc_Z)
    have t3 := l2Norm_add_le (gridPt_le_succ hR j.1)
      (F := W_aw_froz j) (G := fun y => W_aw j y - W_aw_froz j y)
      hc_froz (hc_aw.sub hc_froz)
    linarith
  have hT_cont : ContinuousOn (T_sigma T kw σ G) I_set :=
    continuousOn_intervalIntegral (by norm_num)
      (continuousOn_blockIntegrand T kw σ (ContinuousLinearMap.id ℂ X) hG_cont)
  have hLHS : l2Norm (-(1 / 2 : ℝ)) (1 / 2) (T_sigma T kw σ G) =
      Real.sqrt (∑ j : Fin J, c_tot j ^ 2) := by
    rw [← l2Norm_sq_eq_sum_grid hR hT_cont, Real.sqrt_sq (l2Norm_nonneg _ _ _)]
  rw [hLHS]
  have hle_sum : Real.sqrt (∑ j : Fin J, c_tot j ^ 2) ≤
      Real.sqrt (∑ j : Fin J, c1 j ^ 2) + Real.sqrt (∑ j : Fin J, c2 j ^ 2) +
      Real.sqrt (∑ j : Fin J, c3 j ^ 2) + Real.sqrt (∑ j : Fin J, c4 j ^ 2) := by
    have h0 : Real.sqrt (∑ j : Fin J, c_tot j ^ 2) ≤
        Real.sqrt (∑ j : Fin J, ((c1 j + c2 j) + (c3 j + c4 j)) ^ 2) := by
      apply Real.sqrt_le_sqrt
      apply Finset.sum_le_sum
      intro j _
      exact pow_le_pow_left₀ (l2Norm_nonneg _ _ _) (by linarith [htot_j j]) 2
    have h1 := sqrt_sum_add_sq_le (fun j => c1 j + c2 j) (fun j => c3 j + c4 j)
      (fun j => add_nonneg (l2Norm_nonneg _ _ _) (l2Norm_nonneg _ _ _))
      (fun j => add_nonneg (l2Norm_nonneg _ _ _) (l2Norm_nonneg _ _ _))
    have h2 := sqrt_sum_add_sq_le c1 c2 (fun _ => l2Norm_nonneg _ _ _) (fun _ => l2Norm_nonneg _ _ _)
    have h3 := sqrt_sum_add_sq_le c3 c4 (fun _ => l2Norm_nonneg _ _ _) (fun _ => l2Norm_nonneg _ _ _)
    linarith
  unfold constPiecesB
  linarith

/-! ### 8. Theorem A (`thm:A`) frequency-decay assembly -/

/-- Dyadic splitting of a frequency-localized function `F` (`a_ψ R ≤ |k| ≤ b_ψ R`)
into `F = F_low + ∑_{j < N} F_j` (paper Section 4.1, lines 610–619). -/
structure DyadicBandSplit (T : TorusTranslationSpace X) (fk : FoldKernel)
    (a_ψ b_ψ R : ℝ) (F : ℝ → X) where
  N : ℕ
  C_mult : ℝ
  C_mult_nonneg : 0 ≤ C_mult
  F_low : ℝ → X
  F_hi : ℕ → ℝ → X
  F_low_cont : ContinuousOn F_low I_set
  F_hi_cont : ∀ j < N, ContinuousOn (F_hi j) I_set
  split_eq : ∀ x ∈ I_set, F x = F_low x + ∑ j ∈ Finset.range N, F_hi j x
  F_low_norm : l2Norm (-(1 / 2 : ℝ)) (1 / 2) F_low ≤ C_mult * l2Norm (-(1 / 2 : ℝ)) (1 / 2) F
  F_hi_norm : ∀ j < N, l2Norm (-(1 / 2 : ℝ)) (1 / 2) (F_hi j) ≤
    C_mult * l2Norm (-(1 / 2 : ℝ)) (1 / 2) F
  S_low : Finset (ℤ × ℤ)
  S_low_k : ∀ l ∈ S_low, a_ψ * R ≤ |(l.1 : ℝ)| ∧ |(l.1 : ℝ)| ≤ b_ψ * R
  S_low_n : ∀ l ∈ S_low, |(l.2 : ℝ)| ≤ 2 * (4 * (1 + b_ψ)) * R
  F_low_freq : ∀ x ∈ I_set, T.HasFreqs S_low (F_low x)
  dec_low : AwayFoldDecomp T fk R S_low
  S_hi : ℕ → Finset (ℤ × ℤ)
  S_hi_k : ∀ j < N, ∀ l ∈ S_hi j, |(l.1 : ℝ)| ≤ ((2 : ℝ) ^ j * (4 * (1 + b_ψ)) * R) / 4
  S_hi_n : ∀ j < N, ∀ l ∈ S_hi j,
    (2 : ℝ) ^ j * (4 * (1 + b_ψ)) * R ≤ |(l.2 : ℝ)| ∧
    |(l.2 : ℝ)| ≤ 4 * ((2 : ℝ) ^ j * (4 * (1 + b_ψ)) * R)
  F_hi_freq : ∀ j < N, ∀ x ∈ I_set, T.HasFreqs (S_hi j) (F_hi j x)

/-- Theorem A (core `T_σ` estimate, paper equation `eq:goal`):
combining Proposition 4.1(a) and 4.1(b) across the dyadic split `F = F_low + ∑ F_j`
gives `‖T_σ F‖_{L²(I; X)} ≤ C R^{-η} ‖F‖_{L²(I; X)}`. -/
theorem theorem_A_T_sigma (T : TorusTranslationSpace X) (dir : DirectionalBourgainInput T)
    (kw : KernelWeight) (fk : FoldKernel)
    {σ a_ψ b_ψ R C₀_max C_d_max C_mult_max : ℝ}
    (hσ : σ = 1 ∨ σ = -1) (ha : 0 < a_ψ) (hab : a_ψ < b_ψ) (hR : 1 ≤ R)
    {F : ℝ → X} (sp : DyadicBandSplit T fk a_ψ b_ψ R F)
    (hC₀ : sp.dec_low.C₀ ≤ C₀_max) (hCd : sp.dec_low.C_d ≤ C_d_max)
    (hCm : sp.C_mult ≤ C_mult_max) :
    l2Norm (-(1 / 2 : ℝ)) (1 / 2) (T_sigma T kw σ F) ≤
      (C_mult_max *
        (constPiecesB T dir kw fk a_ψ b_ψ (b_ψ + 2 * (4 * (1 + b_ψ))) C₀_max C_d_max +
         constPiecesA T dir kw * ((4 * (1 + b_ψ)) ^ (-eta dir.ε) / (1 - (2 : ℝ) ^ (-eta dir.ε))))) *
        R ^ (-eta dir.ε) * l2Norm (-(1 / 2 : ℝ)) (1 / 2) F := by
  set Dψ : ℝ := 4 * (1 + b_ψ)
  have hDψ_ge1 : 1 ≤ Dψ := by unfold Dψ; linarith
  have hDψ_pos : 0 < Dψ := by linarith
  have hRpos : 0 < R := by linarith
  have hη : 0 < eta dir.ε := eta_pos dir.ε_pos
  have hT_split : ∀ y ∈ I_set,
      T_sigma T kw σ F y =
        T_sigma T kw σ sp.F_low y + ∑ j ∈ Finset.range sp.N, T_sigma T kw σ (sp.F_hi j) y := by
    intro y hy
    unfold T_sigma
    have hint_low : IntervalIntegrable
        (fun x => (kw.a x y : ℂ) • T.tau (σ * (Gamma x y).1, σ * (Gamma x y).2) (sp.F_low x))
        volume (-(1 / 2 : ℝ)) (1 / 2) :=
      ((continuousOn_blockIntegrand T kw σ (ContinuousLinearMap.id ℂ X) sp.F_low_cont).comp
        (continuousOn_id.prodMk continuousOn_const)
        (fun x hx => ⟨by rwa [uIcc_of_le (by norm_num)] at hx, hy⟩)).intervalIntegrable
    have hint_hi : ∀ j ∈ Finset.range sp.N, IntervalIntegrable
        (fun x => (kw.a x y : ℂ) • T.tau (σ * (Gamma x y).1, σ * (Gamma x y).2) (sp.F_hi j x))
        volume (-(1 / 2 : ℝ)) (1 / 2) := fun j hj =>
      ((continuousOn_blockIntegrand T kw σ (ContinuousLinearMap.id ℂ X)
        (sp.F_hi_cont j (Finset.mem_range.mp hj))).comp
        (continuousOn_id.prodMk continuousOn_const)
        (fun x hx => ⟨by rwa [uIcc_of_le (by norm_num)] at hx, hy⟩)).intervalIntegrable
    have hint_sum : IntervalIntegrable
        (fun x => ∑ j ∈ Finset.range sp.N,
          (kw.a x y : ℂ) • T.tau (σ * (Gamma x y).1, σ * (Gamma x y).2) (sp.F_hi j x))
        volume (-(1 / 2 : ℝ)) (1 / 2) := by
      convert IntervalIntegrable.sum (Finset.range sp.N) hint_hi using 1
      ext x; simp
    rw [← intervalIntegral.integral_finsetSum hint_hi,
      ← intervalIntegral.integral_add hint_low hint_sum]
    apply intervalIntegral.integral_congr
    intro x hx
    dsimp only
    rw [uIcc_of_le (by norm_num)] at hx
    rw [sp.split_eq x hx, map_add, map_sum, smul_add, Finset.smul_sum]
  have hT_low_cont : ContinuousOn (T_sigma T kw σ sp.F_low) I_set :=
    continuousOn_intervalIntegral (by norm_num)
      (continuousOn_blockIntegrand T kw σ (ContinuousLinearMap.id ℂ X) sp.F_low_cont)
  have hT_hi_cont : ∀ j ∈ Finset.range sp.N, ContinuousOn (T_sigma T kw σ (sp.F_hi j)) I_set :=
    fun j hj => continuousOn_intervalIntegral (by norm_num)
      (continuousOn_blockIntegrand T kw σ (ContinuousLinearMap.id ℂ X)
        (sp.F_hi_cont j (Finset.mem_range.mp hj)))
  have htri : l2Norm (-(1 / 2 : ℝ)) (1 / 2) (T_sigma T kw σ F) ≤
      l2Norm (-(1 / 2 : ℝ)) (1 / 2) (T_sigma T kw σ sp.F_low) +
        ∑ j ∈ Finset.range sp.N, l2Norm (-(1 / 2 : ℝ)) (1 / 2) (T_sigma T kw σ (sp.F_hi j)) := by
    rw [l2Norm_congr (by norm_num) (fun y hy => by rw [hT_split y hy])]
    exact (l2Norm_add_le (by norm_num) hT_low_cont
      (continuousOn_finsetSum _ hT_hi_cont)).trans
      (add_le_add le_rfl (l2Norm_sum_le (by norm_num) _ _ hT_hi_cont))
  have hS_low_tot : ∀ l ∈ sp.S_low, (|l.1| + |l.2| : ℝ) ≤ (b_ψ + 2 * Dψ) * R := by
    intro l hl
    have hk := (sp.S_low_k l hl).2
    have hn := sp.S_low_n l hl
    rw [Int.cast_abs, Int.cast_abs]
    dsimp only [Dψ]
    linarith
  have hlow_bd := prop_pieces_b T dir kw fk hσ hR ha hab sp.S_low sp.S_low_k hS_low_tot
    sp.dec_low sp.F_low_cont sp.F_low_freq
  have hconstB_mono :
      constPiecesB T dir kw fk a_ψ b_ψ (b_ψ + 2 * Dψ) sp.dec_low.C₀ sp.dec_low.C_d ≤
      constPiecesB T dir kw fk a_ψ b_ψ (b_ψ + 2 * Dψ) C₀_max C_d_max := by
    unfold constPiecesB
    have hMa := kw.M_a_nonneg
    have hLa := kw.L_a_nonneg
    have htc := T.tau_lip_const_nonneg (b_ψ + 2 * Dψ)
    have hCdir := dir.C_dir_nonneg 1 (4 * (2 : ℝ) ^ (3 / 2 : ℝ))
    have hden := one_sub_two_rpow_neg_pos dir.ε_pos
    have h4e : 0 ≤ (4 : ℝ) ^ dir.ε := Real.rpow_nonneg (by norm_num) _
    gcongr
  have hlow_final : l2Norm (-(1 / 2 : ℝ)) (1 / 2) (T_sigma T kw σ sp.F_low) ≤
      (C_mult_max * constPiecesB T dir kw fk a_ψ b_ψ (b_ψ + 2 * Dψ) C₀_max C_d_max) *
        R ^ (-eta dir.ε) * l2Norm (-(1 / 2 : ℝ)) (1 / 2) F := by
    have hrpow : 0 ≤ R ^ (-eta dir.ε) := Real.rpow_nonneg hRpos.le _
    have hFn := l2Norm_nonneg (-(1 / 2 : ℝ)) (1 / 2) F
    have hcb0 : 0 ≤ constPiecesB T dir kw fk a_ψ b_ψ (b_ψ + 2 * Dψ) sp.dec_low.C₀ sp.dec_low.C_d := by
      unfold constPiecesB
      have := kw.M_a_nonneg; have := kw.L_a_nonneg; have := sp.dec_low.C₀_nonneg
      have := sp.dec_low.C_d_nonneg; have := T.tau_lip_const_nonneg (b_ψ + 2 * Dψ)
      have := dir.C_dir_nonneg 1 (4 * (2 : ℝ) ^ (3 / 2 : ℝ))
      have := dir.C_dir_nonneg (a_ψ / 2) (b_ψ / 2); have := foldL2Sum_nonneg fk
      have := one_sub_two_rpow_neg_pos dir.ε_pos
      have : 0 ≤ (4 : ℝ) ^ dir.ε := Real.rpow_nonneg (by norm_num) _
      have : 0 ≤ ∫ s : ℝ, |s * fk.h s| := MeasureTheory.integral_nonneg (fun _ => abs_nonneg _)
      positivity
    have h1 : l2Norm (-(1 / 2 : ℝ)) (1 / 2) sp.F_low ≤
        C_mult_max * l2Norm (-(1 / 2 : ℝ)) (1 / 2) F :=
      sp.F_low_norm.trans (mul_le_mul_of_nonneg_right hCm hFn)
    have hlow0 := l2Norm_nonneg (-(1 / 2 : ℝ)) (1 / 2) sp.F_low
    have hcb_max : 0 ≤ constPiecesB T dir kw fk a_ψ b_ψ (b_ψ + 2 * Dψ) C₀_max C_d_max :=
      hcb0.trans hconstB_mono
    calc
      l2Norm (-(1 / 2 : ℝ)) (1 / 2) (T_sigma T kw σ sp.F_low)
      _ ≤ constPiecesB T dir kw fk a_ψ b_ψ (b_ψ + 2 * Dψ) sp.dec_low.C₀ sp.dec_low.C_d *
            R ^ (-eta dir.ε) * l2Norm (-(1 / 2 : ℝ)) (1 / 2) sp.F_low := hlow_bd
      _ ≤ constPiecesB T dir kw fk a_ψ b_ψ (b_ψ + 2 * Dψ) C₀_max C_d_max *
            R ^ (-eta dir.ε) * (C_mult_max * l2Norm (-(1 / 2 : ℝ)) (1 / 2) F) := by gcongr
      _ = _ := by ring
  have hconstA_nonneg : 0 ≤ constPiecesA T dir kw := by
    unfold constPiecesA
    have := kw.M_a_nonneg; have := kw.L_a_nonneg
    have := dir.C_dir_nonneg (3 / 4) (5 * (2 : ℝ) ^ (3 / 2 : ℝ))
    have := T.tau_lip_const_nonneg 5
    have : 0 ≤ (4 : ℝ) ^ dir.ε := Real.rpow_nonneg (by norm_num) _
    positivity
  have hhi_term : ∀ j ∈ Finset.range sp.N,
      l2Norm (-(1 / 2 : ℝ)) (1 / 2) (T_sigma T kw σ (sp.F_hi j)) ≤
        (C_mult_max * constPiecesA T dir kw * l2Norm (-(1 / 2 : ℝ)) (1 / 2) F) *
          ((2 : ℝ) ^ j * Dψ * R) ^ (-eta dir.ε) := by
    intro j hj
    have hjN : j < sp.N := Finset.mem_range.mp hj
    set K_j : ℝ := (2 : ℝ) ^ j * Dψ * R
    have hKj_ge1 : 1 ≤ K_j := by
      have h2j : (1 : ℝ) ≤ (2 : ℝ) ^ j := one_le_pow₀ (by norm_num)
      have h1 : 1 ≤ (2 : ℝ) ^ j * Dψ := one_le_mul_of_one_le_of_one_le h2j hDψ_ge1
      exact one_le_mul_of_one_le_of_one_le h1 hR
    have hbd := prop_pieces_a T dir kw hσ hKj_ge1 (sp.S_hi j)
      (fun l hl => ⟨sp.S_hi_k j hjN l hl, (sp.S_hi_n j hjN l hl).1, (sp.S_hi_n j hjN l hl).2⟩)
      (sp.F_hi_cont j hjN) (sp.F_hi_freq j hjN)
    have hFn := l2Norm_nonneg (-(1 / 2 : ℝ)) (1 / 2) F
    have hnorm_j : l2Norm (-(1 / 2 : ℝ)) (1 / 2) (sp.F_hi j) ≤
        C_mult_max * l2Norm (-(1 / 2 : ℝ)) (1 / 2) F :=
      (sp.F_hi_norm j hjN).trans (mul_le_mul_of_nonneg_right hCm hFn)
    have hrpow : 0 ≤ K_j ^ (-eta dir.ε) := Real.rpow_nonneg (by linarith) _
    calc
      l2Norm (-(1 / 2 : ℝ)) (1 / 2) (T_sigma T kw σ (sp.F_hi j))
      _ ≤ constPiecesA T dir kw * K_j ^ (-eta dir.ε) *
            l2Norm (-(1 / 2 : ℝ)) (1 / 2) (sp.F_hi j) := hbd
      _ ≤ constPiecesA T dir kw * K_j ^ (-eta dir.ε) *
            (C_mult_max * l2Norm (-(1 / 2 : ℝ)) (1 / 2) F) :=
          mul_le_mul_of_nonneg_left hnorm_j (mul_nonneg hconstA_nonneg hrpow)
      _ = (C_mult_max * constPiecesA T dir kw * l2Norm (-(1 / 2 : ℝ)) (1 / 2) F) *
            K_j ^ (-eta dir.ε) := by ring
  have hgeom := finset_sum_dyadic_R hη hDψ_pos hRpos sp.N
  have hDR_split : (Dψ * R) ^ (-eta dir.ε) = Dψ ^ (-eta dir.ε) * R ^ (-eta dir.ε) :=
    Real.mul_rpow hDψ_pos.le hRpos.le
  have hCm0 : 0 ≤ C_mult_max := sp.C_mult_nonneg.trans hCm
  have hFn := l2Norm_nonneg (-(1 / 2 : ℝ)) (1 / 2) F
  have hhi_sum : ∑ j ∈ Finset.range sp.N, l2Norm (-(1 / 2 : ℝ)) (1 / 2) (T_sigma T kw σ (sp.F_hi j)) ≤
      (C_mult_max * constPiecesA T dir kw * (Dψ ^ (-eta dir.ε) / (1 - (2 : ℝ) ^ (-eta dir.ε)))) *
        R ^ (-eta dir.ε) * l2Norm (-(1 / 2 : ℝ)) (1 / 2) F := by
    calc
      ∑ j ∈ Finset.range sp.N, l2Norm (-(1 / 2 : ℝ)) (1 / 2) (T_sigma T kw σ (sp.F_hi j))
      _ ≤ ∑ j ∈ Finset.range sp.N,
            (C_mult_max * constPiecesA T dir kw * l2Norm (-(1 / 2 : ℝ)) (1 / 2) F) *
              ((2 : ℝ) ^ j * Dψ * R) ^ (-eta dir.ε) := Finset.sum_le_sum hhi_term
      _ = (C_mult_max * constPiecesA T dir kw * l2Norm (-(1 / 2 : ℝ)) (1 / 2) F) *
            ∑ j ∈ Finset.range sp.N, ((2 : ℝ) ^ j * Dψ * R) ^ (-eta dir.ε) := by
          rw [← Finset.mul_sum]
      _ ≤ (C_mult_max * constPiecesA T dir kw * l2Norm (-(1 / 2 : ℝ)) (1 / 2) F) *
            ((Dψ * R) ^ (-eta dir.ε) / (1 - (2 : ℝ) ^ (-eta dir.ε))) :=
          mul_le_mul_of_nonneg_left hgeom (by positivity)
      _ = _ := by rw [hDR_split]; ring
  calc
    l2Norm (-(1 / 2 : ℝ)) (1 / 2) (T_sigma T kw σ F)
    _ ≤ l2Norm (-(1 / 2 : ℝ)) (1 / 2) (T_sigma T kw σ sp.F_low) +
          ∑ j ∈ Finset.range sp.N, l2Norm (-(1 / 2 : ℝ)) (1 / 2) (T_sigma T kw σ (sp.F_hi j)) := htri
    _ ≤ _ := by linarith

/-- Theorem A (`thm:A`, operator-norm assembly on `L²(SU(2); E)`):
combining Lemma 3.4 (`lem:local`, `‖P_R S_0 f‖ ≤ c_b⁻¹ ‖M_b S_0 M_b P_R f‖`),
the Haar measure factorization `‖M_b S_0 M_b P_R f‖ = 2^{-1/2} ‖(T_+ + T_-) F‖`,
`‖F‖_{L²(I; X)} ≤ C_ψ ‖f‖`, and `theorem_A_T_sigma` on a dense subspace of
finite-frequency functions gives `‖P_R S_0‖ ≤ C R^{-η}` for all `R ≥ 1`. -/
theorem theorem_A {B : Type*} [NormedAddCommGroup B] [NormedSpace ℂ B]
    (T : TorusTranslationSpace X) (dir : DirectionalBourgainInput T)
    (kw : KernelWeight) (fk : FoldKernel)
    (S₀ : B →L[ℂ] B) (P : ℝ → (B →L[ℂ] B))
    {a_ψ b_ψ c_b C_ψ C₀_max C_d_max C_mult_max : ℝ}
    (ha : 0 < a_ψ) (hab : a_ψ < b_ψ) (hcb : 0 < c_b) (hCψ : 0 ≤ C_ψ)
    (hC₀_nonneg : 0 ≤ C₀_max) (hCd_nonneg : 0 ≤ C_d_max) (hCm_nonneg : 0 ≤ C_mult_max)
    (D_dense : Set B) (hD_dense : Dense D_dense)
    (hred : ∀ (R : ℝ), 1 ≤ R → ∀ f ∈ D_dense,
      ∃ F : ℝ → X,
        c_b * ‖(P R).comp S₀ f‖ ≤
          (Real.sqrt 2)⁻¹ * l2Norm (-(1 / 2 : ℝ)) (1 / 2)
            (fun y => T_sigma T kw 1 F y + T_sigma T kw (-1) F y) ∧
        l2Norm (-(1 / 2 : ℝ)) (1 / 2) F ≤ C_ψ * ‖f‖ ∧
        ∃ sp : DyadicBandSplit T fk a_ψ b_ψ R F,
          sp.dec_low.C₀ ≤ C₀_max ∧ sp.dec_low.C_d ≤ C_d_max ∧ sp.C_mult ≤ C_mult_max) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ R : ℝ, 1 ≤ R → ‖(P R).comp S₀‖ ≤ C * R ^ (-eta dir.ε) := by
  set C_T : ℝ := C_mult_max *
    (constPiecesB T dir kw fk a_ψ b_ψ (b_ψ + 2 * (4 * (1 + b_ψ))) C₀_max C_d_max +
     constPiecesA T dir kw * ((4 * (1 + b_ψ)) ^ (-eta dir.ε) / (1 - (2 : ℝ) ^ (-eta dir.ε))))
  have hCT_nonneg : 0 ≤ C_T := by
    have h1 : 0 ≤ constPiecesB T dir kw fk a_ψ b_ψ (b_ψ + 2 * (4 * (1 + b_ψ))) C₀_max C_d_max := by
      unfold constPiecesB
      have := kw.M_a_nonneg; have := kw.L_a_nonneg
      have := T.tau_lip_const_nonneg (b_ψ + 2 * (4 * (1 + b_ψ)))
      have := dir.C_dir_nonneg 1 (4 * (2 : ℝ) ^ (3 / 2 : ℝ))
      have := dir.C_dir_nonneg (a_ψ / 2) (b_ψ / 2); have := foldL2Sum_nonneg fk
      have := one_sub_two_rpow_neg_pos dir.ε_pos
      have : 0 ≤ (4 : ℝ) ^ dir.ε := Real.rpow_nonneg (by norm_num) _
      have : 0 ≤ ∫ s : ℝ, |s * fk.h s| := MeasureTheory.integral_nonneg (fun _ => abs_nonneg _)
      positivity
    have h2 : 0 ≤ constPiecesA T dir kw := by
      unfold constPiecesA
      have := kw.M_a_nonneg; have := kw.L_a_nonneg
      have := dir.C_dir_nonneg (3 / 4) (5 * (2 : ℝ) ^ (3 / 2 : ℝ))
      have := T.tau_lip_const_nonneg 5
      have : 0 ≤ (4 : ℝ) ^ dir.ε := Real.rpow_nonneg (by norm_num) _
      positivity
    have h3 : 0 < 1 - (2 : ℝ) ^ (-eta dir.ε) := one_sub_two_rpow_neg_pos (eta_pos dir.ε_pos)
    have h4 : 0 ≤ (4 * (1 + b_ψ)) ^ (-eta dir.ε) := Real.rpow_nonneg (by linarith) _
    positivity
  set C : ℝ := c_b⁻¹ * (2 * (Real.sqrt 2)⁻¹ * C_T * C_ψ)
  refine ⟨C, by positivity, fun R hR => ?_⟩
  have hRpos : 0 < R := by linarith
  have hrpow0 : 0 ≤ R ^ (-eta dir.ε) := Real.rpow_nonneg hRpos.le _
  have hC0 : 0 ≤ C * R ^ (-eta dir.ε) := by positivity
  apply ContinuousLinearMap.opNorm_le_bound _ hC0
  have hdense_le : ∀ f ∈ D_dense, ‖(P R).comp S₀ f‖ ≤ (C * R ^ (-eta dir.ε)) * ‖f‖ := by
    intro f hf
    obtain ⟨F, hloc, hFnorm, sp, hC₀, hCd, hCm⟩ := hred R hR f hf
    have hF_cont : ContinuousOn F I_set := by
      have hsum : ContinuousOn (fun x => sp.F_low x + ∑ j ∈ Finset.range sp.N, sp.F_hi j x) I_set :=
        sp.F_low_cont.add (continuousOn_finsetSum _ (fun j hj => sp.F_hi_cont j (Finset.mem_range.mp hj)))
      exact hsum.congr (fun x hx => sp.split_eq x hx)
    have hTp_cont : ContinuousOn (T_sigma T kw 1 F) I_set :=
      continuousOn_intervalIntegral (by norm_num)
        (continuousOn_blockIntegrand T kw 1 (ContinuousLinearMap.id ℂ X) hF_cont)
    have hTm_cont : ContinuousOn (T_sigma T kw (-1) F) I_set :=
      continuousOn_intervalIntegral (by norm_num)
        (continuousOn_blockIntegrand T kw (-1) (ContinuousLinearMap.id ℂ X) hF_cont)
    have hTp := theorem_A_T_sigma T dir kw fk (Or.inl rfl) ha hab hR sp hC₀ hCd hCm
    have hTm := theorem_A_T_sigma T dir kw fk (Or.inr rfl) ha hab hR sp hC₀ hCd hCm
    have hsum_tri := l2Norm_add_le (by norm_num : -(1 / 2 : ℝ) ≤ 1 / 2) hTp_cont hTm_cont
    have hcb_bound : c_b * ‖(P R).comp S₀ f‖ ≤
        (2 * (Real.sqrt 2)⁻¹ * C_T * C_ψ) * R ^ (-eta dir.ε) * ‖f‖ := by
      calc
        c_b * ‖(P R).comp S₀ f‖
        _ ≤ (Real.sqrt 2)⁻¹ * (l2Norm (-(1 / 2 : ℝ)) (1 / 2) (T_sigma T kw 1 F) +
              l2Norm (-(1 / 2 : ℝ)) (1 / 2) (T_sigma T kw (-1) F)) :=
            hloc.trans (mul_le_mul_of_nonneg_left hsum_tri (by positivity))
        _ ≤ (Real.sqrt 2)⁻¹ * (2 * C_T * R ^ (-eta dir.ε) * l2Norm (-(1 / 2 : ℝ)) (1 / 2) F) := by
            have : l2Norm (-(1 / 2 : ℝ)) (1 / 2) (T_sigma T kw 1 F) +
                l2Norm (-(1 / 2 : ℝ)) (1 / 2) (T_sigma T kw (-1) F) ≤
                2 * C_T * R ^ (-eta dir.ε) * l2Norm (-(1 / 2 : ℝ)) (1 / 2) F := by
              simp only [C_T] at *; linarith
            exact mul_le_mul_of_nonneg_left this (by positivity)
        _ ≤ (Real.sqrt 2)⁻¹ * (2 * C_T * R ^ (-eta dir.ε) * (C_ψ * ‖f‖)) := by gcongr
        _ = (2 * (Real.sqrt 2)⁻¹ * C_T * C_ψ) * R ^ (-eta dir.ε) * ‖f‖ := by ring
    calc
      ‖(P R).comp S₀ f‖ = c_b⁻¹ * (c_b * ‖(P R).comp S₀ f‖) := by field_simp [hcb.ne']
      _ ≤ c_b⁻¹ * ((2 * (Real.sqrt 2)⁻¹ * C_T * C_ψ) * R ^ (-eta dir.ε) * ‖f‖) :=
          mul_le_mul_of_nonneg_left hcb_bound (inv_nonneg.mpr hcb.le)
      _ = (C * R ^ (-eta dir.ε)) * ‖f‖ := by simp only [C]; ring
  intro f
  have hclosed : IsClosed {x : B | ‖(P R).comp S₀ x‖ ≤ (C * R ^ (-eta dir.ε)) * ‖x‖} :=
    isClosed_le ((P R).comp S₀).continuous.norm (continuous_const.mul continuous_norm)
  have hsub : D_dense ⊆ {x : B | ‖(P R).comp S₀ x‖ ≤ (C * R ^ (-eta dir.ε)) * ‖x‖} := hdense_le
  have hmem : f ∈ closure D_dense := hD_dense f
  exact hclosed.closure_subset_iff.mpr hsub hmem

end Section4Operators

end BanachT.ScalesAndFold
