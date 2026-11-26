import BanachT.ScalesAndFold

/-!
# The Hölder estimate (Section 5: Corollary 1.1)

This module formalizes Section 5 (`cor:holder`) of the paper:
- The circle distance `d_T(θ, θ')` on `ℝ / 2πℤ` and its minimizing representative `α ∈ [-π, π]`.
- Exact conjugacy-circle commutation `S_θ = R_{θ/2} S_0 R_{θ/2} = R_θ S_0 = S_0 R_θ`,
  derived both from the matrix identity `d_α u_θ d_{-α} = d_{θ/2} (d_α u_0 d_{-α}) d_{θ/2}`
  (`BanachT.Geometry.conjCircle_eq_dMat_mul`) and at the operator level, reducing
  `‖S_θ - S_{θ'}‖` to `‖(R_α - Id) S_0‖` with `|α| = d_T(θ, θ') ≤ π`.
- The dyadic Littlewood–Paley split
  `∑_{j ≥ 0} min(1, 2^j |α|) 2^{-j η} ≤ C'(η) |α|^η` for all `0 < η < 1`.
- Corollary 1.1 (`corollary_holder`, `theorem_A_implies_holder`, and `bourgain_to_holder`):
  `‖S_θ - S_{θ'}‖ ≤ C d_T(θ, θ')^η`.
-/

noncomputable section

namespace BanachT.Holder

open Real Set MeasureTheory Filter Topology BigOperators
open BanachT.Geometry BanachT.ScalesAndFold
open scoped Matrix

/-! ### 1. Circle distance `d_T(θ, θ')` on `ℝ / 2πℤ` -/

/-- Distance on the circle `𝕋 = ℝ / 2πℤ`:
`d_T(θ, θ') = |θ - θ' - 2π · round((θ - θ') / (2π))|`. -/
def circleDist (θ θ' : ℝ) : ℝ :=
  |θ - θ' - 2 * Real.pi * (round ((θ - θ') / (2 * Real.pi)) : ℝ)|

theorem circleDist_nonneg (θ θ' : ℝ) : 0 ≤ circleDist θ θ' :=
  abs_nonneg _

theorem circleDist_self (θ : ℝ) : circleDist θ θ = 0 := by
  simp [circleDist]

private lemma abs_sub_round_le_abs_sub_int (x : ℝ) (k : ℤ) :
    |x - (round x : ℝ)| ≤ |x - (k : ℝ)| := by
  have hhalf : |x - (round x : ℝ)| ≤ 1 / 2 := abs_sub_round x
  by_cases h : round x = k
  · rw [h]
  · have hne : |(round x : ℝ) - (k : ℝ)| ≥ 1 := by
      have h1 : (1 : ℤ) ≤ |round x - k| := Int.one_le_abs (sub_ne_zero.mpr h)
      have h2 : ((1 : ℤ) : ℝ) ≤ ((|round x - k| : ℤ) : ℝ) := by exact_mod_cast h1
      rw [Int.cast_abs] at h2
      simpa using h2
    have htri : |(round x : ℝ) - (k : ℝ)| ≤ |x - (round x : ℝ)| + |x - (k : ℝ)| := by
      have heq : (round x : ℝ) - (k : ℝ) = -(x - (round x : ℝ)) + (x - (k : ℝ)) := by ring
      rw [heq]
      exact (abs_add_le _ _).trans (by rw [abs_neg])
    linarith

/-- `circleDist θ θ'` is at most `π`. -/
theorem circleDist_le_pi (θ θ' : ℝ) : circleDist θ θ' ≤ Real.pi := by
  have h2pi : 0 < 2 * Real.pi := by positivity
  have h1 := abs_sub_round ((θ - θ') / (2 * Real.pi))
  have heq : θ - θ' - 2 * Real.pi * (round ((θ - θ') / (2 * Real.pi)) : ℝ) =
      (2 * Real.pi) * ((θ - θ') / (2 * Real.pi) - (round ((θ - θ') / (2 * Real.pi)) : ℝ)) := by
    field_simp [h2pi.ne']
  unfold circleDist
  rw [heq, abs_mul, abs_of_pos h2pi]
  linarith [mul_le_mul_of_nonneg_left h1 h2pi.le]

/-- Minimality: `d_T(θ, θ') ≤ |θ - θ' - 2π k|` for every integer `k`. -/
theorem circleDist_le_abs_sub_mul_two_pi (θ θ' : ℝ) (k : ℤ) :
    circleDist θ θ' ≤ |θ - θ' - 2 * Real.pi * (k : ℝ)| := by
  have h2pi : 0 < 2 * Real.pi := by positivity
  have h1 := abs_sub_round_le_abs_sub_int ((θ - θ') / (2 * Real.pi)) k
  have heq1 : θ - θ' - 2 * Real.pi * (round ((θ - θ') / (2 * Real.pi)) : ℝ) =
      (2 * Real.pi) * ((θ - θ') / (2 * Real.pi) - (round ((θ - θ') / (2 * Real.pi)) : ℝ)) := by
    field_simp [h2pi.ne']
  have heq2 : θ - θ' - 2 * Real.pi * (k : ℝ) =
      (2 * Real.pi) * ((θ - θ') / (2 * Real.pi) - (k : ℝ)) := by
    field_simp [h2pi.ne']
  unfold circleDist
  rw [heq1, heq2, abs_mul (2 * Real.pi), abs_mul (2 * Real.pi), abs_of_pos h2pi]
  exact mul_le_mul_of_nonneg_left h1 h2pi.le

theorem circleDist_le_abs_sub (θ θ' : ℝ) : circleDist θ θ' ≤ |θ - θ'| := by
  simpa using circleDist_le_abs_sub_mul_two_pi θ θ' 0

theorem circleDist_symm (θ θ' : ℝ) : circleDist θ θ' = circleDist θ' θ := by
  apply le_antisymm
  · have h := circleDist_le_abs_sub_mul_two_pi θ θ' (-round ((θ' - θ) / (2 * Real.pi)))
    have heq : |θ - θ' - 2 * Real.pi * ((-round ((θ' - θ) / (2 * Real.pi)) : ℤ) : ℝ)| =
        circleDist θ' θ := by
      unfold circleDist
      rw [← abs_neg]
      congr 1; push_cast; ring
    rwa [heq] at h
  · have h := circleDist_le_abs_sub_mul_two_pi θ' θ (-round ((θ - θ') / (2 * Real.pi)))
    have heq : |θ' - θ - 2 * Real.pi * ((-round ((θ - θ') / (2 * Real.pi)) : ℤ) : ℝ)| =
        circleDist θ θ' := by
      unfold circleDist
      rw [← abs_neg]
      congr 1; push_cast; ring
    rwa [heq] at h

theorem circleDist_add_two_pi_mul_int (θ θ' : ℝ) (k : ℤ) :
    circleDist (θ + 2 * Real.pi * (k : ℝ)) θ' = circleDist θ θ' := by
  apply le_antisymm
  · have h := circleDist_le_abs_sub_mul_two_pi (θ + 2 * Real.pi * (k : ℝ)) θ'
      (k + round ((θ - θ') / (2 * Real.pi)))
    have heq : θ + 2 * Real.pi * (k : ℝ) - θ' -
        2 * Real.pi * ((k + round ((θ - θ') / (2 * Real.pi)) : ℤ) : ℝ) =
        θ - θ' - 2 * Real.pi * (round ((θ - θ') / (2 * Real.pi)) : ℝ) := by
      push_cast; ring
    rwa [heq] at h
  · have h := circleDist_le_abs_sub_mul_two_pi θ θ'
      (round ((θ + 2 * Real.pi * (k : ℝ) - θ') / (2 * Real.pi)) - k)
    have heq : θ - θ' -
        2 * Real.pi * ((round ((θ + 2 * Real.pi * (k : ℝ) - θ') / (2 * Real.pi)) - k : ℤ) : ℝ) =
        θ + 2 * Real.pi * (k : ℝ) - θ' -
        2 * Real.pi * (round ((θ + 2 * Real.pi * (k : ℝ) - θ') / (2 * Real.pi)) : ℝ) := by
      push_cast; ring
    rwa [heq] at h

/-- Existence of a representative `α ∈ [-π, π]` with `α = θ - θ' - 2π k` and `|α| = d_T(θ, θ')`. -/
theorem exists_circleDist_rep (θ θ' : ℝ) :
    ∃ α : ℝ, ∃ k : ℤ,
      α = θ - θ' - 2 * Real.pi * (k : ℝ) ∧ |α| = circleDist θ θ' ∧ |α| ≤ Real.pi := by
  refine ⟨θ - θ' - 2 * Real.pi * (round ((θ - θ') / (2 * Real.pi)) : ℝ),
    round ((θ - θ') / (2 * Real.pi)), rfl, rfl, circleDist_le_pi θ θ'⟩

/-! ### 2. Circle representation and exact commutation `S_θ = R_θ S_0 = S_0 R_θ` -/

/-- A `2π`-periodic isometric representation `α ↦ R_α` of the circle on a complex Banach space `B`. -/
structure CircleAction (B : Type*) [NormedAddCommGroup B] [NormedSpace ℂ B] where
  R : ℝ → (B →L[ℂ] B)
  R_zero : R 0 = ContinuousLinearMap.id ℂ B
  R_add : ∀ α β : ℝ, R (α + β) = (R α).comp (R β)
  R_periodic : ∀ α : ℝ, R (α + 2 * Real.pi) = R α
  R_isometry : ∀ (α : ℝ) (x : B), ‖R α x‖ = ‖x‖

namespace CircleAction

variable {B : Type*} [NormedAddCommGroup B] [NormedSpace ℂ B]

theorem R_sub_two_pi (C : CircleAction B) (α : ℝ) : C.R (α - 2 * Real.pi) = C.R α := by
  have h := C.R_periodic (α - 2 * Real.pi)
  rw [sub_add_cancel] at h
  exact h.symm

theorem R_add_two_pi_mul_nat (C : CircleAction B) (n : ℕ) (α : ℝ) :
    C.R (α + 2 * Real.pi * (n : ℝ)) = C.R α := by
  induction n with
  | zero => simp
  | succ k ih =>
    have heq : α + 2 * Real.pi * ((k + 1 : ℕ) : ℝ) = (α + 2 * Real.pi * (k : ℝ)) + 2 * Real.pi := by
      push_cast; ring
    rw [heq, C.R_periodic, ih]

theorem R_add_two_pi_mul_int (C : CircleAction B) (k : ℤ) (α : ℝ) :
    C.R (α + 2 * Real.pi * (k : ℝ)) = C.R α := by
  cases k with
  | ofNat n =>
    simpa using C.R_add_two_pi_mul_nat n α
  | negSucc m =>
    have h := C.R_add_two_pi_mul_nat (m + 1) (α + 2 * Real.pi * ((Int.negSucc m : ℤ) : ℝ))
    have heq : α + 2 * Real.pi * ((Int.negSucc m : ℤ) : ℝ) + 2 * Real.pi * ((m + 1 : ℕ) : ℝ) = α := by
      rw [Int.cast_negSucc]; push_cast; ring
    rw [heq] at h
    exact h.symm

theorem opNorm_R_comp (C : CircleAction B) (α : ℝ) (T : B →L[ℂ] B) :
    ‖(C.R α).comp T‖ = ‖T‖ := by
  apply le_antisymm
  · apply ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg T)
    intro x
    rw [ContinuousLinearMap.comp_apply, C.R_isometry]
    exact ContinuousLinearMap.le_opNorm T x
  · apply ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _)
    intro x
    rw [← C.R_isometry α (T x)]
    exact ContinuousLinearMap.le_opNorm ((C.R α).comp T) x

/-- Integral derivation of `S_θ = R_{θ/2} S_0 R_{θ/2}` directly from the `SU(2)` matrix
identity `conjCircle θ α = dMat (θ/2) * conjCircle 0 α * dMat (θ/2)`
(`BanachT.Geometry.conjCircle_eq_dMat_mul`), assuming multiplicativity of `lam` only on
`SU(2)` matrices (`g * gᴴ = 1 ∧ g.det = 1`). -/
theorem conjugacy_integral_factor [CompleteSpace B] (C : CircleAction B)
    (lam : Matrix (Fin 2) (Fin 2) ℂ → (B →L[ℂ] B))
    (hlam_dMat : ∀ α : ℝ, lam (dMat α) = C.R α)
    (hlam_mul : ∀ g h : Matrix (Fin 2) (Fin 2) ℂ,
      (g * gᴴ = 1 ∧ g.det = 1) → (h * hᴴ = 1 ∧ h.det = 1) →
        lam (g * h) = (lam g).comp (lam h))
    (θ : ℝ) (f : B)
    (hint : IntervalIntegrable (fun α => lam (conjCircle 0 α) (C.R (θ / 2) f)) volume 0 (2 * Real.pi)) :
    ((2 * Real.pi : ℝ)⁻¹ : ℂ) • ∫ α in (0 : ℝ)..(2 * Real.pi), lam (conjCircle θ α) f =
      C.R (θ / 2) (((2 * Real.pi : ℝ)⁻¹ : ℂ) •
        ∫ α in (0 : ℝ)..(2 * Real.pi), lam (conjCircle 0 α) (C.R (θ / 2) f)) := by
  have hpoint : ∀ α : ℝ,
      lam (conjCircle θ α) f = C.R (θ / 2) (lam (conjCircle 0 α) (C.R (θ / 2) f)) := by
    intro α
    have hd : dMat (θ / 2) * (dMat (θ / 2))ᴴ = 1 ∧ (dMat (θ / 2)).det = 1 :=
      ⟨dMat_mul_conjTranspose (θ / 2), dMat_det (θ / 2)⟩
    have hc : conjCircle 0 α * (conjCircle 0 α)ᴴ = 1 ∧ (conjCircle 0 α).det = 1 :=
      ⟨conjCircle_mul_conjTranspose 0 α, conjCircle_det 0 α⟩
    have hdc : (dMat (θ / 2) * conjCircle 0 α) * (dMat (θ / 2) * conjCircle 0 α)ᴴ = 1 ∧
        (dMat (θ / 2) * conjCircle 0 α).det = 1 := by
      refine ⟨?_, ?_⟩
      · rw [Matrix.conjTranspose_mul, ← Matrix.mul_assoc, Matrix.mul_assoc (dMat (θ / 2)),
          hc.1, Matrix.mul_one, hd.1]
      · rw [Matrix.det_mul, hd.2, hc.2, one_mul]
    rw [conjCircle_eq_dMat_mul θ α, hlam_mul _ _ hdc hd, hlam_mul _ _ hd hc, hlam_dMat]
    rfl
  simp_rw [hpoint]
  rw [(C.R (θ / 2)).intervalIntegral_comp_comm hint, map_smul]

/-- Exact circle-action commutation `S_θ = R_θ S_0` from `S_θ = R_{θ/2} S_0 R_{θ/2}` and
`S_0 R_β = R_β S_0` (Section 5, line 808). -/
theorem S_eq_R_comp_S0 (C : CircleAction B) (S : ℝ → (B →L[ℂ] B))
    (hS_factor : ∀ θ : ℝ, S θ = (C.R (θ / 2)).comp ((S 0).comp (C.R (θ / 2))))
    (hS0_comm : ∀ β : ℝ, (S 0).comp (C.R β) = (C.R β).comp (S 0)) (θ : ℝ) :
    S θ = (C.R θ).comp (S 0) := by
  rw [hS_factor θ, hS0_comm (θ / 2), ← ContinuousLinearMap.comp_assoc, ← C.R_add]
  congr 2; ring

/-- Exact circle-action commutation `S_θ = S_0 R_θ` (Section 5, line 808). -/
theorem S_eq_S0_comp_R (C : CircleAction B) (S : ℝ → (B →L[ℂ] B))
    (hS_factor : ∀ θ : ℝ, S θ = (C.R (θ / 2)).comp ((S 0).comp (C.R (θ / 2))))
    (hS0_comm : ∀ β : ℝ, (S 0).comp (C.R β) = (C.R β).comp (S 0)) (θ : ℝ) :
    S θ = (S 0).comp (C.R θ) := by
  rw [C.S_eq_R_comp_S0 S hS_factor hS0_comm θ, hS0_comm θ]

/-- `2π`-periodicity of `θ ↦ S_θ`. -/
theorem S_periodic (C : CircleAction B) (S : ℝ → (B →L[ℂ] B))
    (hS_factor : ∀ θ : ℝ, S θ = (C.R (θ / 2)).comp ((S 0).comp (C.R (θ / 2))))
    (hS0_comm : ∀ β : ℝ, (S 0).comp (C.R β) = (C.R β).comp (S 0)) (θ : ℝ) (k : ℤ) :
    S (θ + 2 * Real.pi * (k : ℝ)) = S θ := by
  rw [C.S_eq_R_comp_S0 S hS_factor hS0_comm (θ + 2 * Real.pi * (k : ℝ)),
    C.S_eq_R_comp_S0 S hS_factor hS0_comm θ, C.R_add_two_pi_mul_int k θ]

/-- Exact reduction `‖S_θ - S_{θ'}‖ = ‖(R_α - Id) S_0‖` for any representative
`α = θ - θ' - 2π k` (Section 5, line 811). -/
theorem opNorm_S_sub_eq (C : CircleAction B) (S : ℝ → (B →L[ℂ] B))
    (hS_factor : ∀ θ : ℝ, S θ = (C.R (θ / 2)).comp ((S 0).comp (C.R (θ / 2))))
    (hS0_comm : ∀ β : ℝ, (S 0).comp (C.R β) = (C.R β).comp (S 0))
    {θ θ' α : ℝ} {k : ℤ} (hα : α = θ - θ' - 2 * Real.pi * (k : ℝ)) :
    ‖S θ - S θ'‖ = ‖(C.R α - ContinuousLinearMap.id ℂ B).comp (S 0)‖ := by
  have hθ : θ = (θ' + α) + 2 * Real.pi * (k : ℝ) := by linarith
  have hdiff : S θ - S θ' = (C.R θ').comp ((C.R α - ContinuousLinearMap.id ℂ B).comp (S 0)) := by
    rw [C.S_eq_R_comp_S0 S hS_factor hS0_comm θ, C.S_eq_R_comp_S0 S hS_factor hS0_comm θ',
      hθ, C.R_add_two_pi_mul_int k (θ' + α), C.R_add θ' α]
    ext x
    simp
  rw [hdiff, C.opNorm_R_comp]

end CircleAction

/-! ### 3. Dyadic Littlewood–Paley split `∑_{j ≥ 0} min(1, 2^j |α|) 2^{-j η} ≤ C' |α|^η` -/

/-- Explicit Littlewood–Paley dyadic sum constant for `0 < η < 1`. -/
def constLP (η : ℝ) : ℝ :=
  (2 : ℝ) ^ (1 - η) / ((2 : ℝ) ^ (1 - η) - 1) + 1 / (1 - (2 : ℝ) ^ (-η))

theorem constLP_pos {η : ℝ} (hη0 : 0 < η) (hη1 : η < 1) : 0 < constLP η := by
  unfold constLP
  have h1 : 1 < (2 : ℝ) ^ (1 - η) := Real.one_lt_rpow (by norm_num) (by linarith)
  have h2 : 0 < 1 - (2 : ℝ) ^ (-η) := one_sub_two_rpow_neg_pos hη0
  have h3 : 0 < (2 : ℝ) ^ (1 - η) / ((2 : ℝ) ^ (1 - η) - 1) :=
    div_pos (by linarith) (by linarith)
  have h4 : 0 < 1 / (1 - (2 : ℝ) ^ (-η)) := div_pos one_pos h2
  linarith

private lemma two_rpow_neg_mul_eq (η : ℝ) (j : ℕ) :
    (2 : ℝ) ^ (-(j : ℝ) * η) = ((2 : ℝ) ^ (-η)) ^ j := by
  rw [show -(j : ℝ) * η = (-η) * (j : ℝ) by ring, Real.rpow_mul (by norm_num), Real.rpow_natCast]

theorem summable_dyadic_min {η : ℝ} (hη0 : 0 < η) (α : ℝ) :
    Summable (fun j : ℕ => min 1 ((2 : ℝ) ^ j * |α|) * (2 : ℝ) ^ (-(j : ℝ) * η)) := by
  refine Summable.of_nonneg_of_le (fun j => ?_) (fun j => ?_) (summable_two_rpow_neg hη0)
  · have h1 : 0 ≤ min 1 ((2 : ℝ) ^ j * |α|) := le_min zero_le_one (by positivity)
    exact mul_nonneg h1 (Real.rpow_nonneg (by norm_num) _)
  · rw [two_rpow_neg_mul_eq]
    have h1 : min 1 ((2 : ℝ) ^ j * |α|) ≤ 1 := min_le_left _ _
    have h2 : 0 ≤ ((2 : ℝ) ^ (-η)) ^ j := pow_nonneg (Real.rpow_nonneg (by norm_num) _) _
    calc
      min 1 ((2 : ℝ) ^ j * |α|) * ((2 : ℝ) ^ (-η)) ^ j ≤ 1 * ((2 : ℝ) ^ (-η)) ^ j :=
        mul_le_mul_of_nonneg_right h1 h2
      _ = ((2 : ℝ) ^ (-η)) ^ j := one_mul _

/-- Helper: finite geometric sum bound for `r > 1`: `∑_{j < M} r^j ≤ r^M / (r - 1)`. -/
private lemma geom_sum_le_div_of_one_lt {r : ℝ} (hr : 1 < r) (M : ℕ) :
    ∑ j ∈ Finset.range M, r ^ j ≤ r ^ M / (r - 1) := by
  have h1 : (r - 1) * ∑ j ∈ Finset.range M, r ^ j = r ^ M - 1 := by
    rw [mul_comm]
    exact geom_sum_mul r M
  have hpos : 0 < r - 1 := by linarith
  rw [le_div_iff₀ hpos]
  linarith

/-- Core dyadic Littlewood–Paley estimate (Section 5, line 829):
for `0 < η < 1` and every `α ∈ ℝ`,
`∑' j : ℕ, min(1, 2^j |α|) 2^{-j η} ≤ constLP η * |α|^η`. -/
theorem dyadic_LP_split_tsum {η : ℝ} (hη0 : 0 < η) (hη1 : η < 1) (α : ℝ) :
    ∑' j : ℕ, min 1 ((2 : ℝ) ^ j * |α|) * (2 : ℝ) ^ (-(j : ℝ) * η) ≤
      constLP η * |α| ^ η := by
  set a : ℝ := |α|
  have ha0 : 0 ≤ a := abs_nonneg α
  have h1m : 0 < 1 - η := by linarith
  have hr_gt1 : 1 < (2 : ℝ) ^ (1 - η) := Real.one_lt_rpow (by norm_num) h1m
  have hden_pos : 0 < 1 - (2 : ℝ) ^ (-η) := one_sub_two_rpow_neg_pos hη0
  have hfirst_pos : 0 < (2 : ℝ) ^ (1 - η) / ((2 : ℝ) ^ (1 - η) - 1) :=
    div_pos (by linarith) (by linarith)
  by_cases ha_zero : a = 0
  · simp [ha_zero, Real.zero_rpow hη0.ne']
  · have ha_pos : 0 < a := lt_of_le_of_ne ha0 (Ne.symm ha_zero)
    by_cases ha_ge1 : 1 ≤ a
    · -- Case |α| ≥ 1: every min(1, 2^j |α|) ≤ 1, bound by geometric series (1 - 2^{-η})⁻¹ ≤ constLP η * a^η
      have h1 : ∑' j : ℕ, min 1 ((2 : ℝ) ^ j * a) * (2 : ℝ) ^ (-(j : ℝ) * η) ≤
          (1 - (2 : ℝ) ^ (-η))⁻¹ := by
        rw [← tsum_two_rpow_neg hη0]
        refine (summable_dyadic_min hη0 α).tsum_le_tsum (fun j => ?_) (summable_two_rpow_neg hη0)
        rw [two_rpow_neg_mul_eq]
        have hmin : min 1 ((2 : ℝ) ^ j * a) ≤ 1 := min_le_left _ _
        have hnn : 0 ≤ ((2 : ℝ) ^ (-η)) ^ j := pow_nonneg (Real.rpow_nonneg (by norm_num) _) _
        calc
          min 1 ((2 : ℝ) ^ j * a) * ((2 : ℝ) ^ (-η)) ^ j ≤ 1 * ((2 : ℝ) ^ (-η)) ^ j :=
            mul_le_mul_of_nonneg_right hmin hnn
          _ = ((2 : ℝ) ^ (-η)) ^ j := one_mul _
      have ha_eta : 1 ≤ a ^ η := Real.one_le_rpow ha_ge1 hη0.le
      unfold constLP
      rw [one_div]
      have hinv_pos : 0 < (1 - (2 : ℝ) ^ (-η))⁻¹ := inv_pos.mpr hden_pos
      nlinarith
    · -- Case 0 < |α| < 1: split at the unique N with 2^N a ≤ 1 < 2^{N+1} a
      have ha_lt1 : a < 1 := lt_of_not_ge ha_ge1
      -- Existence of N : ℕ with 2^N * a ≤ 1 < 2^(N + 1) * a
      have hex_gt : ∃ m : ℕ, 1 < (2 : ℝ) ^ m * a := by
        obtain ⟨m, hm⟩ := exists_nat_gt (1 / a)
        refine ⟨m, ?_⟩
        have hpow : (m : ℝ) < (2 : ℝ) ^ m := by
          exact_mod_cast Nat.lt_two_pow_self (n := m)
        have hgt : 1 / a < (2 : ℝ) ^ m := hm.trans hpow
        rwa [div_lt_iff₀ ha_pos] at hgt
      classical
      let M : ℕ := Nat.find hex_gt
      have hM_gt : 1 < (2 : ℝ) ^ M * a := Nat.find_spec hex_gt
      have hM_pos : 0 < M := by
        by_contra h0
        have hM0 : M = 0 := Nat.eq_zero_of_not_pos h0
        rw [hM0, pow_zero, one_mul] at hM_gt
        linarith
      let N : ℕ := M - 1
      have hMN : M = N + 1 := (Nat.sub_add_cancel hM_pos).symm
      have hN_le : (2 : ℝ) ^ N * a ≤ 1 := by
        have hlt : N < M := by omega
        exact le_of_not_gt (Nat.find_min hex_gt hlt)
      -- Split tsum into ∑_{j < M} + ∑' k, term(M + k)
      let f : ℕ → ℝ := fun j => min 1 ((2 : ℝ) ^ j * a) * (2 : ℝ) ^ (-(j : ℝ) * η)
      have hf_sum : Summable f := summable_dyadic_min hη0 α
      have hsplit : ∑' j : ℕ, f j = (∑ j ∈ Finset.range M, f j) + ∑' k : ℕ, f (k + M) :=
        (hf_sum.sum_add_tsum_nat_add M).symm
      rw [hsplit]
      -- Bound low part: ∑_{j < M} f j ≤ (2^{1-η} / (2^{1-η} - 1)) * a^η
      have hlow : ∑ j ∈ Finset.range M, f j ≤
          ((2 : ℝ) ^ (1 - η) / ((2 : ℝ) ^ (1 - η) - 1)) * a ^ η := by
        have hterm : ∀ j : ℕ, f j ≤ a * ((2 : ℝ) ^ (1 - η)) ^ j := by
          intro j
          have hmin : min 1 ((2 : ℝ) ^ j * a) ≤ (2 : ℝ) ^ j * a := min_le_right _ _
          have hrpow : 0 ≤ (2 : ℝ) ^ (-(j : ℝ) * η) := Real.rpow_nonneg (by norm_num) _
          calc
            f j ≤ ((2 : ℝ) ^ j * a) * (2 : ℝ) ^ (-(j : ℝ) * η) :=
              mul_le_mul_of_nonneg_right hmin hrpow
            _ = a * ((2 : ℝ) ^ (j : ℝ) * (2 : ℝ) ^ (-(j : ℝ) * η)) := by
              rw [Real.rpow_natCast]; ring
            _ = a * ((2 : ℝ) ^ (1 - η)) ^ j := by
              rw [← Real.rpow_add (by norm_num),
                show (j : ℝ) + -(j : ℝ) * η = (1 - η) * (j : ℝ) by ring,
                Real.rpow_mul (by norm_num), Real.rpow_natCast]
        have hgeom := geom_sum_le_div_of_one_lt hr_gt1 M
        have hpow_M : ((2 : ℝ) ^ (1 - η)) ^ M = (2 : ℝ) ^ (1 - η) * ((2 : ℝ) ^ N) ^ (1 - η) := by
          rw [hMN, pow_succ', ← Real.rpow_natCast ((2 : ℝ) ^ (1 - η)) N,
            ← Real.rpow_mul (by norm_num), mul_comm (1 - η), Real.rpow_mul (by norm_num),
            Real.rpow_natCast]
        have haN : a * ((2 : ℝ) ^ N) ^ (1 - η) ≤ a ^ η := by
          have heq : a * ((2 : ℝ) ^ N) ^ (1 - η) = ((2 : ℝ) ^ N * a) ^ (1 - η) * a ^ η := by
            rw [Real.mul_rpow (by positivity) ha0, mul_assoc, ← Real.rpow_add ha_pos,
              sub_add_cancel, Real.rpow_one, mul_comm]
          rw [heq]
          have hle1 : ((2 : ℝ) ^ N * a) ^ (1 - η) ≤ 1 :=
            Real.rpow_le_one (by positivity) hN_le h1m.le
          calc
            ((2 : ℝ) ^ N * a) ^ (1 - η) * a ^ η ≤ 1 * a ^ η :=
              mul_le_mul_of_nonneg_right hle1 (Real.rpow_nonneg ha0 _)
            _ = a ^ η := one_mul _
        calc
          ∑ j ∈ Finset.range M, f j ≤ ∑ j ∈ Finset.range M, a * ((2 : ℝ) ^ (1 - η)) ^ j :=
            Finset.sum_le_sum (fun j _ => hterm j)
          _ = a * ∑ j ∈ Finset.range M, ((2 : ℝ) ^ (1 - η)) ^ j := by rw [← Finset.mul_sum]
          _ ≤ a * (((2 : ℝ) ^ (1 - η)) ^ M / ((2 : ℝ) ^ (1 - η) - 1)) :=
              mul_le_mul_of_nonneg_left hgeom ha0
          _ = ((2 : ℝ) ^ (1 - η) / ((2 : ℝ) ^ (1 - η) - 1)) * (a * ((2 : ℝ) ^ N) ^ (1 - η)) := by
              rw [hpow_M]; ring
          _ ≤ ((2 : ℝ) ^ (1 - η) / ((2 : ℝ) ^ (1 - η) - 1)) * a ^ η :=
              mul_le_mul_of_nonneg_left haN hfirst_pos.le
      -- Bound high part: ∑' k, f(k + M) ≤ (1 / (1 - 2^{-η})) * a^η
      have hhigh : ∑' k : ℕ, f (k + M) ≤ (1 / (1 - (2 : ℝ) ^ (-η))) * a ^ η := by
        have hterm : ∀ k : ℕ, f (k + M) ≤ ((2 : ℝ) ^ (-η)) ^ M * ((2 : ℝ) ^ (-η)) ^ k := by
          intro k
          have hmin : min 1 ((2 : ℝ) ^ (k + M) * a) ≤ 1 := min_le_left _ _
          have hrpow : 0 ≤ (2 : ℝ) ^ (-((k + M : ℕ) : ℝ) * η) := Real.rpow_nonneg (by norm_num) _
          calc
            f (k + M) ≤ 1 * (2 : ℝ) ^ (-((k + M : ℕ) : ℝ) * η) :=
              mul_le_mul_of_nonneg_right hmin hrpow
            _ = ((2 : ℝ) ^ (-η)) ^ (k + M) := by rw [one_mul, two_rpow_neg_mul_eq]
            _ = ((2 : ℝ) ^ (-η)) ^ M * ((2 : ℝ) ^ (-η)) ^ k := by rw [pow_add, mul_comm]
        have hsum_shift : Summable (fun k : ℕ => f (k + M)) :=
          (summable_nat_add_iff M).mpr hf_sum
        have hsum_rhs : Summable (fun k : ℕ => ((2 : ℝ) ^ (-η)) ^ M * ((2 : ℝ) ^ (-η)) ^ k) :=
          (summable_two_rpow_neg hη0).mul_left _
        have hM_le_a : ((2 : ℝ) ^ (-η)) ^ M ≤ a ^ η := by
          have h2M_pos : 0 < (2 : ℝ) ^ M := by positivity
          have hinv_lt : ((2 : ℝ) ^ M)⁻¹ < a := by
            rw [inv_lt_comm₀ h2M_pos ha_pos]
            rw [inv_lt_iff_one_lt_mul₀ ha_pos]
            exact hM_gt
          have heq : ((2 : ℝ) ^ (-η)) ^ M = (((2 : ℝ) ^ M)⁻¹) ^ η := by
            rw [Real.inv_rpow h2M_pos.le, ← Real.rpow_neg h2M_pos.le,
              ← Real.rpow_natCast (2 : ℝ) M, ← Real.rpow_mul (by norm_num),
              mul_comm (M : ℝ), Real.rpow_mul (by norm_num), Real.rpow_natCast]
          rw [heq]
          exact Real.rpow_le_rpow (by positivity) hinv_lt.le hη0.le
        calc
          ∑' k : ℕ, f (k + M)
          _ ≤ ∑' k : ℕ, ((2 : ℝ) ^ (-η)) ^ M * ((2 : ℝ) ^ (-η)) ^ k :=
              hsum_shift.tsum_le_tsum hterm hsum_rhs
          _ = ((2 : ℝ) ^ (-η)) ^ M * ∑' k : ℕ, ((2 : ℝ) ^ (-η)) ^ k := tsum_mul_left
          _ = (1 / (1 - (2 : ℝ) ^ (-η))) * ((2 : ℝ) ^ (-η)) ^ M := by
              rw [tsum_two_rpow_neg hη0, one_div, mul_comm]
          _ ≤ (1 / (1 - (2 : ℝ) ^ (-η))) * a ^ η :=
              mul_le_mul_of_nonneg_left hM_le_a (by positivity)
      unfold constLP
      linarith

/-- Finite partial sum form of the dyadic Littlewood–Paley split. -/
theorem dyadic_LP_split_finset {η : ℝ} (hη0 : 0 < η) (hη1 : η < 1) (α : ℝ) (N : ℕ) :
    ∑ j ∈ Finset.range N, min 1 ((2 : ℝ) ^ j * |α|) * (2 : ℝ) ^ (-(j : ℝ) * η) ≤
      constLP η * |α| ^ η := by
  have hle : ∑ j ∈ Finset.range N, min 1 ((2 : ℝ) ^ j * |α|) * (2 : ℝ) ^ (-(j : ℝ) * η) ≤
      ∑' j : ℕ, min 1 ((2 : ℝ) ^ j * |α|) * (2 : ℝ) ^ (-(j : ℝ) * η) :=
    (summable_dyadic_min hη0 α).sum_le_tsum (Finset.range N) (fun j _ =>
      mul_nonneg (le_min zero_le_one (by positivity)) (Real.rpow_nonneg (by norm_num) _))
  exact hle.trans (dyadic_LP_split_tsum hη0 hη1 α)

/-- Low-frequency Hölder domination: for `0 < η < 1` and `|α| ≤ π`,
`|α| ≤ π^{1 - η} |α|^η`. -/
theorem abs_le_pi_rpow_mul_rpow_eta {η α : ℝ} (hη0 : 0 < η) (hη1 : η < 1) (hα : |α| ≤ Real.pi) :
    |α| ≤ Real.pi ^ (1 - η) * |α| ^ η := by
  have hpi : 0 < Real.pi := Real.pi_pos
  by_cases h0 : |α| = 0
  · rw [h0, Real.zero_rpow hη0.ne', mul_zero]
  · have hpos : 0 < |α| := lt_of_le_of_ne (abs_nonneg α) (Ne.symm h0)
    have hdiv : |α| / Real.pi ≤ 1 := (div_le_one hpi).mpr hα
    have hrpow : (|α| / Real.pi) ^ (1 - η) ≤ 1 :=
      Real.rpow_le_one (div_nonneg hpos.le hpi.le) hdiv (by linarith)
    have heq : |α| = Real.pi ^ (1 - η) * |α| ^ η * (|α| / Real.pi) ^ (1 - η) := by
      rw [Real.div_rpow hpos.le hpi.le]
      have hpi_ne : Real.pi ^ (1 - η) ≠ 0 := (Real.rpow_pos_of_pos hpi _).ne'
      calc
        |α| = |α| ^ (1 : ℝ) := (Real.rpow_one _).symm
        _ = |α| ^ (η + (1 - η)) := by congr 1; ring
        _ = |α| ^ η * |α| ^ (1 - η) := Real.rpow_add hpos _ _
        _ = Real.pi ^ (1 - η) * |α| ^ η * (|α| ^ (1 - η) / Real.pi ^ (1 - η)) := by
            field_simp [hpi_ne]
    calc
      |α| = Real.pi ^ (1 - η) * |α| ^ η * (|α| / Real.pi) ^ (1 - η) := heq
      _ ≤ Real.pi ^ (1 - η) * |α| ^ η * 1 :=
          mul_le_mul_of_nonneg_left hrpow (mul_nonneg (Real.rpow_nonneg hpi.le _)
            (Real.rpow_nonneg hpos.le _))
      _ = Real.pi ^ (1 - η) * |α| ^ η := mul_one _

/-! ### 4. Corollary 1.1 (`cor:holder`): Hölder continuity of `θ ↦ S_θ` -/

/-- Littlewood–Paley frequency-decomposition package for the circle action `R_α`
(Section 5, lines 814–827). -/
structure CircleLittlewoodPaley {B : Type*} [NormedAddCommGroup B] [NormedSpace ℂ B]
    (C : CircleAction B) (S₀ : B →L[ℂ] B) where
  P_low : B →L[ℂ] B
  P_dyad : ℕ → (B →L[ℂ] B)
  P_til : ℕ → (B →L[ℂ] B)
  C_low : ℝ
  C_kern : ℝ
  C_low_nonneg : 0 ≤ C_low
  C_kern_nonneg : 0 ≤ C_kern
  /-- Dense subspace of vectors with finitely many circle frequencies. -/
  D_dense : Set B
  D_dense_isDense : Dense D_dense
  /-- Finite Littlewood–Paley resolution on `D_dense`: `S₀ f = P_low (S₀ f) + ∑_{j < N} P_{2^j} (S₀ f)`. -/
  finite_decomp : ∀ f ∈ D_dense, ∃ N : ℕ,
    S₀ f = P_low (S₀ f) + ∑ j ∈ Finset.range N, P_dyad j (S₀ f)
  /-- Low-mode difference bound: `‖(R_α - Id) P_low‖ ≤ C_low |α|`. -/
  low_bound : ∀ α : ℝ, ‖(C.R α - ContinuousLinearMap.id ℂ B).comp P_low‖ ≤ C_low * |α|
  /-- Reproducing identity: `(R_α - Id) P_{2^j} = (R_α - Id) P̃_j P_{2^j}`. -/
  reproducing : ∀ (α : ℝ) (j : ℕ),
    (C.R α - ContinuousLinearMap.id ℂ B).comp (P_dyad j) =
      ((C.R α - ContinuousLinearMap.id ℂ B).comp (P_til j)).comp (P_dyad j)
  /-- Kernel shift bound: `‖(R_α - Id) P̃_j‖ ≤ C_kern min(1, 2^j |α|)`. -/
  kern_bound : ∀ (α : ℝ) (j : ℕ),
    ‖(C.R α - ContinuousLinearMap.id ℂ B).comp (P_til j)‖ ≤
      C_kern * min 1 ((2 : ℝ) ^ j * |α|)

/-- Explicit Hölder constant for Corollary 1.1. -/
def constHolder {B : Type*} [NormedAddCommGroup B] [NormedSpace ℂ B]
    {C : CircleAction B} {S₀ : B →L[ℂ] B}
    (lp : CircleLittlewoodPaley C S₀) (C_A η : ℝ) : ℝ :=
  lp.C_low * ‖S₀‖ * Real.pi ^ (1 - η) + lp.C_kern * C_A * constLP η

/-- Core shift bound `‖(R_α - Id) S_0‖ ≤ C_holder |α|^η` for `|α| ≤ π` from dyadic decay
`‖P_{2^j} S_0‖ ≤ C_A 2^{-j η}` (Section 5, lines 824–832). -/
theorem norm_R_sub_id_comp_S0_le {B : Type*} [NormedAddCommGroup B] [NormedSpace ℂ B]
    (C : CircleAction B) (S₀ : B →L[ℂ] B) (lp : CircleLittlewoodPaley C S₀)
    {C_A η : ℝ} (hCA : 0 ≤ C_A) (hη0 : 0 < η) (hη1 : η < 1)
    (hdecay : ∀ j : ℕ, ‖(lp.P_dyad j).comp S₀‖ ≤ C_A * (2 : ℝ) ^ (-(j : ℝ) * η))
    {α : ℝ} (hα : |α| ≤ Real.pi) :
    ‖(C.R α - ContinuousLinearMap.id ℂ B).comp S₀‖ ≤
      constHolder lp C_A η * |α| ^ η := by
  have hCH_nonneg : 0 ≤ constHolder lp C_A η := by
    unfold constHolder
    have := lp.C_low_nonneg
    have := lp.C_kern_nonneg
    have := norm_nonneg S₀
    have := (constLP_pos hη0 hη1).le
    have : 0 ≤ Real.pi ^ (1 - η) := Real.rpow_nonneg Real.pi_pos.le _
    positivity
  have hM_nonneg : 0 ≤ constHolder lp C_A η * |α| ^ η :=
    mul_nonneg hCH_nonneg (Real.rpow_nonneg (abs_nonneg α) _)
  apply ContinuousLinearMap.opNorm_le_bound _ hM_nonneg
  -- Prove the bound on the dense subspace D_dense first
  have hdense : ∀ f ∈ lp.D_dense,
      ‖(C.R α - ContinuousLinearMap.id ℂ B).comp S₀ f‖ ≤ (constHolder lp C_A η * |α| ^ η) * ‖f‖ := by
    intro f hf
    obtain ⟨N, hdecomp⟩ := lp.finite_decomp f hf
    have hsplit : (C.R α - ContinuousLinearMap.id ℂ B).comp S₀ f =
        ((C.R α - ContinuousLinearMap.id ℂ B).comp lp.P_low) (S₀ f) +
          ∑ j ∈ Finset.range N,
            ((C.R α - ContinuousLinearMap.id ℂ B).comp (lp.P_dyad j)) (S₀ f) := by
      simp only [ContinuousLinearMap.comp_apply]
      conv_lhs => rw [hdecomp]
      rw [map_add, map_sum]
    rw [hsplit]
    have hlow_f : ‖((C.R α - ContinuousLinearMap.id ℂ B).comp lp.P_low) (S₀ f)‖ ≤
        (lp.C_low * ‖S₀‖ * Real.pi ^ (1 - η) * |α| ^ η) * ‖f‖ := by
      have h1 := ContinuousLinearMap.le_opNorm ((C.R α - ContinuousLinearMap.id ℂ B).comp lp.P_low) (S₀ f)
      have h2 := lp.low_bound α
      have h3 := ContinuousLinearMap.le_opNorm S₀ f
      have h4 := abs_le_pi_rpow_mul_rpow_eta hη0 hη1 hα
      have hlow0 := lp.C_low_nonneg
      have hS0 := norm_nonneg S₀
      have hf0 := norm_nonneg f
      calc
        ‖((C.R α - ContinuousLinearMap.id ℂ B).comp lp.P_low) (S₀ f)‖
        _ ≤ (lp.C_low * |α|) * (‖S₀‖ * ‖f‖) :=
            h1.trans (mul_le_mul h2 h3 (norm_nonneg _) (mul_nonneg hlow0 (abs_nonneg α)))
        _ = lp.C_low * ‖S₀‖ * |α| * ‖f‖ := by ring
        _ ≤ lp.C_low * ‖S₀‖ * (Real.pi ^ (1 - η) * |α| ^ η) * ‖f‖ := by gcongr
        _ = (lp.C_low * ‖S₀‖ * Real.pi ^ (1 - η) * |α| ^ η) * ‖f‖ := by ring
    have hhi_term : ∀ j ∈ Finset.range N,
        ‖((C.R α - ContinuousLinearMap.id ℂ B).comp (lp.P_dyad j)) (S₀ f)‖ ≤
          (lp.C_kern * C_A * ‖f‖) * (min 1 ((2 : ℝ) ^ j * |α|) * (2 : ℝ) ^ (-(j : ℝ) * η)) := by
      intro j _
      rw [lp.reproducing α j]
      have h1 : ‖(((C.R α - ContinuousLinearMap.id ℂ B).comp (lp.P_til j)).comp (lp.P_dyad j)) (S₀ f)‖ =
          ‖((C.R α - ContinuousLinearMap.id ℂ B).comp (lp.P_til j)) (((lp.P_dyad j).comp S₀) f)‖ := rfl
      rw [h1]
      have h2 := ContinuousLinearMap.le_opNorm
        ((C.R α - ContinuousLinearMap.id ℂ B).comp (lp.P_til j)) (((lp.P_dyad j).comp S₀) f)
      have h3 := lp.kern_bound α j
      have h4 := (ContinuousLinearMap.le_opNorm ((lp.P_dyad j).comp S₀) f).trans
        (mul_le_mul_of_nonneg_right (hdecay j) (norm_nonneg f))
      have hmin0 : 0 ≤ min 1 ((2 : ℝ) ^ j * |α|) := le_min zero_le_one (by positivity)
      calc
        ‖((C.R α - ContinuousLinearMap.id ℂ B).comp (lp.P_til j)) (((lp.P_dyad j).comp S₀) f)‖
        _ ≤ (lp.C_kern * min 1 ((2 : ℝ) ^ j * |α|)) * (C_A * (2 : ℝ) ^ (-(j : ℝ) * η) * ‖f‖) :=
            h2.trans (mul_le_mul h3 h4 (norm_nonneg _) (mul_nonneg lp.C_kern_nonneg hmin0))
        _ = (lp.C_kern * C_A * ‖f‖) * (min 1 ((2 : ℝ) ^ j * |α|) * (2 : ℝ) ^ (-(j : ℝ) * η)) := by
            ring
    have hhi_sum : ‖∑ j ∈ Finset.range N,
          ((C.R α - ContinuousLinearMap.id ℂ B).comp (lp.P_dyad j)) (S₀ f)‖ ≤
        (lp.C_kern * C_A * constLP η * |α| ^ η) * ‖f‖ := by
      have hlp := dyadic_LP_split_finset hη0 hη1 α N
      have hcoef : 0 ≤ lp.C_kern * C_A * ‖f‖ :=
        mul_nonneg (mul_nonneg lp.C_kern_nonneg hCA) (norm_nonneg f)
      calc
        ‖∑ j ∈ Finset.range N, _‖
        _ ≤ ∑ j ∈ Finset.range N, ‖((C.R α - ContinuousLinearMap.id ℂ B).comp (lp.P_dyad j)) (S₀ f)‖ :=
            norm_sum_le _ _
        _ ≤ ∑ j ∈ Finset.range N,
              (lp.C_kern * C_A * ‖f‖) * (min 1 ((2 : ℝ) ^ j * |α|) * (2 : ℝ) ^ (-(j : ℝ) * η)) :=
            Finset.sum_le_sum hhi_term
        _ = (lp.C_kern * C_A * ‖f‖) *
              ∑ j ∈ Finset.range N, min 1 ((2 : ℝ) ^ j * |α|) * (2 : ℝ) ^ (-(j : ℝ) * η) := by
            rw [← Finset.mul_sum]
        _ ≤ (lp.C_kern * C_A * ‖f‖) * (constLP η * |α| ^ η) :=
            mul_le_mul_of_nonneg_left hlp hcoef
        _ = (lp.C_kern * C_A * constLP η * |α| ^ η) * ‖f‖ := by ring
    calc
      ‖((C.R α - ContinuousLinearMap.id ℂ B).comp lp.P_low) (S₀ f) +
          ∑ j ∈ Finset.range N, ((C.R α - ContinuousLinearMap.id ℂ B).comp (lp.P_dyad j)) (S₀ f)‖
      _ ≤ ‖((C.R α - ContinuousLinearMap.id ℂ B).comp lp.P_low) (S₀ f)‖ +
            ‖∑ j ∈ Finset.range N, ((C.R α - ContinuousLinearMap.id ℂ B).comp (lp.P_dyad j)) (S₀ f)‖ :=
          norm_add_le _ _
      _ ≤ (constHolder lp C_A η * |α| ^ η) * ‖f‖ := by
          unfold constHolder; linarith
  -- Extend to all of B by density
  intro f
  have hclosed : IsClosed {x : B | ‖(C.R α - ContinuousLinearMap.id ℂ B).comp S₀ x‖ ≤
      (constHolder lp C_A η * |α| ^ η) * ‖x‖} :=
    isClosed_le ((C.R α - ContinuousLinearMap.id ℂ B).comp S₀).continuous.norm
      (continuous_const.mul continuous_norm)
  exact hclosed.closure_subset_iff.mpr hdense (lp.D_dense_isDense f)

/-- Corollary 1.1 (`cor:holder`): Hölder continuity of the conjugacy-circle operators
`θ ↦ S_θ` on `L²(SU(2); E)` in the circle metric `d_T(θ, θ')`:
`‖S_θ - S_{θ'}‖ ≤ C d_T(θ, θ')^η`. -/
theorem corollary_holder {B : Type*} [NormedAddCommGroup B] [NormedSpace ℂ B]
    (C : CircleAction B) (S : ℝ → (B →L[ℂ] B))
    (hS_factor : ∀ θ : ℝ, S θ = (C.R (θ / 2)).comp ((S 0).comp (C.R (θ / 2))))
    (hS0_comm : ∀ β : ℝ, (S 0).comp (C.R β) = (C.R β).comp (S 0))
    (lp : CircleLittlewoodPaley C (S 0))
    {C_A η : ℝ} (hCA : 0 ≤ C_A) (hη0 : 0 < η) (hη1 : η < 1)
    (hdecay : ∀ j : ℕ, ‖(lp.P_dyad j).comp (S 0)‖ ≤ C_A * (2 : ℝ) ^ (-(j : ℝ) * η))
    (θ θ' : ℝ) :
    ‖S θ - S θ'‖ ≤ constHolder lp C_A η * (circleDist θ θ') ^ η := by
  obtain ⟨α, k, hα_eq, hα_abs, hα_pi⟩ := exists_circleDist_rep θ θ'
  rw [C.opNorm_S_sub_eq S hS_factor hS0_comm hα_eq, ← hα_abs]
  exact norm_R_sub_id_comp_S0_le C (S 0) lp hCA hη0 hη1 hdecay hα_pi

/-- Direct bridge from Theorem A (`∀ R ≥ 1, ‖P_R S_0‖ ≤ C_A R^{-η}` with `η = (1/8) min(1, ε)`)
to Corollary 1.1 (`∀ θ θ', ‖S_θ - S_{θ'}‖ ≤ C d_T(θ, θ')^η`). -/
theorem theorem_A_implies_holder {B : Type*} [NormedAddCommGroup B] [NormedSpace ℂ B]
    (C : CircleAction B) (S : ℝ → (B →L[ℂ] B))
    (hS_factor : ∀ θ : ℝ, S θ = (C.R (θ / 2)).comp ((S 0).comp (C.R (θ / 2))))
    (hS0_comm : ∀ β : ℝ, (S 0).comp (C.R β) = (C.R β).comp (S 0))
    (P : ℝ → (B →L[ℂ] B))
    (lp : CircleLittlewoodPaley C (S 0))
    (hP_dyad : ∀ j : ℕ, lp.P_dyad j = P ((2 : ℝ) ^ j))
    {C_A ε : ℝ} (hCA : 0 ≤ C_A) (hε : 0 < ε)
    (hthmA : ∀ R : ℝ, 1 ≤ R → ‖(P R).comp (S 0)‖ ≤ C_A * R ^ (-eta ε)) :
    ∀ θ θ' : ℝ, ‖S θ - S θ'‖ ≤ constHolder lp C_A (eta ε) * (circleDist θ θ') ^ (eta ε) := by
  have hη0 : 0 < eta ε := eta_pos hε
  have hη1 : eta ε < 1 := eta_lt_one ε
  have hdecay : ∀ j : ℕ, ‖(lp.P_dyad j).comp (S 0)‖ ≤ C_A * (2 : ℝ) ^ (-(j : ℝ) * eta ε) := by
    intro j
    rw [hP_dyad j]
    have h2j : (1 : ℝ) ≤ (2 : ℝ) ^ j := one_le_pow₀ (by norm_num)
    have h := hthmA ((2 : ℝ) ^ j) h2j
    have hrpow : ((2 : ℝ) ^ j) ^ (-eta ε) = (2 : ℝ) ^ (-(j : ℝ) * eta ε) := by
      rw [← Real.rpow_natCast (2 : ℝ) j, ← Real.rpow_mul (by norm_num)]
      congr 1; ring
    rwa [hrpow] at h
  exact corollary_holder C S hS_factor hS0_comm lp hCA hη0 hη1 hdecay

/-- End-to-end composition of `BanachT.ScalesAndFold.theorem_A` and `theorem_A_implies_holder`:
from `DirectionalBourgainInput` (with exponent `ε > 0`), the Section 4 localization reduction
`hred`, `CircleAction`, and `CircleLittlewoodPaley`, `θ ↦ S_θ` is `η`-Hölder with
`η = (1/8) min(1, ε)`. -/
theorem bourgain_to_holder {X B : Type*}
    [NormedAddCommGroup X] [NormedSpace ℂ X] [CompleteSpace X]
    [NormedAddCommGroup B] [NormedSpace ℂ B]
    (T : TorusTranslationSpace X) (dir : DirectionalBourgainInput T)
    (kw : KernelWeight) (fk : FoldKernel)
    (C : CircleAction B) (S : ℝ → (B →L[ℂ] B)) (P : ℝ → (B →L[ℂ] B))
    (hS_factor : ∀ θ : ℝ, S θ = (C.R (θ / 2)).comp ((S 0).comp (C.R (θ / 2))))
    (hS0_comm : ∀ β : ℝ, (S 0).comp (C.R β) = (C.R β).comp (S 0))
    (lp : CircleLittlewoodPaley C (S 0))
    (hP_dyad : ∀ j : ℕ, lp.P_dyad j = P ((2 : ℝ) ^ j))
    {a_ψ b_ψ c_b C_ψ C₀_max C_d_max C_mult_max : ℝ}
    (ha : 0 < a_ψ) (hab : a_ψ < b_ψ) (hcb : 0 < c_b) (hCψ : 0 ≤ C_ψ)
    (hC₀_nonneg : 0 ≤ C₀_max) (hCd_nonneg : 0 ≤ C_d_max) (hCm_nonneg : 0 ≤ C_mult_max)
    (D_dense : Set B) (hD_dense : Dense D_dense)
    (hred : ∀ (R : ℝ), 1 ≤ R → ∀ f ∈ D_dense,
      ∃ F : ℝ → X,
        c_b * ‖(P R).comp (S 0) f‖ ≤
          (Real.sqrt 2)⁻¹ * l2Norm (-(1 / 2 : ℝ)) (1 / 2)
            (fun y => T_sigma T kw 1 F y + T_sigma T kw (-1) F y) ∧
        l2Norm (-(1 / 2 : ℝ)) (1 / 2) F ≤ C_ψ * ‖f‖ ∧
        ∃ sp : DyadicBandSplit T fk a_ψ b_ψ R F,
          sp.dec_low.C₀ ≤ C₀_max ∧ sp.dec_low.C_d ≤ C_d_max ∧ sp.C_mult ≤ C_mult_max) :
    ∃ C_H : ℝ, 0 ≤ C_H ∧
      ∀ θ θ' : ℝ, ‖S θ - S θ'‖ ≤ C_H * (circleDist θ θ') ^ (eta dir.ε) := by
  obtain ⟨C_A, hCA, hthmA⟩ :=
    theorem_A T dir kw fk (S 0) P ha hab hcb hCψ hC₀_nonneg hCd_nonneg hCm_nonneg
      D_dense hD_dense hred
  refine ⟨constHolder lp C_A (eta dir.ε), ?_,
    theorem_A_implies_holder C S hS_factor hS0_comm P lp hP_dyad hCA dir.ε_pos hthmA⟩
  unfold constHolder
  have hη0 := eta_pos dir.ε_pos
  have hη1 := eta_lt_one dir.ε
  have hlp := constLP_pos hη0 hη1
  have h1 := lp.C_low_nonneg
  have h2 := lp.C_kern_nonneg
  have hpi : 0 ≤ Real.pi ^ (1 - eta dir.ε) := Real.rpow_nonneg Real.pi_pos.le _
  positivity

end BanachT.Holder
