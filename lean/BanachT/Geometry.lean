import Mathlib

/-!
# Torus coordinates, incidence kernel, and mixed derivatives on `SU(2)`

This module formalizes Section 3 (`lem:coord`, `lem:kernel`, `lem:mixed`) and the
matrix conjugacy-circle identities of Section 5 of the paper, together with the
exact `O(ℓ³)` bilinear remainder bound for `Γ - Γ̃_{ij}` on `I² = [-1/2, 1/2]²`.
-/

noncomputable section

namespace BanachT.Geometry

open Complex Matrix Real Set

/-! ### 1. Matrix definitions and algebraic `SU(2) ≅ S³` geometry (`lem:coord`) -/

/-- The diagonal circle subgroup element `d_α = diag(e^{iα}, e^{-iα}) ∈ SU(2)`. -/
def dMat (α : ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  !![Complex.exp ((α : ℂ) * I), 0; 0, Complex.exp (-((α : ℂ) * I))]

/-- The conjugacy-circle base matrix `u_θ = 2^{-1/2} [[e^{iθ}, -1], [1, e^{-iθ}]] ∈ SU(2)`. -/
def uMat (θ : ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  ((Real.sqrt 2 : ℂ)⁻¹) • !![Complex.exp ((θ : ℂ) * I), -1; 1, Complex.exp (-((θ : ℂ) * I))]

/-- Point on the conjugacy circle: `c_{θ, α} = d_α u_θ d_{-α}`. -/
def conjCircle (θ α : ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  dMat α * uMat θ * dMat (-α)

/-- Identify `z = (z₁, z₂) ∈ S³ ⊂ ℂ²` with the `2 × 2` matrix having first row `z`. -/
def rowMat (z : ℂ × ℂ) : Matrix (Fin 2) (Fin 2) ℂ :=
  !![z.1, z.2; -star z.2, star z.1]

/-- Torus coordinates on `S³ ≅ SU(2)` with height `y ∈ [-1, 1]` and angles `(t, u)`. -/
def torusCoord (y t u : ℝ) : ℂ × ℂ :=
  ((Real.sqrt ((1 + y) / 2) : ℂ) * Complex.exp ((t : ℂ) * I),
   (Real.sqrt ((1 - y) / 2) : ℂ) * Complex.exp (((t + u : ℝ) : ℂ) * I))

/-- Height coordinate `y = 2 |z₁|² - 1` on `S³`. -/
def height (z : ℂ × ℂ) : ℝ :=
  2 * ‖z.1‖ ^ 2 - 1

/-- Hermitian inner product `⟨z, w⟩ = z₁ w̄₁ + z₂ w̄₂` on `ℂ²`. -/
def hermInner (z w : ℂ × ℂ) : ℂ :=
  z.1 * star w.1 + z.2 * star w.2

/-- Orthogonal complement vector `z^⊥ = (-z̄₂, z̄₁)`. -/
def zPerp (z : ℂ × ℂ) : ℂ × ℂ :=
  (-star z.2, star z.1)

/-- Parametrization of the incidence circle `{w : ⟨z, w⟩ = 2^{-1/2}}`. -/
def incPoint (z : ℂ × ℂ) (φ : ℝ) : ℂ × ℂ :=
  let s : ℂ := (Real.sqrt 2 : ℂ)⁻¹
  let e : ℂ := Complex.exp ((φ : ℂ) * I)
  (s * (z.1 + e * (zPerp z).1), s * (z.2 + e * (zPerp z).2))

private lemma conj_exp_ofReal_mul_I (r : ℝ) :
    (starRingEnd ℂ) (Complex.exp ((r : ℂ) * I)) = Complex.exp (-((r : ℂ) * I)) := by
  rw [← Complex.exp_conj]
  simp

private lemma conj_exp_neg_ofReal_mul_I (r : ℝ) :
    (starRingEnd ℂ) (Complex.exp (-((r : ℂ) * I))) = Complex.exp ((r : ℂ) * I) := by
  rw [← Complex.exp_conj]
  simp

private lemma star_exp_ofReal_mul_I (r : ℝ) :
    star (Complex.exp ((r : ℂ) * I)) = Complex.exp (-((r : ℂ) * I)) :=
  conj_exp_ofReal_mul_I r

private lemma star_ofReal_eq (r : ℝ) : star (r : ℂ) = (r : ℂ) := by
  simp

private lemma exp_neg_ofReal_mul_I_re (r : ℝ) :
    (Complex.exp (-((r : ℂ) * I))).re = Real.cos r := by
  rw [show -((r : ℂ) * I) = (((-r : ℝ) : ℂ) * I) by push_cast; ring,
    Complex.exp_ofReal_mul_I_re, Real.cos_neg]

private lemma exp_neg_ofReal_mul_I_im (r : ℝ) :
    (Complex.exp (-((r : ℂ) * I))).im = -Real.sin r := by
  rw [show -((r : ℂ) * I) = (((-r : ℝ) : ℂ) * I) by push_cast; ring,
    Complex.exp_ofReal_mul_I_im, Real.sin_neg]

private lemma inv_sqrt_two_mul_self :
    ((Real.sqrt 2 : ℂ)⁻¹) * ((Real.sqrt 2 : ℂ)⁻¹) = (2 : ℂ)⁻¹ := by
  have h : (Real.sqrt 2 : ℂ) * (Real.sqrt 2 : ℂ) = 2 := by
    exact_mod_cast Real.mul_self_sqrt (by norm_num : (0 : ℝ) ≤ 2)
  rw [← mul_inv, h]

private lemma inv_sqrt_two_sq :
    ((Real.sqrt 2 : ℂ)⁻¹) ^ 2 = (2 : ℂ)⁻¹ := by
  rw [sq, inv_sqrt_two_mul_self]

private lemma exp_mul_exp_neg (z : ℂ) : Complex.exp z * Complex.exp (-z) = 1 := by
  rw [← Complex.exp_add, add_neg_cancel, Complex.exp_zero]

private lemma exp_neg_mul_exp (z : ℂ) : Complex.exp (-z) * Complex.exp z = 1 := by
  rw [← Complex.exp_add, neg_add_cancel, Complex.exp_zero]

theorem dMat_zero : dMat 0 = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [dMat]

theorem dMat_mul (α β : ℝ) : dMat α * dMat β = dMat (α + β) := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [dMat, Matrix.mul_apply, ← Complex.exp_add] <;> ring_nf

theorem dMat_comm (α β : ℝ) : dMat α * dMat β = dMat β * dMat α := by
  rw [dMat_mul, dMat_mul, add_comm]

theorem dMat_conjTranspose (α : ℝ) : (dMat α)ᴴ = dMat (-α) := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [dMat, Matrix.conjTranspose_apply, conj_exp_ofReal_mul_I, conj_exp_neg_ofReal_mul_I]

theorem dMat_mul_conjTranspose (α : ℝ) : dMat α * (dMat α)ᴴ = 1 := by
  rw [dMat_conjTranspose, dMat_mul, add_neg_cancel, dMat_zero]

theorem dMat_conjTranspose_mul (α : ℝ) : (dMat α)ᴴ * dMat α = 1 := by
  rw [dMat_conjTranspose, dMat_mul, neg_add_cancel, dMat_zero]

theorem dMat_det (α : ℝ) : (dMat α).det = 1 := by
  simp [dMat, Matrix.det_fin_two, exp_mul_exp_neg]

theorem uMat_mul_conjTranspose (θ : ℝ) : uMat θ * (uMat θ)ᴴ = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [uMat, Matrix.mul_apply, Matrix.conjTranspose_apply,
      conj_exp_ofReal_mul_I, conj_exp_neg_ofReal_mul_I]
  · calc
      ((Real.sqrt 2 : ℂ)⁻¹) * Complex.exp ((θ : ℂ) * I) *
          (((Real.sqrt 2 : ℂ)⁻¹) * Complex.exp (-((θ : ℂ) * I))) +
        ((Real.sqrt 2 : ℂ)⁻¹) * ((Real.sqrt 2 : ℂ)⁻¹)
      _ = (((Real.sqrt 2 : ℂ)⁻¹) * ((Real.sqrt 2 : ℂ)⁻¹)) *
            (Complex.exp ((θ : ℂ) * I) * Complex.exp (-((θ : ℂ) * I)) + 1) := by ring
      _ = (2 : ℂ)⁻¹ * (1 + 1) := by rw [inv_sqrt_two_mul_self, exp_mul_exp_neg]
      _ = 1 := by norm_num
  · ring
  · ring
  · calc
      ((Real.sqrt 2 : ℂ)⁻¹) * ((Real.sqrt 2 : ℂ)⁻¹) +
        ((Real.sqrt 2 : ℂ)⁻¹) * Complex.exp (-((θ : ℂ) * I)) *
          (((Real.sqrt 2 : ℂ)⁻¹) * Complex.exp ((θ : ℂ) * I))
      _ = (((Real.sqrt 2 : ℂ)⁻¹) * ((Real.sqrt 2 : ℂ)⁻¹)) *
            (1 + Complex.exp (-((θ : ℂ) * I)) * Complex.exp ((θ : ℂ) * I)) := by ring
      _ = (2 : ℂ)⁻¹ * (1 + 1) := by rw [inv_sqrt_two_mul_self, exp_neg_mul_exp]
      _ = 1 := by norm_num

theorem uMat_conjTranspose_mul (θ : ℝ) : (uMat θ)ᴴ * uMat θ = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [uMat, Matrix.mul_apply, Matrix.conjTranspose_apply,
      conj_exp_ofReal_mul_I, conj_exp_neg_ofReal_mul_I]
  · calc
      ((Real.sqrt 2 : ℂ)⁻¹) * Complex.exp (-((θ : ℂ) * I)) *
          (((Real.sqrt 2 : ℂ)⁻¹) * Complex.exp ((θ : ℂ) * I)) +
        ((Real.sqrt 2 : ℂ)⁻¹) * ((Real.sqrt 2 : ℂ)⁻¹)
      _ = (((Real.sqrt 2 : ℂ)⁻¹) * ((Real.sqrt 2 : ℂ)⁻¹)) *
            (Complex.exp (-((θ : ℂ) * I)) * Complex.exp ((θ : ℂ) * I) + 1) := by ring
      _ = (2 : ℂ)⁻¹ * (1 + 1) := by rw [inv_sqrt_two_mul_self, exp_neg_mul_exp]
      _ = 1 := by norm_num
  · ring
  · ring
  · calc
      ((Real.sqrt 2 : ℂ)⁻¹) * ((Real.sqrt 2 : ℂ)⁻¹) +
        ((Real.sqrt 2 : ℂ)⁻¹) * Complex.exp ((θ : ℂ) * I) *
          (((Real.sqrt 2 : ℂ)⁻¹) * Complex.exp (-((θ : ℂ) * I)))
      _ = (((Real.sqrt 2 : ℂ)⁻¹) * ((Real.sqrt 2 : ℂ)⁻¹)) *
            (1 + Complex.exp ((θ : ℂ) * I) * Complex.exp (-((θ : ℂ) * I))) := by ring
      _ = (2 : ℂ)⁻¹ * (1 + 1) := by rw [inv_sqrt_two_mul_self, exp_mul_exp_neg]
      _ = 1 := by norm_num

theorem uMat_det (θ : ℝ) : (uMat θ).det = 1 := by
  simp only [uMat, Matrix.det_fin_two, Matrix.smul_apply, smul_eq_mul,
    Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_fin_one]
  calc
    ((Real.sqrt 2 : ℂ)⁻¹) * Complex.exp ((θ : ℂ) * I) *
        (((Real.sqrt 2 : ℂ)⁻¹) * Complex.exp (-((θ : ℂ) * I))) -
      ((Real.sqrt 2 : ℂ)⁻¹) * (-1) * (((Real.sqrt 2 : ℂ)⁻¹) * 1)
    _ = (((Real.sqrt 2 : ℂ)⁻¹) * ((Real.sqrt 2 : ℂ)⁻¹)) *
          (Complex.exp ((θ : ℂ) * I) * Complex.exp (-((θ : ℂ) * I)) + 1) := by ring
    _ = (2 : ℂ)⁻¹ * (1 + 1) := by rw [inv_sqrt_two_mul_self, exp_mul_exp_neg]
    _ = 1 := by norm_num

/-- Exact factorization `u_θ = d_{θ/2} u_0 d_{θ/2}` used in Section 5 (`cor:holder`). -/
theorem uMat_eq_dMat_mul (θ : ℝ) :
    uMat θ = dMat (θ / 2) * uMat 0 * dMat (θ / 2) := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [uMat, dMat, Matrix.mul_apply]
  · rw [mul_right_comm, ← Complex.exp_add, mul_comm]; congr 2; ring
  · rw [mul_right_comm, ← Complex.exp_add]; simp
  · rw [mul_right_comm, ← Complex.exp_add]; simp
  · rw [mul_right_comm, ← Complex.exp_add, mul_comm]; congr 2; ring

/-- Exact conjugacy-circle commutation `d_α u_θ d_{-α} = d_{θ/2} (d_α u_0 d_{-α}) d_{θ/2}`. -/
theorem conjCircle_eq_dMat_mul (θ α : ℝ) :
    conjCircle θ α = dMat (θ / 2) * conjCircle 0 α * dMat (θ / 2) := by
  unfold conjCircle
  rw [uMat_eq_dMat_mul θ]
  calc
    dMat α * (dMat (θ / 2) * uMat 0 * dMat (θ / 2)) * dMat (-α)
    _ = (dMat α * dMat (θ / 2)) * uMat 0 * (dMat (θ / 2) * dMat (-α)) := by
        simp [Matrix.mul_assoc]
    _ = (dMat (θ / 2) * dMat α) * uMat 0 * (dMat (-α) * dMat (θ / 2)) := by
        rw [dMat_comm α (θ / 2), dMat_comm (θ / 2) (-α)]
    _ = dMat (θ / 2) * (dMat α * uMat 0 * dMat (-α)) * dMat (θ / 2) := by
        simp [Matrix.mul_assoc]

theorem conjCircle_mul_conjTranspose (θ α : ℝ) :
    conjCircle θ α * (conjCircle θ α)ᴴ = 1 := by
  unfold conjCircle
  rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul]
  calc
    dMat α * uMat θ * dMat (-α) * ((dMat (-α))ᴴ * ((uMat θ)ᴴ * (dMat α)ᴴ))
    _ = dMat α * uMat θ * (dMat (-α) * (dMat (-α))ᴴ) * (uMat θ)ᴴ * (dMat α)ᴴ := by
        simp [Matrix.mul_assoc]
    _ = dMat α * (uMat θ * (uMat θ)ᴴ) * (dMat α)ᴴ := by
        rw [dMat_mul_conjTranspose, Matrix.mul_one]; simp [Matrix.mul_assoc]
    _ = 1 := by
        rw [uMat_mul_conjTranspose, Matrix.mul_one, dMat_mul_conjTranspose]

theorem conjCircle_det (θ α : ℝ) : (conjCircle θ α).det = 1 := by
  unfold conjCircle
  rw [Matrix.det_mul, Matrix.det_mul, dMat_det, uMat_det, dMat_det]
  norm_num

theorem conjCircle_zero_entry_00 (α : ℝ) :
    conjCircle 0 α 0 0 = (Real.sqrt 2 : ℂ)⁻¹ := by
  simp [conjCircle, dMat, uMat, Matrix.mul_apply]
  calc
    Complex.exp ((α : ℂ) * I) * (Real.sqrt 2 : ℂ)⁻¹ * Complex.exp (-((α : ℂ) * I))
    _ = (Real.sqrt 2 : ℂ)⁻¹ * (Complex.exp ((α : ℂ) * I) * Complex.exp (-((α : ℂ) * I))) := by ring
    _ = (Real.sqrt 2 : ℂ)⁻¹ := by rw [exp_mul_exp_neg, mul_one]

theorem conjCircle_conjTranspose_entries (θ α : ℝ) :
    (conjCircle θ α)ᴴ =
      ((Real.sqrt 2 : ℂ)⁻¹) •
        !![Complex.exp (-((θ : ℂ) * I)), -Complex.exp (((2 * α + Real.pi : ℝ) : ℂ) * I);
           Complex.exp (-(((2 * α + Real.pi : ℝ) : ℂ) * I)), Complex.exp ((θ : ℂ) * I)] := by
  have hpi : Complex.exp ((Real.pi : ℂ) * I) = -1 := Complex.exp_pi_mul_I
  have hnegpi : Complex.exp (-((Real.pi : ℂ) * I)) = -1 := by
    rw [Complex.exp_neg, Complex.exp_pi_mul_I]; norm_num
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [conjCircle, dMat, uMat, Matrix.conjTranspose_apply,
      conj_exp_ofReal_mul_I, conj_exp_neg_ofReal_mul_I]
  · calc
      Complex.exp (-((α : ℂ) * I)) * (((Real.sqrt 2 : ℂ)⁻¹) * Complex.exp (-((θ : ℂ) * I))) *
          Complex.exp ((α : ℂ) * I)
      _ = (Complex.exp (-((α : ℂ) * I)) * Complex.exp ((α : ℂ) * I)) *
            (((Real.sqrt 2 : ℂ)⁻¹) * Complex.exp (-((θ : ℂ) * I))) := by ring
      _ = ((Real.sqrt 2 : ℂ)⁻¹) * Complex.exp (-((θ : ℂ) * I)) := by rw [exp_neg_mul_exp, one_mul]
  · have h : (2 * (α : ℂ) + (Real.pi : ℂ)) * I =
        ((α : ℂ) * I + (α : ℂ) * I) + (Real.pi : ℂ) * I := by ring
    rw [h, Complex.exp_add, Complex.exp_add, hpi]; ring
  · have h : -((2 * (α : ℂ) + (Real.pi : ℂ)) * I) =
        (-((α : ℂ) * I) + -((α : ℂ) * I)) + -((Real.pi : ℂ) * I) := by ring
    rw [h, Complex.exp_add, Complex.exp_add, hnegpi]; ring
  · calc
      Complex.exp ((α : ℂ) * I) * (((Real.sqrt 2 : ℂ)⁻¹) * Complex.exp ((θ : ℂ) * I)) *
          Complex.exp (-((α : ℂ) * I))
      _ = (Complex.exp ((α : ℂ) * I) * Complex.exp (-((α : ℂ) * I))) *
            (((Real.sqrt 2 : ℂ)⁻¹) * Complex.exp ((θ : ℂ) * I)) := by ring
      _ = ((Real.sqrt 2 : ℂ)⁻¹) * Complex.exp ((θ : ℂ) * I) := by rw [exp_mul_exp_neg, one_mul]

theorem torusCoord_normSq {y : ℝ} (hy : y ∈ Icc (-1 : ℝ) 1) (t u : ℝ) :
    ‖(torusCoord y t u).1‖ ^ 2 + ‖(torusCoord y t u).2‖ ^ 2 = 1 := by
  have hy1 : 0 ≤ (1 + y) / 2 := by linarith [hy.1]
  have hy2 : 0 ≤ (1 - y) / 2 := by linarith [hy.2]
  simp only [torusCoord, norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _),
    Complex.norm_exp_ofReal_mul_I, mul_one, Real.sq_sqrt hy1, Real.sq_sqrt hy2]
  ring

theorem torusCoord_height {y : ℝ} (hy : y ∈ Icc (-1 : ℝ) 1) (t u : ℝ) :
    height (torusCoord y t u) = y := by
  have hy1 : 0 ≤ (1 + y) / 2 := by linarith [hy.1]
  simp only [height, torusCoord, norm_mul, Complex.norm_real,
    Real.norm_of_nonneg (Real.sqrt_nonneg _), Complex.norm_exp_ofReal_mul_I,
    mul_one, Real.sq_sqrt hy1]
  ring

private lemma mul_star_eq_normSq_cast (c : ℂ) : c * star c = ((‖c‖ ^ 2 : ℝ) : ℂ) := by
  rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]

theorem rowMat_mul_conjTranspose {z : ℂ × ℂ} (hz : ‖z.1‖ ^ 2 + ‖z.2‖ ^ 2 = 1) :
    rowMat z * (rowMat z)ᴴ = 1 := by
  have hzc : z.1 * star z.1 + z.2 * star z.2 = 1 := by
    rw [mul_star_eq_normSq_cast, mul_star_eq_normSq_cast]
    exact_mod_cast hz
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [rowMat, Matrix.mul_apply, Matrix.conjTranspose_apply]
  · exact hzc
  · ring
  · ring
  · calc
      star z.2 * z.2 + star z.1 * z.1 = z.1 * star z.1 + z.2 * star z.2 := by ring
      _ = 1 := hzc

theorem rowMat_conjTranspose_mul {z : ℂ × ℂ} (hz : ‖z.1‖ ^ 2 + ‖z.2‖ ^ 2 = 1) :
    (rowMat z)ᴴ * rowMat z = 1 := by
  have hzc : z.1 * star z.1 + z.2 * star z.2 = 1 := by
    rw [mul_star_eq_normSq_cast, mul_star_eq_normSq_cast]
    exact_mod_cast hz
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [rowMat, Matrix.mul_apply, Matrix.conjTranspose_apply]
  · calc
      star z.1 * z.1 + z.2 * star z.2 = z.1 * star z.1 + z.2 * star z.2 := by ring
      _ = 1 := hzc
  · ring
  · ring
  · calc
      star z.2 * z.2 + z.1 * star z.1 = z.1 * star z.1 + z.2 * star z.2 := by ring
      _ = 1 := hzc

theorem rowMat_det {z : ℂ × ℂ} (hz : ‖z.1‖ ^ 2 + ‖z.2‖ ^ 2 = 1) :
    (rowMat z).det = 1 := by
  simp only [rowMat, Matrix.det_fin_two, Matrix.of_apply, Matrix.cons_val',
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
  rw [show z.1 * star z.1 - z.2 * -star z.2 = z.1 * star z.1 + z.2 * star z.2 by ring]
  rw [mul_star_eq_normSq_cast, mul_star_eq_normSq_cast]
  exact_mod_cast hz

theorem rowMat_mul_conjTranspose_entry_00 (z w : ℂ × ℂ) :
    (rowMat z * (rowMat w)ᴴ) 0 0 = hermInner z w := by
  simp [rowMat, hermInner, Matrix.mul_apply, Matrix.conjTranspose_apply]

/-- Lemma 3.1 (`lem:coord`): left multiplication by `d_{-θ}` shifts `t ↦ t - θ` and fixes `y, u`. -/
theorem left_action_dMat_torusCoord (θ y t u : ℝ) :
    dMat (-θ) * rowMat (torusCoord y t u) = rowMat (torusCoord y (t - θ) u) := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [dMat, rowMat, torusCoord, Matrix.mul_apply, ← Complex.exp_conj]
  · rw [mul_left_comm, ← Complex.exp_add]; congr 2; ring
  · rw [mul_left_comm, ← Complex.exp_add]; congr 2; ring
  · rw [mul_left_comm, ← Complex.exp_add]; congr 2; ring
  · rw [mul_left_comm, ← Complex.exp_add]; congr 2; ring

/-- Action of `t ↦ t - θ` on torus Fourier modes `e^{i(kt + nu)}` (`lem:coord`). -/
theorem fourier_mode_shift (k n : ℤ) (θ t u : ℝ) :
    Complex.exp (I * (((k : ℝ) * (t - θ) + (n : ℝ) * u : ℝ) : ℂ)) =
      Complex.exp (-I * (k : ℂ) * (θ : ℂ)) *
        Complex.exp (I * (((k : ℝ) * t + (n : ℝ) * u : ℝ) : ℂ)) := by
  rw [← Complex.exp_add]
  congr 1
  push_cast
  ring

/-! ### 2. Exact branch functions, incidence identity, and Jacobian (`lem:kernel`) -/

/-- Discriminant `D(x, y) = 1 - x² - y²`. -/
def D (x y : ℝ) : ℝ := 1 - x ^ 2 - y ^ 2

/-- Cosine of the second shift `B₁(x, y)`. -/
def cosB1 (x y : ℝ) : ℝ := -(x * y) / Real.sqrt ((1 - x ^ 2) * (1 - y ^ 2))

/-- Second shift `B₁(x, y) ∈ (0, π)` on `{D > 0}`. -/
def B1 (x y : ℝ) : ℝ := Real.arccos (cosB1 x y)

/-- Cosine of the first shift `A₁(x, y)`. -/
def cosA1 (x y : ℝ) : ℝ := (1 + x + y) / Real.sqrt (2 * (1 + x) * (1 + y))

/-- Sine of the first shift `A₁(x, y)`. -/
def sinA1 (x y : ℝ) : ℝ := -Real.sqrt (D x y) / Real.sqrt (2 * (1 + x) * (1 + y))

/-- First shift `A₁(x, y) ∈ (-π, 0)` on `{D > 0}`, realized as `-arccos(cosA1 x y)`. -/
def A1 (x y : ℝ) : ℝ := -Real.arccos (cosA1 x y)

/-- The angular shift map `Γ(x, y) = (A₁(x, y), B₁(x, y))`. -/
def Gamma (x y : ℝ) : ℝ × ℝ := (A1 x y, B1 x y)

lemma D_pos_imp_one_sub_sq_pos {x y : ℝ} (hD : 0 < D x y) :
    0 < 1 - x ^ 2 ∧ 0 < 1 - y ^ 2 := by
  unfold D at hD
  constructor <;> nlinarith [sq_nonneg x, sq_nonneg y]

lemma D_pos_imp_abs_lt_one {x y : ℝ} (hD : 0 < D x y) :
    |x| < 1 ∧ |y| < 1 := by
  obtain ⟨hx, hy⟩ := D_pos_imp_one_sub_sq_pos hD
  constructor
  · rw [abs_lt]; constructor <;> nlinarith
  · rw [abs_lt]; constructor <;> nlinarith

lemma D_pos_imp_one_add_pos {x y : ℝ} (hD : 0 < D x y) :
    0 < 1 + x ∧ 0 < 1 + y ∧ 0 < 1 - x ∧ 0 < 1 - y := by
  obtain ⟨hx, hy⟩ := D_pos_imp_abs_lt_one hD
  rw [abs_lt] at hx hy
  exact ⟨by linarith, by linarith, by linarith, by linarith⟩

theorem one_sub_cosB1_sq {x y : ℝ} (hD : 0 < D x y) :
    1 - (cosB1 x y) ^ 2 = D x y / ((1 - x ^ 2) * (1 - y ^ 2)) := by
  obtain ⟨hx, hy⟩ := D_pos_imp_one_sub_sq_pos hD
  have hprod : 0 < (1 - x ^ 2) * (1 - y ^ 2) := mul_pos hx hy
  unfold cosB1 D
  rw [div_pow, Real.sq_sqrt hprod.le]
  field_simp [hprod.ne']
  ring

theorem abs_cosB1_lt_one {x y : ℝ} (hD : 0 < D x y) : |cosB1 x y| < 1 := by
  obtain ⟨hx, hy⟩ := D_pos_imp_one_sub_sq_pos hD
  have h1 : 0 < 1 - (cosB1 x y) ^ 2 := by
    rw [one_sub_cosB1_sq hD]
    exact div_pos hD (mul_pos hx hy)
  rw [abs_lt]; constructor <;> nlinarith

theorem B1_mem_Ioo {x y : ℝ} (hD : 0 < D x y) : B1 x y ∈ Ioo 0 Real.pi := by
  have h := abs_lt.mp (abs_cosB1_lt_one hD)
  exact ⟨Real.arccos_pos.mpr h.2, Real.arccos_lt_pi.mpr h.1⟩

theorem cos_B1 {x y : ℝ} (hD : 0 < D x y) : Real.cos (B1 x y) = cosB1 x y := by
  have h := abs_lt.mp (abs_cosB1_lt_one hD)
  exact Real.cos_arccos h.1.le h.2.le

theorem sin_B1 {x y : ℝ} (hD : 0 < D x y) :
    Real.sin (B1 x y) = Real.sqrt (D x y) / Real.sqrt ((1 - x ^ 2) * (1 - y ^ 2)) := by
  unfold B1
  rw [Real.sin_arccos, one_sub_cosB1_sq hD, Real.sqrt_div hD.le]

theorem one_sub_cosA1_sq {x y : ℝ} (hD : 0 < D x y) :
    1 - (cosA1 x y) ^ 2 = D x y / (2 * (1 + x) * (1 + y)) := by
  obtain ⟨hx, hy, _, _⟩ := D_pos_imp_one_add_pos hD
  have hden : 0 < 2 * (1 + x) * (1 + y) := by positivity
  unfold cosA1 D
  rw [div_pow, Real.sq_sqrt hden.le]
  field_simp [hden.ne']
  ring

theorem cosA1_sq_add_sinA1_sq {x y : ℝ} (hD : 0 < D x y) :
    (cosA1 x y) ^ 2 + (sinA1 x y) ^ 2 = 1 := by
  obtain ⟨hx, hy, _, _⟩ := D_pos_imp_one_add_pos hD
  have hden : 0 < 2 * (1 + x) * (1 + y) := by positivity
  have h1 := one_sub_cosA1_sq hD
  unfold sinA1
  rw [div_pow, neg_sq, Real.sq_sqrt hD.le, Real.sq_sqrt hden.le]
  linarith

theorem abs_cosA1_lt_one {x y : ℝ} (hD : 0 < D x y) : |cosA1 x y| < 1 := by
  obtain ⟨hx, hy, _, _⟩ := D_pos_imp_one_add_pos hD
  have hden : 0 < 2 * (1 + x) * (1 + y) := by positivity
  have h1 : 0 < 1 - (cosA1 x y) ^ 2 := by
    rw [one_sub_cosA1_sq hD]
    exact div_pos hD hden
  rw [abs_lt]; constructor <;> nlinarith

theorem A1_mem_Ioo {x y : ℝ} (hD : 0 < D x y) : A1 x y ∈ Ioo (-Real.pi) 0 := by
  have h := abs_lt.mp (abs_cosA1_lt_one hD)
  unfold A1
  exact ⟨neg_lt_neg (Real.arccos_lt_pi.mpr h.1), neg_lt_zero.mpr (Real.arccos_pos.mpr h.2)⟩

theorem cos_A1 {x y : ℝ} (hD : 0 < D x y) : Real.cos (A1 x y) = cosA1 x y := by
  have h := abs_lt.mp (abs_cosA1_lt_one hD)
  unfold A1
  rw [Real.cos_neg, Real.cos_arccos h.1.le h.2.le]

theorem sin_A1 {x y : ℝ} (hD : 0 < D x y) : Real.sin (A1 x y) = sinA1 x y := by
  unfold A1 sinA1
  rw [Real.sin_neg, Real.sin_arccos, one_sub_cosA1_sq hD, Real.sqrt_div hD.le, neg_div]

/-- Algebraic core of Lemma 3.2: for `D(x,y) > 0` and `σ = ±1`,
`a_+ + a_- e^{-i σ B₁} = 2^{-1/2} e^{i σ A₁}`. -/
private lemma incidence_branch_algebra {x y σ : ℝ} (hD : 0 < D x y) (hσ : σ = 1 ∨ σ = -1) :
    ((Real.sqrt ((1 + x) * (1 + y)) / 2 : ℝ) : ℂ) +
      ((Real.sqrt ((1 - x) * (1 - y)) / 2 : ℝ) : ℂ) *
        Complex.exp (-(((σ * B1 x y : ℝ) : ℂ) * I)) =
      ((Real.sqrt 2 : ℂ)⁻¹) * Complex.exp (((σ * A1 x y : ℝ) : ℂ) * I) := by
  obtain ⟨hx1, hy1, hx2, hy2⟩ := D_pos_imp_one_add_pos hD
  have hp : 0 < (1 + x) * (1 + y) := mul_pos hx1 hy1
  have hm : 0 < (1 - x) * (1 - y) := mul_pos hx2 hy2
  have hprod_eq : (1 - x ^ 2) * (1 - y ^ 2) = ((1 - x) * (1 - y)) * ((1 + x) * (1 + y)) := by
    ring
  have hsqrt_prod :
      Real.sqrt ((1 - x ^ 2) * (1 - y ^ 2)) =
        Real.sqrt ((1 - x) * (1 - y)) * Real.sqrt ((1 + x) * (1 + y)) := by
    rw [hprod_eq, Real.sqrt_mul hm.le]
  have hsqrt2_prod :
      Real.sqrt (2 * (1 + x) * (1 + y)) =
        Real.sqrt 2 * Real.sqrt ((1 + x) * (1 + y)) := by
    rw [show 2 * (1 + x) * (1 + y) = 2 * ((1 + x) * (1 + y)) by ring, Real.sqrt_mul (by norm_num)]
  have hcosB_σ : Real.cos (σ * B1 x y) = cosB1 x y := by
    rcases hσ with rfl | rfl <;> simp [cos_B1 hD]
  have hsinB_σ : Real.sin (σ * B1 x y) =
      σ * (Real.sqrt (D x y) / Real.sqrt ((1 - x ^ 2) * (1 - y ^ 2))) := by
    rcases hσ with rfl | rfl <;> simp [sin_B1 hD]
  have hcosA_σ : Real.cos (σ * A1 x y) = cosA1 x y := by
    rcases hσ with rfl | rfl <;> simp [cos_A1 hD]
  have hsinA_σ : Real.sin (σ * A1 x y) = σ * sinA1 x y := by
    rcases hσ with rfl | rfl <;> simp [sin_A1 hD]
  have hre :
      Real.sqrt ((1 + x) * (1 + y)) / 2 +
        (Real.sqrt ((1 - x) * (1 - y)) / 2) * Real.cos (σ * B1 x y) =
      (Real.sqrt 2)⁻¹ * Real.cos (σ * A1 x y) := by
    rw [hcosB_σ, hcosA_σ, cosB1, cosA1, hsqrt_prod, hsqrt2_prod]
    have hsp : Real.sqrt ((1 + x) * (1 + y)) ≠ 0 := (Real.sqrt_pos.mpr hp).ne'
    have hsm : Real.sqrt ((1 - x) * (1 - y)) ≠ 0 := (Real.sqrt_pos.mpr hm).ne'
    have hs2 : Real.sqrt 2 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
    have hsqp : Real.sqrt ((1 + x) * (1 + y)) ^ 2 = (1 + x) * (1 + y) := Real.sq_sqrt hp.le
    have hsq2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
    field_simp [hsp, hsm, hs2]
    nlinarith [hsqp, hsq2]
  have him :
      -((Real.sqrt ((1 - x) * (1 - y)) / 2) * Real.sin (σ * B1 x y)) =
      (Real.sqrt 2)⁻¹ * Real.sin (σ * A1 x y) := by
    rw [hsinB_σ, hsinA_σ, sinA1, hsqrt_prod, hsqrt2_prod]
    have hsp : Real.sqrt ((1 + x) * (1 + y)) ≠ 0 := (Real.sqrt_pos.mpr hp).ne'
    have hsm : Real.sqrt ((1 - x) * (1 - y)) ≠ 0 := (Real.sqrt_pos.mpr hm).ne'
    have hs2 : Real.sqrt 2 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
    have hsq2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
    field_simp [hsp, hsm, hs2]
    rw [hsq2]
    ring
  have hinv_cast : ((Real.sqrt 2 : ℂ)⁻¹) = (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) := by
    simp
  rw [hinv_cast]
  apply Complex.ext
  · simp only [Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
      zero_mul, sub_zero, exp_neg_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_re]
    exact hre
  · simp only [Complex.add_im, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
      zero_mul, zero_add, add_zero, exp_neg_ofReal_mul_I_im, Complex.exp_ofReal_mul_I_im, mul_neg]
    exact him

/-- Exact formula for `⟨torusCoord y t u, torusCoord x (t + A) (u + B)⟩` in terms of `a_±`. -/
lemma hermInner_torusCoord {x y : ℝ} (hD : 0 < D x y) (t u A B : ℝ) :
    hermInner (torusCoord y t u) (torusCoord x (t + A) (u + B)) =
      Complex.exp (-((A : ℂ) * I)) *
        (((Real.sqrt ((1 + x) * (1 + y)) / 2 : ℝ) : ℂ) +
          ((Real.sqrt ((1 - x) * (1 - y)) / 2 : ℝ) : ℂ) *
            Complex.exp (-((B : ℂ) * I))) := by
  obtain ⟨hx1, hy1, hx2, hy2⟩ := D_pos_imp_one_add_pos hD
  have h1 : Real.sqrt ((1 + y) / 2) * Real.sqrt ((1 + x) / 2) =
      Real.sqrt ((1 + x) * (1 + y)) / 2 := by
    rw [← Real.sqrt_mul (by linarith),
      show (1 + y) / 2 * ((1 + x) / 2) = ((1 + x) * (1 + y)) / 4 by ring,
      Real.sqrt_div (by positivity), show Real.sqrt 4 = 2 by norm_num]
  have h2 : Real.sqrt ((1 - y) / 2) * Real.sqrt ((1 - x) / 2) =
      Real.sqrt ((1 - x) * (1 - y)) / 2 := by
    rw [← Real.sqrt_mul (by linarith),
      show (1 - y) / 2 * ((1 - x) / 2) = ((1 - x) * (1 - y)) / 4 by ring,
      Real.sqrt_div (by positivity), show Real.sqrt 4 = 2 by norm_num]
  have hexp1 : Complex.exp ((t : ℂ) * I) * Complex.exp (-(((t + A : ℝ) : ℂ) * I)) =
      Complex.exp (-((A : ℂ) * I)) := by
    rw [← Complex.exp_add]; congr 1; push_cast; ring
  have hexp2 : Complex.exp (((t + u : ℝ) : ℂ) * I) *
      Complex.exp (-((((t + A) + (u + B) : ℝ) : ℂ) * I)) =
      Complex.exp (-((A : ℂ) * I)) * Complex.exp (-((B : ℂ) * I)) := by
    rw [← Complex.exp_add, ← Complex.exp_add]; congr 1; push_cast; ring
  unfold hermInner torusCoord
  simp only [star_mul', star_ofReal_eq, star_exp_ofReal_mul_I]
  calc
    (Real.sqrt ((1 + y) / 2) : ℂ) * Complex.exp ((t : ℂ) * I) *
        ((Real.sqrt ((1 + x) / 2) : ℂ) * Complex.exp (-(((t + A : ℝ) : ℂ) * I))) +
      (Real.sqrt ((1 - y) / 2) : ℂ) * Complex.exp (((t + u : ℝ) : ℂ) * I) *
        ((Real.sqrt ((1 - x) / 2) : ℂ) * Complex.exp (-(((t + A + (u + B) : ℝ) : ℂ) * I)))
    _ = ((Real.sqrt ((1 + y) / 2) * Real.sqrt ((1 + x) / 2) : ℝ) : ℂ) *
          (Complex.exp ((t : ℂ) * I) * Complex.exp (-(((t + A : ℝ) : ℂ) * I))) +
        ((Real.sqrt ((1 - y) / 2) * Real.sqrt ((1 - x) / 2) : ℝ) : ℂ) *
          (Complex.exp (((t + u : ℝ) : ℂ) * I) *
            Complex.exp (-((((t + A) + (u + B) : ℝ) : ℂ) * I))) := by push_cast; ring
    _ = ((Real.sqrt ((1 + x) * (1 + y)) / 2 : ℝ) : ℂ) * Complex.exp (-((A : ℂ) * I)) +
        ((Real.sqrt ((1 - x) * (1 - y)) / 2 : ℝ) : ℂ) *
          (Complex.exp (-((A : ℂ) * I)) * Complex.exp (-((B : ℂ) * I))) := by
        rw [h1, h2, hexp1, hexp2]
    _ = Complex.exp (-((A : ℂ) * I)) *
          (((Real.sqrt ((1 + x) * (1 + y)) / 2 : ℝ) : ℂ) +
            ((Real.sqrt ((1 - x) * (1 - y)) / 2 : ℝ) : ℂ) *
              Complex.exp (-((B : ℂ) * I))) := by ring

/-- Lemma 3.2 (`lem:kernel`, forward incidence): both branches `(t, u) ± Γ(x, y)` satisfy
`⟨z, w⟩ = 2^{-1/2}`. -/
theorem incidence_forward {x y σ : ℝ} (hD : 0 < D x y) (hσ : σ = 1 ∨ σ = -1) (t u : ℝ) :
    hermInner (torusCoord y t u) (torusCoord x (t + σ * A1 x y) (u + σ * B1 x y)) =
      (Real.sqrt 2 : ℂ)⁻¹ := by
  rw [hermInner_torusCoord hD, incidence_branch_algebra hD hσ]
  calc
    Complex.exp (-(((σ * A1 x y : ℝ) : ℂ) * I)) *
        (((Real.sqrt 2 : ℂ)⁻¹) * Complex.exp (((σ * A1 x y : ℝ) : ℂ) * I))
    _ = ((Real.sqrt 2 : ℂ)⁻¹) *
          (Complex.exp (-(((σ * A1 x y : ℝ) : ℂ) * I)) *
            Complex.exp (((σ * A1 x y : ℝ) : ℂ) * I)) := by ring
    _ = (Real.sqrt 2 : ℂ)⁻¹ := by rw [exp_neg_mul_exp, mul_one]

/-- Lemma 3.2 (`lem:kernel`, converse): every solution `(A, B)` to the incidence equation
`⟨z, w⟩ = 2^{-1/2}` at height `x` with `D(x, y) > 0` matches one of the two branches `±Γ(x, y)`. -/
theorem incidence_converse {x y : ℝ} (hD : 0 < D x y) (t u A B : ℝ)
    (hinc : hermInner (torusCoord y t u) (torusCoord x (t + A) (u + B)) =
      (Real.sqrt 2 : ℂ)⁻¹) :
    ∃ σ : ℝ, (σ = 1 ∨ σ = -1) ∧
      Real.cos A = Real.cos (σ * A1 x y) ∧ Real.sin A = Real.sin (σ * A1 x y) ∧
      Real.cos B = Real.cos (σ * B1 x y) ∧ Real.sin B = Real.sin (σ * B1 x y) := by
  obtain ⟨hx1, hy1, hx2, hy2⟩ := D_pos_imp_one_add_pos hD
  have hp : 0 < (1 + x) * (1 + y) := mul_pos hx1 hy1
  have hm : 0 < (1 - x) * (1 - y) := mul_pos hx2 hy2
  set ap : ℝ := Real.sqrt ((1 + x) * (1 + y)) / 2
  set am : ℝ := Real.sqrt ((1 - x) * (1 - y)) / 2
  rw [hermInner_torusCoord hD] at hinc
  -- Multiply by e^{iA} to get ap + am * e^{-iB} = 2^{-1/2} e^{iA}
  have heq : (ap : ℂ) + (am : ℂ) * Complex.exp (-((B : ℂ) * I)) =
      ((Real.sqrt 2 : ℂ)⁻¹) * Complex.exp ((A : ℂ) * I) := by
    have hmul := congrArg (fun c : ℂ => Complex.exp ((A : ℂ) * I) * c) hinc
    rw [← mul_assoc, exp_mul_exp_neg, one_mul] at hmul
    rw [mul_comm ((Real.sqrt 2 : ℂ)⁻¹)]
    exact hmul
  -- Take norm squared of both sides to determine cos B
  have hnorm : ‖(ap : ℂ) + (am : ℂ) * Complex.exp (-((B : ℂ) * I))‖ ^ 2 = (1 / 2 : ℝ) := by
    rw [heq, norm_mul, norm_inv, Complex.norm_real,
      Real.norm_of_nonneg (Real.sqrt_nonneg 2), Complex.norm_exp_ofReal_mul_I, mul_one,
      inv_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
    ring
  have hnorm_lhs : ‖(ap : ℂ) + (am : ℂ) * Complex.exp (-((B : ℂ) * I))‖ ^ 2 =
      ap ^ 2 + am ^ 2 + 2 * (ap * am) * Real.cos B := by
    rw [Complex.sq_norm, Complex.normSq_apply]
    simp only [Complex.add_re, Complex.add_im, Complex.ofReal_re, Complex.ofReal_im,
      Complex.mul_re, Complex.mul_im, exp_neg_ofReal_mul_I_re, exp_neg_ofReal_mul_I_im,
      zero_mul, zero_add, add_zero, mul_neg]
    have hsc := Real.sin_sq_add_cos_sq B
    nlinarith [hsc]
  have hap2 : ap ^ 2 = (1 + x) * (1 + y) / 4 := by
    simp only [ap, div_pow, Real.sq_sqrt hp.le]; norm_num
  have ham2 : am ^ 2 = (1 - x) * (1 - y) / 4 := by
    simp only [am, div_pow, Real.sq_sqrt hm.le]; norm_num
  have hapam : ap * am = Real.sqrt ((1 - x ^ 2) * (1 - y ^ 2)) / 4 := by
    simp only [ap, am]
    rw [div_mul_div_comm, ← Real.sqrt_mul hp.le,
      show (1 + x) * (1 + y) * ((1 - x) * (1 - y)) = (1 - x ^ 2) * (1 - y ^ 2) by ring]
    norm_num
  have hcosB : Real.cos B = cosB1 x y := by
    have hprod_pos : 0 < (1 - x ^ 2) * (1 - y ^ 2) :=
      mul_pos (D_pos_imp_one_sub_sq_pos hD).1 (D_pos_imp_one_sub_sq_pos hD).2
    have hsr : Real.sqrt ((1 - x ^ 2) * (1 - y ^ 2)) ≠ 0 := (Real.sqrt_pos.mpr hprod_pos).ne'
    unfold cosB1
    rw [hnorm_lhs, hap2, ham2, hapam] at hnorm
    field_simp [hsr]
    linarith
  have hsinB_sq : Real.sin B ^ 2 = Real.sin (B1 x y) ^ 2 := by
    have h1 := Real.sin_sq_add_cos_sq B
    have h2 := Real.sin_sq_add_cos_sq (B1 x y)
    rw [hcosB] at h1
    rw [cos_B1 hD] at h2
    linarith
  have hsinB_cases : Real.sin B = Real.sin (B1 x y) ∨ Real.sin B = -Real.sin (B1 x y) :=
    sq_eq_sq_iff_eq_or_eq_neg.mp hsinB_sq
  -- Helper: given σ ∈ {1, -1} with cos B = cos(σ B₁) and sin B = sin(σ B₁), deduce cos A, sin A
  have hfinish : ∀ σ : ℝ, (σ = 1 ∨ σ = -1) →
      Real.cos B = Real.cos (σ * B1 x y) → Real.sin B = Real.sin (σ * B1 x y) →
      Real.cos A = Real.cos (σ * A1 x y) ∧ Real.sin A = Real.sin (σ * A1 x y) := by
    intro σ hσ hcB hsB
    have hexpB : Complex.exp (-((B : ℂ) * I)) =
        Complex.exp (-(((σ * B1 x y : ℝ) : ℂ) * I)) := by
      apply Complex.ext
      · rw [exp_neg_ofReal_mul_I_re, exp_neg_ofReal_mul_I_re]; exact hcB
      · rw [exp_neg_ofReal_mul_I_im, exp_neg_ofReal_mul_I_im, hsB]
    have heq' : ((Real.sqrt 2 : ℂ)⁻¹) * Complex.exp ((A : ℂ) * I) =
        ((Real.sqrt 2 : ℂ)⁻¹) * Complex.exp (((σ * A1 x y : ℝ) : ℂ) * I) := by
      rw [← heq, hexpB, incidence_branch_algebra hD hσ]
    have hs2 : ((Real.sqrt 2 : ℂ)⁻¹) ≠ 0 := by
      simp [(Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 2)).ne']
    have hexpA := mul_left_cancel₀ hs2 heq'
    constructor
    · have hre := congrArg Complex.re hexpA
      simpa only [Complex.exp_ofReal_mul_I_re] using hre
    · have him := congrArg Complex.im hexpA
      simpa only [Complex.exp_ofReal_mul_I_im] using him
  rcases hsinB_cases with hpos | hneg
  · have hc : Real.cos B = Real.cos (1 * B1 x y) := by simp [hcosB, cos_B1 hD]
    have hs : Real.sin B = Real.sin (1 * B1 x y) := by simp [hpos]
    obtain ⟨hA1, hA2⟩ := hfinish 1 (Or.inl rfl) hc hs
    exact ⟨1, Or.inl rfl, hA1, hA2, hc, hs⟩
  · have hc : Real.cos B = Real.cos (-1 * B1 x y) := by simp [hcosB, cos_B1 hD]
    have hs : Real.sin B = Real.sin (-1 * B1 x y) := by simp [hneg]
    obtain ⟨hA1, hA2⟩ := hfinish (-1) (Or.inr rfl) hc hs
    exact ⟨-1, Or.inr rfl, hA1, hA2, hc, hs⟩

/-- The first row of `c_{0, α}^* rowMat(z)` equals `incPoint z (2 * α)`. -/
theorem conjCircle_conjTranspose_mul_rowMat_row0 (α : ℝ) (z : ℂ × ℂ) :
    (((conjCircle 0 α)ᴴ * rowMat z) 0 0, ((conjCircle 0 α)ᴴ * rowMat z) 0 1) =
      incPoint z (2 * α) := by
  have hexp : Complex.exp (2 * (α : ℂ) * I) =
      Complex.exp ((α : ℂ) * I) * Complex.exp ((α : ℂ) * I) := by
    rw [← Complex.exp_add]; congr 1; ring
  have h1 : Complex.exp (-((α : ℂ) * I)) * Complex.exp ((α : ℂ) * I) = 1 := exp_neg_mul_exp _
  ext
  · simp [incPoint, zPerp, conjCircle, dMat, uMat, rowMat, Matrix.mul_apply,
      Matrix.conjTranspose_apply, conj_exp_ofReal_mul_I, conj_exp_neg_ofReal_mul_I]
    rw [hexp]
    calc
      Complex.exp (-((α : ℂ) * I)) * (Real.sqrt 2 : ℂ)⁻¹ * Complex.exp ((α : ℂ) * I) * z.1 +
        -(Complex.exp ((α : ℂ) * I) * (Real.sqrt 2 : ℂ)⁻¹ * Complex.exp ((α : ℂ) * I) *
          (starRingEnd ℂ) z.2)
      _ = (Real.sqrt 2 : ℂ)⁻¹ *
            ((Complex.exp (-((α : ℂ) * I)) * Complex.exp ((α : ℂ) * I)) * z.1 +
              -(Complex.exp ((α : ℂ) * I) * Complex.exp ((α : ℂ) * I) * (starRingEnd ℂ) z.2)) := by
          ring
      _ = (Real.sqrt 2 : ℂ)⁻¹ *
            (z.1 + -(Complex.exp ((α : ℂ) * I) * Complex.exp ((α : ℂ) * I) *
              (starRingEnd ℂ) z.2)) := by
          rw [h1, one_mul]
  · simp [incPoint, zPerp, conjCircle, dMat, uMat, rowMat, Matrix.mul_apply,
      Matrix.conjTranspose_apply, conj_exp_ofReal_mul_I, conj_exp_neg_ofReal_mul_I]
    rw [hexp]
    calc
      Complex.exp (-((α : ℂ) * I)) * (Real.sqrt 2 : ℂ)⁻¹ * Complex.exp ((α : ℂ) * I) * z.2 +
        Complex.exp ((α : ℂ) * I) * (Real.sqrt 2 : ℂ)⁻¹ * Complex.exp ((α : ℂ) * I) *
          (starRingEnd ℂ) z.1
      _ = (Real.sqrt 2 : ℂ)⁻¹ *
            ((Complex.exp (-((α : ℂ) * I)) * Complex.exp ((α : ℂ) * I)) * z.2 +
              Complex.exp ((α : ℂ) * I) * Complex.exp ((α : ℂ) * I) * (starRingEnd ℂ) z.1) := by
          ring
      _ = (Real.sqrt 2 : ℂ)⁻¹ *
            (z.2 + Complex.exp ((α : ℂ) * I) * Complex.exp ((α : ℂ) * I) *
              (starRingEnd ℂ) z.1) := by
          rw [h1, one_mul]

/-- Every point on the parametrized incidence circle satisfies `⟨z, w⟩ = 2^{-1/2}`. -/
theorem incPoint_hermInner {z : ℂ × ℂ} (hz : ‖z.1‖ ^ 2 + ‖z.2‖ ^ 2 = 1) (φ : ℝ) :
    hermInner z (incPoint z φ) = (Real.sqrt 2 : ℂ)⁻¹ := by
  have hzc : z.1 * star z.1 + z.2 * star z.2 = 1 := by
    rw [mul_star_eq_normSq_cast, mul_star_eq_normSq_cast]
    exact_mod_cast hz
  unfold hermInner incPoint zPerp
  simp only [star_mul, star_add, star_neg, star_star, star_inv₀, star_ofReal_eq]
  calc
    z.1 * ((star z.1 + -z.2 * star (Complex.exp ((φ : ℂ) * I))) * (Real.sqrt 2 : ℂ)⁻¹) +
      z.2 * ((star z.2 + z.1 * star (Complex.exp ((φ : ℂ) * I))) * (Real.sqrt 2 : ℂ)⁻¹)
    _ = (Real.sqrt 2 : ℂ)⁻¹ * (z.1 * star z.1 + z.2 * star z.2) := by ring
    _ = (Real.sqrt 2 : ℂ)⁻¹ := by rw [hzc, mul_one]

/-- Height of `incPoint (torusCoord y t u) φ`: `x(φ) = -√(1 - y²) cos(φ - (2t + u))`. -/
theorem incPoint_height {y : ℝ} (hy : y ∈ Icc (-1 : ℝ) 1) (t u φ : ℝ) :
    height (incPoint (torusCoord y t u) φ) =
      -Real.sqrt (1 - y ^ 2) * Real.cos (φ - (2 * t + u)) := by
  have hy1 : 0 ≤ (1 + y) / 2 := by linarith [hy.1]
  have hy2 : 0 ≤ (1 - y) / 2 := by linarith [hy.2]
  have hprod : Real.sqrt ((1 + y) / 2) * Real.sqrt ((1 - y) / 2) = Real.sqrt (1 - y ^ 2) / 2 := by
    rw [← Real.sqrt_mul hy1,
      show (1 + y) / 2 * ((1 - y) / 2) = (1 - y ^ 2) / 4 by ring,
      Real.sqrt_div (by nlinarith [hy.1, hy.2]), show Real.sqrt 4 = 2 by norm_num]
  set r1 : ℝ := Real.sqrt ((1 + y) / 2)
  set r2 : ℝ := Real.sqrt ((1 - y) / 2)
  set α : ℝ := φ - (t + u)
  have hw1 : (incPoint (torusCoord y t u) φ).1 =
      ((Real.sqrt 2 : ℂ)⁻¹) *
        ((r1 : ℂ) * Complex.exp ((t : ℂ) * I) - (r2 : ℂ) * Complex.exp ((α : ℂ) * I)) := by
    unfold incPoint zPerp torusCoord
    simp only [star_mul', star_ofReal_eq, star_exp_ofReal_mul_I]
    have hexp : Complex.exp ((φ : ℂ) * I) * Complex.exp (-(((t + u : ℝ) : ℂ) * I)) =
        Complex.exp ((α : ℂ) * I) := by
      rw [← Complex.exp_add]; congr 1; simp only [α]; push_cast; ring
    calc
      ((Real.sqrt 2 : ℂ)⁻¹) *
          ((r1 : ℂ) * Complex.exp ((t : ℂ) * I) +
            Complex.exp ((φ : ℂ) * I) *
              -((r2 : ℂ) * Complex.exp (-(((t + u : ℝ) : ℂ) * I))))
      _ = ((Real.sqrt 2 : ℂ)⁻¹) *
            ((r1 : ℂ) * Complex.exp ((t : ℂ) * I) -
              (r2 : ℂ) * (Complex.exp ((φ : ℂ) * I) * Complex.exp (-(((t + u : ℝ) : ℂ) * I)))) := by
          ring
      _ = ((Real.sqrt 2 : ℂ)⁻¹) *
            ((r1 : ℂ) * Complex.exp ((t : ℂ) * I) - (r2 : ℂ) * Complex.exp ((α : ℂ) * I)) := by
          rw [hexp]
  have hnorm_sq :
      ‖(r1 : ℂ) * Complex.exp ((t : ℂ) * I) - (r2 : ℂ) * Complex.exp ((α : ℂ) * I)‖ ^ 2 =
        r1 ^ 2 + r2 ^ 2 - 2 * r1 * r2 * Real.cos (α - t) := by
    rw [Complex.sq_norm, Complex.normSq_apply]
    simp only [Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im,
      Complex.ofReal_re, Complex.ofReal_im, Complex.exp_ofReal_mul_I_re,
      Complex.exp_ofReal_mul_I_im, zero_mul, sub_zero, add_zero]
    rw [Real.cos_sub α t]
    have h1 := Real.sin_sq_add_cos_sq t
    have h2 := Real.sin_sq_add_cos_sq α
    nlinarith [h1, h2]
  have hdiff : α - t = φ - (2 * t + u) := by simp only [α]; ring
  unfold height
  rw [hw1, norm_mul, norm_inv, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg 2),
    mul_pow, inv_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2), hnorm_sq, hdiff]
  have hr1 : r1 ^ 2 = (1 + y) / 2 := Real.sq_sqrt hy1
  have hr2 : r2 ^ 2 = (1 - y) / 2 := Real.sq_sqrt hy2
  rw [hr1, hr2, show 2 * r1 * r2 = 2 * (r1 * r2) by ring, hprod]
  ring

/-- Derivative of the incidence-circle height function `x(φ) = -√(1 - y²) cos(φ - φ₀)`. -/
theorem hasDerivAt_incHeight {y : ℝ} (hy : y ∈ Icc (-1 : ℝ) 1) (t u φ : ℝ) :
    HasDerivAt (fun ψ => height (incPoint (torusCoord y t u) ψ))
      (Real.sqrt (1 - y ^ 2) * Real.sin (φ - (2 * t + u))) φ := by
  have heq : (fun ψ => height (incPoint (torusCoord y t u) ψ)) =
      (fun ψ => -Real.sqrt (1 - y ^ 2) * Real.cos (ψ - (2 * t + u))) := by
    funext ψ; exact incPoint_height hy t u ψ
  rw [heq]
  have h1 : HasDerivAt (fun ψ => ψ - (2 * t + u)) 1 φ := (hasDerivAt_id φ).sub_const _
  have h2 : HasDerivAt (fun ψ => Real.cos (ψ - (2 * t + u)))
      (-Real.sin (φ - (2 * t + u)) * 1) φ := h1.cos
  have h3 := h2.const_mul (-Real.sqrt (1 - y ^ 2))
  convert h3 using 1
  ring

/-- Lemma 3.2 (`lem:kernel`, Jacobian): `|dx/dφ| = √D(x, y)`. -/
theorem abs_deriv_incHeight_eq_sqrt_D {y : ℝ} (hy : y ∈ Icc (-1 : ℝ) 1) (t u φ : ℝ) :
    |deriv (fun ψ => height (incPoint (torusCoord y t u) ψ)) φ| =
      Real.sqrt (D (height (incPoint (torusCoord y t u) φ)) y) := by
  rw [(hasDerivAt_incHeight hy t u φ).deriv, incPoint_height hy t u φ]
  have h1y : 0 ≤ 1 - y ^ 2 := by nlinarith [hy.1, hy.2]
  have hD_eq :
      D (-Real.sqrt (1 - y ^ 2) * Real.cos (φ - (2 * t + u))) y =
        (Real.sqrt (1 - y ^ 2) * Real.sin (φ - (2 * t + u))) ^ 2 := by
    unfold D
    rw [mul_pow, mul_pow, neg_sq, Real.sq_sqrt h1y]
    have hsc := Real.sin_sq_add_cos_sq (φ - (2 * t + u))
    nlinarith [hsc]
  rw [hD_eq, Real.sqrt_sq_eq_abs]

/-! ### 3. Exact partial and mixed derivatives on `I² = [-1/2, 1/2]²` (`lem:mixed`) -/

/-- The localized height interval `I = [-1/2, 1/2]`. -/
def I_set : Set ℝ := Icc (-(1 / 2 : ℝ)) (1 / 2)

/-- The fold slope `κ(x, y) = (x + y - 1) / 2`. -/
def κ (x y : ℝ) : ℝ := (x + y - 1) / 2

theorem D_ge_half {x y : ℝ} (hx : x ∈ I_set) (hy : y ∈ I_set) :
    (1 / 2 : ℝ) ≤ D x y := by
  unfold D
  have hx2 : x ^ 2 ≤ 1 / 4 := by nlinarith [hx.1, hx.2]
  have hy2 : y ^ 2 ≤ 1 / 4 := by nlinarith [hy.1, hy.2]
  linarith

theorem D_le_one (x y : ℝ) : D x y ≤ 1 := by
  unfold D
  nlinarith [sq_nonneg x, sq_nonneg y]

theorem D_pos_of_mem_I {x y : ℝ} (hx : x ∈ I_set) (hy : y ∈ I_set) : 0 < D x y :=
  lt_of_lt_of_le (by norm_num) (D_ge_half hx hy)

/-- Helper: `HasDerivAt` for `x ↦ cosB1 x y` when `D(x, y) > 0`. -/
private lemma hasDerivAt_cosB1_x {x y : ℝ} (hD : 0 < D x y) :
    HasDerivAt (fun x' => cosB1 x' y)
      (-y / ((1 - x ^ 2) * Real.sqrt ((1 - x ^ 2) * (1 - y ^ 2)))) x := by
  obtain ⟨hx, hy⟩ := D_pos_imp_one_sub_sq_pos hD
  have hprod : 0 < (1 - x ^ 2) * (1 - y ^ 2) := mul_pos hx hy
  have hnum : HasDerivAt (fun x' => -(x' * y)) (-y) x := by
    have h : HasDerivAt (fun x' => -(x' * y)) (-(1 * y)) x := ((hasDerivAt_id x).mul_const y).neg
    simpa using h
  have hinner : HasDerivAt (fun x' => (1 - x' ^ 2) * (1 - y ^ 2))
      ((-2 * x) * (1 - y ^ 2)) x := by
    have h1 : HasDerivAt (fun x' => 1 - x' ^ 2) (0 - 2 * x ^ (2 - 1)) x :=
      (hasDerivAt_const x (1 : ℝ)).sub (hasDerivAt_pow 2 x)
    have h2 := h1.mul_const (1 - y ^ 2)
    convert h2 using 1
    ring
  have hden : HasDerivAt (fun x' => Real.sqrt ((1 - x' ^ 2) * (1 - y ^ 2)))
      (((-2 * x) * (1 - y ^ 2)) / (2 * Real.sqrt ((1 - x ^ 2) * (1 - y ^ 2)))) x :=
    hinner.sqrt hprod.ne'
  have hsr : Real.sqrt ((1 - x ^ 2) * (1 - y ^ 2)) ≠ 0 := (Real.sqrt_pos.mpr hprod).ne'
  have hq : HasDerivAt (fun x' => -(x' * y) / Real.sqrt ((1 - x' ^ 2) * (1 - y ^ 2))) _ x :=
    hnum.div hden hsr
  unfold cosB1
  convert hq using 1
  field_simp [hsr, hx.ne', hy.ne']
  rw [Real.sq_sqrt (by positivity)]
  ring

/-- Lemma 3.3 (`lem:mixed`): exact `x`-derivative `∂_x B₁ = y / ((1 - x²) √D)`. -/
theorem hasDerivAt_B1_x {x y : ℝ} (hD : 0 < D x y) :
    HasDerivAt (fun x' => B1 x' y) (y / ((1 - x ^ 2) * Real.sqrt (D x y))) x := by
  obtain ⟨hx, hy⟩ := D_pos_imp_one_sub_sq_pos hD
  have hprod : 0 < (1 - x ^ 2) * (1 - y ^ 2) := mul_pos hx hy
  have hlt := abs_lt.mp (abs_cosB1_lt_one hD)
  have harc : HasDerivAt Real.arccos (-(1 / Real.sqrt (1 - (cosB1 x y) ^ 2))) (cosB1 x y) :=
    Real.hasDerivAt_arccos (by linarith) (by linarith)
  have hcomp : HasDerivAt (Real.arccos ∘ fun x' => cosB1 x' y)
      (-(1 / Real.sqrt (1 - (cosB1 x y) ^ 2)) *
        (-y / ((1 - x ^ 2) * Real.sqrt ((1 - x ^ 2) * (1 - y ^ 2))))) x :=
    harc.comp x (hasDerivAt_cosB1_x hD)
  change HasDerivAt (fun x' => B1 x' y) _ x at hcomp
  convert hcomp using 1
  rw [one_sub_cosB1_sq hD, Real.sqrt_div hD.le]
  have hsrD : Real.sqrt (D x y) ≠ 0 := (Real.sqrt_pos.mpr hD).ne'
  have hsrP : Real.sqrt ((1 - x ^ 2) * (1 - y ^ 2)) ≠ 0 := (Real.sqrt_pos.mpr hprod).ne'
  field_simp [hsrD, hsrP, hx.ne']

theorem deriv_B1_x {x y : ℝ} (hD : 0 < D x y) :
    deriv (fun x' => B1 x' y) x = y / ((1 - x ^ 2) * Real.sqrt (D x y)) :=
  (hasDerivAt_B1_x hD).deriv

/-- Helper: `HasDerivAt` for `x ↦ cosA1 x y` when `D(x, y) > 0`. -/
private lemma hasDerivAt_cosA1_x {x y : ℝ} (hD : 0 < D x y) :
    HasDerivAt (fun x' => cosA1 x' y)
      ((1 + x - y) / (2 * (1 + x) * Real.sqrt (2 * (1 + x) * (1 + y)))) x := by
  obtain ⟨hx, hy, _, _⟩ := D_pos_imp_one_add_pos hD
  have hden_pos : 0 < 2 * (1 + x) * (1 + y) := by positivity
  have hnum : HasDerivAt (fun x' => 1 + x' + y) 1 x := by
    have h : HasDerivAt (fun x' => 1 + x' + y) (0 + 1 + 0) x :=
      ((hasDerivAt_const x (1 : ℝ)).add (hasDerivAt_id x)).add (hasDerivAt_const x y)
    simpa using h
  have hinner : HasDerivAt (fun x' => 2 * (1 + x') * (1 + y)) (2 * (1 + y)) x := by
    have h1 : HasDerivAt (fun x' => 1 + x') 1 x := by
      have h : HasDerivAt (fun x' => 1 + x') (0 + 1) x :=
        (hasDerivAt_const x (1 : ℝ)).add (hasDerivAt_id x)
      simpa using h
    have h2 : HasDerivAt (fun x' => 2 * (1 + x') * (1 + y)) (2 * 1 * (1 + y)) x :=
      (h1.const_mul 2).mul_const (1 + y)
    simpa using h2
  have hden : HasDerivAt (fun x' => Real.sqrt (2 * (1 + x') * (1 + y)))
      ((2 * (1 + y)) / (2 * Real.sqrt (2 * (1 + x) * (1 + y)))) x :=
    hinner.sqrt hden_pos.ne'
  have hsr : Real.sqrt (2 * (1 + x) * (1 + y)) ≠ 0 := (Real.sqrt_pos.mpr hden_pos).ne'
  have hq : HasDerivAt (fun x' => (1 + x' + y) / Real.sqrt (2 * (1 + x') * (1 + y))) _ x :=
    hnum.div hden hsr
  unfold cosA1
  convert hq using 1
  field_simp [hsr, hx.ne', hy.ne']
  rw [Real.sq_sqrt (by positivity)]
  ring

/-- Lemma 3.3 (`lem:mixed`): exact `x`-derivative `∂_x A₁ = (1 + x - y) / (2(1 + x) √D)`. -/
theorem hasDerivAt_A1_x {x y : ℝ} (hD : 0 < D x y) :
    HasDerivAt (fun x' => A1 x' y) ((1 + x - y) / (2 * (1 + x) * Real.sqrt (D x y))) x := by
  obtain ⟨hx, hy, _, _⟩ := D_pos_imp_one_add_pos hD
  have hden_pos : 0 < 2 * (1 + x) * (1 + y) := by positivity
  have hlt := abs_lt.mp (abs_cosA1_lt_one hD)
  have harc : HasDerivAt Real.arccos (-(1 / Real.sqrt (1 - (cosA1 x y) ^ 2))) (cosA1 x y) :=
    Real.hasDerivAt_arccos (by linarith) (by linarith)
  have hcomp : HasDerivAt (Real.arccos ∘ fun x' => cosA1 x' y)
      (-(1 / Real.sqrt (1 - (cosA1 x y) ^ 2)) *
        ((1 + x - y) / (2 * (1 + x) * Real.sqrt (2 * (1 + x) * (1 + y))))) x :=
    harc.comp x (hasDerivAt_cosA1_x hD)
  have hneg : HasDerivAt (fun x' => -Real.arccos (cosA1 x' y)) _ x := hcomp.neg
  unfold A1
  convert hneg using 1
  rw [one_sub_cosA1_sq hD, Real.sqrt_div hD.le]
  have hsrD : Real.sqrt (D x y) ≠ 0 := (Real.sqrt_pos.mpr hD).ne'
  have hsrP : Real.sqrt (2 * (1 + x) * (1 + y)) ≠ 0 := (Real.sqrt_pos.mpr hden_pos).ne'
  field_simp [hsrD, hsrP, hx.ne']

theorem deriv_A1_x {x y : ℝ} (hD : 0 < D x y) :
    deriv (fun x' => A1 x' y) x = (1 + x - y) / (2 * (1 + x) * Real.sqrt (D x y)) :=
  (hasDerivAt_A1_x hD).deriv

/-- Conversion between `D ^ (-3/2)` and `1 / (D * √D)` for `D > 0`. -/
theorem rpow_neg_three_halves_eq {d : ℝ} (hd : 0 < d) :
    d ^ (-(3 / 2 : ℝ)) = 1 / (d * Real.sqrt d) := by
  rw [Real.rpow_neg hd.le, one_div]
  congr 1
  rw [show (3 / 2 : ℝ) = 1 + (1 / 2 : ℝ) by norm_num, Real.rpow_add hd,
    Real.rpow_one, Real.sqrt_eq_rpow]

/-- Lemma 3.3 (`lem:mixed`): exact mixed derivative `∂_y ∂_x B₁ = D^{-3/2}`. -/
theorem hasDerivAt_deriv_B1_xy {x y : ℝ} (hD : 0 < D x y) :
    HasDerivAt (fun y' => deriv (fun x' => B1 x' y') x) ((D x y) ^ (-(3 / 2 : ℝ))) y := by
  obtain ⟨hx, _⟩ := D_pos_imp_one_sub_sq_pos hD
  have hcontD : Continuous (fun y' => D x y') := by unfold D; fun_prop
  have hev : ∀ᶠ y' in nhds y, 0 < D x y' := hcontD.continuousAt.eventually (lt_mem_nhds hD)
  have hcongr : (fun y' => deriv (fun x' => B1 x' y') x) =ᶠ[nhds y]
      (fun y' => y' / ((1 - x ^ 2) * Real.sqrt (D x y'))) :=
    hev.mono (fun y' hy' => deriv_B1_x hy')
  rw [hcongr.hasDerivAt_iff]
  have hD_deriv : HasDerivAt (fun y' => D x y') (-2 * y) y := by
    unfold D
    have h : HasDerivAt (fun y' => 1 - x ^ 2 - y' ^ 2) (0 - 2 * y ^ (2 - 1)) y :=
      (hasDerivAt_const y (1 - x ^ 2)).sub (hasDerivAt_pow 2 y)
    convert h using 1
    ring
  have hsr_deriv : HasDerivAt (fun y' => Real.sqrt (D x y'))
      ((-2 * y) / (2 * Real.sqrt (D x y))) y :=
    hD_deriv.sqrt hD.ne'
  have hden_deriv : HasDerivAt (fun y' => (1 - x ^ 2) * Real.sqrt (D x y'))
      ((1 - x ^ 2) * ((-2 * y) / (2 * Real.sqrt (D x y)))) y :=
    hsr_deriv.const_mul (1 - x ^ 2)
  have hsrD : Real.sqrt (D x y) ≠ 0 := (Real.sqrt_pos.mpr hD).ne'
  have hq : HasDerivAt (fun y' => y' / ((1 - x ^ 2) * Real.sqrt (D x y'))) _ y :=
    (hasDerivAt_id y).div hden_deriv (mul_ne_zero hx.ne' hsrD)
  convert hq using 1
  dsimp only [id_eq]
  rw [rpow_neg_three_halves_eq hD]
  have hsq : Real.sqrt (D x y) ^ 2 = D x y := Real.sq_sqrt hD.le
  field_simp [hx.ne', hsrD, hD.ne']
  rw [hsq]
  unfold D
  ring

theorem deriv_deriv_B1_xy {x y : ℝ} (hD : 0 < D x y) :
    deriv (fun y' => deriv (fun x' => B1 x' y') x) y = (D x y) ^ (-(3 / 2 : ℝ)) :=
  (hasDerivAt_deriv_B1_xy hD).deriv

/-- Lemma 3.3 (`lem:mixed`): exact mixed derivative `∂_y ∂_x A₁ = κ(x, y) D^{-3/2}`. -/
theorem hasDerivAt_deriv_A1_xy {x y : ℝ} (hD : 0 < D x y) :
    HasDerivAt (fun y' => deriv (fun x' => A1 x' y') x)
      (κ x y * (D x y) ^ (-(3 / 2 : ℝ))) y := by
  obtain ⟨hx, _, _, _⟩ := D_pos_imp_one_add_pos hD
  have hcontD : Continuous (fun y' => D x y') := by unfold D; fun_prop
  have hev : ∀ᶠ y' in nhds y, 0 < D x y' := hcontD.continuousAt.eventually (lt_mem_nhds hD)
  have hcongr : (fun y' => deriv (fun x' => A1 x' y') x) =ᶠ[nhds y]
      (fun y' => (1 + x - y') / (2 * (1 + x) * Real.sqrt (D x y'))) :=
    hev.mono (fun y' hy' => deriv_A1_x hy')
  rw [hcongr.hasDerivAt_iff]
  have hnum : HasDerivAt (fun y' => 1 + x - y') (-1) y := by
    have h : HasDerivAt (fun y' => 1 + x - y') (0 - 1) y :=
      (hasDerivAt_const y (1 + x)).sub (hasDerivAt_id y)
    simpa using h
  have hD_deriv : HasDerivAt (fun y' => D x y') (-2 * y) y := by
    unfold D
    have h : HasDerivAt (fun y' => 1 - x ^ 2 - y' ^ 2) (0 - 2 * y ^ (2 - 1)) y :=
      (hasDerivAt_const y (1 - x ^ 2)).sub (hasDerivAt_pow 2 y)
    convert h using 1
    ring
  have hsr_deriv : HasDerivAt (fun y' => Real.sqrt (D x y'))
      ((-2 * y) / (2 * Real.sqrt (D x y))) y :=
    hD_deriv.sqrt hD.ne'
  have hden_deriv : HasDerivAt (fun y' => 2 * (1 + x) * Real.sqrt (D x y'))
      ((2 * (1 + x)) * ((-2 * y) / (2 * Real.sqrt (D x y)))) y :=
    hsr_deriv.const_mul (2 * (1 + x))
  have hsrD : Real.sqrt (D x y) ≠ 0 := (Real.sqrt_pos.mpr hD).ne'
  have h2x : 2 * (1 + x) ≠ 0 := by linarith
  have hq : HasDerivAt (fun y' => (1 + x - y') / (2 * (1 + x) * Real.sqrt (D x y'))) _ y :=
    hnum.div hden_deriv (mul_ne_zero h2x hsrD)
  convert hq using 1
  rw [rpow_neg_three_halves_eq hD]
  have hsq : Real.sqrt (D x y) ^ 2 = D x y := Real.sq_sqrt hD.le
  unfold κ
  field_simp [h2x, hsrD, hD.ne', hx.ne']
  rw [hsq]
  unfold D
  ring

theorem deriv_deriv_A1_xy {x y : ℝ} (hD : 0 < D x y) :
    deriv (fun y' => deriv (fun x' => A1 x' y') x) y = κ x y * (D x y) ^ (-(3 / 2 : ℝ)) :=
  (hasDerivAt_deriv_A1_xy hD).deriv

/-- Bounds `1 ≤ D^{-3/2} ≤ 2^{3/2}` on `I² = [-1/2, 1/2]²`. -/
theorem D_rpow_neg_three_halves_bounds {x y : ℝ} (hx : x ∈ I_set) (hy : y ∈ I_set) :
    1 ≤ (D x y) ^ (-(3 / 2 : ℝ)) ∧ (D x y) ^ (-(3 / 2 : ℝ)) ≤ (2 : ℝ) ^ (3 / 2 : ℝ) := by
  have hhalf : (1 / 2 : ℝ) ≤ D x y := D_ge_half hx hy
  have hone : D x y ≤ 1 := D_le_one x y
  have hpos : 0 < D x y := lt_of_lt_of_le (by norm_num) hhalf
  constructor
  · calc
      (1 : ℝ) = (1 : ℝ) ^ (-(3 / 2 : ℝ)) := by simp
      _ ≤ (D x y) ^ (-(3 / 2 : ℝ)) :=
          Real.rpow_le_rpow_of_nonpos hpos hone (by norm_num)
  · calc
      (D x y) ^ (-(3 / 2 : ℝ)) ≤ (1 / 2 : ℝ) ^ (-(3 / 2 : ℝ)) :=
        Real.rpow_le_rpow_of_nonpos (by norm_num) hhalf (by norm_num)
      _ = (2 : ℝ) ^ (3 / 2 : ℝ) := by
        rw [one_div, Real.inv_rpow (by norm_num : (0 : ℝ) ≤ 2), Real.rpow_neg (by norm_num),
          inv_inv]

/-- Bound `|κ(x, y)| ≤ 1` on `I² = [-1/2, 1/2]²`. -/
theorem abs_kappa_le_one {x y : ℝ} (hx : x ∈ I_set) (hy : y ∈ I_set) :
    |κ x y| ≤ 1 := by
  unfold κ
  rw [abs_le]
  constructor <;> linarith [hx.1, hx.2, hy.1, hy.2]

/-- Exact Lipschitz identity for `κ`: `|κ(x, y) - κ(x', y')| ≤ (|x - x'| + |y - y'|) / 2`. -/
theorem kappa_lipschitz (x y x' y' : ℝ) :
    |κ x y - κ x' y'| ≤ (|x - x'| + |y - y'|) / 2 := by
  unfold κ
  have h : (x + y - 1) / 2 - (x' + y' - 1) / 2 = ((x - x') + (y - y')) / 2 := by ring
  rw [h, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
  exact div_le_div_of_nonneg_right (abs_add_le _ _) (by norm_num)

/-- Exact linearity of `κ` in `y` used in the fold lemma (`lem:fold`). -/
theorem kappa_shift_y (x w : ℝ) :
    κ x (-(1 / 2 : ℝ) + w) = κ x (-(1 / 2 : ℝ)) + w / 2 := by
  unfold κ; ring

/-! ### 4. Exact bilinear approximation `Γ̃_{ij}` and `O(ℓ³)` freezing error on `I²` -/

/-- Bilinear approximation `Ã₁_{ij}(x, y)` from Section 4.2 (`lem:freeze`). -/
def A1Til (x_i y_j x y : ℝ) : ℝ :=
  A1 x y_j - A1 x_i y_j + A1 x_i y +
    (κ x_i y_j * (D x_i y_j) ^ (-(3 / 2 : ℝ))) * (x - x_i) * (y - y_j)

/-- Bilinear approximation `B̃₁_{ij}(x, y)` from Section 4.2 (`lem:freeze`). -/
def B1Til (x_i y_j x y : ℝ) : ℝ :=
  B1 x y_j - B1 x_i y_j + B1 x_i y +
    (D x_i y_j) ^ (-(3 / 2 : ℝ)) * (x - x_i) * (y - y_j)

/-- Bilinear approximation `Γ̃_{ij}(x, y) = (Ã₁_{ij}(x, y), B̃₁_{ij}(x, y))`. -/
def GammaTil (x_i y_j x y : ℝ) : ℝ × ℝ :=
  (A1Til x_i y_j x y, B1Til x_i y_j x y)

private lemma two_rpow_three_halves_lt_three : (2 : ℝ) ^ (3 / 2 : ℝ) < 3 := by
  have h : (2 : ℝ) ^ (3 / 2 : ℝ) = 2 * Real.sqrt 2 := by
    rw [show (3 / 2 : ℝ) = 1 + (1 / 2 : ℝ) by norm_num, Real.rpow_add (by norm_num),
      Real.rpow_one, Real.sqrt_eq_rpow]
  rw [h]
  have hs : Real.sqrt 2 < 3 / 2 := by
    rw [Real.sqrt_lt' (by norm_num)]; norm_num
  linarith

private lemma two_rpow_five_halves_lt_six : (2 : ℝ) ^ (5 / 2 : ℝ) < 6 := by
  have h : (2 : ℝ) ^ (5 / 2 : ℝ) = 4 * Real.sqrt 2 := by
    rw [show (5 / 2 : ℝ) = 2 + (1 / 2 : ℝ) by norm_num, Real.rpow_add (by norm_num),
      Real.rpow_two, Real.sqrt_eq_rpow]
    norm_num
  rw [h]
  have hs : Real.sqrt 2 < 3 / 2 := by
    rw [Real.sqrt_lt' (by norm_num)]; norm_num
  linarith

/-- One-variable Lipschitz bound for `d ↦ d^{-3/2}` on `[1/2, 1]`. -/
private lemma abs_rpow_neg_three_halves_sub_le {d₁ d₂ : ℝ}
    (h₁ : d₁ ∈ Icc (1 / 2 : ℝ) 1) (h₂ : d₂ ∈ Icc (1 / 2 : ℝ) 1) :
    |d₁ ^ (-(3 / 2 : ℝ)) - d₂ ^ (-(3 / 2 : ℝ))| ≤ 9 * |d₁ - d₂| := by
  have hdiff : ∀ d ∈ Icc (1 / 2 : ℝ) 1,
      HasDerivAt (fun t : ℝ => t ^ (-(3 / 2 : ℝ)))
        (-(3 / 2 : ℝ) * d ^ (-(5 / 2 : ℝ))) d := by
    intro d hd
    have h := Real.hasDerivAt_rpow_const (p := -(3 / 2 : ℝ)) (Or.inl (by linarith [hd.1] : d ≠ 0))
    convert h using 1
    ring_nf
  have hbound : ∀ d ∈ Icc (1 / 2 : ℝ) 1, ‖-(3 / 2 : ℝ) * d ^ (-(5 / 2 : ℝ))‖ ≤ 9 := by
    intro d hd
    have hdpos : 0 < d := by linarith [hd.1]
    rw [Real.norm_eq_abs, abs_mul, abs_of_neg (by norm_num : -(3 / 2 : ℝ) < 0),
      abs_of_pos (Real.rpow_pos_of_pos hdpos _)]
    have hle : d ^ (-(5 / 2 : ℝ)) ≤ (2 : ℝ) ^ (5 / 2 : ℝ) := by
      calc
        d ^ (-(5 / 2 : ℝ)) ≤ (1 / 2 : ℝ) ^ (-(5 / 2 : ℝ)) :=
          Real.rpow_le_rpow_of_nonpos (by norm_num) hd.1 (by norm_num)
        _ = (2 : ℝ) ^ (5 / 2 : ℝ) := by
          rw [one_div, Real.inv_rpow (by norm_num : (0 : ℝ) ≤ 2),
            Real.rpow_neg (by norm_num), inv_inv]
    linarith [two_rpow_five_halves_lt_six]
  have hlip := (convex_Icc (1 / 2 : ℝ) 1).norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun d hd => (hdiff d hd).hasDerivWithinAt) hbound h₂ h₁
  simpa [Real.norm_eq_abs] using hlip

/-- Lipschitz bound for `D(x, y)^{-3/2}` on `I²`. -/
theorem abs_D_rpow_sub_le {x y x' y' : ℝ}
    (hx : x ∈ I_set) (hy : y ∈ I_set) (hx' : x' ∈ I_set) (hy' : y' ∈ I_set) :
    |(D x y) ^ (-(3 / 2 : ℝ)) - (D x' y') ^ (-(3 / 2 : ℝ))| ≤
      9 * (|x - x'| + |y - y'|) := by
  have h1 := abs_rpow_neg_three_halves_sub_le
    ⟨D_ge_half hx hy, D_le_one x y⟩ ⟨D_ge_half hx' hy', D_le_one x' y'⟩
  have hDdiff : |D x y - D x' y'| ≤ |x - x'| + |y - y'| := by
    unfold D
    have heq : (1 - x ^ 2 - y ^ 2) - (1 - x' ^ 2 - y' ^ 2) =
        -((x + x') * (x - x')) + -((y + y') * (y - y')) := by ring
    rw [heq]
    have hxx : |x + x'| ≤ 1 := by
      rw [abs_le]; constructor <;> linarith [hx.1, hx.2, hx'.1, hx'.2]
    have hyy : |y + y'| ≤ 1 := by
      rw [abs_le]; constructor <;> linarith [hy.1, hy.2, hy'.1, hy'.2]
    calc
      |-((x + x') * (x - x')) + -((y + y') * (y - y'))|
      _ ≤ |-((x + x') * (x - x'))| + |-((y + y') * (y - y'))| := abs_add_le _ _
      _ = |x + x'| * |x - x'| + |y + y'| * |y - y'| := by simp [abs_mul]
      _ ≤ 1 * |x - x'| + 1 * |y - y'| := by gcongr
      _ = |x - x'| + |y - y'| := by ring
  linarith

/-- Lipschitz bound for `κ(x, y) D(x, y)^{-3/2}` on `I²`. -/
theorem abs_kappa_D_rpow_sub_le {x y x' y' : ℝ}
    (hx : x ∈ I_set) (hy : y ∈ I_set) (hx' : x' ∈ I_set) (hy' : y' ∈ I_set) :
    |κ x y * (D x y) ^ (-(3 / 2 : ℝ)) - κ x' y' * (D x' y') ^ (-(3 / 2 : ℝ))| ≤
      11 * (|x - x'| + |y - y'|) := by
  have hsplit :
      κ x y * (D x y) ^ (-(3 / 2 : ℝ)) - κ x' y' * (D x' y') ^ (-(3 / 2 : ℝ)) =
        (κ x y - κ x' y') * (D x y) ^ (-(3 / 2 : ℝ)) +
          κ x' y' * ((D x y) ^ (-(3 / 2 : ℝ)) - (D x' y') ^ (-(3 / 2 : ℝ))) := by ring
  rw [hsplit]
  have hD_le : |(D x y) ^ (-(3 / 2 : ℝ))| ≤ 3 := by
    rw [abs_of_pos (Real.rpow_pos_of_pos (D_pos_of_mem_I hx hy) _)]
    linarith [(D_rpow_neg_three_halves_bounds hx hy).2, two_rpow_three_halves_lt_three]
  have hkap : |κ x' y'| ≤ 1 := abs_kappa_le_one hx' hy'
  have hklip := kappa_lipschitz x y x' y'
  have hDlip := abs_D_rpow_sub_le hx hy hx' hy'
  calc
    |(κ x y - κ x' y') * (D x y) ^ (-(3 / 2 : ℝ)) +
        κ x' y' * ((D x y) ^ (-(3 / 2 : ℝ)) - (D x' y') ^ (-(3 / 2 : ℝ)))|
    _ ≤ |(κ x y - κ x' y') * (D x y) ^ (-(3 / 2 : ℝ))| +
        |κ x' y' * ((D x y) ^ (-(3 / 2 : ℝ)) - (D x' y') ^ (-(3 / 2 : ℝ)))| := abs_add_le _ _
    _ = |κ x y - κ x' y'| * |(D x y) ^ (-(3 / 2 : ℝ))| +
        |κ x' y'| * |(D x y) ^ (-(3 / 2 : ℝ)) - (D x' y') ^ (-(3 / 2 : ℝ))| := by
        simp [abs_mul]
    _ ≤ ((|x - x'| + |y - y'|) / 2) * 3 + 1 * (9 * (|x - x'| + |y - y'|)) := by
        gcongr
    _ ≤ 11 * (|x - x'| + |y - y'|) := by
        linarith [abs_nonneg (x - x'), abs_nonneg (y - y')]

/-- Helper: double-FTC bilinear remainder bound for any `F` with known `∂_x F` and `∂_y ∂_x F`. -/
private lemma bilinear_remainder_ftc
    (F Fx Fxy : ℝ → ℝ → ℝ) (L : ℝ) (hL : 0 ≤ L)
    (hFx : ∀ s ∈ I_set, ∀ t ∈ I_set, HasDerivAt (fun u => F u t) (Fx s t) s)
    (hFxy : ∀ s ∈ I_set, ∀ t ∈ I_set, HasDerivAt (fun v => Fx s v) (Fxy s t) t)
    (hcont_Fx : ∀ t ∈ I_set, ContinuousOn (fun s => Fx s t) I_set)
    (hcont_Fxy : ∀ s ∈ I_set, ContinuousOn (fun t => Fxy s t) I_set)
    (hLip : ∀ s ∈ I_set, ∀ t ∈ I_set, ∀ x_i ∈ I_set, ∀ y_j ∈ I_set,
      |Fxy s t - Fxy x_i y_j| ≤ L * (|s - x_i| + |t - y_j|))
    {x_i y_j x y ℓ : ℝ} (hxi : x_i ∈ I_set) (hyj : y_j ∈ I_set)
    (hx : x ∈ I_set) (hy : y ∈ I_set) (hℓ : 0 ≤ ℓ)
    (hdx : |x - x_i| ≤ ℓ) (hdy : |y - y_j| ≤ ℓ) :
    |(F x y - F x y_j - F x_i y + F x_i y_j) - Fxy x_i y_j * (x - x_i) * (y - y_j)| ≤
      2 * L * ℓ ^ 3 := by
  have huI : uIcc x_i x ⊆ I_set :=
    (convex_Icc (-(1 / 2 : ℝ)) (1 / 2)).ordConnected.uIcc_subset hxi hx
  have hvI : uIcc y_j y ⊆ I_set :=
    (convex_Icc (-(1 / 2 : ℝ)) (1 / 2)).ordConnected.uIcc_subset hyj hy
  have hint_Fx_diff : IntervalIntegrable (fun s => Fx s y - Fx s y_j) MeasureTheory.volume x_i x :=
    (((hcont_Fx y hy).mono huI).sub ((hcont_Fx y_j hyj).mono huI)).intervalIntegrable
  -- Step 1: integrate ∂_x(F(s, y) - F(s, y_j)) over s in x_i..x
  have hftc1 :
      ∫ s in x_i..x, (Fx s y - Fx s y_j) = (F x y - F x y_j) - (F x_i y - F x_i y_j) := by
    apply intervalIntegral.integral_eq_sub_of_hasDerivAt
    · intro s hs
      exact (hFx s (huI hs) y hy).sub (hFx s (huI hs) y_j hyj)
    · exact hint_Fx_diff
  -- Step 2: for each s ∈ uIcc x_i x, bound |Fx s y - Fx s y_j - Fxy x_i y_j * (y - y_j)|
  have hinner_bound : ∀ s ∈ uIcc x_i x,
      |Fx s y - Fx s y_j - Fxy x_i y_j * (y - y_j)| ≤ 2 * L * ℓ * |y - y_j| := by
    intro s hs
    have hsI : s ∈ I_set := huI hs
    have hftc2 : ∫ t in y_j..y, Fxy s t = Fx s y - Fx s y_j := by
      apply intervalIntegral.integral_eq_sub_of_hasDerivAt
      · intro t ht; exact hFxy s hsI t (hvI ht)
      · exact ((hcont_Fxy s hsI).mono hvI).intervalIntegrable
    have hconst : ∫ _t in y_j..y, Fxy x_i y_j = (y - y_j) * Fxy x_i y_j := by
      simp [intervalIntegral.integral_const]
    have hsub_int : ∫ t in y_j..y, (Fxy s t - Fxy x_i y_j) =
        Fx s y - Fx s y_j - Fxy x_i y_j * (y - y_j) := by
      rw [intervalIntegral.integral_sub ((hcont_Fxy s hsI).mono hvI).intervalIntegrable
        intervalIntegrable_const, hftc2, hconst]
      ring
    rw [← hsub_int]
    have hpt : ∀ t ∈ uIoc y_j y, ‖Fxy s t - Fxy x_i y_j‖ ≤ 2 * L * ℓ := by
      intro t ht
      have ht' : t ∈ uIcc y_j y := uIoc_subset_uIcc ht
      have hsi : |s - x_i| ≤ ℓ := by
        have h1 : |s - x_i| ≤ |x - x_i| := by
          rw [Set.mem_uIcc] at hs
          rcases hs with ⟨h1, h2⟩ | ⟨h1, h2⟩
          · rw [abs_of_nonneg (by linarith), abs_of_nonneg (by linarith)]; linarith
          · rw [abs_of_nonpos (by linarith), abs_of_nonpos (by linarith)]; linarith
        linarith
      have hti : |t - y_j| ≤ ℓ := by
        have h1 : |t - y_j| ≤ |y - y_j| := by
          rw [Set.mem_uIcc] at ht'
          rcases ht' with ⟨h1, h2⟩ | ⟨h1, h2⟩
          · rw [abs_of_nonneg (by linarith), abs_of_nonneg (by linarith)]; linarith
          · rw [abs_of_nonpos (by linarith), abs_of_nonpos (by linarith)]; linarith
        linarith
      rw [Real.norm_eq_abs]
      calc
        |Fxy s t - Fxy x_i y_j| ≤ L * (|s - x_i| + |t - y_j|) :=
          hLip s hsI t (hvI ht') x_i hxi y_j hyj
        _ ≤ L * (ℓ + ℓ) := by gcongr
        _ = 2 * L * ℓ := by ring
    simpa [Real.norm_eq_abs] using intervalIntegral.norm_integral_le_of_norm_le_const hpt
  -- Step 3: integrate the difference over s in x_i..x
  have hconst_s : ∫ _s in x_i..x, (Fxy x_i y_j * (y - y_j)) =
      (x - x_i) * (Fxy x_i y_j * (y - y_j)) := by
    rw [intervalIntegral.integral_const, smul_eq_mul]
  have htotal : ∫ s in x_i..x, (Fx s y - Fx s y_j - Fxy x_i y_j * (y - y_j)) =
      (F x y - F x y_j - F x_i y + F x_i y_j) - Fxy x_i y_j * (x - x_i) * (y - y_j) := by
    rw [intervalIntegral.integral_sub hint_Fx_diff intervalIntegrable_const, hftc1, hconst_s]
    ring
  rw [← htotal]
  have hnorm_total := intervalIntegral.norm_integral_le_of_norm_le_const
    (f := fun s => Fx s y - Fx s y_j - Fxy x_i y_j * (y - y_j))
    (C := 2 * L * ℓ * |y - y_j|)
    (fun s hs => by simpa [Real.norm_eq_abs] using hinner_bound s (uIoc_subset_uIcc hs))
  rw [Real.norm_eq_abs] at hnorm_total
  calc
    |∫ s in x_i..x, (Fx s y - Fx s y_j - Fxy x_i y_j * (y - y_j))|
    _ ≤ 2 * L * ℓ * |y - y_j| * |x - x_i| := hnorm_total
    _ ≤ 2 * L * ℓ * ℓ * ℓ := by
        have h1 : 0 ≤ 2 * L * ℓ := by positivity
        have h2 : |y - y_j| * |x - x_i| ≤ ℓ * ℓ :=
          mul_le_mul hdy hdx (abs_nonneg _) hℓ
        nlinarith [h1, h2]
    _ = 2 * L * ℓ ^ 3 := by ring

/-- Exact `O(ℓ³)` bilinear freezing error for `B₁` on `I²` (`lem:freeze`). -/
theorem abs_B1_sub_B1Til_le {x_i y_j x y ℓ : ℝ}
    (hxi : x_i ∈ I_set) (hyj : y_j ∈ I_set) (hx : x ∈ I_set) (hy : y ∈ I_set)
    (hℓ : 0 ≤ ℓ) (hdx : |x - x_i| ≤ ℓ) (hdy : |y - y_j| ≤ ℓ) :
    |B1 x y - B1Til x_i y_j x y| ≤ 18 * ℓ ^ 3 := by
  have heq : B1 x y - B1Til x_i y_j x y =
      (B1 x y - B1 x y_j - B1 x_i y + B1 x_i y_j) -
        (D x_i y_j) ^ (-(3 / 2 : ℝ)) * (x - x_i) * (y - y_j) := by
    unfold B1Til; ring
  rw [heq]
  have h := bilinear_remainder_ftc B1
    (fun s t => t / ((1 - s ^ 2) * Real.sqrt (D s t)))
    (fun s t => (D s t) ^ (-(3 / 2 : ℝ))) 9 (by norm_num)
    (fun s hs t ht => hasDerivAt_B1_x (D_pos_of_mem_I hs ht))
    (fun s hs t ht => by
      have hD := D_pos_of_mem_I hs ht
      have hcontD : Continuous (fun v => D s v) := by unfold D; fun_prop
      have hev : ∀ᶠ v in nhds t, 0 < D s v := hcontD.continuousAt.eventually (lt_mem_nhds hD)
      have hcongr : (fun v => v / ((1 - s ^ 2) * Real.sqrt (D s v))) =ᶠ[nhds t]
          (fun v => deriv (fun u => B1 u v) s) :=
        hev.mono (fun v hv => (deriv_B1_x hv).symm)
      rw [hcongr.hasDerivAt_iff]
      exact hasDerivAt_deriv_B1_xy hD)
    (fun t ht => by
      refine ContinuousOn.div continuousOn_const ?_ ?_
      · exact (continuousOn_const.sub (continuousOn_pow 2)).mul
          (ContinuousOn.sqrt (by unfold D; fun_prop))
      · intro s hs
        have hD := D_pos_of_mem_I hs ht
        exact mul_ne_zero (D_pos_imp_one_sub_sq_pos hD).1.ne' (Real.sqrt_pos.mpr hD).ne')
    (fun s hs => by
      intro t ht
      exact (ContinuousAt.rpow_const (by unfold D; fun_prop)
        (Or.inl (D_pos_of_mem_I hs ht).ne')).continuousWithinAt)
    (fun s hs t ht x0 hx0 y0 hy0 => abs_D_rpow_sub_le hs ht hx0 hy0)
    hxi hyj hx hy hℓ hdx hdy
  linarith

/-- Exact `O(ℓ³)` bilinear freezing error for `A₁` on `I²` (`lem:freeze`). -/
theorem abs_A1_sub_A1Til_le {x_i y_j x y ℓ : ℝ}
    (hxi : x_i ∈ I_set) (hyj : y_j ∈ I_set) (hx : x ∈ I_set) (hy : y ∈ I_set)
    (hℓ : 0 ≤ ℓ) (hdx : |x - x_i| ≤ ℓ) (hdy : |y - y_j| ≤ ℓ) :
    |A1 x y - A1Til x_i y_j x y| ≤ 22 * ℓ ^ 3 := by
  have heq : A1 x y - A1Til x_i y_j x y =
      (A1 x y - A1 x y_j - A1 x_i y + A1 x_i y_j) -
        (κ x_i y_j * (D x_i y_j) ^ (-(3 / 2 : ℝ))) * (x - x_i) * (y - y_j) := by
    unfold A1Til; ring
  rw [heq]
  have h := bilinear_remainder_ftc A1
    (fun s t => (1 + s - t) / (2 * (1 + s) * Real.sqrt (D s t)))
    (fun s t => κ s t * (D s t) ^ (-(3 / 2 : ℝ))) 11 (by norm_num)
    (fun s hs t ht => hasDerivAt_A1_x (D_pos_of_mem_I hs ht))
    (fun s hs t ht => by
      have hD := D_pos_of_mem_I hs ht
      have hcontD : Continuous (fun v => D s v) := by unfold D; fun_prop
      have hev : ∀ᶠ v in nhds t, 0 < D s v := hcontD.continuousAt.eventually (lt_mem_nhds hD)
      have hcongr : (fun v => (1 + s - v) / (2 * (1 + s) * Real.sqrt (D s v))) =ᶠ[nhds t]
          (fun v => deriv (fun u => A1 u v) s) :=
        hev.mono (fun v hv => (deriv_A1_x hv).symm)
      rw [hcongr.hasDerivAt_iff]
      exact hasDerivAt_deriv_A1_xy hD)
    (fun t ht => by
      refine ContinuousOn.div (by fun_prop) ?_ ?_
      · exact (continuousOn_const.mul (continuousOn_const.add continuousOn_id)).mul
          (ContinuousOn.sqrt (by unfold D; fun_prop))
      · intro s hs
        have hD := D_pos_of_mem_I hs ht
        exact mul_ne_zero (mul_ne_zero (by norm_num) (D_pos_imp_one_add_pos hD).1.ne')
          (Real.sqrt_pos.mpr hD).ne')
    (fun s hs => by
      intro t ht
      have h1 : ContinuousAt (fun v => κ s v) t := by unfold κ; fun_prop
      have h2 : ContinuousAt (fun v => (D s v) ^ (-(3 / 2 : ℝ))) t :=
        ContinuousAt.rpow_const (by unfold D; fun_prop) (Or.inl (D_pos_of_mem_I hs ht).ne')
      exact (h1.mul h2).continuousWithinAt)
    (fun s hs t ht x0 hx0 y0 hy0 => abs_kappa_D_rpow_sub_le hs ht hx0 hy0)
    hxi hyj hx hy hℓ hdx hdy
  linarith

/-- Combined `ℓ¹`-norm freezing bound `|A₁ - Ã₁| + |B₁ - B̃₁| ≤ 40 ℓ³` on `I²`. -/
theorem Gamma_sub_GammaTil_l1_le {x_i y_j x y ℓ : ℝ}
    (hxi : x_i ∈ I_set) (hyj : y_j ∈ I_set) (hx : x ∈ I_set) (hy : y ∈ I_set)
    (hℓ : 0 ≤ ℓ) (hdx : |x - x_i| ≤ ℓ) (hdy : |y - y_j| ≤ ℓ) :
    |(Gamma x y).1 - (GammaTil x_i y_j x y).1| +
      |(Gamma x y).2 - (GammaTil x_i y_j x y).2| ≤ 40 * ℓ ^ 3 := by
  have hA := abs_A1_sub_A1Til_le hxi hyj hx hy hℓ hdx hdy
  have hB := abs_B1_sub_B1Til_le hxi hyj hx hy hℓ hdx hdy
  unfold Gamma GammaTil
  linarith

/-- Continuity of `Γ = (A₁, B₁)` on `I²` (needed for Bochner integrability). -/
theorem continuousOn_B1 : ContinuousOn (fun p : ℝ × ℝ => B1 p.1 p.2) (I_set ×ˢ I_set) := by
  unfold B1 cosB1
  refine Real.continuous_arccos.comp_continuousOn ?_
  refine ContinuousOn.div (by fun_prop) ?_ ?_
  · exact ContinuousOn.sqrt (by fun_prop)
  · intro p hp
    have hD := D_pos_of_mem_I hp.1 hp.2
    obtain ⟨hx, hy⟩ := D_pos_imp_one_sub_sq_pos hD
    exact (Real.sqrt_pos.mpr (mul_pos hx hy)).ne'

theorem continuousOn_A1 : ContinuousOn (fun p : ℝ × ℝ => A1 p.1 p.2) (I_set ×ˢ I_set) := by
  unfold A1 cosA1
  refine (Real.continuous_arccos.comp_continuousOn ?_).neg
  refine ContinuousOn.div (by fun_prop) ?_ ?_
  · exact ContinuousOn.sqrt (by fun_prop)
  · intro p hp
    have hD := D_pos_of_mem_I hp.1 hp.2
    obtain ⟨hx, hy, _, _⟩ := D_pos_imp_one_add_pos hD
    exact (Real.sqrt_pos.mpr (by positivity)).ne'

theorem continuousOn_Gamma : ContinuousOn (fun p : ℝ × ℝ => Gamma p.1 p.2) (I_set ×ˢ I_set) :=
  continuousOn_A1.prodMk continuousOn_B1

end BanachT.Geometry
