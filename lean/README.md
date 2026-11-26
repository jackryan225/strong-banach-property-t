# Lean 4 Formalization of Sections 3–5 of *Strong Banach Property (T)*

This directory contains a complete, zero-`sorry`, standard-axioms-only Lean 4 + Mathlib formalization of the core geometric and analytical engine of **Theorem A** and **Corollary 1.1** in `../paper.tex` (Sections 3, 4, and 5).

## Toolchain & Verification

- **Lean toolchain:** `leanprover/lean4:v4.34.1` (`lean-toolchain`)
- **Mathlib:** pinned in `lakefile.toml` / `lake-manifest.json` (`autoImplicit = false`)
- **Axioms used:** ONLY Lean 4's standard axioms `propext`, `Classical.choice`, `Quot.sound` (verified on every exported theorem by `Check/Axioms.lean`)
- **Zero forbidden escapes:** ZERO `sorry`, ZERO `admit`, ZERO `axiom`, ZERO `native_decide`

To fetch prebuilt Mathlib oleans, compile, check axioms, and run the independent kernel checker:

```bash
export PATH="$HOME/.elan/bin:$PATH"
cd lean

lake exe cache get
lake build
lake env lean Check/Axioms.lean
lake env leanchecker BanachT
```

## File Structure

| File | Lines | Paper correspondence |
|---|---:|---|
| `BanachT.lean` | 3 | Root library module importing all three components |
| `BanachT/Geometry.lean` | 1,391 | **Section 3** (all pointwise coordinate, incidence, Jacobian, and exact derivative identities of `lem:coord`, `lem:kernel`, `lem:mixed`; the Haar-measure product formula $\frac{\mathrm{d}y}{2}\otimes\frac{\mathrm{d}t\,\mathrm{d}u}{4\pi^2}$, integral change-of-variables rewriting $S_0$ as $\mathcal{T}_+ + \mathcal{T}_-$, and `lem:local` are packaged in `hred` of `theorem_A`), **Section 5** matrix commutation (`u_θ = d_{θ/2} u_0 d_{θ/2}`), and exact double-FTC `O(ℓ³)` freezing remainder bound (`lem:freeze` geometric input) |
| `BanachT/ScalesAndFold.lean` | 3,030 | **Section 4** (`eq:scales`, `lem:freeze`, `lem:rect`, block Cauchy–Schwarz, `lem:fold`, `prop:pieces` (a) & (b), `thm:A`) |
| `BanachT/Holder.lean` | 699 | **Section 5** (`cor:holder`: circle distance `d_T`, circle-action commutation, dyadic Littlewood–Paley split, Hölder continuity `‖S_θ - S_{θ'}‖ ≤ C d_T(θ, θ')^η`, `theorem_A_implies_holder`, and end-to-end `bourgain_to_holder`) |
| `Check/Axioms.lean` | 102 | `#print axioms` audit across 89 exported theorems |

---

## Theorem Map to `paper.tex`

### 1. `BanachT/Geometry.lean` (Section 3 & Section 5 matrix identities)

- **SU(2) matrices & commutation (`Section 3.1`, `Section 5`)**
  - `dMat`, `uMat`, `conjCircle`, `rowMat`: explicit $2 \times 2$ complex matrices for $d_\alpha$, $u_\theta$, $d_\alpha u_\theta d_{-\alpha}$, and $g \in \mathrm{SU}(2)$.
  - `dMat_zero`, `dMat_mul`, `dMat_comm`, `dMat_mul_conjTranspose`, `dMat_det`, `uMat_mul_conjTranspose`, `uMat_det`, `conjCircle_mul_conjTranspose`, `conjCircle_det`, `rowMat_mul_conjTranspose`, `rowMat_det`: algebraic unitarity and $\det = 1$.
  - `uMat_eq_dMat_mul`: exact factorization $u_\theta = d_{\theta/2} u_0 d_{\theta/2}$.
  - `conjCircle_eq_dMat_mul`: exact conjugacy-circle factorization $d_\alpha u_\theta d_{-\alpha} = d_{\theta/2} (d_\alpha u_0 d_{-\alpha}) d_{\theta/2}$.
- **Torus coordinates & left action (`lem:coord`)**
  - `torusCoord`, `height`, `torusCoord_normSq`, `torusCoord_height`.
  - `left_action_dMat_torusCoord`: left multiplication by $d_{-\theta}$ shifts $t \mapsto t - \theta$ and fixes $(y, u)$.
  - `fourier_mode_shift`: Fourier phase shift $e^{i k (t - \theta)} = e^{-i k \theta} e^{i k t}$.
- **Incidence manifold, branches $A_1, B_1$, and Jacobian (`lem:kernel`)**
  - `D x y = 1 - x² - y²`, `cosB1`, `B1 = Real.arccos (cosB1 x y)`, `cosA1`, `sinA1`, `A1 = -Real.arccos (cosA1 x y)`, `Gamma x y = (A1 x y, B1 x y)`.
  - `B1_mem_Ioo`, `cos_B1`, `sin_B1`, `A1_mem_Ioo`, `cos_A1`, `sin_A1`.
  - `incidence_forward` & `incidence_converse`: exact forward and converse characterization of the incidence equation $\langle z, w \rangle = \tfrac{1}{\sqrt{2}}$ and the two branches $(\sigma A_1, \sigma B_1)$ ($\sigma = \pm 1$).
  - `conjCircle_conjTranspose_mul_rowMat_row0`, `incPoint_hermInner`, `incPoint_height`.
  - `hasDerivAt_incHeight`, `abs_deriv_incHeight_eq_sqrt_D`: exact Jacobian $|\mathrm{d}x / \mathrm{d}\varphi| = \sqrt{D(x, y)}$.
- **Exact partial & mixed derivatives and $I^2 = [-1/2, 1/2]^2$ bounds (`lem:mixed`)**
  - `D_ge_half`: $D(x, y) \ge 1/2$ on $I^2$.
  - `hasDerivAt_B1_x`, `deriv_B1_x`: $\partial_x B_1(x, y) = \dfrac{y}{(1 - x^2)\sqrt{D(x, y)}}$.
  - `hasDerivAt_A1_x`, `deriv_A1_x`: $\partial_x A_1(x, y) = \dfrac{1 + x - y}{2(1 + x)\sqrt{D(x, y)}}$.
  - `hasDerivAt_deriv_B1_xy`, `deriv_deriv_B1_xy`: $\partial_y \partial_x B_1(x, y) = D(x, y)^{-3/2}$.
  - `hasDerivAt_deriv_A1_xy`, `deriv_deriv_A1_xy`: $\partial_y \partial_x A_1(x, y) = \kappa(x, y)\, D(x, y)^{-3/2}$ with $\kappa(x, y) = \dfrac{x + y - 1}{2}$.
  - `D_rpow_neg_three_halves_bounds`: $1 \le D(x, y)^{-3/2} \le 2^{3/2}$ on $I^2$.
  - `abs_kappa_le_one`, `kappa_lipschitz`, `kappa_shift_y`.
- **Exact $O(\ell^3)$ bilinear freezing remainder (`lem:freeze` geometric input)**
  - `abs_B1_sub_B1Til_le` ($\le 18 \ell^3$), `abs_A1_sub_A1Til_le` ($\le 22 \ell^3$), `Gamma_sub_GammaTil_l1_le` ($\le 40 \ell^3$), proved via double Fundamental Theorem of Calculus on `I_set × I_set`.

### 2. `BanachT/ScalesAndFold.lean` (Section 4)

- **Exact scales & exponent (`eq:scales`)**
  - `eta ε = (1 / 8) * min 1 ε`, `eta_pos`, `eta_lt_one`.
  - `scaleJ K = ⌈K^{3/8}⌉₊`, `scaleEll K = 1 / scaleJ K`, `scaleB K = K^{7/8}`.
  - `scale_ell_sq_B` ($\ell^2 B \ge \tfrac{1}{4} K^{1/8}$), `scale_K_ell_cube` ($K \ell^3 \le K^{-1/8}$), `scale_ell_le` ($\ell \le K^{-3/8}$), `scale_K_ell_div_B` ($K \ell / B \le K^{-1/4}$), `scale_K_div_B` ($K / B = K^{1/8}$), plus derived decay inequalities (`decay_from_ell_sq_B`, `decay_from_ell`, `decay_from_K_ell_cube`, `decay_from_K_ell_div_B`, `decay_from_K_div_B`).
- **Geometric sums, $J \times J$ block Cauchy–Schwarz, & Bochner $L^2$ calculus**
  - `tsum_two_rpow_neg`, `finset_sum_away_from_fold` ($\sum_{h < H} (1 + 2^h c)^{-\varepsilon} \le c^{-\varepsilon} / (1 - 2^{-\varepsilon})$), `finset_sum_dyadic_R`.
  - `block_op_norm_bound` & `block_l2_norm_bound`: $J \times J$ block matrix norm $\le J b_*$ via Cauchy–Schwarz.
  - `minkowski_l2_I`: Minkowski's integral inequality on $I \times I$ proved via Fubini (`MeasureTheory.integral_integral_swap`) and Cauchy–Schwarz (`intervalIntegral_mul_le_sqrt`).
  - `integral_eq_tsum_unit_intervals`, `l2Norm_tsum_le` (Weierstrass M-test for `l2Norm` of a $\mathbb{Z}$-indexed series).
- **Freezing, single-rectangle, fold lemma, Proposition 4.1, and Theorem A**
  - `lem_freeze` (`lem:freeze`): exact freezing error $\|(T_\sigma - \widetilde{T}_\sigma) G\|_{L^2(I; X)} \le C_{\text{fr}} (\ell + K \ell^3) \|G\|_{L^2(I; X)}$.
  - `lem_rect` (`lem:rect`): single-rectangle bound $\le M_a C_{\text{dir}}(a_0, b_0) (1 + H)^{-\varepsilon} \ell \|G\|_{L^2(I_i; X)}$ via change of variables to $[0, 1]^2$, unitary translation factorization, and `DirectionalBourgainInput`.
  - `prop_pieces_a_freq_bounds` & `prop_pieces_a` (`prop:pieces` (a)): high $n$-frequency decay $\le C K^{-\eta} \|G\|_{L^2(I; X)}$.
  - `Q_fold_sub_bound` & `lem_fold` (`lem:fold`): $x$-fixed fold estimate via unit-interval partitioning in $s$ and `DirectionalBourgainInput`.
  - `prop_pieces_b_away_freq_bounds` & `prop_pieces_b` (`prop:pieces` (b)): low $n$-frequency decay combining away-from-fold dyadic sum + freezing + fold kernel Lipschitz replacement + Minkowski + `lem_fold`.
  - `theorem_A_T_sigma` (`eq:goal`) & `theorem_A` (`thm:A`): full frequency-decay assembly $\|P_R S_0\| \le C R^{-\eta}$.

### 3. `BanachT/Holder.lean` (Section 5)

- **Circle distance $d_{\mathbb{T}}$**
  - `circleDist`, `circleDist_nonneg`, `circleDist_self`, `circleDist_le_pi`, `circleDist_le_abs_sub_mul_two_pi`, `circleDist_le_abs_sub`, `circleDist_symm`, `circleDist_add_two_pi_mul_int`, `exists_circleDist_rep`.
- **Circle action & exact commutation**
  - `CircleAction.conjugacy_integral_factor`: Bochner-integral lift of $d_\alpha u_\theta d_{-\alpha} = d_{\theta/2} (d_\alpha u_0 d_{-\alpha}) d_{\theta/2}$ to $S_\theta = R_{\theta/2} S_0 R_{\theta/2}$ (assuming multiplicativity of $\lambda$ only on $\mathrm{SU}(2)$ matrices $g g^* = I, \det g = 1$).
  - `CircleAction.S_eq_R_comp_S0` ($S_\theta = R_\theta S_0$), `CircleAction.S_eq_S0_comp_R` ($S_\theta = S_0 R_\theta$), `CircleAction.S_periodic`, `CircleAction.opNorm_S_sub_eq` ($\|S_\theta - S_{\theta'}\| = \|(R_\alpha - \mathrm{Id}) S_0\|$).
- **Dyadic Littlewood–Paley split & Corollary 1.1 (`cor:holder`)**
  - `dyadic_LP_split_tsum`: exact estimate $\sum_{j=0}^\infty \min(1, 2^j |\alpha|)\, 2^{-j\eta} \le \mathrm{constLP}(\eta)\, |\alpha|^\eta$ for all $0 < \eta < 1$ and $\alpha \in \mathbb{R}$, with explicit $\mathrm{constLP}(\eta) = \frac{2^{1-\eta}}{2^{1-\eta}-1} + \frac{1}{1 - 2^{-\eta}}$.
  - `dyadic_LP_split_finset`, `abs_le_pi_rpow_mul_rpow_eta`.
  - `norm_R_sub_id_comp_S0_le`: dense-subspace extension giving $\|(R_\alpha - \mathrm{Id}) S_0\| \le C_{\text{Holder}} |\alpha|^\eta$ for $|\alpha| \le \pi$.
  - `corollary_holder` (`cor:holder`): $\|S_\theta - S_{\theta'}\| \le C_{\text{Holder}}\, d_{\mathbb{T}}(\theta, \theta')^\eta$.
  - `theorem_A_implies_holder`: bridges the conclusion of `theorem_A` ($\forall R \ge 1, \|P_R S_0\| \le C_A R^{-\eta}$ with $\eta = \tfrac{1}{8}\min(1, \varepsilon)$) plus `CircleAction` and `CircleLittlewoodPaley` to Corollary 1.1 with $\eta = \tfrac{1}{8}\min(1, \varepsilon)$.
  - `bourgain_to_holder`: end-to-end composition of `theorem_A` and `theorem_A_implies_holder`, deriving Corollary 1.1 with $\eta = \tfrac{1}{8}\min(1, \varepsilon)$ directly from `DirectionalBourgainInput`, the localization reduction `hred`, `CircleAction`, and `CircleLittlewoodPaley`.

---

## Honest Scope & Trust-Boundary Summary

Every theorem in this project is proved rigorously from Lean 4 + Mathlib with zero `sorry` and zero custom `axiom` declarations. To keep the formalization modular and faithful to the structure of `paper.tex`, certain external/black-box inputs and standard Banach-valued Fourier-multiplier packages from Sections 2–3 and 5 are passed explicitly as Lean `structure` hypotheses rather than re-proved from scratch:

| Component | Status in Lean | Where it lives |
|---|---|---|
| All pointwise $\mathrm{SU}(2)$ matrix algebra, torus coordinate identities, incidence equations, Jacobian, partial & mixed derivatives on $I^2$, bounds on $D^{-3/2}$ and $\kappa$, and $O(\ell^3)$ bilinear remainder (`lem:coord`, `lem:kernel`, `lem:mixed` pointwise core) | **100% concretely proved from scratch** | `BanachT/Geometry.lean` |
| All scale inequalities (`eq:scales`), exponent $\eta = \tfrac{1}{8}\min(1, \varepsilon)$, dyadic geometric sums, $J \times J$ block Cauchy–Schwarz, $L^2$ Bochner Minkowski & Weierstrass M-test, `lem:freeze`, `lem:rect`, `lem:fold`, `prop:pieces` (a) & (b), `theorem_A_T_sigma`, `theorem_A` | **100% proved** (parameterized by explicit structures below) | `BanachT/ScalesAndFold.lean` |
| Circle distance $d_{\mathbb{T}}$, Bochner factorization $S_\theta = R_{\theta/2} S_0 R_{\theta/2}$ (with $\lambda$ multiplicative on $\mathrm{SU}(2)$), commutation $S_\theta = R_\theta S_0 = S_0 R_\theta$, dyadic Littlewood–Paley sum estimate for $0 < \eta < 1$, dense extension, `corollary_holder`, `theorem_A_implies_holder`, `bourgain_to_holder` | **100% proved** (parameterized by `CircleAction` & `CircleLittlewoodPaley`) | `BanachT/Holder.lean` |
| Proposition 2.4 (`prop:dir`: directional Bourgain Fourier estimate on $L^2([0,1] \times \mathbb{T}^2; E)$ for $E \in \mathcal{C}_{p,M}$ of uniformly nontrivial Rademacher type, strictly broader than superreflexive) | **Explicit hypothesis `DirectionalBourgainInput`** (proved in Section 2 of `paper.tex` directly from Bourgain (1982), *Pacific J. Math.* 101, via Yao's (2026) base-$A$ digit method, passed here as an explicit hypothesis structure) | `BanachT/ScalesAndFold.lean` |
| Concrete $L^2(\mathbb{T}^2; E)$ Fourier-multiplier realization of torus translations and Lemma 2.3(ii) Bernstein Lipschitz bound | **Explicit interface `TorusTranslationSpace`** | `BanachT/ScalesAndFold.lean` |
| Finite-frequency multiplier partitions from Lemma 2.3(i) (away-from-fold dyadic partition `Id - Q_{ij} = ∑ D_h`, dyadic $n$-band split `F = F_low + ∑ F_j`), the Haar-measure product formula $\frac{\mathrm{d}y}{2}\otimes\frac{\mathrm{d}t\,\mathrm{d}u}{4\pi^2}$, the integral change-of-variables rewriting $S_0$ as $\mathcal{T}_+ + \mathcal{T}_-$, and Section 3.4 localization `lem:local` | **Explicit hypotheses `AwayFoldDecomp`, `DyadicBandSplit`, and reduction hypothesis `hred` in `theorem_A`** | `BanachT/ScalesAndFold.lean` |
| Smooth circle Littlewood–Paley multipliers $P_{\mathrm{low}}, P_{2^j}, \widetilde{P}_j$ and kernel shift bound $\|(R_\alpha - \mathrm{Id})\widetilde{P}_j\| \le C \min(1, 2^j |\alpha|)$ (Section 5) | **Explicit interface `CircleLittlewoodPaley`** | `BanachT/Holder.lean` |
