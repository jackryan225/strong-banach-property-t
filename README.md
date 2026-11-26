# A conjugacy-circle estimate on SU(2), and strong Banach property (T) for real higher rank groups of type B2 and BC2

Orchestrated by Jack Ryan in collaboration with Claude Opus 5.5, Claude Fable 5.2, GPT-6.2 Astra, GPT-6.2 Sol, and Gemini 4 Neon. Preprint (version of 26 November 2026), not yet peer reviewed; core Sections 3--5 geometric, fold, freezing, and Littlewood--Paley Hoelder engine machine-checked in Lean 4 (`lean/`, 5,225 lines, 89 exported theorems, `leanchecker` verified, zero `sorry`, standard axioms only).

**The claim, exactly.** Every connected simple real Lie group of real rank at least 2 has strong Banach property (T) with respect
to every class of complex Banach spaces of uniformly nontrivial Rademacher type, and so does every lattice in such a group
(Theorem B). Our new part is one estimate on the compact group SU(2) (Theorem A and Corollary 1.1 below). It gives the groups
whose restricted root system has type B2 or BC2, for example Sp_4(R), its universal cover, SO_0(2,n) for n >= 3, and their
lattices such as Sp_4(Z). We also give a short new proof of the latitude estimate on the sphere S^2 (Theorem C; at base point 0
with some exponent, this statement and strong Banach property (T) for SL_3(R) are due to J. Yao).

**What the group theorem rests on.** **Every external input used in this manuscript is a published, refereed result** (full list
in Section 10 of `paper.tex` and in `CITED.md`); **zero unrefereed preprints** are used as inputs, and no unwritten sketch is
left to the reader:
1. Section 2 proves uniform finite Fourier decay, Yao's base-A digit-expansion bounds, and the directional bilinear-shift bound
   (Proposition 2.10) completely from scratch from J. Bourgain's published Hausdorff--Young theorem (Pacific J. Math. 101 (1982),
   no. 2, Theorem 1, eq. (3)), removing both Yao's preprint and Liao's 2012 notes as unproved inputs while crediting Yao for the
   base-A digit method.
2. Section 8 proves completely from scratch de la Salle's two-step strong property (*_D) for Sp_4(R), its universal cover
   Sp_4~(R), and all connected simple real Lie groups of real rank >= 2 (Theorems 8.11 and 8.15), filling in every detail left to
   the reader in M. de la Salle, Acta Math. 223 (2019), Section 3.3, proving the equivariant SU(2) Hoelder bounds directly via
   Gaussian-norm Fell absorption (Proposition 8.3), and repairing minor slips in de Laat--de la Salle 2015 Lemma 6.5 and de la
   Salle 2019 Lemma 4.1.
3. The remaining external inputs are published, refereed results: de la Salle 2019 (Lemmas 2.1, 2.6, 2.8, 3.1, 3.4; Section 3.1
   for SL_3(R); Theorem 1.4 for non-Archimedean factors in products; Section 5 for lattice undistortedness and induction, building
   on Lubotzky--Mozes--Raghunathan 2000 and Guichardet--Wigner 1978), Knapp Theorem 6.31, Humphreys Section 18, and Pisier 1973 /
   Maurey--Pisier 1976 (for non-Archimedean factors in products).

**Status.**
- **Paper proof:** 60-page self-contained manuscript (`paper.tex` / `paper.pdf`), not yet peer reviewed by a human mathematician.
  Both new upgrades (Sections 2 and 8) underwent hostile referee audits by Claude Opus 5.5 (`effort: high`), catching two critical
  issues (exact $L^2$ LHS in Bourgain 1982 eq. (3), verified directly against the 1982 PJM PDF; and Gaussian-norm Fell absorption
  in Proposition 8.3) plus 38 minor items, all repaired.
- **Lean 4 formalization (`lean/`):** Partial formalization (5,225 lines across `BanachT.lean`, `BanachT/Geometry.lean`,
  `BanachT/ScalesAndFold.lean`, `BanachT/Holder.lean`, `Check/Axioms.lean`; `leanprover/lean4:v4.34.1`, `autoImplicit = false`),
  verified with `lake build` (8,928 jobs, 0 errors, 0 warnings, 0 `sorry`), `lake env lean Check/Axioms.lean` (89/89 exported
  theorems depend ONLY on `[propext, Classical.choice, Quot.sound]`), and `lake env leanchecker BanachT` (exit code 0), and
  audited CLEAN by Gemini 4 Neon. Concretely proves from scratch all Section 3 geometry/derivatives/freezing remainder, all
  Section 4 core analytical engine (`lem_freeze`, `lem_rect`, `lem_fold`, `prop_pieces_a`, `prop_pieces_b`, `theorem_A_T_sigma`,
  `theorem_A`), and all Section 5 circle-commutation / Littlewood--Paley Hoelder deduction (`corollary_holder`,
  `bourgain_to_holder`), parameterized via explicit structured hypotheses (not axioms) for `DirectionalBourgainInput` (Section 2
  Proposition 2.10), Fourier multiplier spaces, and the localization reduction `hred`. Sections 2, 6, 7, and 8 are paper proofs
  only.

## The statements

Notation. For 1 <= p <= 2, T_p(E) is the Rademacher type-p constant of a complex Banach space E (second-moment form). On SU(2),
lambda is the left regular representation on the Bochner space L^2(SU(2);E), d_alpha = diag(e^{i alpha}, e^{-i alpha}), and
S_theta is the average of lambda(g) over the circle { g in SU(2) : g_11 = e^{i theta}/sqrt 2 }. For a smooth function psi with
compact support in R \ {0}, P_R = sum over integers m of psi(m/R) Pi_m, where Pi_m is the projection on frequency m for the
circle action theta -> lambda(d_theta). On the sphere S^2, T_delta averages a function over the circle { y : <x,y> = delta }.
Full definitions: `STATEMENT.md`.

**Theorem A (the SU(2) estimate).** Let 1 < p <= 2, 1 <= M < infinity and psi as above. Let A, q be a fixed choice of the
constants of Corollary 2.6 for the class C_{p,M} = {E : T_p(E) <= M}, put eps = log(1/q)/log A in (0, 1/2) (non-effective), and
eta = (1/8) min{1, eps} = eps/8. There is C < infinity depending only on p, M, psi such that

    || P_R S_0 ||  <=  C R^(-eta)        on L^2(SU(2);E),

for every R >= 1 and every complex Banach space E with T_p(E) <= M.

**Corollary 1.1 (Hoelder form).** || S_theta - S_theta' || <= C d_T(theta, theta')^eta on L^2(SU(2);E), for all angles
theta, theta' and all E with T_p(E) <= M.

**Theorem B (groups and lattices).** Let G be a connected real Lie group whose Lie algebra is simple of real rank at least 2 (the
centre of G may be infinite), and let Gamma be a lattice in G. For every 1 < p <= 2 and 1 <= M < infinity, G and Gamma have de la
Salle's property (*_{C_{p,M}}). So they have strong Banach property (T) with respect to every class of complex Banach spaces of
uniformly nontrivial type. The same holds for the finite products of de la Salle's Theorem 5.11 and their lattices (Corollary 8.16).

**Theorem C (the latitude estimate; for delta0 = 0 and some exponent it is Yao's Theorem 5.4).** For 1 < p <= 2 and
1 <= M < infinity there is C with

    || T_delta - T_delta0 ||  <=  C |delta - delta0|^(eps/2)        on L^2(S^2;E),

for every E with T_p(E) <= M, every delta0 in [-1/2, 1/2] and every delta in [-1, 1] (eps as in Theorem A).

## What is new, and what is not

- New: Theorem A and Corollary 1.1 (the "S_theta half" of de la Salle's conjecture in Ann. Inst. Fourier 76 (2026), Section 2.3,
  uniformly on each class C_{p,M}).
- New: Theorem B for the groups of real rank 2 with restricted root system B2 or BC2 (Lie algebras so(2,q) for q >= 3, su(2,q)
  and sp(2,q) for q >= 2, so*(8), so*(10), e_6(-14), sp_4(C)), for all connected groups with these Lie algebras (including
  infinite-centre covers), and for their lattices.
- New: a short fold-free proof of the latitude estimate (Theorem C, Section 6), using only Proposition 2.10.
- New (26 Nov 2026): complete self-contained derivations of the finite Fourier / digit-expansion input directly from Bourgain
  1982 (Section 2), and of two-step strong property (T) for Sp_4(R), Sp_4~(R), and all higher rank simple real Lie groups
  (Section 8), plus a Lean 4 formalization of the core Sections 3--5 engine (`lean/`).
- Not ours: SL_3(R) (Yao's theorem), every group whose Lie algebra contains sl_3(R) (Yao's Theorem 5.4 with de la Salle's
  criterion), the base-A digit method itself (Yao, Section 3), and the latitude estimate at base point 0 with some exponent (Yao's
  Theorem 5.4).
- Not claimed: the fixed-point conjecture of Bader, Furman, Gelander and Monod (proved by de Laat and de la Salle in 2023,
  arXiv:2303.01405, with super-expanders). Compared with those results, strong Banach property (T) covers representations of small
  exponential growth, nonreflexive spaces of nontrivial type, and groups with infinite centre.

## How the proofs work

- **Section 2 (Bourgain to directional bound).** An l^2-direct sum contradiction argument transfers Bourgain's 1982 Hausdorff--Young
  inequality (Theorem 1, eq. (3)) to uniform decay rho_A(E) <= C_B A^(-eta_0) on C_{p,M} (Theorem 2.2). An elementary power-series
  exponential Schur multiplier lemma (Lemma 2.3) and bandlimited Bernstein/translation lemma (Lemma 2.4) combine with Yao's base-A
  digit factorization to prove Proposition 2.5, Corollary 2.6, Proposition 2.7, Lemma 2.8, and the torus directional bound
  Proposition 2.10.
- **Sections 3--5 (Theorem A and Corollary 1.1).** In height-and-torus coordinates on SU(2), S_0 is an integral over input height
  x of torus translations by +-Gamma(x,y) with mixed derivative D^(-3/2)(kappa, 1), D = 1 - x^2 - y^2, kappa = (x + y - 1)/2.
  Away from the fold n + kappa k = 0, freezing on rectangles and Proposition 2.10 give decay. On the fold, writing the frequency
  cutoff as an integral of translations exposes a second bilinear translation of size R^(1/8) (Lemma 4.4), where Proposition 2.10
  applies again. Littlewood--Paley summation yields Corollary 1.1.
- **Section 6 (Theorem C).** On S^2, in height and azimuth coordinates about an axis orthogonal to the centres of a pair of small
  caps, the mixed derivative is (1 - delta^2) Q^(-3/2) > 0 (no fold); linearization on intervals of length N^(-1/2) gives N^(-eps/2)
  on dyadic bands (Lemma 6.3).
- **Sections 7--8 (Theorem B).** Explicit realization of Sp_4~(R) via the bounded 2-cocycle eta, transfer from S^2 to SU(2),
  self-contained equivariant SU(2) bounds via Gaussian-norm Fell absorption (Proposition 8.3), explicit lifted Cartan identities
  (Propositions 8.6--8.7), two-step convergence and twisted-mode decay without dualizing X_1 (Propositions 8.9--8.10) yield
  (*_D) for Sp_4~(R) and Sp_4(R) (Theorem 8.11). Quotients, finite central extensions, closed rank-2 subgroups (Proposition 8.14),
  and the repaired descent argument (Theorem 8.15) cover all connected simple real Lie groups of real rank >= 2, and de la Salle's
  product and lattice machinery completes Corollary 8.16.

## Who checked what

Work spans 25--26 November 2026 (UTC). Details and checksums: `CHECKS.md`.

| What | Who | Result |
|---|---|---|
| Proof of Theorem A, written blind (25 Nov) | GPT-6.2 Astra (OpenAI) | complete proof; Sections 3--4 follow it |
| Line-by-line & hostile checks of Theorem A (25 Nov) | Claude Opus 5.5, Claude Fable 5.2, Gemini 4 Neon | all steps PROVED; Neon also produced an independent blind proof of Theorem A |
| Proof of Theorem C, written blind to Yao §§4--5 (25 Nov) | GPT-6.2 Astra; audited by Claude Fable 5.2, Claude Opus 5.5, Gemini 4 Neon | PROVED WITH REPAIRS (all 7 points built into Section 6); formulas verified symbolically and numerically (`scripts/latitude_check.py`) |
| 25 Nov manuscript referee checks (Sections 3--7) | GPT-6.2 Astra, Gemini 4 Neon, Claude Opus 5.5, Claude Fable 5.2 | CORRECT WITH REPAIRS (all applied: Remark 7.6 centre Z x Z/2, Lemma 7.4(iii) nontrivial type, Remark 7.10 symmetric measures, Proposition 7.8 converse) |
| **26 Nov upgrade: Section 2** (self-contained from Bourgain 1982) | Written and audited by Claude Opus 5.5 (`effort: high`, hostile referee audit) | Caught 1 critical item (Bourgain 1982 eq. (3) has L^2 LHS, verified against original 1982 PJM PDF) + 17 minor items; **all repaired in `paper.tex`** |
| **26 Nov upgrade: Section 8** (full two-step Sp_4 / Sp_4~ / higher rank proof) | Written and audited by Claude Opus 5.5 (`effort: high`, hostile referee audit) | Caught 1 critical gap (non-unitarily-invariant l^2_N(Y) norm in Fell absorption, repaired via Gaussian norm W \otimes_\gamma Y) + 22 minor items; **all repaired in `paper.tex`** |
| **26 Nov Lean 4 formalization (`lean/`, 5,225 lines)** | Formalized and audited; fidelity audit by Gemini 4 Neon | `lake build` 0 errors / 0 warnings / 0 `sorry`; 89/89 exported theorems use standard axioms only (`Check/Axioms.lean`); `lake env leanchecker BanachT` exit 0; Gemini 4 Neon fidelity verdict: **CLEAN** |
| Yao's own proof of his Theorem 5.4 | nobody here | not checked by us, and NOT used (Theorem C replaces it) |
| Earlier proofs, searches | see `CHECKS.md`, `NOVELTY.md` | no earlier proof found |

## Files

| File | Content |
|---|---|
| `paper.pdf`, `paper.tex` | the 60-page manuscript (compile with `tectonic paper.tex`) |
| `lean/` | Lean 4 formalization of the core Sections 3--5 engine (5,225 lines, 89 exported theorems, `lake build` + `leanchecker` verified; see `lean/README.md`) |
| `STATEMENT.md` | the statements, every definition, what each statement rests on, exact Lean 4 scope, what is not claimed |
| `CHECKS.md` | every check (25--26 Nov 2026), with the model, the kind of check, and the result |
| `CITED.md` | every cited theorem with its exact source and status (100% published/refereed inputs) |
| `NOVELTY.md` | the searches for earlier work |
| `scripts/torus_geometry_check.py` | exact and numerical check of the formulas of Section 3 of the paper |
| `scripts/latitude_check.py` | exact and numerical check of the formulas of Section 6 of the paper |
| `scripts/hilbert_rate.py` | numerical check of the scalar rate R^(-1/3) (Remark 9.1; not used in any proof) |
| `SHA256SUMS` | checksums of all top-level files, scripts, and Lean source files |
| `LICENSE` | CC BY 4.0 |

## Credit

Orchestrated by Jack Ryan in collaboration with Claude Opus 5.5, Claude Fable 5.2, GPT-6.2 Astra, GPT-6.2 Sol, and Gemini 4 Neon.
Core Sections 3--5 geometric, fold, freezing, and Littlewood--Paley Hoelder engine machine-checked in Lean 4 (`lean/`); Sections 2,
6, 7, and 8 are paper proofs only.
