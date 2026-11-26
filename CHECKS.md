# Checks of the SU(2) estimate, of the latitude estimate, of the group theorem, and of the Lean 4 formalization

Dates are 25--26 November 2026 (UTC). "Blind" means that the checker received the bare statement and the source texts, and no
proof. Models: Claude (Anthropic: Claude Opus 5.5 and Claude Fable 5.2 agents), GPT-6.2 Astra and GPT-6.2 Sol (OpenAI), Gemini 4
Neon (Google). **No professional mathematician has refereed any part of this work.** The core geometric, fold, freezing, and
Littlewood--Paley H\"older engine of Sections 3--5 is machine-checked in Lean 4 (`lean/`, 5,225 lines, 89 exported theorems,
verified by `lake build` and `leanchecker` with standard axioms only, parameterized over explicit structured hypotheses);
Sections 2, 6, 7, and 8 are paper proofs only. Agreement between models is not a proof; the rows below record exactly what each
check did and found.

## A. Theorem A (the SU(2) estimate) in the form of the paper (Sections 3--4; 25 November 2026)

| # | Check | Model | Kind | Result |
|---|---|---|---|---|
| 1 | Proof of the estimate from the statement, the definitions and the text of Yao's preprint; no earlier proof was shown | GPT-6.2 Astra | blind, author | a complete proof in torus coordinates with eta = (1/8) min{1, eps}. The call ran twice (automatic retry); the second answer is the text that the paper follows (SHA-256 `a61726e4c471f816b10706d483e94c7cb44738ac81978458d6b80a113ad0b098`). The first answer (other coordinates, exponent eps/6, same mechanism) was overwritten and is lost |
| 2 | Line-by-line read of the second answer: 28 rows (formula (2) to the density step; the scalar exponent; the l^1 remark) | Claude Opus 5.5 | line read | every row PROVED; no mathematical error; one surplus citation in the 25 Nov version (Yao's Lemma 3.4 was not a hypothesis needed to invoke his Corollary 3.6 as a black box, though it is proved inside Section 2 as Lemma 2.4 in the 26 Nov version); most delicate new step: the fold lemma, correct |
| 3 | Historical (25 Nov version): Yao's Lemma 2.3, Proposition 3.5, Corollary 3.6 and estimate (10) | two Claude Opus 5.5 readers | re-derivation | correct as far as read line by line (in the 26 Nov version, all of these are proved self-containedly in Section 2 directly from Bourgain 1982; see Section G) |
| 4 | The 25 Nov manuscript, written from the second answer with the repairs of check 2; every step re-derived while writing | Claude Opus 5.5 | author of the text | no error found |
| 5 | Second line-by-line read of the 25 Nov manuscript, Sections 2 to 5 and 7 (then numbered 6), by a reader that did not write it: every displayed formula re-derived by hand | Claude Fable 5.2 | line read | no mathematical error; wording repairs and rewritten converse of Proposition 7.8 (type G2) |
| 6 | The formulas of Section 3: exact symbolic differentiation; the branch formula on 20000 random points generated from the definition of S_0; the density of the input height | computer (`scripts/torus_geometry_check.py`) | exact and numerical | symbolic differences are 0; largest error of the branch formula 3e-15; density agrees within sampling noise (now also machine-checked symbolically in Lean 4 in `lean/BanachT/Geometry.lean`) |
| 7 | Hostile line-by-line check of the second answer of check 1 by a third model family | Gemini 4 Neon | line check | first line of the answer: "VERDICT: PROOF CORRECT". 24 rows, all PROVED, each with Neon's own derivation; no error, no gap; weakest step per Neon: the fold lemma (delicate and compressed), which holds. A Claude Fable 5.2 agent read the report line by line (answer SHA-256 `56d7ecaf63f770958e1db44c104a87e62252b1ed0255d942c64e1f1e05510942`) |
| 8 | Blind proof attempt by a third model family | Gemini 4 Neon | blind | first line of the answer: "VERDICT: PROVED". From the bare statement and Yao's Sections 2 and 3, with no hint, Neon wrote its OWN proof: other coordinates, no localization, its own two-shift form of Yao's Proposition 3.5, a slope average at the fold; exponent eps_0^2/48 with eps_0 = log 2 / log A. A Claude Fable 5.2 agent read it step by step: correct after ONE repair of a constant. GPT-6.2 Astra then refereed this second proof ("VERDICT: PROOF CORRECT AFTER REPAIRS"); a Claude Opus 5.5 agent agreed on all six points (answer SHA-256 `b3bf96acd881d0303c8d544e71bffade2345044b12b8a6f3c3b5e8f376127c86`; Astra's report `e9ce9b6db454d2bc0fe6895c89f59c0c45217ed72aeab1143c79ba2cb6517d7f`) |
| 9 | Hostile read of the 25 Nov manuscript (the text of check 4) | Gemini 4 Neon | hostile read | first line: "VERDICT: CORRECT WITH REPAIRS". No error in Sections 2 to 5; its own short proof of the fold lemma agrees with Lemma 4.4. Ten findings, all in Section 7 or wording (including Lemma 7.4(iii) nontrivial type by l^2-sums + Maurey--Pisier + total variation 2). All repaired (answer SHA-256 `9dc228727840312ec380874ba27c0ccb2f2bbe5ccbb8c612be9cc327ee1b0e79`) |
| 10 | Referee check of the parts of the 25 Nov manuscript not in the blind proof, and one more read of Sections 3 and 4 (the text of check 5) | GPT-6.2 Astra | referee check | first line: "VERDICT: CORRECT WITH REPAIRS". Corollary 1.1, Sections 3--4: PROVED. Real points: symmetric measures in de la Salle's Theorem 5.4 (now Remark 7.10), sign in sl_2-triples of Proposition 7.8, operator norm wording in Proposition 4.1(a). All repaired (answer SHA-256 `ed039113c62f90f6cf5f9255378e3de051572c7c893271f6bf44d0cf01e0153a`) |
| 10a | Referee check of the passages written after checks 9 and 10 (Lemma 7.4(iii), Remark 7.10, converse in Proposition 7.8, Section 4.1, new Section 6) | GPT-6.2 Astra; Claude Opus 5.5 | referee check; line read | first line: "VERDICT: CORRECT WITH REPAIRS". Section 6, Lemma 7.4(iii), Proposition 7.8, Section 4.1: PROVED; Remark 7.10 repaired for non-cocompact lattices (de la Salle Lemma 5.6) and closed supports. All repaired (answer SHA-256 `5204238c19dbe96648056b3a498c243e5a620084a60f0cf232755fbe96e3c80f`) |

"Proves too much" tests (checks 2 and 7): for E = l^1 only the finite Fourier input fails, and Remark 9.2 shows that the estimate
is false there; for E = C the exponent eta is strictly less than 1/16, below the sharp value 1/3; the lower bound on the
frequencies that psi provides is used exactly in the fold lemma, and if psi(0) were not 0 the constant functions would prevent any
decay.

## B. Corollary 1.1 and Theorem B (groups and lattices; 25 November 2026)

| # | Check | Model | Kind | Result |
|---|---|---|---|---|
| 11 | Deduction of the group theorem from the two compact estimates, against de Laat and de la Salle 2015 and de la Salle 2019 | GPT-6.2 Astra | check | correct with changes; found that the centre of the universal cover of Sp_4(R) is Z x Z/2 (repairing the cyclic-centre remark in de Laat and de la Salle 2015, Lemma 6.5) |
| 12 | The same deduction; the centre; the list of the groups of type B2 and BC2 | Claude Opus 5.5 | check | confirmed; kernel of SU(2) x R -> U(2) and preimage of {+I, -I} computed by hand |
| 13 | Transfer to lattices: stability under Bochner L^2 and duals for de la Salle's Theorem 5.4 | Claude Opus 5.5 | own derivation | the operator-defined class D (Definition 7.3) is stable under closed subspaces, L^2, and duals (Lemma 7.4(ii)) |
| 14 | Corollary 1.1, Lemma 7.4, Lemma 7.5, Remark 7.6, Proposition 7.8 in the paper | Claude Fable 5.2 (check 5), GPT-6.2 Astra (check 10) | line read, referee check | see checks 5 and 10 |

NOT checked by us: Yao's own proof of his Theorem 5.4 (Sections 4 and 5 of his preprint); it is NOT used, since Theorem C
(Section 6 of the paper, checks 20--25) takes its place. (The two-step Sp_4 / Sp_4~ details of de la Salle 2019 Section 3.3,
unchecked on 25 November, were written out in full and hostile-audited on 26 November; see Section G below.)

## B2. Theorem C (the latitude estimate on S^2; 25 November 2026)

| # | Check | Model | Kind | Result |
|---|---|---|---|---|
| 20 | Observation that the latitude operator has no fold in height and azimuth coordinates (mixed derivative (1 - delta^2) Q^(-3/2) > 0), checked by computer algebra | Claude Fable 5.2 | own derivation | right; became the question of check 21 |
| 21 | Proof of the latitude estimate from the statement, Proposition 2.10 (then 2.4), and Yao's Sections 2--3; told not to read or use Yao's Sections 4--5 | GPT-6.2 Astra | author (blind to Yao's proof) | complete proof with exponent eps/2, by polar axes for pairs of small caps and linearization on intervals of length N^(-1/2) (answer SHA-256 `1978791f256dcebe60b3366e4a856c2c9ca8c4d479f15beb8a088180d2e255a5`) |
| 22 | Line-by-line read of the proof of check 21, every formula by computer algebra | Claude Fable 5.2 | line read | every step PROVED; no error |
| 23 | Hostile line-by-line check of the proof of check 21 by a third model family | Gemini 4 Neon | line check | "PROVED WITH REPAIRS", "no mathematical errors anywhere in the proof"; seven points of wording and domain rigor, all built into Section 6 (answer SHA-256 `894ab16fe3f5d2f93c5879c1ba52d81746aa6e5ec59195c1e8bc9c3f3ce529fd`) |
| 24 | Second line-by-line read of check 21; Section 6 written with all seven points built in | Claude Opus 5.5 | line read; author of Section 6 | no error; all seven points agreed |
| 25 | The formulas of Section 6: four forms of Q, derivatives of Theta, kernel formula on 20000 points, bound Q >= 49/128 | computer (`scripts/latitude_check.py`) | exact and numerical | exact identities hold; largest numerical error 8e-13; bound 49/128 attained at corners |

## C. Earlier proofs of Theorem A (not reproduced in the paper; 25 November 2026)

| # | Check | Model | Kind | Result |
|---|---|---|---|---|
| 15 | The estimate isolated as the missing step for the symplectic case; two longer proofs (slope-averaged frequency packets; cutoff at mixed coefficient) | GPT-6.2 Sol | author | two proofs on paper (both use Yao's parabolic partition Lemma 4.4 in addition) |
| 16 | Both longer proofs compared step by step | GPT-6.2 Astra | check | both proved; shared steps valid; wording slips only |
| 17 | Hostile line-by-line read of the longer manuscript | GPT-6.2 Astra | line check | proof complete |
| 18 | Decisive slope-averaging step in isolation | Gemini 4 Neon | check | correct; gave l^1 counterexamples as expected |
| 19 | Shared steps and symbolic checks | Claude Opus 5.5 | check | valid |

## D. Searches for earlier work (25 November 2026)

Six searches (five by GPT-6.2 Sol, one by Claude Opus 5.5 with direct queries), the last one after the proof of Theorem C. No
earlier proof of Theorem A, of Theorem B for the groups of type B2 and BC2, or of a second proof of the latitude estimate was
found. See `NOVELTY.md`. A 25 Nov consistency check of the accompanying files by GPT-6.2 Sol (32 points) was audited by Claude
Opus 5.5 (answer SHA-256 `add2e4da40890d0fb14f35951a2f471ecca8bf2f50de23e255521815101b7be6`).

## G. Upgrades, hostile referee audits, and Lean 4 formalization (26 November 2026)

| # | Check | Model / Tool | Kind | Result |
|---|---|---|---|---|
| 26 | Self-contained Section 2 written from Bourgain (1982): uniform finite Fourier decay (Theorem 2.2), exponential Schur multiplier (Lemma 2.3), bandlimited Bernstein/translation (Lemma 2.4), base-A digit expansion (Proposition 2.5, Corollary 2.6), estimate (10) (Proposition 2.7), frequency-localized shift (Lemma 2.8), and directional bound (Proposition 2.10) | Claude Opus 5.5 | author | eliminates both Yao's preprint and Liao's 2012 notes as unproved inputs while preserving full attribution to Yao for the digit method |
| 27 | Hostile referee audit of Section 2 and all its interfaces with §§1, 4, 6, 9--11 | Claude Opus 5.5 (`effort: high`) | hostile referee audit | Verdict: "ACCEPT WITH MINOR REPAIRS, provided item C1 is checked against the original." Re-derived every display in Lemmas 2.1, 2.3, 2.4, 2.8, 2.9, Theorem 2.2, Propositions 2.5, 2.7, 2.10, Corollary 2.6: zero sign/exponent/constant errors. Flagged **C1** (verify exact statement of Bourgain 1982 Thm 1) and 17 minor items (`m1`--`m17`). Original 1982 Pacific J. Math. 101(2) pp. 255--256 PDF was checked directly: Bourgain Theorem 1 eq. (3) has the **$L^2$ norm** on the LHS (not $L^{r'}$), with $B$-convexity defined on p. 255 as nontrivial Rademacher type. **C1 and all minor items `m1`--`m17` repaired in `paper.tex` and `CITED.md`** |
| 28 | Self-contained Section 8 written: explicit $\widetilde{\mathrm{Sp}}_4(\mathbb R)$ via bounded 2-cocycle (Proposition 8.1), transfer from $S^2$ to $\mathrm{SU}(2)$ (Lemma 8.2), equivariant $\mathrm{SU}(2)$ bounds (Proposition 8.3), two-step pseudometric (Lemma 8.4), lifted Cartan identities (Propositions 8.6--8.7), moves & convergence & twisted-mode decay (Lemma 8.8, Propositions 8.9--8.10), $(*_{\mathcal D})$ for $\widetilde{\mathrm{Sp}}_4(\mathbb R)$ and $\mathrm{Sp}_4(\mathbb R)$ (Theorem 8.11), quotients/finite extensions (Lemma 8.12, Corollary 8.13), closed rank-2 subgroup (Proposition 8.14), general simple real group descent (Theorem 8.15), products & lattices (Corollary 8.16), classification audit (Remark 8.17) | Claude Opus 5.5 | author | fills in every detail sketched in de la Salle 2019 Section 3.3, removes auxiliary citation to de la Salle 2016 Proposition 2.8, and repairs minor slips in de Laat--de la Salle 2015 Lemma 6.5 and de la Salle 2019 Lemma 4.1 |
| 29 | Initial line-by-line review of Section 8 | Claude Opus 5.5 | line read | 3 polish refinements applied: symmetrized $\log_+$ dominating length function and $\ell'(1)$ factor in Theorem 8.15; explicit right-shifted two-step representation in right invariance of Theorem 8.11; finite-order compactness of $\exp(\mathbb R J_0)$ in Proposition 8.14 |
| 30 | Full hostile referee audit of Sections 7--11 and bibliography | Claude Opus 5.5 (`effort: high`) | hostile referee audit | Verdict: "REJECT-GAP as written; ACCEPT WITH MINOR REPAIRS once C1 is fixed." Every matrix identity, cocycle, center, $\Phi$, $\ell_0$, KAK1/KAK2, numerical inequality in moves, zig-zag, twisted modes, invariance, descent, and lattice deduction checked out. Caught **1 genuine gap (C1)**: the basis-dependent $\ell^2_N(Y)$ norm in Fell absorption (Proposition 8.3) is not unitarily invariant for general Banach $Y$. Repaired cleanly via the **unitarily invariant Gaussian norm** $W\otimes_\gamma Y \hookrightarrow L^2(\Omega;Y)$ with full vector, functional, and operator bounds. Also caught 22 minor items (`M1`--`M22`, including $\omega_j\in[-\pi/8,\pi/8]$, $\gamma_0=\beta_0/\lambda>1$, integral convexity, bilinearity via $(e^{sR/2}\pi_0^\mu,e^{-sR/2}\pi_1^\mu)$ rescaling, two-argument norm-difference lsc, symbol disambiguation, and bibliography entries `GW`, `Humphreys`, `LMR`). **C1 and all minor items `M1`--`M22` repaired in `paper.tex`** |
| 31 | Lean 4 formalization of the core Sections 3--5 engine (`lean/`, 5,225 lines across 5 `.lean` files, `leanprover/lean4:v4.34.1`, `autoImplicit = false`) | Lean 4 + Mathlib (`lake build`, `Check/Axioms.lean`, `leanchecker`) | machine verification | `lake build` succeeded (8,928 jobs, 0 errors, 0 warnings, 0 `sorry`); `lake env lean Check/Axioms.lean` verified all 89/89 exported theorems depend ONLY on `[propext, Classical.choice, Quot.sound]`; `lake env leanchecker BanachT` exited 0; zero forbidden keywords (`sorry`/`admit`/`axiom`/`native_decide`/`unsafe`/`implemented_by`/`extern`). Concretely proves all Section 3 geometry/derivatives/$O(\ell^3)$ remainder, all Section 4 analytical engine (`lem_freeze`, `lem_rect`, `lem_fold`, `prop_pieces_a`, `prop_pieces_b`, `theorem_A_T_sigma`, `theorem_A`), and all Section 5 circle-commutation / dyadic Littlewood--Paley H\"older deduction (`corollary_holder`, `bourgain_to_holder`), parameterized over explicit structured hypotheses (not axioms) for `DirectionalBourgainInput`, Fourier multiplier spaces, and `hred` |
| 32 | Fidelity and anti-cheating audit of the Lean 4 formalization (`lean/`) against Sections 3--5 of `paper.tex` | Gemini 4 Neon | hostile fidelity audit | Verdict: **CLEAN** (no vacuous definitions, no hidden axioms, exact correspondence between Lean statements and paper lemmas/theorems within the stated scope) |
| 33 | Clean LaTeX compilation & static cross-reference/citation audit of `paper.tex` | `tectonic`, `pdfinfo`, Python audit script | build & lint | 60 pages, 0 errors, 0 LaTeX/package warnings, 0 overfull `\hbox` warnings, 106 labels (0 duplicates), 0 undefined refs/cites, 21 bibitems (0 uncited) |

## E. What a reader should check first

1. **Proposition 8.3 (Gaussian-norm Fell absorption)** and **Theorems 8.11 and 8.15** (the full two-step $\mathrm{Sp}_4(\mathbb R) / \widetilde{\mathrm{Sp}}_4(\mathbb R)$ proof and descent to all higher rank simple real Lie groups, filling in de la Salle 2019 Section 3.3).
2. **Theorem 2.2, Proposition 2.5, and Proposition 2.10** (the self-contained derivation of the directional bilinear-shift bound directly from Bourgain 1982 Theorem 1, eq. (3)).
3. **Lemma 4.4 (the fold)** and **Lemma 6.3 (one frequency band on the sphere)** — the new analytical mechanisms for Theorems A and C (Lemma 4.4 and the rest of the Sections 3--5 analytical engine are also machine-checked in `lean/BanachT/ScalesAndFold.lean` and `lean/BanachT/Holder.lean`).
4. **The structured interfaces in `lean/`** (`DirectionalBourgainInput`, `TorusTranslationSpace`, `AwayFoldDecomp`, `DyadicBandSplit`, `CircleLittlewoodPaley`, and `hred`) to verify how the Lean 4 formalization connects to the paper proofs of Sections 2 and 3.

## F. Honest confidence assessment (updated 26 November 2026)

- **Theorem A & Corollary 1.1:** Very high (~98%+). Two independent blind paper proofs (GPT-6.2 Astra and Gemini 4 Neon), complete self-contained Section 2 proved directly from Bourgain's published 1982 Theorem 1 eq. (3) (verified verbatim against the 1982 PJM PDF and audited by Claude Opus 5.5), AND the entire core Sections 3--5 geometric, fold, freezing, and Littlewood--Paley H\"older engine machine-checked in Lean 4 (`lean/`, 89 exported theorems, `leanchecker` exit 0, Gemini 4 Neon fidelity verdict CLEAN). Remaining human-verification surface: Section 2 (paper proof) and the structured Fourier/localization interfaces connecting Sections 2--3 to `lean/`.
- **Theorem C (latitude estimate):** High (~96%). Complete proof from Proposition 2.10 (hence solely from Bourgain 1982), read line by line by Claude Fable 5.2, Claude Opus 5.5, and Gemini 4 Neon, with exact symbolic and numerical checks (`scripts/latitude_check.py`). Paper proof only (not yet in Lean 4).
- **Theorem B (groups and lattices):** Substantially stronger than on 25 November (~95%, up from 88%). All unrefereed preprints have been eliminated, the unwritten Section 3.3 sketch of de la Salle 2019 is now written out in full in Section 8, and the hostile Opus 5.5 audit caught and closed the Fell-absorption norm gap via the unitarily invariant Gaussian norm $W\otimes_\gamma Y$. Remaining human-verification surface: Sections 2, 6, 7, and 8 are paper proofs audited by AI models only (no human mathematician has refereed any part of the manuscript yet).
