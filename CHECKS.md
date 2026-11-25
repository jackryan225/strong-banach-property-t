# Checks of the SU(2) estimate, of the latitude estimate and of the group theorem

All on 25 November 2026 (UTC). "Blind" means that the checker received the bare statement and the source texts, and no proof.
Models: Claude (Anthropic: Claude Opus 5.5 and Claude Fable 5.2 agents), GPT-6.2 Astra and GPT-6.2 Sol (OpenAI), Gemini 4 Neon
(Google). **Every theorem has a paper proof; no proof is machine-checked (no Lean). The computer checks below verify individual
formulas and numerical examples only. No professional mathematician has refereed any part of this work.** Agreement between models is not a proof; the rows say what each check did.

## A. Theorem A (the SU(2) estimate) in the form of the paper (Sections 2 to 4)

| # | Check | Model | Kind | Result |
|---|---|---|---|---|
| 1 | Proof of the estimate from the statement, the definitions and the text of Yao's preprint; no earlier proof was shown | GPT-6.2 Astra | blind, author | a complete proof in torus coordinates with eta = (1/8) min{1, eps}. The call ran twice (automatic retry); the second answer is the text that the paper follows (SHA-256 `a61726e4c471f816b10706d483e94c7cb44738ac81978458d6b80a113ad0b098`). The first answer (other coordinates, exponent eps/6, same mechanism) was overwritten and is lost |
| 2 | Line-by-line read of the second answer: 28 rows (formula (2) to the density step; the scalar exponent; the l^1 remark) | Claude Opus 5.5 | line read | every row PROVED; no mathematical error; one surplus citation (Yao's Lemma 3.4 is not a hypothesis of his Corollary 3.6); weakest step: the directional form of Yao's estimate, because it rests on the inside of a proof in a preprint; most delicate new step: the fold lemma, correct |
| 3 | Yao's Lemma 2.3, Proposition 3.5, Corollary 3.6 and estimate (10) | two Claude Opus 5.5 readers | re-derivation | correct as far as read line by line; these are the only parts of the preprint that Theorem A uses |
| 4 | The manuscript, written from the second answer with the repairs of check 2; every step re-derived while writing | Claude Opus 5.5 | author of the text | no error found |
| 5 | Second line-by-line read of the manuscript, Sections 2 to 5 and 7 (then numbered 6), by a reader that did not write it: every displayed formula re-derived by hand (the density of the kernel, both mixed derivatives, the localization constant, the frozen rectangles, the scales, the fold lemma, the Hoelder sum, the dual of the circle measure, the centre) | Claude Fable 5.2 | line read | no mathematical error. Wording repairs: the abstract now names Section 3.3 of de la Salle 2019; Yao's estimate (10) is now derived in the paper from his Corollary 3.6; the proof of the converse in Proposition 7.8 (then 6.8) was rewritten (the old wording was wrong for type G2); two remarks were weakened to what is proved |
| 6 | The formulas of Section 3: exact symbolic differentiation; the branch formula on 20000 random points generated from the definition of S_0; the density of the input height | computer (`scripts/torus_geometry_check.py`) | exact and numerical | symbolic differences are 0; largest error of the branch formula 3e-15; density agrees within sampling noise |
| 7 | Hostile line-by-line check of the second answer of check 1 by a third model family | Gemini 4 Neon | line check | first line of the answer: "VERDICT: PROOF CORRECT". 24 rows, all PROVED, each with Neon's own derivation; no error, no gap; weakest step per Neon: the fold lemma (delicate and compressed), which holds. A Claude Fable 5.2 agent read the report line by line and re-computed every formula that it adds (answer SHA-256 `56d7ecaf63f770958e1db44c104a87e62252b1ed0255d942c64e1f1e05510942`) |
| 8 | Blind proof attempt by a third model family | Gemini 4 Neon | blind | first line of the answer: "VERDICT: PROVED". From the bare statement and Yao's Sections 2 and 3, with no hint, Neon wrote its OWN proof: other coordinates, no localization, its own two-shift form of Yao's Proposition 3.5, a slope average at the fold; exponent eps_0^2/48 with eps_0 = log 2 / log A. A Claude Fable 5.2 agent read it step by step: correct after ONE repair of a constant (a threshold L_0 must be enlarged; it still depends only on p and M). GPT-6.2 Astra then refereed this second proof ("VERDICT: PROOF CORRECT AFTER REPAIRS": the same constant, plus a misprint, two wordings and a faulty side remark on the Hilbert case that the proof does not use); a Claude Opus 5.5 agent checked each of Astra's six points and agreed (answer SHA-256 `b3bf96acd881d0303c8d544e71bffade2345044b12b8a6f3c3b5e8f376127c86`; Astra's report `e9ce9b6db454d2bc0fe6895c89f59c0c45217ed72aeab1143c79ba2cb6517d7f`) |
| 9 | Hostile read of the manuscript (the text of check 4) | Gemini 4 Neon | hostile read | first line: "VERDICT: CORRECT WITH REPAIRS" (read of the first text of the manuscript). No error in Sections 2 to 5; its own short proof of the fold lemma agrees with Lemma 4.4. Ten findings, all in Section 7 (then 6) or in the wording. Real points: the old converse proof in Proposition 7.8 was wrong for type G2 and compared angles in two inner products (both already repaired in check 5); the product case of Theorem B needs the class of Lemma 7.4 to have uniformly nontrivial type (now Lemma 7.4(iii), by Neon's argument: l^2-sums, the Maurey-Pisier theorem, total variation 2); supports under quotients; the constant in (1.3). All repaired (answer SHA-256 `9dc228727840312ec380874ba27c0ccb2f2bbe5ccbb8c612be9cc327ee1b0e79`) |
| 10 | Referee check of the parts of the manuscript that are not in the blind proof, and one more read of Sections 3 and 4 (the text of check 5) | GPT-6.2 Astra | referee check | first line: "VERDICT: CORRECT WITH REPAIRS". Lemma 2.2 from Yao's Corollary 3.6: PROVED. Proposition 2.4: PROVED. Corollary 1.1 with the exponent eta: PROVED. Sections 3 and 4: PROVED; weakest step the fold lemma, which holds. Section 7 (then 6): Theorem B follows on the quoted inputs. Real points: (a) in the published proof of de la Salle's Theorem 5.4 the step "by symmetry" gives right invariance for the reflected measures, so the measures must be symmetric; Astra showed that symmetric witnesses always exist (now Remark 7.10, proof checked by hand by the Claude Fable 5.2 agent and by a Claude Opus 5.5 agent); (b) a sign in the sl_2-triples of the rewritten proof of Proposition 7.8 (repaired: F = -theta X); (c) a bound written as a full operator norm in Proposition 4.1(a) (repaired); (d) wording of the abstract and of the history. All repaired (answer SHA-256 `ed039113c62f90f6cf5f9255378e3de051572c7c893271f6bf44d0cf01e0153a`) |
| 10a | Referee check of the passages written after checks 9 and 10 (Lemma 7.4(iii), Remark 7.10, the converse in Proposition 7.8, the display of Section 4.1) and of the new Section 6 and the new scope sentences | GPT-6.2 Astra; Claude Opus 5.5 | referee check; line read | first line: "VERDICT: CORRECT WITH REPAIRS". Section 6: PROVED (every hypothesis of Proposition 2.4 met; nothing of the model proof lost); Lemma 7.4(iii): PROVED; converse in Proposition 7.8: PROVED; Section 4.1: PROVED. Remark 7.10: proved after two additions, now made (for non-cocompact lattices the measures m_n^(0) need not be finitely supported, and the dual identity holds by absolute convergence, de la Salle's Lemma 5.6; carried measures versus closed supports, by an index shift). Real points on wording: the attribution of Theorem C was narrowed to what Yao states (base point 0, some exponent); the lists of inputs were made consistent; for E = C the exponent 1/4 needs the scalar directional exponent 1/2 (Plancherel). Slips: theorem letters (fixed by reordering), "three features", the wording of the scalar remark, the clause of de la Salle's Theorem 5.11 used for products. All repaired. The Claude Opus 5.5 agent had read the same four passages line by line before (no error) and checked each of Astra's points (agreed) (answer SHA-256 `5204238c19dbe96648056b3a498c243e5a620084a60f0cf232755fbe96e3c80f`) |

"Proves too much" tests (checks 2 and 7): for E = l^1 only the finite Fourier input fails, and Remark 8.2 shows that the estimate
is false there; for E = C the exponent eta is at most 1/16, below the sharp value 1/3; the lower bound on the frequencies that psi
provides is used exactly in the fold lemma, and if psi(0) were not 0 the constant functions would prevent any decay.

## B. Corollary 1.1 and Theorem B (groups and lattices)

| # | Check | Model | Kind | Result |
|---|---|---|---|---|
| 11 | Deduction of the group theorem from the two compact estimates, against the texts of de Laat and de la Salle 2015 and de la Salle 2019 (an earlier write-up of the deduction) | GPT-6.2 Astra | check | correct with changes. It found that the centre of the universal cover of Sp_4(R) is Z x Z/2. A sentence in the published proof of Lemma 6.5 of de Laat and de la Salle 2015 says "cyclic"; the conclusion of that lemma stays true, because the property passes to every quotient |
| 12 | The same deduction; the centre; the list of the groups of type B2 and BC2 | Claude Opus 5.5 | check | confirmed; the kernel of SU(2) x R -> U(2) and the preimage of {+I, -I} computed by hand |
| 13 | The transfer to lattices: which stability of the class the proof of de la Salle's Theorem 5.4 needs (Bochner L^2, and duals at the step "by symmetry") | Claude Opus 5.5, with a blind Neon call that did not finish | own derivation | the class defined by the two Hoelder bounds is stable under both operations (Lemma 7.4 of the paper); the class {T_p <= M} is not stable under duals with the same constant, so the paper applies de la Salle's theorem to the larger class |
| 14 | Corollary 1.1, Lemma 7.4, Lemma 7.5, Remark 7.6, Proposition 7.8 in the paper | Claude Fable 5.2 (check 5), GPT-6.2 Astra (check 10) | line read, referee check | see checks 5 and 10 |

NOT checked by us: Yao's own proof of his Theorem 5.4 (Sections 4 and 5 of the preprint); it is NOT used, since Theorem C
(Section 6 of the paper, checks 20 to 24) takes its place. Also not checked: the details of the two-step Sp_4 case that Section
3.3 of de la Salle 2019 leaves to the reader; Theorem B assumes them.

## B2. Theorem C (the latitude estimate on S^2; for base point 0 and some exponent it is Yao's Theorem 5.4)

| # | Check | Model | Kind | Result |
|---|---|---|---|---|
| 20 | Observation that the latitude operator has no fold in height and azimuth coordinates (mixed derivative (1 - delta^2) Q^(-3/2) > 0), checked by computer algebra | Claude Fable 5.2 | own derivation | right; it became the question of check 21 |
| 21 | Proof of the latitude estimate from the statement, the directional estimate (Proposition 2.4) as a tool and Yao's Sections 2 and 3; told not to read or use Yao's Sections 4 and 5 | GPT-6.2 Astra | author (blind to Yao's proof) | a complete proof with exponent eps/2, by a polar axis for each pair of small caps (no poles, no tangencies) and a linearization on input intervals of length N^(-1/2) (answer SHA-256 `1978791f256dcebe60b3366e4a856c2c9ca8c4d479f15beb8a088180d2e255a5`) |
| 22 | Line-by-line read of the proof of check 21, every formula by computer algebra | Claude Fable 5.2 | line read | every step PROVED; no error; weakest step the remainder bound (it costs half of the exponent) |
| 23 | Hostile line-by-line check of the proof of check 21 by a third model family | Gemini 4 Neon | line check | "PROVED WITH REPAIRS", "no mathematical errors anywhere in the proof". Seven points, none a mathematical error: state |delta| <= 3/4 and b in C^1 in the band lemma; let the remainder operators act on the band subspace, where they are bounded; the ranges of the multipliers P_K; the density argument; the restriction h <= 1; the constant at other base points; joint measurability. For E = C the proof gives 1/4 (with the scalar directional exponent 1/2), below the sharp 1/2 (Legendre polynomials); for l^1 the norm is 2 (answer SHA-256 `894ab16fe3f5d2f93c5879c1ba52d81746aa6e5ec59195c1e8bc9c3f3ce529fd`) |
| 24 | Second line-by-line read of the proof of check 21 (before reading check 23); judgement of each point of check 23; Section 6 of the paper written from the proof with all seven points built in | Claude Opus 5.5 | line read; author of Section 6 | no error; all seven points agreed; Section 6 differs from the proof only by these repairs and by a density argument on L^2(I; L^2(T;E)) in place of continuous functions |
| 25 | The formulas of Section 6: the four forms of Q, the derivatives of Theta, the kernel formula on 20000 points generated from the definition, the bound Q >= 49/128 | computer (`scripts/latitude_check.py`) | exact and numerical | exact identities hold; largest numerical error 8e-13; the bound 49/128 is attained at the corners |


## C. Earlier proofs of the same estimate (not reproduced in the paper)

| # | Check | Model | Kind | Result |
|---|---|---|---|---|
| 15 | The estimate isolated as the missing step for the symplectic case; two longer proofs (slope-averaged frequency packets; a cutoff at the mixed coefficient). Both use Yao's parabolic partition (his Lemma 4.4) in addition | GPT-6.2 Sol (a second research session of this project) | author | two proofs on paper |
| 16 | Both longer proofs compared, step by step | GPT-6.2 Astra | check | both proved; shared steps valid; wording slips only |
| 17 | Hostile line-by-line read of the longer manuscript | GPT-6.2 Astra | line check | proof complete, taking Yao's Theorem 2.2 and Lemma 4.4 as cited |
| 18 | The decisive slope-averaging step, in isolation | Gemini 4 Neon | check | correct; it also gave l^1 counterexamples to the step, as expected |
| 19 | The shared steps of the two longer proofs; exact symbolic checks of their expansions | Claude Opus 5.5 | check | valid |

The three proofs rest on one mechanism: at the fold, the cutoff to the degenerate direction is an integral of translations whose
phase and translation carry the same bilinear form, so the finite Fourier estimate applies again.

## D. Searches for earlier work

Six searches (five by GPT-6.2 Sol, one by Claude Opus 5.5 with direct queries), the last one after the proof of Theorem C. No
earlier proof of Theorem A, of Theorem B for the groups of type B2 and BC2, or of a second proof of the latitude estimate was
found. See `NOVELTY.md`. A consistency check of these files against the manuscript by GPT-6.2 Sol (32 points, mostly numbers and
wording) was read by the Claude Opus 5.5 agent; the points it agreed with are repaired (answer SHA-256
`add2e4da40890d0fb14f35951a2f471ecca8bf2f50de23e255521815101b7be6`).

## E. What a reader should check first

1. The two-step Sp_4 argument of de la Salle 2019, Section 3.3 (a published sketch).
2. Lemma 2.2 and Proposition 2.4 of the paper (the only place where the type of the space enters), and the parts of Yao's
   Section 3 behind them.
3. Lemma 4.4 of the paper (the fold), the new step of Theorem A.
4. Lemma 6.3 of the paper (one frequency band on the sphere), the main step of Theorem C.

## F. Our own estimate of the chance that the statements are true

Theorem A: about 96 percent. Reasons: two independent blind proofs (GPT-6.2 Astra, Gemini 4 Neon), each read line by line by
models of the other families; further line-by-line reads of the main proof and referee reads of the manuscript; an exact check
of the geometry. Against this: every checker is an AI model, and all proofs share one input, Section 3 of Yao's preprint, which is
two days old (our readers re-derived it).
Theorem C: about 95 percent. One proof (GPT-6.2 Astra), read line by line by two Claude agents and by Gemini 4 Neon, with an exact
check of the formulas; it rests on the same input as Theorem A.
Theorem B: about 88 percent. It needs in addition the two-step Sp_4 argument that de la Salle's paper leaves to the reader, and
the lattice step with the repairs of Remark 7.10. The agents that judged the model answers gave 86 to 88 percent; GPT-6.2 Astra
as referee of an earlier text gave 95 percent. We report the lower numbers.
