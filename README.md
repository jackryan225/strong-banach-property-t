# A conjugacy-circle estimate on SU(2), and strong Banach property (T) for real higher rank groups of type B2 and BC2

Orchestrated by Jack Ryan in collaboration with Claude Opus 5.5, Claude Fable 5.2, GPT-6.2 Astra, GPT-6.2 Sol, and Gemini 4 Neon. Paper proof, not machine-checked (preprint, not yet peer reviewed).

**The claim, exactly.** Every connected simple real Lie group of real rank at least 2 has strong Banach property (T) with respect
to every class of complex Banach spaces of uniformly nontrivial Rademacher type, and so does every lattice in such a group
(Theorem B). Our new part is one estimate on the compact group SU(2) (Theorem A below). It gives the groups whose restricted root
system has type B2 or BC2, for example Sp_4(R), its universal cover, SO_0(2,n) for n >= 3, and their lattices such as Sp_4(Z).
We also give a short new proof of the latitude estimate on the sphere S^2 (Theorem C). For base point 0 and some exponent, this
estimate is Theorem 5.4 of J. Yao; with Yao's own proof it is the basis of his theorem for SL_3(R).

**What the group theorem rests on.** Apart from refereed results that are cited (Bourgain's theorem, Margulis's structure
result, de Laat and de la Salle 2015, Maurey-Pisier; full list in Section 9 of the paper and in `CITED.md`), two inputs:
1. Section 3 of J. Yao, *Strong Banach property (T) for SL_3(R)*, arXiv:2611.30842 (a preprint of 23 November 2026; not
   refereed): his Corollary 3.6 (Bourgain's finite Fourier estimate in Yao's form), together with his Lemma 2.3 from Section 2.
   Our readers re-derived these parts line by line.
2. M. de la Salle, *Strong property (T) for higher rank lattices*, Acta Math. 223 (2019), Theorems 1.5 and 5.11, including
   Section 3.3 of that paper, where the case of Sp_4(R) and of its universal cover is a sketch ("We leave the details to the
   reader").

The group theorem does NOT rest on Yao's Theorem 5.4 or on anything else in his Sections 4 and 5: our Theorem C takes the place
of his Theorem 5.4. The latitude estimate (at base point 0, with some exponent) and strong Banach property (T) for SL_3(R) are
due to Yao.

**Status.** Paper proof. Not machine-checked. Preprint, not yet peer reviewed.

Rating on the scale of this project: 7 out of 10 (8 would be a major breakthrough, 6 a meaningful advance in a specialized
field). The method and the case of SL_3(R) are Yao's; our steps are the estimate for the remaining groups and a short proof of
the latitude estimate.

## The statements

Notation. For 1 <= p <= 2, T_p(E) is the Rademacher type-p constant of a complex Banach space E (second-moment form). On SU(2),
lambda is the left regular representation on the Bochner space L^2(SU(2);E), d_alpha = diag(e^{i alpha}, e^{-i alpha}), and
S_theta is the average of lambda(g) over the circle { g in SU(2) : g_11 = e^{i theta}/sqrt 2 }. For a smooth function psi with
compact support in R \ {0}, P_R = sum over integers m of psi(m/R) Pi_m, where Pi_m is the projection on frequency m for the
circle action theta -> lambda(d_theta). On the sphere S^2, T_delta averages a function over the circle { y : <x,y> = delta }.
Full definitions: `STATEMENT.md`.

**Theorem A (the SU(2) estimate).** Let 1 < p <= 2, 1 <= M < infinity and psi as above. There are C and eta > 0 such that

    || P_R S_0 ||  <=  C R^(-eta)        on L^2(SU(2);E),

for every R >= 1 and every complex Banach space E with T_p(E) <= M. One may take eta = (1/8) min{1, eps}, where
eps = log(1/q)/log A and A, q are the constants of Yao's Corollary 3.6 for the class {E : T_p(E) <= M}.

**Corollary (Hoelder form).** || S_theta - S_theta' || <= C dist(theta, theta')^eta on L^2(SU(2);E), for all angles theta, theta'
and all E with T_p(E) <= M.

**Theorem B (groups and lattices).** Let G be a connected real Lie group whose Lie algebra is simple of real rank at least 2 (the
centre of G may be infinite), and let Gamma be a lattice in G. For every 1 < p <= 2 and 1 <= M < infinity, G and Gamma have de la
Salle's property (*_E) for E = {E : T_p(E) <= M}. So they have strong Banach property (T) with respect to every class of complex
Banach spaces of uniformly nontrivial type. The same holds for the finite products of de la Salle's Theorem 5.11 and their
lattices.

**Theorem C (the latitude estimate; for delta0 = 0 and some exponent it is Yao's Theorem 5.4).** For 1 < p <= 2 and 1 <= M < infinity there is C with

    || T_delta - T_delta0 ||  <=  C |delta - delta0|^(eps/2)        on L^2(S^2;E),

for every E with T_p(E) <= M, every delta0 in [-1/2, 1/2] and every delta in [-1, 1] (eps as in Theorem A).

The Corollary implies condition (1.3) of de la Salle's Theorem 1.5; Theorem C at delta0 = 0 gives condition (1.4), and (1.5) with
n = 2. De la Salle's Theorem 1.5 turns these conditions into Theorem B for simple groups and their lattices, and his Theorem 5.11
gives the product case.

## What is new, and what is not

- New: Theorem A and its Corollary. They are the "S_theta half" of a conjecture that de la Salle states in *A duality
  operators/Banach spaces* (Ann. Inst. Fourier 76 (2026), Section 2.3), here in a form that is uniform on each class.
- New: Theorem B for the groups of real rank 2 with restricted root system B2 or BC2 (Lie algebras so(2,q) for q >= 3, su(2,q)
  and sp(2,q) for q >= 2, so*(8), so*(10), e_6(-14), sp_4(C)), for all connected groups with these Lie algebras, and for their
  lattices.
- New: a short proof of the latitude estimate (Theorem C). In height and azimuth coordinates the latitude operator has no fold
  (the mixed derivative of the azimuthal shift is (1 - delta^2) Q^(-3/2) > 0), and a polar axis chosen for each pair of small
  caps removes the poles and the tangencies. The proof uses only the tool of Theorem A. So the whole real case follows from one
  method, and Theorem B uses nothing from Sections 4 and 5 of Yao's preprint.
- Not ours: SL_3(R) (Yao's theorem), every group whose Lie algebra contains sl_3(R) (Yao's Theorem 5.4 with de la Salle's
  criterion), and the latitude estimate itself at base point 0 with some exponent (Yao's Theorem 5.4). Theorem C is a second
  proof, with the exponent eps/2 and at all base points |delta0| <= 1/2.
- Not claimed: the fixed-point conjecture of Bader, Furman, Gelander and Monod. T. de Laat and M. de la Salle proved it in 2023
  (arXiv:2303.01405), with the super-expander statement. Compared with those results, strong Banach property (T) covers
  representations of small exponential growth, spaces of nontrivial type that are not reflexive, and groups with infinite centre.
- De la Salle (Acta Math. 2019, introduction) called the real case for all spaces of nontrivial type "the main open problem on
  the subject". Two applications that he named there (fixed points on uniformly convex spaces, super-expanders) have since been
  proved by other methods.

## How the proofs work

Theorem A. A point of SU(2) has a height y in [-1,1] and two angles. In these coordinates S_0 is an integral over the input
height x whose kernel is a translation of the two angles by a vector Gamma(x,y). The mixed derivative of Gamma is
D^(-3/2) (kappa, 1) with D = 1 - x^2 - y^2 and kappa = (x + y - 1)/2. For an angular frequency (k,n), Yao's finite Fourier
estimate gives decay where n + kappa k is large. On the set n + kappa k = 0 (the fold) that argument gives nothing. There the
proof keeps the frequency cutoff as an integral of translations. Because kappa depends linearly on the output height, this
integral contains a second bilinear translation, of size R^(1/8), and Yao's estimate applies again (Lemma 4.4 of the paper).

Theorem C. On S^2, in height and azimuth coordinates about a suitable axis, T_delta is an integral over the input height t of
azimuthal translations by +-Theta(s,t). The mixed derivative of Theta is positive and bounded on small caps, so there is no fold.
On input intervals of length about N^(-1/2) the translation is linear in t up to a remainder that costs a bounded factor, and
the same directional estimate gives the decay N^(-eps/2) on the frequency band N <= |m| <= 4N (Lemma 6.3); a sum over dyadic
bands gives the Hoelder bound.

## Who checked what

All work is of 25 November 2026 (UTC). Details and file checksums: `CHECKS.md`.

| What | Who | Result |
|---|---|---|
| Proof of Theorem A, written blind (the model got the statement and Yao's text, no proof) | GPT-6.2 Astra (OpenAI) | a complete proof; the paper's Sections 2 to 4 follow it |
| Line-by-line reads of that proof | Claude Opus 5.5 (two readers), Claude Fable 5.2 | every step proved; no mathematical error; one surplus citation removed |
| Hostile line-by-line check of the same proof by a third model family | Gemini 4 Neon (Google) | "VERDICT: PROOF CORRECT": 24 steps, no error, no gap |
| A second, independent proof of Theorem A from the bare statement | Gemini 4 Neon | its own proof by another route, with a smaller exponent; read line by line by Claude (two readers) and by GPT-6.2 Astra: correct after the repair of one constant |
| Proof of Theorem C from the statement, the directional estimate (Proposition 2.4) and Yao's Sections 2 and 3 (told not to read or use his Sections 4 and 5) | GPT-6.2 Astra | a complete proof; Section 6 of the paper follows it |
| Line-by-line reads of that proof | Claude Fable 5.2 (with computer algebra), Claude Opus 5.5 | every step proved; no error |
| Hostile line-by-line check of the proof of Theorem C | Gemini 4 Neon | "PROVED WITH REPAIRS", "no mathematical errors"; seven points of wording and measure theory, all built into Section 6 |
| The manuscript: written from the blind proof, then read again line by line (the material now in Sections 2 to 5 and 7) | Claude Opus 5.5 (first text), Claude Fable 5.2 (second reader) | no mathematical error; wording repairs, see `CHECKS.md` |
| The manuscript itself: the parts that are not in the blind proof (Hoelder form, the class with duals, lattices, scope), and Sections 3 and 4 again | GPT-6.2 Astra (referee check); Gemini 4 Neon (hostile read of an earlier text) | both: "VERDICT: CORRECT WITH REPAIRS". No error in Sections 2 to 5. The repairs are in Section 7 and in the wording; all are made (list in `CHECKS.md`) |
| The passages written after these reports (Section 6 as written in the paper, the new scope sentences, Lemma 7.4(iii), Remark 7.10, the converse in Proposition 7.8, the display of Section 4.1) | GPT-6.2 Astra (referee check); Claude Opus 5.5 | "VERDICT: CORRECT WITH REPAIRS": Section 6 PROVED; Lemma 7.4(iii), Proposition 7.8 and Section 4.1 PROVED; Remark 7.10 needed two additions (non-cocompact lattices; closed supports), now made; the attribution to Yao was narrowed to what he states; all repairs made |
| Deduction of the group theorem from the two estimates | GPT-6.2 Astra, Claude Opus 5.5 | correct with changes; found that the centre of the universal cover of Sp_4(R) is Z x Z/2 (a published proof says "cyclic"; its conclusion stays true) |
| Yao's Lemma 2.3 (his Section 2) and his Section 3 (Proposition 3.5, Corollary 3.6, estimate (10)) | two Claude readers | re-derived line by line; no error found |
| Yao's own proof of his Theorem 5.4 | nobody here | not checked by us, and not used: Theorem C replaces it |
| The two-step Sp_4 case of de la Salle 2019, Section 3.3 | nobody here | a published sketch; we did not write out the details |
| Implications for famous open problems (Baum-Connes, expanders, Zimmer program, and others) | Claude, GPT-6.2 Astra, GPT-6.2 Sol, Gemini 4 Neon | none found |
| Earlier proofs, searches | see `CHECKS.md`, `NOVELTY.md` | no earlier proof found |

## Files

| File | Content |
|---|---|
| `paper.pdf`, `paper.tex` | the manuscript (compile with `tectonic paper.tex`) |
| `STATEMENT.md` | the statements, every definition, what each statement rests on, what is not claimed |
| `CHECKS.md` | every check, with the model, the kind of check and the result |
| `CITED.md` | every cited theorem with its source and its status (refereed or preprint) |
| `NOVELTY.md` | the searches for earlier work |
| `scripts/torus_geometry_check.py` | exact and numerical check of the formulas of Section 3 of the paper |
| `scripts/latitude_check.py` | exact and numerical check of the formulas of Section 6 of the paper |
| `scripts/hilbert_rate.py` | numerical check of the scalar rate R^(-1/3) (Remark 8.1; not used in any proof) |
| `SHA256SUMS` | checksums of the files above |
| `LICENSE` | CC BY 4.0 |

## Credit

Orchestrated by Jack Ryan in collaboration with Claude Opus 5.5, Claude Fable 5.2, GPT-6.2 Astra, GPT-6.2 Sol, and Gemini 4 Neon. Formalized in Lean 4: no statement of this work is
formalized; every proof is a paper proof.
