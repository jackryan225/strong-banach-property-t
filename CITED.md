# Every cited theorem in `paper.tex`: exact source and status

"Refereed" means published in a refereed journal or book. "Preprint" means not refereed. "Used" means that a step of a proof in
the paper depends on it. "Context" means cited for history or scope only. Theorem and section numbers of our paper are those of
`paper.pdf`.

## A. Used in the proofs of Theorem A (the SU(2) estimate), Corollary 1.1 and Theorem C (the latitude estimate)

| # | Statement used | Exact source | Status | Where used |
|---|---|---|---|---|
| A1 | Definition of the Rademacher type constant T_p(E) (second moment) | J. Yao, arXiv:2611.30842v1 (23 Nov 2026), Definition 2.1 | preprint (a standard definition) | Section 1.1 |
| A2 | Uniform decay of the finite Fourier transforms, rho_A(E) <= C A^(-eta), on every class of type > 1 | J. Bourgain, Pacific J. Math. 101 (1982), 255-262, Theorem 1; in this form: B. Liao, arXiv:1212.4646, Corollary 2.2; quoted as Yao, Theorem 2.2 | Bourgain: REFEREED; Liao's notes: preprint (expository, 2012); Yao: preprint | inside Lemma 2.2, through Yao's Corollary 3.6 |
| A3 | T_p does not increase on closed subspaces of L^2(Omega;E) (Yao states it also for rho_A; the paper uses only T_p) | Yao, Lemma 2.3 | preprint; the proof is Fubini and Minkowski's inequality (re-derived by our readers) | Lemma 2.1; X = L^2(T^2;E) stays in the class |
| A4 | Digit-method bound for the operators T_{N,beta} | Yao, Proposition 3.5 | preprint (re-derived line by line by two Claude readers) | behind Corollary 3.6 |
| A5 | \|\|T_{N,beta} g\|\| <= C q^N \|\|g\|\| uniformly on the class, for beta Delta <= delta Lambda_N | Yao, Corollary 3.6 | preprint (re-derived as A4) | Lemma 2.2; the constants A, q, delta; eps = log(1/q)/log A |
| A6 | Estimate (10): \|\|A_{R,c} h\|\| <= C M^(-eps) \|\|h\|\| for h in L^2([0,1]; B_Delta(E)), aM <= \|R\| <= bM, Delta <= delta \|R\| | Yao, estimate (10) inside the proof of Theorem 3.7 | preprint; our paper derives it from A5 in Section 2 ("How estimate (10) follows from Corollary 3.6"), so only numbered statements of the preprint are used | Lemma 2.2, then Proposition 2.4 |
| A7 | Density of trigonometric polynomials (Fejer means), Bochner integrals, Fubini, Minkowski's inequality | standard textbook facts | standard | throughout |

NOT used for Theorem A or Theorem C: Yao's Lemma 3.4 (it enters only inside the proof of his Proposition 3.5), Lemma 4.4 (parabolic
partition), Theorem 4.6 and Theorem 5.4. The statement of Yao's Theorem 3.7 is also not used: it restricts the variable t to
bounded intervals, and our transference needs the whole line, which estimate (10) gives.

## B. Used in the proof of Theorem B (groups and lattices)

| # | Statement used | Exact source | Status | Where used |
|---|---|---|---|---|
| B1 | Latitude estimate \|\|T_delta - T_0\|\| <= C \|delta\|^alpha_1 on L^2(S^2;E) with alpha_1 = eps/2 <= 1/4, uniformly on each class {T_p <= M} | Theorem C of our paper at delta0 = 0 (Section 6), whose proof uses only Proposition 2.4, hence A1-A7. For base point 0 and some exponent, the statement is Yao's Theorem 5.4 | ours (paper proof; its inputs are those of Theorem A). Yao's Theorem 5.4 (preprint) is cited for the statement and for priority, and is NOT used | Lemma 7.4(i) (inclusion of the class in the class of Definition 7.3); proof of Theorem B in Section 7.2: conditions (1.4) and (1.5) with n = 2 |
| B2 | Two-step representations, length functions, property (*_E) | M. de la Salle, Strong property (T) for higher rank lattices, Acta Math. 223 (2019), 151-193, arXiv:1711.01900, Definition 1.2 and the text before Theorem 1.4 | REFEREED | Definition 7.1 |
| B3 | Criterion: if g contains sp_4 and (1.3), (1.4) hold on the class, or g contains sl_{3n-3} and (1.5) holds, then G and every lattice have (*_E), hence strong (T) with respect to E | de la Salle 2019, Theorem 1.5; product version Theorem 5.11 | REFEREED. Caveat: the building blocks Sp_4(R) and its universal cover are in Section 3.3, a sketch ("We leave the details to the reader") | Theorem 7.2, proof of Theorem B |
| B4 | The transfer to lattices needs the class to be stable under X -> L^2(Omega,mu;X) | de la Salle 2019, Theorem 5.4, Remark 5.5, Remark 5.10 | REFEREED | Lemma 7.4(ii) |
| B5 | Right invariance "by symmetry" through the dual maps pi(g^{-1})^*, whose middle space is X_1^* | de la Salle 2019, proof of Theorem 5.4 | REFEREED. Two points of that proof are made explicit in our paper: the class must be stable under duals (we apply the theorem to such a class, Lemma 7.4(ii)); and the step needs symmetric measures, which always exist (Remark 7.10, with proof) | Lemma 7.4(ii), Remark 7.10 |
| B6 | Reduction: a higher rank simple group that contains a group locally isomorphic to a group with (*_E) has (*_E) | de la Salle 2019, Section 4 and Remark 4.2; T. de Laat and M. de la Salle, Proc. London Math. Soc. (3) 111 (2015), 936-966, arXiv:1401.3611, Section 6.2 | REFEREED | Remark 7.7 |
| B7 | The one-space arguments for Sp_4(R) and its universal cover under the two compact conditions | de Laat and de la Salle 2015, Theorems 4.2 and 5.1, Propositions 6.2 and 6.3 | REFEREED | Remark 7.7 (they are behind Section 3.3 of de la Salle 2019) |
| B8 | Groups locally isomorphic to Sp_4(R) | de Laat and de la Salle 2015, Lemmas 6.4 and 6.5 | REFEREED. The PROOF of Lemma 6.5 says that the centre of the universal cover of Sp_4(R) is cyclic. It is Z x Z/2. The conclusion of the lemma stays true: our Lemma 7.5 passes (*_E) to every quotient | Remark 7.6 |
| B9 | Every simple real Lie algebra of real rank >= 2 contains sl_3(R) or sp_4(R) | G. A. Margulis, Discrete Subgroups of Semisimple Lie Groups, Springer 1991, Proposition I.1.6.2; also stated in de la Salle 2019, introduction | REFEREED (book) | proof of Theorem B in Section 7.2; cited for comparison after the proof of Proposition 7.8 |
| B10 | Tables of restricted root systems (the list of the algebras of type B2 and BC2) | S. Helgason, Differential Geometry, Lie Groups, and Symmetric Spaces (1978), Chapter X, Table VI; A. W. Knapp, Lie Groups Beyond an Introduction, 2nd ed. (2002), Appendix C | REFEREED (books). The list in the paper was compiled from the classification by the agents and was not compared with the printed tables; no proof uses it | after Proposition 7.8 |
| B12 | A Banach space without nontrivial type contains the spaces l^1_n uniformly | B. Maurey and G. Pisier, Studia Math. 58 (1976), 45-90 (also G. Pisier, C. R. Acad. Sci. Paris 277 (1973), 991-994) | REFEREED. The bibliographic data were written from memory by the agent and were not compared with the journal in this session | Lemma 7.4(iii): the class of Lemma 7.4 has uniformly nontrivial type; used only for the product case of Theorem B |
| B11 | (*_E) implies strong Banach (T) in the sense of the usual definition | de la Salle 2019, Theorems 1.5 and 5.11; definition: M. de la Salle, Israel J. Math. 211 (2016), 105-145, Definition 1.1 | REFEREED | Section 7.1 |

## C. Cited for context only (no proof in the paper depends on them)

| # | Statement | Exact source | Status |
|---|---|---|---|
| C1 | Strong property (T); the case of SL_3 | V. Lafforgue, Duke Math. J. 143 (2008), 559-602 | REFEREED |
| C2 | Banach strong (T), non-Archimedean SL_3 | V. Lafforgue, J. Topol. Anal. 1 (2009), 191-206 | REFEREED |
| C3 | Non-Archimedean groups of split rank >= 2, all spaces of nontrivial type | B. Liao, J. Topol. Anal. 6 (2014), 75-105 | REFEREED |
| C4 | Non-Archimedean lattices, all spaces of nontrivial type | de la Salle 2019, Theorem 1.4 | REFEREED |
| C5 | The real case for all spaces of nontrivial type is "the main open problem on the subject" | de la Salle 2019, introduction | REFEREED |
| C6 | The question recorded as open | J. Lecureux, M. de la Salle and S. Witzel, Ann. Sci. Ec. Norm. Super. (4) 57 (2024), 1371-1444 | REFEREED |
| C7 | Hoelder bounds for T_delta and S_theta conjectured for all spaces of nontrivial type | M. de la Salle, A duality operators/Banach spaces, Ann. Inst. Fourier 76 (2026), no. 3, 1119-1161, arXiv:2101.07666, Section 2.3 | REFEREED |
| C8 | Strong Banach (T) for SL_3(R), all classes of type > 1 | Yao, Theorem 1.2 | preprint |
| C9 | The fixed-point conjecture | U. Bader, A. Furman, T. Gelander and N. Monod, Acta Math. 198 (2007), 57-105, Conjecture 1.6 | REFEREED |
| C10 | Proof of that conjecture (finite centre, super-reflexive spaces); super-expanders | T. de Laat and M. de la Salle, arXiv:2303.01405 (version 3, 2026), Theorems A and B, Corollary C | accepted in Ann. of Math. according to the arXiv text; NOT claimed by us |
| C11 | Banach property (T) for SL_n(Z), super-reflexive spaces | I. Oppenheim, Invent. Math. 234 (2023), 893-930 | REFEREED |
| C12 | The usual consequences of strong Banach (T) (fixed points for small growth, expanders) | Lafforgue 2008, 2009; de Laat and de la Salle 2015, Section 7 | REFEREED; the arguments are not written out in our paper, and Remark 7.9 states no theorem |
| C13 | The scalar exponent 1/3 and the absence of decay for l^1 (Remarks 8.1 and 8.2) | our own arguments (sketched in the remarks) and a numerical check (`scripts/hilbert_rate.py`) | ours; paper level; not used in any proof |

## Summary

- Theorem A depends on ONE source that is not refereed: Yao's preprint, Section 3 (Corollary 3.6 with Proposition 3.5) and
  Lemma 2.3. Our readers re-derived these parts line by line. It also depends on Bourgain's theorem, which is refereed.
- Theorem C (the latitude estimate) depends on the same inputs as Theorem A and on nothing else from Yao's preprint.
- Theorem B depends in addition on de la Salle 2019, Theorem 1.5
  (refereed; its Sp_4 building block is a published sketch). It does NOT depend on Yao's Theorem 5.4.
