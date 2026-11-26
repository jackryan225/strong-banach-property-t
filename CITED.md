# Every cited theorem in `paper.tex`: exact source and status

"Refereed" means published in a refereed journal or book. "Preprint" means not refereed. "Used" means that a step of a proof in
the paper depends on it. "Context" means cited for history, method attribution, or scope only. Theorem and section numbers of our
paper are those of `paper.pdf` (version of 26 November 2026).

**Summary headline:** Every external input used in the proofs of Theorems A, B, and C (Sections A and B below) is a **published,
refereed** result. **Zero unrefereed preprints** are used as inputs: Section 2 proves Yao's base-$A$ digit-expansion and
bilinear-shift bounds directly from Bourgain's 1982 Hausdorff--Young theorem (removing both Yao's preprint and Liao's 2012 notes
as unproved inputs while crediting Yao for the digit method), and Section 8 writes out in full the two-step strong property (T)
proof for $\mathrm{Sp}_4(\mathbb R)$, $\widetilde{\mathrm{Sp}}_4(\mathbb R)$, and all higher rank connected simple real Lie
groups (removing the unwritten sketch caveat of de la Salle 2019, Section 3.3).

## A. Used in the proofs of Theorem A (the SU(2) estimate), Corollary 1.1 and Theorem C (the latitude estimate)

| # | Statement used | Exact source | Status | Where used |
|---|---|---|---|---|
| A1 | Hausdorff--Young inequality for $B$-convex Banach spaces on compact abelian groups: for every Banach space $Y$ of nontrivial Rademacher type, there exist $r \in (1,2]$ and $K < \infty$ such that $(\int_G \|\sum_{\gamma \in \widehat G} y_\gamma \gamma(g)\|_Y^2\,dg)^{1/2} \le K (\sum_{\gamma \in \widehat G} \|y_\gamma\|_Y^r)^{1/r}$ for every compact abelian group $G$ | J. Bourgain, *A Hausdorff--Young inequality for $B$-convex Banach spaces*, Pacific J. Math. **101** (1982), no. 2, 255--262, Theorem 1, equation (3) (verified verbatim against the 1982 PJM text) | REFEREED | Theorem 2.2 (uniform finite Fourier decay $\rho_A(E) \le C_B A^{-\eta_0}$ on $\mathcal C_{p,M}$), whence Proposition 2.5, Corollary 2.6, Proposition 2.7, Lemma 2.8, and Proposition 2.10 |
| A2 | Standard textbook analysis: definition of Rademacher type $T_p(E)$, density of trigonometric polynomials (Fej\'er means), Bochner integrals, Fubini, Minkowski, H\"older, Hahn--Banach, Plancherel on $\mathbb R$ | standard textbook facts | standard | throughout Sections 2--6 |

Note on attribution: The base-$A$ digit-expansion method and bilinear shift estimates proved self-containedly in Section 2
(Lemma 2.1, Lemma 2.4, Proposition 2.5, Corollary 2.6, Proposition 2.7, Lemma 2.8) are due to J. Yao, arXiv:2611.30842v1
(adapting Lafforgue 2009 and Liao 2014). In the 26 November 2026 version, all of these are proved from scratch in Section 2 from
A1 alone; Yao's preprint is cited for attribution and historical context only (Section C), NOT as an unproved input. Liao's 2012
expository notes (`arXiv:1212.4646`) are no longer cited anywhere in `paper.tex`.

## B. Used in the proof of Theorem B (groups and lattices)

| # | Statement used | Exact source | Status | Where used |
|---|---|---|---|---|
| B1 | Two-step representations, length functions, property $(*_{\mathcal E})$, strong continuity, weak-$*$ lower-semicontinuity of two-step pseudometrics and limits | M. de la Salle, *Strong property (T) for higher rank lattices*, Acta Math. **223** (2019), 151--193 (arXiv:1711.01900), Definition 1.2, Lemmas 2.1, 3.1, and 3.4 | REFEREED | Definition 7.1, Lemma 8.4, Proposition 8.9, Theorem 8.15 |
| B2 | Comparison of length functions (transfer of $(*_{\mathcal E})$ from a dominating length function) and finite products of groups with $(*_{\mathcal E})$ | de la Salle 2019, Lemmas 2.6 and 2.8 | REFEREED | Theorem 8.11, Theorem 8.15, Corollary 8.16 |
| B3 | Property $(*_{\Dcl})$ for $\mathrm{SL}_3(\mathbb R)$ from the latitude estimate on $S^2$ (with symmetric measures) | de la Salle 2019, Section 3.1 and Remark 3.7 (together with Theorem C of our paper) | REFEREED | Corollary 8.13 (connected groups with Lie algebra $\mathfrak{sl}_3(\mathbb R)$) |
| B4 | Property $(*_{\mathcal E})$ for non-Archimedean connected almost simple algebraic groups of split rank $\ge 2$ over local fields, for every class of uniformly nontrivial type | de la Salle 2019, Theorem 1.4 (resting on V. Lafforgue, J. Topol. Anal. **1** (2009), 191--206, and B. Liao, J. Topol. Anal. **6** (2014), 75--105) | REFEREED | Corollary 8.16 (non-Archimedean factors in the product case only) |
| B5 | Lattice undistortedness and induction of $(*_{\Dcl})$ from $G$ to every lattice $\Gamma \subset G$ (for classes stable under $X \mapsto L^2(\Omega,\mu;X)$ and $X \mapsto X^*$, with symmetric measures) | de la Salle 2019, Theorems 5.1, 5.3, 5.4, Lemmas 5.2 and 5.6, and Remark 5.5 (building on A. Lubotzky, S. Mozes and M. S. Raghunathan, Publ. Math. IH\'ES **91** (2000), 5--53, and A. Guichardet and D. Wigner, Ann. Sci. \'Ec. Norm. Sup\'er. (4) **11** (1978), 277--292; stated in de la Salle 2019 for arbitrary higher rank products including positive-characteristic factors) | REFEREED | Corollary 8.16, Remark 7.10 (stability under $L^2$ and duals proved in Lemma 7.4(ii); existence of symmetric measures proved in Remark 7.10) |
| B6 | Property $(*_{\mathcal E})$ implies strong Banach property (T) | de la Salle 2019, Theorems 1.5 and 5.11; definition in M. de la Salle, Israel J. Math. **211** (2016), 105--145, Definition 1.1 | REFEREED | Section 7.1, Corollary 8.16 |
| B7 | Global Cartan diffeomorphism $K_G \times \mathfrak p \xrightarrow{\sim} G$ for a connected semisimple real Lie group | A. W. Knapp, *Lie Groups Beyond an Introduction*, 2nd ed., Birkh\"auser, 2002, Theorem 6.31 | REFEREED (book) | Proposition 8.14 (closedness of the rank-$2$ subgroup $R \subset G$, including infinite-center groups) |
| B8 | Classification of irreducible root systems and Serre's presentation theorem for split simple Lie algebras | J. E. Humphreys, *Introduction to Lie Algebras and Representation Theory*, Grad. Texts in Math. **9**, Springer, 1972, Section 18 (compare G. A. Margulis, *Discrete Subgroups of Semisimple Lie Groups*, Springer, 1991, Proposition I.1.6.2) | REFEREED (books) | Proposition 7.8, Proposition 8.14 (existence of a $\vartheta$-stable subalgebra $\mathfrak{sl}_3(\mathbb R)$ or $\mathfrak{sp}_4(\mathbb R)$) |
| B9 | Tables of restricted root systems of simple real Lie algebras (used for orientation and classification audit only; no proof of Theorems A, B, or C uses the tables) | S. Helgason, *Differential Geometry, Lie Groups, and Symmetric Spaces*, Academic Press, 1978, Chapter X, Table VI; A. W. Knapp (2002), Appendix C, Sections 3--4 | REFEREED (books) | after Proposition 7.8, and Remark 8.17 |
| B10 | A Banach space without nontrivial Rademacher type contains $\ell^1_n$ uniformly (equivalently, nontrivial type $\iff$ $B$-convexity) | G. Pisier, *Sur les espaces de Banach qui ne contiennent pas uniform\'ement $\ell^1_n$*, C. R. Acad. Sci. Paris S\'er. A-B **277** (1973), A991--A994; B. Maurey and G. Pisier, *S\'eries de variables al\'eatoires vectorielles ind\'ependantes et propri\'et\'es g\'eom\'etriques des espaces de Banach*, Studia Math. **58** (1976), no. 1, 45--90 | REFEREED | Lemma 7.4(iii) (for non-Archimedean factors in the product case of Theorem B), and noted in Theorem 2.2 |

Note on what is **no longer** an external input: Section 8 of `paper.tex` proves completely from scratch the two-step strong
property $(*_{\Dcl})$ for $\widetilde{\mathrm{Sp}}_4(\mathbb R)$ and $\mathrm{Sp}_4(\mathbb R)$ (Theorem 8.11), the
equivariant $\mathrm{SU}(2)$ H\"older bounds via Gaussian-norm Fell absorption (Proposition 8.3), the explicit Cartan identities
in $\widetilde{\mathrm{Sp}}_4(\mathbb R)$ (Propositions 8.6 and 8.7), the functoriality under quotients and finite normal
extensions (Lemma 8.12, repairing the cyclic-center slip in the proof of de Laat--de la Salle 2015, Lemma 6.5), and the descent to
all connected simple real Lie groups of higher rank (Proposition 8.14 and Theorem 8.15, repairing the omitted factor $c$ in
de la Salle 2019, Lemma 4.1). Accordingly, de la Salle 2019 Section 3.3 and Lemma 4.1, de la Salle 2016 Proposition 2.8, and the
one-space $\mathrm{Sp}_4$ results of de Laat--de la Salle 2015 are cited only for comparison/attribution, NOT as unproved inputs.

## C. Cited for credit, comparison, or context only (no proof in the paper depends on them)

| # | Statement | Exact source | Status |
|---|---|---|---|
| C1 | Base-$A$ digit method for bilinear shifts (our Section 2 proves it from Bourgain 1982); latitude estimate at $\delta_0=0$ (our Theorem C gives a short new proof); strong Banach property (T) for $\mathrm{SL}_3(\mathbb R)$ | J. Yao, *Strong Banach property (T) for $\mathrm{SL}_3(\mathbb R)$*, arXiv:2611.30842v1 (23 November 2026) | preprint (cited for priority, method attribution, and history only; NOT used as an unproved input) |
| C2 | Strong property (T); the case of $\mathrm{SL}_3$ | V. Lafforgue, Duke Math. J. **143** (2008), 559--602 | REFEREED |
| C3 | Banach strong (T) over non-Archimedean local fields | V. Lafforgue, J. Topol. Anal. **1** (2009), 191--206; B. Liao, J. Topol. Anal. **6** (2014), 75--105 | REFEREED (also behind B4) |
| C4 | Strong property (T) for real higher rank simple Lie groups (Hilbert spaces and $\mathcal E_{10}$); one-space $\mathrm{Sp}_4$ arguments and $\log\|\mathrm{Ad}(g)\|$ device | T. de Laat and M. de la Salle, Proc. London Math. Soc. (3) **111** (2015), 936--966 (arXiv:1401.3611) | REFEREED |
| C5 | Towards strong Banach property (T) for $\mathrm{SL}_3(\mathbb R)$ | M. de la Salle, Israel J. Math. **211** (2016), 105--145 (arXiv:1307.2475) | REFEREED |
| C6 | Real case with all spaces of nontrivial type called "the main open problem on the subject"; recorded open again | de la Salle 2019, introduction; J. L\'ecureux, M. de la Salle and S. Witzel, Ann. Sci. \'Ec. Norm. Sup\'er. (4) **57** (2024), 1371--1444 | REFEREED |
| C7 | H\"older bounds for $T_\delta$ and $S_\theta$ conjectured for all spaces of nontrivial type | M. de la Salle, *A duality operators/Banach spaces*, Ann. Inst. Fourier (Grenoble) **76** (2026), no. 3, 1119--1161 (arXiv:2101.07666), Section 2.3 | REFEREED |
| C8 | Fixed-point conjecture of BFGM, and its solution for finite center and uniformly convex / superreflexive spaces (with super-expanders) | U. Bader, A. Furman, T. Gelander and N. Monod, Acta Math. **198** (2007), 57--105; I. Oppenheim, Invent. Math. **234** (2023), 893--930; T. de Laat and M. de la Salle, arXiv:2303.01405 (version 3, 2026), accepted in Ann. of Math. | REFEREED / accepted (NOT claimed by us) |
| C9 | Usual consequences of strong Banach (T) (fixed points for small exponential growth, expanders) | Lafforgue 2008, 2009; de Laat and de la Salle 2015, Section 7 | REFEREED (mentioned in Remark 7.9; no theorem stated) |
| C10 | Scalar exponent $1/3$ and absence of decay for $\ell^1$ (Remarks 9.1 and 9.2) | our own arguments and numerical check (`scripts/hilbert_rate.py`) | ours; not used in any proof |

## Summary

- **Zero unrefereed preprints** are used as inputs anywhere in the manuscript.
- **Theorem A, Corollary 1.1, and Theorem C** rest solely on Bourgain's published Hausdorff--Young theorem (1982, Theorem 1, eq. (3)) and standard analysis.
- **Theorem B** rests in addition solely on published, refereed theorems: de la Salle 2019 (Lemmas 2.1, 2.6, 2.8, 3.1, 3.4; Section 3.1 for $\mathrm{SL}_3(\mathbb R)$; Theorem 1.4 for non-Archimedean factors; Section 5 for lattice induction, building on LMR 2000 and Guichardet--Wigner 1978), Knapp Theorem 6.31, Humphreys Section 18, and Pisier 1973 / Maurey--Pisier 1976 (for non-Archimedean factors in products). The two-step $\mathrm{Sp}_4(\mathbb R)/\widetilde{\mathrm{Sp}}_4(\mathbb R)$ proof sketched in de la Salle 2019 Section 3.3 is proved in full in Section 8.
