# The statements in full, every definition, and what each statement rests on

This file describes the results of `paper.tex` (version of 26 November 2026) without reference to conventions. Section and
theorem numbers are those of `paper.pdf` (60 pages). Every external input used in the manuscript is a published, refereed result
(no unrefereed preprint is used as an input). An accompanying Lean 4 project (`lean/`, 5,225 lines, 89 exported theorems,
verified by `lake build` and `leanchecker` with zero `sorry` and standard axioms only) machine-checks the core geometric, fold,
freezing, and Littlewood--Paley H\"older engine of Sections 3--5 parameterized over explicit structured hypotheses; Sections 2,
6, 7, and 8 are paper proofs only. No professional mathematician has refereed the manuscript.

## 1. The four statements

**Theorem A (the SU(2) estimate; proved in the paper, Sections 2 to 4).** Let $1<p\le 2$, $1\le M<\infty$ and
$\psi\in C_c^\infty(\mathbb R\setminus\{0\})$. Let $A,q$ be a fixed choice of the constants of Corollary 2.6 for the class
$\mathcal C_{p,M}=\{E: T_p(E)\le M\}$ (constructed via Yao's base-$A$ digit method from Bourgain's theorem), put
$\varepsilon=\log(1/q)/\log A\in(0,\frac12)$ (non-effective), and set $\eta=\tfrac18\min\{1,\varepsilon\}=\tfrac18\varepsilon$.
There is $C<\infty$, depending only on $p,M,\psi$, such that

$$\|P_R S_0\|_{L^2(\mathrm{SU}(2);E)\to L^2(\mathrm{SU}(2);E)}\ \le\ C\,R^{-\eta}$$

for every $R\ge 1$ and every complex Banach space $E$ with $T_p(E)\le M$.

**Corollary 1.1 (H\"older form; proved in the paper, Section 5).** For $1<p\le2$ and $1\le M<\infty$ there is $C<\infty$ such that

$$\|S_\theta-S_{\theta'}\|_{L^2(\mathrm{SU}(2);E)\to L^2(\mathrm{SU}(2);E)}\ \le\ C\,d_{\mathbb T}(\theta,\theta')^{\eta}$$

for all angles $\theta,\theta'\in\mathbb T$ and every complex Banach space $E$ with $T_p(E)\le M$, with the same $\eta$. Here
$d_{\mathbb T}$ is the distance on the circle $\mathbb T=\mathbb R/2\pi\mathbb Z$.

**Theorem B (groups and lattices; proved in the paper, Sections 7 and 8).** Let $G$ be a connected real Lie group whose Lie
algebra is simple and has real rank at least 2 (the centre of $G$ may be infinite). Let $\Gamma$ be a lattice in $G$. Let
$1<p\le2$ and $1\le M<\infty$. Then $G$ and $\Gamma$ have de la Salle's property $(*_{\mathcal C_{p,M}})$ (Definition 7.1). In
particular $G$ and $\Gamma$ have strong Banach property (T) with respect to every class of complex Banach spaces of uniformly
nontrivial type. The same holds for the finite products of higher rank groups considered in de la Salle's Theorem 5.11 and for
their lattices (Corollary 8.16).

**Theorem C (the latitude estimate; for $\delta_0=0$ and some exponent it is Yao's Theorem 5.4; our proof in the paper, Section 6).**
Let $1<p\le2$ and $1\le M<\infty$, and let $\varepsilon\in(0,\frac12)$ be as in Theorem A. There is $C<\infty$ such that

$$\|T_\delta-T_{\delta_0}\|_{L^2(S^2;E)\to L^2(S^2;E)}\ \le\ C\,|\delta-\delta_0|^{\varepsilon/2}$$

for every complex Banach space $E$ with $T_p(E)\le M$, every $\delta_0\in[-\frac12,\frac12]$ and every $\delta\in[-1,1]$.

Our new content comprises:
1. Theorem A and Corollary 1.1 (supplying the groups of restricted root type $B_2$ and $BC_2$ in Theorem B);
2. the short fold-free proof of Theorem C from Proposition 2.10 (for $\delta_0=0$ and some exponent, the statement and first proof
   are Yao's Theorem 5.4);
3. the self-contained proof in Section 2 of Yao's base-$A$ digit-expansion and bilinear-shift estimates directly from Bourgain's
   1982 theorem (eliminating all unrefereed preprints as inputs); and
4. the complete self-contained proof in Section 8 of two-step strong property $(*_{\mathcal D})$ for $\mathrm{Sp}_4(\mathbb R)$,
   $\widetilde{\mathrm{Sp}}_4(\mathbb R)$, and all higher rank connected simple real Lie groups (filling in the sketch in
   de la Salle 2019, Section 3.3, proving the equivariant $\mathrm{SU}(2)$ H\"older bounds directly via Gaussian-norm Fell
   absorption, and repairing minor slips in de Laat--de la Salle 2015 Lemma 6.5 and de la Salle 2019 Lemma 4.1).

For groups whose Lie algebra contains $\mathfrak{sl}_3(\mathbb R)$, Yao's Theorem 5.4 combined with de la Salle's criterion
already gives Theorem B; that part is due to Yao, not ours.

## 2. Every definition

**Banach spaces and type.** All Banach spaces are complex. For $1\le p\le 2$, $T_p(E)$ is the least number $T$ with

$$\Bigl(\mathbb E\,\bigl\|\textstyle\sum_{j=1}^n\varepsilon_jx_j\bigr\|^2\Bigr)^{1/2}\le T\Bigl(\textstyle\sum_{j=1}^n\|x_j\|^p\Bigr)^{1/p}$$

for all finite families $x_1,\dots,x_n\in E$; the $\varepsilon_j$ are independent random signs, each $+1$ or $-1$ with
probability $1/2$ (Yao, Definition 2.1). A class of Banach spaces has *uniformly nontrivial type* (Yao: "type $>1$") if there are
$p>1$ and $M<\infty$ with $T_p(E)\le M$ for every $E$ in the class. Hilbert spaces and all spaces $L^r$ with $1<r<\infty$ have
nontrivial type; $\ell^1$ does not.

**The group SU(2) and the Bochner space.** $\mathrm{SU}(2)$ is the group of complex $2\times2$ unitary matrices of determinant 1,
with its Haar probability measure. $L^2(\mathrm{SU}(2);E)$ is the space of (classes of) strongly measurable functions
$f:\mathrm{SU}(2)\to E$ with $\int\|f\|^2<\infty$. The left regular representation is $(\lambda(g)f)(x)=f(g^{-1}x)$; each
$\lambda(g)$ is an isometry of $L^2(\mathrm{SU}(2);E)$.

**The operators $S_\theta$.** Put

$$d_\alpha=\begin{pmatrix}e^{i\alpha}&0\\0&e^{-i\alpha}\end{pmatrix},\qquad
u_\theta=\frac1{\sqrt2}\begin{pmatrix}e^{i\theta}&-1\\1&e^{-i\theta}\end{pmatrix},\qquad
S_\theta=\frac1{2\pi}\int_0^{2\pi}\lambda(d_\alpha u_\theta d_{-\alpha})\,d\alpha .$$

So $S_\theta$ averages $\lambda(g)$ over the circle $\{g\in\mathrm{SU}(2): g_{11}=e^{i\theta}/\sqrt2\}$, which is one conjugacy
class of the diagonal subgroup acting by conjugation. This is the operator $S_\theta$ of de la Salle (Acta Math. 2019,
introduction, before Theorem 1.5) and of de Laat and de la Salle (Proc. LMS 2015, Section 3).

**The frequency multipliers $P_R$.** The map $\theta\mapsto\lambda(d_\theta)$ is a representation of the circle. For an integer
$m$, $\Pi_m=\frac1{2\pi}\int_0^{2\pi}e^{-im\theta}\lambda(d_\theta)\,d\theta$ is the projection on the functions of frequency
$m$ for this circle action. For $\psi\in C_c^\infty(\mathbb R\setminus\{0\})$ (smooth, compact support that does not contain 0)
and $R\ge1$, $P_R=\sum_{m}\psi(m/R)\,\Pi_m$. The operators $P_R$ are bounded uniformly in $R$ and $E$ and commute with $S_0$.

**The operators $T_\delta$ (Theorems B and C).** For $\delta\in[-1,1]$, $T_\delta$ maps a function $f$ on the unit sphere
$S^2\subset\mathbb R^3$ to the function whose value at $x$ is the average of $f$ over the circle $\{y\in S^2:\langle x,y\rangle
=\delta\}$ (normalized arc length; $T_{\pm1}f(x)=f(\pm x)$). Theorem C gives $\|T_\delta-T_{\delta_0}\|\le C|\delta-\delta_0|^{\varepsilon/2}$
on $L^2(S^2;E)$ for all $|\delta_0|\le\frac12$, $|\delta|\le 1$, and $E\in\mathcal C_{p,M}$.

**Lie groups.** A real Lie algebra $\mathfrak g$ is *simple* if it is not abelian and has no ideal other than $0$ and
$\mathfrak g$. Its *real rank* is the dimension of a maximal abelian subspace whose elements act on $\mathfrak g$ by real
diagonalizable maps. The nonzero joint eigenvalues of such a subspace are the *restricted roots*; they form a root system. A
*lattice* in $G$ is a discrete subgroup $\Gamma$ such that $G/\Gamma$ has finite invariant measure. Examples of rank 2:
$\mathrm{SL}_3(\mathbb R)$ (type $A_2$), $\mathrm{Sp}_4(\mathbb R)$ (type $B_2=C_2$), with the lattices
$\mathrm{SL}_3(\mathbb Z)$ and $\mathrm{Sp}_4(\mathbb Z)$.

**Length functions, two-step representations, property $(*_{\mathcal E})$** (de la Salle 2019, Definition 1.2 and the text before
Theorem 1.4). A length function on a locally compact group $G$ is a function $\ell:G\to[0,\infty)$ that is bounded on compact
sets, with $\ell(g^{-1})=\ell(g)$ and $\ell(gh)\le\ell(g)+\ell(h)$. A two-step representation is $(X_0,X_1,X_2,\pi_0,\pi_1)$:
Banach spaces $X_i$ and strongly continuous maps $\pi_i:G\to B(X_i,X_{i+1})$ with $\pi_1(gg')\pi_0(g'')=\pi_1(g)\pi_0(g'g'')$;
then $\pi(gg')=\pi_1(g)\pi_0(g')$ is well defined. The pair $(G,\ell)$ has $(*_{\mathcal E})$ if there are $s,t,C>0$ and
probability measures $m_n$ supported in $\{\ell\le n\}$ such that for every two-step representation with $X_1\in\mathcal E$ and
$\|\pi_i(g)\|\le Le^{s\ell(g)}$ there is $P\in B(X_0,X_2)$ with $\|\pi(m_n)-P\|\le CL^2e^{-tn}$ and
$\lim_n\|\pi(\delta_g m_n\delta_{g'})-\pi(m_n)\|=0$ for all $g,g'$. $G$ has $(*_{\mathcal E})$ if $(G,\ell)$ has it for every
length function.

**Strong Banach property (T)** (de la Salle 2016, Definition 1.1; Yao, Definition 1.1). $G$ has strong Banach property (T) with
respect to a class $\mathcal E$ if for every length function $\ell$ there is a sequence $(m_n)$ of compactly supported symmetric
Borel measures on $G$ such that for every $E\in\mathcal E$ there is $t>0$ with: every strongly continuous representation $\pi$ of
$G$ on $E$ with $\|\pi(g)\|\le Le^{t\ell(g)}$ has a bounded projection $P_\pi$ on the invariant vectors with
$\|\pi(m_n)-P_\pi\|\to0$. Property $(*_{\mathcal E})$ implies this property.

## 3. What each statement rests on

| Statement | Proved in the paper | External inputs not proved in the paper | Status of external inputs |
|---|---|---|---|
| Theorem A | yes (Sections 2--4); core §§3--4 engine also machine-checked in Lean 4 (`lean/`) | Bourgain, Pacific J. Math. **101** (1982), no. 2, 255--262, Theorem 1, eq. (3) | **Published, refereed** (zero unrefereed preprints) |
| Corollary 1.1 | yes (Section 5); also machine-checked in Lean 4 (`lean/BanachT/Holder.lean`) | Theorem A | as Theorem A |
| Theorem C | yes (Section 6) | Proposition 2.10 of the paper, hence only Bourgain (1982) | **Published, refereed** (NOT Yao's Theorem 5.4) |
| Theorem B | yes (Sections 7--8: Theorems 8.11, 8.15, Corollary 8.16) | Corollary 1.1; Theorem C; de la Salle, Acta Math. **223** (2019): Lemmas 2.1, 2.6, 2.8, 3.1, 3.4, Section 3.1 / Remark 3.7 ($\mathrm{SL}_3(\mathbb R)$), Theorem 1.4 (non-Archimedean factors in products), and Section 5 (lattice undistortedness and induction, building on LMR 2000 and Guichardet--Wigner 1978); Knapp Theorem 6.31 (global Cartan diffeomorphism); Humphreys Section 18 (Serre's presentation); Pisier (1973) & Maurey--Pisier (1976) (for non-Archimedean factors in products) | **100% published, refereed** (zero unrefereed preprints; Section 3.3 of de la Salle 2019 is now proved in full in Section 8) |

The complete list of cited results, with exact source and status, is in `CITED.md`.

## 4. Exact scope of the Lean 4 formalization (`lean/`)

The accompanying Lean 4 project (`lean/`, 5,225 lines, `leanprover/lean4:v4.34.1`, `autoImplicit = false`) compiles cleanly with
`lake build` (8,928 jobs, 0 errors, 0 warnings, 0 `sorry`), passes `lake env leanchecker BanachT` (exit code 0), and all 89
exported theorems checked in `lean/Check/Axioms.lean` depend solely on `[propext, Classical.choice, Quot.sound]` (zero
`sorry`/`admit`/`axiom`/`native_decide`/`unsafe`/`implemented_by`/`extern`).

- **Concretely proved from scratch in Lean 4:**
  - All Section 3 pointwise and differential geometry (`lean/BanachT/Geometry.lean`, 1,391 lines): $\mathrm{SU}(2)$ matrices &
    commutation, torus coordinates, incidence branches, Jacobian $\sqrt{D}$, exact `HasDerivAt`/`deriv` partials and mixed
    derivatives $D^{-3/2}$ and $\kappa D^{-3/2}$, $I^2$ bounds, and the double-FTC $O(\ell^3)$ freezing remainder.
  - All Section 4 core analytical engine (`lean/BanachT/ScalesAndFold.lean`, 3,030 lines): scale/exponent inequalities, geometric
    sums, $J\times J$ block Cauchy--Schwarz, Bochner $L^2$ Minkowski and Weierstrass $M$-test, `lem_freeze`, `lem_rect`,
    `lem_fold`, `prop_pieces_a`, `prop_pieces_b`, `theorem_A_T_sigma`, and `theorem_A`.
  - All Section 5 circle-commutation and dyadic Littlewood--Paley H\"older deduction (`lean/BanachT/Holder.lean`, 699 lines):
    `circleDist`, $S_\theta = R_\theta S_0$, `dyadic_LP_split_tsum`, `corollary_holder`, `theorem_A_implies_holder`, and
    end-to-end `bourgain_to_holder`.
- **Parameterized via explicit structured hypotheses (NOT axioms):** `DirectionalBourgainInput` (Section 2 Proposition 2.10),
  `TorusTranslationSpace`, `AwayFoldDecomp`, `DyadicBandSplit`, `CircleLittlewoodPaley` (torus and circle Fourier multiplier
  spaces), and `hred` in `theorem_A` (Section 3 Haar product measure & localization Lemma 3.4).
- **Paper proofs only (not yet formalized in Lean 4):** Section 2 (derivation of Proposition 2.10 from Bourgain 1982),
  Section 6 (Theorem C latitude estimate), and Sections 7--8 (Theorem B groups and lattices).

## 5. Which groups are new

Every simple real Lie algebra of real rank at least 2 contains a $\vartheta$-stable copy of $\mathfrak{sl}_3(\mathbb R)$ or of
$\mathfrak{sp}_4(\mathbb R)$ (Proposition 8.14; compare Margulis Proposition I.1.6.2). The algebras that contain no
$\mathfrak{sl}_3(\mathbb R)$ are exactly those of real rank 2 with restricted root system $B_2=C_2$ or $BC_2$ (Proposition 7.8).
For these, Theorem B requires the circle estimate (Corollary 1.1) together with the two-step $\mathrm{Sp}_4(\mathbb R)$ and
$\widetilde{\mathrm{Sp}}_4(\mathbb R)$ proof (Theorem 8.11). From the classification tables (audited in Remark 8.17; used for
orientation only, no proof depends on the list): $\mathfrak{so}(2,q)$ for $q\ge3$ (with
$\mathfrak{so}(2,3)\cong\mathfrak{sp}_4(\mathbb R)$), $\mathfrak{su}(2,q)$ for $q\ge2$, $\mathfrak{sp}(2,q)$ for $q\ge2$,
$\mathfrak{so}^*(8)$, $\mathfrak{so}^*(10)$, $\mathfrak e_{6(-14)}$, and $\mathfrak{sp}_4(\mathbb C)$ as a real Lie algebra
(two entries repeat: $\mathfrak{su}(2,2)\cong\mathfrak{so}(2,4)$ and $\mathfrak{so}^*(8)\cong\mathfrak{so}(2,6)$). The new
groups are all connected Lie groups with these Lie algebras, including the covers with infinite centre such as
$\widetilde{\mathrm{Sp}}_4(\mathbb R)$ (whose centre is $\mathbb Z\times\mathbb Z/2$, Remark 7.6 and Proposition 8.1(iii)),
and all their lattices, for example $\mathrm{Sp}_4(\mathbb Z)$.

## 6. What is not claimed

- Not the fixed-point conjecture of Bader, Furman, Gelander and Monod. T. de Laat and M. de la Salle proved it in 2023
  (arXiv:2303.01405, Theorems A and B), with the super-expander statement (Corollary C).
- Not the case of $\mathrm{SL}_3(\mathbb R)$, and not the groups whose Lie algebra contains $\mathfrak{sl}_3(\mathbb R)$: these are
  Yao's theorem, or Yao's Theorem 5.4 with de la Salle's criterion. Our Theorem C is a second proof of Yao's estimate; the
  statement and the first proof are Yao's.
- Not a complete machine-checked formalization of the entire manuscript: `lean/` machine-checks the core Sections 3--5 engine
  under explicit structured interfaces, while Sections 2, 6, 7, and 8 remain paper proofs only. No human mathematician has
  refereed this manuscript.
- No sharp or effective exponent. In the scalar case the best exponent is $1/3$; our non-effective $\eta=\varepsilon/8$ is
  strictly less than $1/16$ (Corollary 2.6, Remark 9.1).
- No statement for $\ell^1$-valued functions: there the norms of $P_RS_0$ stay bounded away from 0 as $R\to\infty$ for every
  nonzero $\psi$ (Remark 9.2), and $\|T_\delta-T_0\|=2$ for $\delta\ne0$ (Remark 6.4).
- No theorem about fixed points or expanders. Remark 7.9 of the paper names the arguments that should give them; they are not
  written out.
- No priority claim. The searches found no earlier proof. That is all they show.
