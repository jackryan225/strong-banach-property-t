# The statements in full, every definition, and what each statement rests on

This file describes the results of `paper.tex` (version of 25 November 2026) without reference to conventions. Section and
theorem numbers are those of the paper. All proofs are paper proofs. Nothing here is machine-checked. No professional
mathematician has refereed the manuscript.

## 1. The four statements

**Theorem A (the SU(2) estimate; proved in the paper, Sections 2 to 4).** Let $1<p\le 2$, $1\le M<\infty$ and
$\psi\in C_c^\infty(\mathbb R\setminus\{0\})$. There are $C<\infty$ and $\eta>0$, depending only on $p$, $M$, $\psi$, such that

$$\|P_R S_0\|_{L^2(\mathrm{SU}(2);E)\to L^2(\mathrm{SU}(2);E)}\ \le\ C\,R^{-\eta}$$

for every $R\ge 1$ and every complex Banach space $E$ with $T_p(E)\le M$. One may take $\eta=\tfrac18\min\{1,\varepsilon\}$ with
$\varepsilon=\log(1/q)/\log A$, where $A$ and $q$ are the constants of Corollary 3.6 of Yao's preprint for the class
$\{E: T_p(E)\le M\}$.

**Corollary 1.1 (Hoelder form; proved in the paper, Section 5).** For $1<p\le2$ and $1\le M<\infty$ there is $C$ such that

$$\|S_\theta-S_{\theta'}\|_{L^2(\mathrm{SU}(2);E)\to L^2(\mathrm{SU}(2);E)}\ \le\ C\,d(\theta,\theta')^{\eta}$$

for all angles $\theta,\theta'$ and every complex Banach space $E$ with $T_p(E)\le M$, with the same $\eta$. Here $d$ is the
distance on the circle $\mathbb R/2\pi\mathbb Z$.

**Theorem B (groups and lattices).** Let $G$ be a connected real
Lie group whose Lie algebra is simple and has real rank at least 2 (the centre of $G$ may be infinite). Let $\Gamma$ be a
lattice in $G$. Let $1<p\le2$ and $1\le M<\infty$. Then $G$ and $\Gamma$ have de la Salle's property $(*_{\mathcal E})$ for the
class $\mathcal E=\{E: T_p(E)\le M\}$. In particular $G$ and $\Gamma$ have strong Banach property (T) with respect to every class
of complex Banach spaces of uniformly nontrivial type. The same holds for the finite products of higher rank groups of
de la Salle's Theorem 5.11 and for their lattices.

**Theorem C (the latitude estimate; for $\delta_0=0$ and some exponent it is Yao's Theorem 5.4; our proof in the paper, Section 6).** Let $1<p\le2$ and
$1\le M<\infty$, and let $\varepsilon$ be as in Theorem A. There is $C<\infty$ such that

$$\|T_\delta-T_{\delta_0}\|_{L^2(S^2;E)\to L^2(S^2;E)}\ \le\ C\,|\delta-\delta_0|^{\varepsilon/2}$$

for every complex Banach space $E$ with $T_p(E)\le M$, every $\delta_0\in[-\frac12,\frac12]$ and every $\delta\in[-1,1]$.

Our new part is Theorem A with Corollary 1.1. In Theorem B it supplies the groups whose restricted root system has type $B_2$ or
$BC_2$. For the groups whose Lie algebra contains $\mathfrak{sl}_3(\mathbb R)$, the paper combines Theorem C with the second case
of de la Salle's Theorem 1.5; Yao's Theorem 5.4 already gives the same conclusion through that criterion, so that part is Yao's,
not ours. Our second new part is the proof of Theorem C from Proposition 2.4: from Yao's preprint the proof of Theorem B uses
only Lemma 2.3 and Corollary 3.6, and not his Sections 4 and 5. Theorem C at $\delta_0=0$, with some exponent, is Yao's statement.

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
=\delta\}$ (normalized arc length; $T_{\pm1}f(x)=f(\pm x)$). Yao's Theorem 5.4 states: for every class of uniformly nontrivial
type there are $C$ and $\alpha_1\in(0,\frac12]$ with $\|T_\delta-T_0\|\le C|\delta|^{\alpha_1}$ on $L^2(S^2;E)$ for all
$\delta\in[-1,1]$ and all $E$ in the class. Theorem C is this statement (with $\alpha_1=\varepsilon/2$, and also at base points
$|\delta_0|\le\frac12$).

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
$\|\pi(m_n)-P_\pi\|\to0$. De la Salle's Theorems 1.5 and 5.11 state that $(*_{\mathcal E})$ implies this property.

## 3. What each statement rests on

| Statement | Proved in the paper | Inputs of the proof | Status of the inputs |
|---|---|---|---|
| Theorem A | yes (Sections 2 to 4) | Yao, arXiv:2611.30842: Lemma 2.3 and Corollary 3.6 (through Proposition 3.5); Bourgain's theorem (Pacific J. Math. 1982) in the finite Fourier form (Liao, arXiv:1212.4646, Corollary 2.2) | Yao: preprint, not refereed (these parts were re-derived line by line by our readers); Bourgain: refereed |
| Corollary 1.1 | yes (Section 5) | Theorem A | as Theorem A |
| Theorem C | yes (Section 6) | Proposition 2.4 of the paper, hence the same inputs as Theorem A; NOT Yao's Theorem 5.4 | as Theorem A |
| Theorem B | deduction in Section 7 | Corollary 1.1; Theorem C; de la Salle, Acta Math. 223 (2019), Theorems 1.5 and 5.11, with its Section 3.3 (the case of $\mathrm{Sp}_4(\mathbb R)$ and of its universal cover: "We leave the details to the reader"), Section 4 and Remark 4.2, Section 5 and Remark 5.5; de Laat and de la Salle, Proc. LMS 111 (2015), Section 6.2 (reduction), with Theorems 4.2 and 5.1 and Propositions 6.2 and 6.3 behind the $\mathrm{Sp}_4$ sketch; Margulis, Proposition I.1.6.2; for the product case only, the Maurey-Pisier theorem (Studia Math. 1976) | de la Salle 2019 and de Laat-de la Salle 2015: refereed, but Section 3.3 of the 2019 paper is a sketch; Margulis: refereed book; Maurey-Pisier: refereed |

The paper derives estimate (10) of Yao's proof of his Theorem 3.7 from his Corollary 3.6 in a few lines (Section 2), so Theorem A
rests on numbered statements of the preprint only. For Theorem B the paper adds two points to the published proof of de la Salle's
transfer to lattices: the class of spaces must be stable under duals (Lemma 7.4), and the measures must be symmetric, which can
always be arranged (Remark 7.10). The proofs of Theorems A and C do not use Yao's Lemma 4.4, Theorem 4.6 or Theorem 5.4, so no
part of Theorem B uses Sections 4 and 5 of Yao's preprint. The complete list of cited results, with source and status, is in `CITED.md`.

## 4. Which groups are new

Every simple real Lie algebra of real rank at least 2 contains a copy of $\mathfrak{sl}_3(\mathbb R)$ or of
$\mathfrak{sp}_4(\mathbb R)$ (Margulis). If it contains $\mathfrak{sl}_3(\mathbb R)$, the proof of Theorem B uses Theorem C at
$\delta_0=0$ (Yao's Theorem 5.4 gives a prior route to the same conclusion) and the second case of de la Salle's Theorem 1.5 (with $n=2$). The algebras that contain no $\mathfrak{sl}_3(\mathbb R)$ are
exactly those of real rank 2 with restricted root system $B_2=C_2$ or $BC_2$ (paper, Proposition 7.8). For these, de la Salle's
criterion needs the circle condition (1.3), which is Corollary 1.1. From the classification tables (used for orientation only, no
proof depends on the list): $\mathfrak{so}(2,q)$ for $q\ge3$ (with $\mathfrak{so}(2,3)\cong\mathfrak{sp}_4(\mathbb R)$),
$\mathfrak{su}(2,q)$ for $q\ge2$, $\mathfrak{sp}(2,q)$ for $q\ge2$, $\mathfrak{so}^*(8)$, $\mathfrak{so}^*(10)$,
$\mathfrak e_{6(-14)}$, and $\mathfrak{sp}_4(\mathbb C)$ as a real Lie algebra (two entries repeat:
$\mathfrak{su}(2,2)\cong\mathfrak{so}(2,4)$ and $\mathfrak{so}^*(8)\cong\mathfrak{so}(2,6)$). The new groups are all connected Lie groups with
these Lie algebras, for example $\mathrm{Sp}_4(\mathbb R)$, its universal cover (whose centre is $\mathbb Z\times\mathbb Z/2$,
an infinite group) and $\mathrm{SO}_0(2,n)$ for $n\ge3$, and all their lattices, for example $\mathrm{Sp}_4(\mathbb Z)$.

## 5. What is not claimed

- Not the fixed-point conjecture of Bader, Furman, Gelander and Monod. T. de Laat and M. de la Salle proved it in 2023
  (arXiv:2303.01405, Theorems A and B), with the super-expander statement (Corollary C).
- Not the case of $\mathrm{SL}_3(\mathbb R)$, and not the groups whose Lie algebra contains $\mathfrak{sl}_3(\mathbb R)$: these are
  Yao's theorem, or Yao's Theorem 5.4 with de la Salle's criterion. Our Theorem C is a second proof of Yao's estimate; the
  statement and the first proof are Yao's.
- Theorem B is unconditional only in this sense: it uses Yao's Lemma 2.3 and Corollary 3.6 from an unrefereed preprint
  (re-derived line by line by our readers) and the published inputs listed above, among them de la Salle 2019, whose Section 3.3
  is a sketch. Nobody has refereed this manuscript.
- No sharp exponent. In the scalar case the best exponent is $1/3$; our $\eta$ is at most $1/16$.
- No statement for $\ell^1$-valued functions: there the norms of $P_RS_0$ stay bounded away from 0 as $R\to\infty$ for every
  nonzero $\psi$ (paper, Remark 8.2), and $\|T_\delta-T_0\|=2$ for $\delta\ne0$ (Remark 6.4).
- No theorem about fixed points or expanders. Remark 7.9 of the paper names the arguments that should give them; they are not
  written out.
- No priority claim. The searches found no earlier proof. That is all they show.
