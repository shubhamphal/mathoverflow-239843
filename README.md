# mathoverflow-239843: Effective Descent of Modules for 1-Truncated Cosimplicial Commutative Algebras

A complete Lean 4 and Mathlib formalization addressing [MathOverflow Question 239843](https://mathoverflow.net/questions/239843) (*"When does effective descent of modules hold?"*, posed by `js21` on May 26, 2016), together with an accompanying self-contained 33-page AMS paper ([`paper/mathoverflow_239843.pdf`](paper/mathoverflow_239843.pdf), LaTeX source [`paper/mathoverflow_239843.tex`](paper/mathoverflow_239843.tex)).

## Mathematical Summary

Let $A$ be a commutative ring and let $B_\bullet : \Delta_{\le 1} \to \mathrm{CAlg}_A$ be a $1$-truncated cosimplicial commutative $A$-algebra, specified by commutative $A$-algebras $B_0, B_1$, coface $A$-algebra homomorphisms $d^0, d^1 : B_0 \to B_1$, and a codegeneracy $A$-algebra homomorphism $s^0 : B_1 \to B_0$ satisfying $s^0 \circ d^0 = s^0 \circ d^1 = \mathrm{id}_{B_0}$ (using the covariant convention on $\Delta_{\le 1}$ so that cocartesian $B_\bullet$-modules model the $1$-truncated homotopy limit $\lim_{[n] \in \Delta_{\le 1}} \mathrm{Mod}_{B_n}$ with global sections as equalizer right adjoint $a_*$). The pullback functor $a^* : \mathrm{Mod}_A \to \mathrm{Mod}^c_{B_\bullet}$, $(a^* P)_n = P \otimes_A B_n$, is left adjoint to $a_* M_\bullet = \{x \in M_0 : d^0_M(x) = d^1_M(x)\}$, and $B_\bullet$ satisfies *effective descent* when $a^*$ is an equivalence of categories (with no degree-$2$ cocycle datum).

From six Mathlib imports, [`Mathoverflow239843.lean`](Mathoverflow239843.lean) proves:

1. **Adjunction and universal pure-exact difference necessity (Section 2).** Effective descent is equivalent to both $\eta$ and $\varepsilon$ being natural isomorphisms and to $a_*$ being an equivalence, and implies `PureExactDifference B`: universal injectivity (purity) of $\iota : A \to B_0$ together with bijectivity of $\overline{\delta} : B_0 / \mathrm{im}(\iota) \to \ker(s^0)$ induced by $\delta = d^1 - d^0$ (proved via an explicit rank-$2$ upper-triangular shear cocartesian module). Consequently, the canonical multiplication $B_0 \otimes_A B_0 \to B_1$, $x \otimes y \mapsto d^0(x) d^1(y)$, is surjective, and $\eta$ is an isomorphism.
2. **Pure descent and $1$-truncated restriction factorization (Section 3).** Formalizing full Grothendieck coaction descent data $\mathrm{Desc}(B_0/A)$ and the Joyal-Tierney / Mesablishvili pure-descent theorem (via Pontryagin character modules), $B_\bullet$ satisfies effective descent if and only if $\iota : A \to B_0$ is pure and the restriction functor $R_{B_\bullet} : \mathrm{Desc}(B_0/A) \to \mathrm{Mod}^c_{B_\bullet}$ is an equivalence.
3. **Complete $0$-coskeleton criterion and non-isomorphic witnesses (Section 4).** For $B_\bullet = \mathrm{cosk}_0(B_0/A) = (B_0 \rightrightarrows B_0 \otimes_A B_0)$ and $Q = B_0 / \mathrm{im}(\iota)$, effective descent is equivalent to `PureExactDifference` and to $\iota$ being pure with $Q \otimes_A Q = 0$ (equivalently, $\iota$ is a pure ring epimorphism, where the missing $2$-cocycle condition holds automatically). This collapses to bijectivity of $\iota$ whenever $B_0$ is module-finite over $A$ (ruling out $A \times A$ and $A[\varepsilon]/(\varepsilon^2)$ for every nonzero $A$), whenever $Q$ is $A$-projective, whenever $A$ is a field, or whenever $A$ is a domain and $B_0$ is $A$-flat; yet effective descent holds for the split non-flat extension $\mathbb{Z} \to \mathbb{Z} \oplus \mathbb{Q}/\mathbb{Z}$ ($d^0 = d^1$) and for a faithfully flat non-isomorphic square-zero extension $A \to A \oplus M$ over $A = \mathbb{Z}[X_0, X_1, \dots]/(X_0^2, X_1^2, \dots)$ with $M = \mathrm{colim}(A \xrightarrow{x_0} A \xrightarrow{x_1} \dots)$ and $d^0 \ne d^1$.
4. **Complete finite-dimensional classification over arbitrary fields (Section 5).** For any field $k$ (perfect or imperfect) and $\dim_k B_0 < \infty$, effective descent is equivalent to `PureExactDifference`, and to the triple of linear-algebraic conditions $\dim_k B_1 < \infty$, $\ker(d^1 - d^0) = k \cdot 1_{B_0}$, and $\dim_k B_1 + 1 = 2 \dim_k B_0$ (proved via Jacobson-radical filtration, Wedderburn-Artin semisimple decomposition, nilpotent right-ideal transport triangularization, and descent from an algebraic closure). Moreover, $B_0$ necessarily admits a $k$-rational maximal ideal $B_0/\mathfrak{m} \cong k$, and if $B_0$ is local then $B_1$ is local as well.
5. **Sharp failure of `PureExactDifference` sufficiency in infinite dimension (Section 6).** Over every nonzero commutative ring $A$ (in every characteristic), the divided-power first-order neighborhood $\Gamma_A(t) \rightrightarrows \Gamma_A(t)[\varepsilon]/(\varepsilon^2)$ satisfies `PureExactDifference` and fails effective descent; over every nonzero $\mathbb{Q}$-algebra $A$, the polynomial first-order jet algebra $A[t] \rightrightarrows A[t][\varepsilon]/(\varepsilon^2) \cong (A[t] \otimes_A A[t])/(1 \otimes t - t \otimes 1)^2$ likewise satisfies `PureExactDifference` and fails effective descent, witnessed by the rank-$1$ connection $d + dt$ with zero flat sections.
6. **Non-coskeletal positive families: augmented cones and finite digraphs (Section 7).** For every augmented commutative $A$-algebra $(B_0, \rho : B_0 \to A)$, the fiber-product cone $\mathcal{C}(B_0, \rho) = (B_0 \rightrightarrows B_0 \times_\rho B_0)$ satisfies effective descent (specializing to $A[t]$ at $\mathrm{ev}_0$, every trivial square-zero extension $A \oplus N$, and every product $A \times R$). For every finite vertex set $V$, directed edge set $E \subseteq V \times V$, and nonzero commutative ring $A$, the digraph algebra $\mathcal{D}_A(V, E) = (A^V \rightrightarrows A^V \times A^E)$ satisfies effective descent if and only if $(V, E)$ is an oriented spanning tree (an undirected simple tree on nonempty $V$ with $|V| = |E| + 1$ and arbitrary orientation on each edge).

## Repository Layout

- [`Mathoverflow239843.lean`](Mathoverflow239843.lean) -- Complete single-file Lean 4 library (zero `sorry`, zero warnings under `mathlibStandardSet`, standard axioms `propext`, `Classical.choice`, `Quot.sound` only).
- [`Challenge.lean`](Challenge.lean), [`Solution.lean`](Solution.lean), [`comparator.json`](comparator.json) -- Challenge/solution interface and configuration for independent kernel verification with [`leanprover/comparator`](https://github.com/leanprover/comparator) (`enable_nanoda: true`, 112 entries covering all 111 public theorems -- including all 34 primary theorems -- and `DividedPowerPoly.ext`).
- [`paper/mathoverflow_239843.pdf`](paper/mathoverflow_239843.pdf), [`paper/mathoverflow_239843.tex`](paper/mathoverflow_239843.tex) -- Self-contained 33-page AMS paper aligned 1-to-1 with the Lean declarations.
- [`formalization.yaml`](formalization.yaml) -- Palomar `v0.4` metadata manifest (suitable for submission via <https://submit.palomar-registry.org/>).
- [`lakefile.toml`](lakefile.toml), [`lean-toolchain`](lean-toolchain), [`lake-manifest.json`](lake-manifest.json) -- Reproducible Lake build configuration pinned to `leanprover/lean4:v4.35.0-rc2` and Mathlib `v4.35.0-rc2`.
- [`docbuild/`](docbuild/) -- Companion `doc-gen4` API documentation build configuration.
- [`scripts/`](scripts/), [`test/`](test/), [`.github/workflows/`](.github/workflows/) -- Automated source hygiene, manifest validation, comparator verification, and CI workflows.

## Main Declarations

| Declaration | Kind | Paper | Summary |
| :--- | :--- | :--- | :--- |
| [`Mathoverflow239843.DeltaLe1`](Mathoverflow239843.lean#L134) | `abbrev` | Section 2 | Full subcategory of the simplex category on the objects [0] and [1]. |
| [`Mathoverflow239843.TruncCosimplicialAlg`](Mathoverflow239843.lean#L199) | `structure` | Section 2 | 1-truncated cosimplicial commutative A-algebra B on DeltaLe1. |
| [`Mathoverflow239843.TruncCosimplicialAlg.ofMaps`](Mathoverflow239843.lean#L317) | `def` | Section 2 | Constructor building a 1-truncated cosimplicial A-algebra from (d^0, d^1, s^0). |
| [`Mathoverflow239843.CocartMod`](Mathoverflow239843.lean#L385) | `structure` | Section 2 | Cocartesian B-module on DeltaLe1 with bijective linearizations along every morphism. |
| [`Mathoverflow239843.instCategoryCocartMod`](Mathoverflow239843.lean#L440) | `instance` | Section 2 | Category instance on CocartMod B. |
| [`Mathoverflow239843.CocartMod.ofMaps`](Mathoverflow239843.lean#L768) | `def` | Section 2 | Constructor building a cocartesian B-module from semilinear transition maps (d^0_M, d^1_M, s^0_M). |
| [`Mathoverflow239843.pullbackFunctor`](Mathoverflow239843.lean#L1013) | `def` | Section 2 | Pullback functor a^* : Mod_A -> CocartMod B sending P to n |-> P (x)_A B_n. |
| [`Mathoverflow239843.globalSectionsSubmodule`](Mathoverflow239843.lean#L1033) | `def` | Section 2 | Equalizer A-submodule a_* M = {x in M_0 : d^0_M x = d^1_M x} of global sections. |
| [`Mathoverflow239843.globalSectionsFunctor`](Mathoverflow239843.lean#L1056) | `def` | Section 2 | Global sections functor a_* : CocartMod B -> Mod_A. |
| [`Mathoverflow239843.descentUnit`](Mathoverflow239843.lean#L1092) | `def` | Section 2 | Adjunction unit eta : id_{Mod_A} -> a_* . a^*. |
| [`Mathoverflow239843.descentCounit`](Mathoverflow239843.lean#L1206) | `def` | Section 2 | Adjunction counit varepsilon : a^* . a_* -> id_{CocartMod B}. |
| [`Mathoverflow239843.descentAdjunction`](Mathoverflow239843.lean#L1240) | `def` | Section 2 | Pullback/global-sections adjunction a^* -| a_*. |
| [`Mathoverflow239843.EffectiveDescent`](Mathoverflow239843.lean#L1251) | `def` | Section 2 | Effective descent predicate: a^* : Mod_A -> CocartMod B is an equivalence of categories. |
| [`Mathoverflow239843.effectiveDescent_iff_unit_counit_isIso`](Mathoverflow239843.lean#L1256) | `theorem` | Theorem 2.1 | Effective descent holds iff both the unit eta and the counit varepsilon are natural isomorphisms. |
| [`Mathoverflow239843.effectiveDescent_iff_globalSections_isEquivalence`](Mathoverflow239843.lean#L1265) | `theorem` | Theorem 2.1 | Effective descent holds iff the global sections functor a_* is an equivalence of categories. |
| [`Mathoverflow239843.UniversallyInjective`](Mathoverflow239843.lean#L1280) | `def` | Section 2 | Universal injectivity (purity) of an A-linear map under all base changes P (x)_A -. |
| [`Mathoverflow239843.AlgUniversallyInjective`](Mathoverflow239843.lean#L1285) | `def` | Section 2 | Universal injectivity (purity) of the structure map iota : A -> B_0. |
| [`Mathoverflow239843.augIdeal`](Mathoverflow239843.lean#L1288) | `def` | Section 2 | Codegeneracy augmentation kernel I = ker(s^0 : B_1 -> B_0). |
| [`Mathoverflow239843.diffMap`](Mathoverflow239843.lean#L1291) | `def` | Section 2 | Coface difference map delta = d^1 - d^0 : B_0 -> B_1. |
| [`Mathoverflow239843.diffToAug`](Mathoverflow239843.lean#L1298) | `def` | Section 2 | Coface difference map delta : B_0 -> I factored into I = ker(s^0). |
| [`Mathoverflow239843.quotDiffToAug`](Mathoverflow239843.lean#L1306) | `def` | Section 2 | Induced A-linear map bar{delta} : B_0 / im(iota) -> I = ker(s^0). |
| [`Mathoverflow239843.canonicalMul`](Mathoverflow239843.lean#L1311) | `def` | Section 2 | Canonical multiplication map B_0 (x)_A B_0 -> B_1 sending x (x) y to d^0(x) d^1(y). |
| [`Mathoverflow239843.PureExactDifference`](Mathoverflow239843.lean#L1317) | `def` | Section 2 | Universal pure-exact difference condition: iota is pure and bar{delta} : B_0/im(iota) -> ker(s^0) is bijective. |
| [`Mathoverflow239843.unit_isIso_iff_universallyExact`](Mathoverflow239843.lean#L1403) | `theorem` | Theorem 2.2 | The unit eta is a natural isomorphism iff 0 -> A -> B_0 ->^{d^1 - d^0} B_1 is universally exact. |
| [`Mathoverflow239843.unit_isIso_iff_pure_and_quotDiff`](Mathoverflow239843.lean#L1414) | `theorem` | Theorem 2.2 | The unit eta is a natural isomorphism iff iota : A -> B_0 and bar{delta} : B_0/im(iota) -> ker(s^0) are pure. |
| [`Mathoverflow239843.effectiveDescent_imp_pureExactDifference`](Mathoverflow239843.lean#L1541) | `theorem` | Theorem 2.3 | Effective descent implies PureExactDifference (via the upper-triangular shear cocartesian module). |
| [`Mathoverflow239843.pureExactDifference_imp_canonicalMul_surjective`](Mathoverflow239843.lean#L1592) | `theorem` | Corollary 2.4 | PureExactDifference implies surjectivity of canonicalMul : B_0 (x)_A B_0 -> B_1. |
| [`Mathoverflow239843.effectiveDescent_imp_canonicalMul_surjective`](Mathoverflow239843.lean#L1606) | `theorem` | Corollary 2.4 | Effective descent implies surjectivity of canonicalMul : B_0 (x)_A B_0 -> B_1. |
| [`Mathoverflow239843.pureExactDifference_imp_unit_isIso`](Mathoverflow239843.lean#L1612) | `theorem` | Corollary 2.5 | PureExactDifference implies that the unit eta : id -> a_* . a^* is a natural isomorphism. |
| [`Mathoverflow239843.effectiveDescent_iff_pureExact_and_conservative`](Mathoverflow239843.lean#L1627) | `theorem` | Corollary 2.5 | Effective descent holds iff PureExactDifference holds and a_* reflects isomorphisms (or detects zero objects). |
| [`Mathoverflow239843.DescentDatum`](Mathoverflow239843.lean#L1673) | `structure` | Section 3 | Full Grothendieck coaction descent datum (M, rho : M -> B_0 (x)_A M) with counit and 2-cocycle laws. |
| [`Mathoverflow239843.instCategoryDescentDatum`](Mathoverflow239843.lean#L1735) | `instance` | Section 3 | Category instance on DescentDatum A B_0. |
| [`Mathoverflow239843.descentPullback`](Mathoverflow239843.lean#L1942) | `def` | Section 3 | Comparison functor Phi : Mod_A -> DescentDatum A B_0. |
| [`Mathoverflow239843.olivier_pure_descent_iff`](Mathoverflow239843.lean#L2200) | `theorem` | Theorem 3.1 | Joyal-Tierney / Mesablishvili pure-descent equivalence: Phi is an equivalence iff iota : A -> B_0 is pure. |
| [`Mathoverflow239843.restrictionFunctor`](Mathoverflow239843.lean#L2770) | `def` | Section 3 | 1-truncated restriction functor R_B : DescentDatum A B_0 -> CocartMod B along canonicalMul. |
| [`Mathoverflow239843.effectiveDescent_iff_pure_and_restriction_equiv`](Mathoverflow239843.lean#L2870) | `theorem` | Theorem 3.2 | Effective descent holds iff iota : A -> B_0 is pure and R_B : DescentDatum A B_0 -> CocartMod B is an equivalence. |
| [`Mathoverflow239843.cosk0`](Mathoverflow239843.lean#L2890) | `def` | Section 4 | 1-truncated 0-coskeleton cosk_0(B_0/A) = (B_0 => B_0 (x)_A B_0) with standard cofaces and multiplication s^0. |
| [`Mathoverflow239843.CokerAlgebraMap`](Mathoverflow239843.lean#L2908) | `abbrev` | Section 4 | Cokernel A-module Q = B_0 / im(iota) of the structure map iota : A -> B_0. |
| [`Mathoverflow239843.cosk0_restriction_isEquivalence_of_coker_tensor_subsingleton`](Mathoverflow239843.lean#L3123) | `theorem` | Lemma 4.1 | Automatic 2-cocycle equivalence of R_{cosk_0(B_0/A)} whenever Q (x)_A Q = 0. |
| [`Mathoverflow239843.cosk0_effectiveDescent_iff`](Mathoverflow239843.lean#L3242) | `theorem` | Theorem 4.1 | Complete 0-coskeleton criterion: EffectiveDescent(cosk_0(B_0/A)) iff iota is pure and Q (x)_A Q = 0 (an epimorphism). |
| [`Mathoverflow239843.cosk0_effectiveDescent_iff_pureExactDifference`](Mathoverflow239843.lean#L3268) | `theorem` | Theorem 4.1 | On cosk_0(B_0/A), EffectiveDescent is equivalent to PureExactDifference. |
| [`Mathoverflow239843.cosk0_effectiveDescent_iff_bijective_of_finite`](Mathoverflow239843.lean#L3329) | `theorem` | Corollary 4.2 | For module-finite A -> B_0, cosk_0(B_0/A) satisfies effective descent iff iota : A -> B_0 is bijective. |
| [`Mathoverflow239843.prodSelf_cosk0_not_effectiveDescent`](Mathoverflow239843.lean#L3444) | `theorem` | Corollary 4.2 | Over any nonzero commutative ring A, cosk_0((A x A)/A) fails effective descent. |
| [`Mathoverflow239843.dualNumbers_cosk0_not_effectiveDescent`](Mathoverflow239843.lean#L3452) | `theorem` | Corollary 4.2 | Over any nonzero commutative ring A, the dual-number 0-coskeleton cosk_0((A[eps]/(eps^2))/A) fails effective descent. |
| [`Mathoverflow239843.cosk0_effectiveDescent_iff_bijective_of_projective_coker`](Mathoverflow239843.lean#L3464) | `theorem` | Corollary 4.2 | When Q = B_0/im(iota) is A-projective, cosk_0(B_0/A) satisfies effective descent iff iota is bijective. |
| [`Mathoverflow239843.cosk0_effectiveDescent_iff_bijective_of_field`](Mathoverflow239843.lean#L3487) | `theorem` | Corollary 4.2 | Over any field k, cosk_0(B_0/k) satisfies effective descent iff iota : k -> B_0 is bijective. |
| [`Mathoverflow239843.cosk0_effectiveDescent_iff_bijective_of_domain_flat`](Mathoverflow239843.lean#L3494) | `theorem` | Corollary 4.2 | Over any integral domain A, for A-flat B_0, cosk_0(B_0/A) satisfies effective descent iff iota is bijective. |
| [`Mathoverflow239843.intRatModIntCosk0_effectiveDescent`](Mathoverflow239843.lean#L3614) | `theorem` | Theorem 4.3 | Non-isomorphic split 0-coskeleton witness Z -> Z (+) Q/Z satisfying effective descent (non-flat, d^0 = d^1). |
| [`Mathoverflow239843.SqZeroCountableRing`](Mathoverflow239843.lean#L3651) | `abbrev` | Theorem 4.3 | Non-Noetherian commutative ring A = Z[X_0, X_1, ...] / (X_0^2, X_1^2, ...). |
| [`Mathoverflow239843.sqZeroGen`](Mathoverflow239843.lean#L3654) | `def` | Theorem 4.3 | Square-zero generator x_n of SqZeroCountableRing. |
| [`Mathoverflow239843.SqZeroChainMod`](Mathoverflow239843.lean#L3657) | `abbrev` | Theorem 4.3 | Lazard-filtered flat non-finitely-presented chain module colim(A ->^{x_0} A ->^{x_1} ...). |
| [`Mathoverflow239843.FaithfullyFlatCosk0Alg`](Mathoverflow239843.lean#L3662) | `abbrev` | Theorem 4.3 | Faithfully flat non-isomorphic square-zero extension B_0 = A (+) SqZeroChainMod. |
| [`Mathoverflow239843.faithfullyFlatNonIsoCosk0_effectiveDescent`](Mathoverflow239843.lean#L3689) | `theorem` | Theorem 4.3 | Faithfully flat non-isomorphic 0-coskeleton witness with effective descent and d^0 != d^1. |
| [`Mathoverflow239843.finiteDimensional_effectiveDescent_iff`](Mathoverflow239843.lean#L6536) | `theorem` | Theorem 5.1 | Finite-dimensional criterion over any field k: effective descent iff dim B_1 < infinity, ker delta = k.1, and dim B_1 + 1 = 2 dim B_0. |
| [`Mathoverflow239843.finiteDimensional_effectiveDescent_iff_pureExactDifference`](Mathoverflow239843.lean#L6549) | `theorem` | Theorem 5.1 | For dim_k B_0 < infinity over any field k, EffectiveDescent B is equivalent to PureExactDifference B. |
| [`Mathoverflow239843.finiteDimensional_effectiveDescent_exists_rational_maximal`](Mathoverflow239843.lean#L6664) | `theorem` | Theorem 5.2 | Effective descent for finite-dimensional B_0 over k implies existence of a k-rational maximal ideal B_0/m = k. |
| [`Mathoverflow239843.finiteDimensional_local_effectiveDescent_residue_and_local`](Mathoverflow239843.lean#L6823) | `theorem` | Corollary 5.3 | For finite-dimensional local B_0 over k, effective descent forces B_0/m = k and locality of B_1. |
| [`Mathoverflow239843.DividedPowerPoly`](Mathoverflow239843.lean#L6873) | `structure` | Section 6 | Divided-power polynomial algebra Gamma_A(t) = bigoplus_{n >= 0} A gamma_n over an arbitrary commutative ring A. |
| [`Mathoverflow239843.dpShift`](Mathoverflow239843.lean#L7051) | `def` | Section 6 | First-order divided-power derivation D : Gamma_A(t) -> Gamma_A(t) sending gamma_{n+1} to gamma_n and gamma_0 to 0. |
| [`Mathoverflow239843.derivationTruncAlg`](Mathoverflow239843.lean#L7114) | `def` | Section 6 | First-order derivation-neighborhood 1-truncated algebra R => R[eps]/(eps^2) with d^1(r) = r + D(r) eps. |
| [`Mathoverflow239843.dividedPowerDiagAlg`](Mathoverflow239843.lean#L7142) | `def` | Section 6 | Infinite-rank divided-power first-order neighborhood Gamma_A(t) => Gamma_A(t)[eps]/(eps^2). |
| [`Mathoverflow239843.dividedPowerDiagAlg_pureExact_not_effectiveDescent`](Mathoverflow239843.lean#L7230) | `theorem` | Theorem 6.1 | Over any nonzero commutative ring A (any characteristic), dividedPowerDiagAlg satisfies PureExactDifference yet fails effective descent. |
| [`Mathoverflow239843.firstOrderJetPolyAlg`](Mathoverflow239843.lean#L7279) | `def` | Section 6 | First-order polynomial jet algebra A[t] => A[t][eps]/(eps^2) with d^1(p) = p + p' eps. |
| [`Mathoverflow239843.firstOrderJetPolyQuot_nonempty_algEquiv`](Mathoverflow239843.lean#L7308) | `theorem` | Proposition 6.2 | Isomorphism (A[t] (x)_A A[t]) / (1 (x) t - t (x) 1)^2 = A[t][eps]/(eps^2) identifying cofaces and codegeneracy. |
| [`Mathoverflow239843.firstOrderJetPolyAlg_pureExact_not_effectiveDescent`](Mathoverflow239843.lean#L7380) | `theorem` | Theorem 6.3 | Over any nonzero Q-algebra A, firstOrderJetPolyAlg satisfies PureExactDifference yet fails effective descent (via the rank-1 connection d + dt). |
| [`Mathoverflow239843.AugmentedFiberProd`](Mathoverflow239843.lean#L7445) | `def` | Section 7 | Fiber-product A-subalgebra B_0 x_rho B_0 = {(x, y) in B_0 x B_0 : rho(x) = rho(y)} along an augmentation rho : B_0 -> A. |
| [`Mathoverflow239843.augmentedConeAlg`](Mathoverflow239843.lean#L7451) | `def` | Section 7 | Augmented cone 1-truncated algebra C(B_0, rho) = (B_0 => B_0 x_rho B_0) with d^0(b) = (b, iota(rho(b))), d^1(b) = (b, b), s^0 = fst. |
| [`Mathoverflow239843.augmentedConeAlg_effectiveDescent`](Mathoverflow239843.lean#L7477) | `theorem` | Theorem 7.1 | Every augmented cone C(B_0, rho) satisfies effective descent over any commutative ring A without finiteness or flatness hypotheses. |
| [`Mathoverflow239843.polynomialConeAlg`](Mathoverflow239843.lean#L7590) | `def` | Corollary 7.2 | Infinite-rank polynomial cone C(A[t], ev_0) over a commutative ring A. |
| [`Mathoverflow239843.polynomialConeAlg_effectiveDescent`](Mathoverflow239843.lean#L7594) | `theorem` | Corollary 7.2 | The infinite-rank polynomial cone C(A[t], ev_0) satisfies effective descent over every commutative ring A. |
| [`Mathoverflow239843.trivSqZeroConeAlg`](Mathoverflow239843.lean#L7608) | `def` | Corollary 7.2 | Trivial square-zero cone C(A (+) N, fst) for an arbitrary A-module N. |
| [`Mathoverflow239843.trivSqZeroConeAlg_effectiveDescent`](Mathoverflow239843.lean#L7614) | `theorem` | Corollary 7.2 | Every trivial square-zero cone C(A (+) N, fst) satisfies effective descent over every commutative ring A. |
| [`Mathoverflow239843.productPairConeAlg`](Mathoverflow239843.lean#L7625) | `def` | Corollary 7.2 | Product-pair cone C(A x R, fst) for any commutative A-algebra R. |
| [`Mathoverflow239843.productPairCone_effectiveDescent`](Mathoverflow239843.lean#L7633) | `theorem` | Corollary 7.2 | Every product-pair cone C(A x R, fst) satisfies effective descent over every commutative ring A. |
| [`Mathoverflow239843.digraphAlg`](Mathoverflow239843.lean#L7646) | `def` | Section 7 | Digraph 1-truncated algebra D_A(V, E) = (A^V => A^V x A^E) with d^0(f) = (f, f . fst), d^1(f) = (f, f . snd), s^0 = fst. |
| [`Mathoverflow239843.IsOrientedSpanningTree`](Mathoverflow239843.lean#L7667) | `def` | Section 7 | Oriented spanning tree predicate on (V, E): V nonempty, E without self-loops or anti-parallel pairs, |V| = |E| + 1, and undirectedly connected (arbitrary edge orientations). |
| [`Mathoverflow239843.digraphAlg_effectiveDescent_iff_isOrientedSpanningTree`](Mathoverflow239843.lean#L7676) | `theorem` | Theorem 7.3 | For finite V, E subset V x V, and nonzero commutative ring A, D_A(V, E) satisfies effective descent iff (V, E) is an oriented spanning tree. |

## Building and Verification

```bash
lake exe cache get
lake build
python3 scripts/check-lean-sources.py
ruby scripts/validate-formalization.rb
ruby test/validate_formalization_test.rb
bash scripts/verify-comparator.sh
```

## License

Licensed under the Apache License, Version 2.0 (see [`LICENSE`](LICENSE)).
