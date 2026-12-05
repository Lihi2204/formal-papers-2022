module

public import PaperLib.Topology.Homeomorph.Conjugacy
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Normed.Field.Basic
public import Mathlib.Dynamics.FixedPoints.Basic
public import Mathlib.LinearAlgebra.Eigenspace.Basic
public import Mathlib.Logic.Function.Conjugate
public import Mathlib.Topology.Algebra.InfiniteSum.Basic

import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Analysis.Normed.Module.Basic

/-!
# Koopman Operator Theory and Dynamical (Semi-)Conjugacy

Formalization of Section 2 of William T. Redman, Maria Fonoberova, Ryan Mohr,
Ioannis G. Kevrekidis, and Igor Mezić, *"Algorithmic (Semi-)Conjugacy via Koopman Operator Theory"*
(`arXiv:2209.06374v1`):

1. **Iterative algorithms as discrete-time dynamical systems**: trajectory evolution via
`Nat.iterate`, fixed
   points (`Function.IsFixedPt`), finite-time $\varepsilon$-convergence (`ConvergesInSteps`), and
   asymptotic basin convergence (`IsAsymptoticallyStableOn`).
2. **Koopman operators and Koopman mode decomposition**: the linear Koopman composition operator
`koopmanOp`
   on all observables and its restriction `koopmanSubOp` to an invariant submodule, power iteration
   `(koopmanOp 𝕜 T ^ k) f = f ∘ T^[k]`, one-step and $k$-step Koopman mode expansions (`HasSum`),
   finite-mode truncation decay bounds, and monomial generation of eigenvalues
   $\lambda^{\mathbf{k}} = \prod_i \lambda_i^{k_i}$ from principal eigenpairs.
3. **(Semi-)conjugacy and Koopman spectral preservation** (Definition 1, ,
   and Lemma 1): algebraic, topological, and smooth (semi-)conjugacies (`IsDynamicalSemiconj`,
   `IsDynamicalConj`, `IsSmoothSemiconj`, `IsSmoothConj`) bridged to canonical
   `Dynamics.IsTopologicalSemiconj`, `Homeomorph.IsTopologicalConjugacy`, and
   `Dynamics.IsTopologicallyConjugate`, fixed-point and basin-stability preservation
   (`IsAsymptoticallyStableOn.of_isTopologicalConjugacy`), Koopman eigenfunction pullback,
   eigenvalue subset inclusion under semi-conjugacy, and full Koopman eigenvalue equality and
   eigenspace isomorphism under conjugacy.

## Main declarations

- `ConvergesInSteps`, `IsAsymptoticallyStableOn`, `isFixedPt_iterate`
- `koopmanOp`, `koopmanOp_apply`, `koopmanOp_pow_apply`, `koopmanSubOp`, `koopmanSubOp_apply`,
  `koopmanSubOp_pow_apply`
- `IsKoopmanEigenpair`, `isKoopmanEigenpair_iff_hasEigenvector`,
  `IsKoopmanEigenpair.iterate_apply`, `IsKoopmanModeExpansionOn`, `hasSum_koopmanOp_mode`,
  `hasSum_iterate_koopmanMode`, `norm_sub_finset_koopmanMode_le`, `isKoopmanEigenpair_prod_pow`,
  `hasEigenvalue_koopmanOp_prod_pow`
- `IsDynamicalSemiconj`, `IsDynamicalConj`, `IsSmoothSemiconj`, `IsSmoothConj`,
  `IsSmoothSemiconj.isTopologicalSemiconj`, `IsSmoothConj.toHomeomorph`,
  `IsSmoothConj.isTopologicalConjugacy`, `IsSmoothConj.isTopologicallyConjugate`,
  `IsAsymptoticallyStableOn.of_isTopologicalConjugacy`,
  `IsDynamicalSemiconj.isFixedPt_map`, `IsDynamicalConj.isFixedPt_map_iff`
- `koopmanOp_comp_of_semiconj`, `IsKoopmanEigenpair.comp_of_semiconj`,
  `hasEigenvalue_koopmanOp_of_semiconj`, `hasEigenvalue_koopmanSubOp_of_semiconj`,
  `hasEigenvalue_koopmanOp_iff_of_conj`, `hasEigenvalue_koopmanSubOp_iff_of_conj`,
  `eigenspaceLinearEquivOfConj`

## Source correspondence

- : `ConvergesInSteps`, `IsAsymptoticallyStableOn`,
  `isFixedPt_iterate` (via `Nat.iterate`)
- : `koopmanOp_apply`, `koopmanOp_pow_apply`
- : `hasSum_koopmanOp_mode`
- : `hasSum_iterate_koopmanMode`
- : `norm_sub_finset_koopmanMode_le`
- Equation (5) (principal eigenvalue products): `isKoopmanEigenpair_prod_pow`,
  `hasEigenvalue_koopmanOp_prod_pow`
- Definition 1: `IsDynamicalSemiconj`, `IsDynamicalConj`,
  `IsSmoothSemiconj`, `IsSmoothConj`, `Dynamics.IsTopologicalSemiconj`,
  `Homeomorph.IsTopologicalConjugacy`, `Dynamics.IsTopologicallyConjugate`
- Fixed-point and basin-stability remark:
  `IsDynamicalSemiconj.isFixedPt_map`, `IsDynamicalConj.isFixedPt_map_iff`,
  `IsAsymptoticallyStableOn.of_isTopologicalConjugacy`
- Lemma 1: `hasEigenvalue_koopmanOp_of_semiconj`,
  `hasEigenvalue_koopmanSubOp_of_semiconj`, `hasEigenvalue_koopmanOp_iff_of_conj`,
  `hasEigenvalue_koopmanSubOp_iff_of_conj`, `eigenspaceLinearEquivOfConj`

## Formalization Notes

In Section 2.3 (, p. 3), the text states that if $T$ and $S$ are
semi-conjugate via $h$, then $h(x^*)$ is a fixed point of $S$ if and only if $x^*$ is a fixed point
of $T$. The forward implication ($x^* \in \mathrm{Fix}(T) \implies h(x^*) \in \mathrm{Fix}(S)$)
holds for every semi-conjugacy (`IsDynamicalSemiconj.isFixedPt_map`), and the equivalence holds for
every conjugacy (`IsDynamicalConj.isFixedPt_map_iff`), whereas the converse fails in general when
$h$ is non-injective (demonstrated on Algorithms 3 and 4 from Section 3.2 in
`EmbeddedAndNonlinear.lean`).
-/

@[expose] public section

open Filter Function Set Topology

namespace Papers.arxiv_2209_06374

/-! ### 1. Iterative Algorithms as Discrete-Time Dynamical Systems -/

section DynamicalSystems

/-- Finite-time $\varepsilon$-convergence of an iterative algorithm $A : X \to X$ on a region
$M \subseteq X$ toward a fixed point $x^*$ within at most $N_{\max}$ iterations. -/
def ConvergesInSteps {X : Type*} [PseudoMetricSpace X]
    (A : X → X) (M : Set X) (xStar : X) (ε : ℝ) (Nmax : ℕ) : Prop :=
  Function.IsFixedPt A xStar ∧
    ∀ x₀ ∈ M, ∃ k ≤ Nmax, dist (A^[k] x₀) xStar < ε

/-- Asymptotic stability of a fixed point $x^*$ of $A : X \to X$ on a basin of attraction
$M \subseteq X$. -/
def IsAsymptoticallyStableOn {X : Type*} [TopologicalSpace X]
    (A : X → X) (M : Set X) (xStar : X) : Prop :=
  Function.IsFixedPt A xStar ∧
    ∀ x₀ ∈ M, Tendsto (fun k ↦ A^[k] x₀) atTop (nhds xStar)

/-- Iterates of a discrete-time map preserve fixed points. -/
theorem isFixedPt_iterate {X : Type*} {A : X → X} {xStar : X}
    (h : Function.IsFixedPt A xStar) (k : ℕ) :
    Function.IsFixedPt (A^[k]) xStar :=
  h.iterate k

end DynamicalSystems

/-! ### 2. Koopman Operators and Koopman Mode Decomposition -/

section KoopmanOperator

/-- The discrete-time Koopman composition operator $(U^T f)(x) = f(T(x))$ acting on the
$\mathbb{K}$-vector space of observables $M \to V$. -/
def koopmanOp (𝕜 : Type*) {M V : Type*} [Semiring 𝕜] [AddCommMonoid V] [Module 𝕜 V]
    (T : M → M) : (M → V) →ₗ[𝕜] (M → V) where
  toFun f := f ∘ T
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

@[simp]
theorem koopmanOp_apply (𝕜 : Type*) {M V : Type*} [Semiring 𝕜] [AddCommMonoid V] [Module 𝕜 V]
    (T : M → M) (f : M → V) (x : M) :
    koopmanOp 𝕜 T f x = f (T x) := rfl

/-- The $k$-th power of the Koopman operator evaluates an observable along the $k$-th iterate of
$T$: $((U^T)^k f)(x) = f(T^{[k]}(x))$. -/
@[simp]
theorem koopmanOp_pow_apply (𝕜 : Type*) {M V : Type*} [Semiring 𝕜] [AddCommMonoid V] [Module 𝕜 V]
    (T : M → M) (k : ℕ) (f : M → V) (x : M) :
    ((koopmanOp 𝕜 T) ^ k) f x = f (T^[k] x) := by
  induction k generalizing x with
  | zero => rfl
  | succ k ih =>
    rw [pow_succ', mul_apply_eq_comp, koopmanOp_apply, ih, iterate_succ_apply]

/-- Restriction of the Koopman operator to a $T$-invariant observable submodule
$\mathcal{F} \subseteq (M \to V)$. -/
def koopmanSubOp (𝕜 : Type*) {M V : Type*} [Semiring 𝕜] [AddCommMonoid V] [Module 𝕜 V]
    (T : M → M) (ℱ : Submodule 𝕜 (M → V)) (hℱ : ∀ f ∈ ℱ, f ∘ T ∈ ℱ) :
    ℱ →ₗ[𝕜] ℱ where
  toFun f := ⟨f.1 ∘ T, hℱ f.1 f.2⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

@[simp]
theorem koopmanSubOp_apply (𝕜 : Type*) {M V : Type*} [Semiring 𝕜] [AddCommMonoid V] [Module 𝕜 V]
    (T : M → M) (ℱ : Submodule 𝕜 (M → V)) (hℱ : ∀ f ∈ ℱ, f ∘ T ∈ ℱ)
    (f : ℱ) (x : M) :
    (koopmanSubOp 𝕜 T ℱ hℱ f).1 x = f.1 (T x) := rfl

/-- Power iteration of the restricted Koopman operator on an invariant observable space. -/
@[simp]
theorem koopmanSubOp_pow_apply (𝕜 : Type*) {M V : Type*} [Semiring 𝕜] [AddCommMonoid V]
    [Module 𝕜 V] (T : M → M) (ℱ : Submodule 𝕜 (M → V)) (hℱ : ∀ f ∈ ℱ, f ∘ T ∈ ℱ)
    (k : ℕ) (f : ℱ) (x : M) :
    (((koopmanSubOp 𝕜 T ℱ hℱ) ^ k) f).1 x = f.1 (T^[k] x) := by
  induction k generalizing x with
  | zero => rfl
  | succ k ih =>
    rw [pow_succ', mul_apply_eq_comp, koopmanSubOp_apply, ih, iterate_succ_apply]

/-- A scalar-valued observable $\phi : M \to \mathbb{K}$ and scalar $\lambda \in \mathbb{K}$ form
a Koopman eigenpair of $T$ when $\phi \neq 0$ and $\phi(T(x)) = \lambda \phi(x)$ for all $x$. -/
def IsKoopmanEigenpair {𝕜 M : Type*} [CommRing 𝕜] (T : M → M)
    (lam : 𝕜) (φ : M → 𝕜) : Prop :=
  φ ≠ 0 ∧ ∀ x : M, φ (T x) = lam * φ x

/-- Equivalence between `IsKoopmanEigenpair` and Mathlib's `Module.End.HasEigenvector` for
`koopmanOp 𝕜 T`. -/
theorem isKoopmanEigenpair_iff_hasEigenvector {𝕜 M : Type*} [CommRing 𝕜]
    (T : M → M) (lam : 𝕜) (φ : M → 𝕜) :
    IsKoopmanEigenpair T lam φ ↔
      Module.End.HasEigenvector (koopmanOp 𝕜 (V := 𝕜) T) lam φ := by
  rw [Module.End.hasEigenvector_iff]
  refine ⟨fun ⟨hne, heq⟩ ↦ ⟨?_, hne⟩, fun ⟨heig, hne⟩ ↦ ⟨hne, fun x ↦ ?_⟩⟩
  · rw [Module.End.mem_eigenspace_iff]
    ext x
    exact heq x
  · exact congrFun (Module.End.mem_eigenspace_iff.mp heig) x

/-- Along the $k$-th iterate of $T$, a Koopman eigenfunction scales by $\lambda^k$:
$\phi(T^{[k]}(x)) = \lambda^k \phi(x)$. -/
theorem IsKoopmanEigenpair.iterate_apply {𝕜 M : Type*} [CommRing 𝕜]
    {T : M → M} {lam : 𝕜} {φ : M → 𝕜} (h : IsKoopmanEigenpair T lam φ)
    (k : ℕ) (x : M) :
    φ (T^[k] x) = lam ^ k * φ x := by
  induction k generalizing x with
  | zero => simp
  | succ k ih =>
    rw [iterate_succ_apply, ih, h.2 x, pow_succ']
    ring

/-- An observable $f : M \to V$ admits a Koopman mode decomposition on a set $S \subseteq M$ with
respect to eigenpairs $(\lambda_r, \phi_r)_{r \in \iota}$ and Koopman modes $(v_r)_{r \in \iota}$
when $f(x) = \sum_{r \in \iota} \phi_r(x) v_r$ (`HasSum`) for every $x \in S$. -/
def IsKoopmanModeExpansionOn {ι 𝕜 M V : Type*} [CommRing 𝕜] [AddCommMonoid V] [Module 𝕜 V]
    [TopologicalSpace V] (T : M → M) (S : Set M) (lam : ι → 𝕜) (φ : ι → M → 𝕜)
    (v : ι → V) (f : M → V) : Prop :=
  (∀ r, IsKoopmanEigenpair T (lam r) (φ r)) ∧
    ∀ x ∈ S, HasSum (fun r ↦ φ r x • v r) (f x)

/-- One-step Koopman mode decomposition:
for $x_0$ with $T(x_0) \in S$, $(U^T f)(x_0) = \sum_r \lambda_r \phi_r(x_0) v_r$. -/
theorem hasSum_koopmanOp_mode {ι 𝕜 M V : Type*} [CommRing 𝕜] [AddCommMonoid V] [Module 𝕜 V]
    [TopologicalSpace V]
    {T : M → M} {S : Set M} {lam : ι → 𝕜} {φ : ι → M → 𝕜} {v : ι → V} {f : M → V} {x₀ : M}
    (h : IsKoopmanModeExpansionOn T S lam φ v f) (hx : T x₀ ∈ S) :
    HasSum (fun r ↦ (lam r * φ r x₀) • v r) (koopmanOp 𝕜 T f x₀) := by
  have hsum := h.2 (T x₀) hx
  have heq : (fun r ↦ φ r (T x₀) • v r) = (fun r ↦ (lam r * φ r x₀) • v r) := by
    ext r
    rw [(h.1 r).2 x₀]
  rwa [heq] at hsum

/-- Discrete-time $k$-step Koopman mode decomposition:
for $T^{[k]}(x_0) \in S$, $f(T^{[k]}(x_0)) = ((U^T)^k f)(x_0) = \sum_r \lambda_r^k \phi_r(x_0) v_r$.
-/
theorem hasSum_iterate_koopmanMode {ι 𝕜 M V : Type*} [CommRing 𝕜] [AddCommMonoid V] [Module 𝕜 V]
    [TopologicalSpace V]
    {T : M → M} {S : Set M} {lam : ι → 𝕜} {φ : ι → M → 𝕜} {v : ι → V} {f : M → V} {x₀ : M}
    (h : IsKoopmanModeExpansionOn T S lam φ v f) {k : ℕ} (hx : T^[k] x₀ ∈ S) :
    HasSum (fun r ↦ (lam r ^ k * φ r x₀) • v r) (f (T^[k] x₀)) := by
  have hsum := h.2 (T^[k] x₀) hx
  have heq : (fun r ↦ φ r (T^[k] x₀) • v r) = (fun r ↦ (lam r ^ k * φ r x₀) • v r) := by
    ext r
    rw [(h.1 r).iterate_apply k x₀]
  rwa [heq] at hsum

/-- Finite $R$-mode truncation bound: if an observable
$f$ decomposes into dominant modes over $I_{\mathrm{dom}}$ and remainder modes over
$I_{\mathrm{rem}}$ where the discarded eigenvalues satisfy $\|\lambda_r\| \le \rho$, then the
truncation error at step $k$ decays at rate $\rho^k$. -/
theorem norm_sub_finset_koopmanMode_le {ι 𝕜 M V : Type*}
    [NormedField 𝕜] [SeminormedAddCommGroup V] [NormedSpace 𝕜 V]
    {T : M → M} {lam : ι → 𝕜} {φ : ι → M → 𝕜} {v : ι → V} {f : M → V}
    (heig : ∀ r, IsKoopmanEigenpair T (lam r) (φ r))
    {Idom Irem : Finset ι}
    (hf : ∀ x, f x = (∑ r ∈ Idom, φ r x • v r) + ∑ r ∈ Irem, φ r x • v r)
    {ρ : ℝ} (hρ : ∀ r ∈ Irem, ‖lam r‖ ≤ ρ) (k : ℕ) (x₀ : M) :
    ‖f (T^[k] x₀) - ∑ r ∈ Idom, (lam r ^ k * φ r x₀) • v r‖ ≤
      ρ ^ k * ∑ r ∈ Irem, ‖φ r x₀ • v r‖ := by
  rw [hf (T^[k] x₀)]
  have hdom : ∑ r ∈ Idom, φ r (T^[k] x₀) • v r =
      ∑ r ∈ Idom, (lam r ^ k * φ r x₀) • v r := by
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    rw [(heig r).iterate_apply k x₀]
  rw [hdom, add_sub_cancel_left]
  calc
    ‖∑ r ∈ Irem, φ r (T^[k] x₀) • v r‖
      ≤ ∑ r ∈ Irem, ‖φ r (T^[k] x₀) • v r‖ := norm_sum_le _ _
    _ = ∑ r ∈ Irem, ‖lam r ^ k • (φ r x₀ • v r)‖ := by
        refine Finset.sum_congr rfl fun r _ ↦ ?_
        rw [(heig r).iterate_apply k x₀, mul_smul]
    _ ≤ ∑ r ∈ Irem, ρ ^ k * ‖φ r x₀ • v r‖ := by
        refine Finset.sum_le_sum fun r hr ↦ ?_
        calc
          ‖lam r ^ k • (φ r x₀ • v r)‖
            = ‖lam r ^ k‖ * ‖φ r x₀ • v r‖ := norm_smul _ _
          _ ≤ ‖lam r‖ ^ k * ‖φ r x₀ • v r‖ :=
              mul_le_mul_of_nonneg_right (norm_pow_le _ _) (norm_nonneg _)
          _ ≤ ρ ^ k * ‖φ r x₀ • v r‖ :=
              mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) (hρ r hr) k)
                (norm_nonneg _)
    _ = ρ ^ k * ∑ r ∈ Irem, ‖φ r x₀ • v r‖ := by rw [← Finset.mul_sum]

/-- Principal eigenvalue monomial generation (Equation (5), Section 2.2): given $R$ principal
eigenpairs $(\lambda_i, \phi_i)$ of $U^T$ that are simultaneously nonvanishing at some point
$x_0 \in M$, for every multi-index $\mathbf{k} \in \mathrm{Fin}\ R \to \mathbb{N}$, the product
observable $\phi^{\mathbf{k}}(x) = \prod_{i=1}^R \phi_i(x)^{k_i}$ is a Koopman eigenfunction
with eigenvalue $\lambda^{\mathbf{k}} = \prod_{i=1}^R \lambda_i^{k_i}$. -/
theorem isKoopmanEigenpair_prod_pow {𝕜 M : Type*} [CommRing 𝕜] [IsDomain 𝕜]
    {R : ℕ} {T : M → M} {lam : Fin R → 𝕜} {φ : Fin R → M → 𝕜}
    (heig : ∀ i, IsKoopmanEigenpair T (lam i) (φ i))
    {x₀ : M} (hx₀ : ∀ i, φ i x₀ ≠ 0) (k : Fin R → ℕ) :
    IsKoopmanEigenpair T (∏ i : Fin R, lam i ^ k i)
      (fun x ↦ ∏ i : Fin R, φ i x ^ k i) := by
  refine ⟨?_, fun x ↦ ?_⟩
  · intro hzero
    have hval : (∏ i : Fin R, φ i x₀ ^ k i) = 0 := congrFun hzero x₀
    rw [Finset.prod_eq_zero_iff] at hval
    obtain ⟨i, _, hi⟩ := hval
    exact pow_ne_zero (k i) (hx₀ i) hi
  · simp_rw [(heig _).2 x, mul_pow, Finset.prod_mul_distrib]

/-- Corollary of Equation (5): every multi-index power product $\lambda^{\mathbf{k}}$ of
nonvanishing principal eigenfunctions is an eigenvalue of `koopmanOp 𝕜 T`. -/
theorem hasEigenvalue_koopmanOp_prod_pow {𝕜 M : Type*} [CommRing 𝕜] [IsDomain 𝕜]
    {R : ℕ} {T : M → M} {lam : Fin R → 𝕜} {φ : Fin R → M → 𝕜}
    (heig : ∀ i, IsKoopmanEigenpair T (lam i) (φ i))
    {x₀ : M} (hx₀ : ∀ i, φ i x₀ ≠ 0) (k : Fin R → ℕ) :
    Module.End.HasEigenvalue (koopmanOp 𝕜 (V := 𝕜) T) (∏ i : Fin R, lam i ^ k i) :=
  Module.End.hasEigenvalue_of_hasEigenvector
    ((isKoopmanEigenpair_iff_hasEigenvector T _ _).mp
      (isKoopmanEigenpair_prod_pow heig hx₀ k))

end KoopmanOperator

/-! ### 3. Dynamical (Semi-)Conjugacy and Koopman Spectral Preservation -/

section Conjugacy

/-- Discrete-time dynamical semi-conjugacy (`Definition 1`, ):
$h : M \to N$ intertwines $T : M \to M$ and $S : N \to N$, i.e. $h \circ T = S \circ h$. -/
def IsDynamicalSemiconj {M N : Type*} (h : M → N) (T : M → M) (S : N → N) : Prop :=
  Function.Semiconj h T S

/-- Discrete-time dynamical conjugacy (`Definition 1`, ):
a bijection $h : M \simeq N$ intertwining $T : M \to M$ and $S : N \to N$. -/
def IsDynamicalConj {M N : Type*} (h : M ≃ N) (T : M → M) (S : N → N) : Prop :=
  Function.Semiconj h T S

/-- Smooth dynamical semi-conjugacy between maps on normed real spaces (`Definition 1`):
$h$ is $C^\infty$ (`ContDiff ℝ ⊤`) and satisfies $h \circ T = S \circ h$. -/
def IsSmoothSemiconj {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    (h : E → F) (T : E → E) (S : F → F) : Prop :=
  ContDiff ℝ ⊤ h ∧ Function.Semiconj h T S

/-- Smooth dynamical semi-conjugacy on subsets $M \subseteq E$ and $N \subseteq F$
(`Definition 1`, ): $h$ maps $M$ into $N$, is $C^\infty$ on $M$, and
satisfies $h(T(x)) = S(h(x))$ for all $x \in M$. -/
def IsSmoothSemiconjOn {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    (h : E → F) (M : Set E) (N : Set F) (T : E → E) (S : F → F) : Prop :=
  Set.MapsTo h M N ∧ ContDiffOn ℝ ⊤ h M ∧ ∀ x ∈ M, h (T x) = S (h x)

/-- Smooth dynamical conjugacy between maps on normed real spaces (`Definition 1`):
$h$ is a bijection with $C^\infty$ forward and inverse maps and $h \circ T = S \circ h$. -/
def IsSmoothConj {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    (h : E ≃ F) (T : E → E) (S : F → F) : Prop :=
  ContDiff ℝ ⊤ h ∧ ContDiff ℝ ⊤ h.symm ∧ Function.Semiconj h T S

/-- Smooth dynamical conjugacy on invariant subsets $M \subseteq E$ and $N \subseteq F$
(`Definition 1`, ): $h : M \to N$ and $h^{-1} : N \to M$ are mutual
inverses that are $C^\infty$ on $M$ and $N$, intertwining $T$ and $S$ on $M$. -/
def IsSmoothConjOn {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    (h : E → F) (hInv : F → E) (M : Set E) (N : Set F) (T : E → E) (S : F → F) : Prop :=
  Set.MapsTo h M N ∧ Set.MapsTo hInv N M ∧
    Set.LeftInvOn hInv h M ∧ Set.RightInvOn hInv h N ∧
    ContDiffOn ℝ ⊤ h M ∧ ContDiffOn ℝ ⊤ hInv N ∧
    ∀ x ∈ M, h (T x) = S (h x)

/-- Every global `IsSmoothSemiconj` restricts to `IsSmoothSemiconjOn Set.univ Set.univ`. -/
theorem IsSmoothSemiconj.isSmoothSemiconjOn {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    {h : E → F} {T : E → E} {S : F → F} (hsc : IsSmoothSemiconj h T S) :
    IsSmoothSemiconjOn h Set.univ Set.univ T S :=
  ⟨Set.mapsTo_univ h Set.univ, hsc.1.contDiffOn, fun x _ ↦ hsc.2 x⟩

/-- Every global `IsSmoothConj` restricts to `IsSmoothConjOn Set.univ Set.univ`. -/
theorem IsSmoothConj.isSmoothConjOn {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    {h : E ≃ F} {T : E → E} {S : F → F} (hc : IsSmoothConj h T S) :
    IsSmoothConjOn h h.symm Set.univ Set.univ T S :=
  ⟨Set.mapsTo_univ h Set.univ, Set.mapsTo_univ h.symm Set.univ,
    fun x _ ↦ h.symm_apply_apply x, fun y _ ↦ h.apply_symm_apply y,
    hc.1.contDiffOn, hc.2.1.contDiffOn, fun x _ ↦ hc.2.2 x⟩

/-- The induced subtype bijection `M ≃ N` of a subset smooth conjugacy `IsSmoothConjOn`. -/
def IsSmoothConjOn.toSubtypeEquiv {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    {h : E → F} {hInv : F → E} {M : Set E} {N : Set F} {T : E → E} {S : F → F}
    (hc : IsSmoothConjOn h hInv M N T S) : M ≃ N where
  toFun x := ⟨h x.1, hc.1 x.2⟩
  invFun y := ⟨hInv y.1, hc.2.1 y.2⟩
  left_inv x := Subtype.ext (hc.2.2.1 x.2)
  right_inv y := Subtype.ext (hc.2.2.2.1 y.2)

/-- Every subset smooth conjugacy `IsSmoothConjOn` induces an `IsDynamicalConj` between the
restricted maps on `M` and `N`. -/
theorem IsSmoothConjOn.isDynamicalConj_subtype {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    {h : E → F} {hInv : F → E} {M : Set E} {N : Set F} {T : E → E} {S : F → F}
    (hc : IsSmoothConjOn h hInv M N T S) (hTM : Set.MapsTo T M M) (hSN : Set.MapsTo S N N) :
    IsDynamicalConj hc.toSubtypeEquiv (hTM.restrict T M M) (hSN.restrict S N N) := by
  intro x
  ext
  exact hc.2.2.2.2.2.2 x.1 x.2

/-- Every surjective smooth semi-conjugacy between normed real spaces is a canonical
`Dynamics.IsTopologicalSemiconj`. -/
theorem IsSmoothSemiconj.isTopologicalSemiconj {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    {h : E → F} {T : E → E} {S : F → F}
    (hsc : IsSmoothSemiconj h T S) (hsurj : Function.Surjective h) :
    Dynamics.IsTopologicalSemiconj h T S :=
  ⟨hsc.1.continuous, hsurj, hsc.2⟩

/-- The underlying homeomorphism `E ≃ₜ F` of a smooth dynamical conjugacy. -/
def IsSmoothConj.toHomeomorph {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    {h : E ≃ F} {T : E → E} {S : F → F} (hc : IsSmoothConj h T S) : E ≃ₜ F where
  toEquiv := h
  continuous_toFun := hc.1.continuous
  continuous_invFun := hc.2.1.continuous

/-- Pointwise evaluation of `hc.toHomeomorph`. -/
@[simp] theorem IsSmoothConj.toHomeomorph_apply {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    {h : E ≃ F} {T : E → E} {S : F → F} (hc : IsSmoothConj h T S) (x : E) :
    hc.toHomeomorph x = h x := rfl

/-- Pointwise inverse evaluation of `hc.toHomeomorph`. -/
@[simp] theorem IsSmoothConj.toHomeomorph_symm_apply {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    {h : E ≃ F} {T : E → E} {S : F → F} (hc : IsSmoothConj h T S) (y : F) :
    hc.toHomeomorph.symm y = h.symm y := rfl

/-- Every smooth dynamical conjugacy induces `Homeomorph.IsTopologicalConjugacy`. -/
theorem IsSmoothConj.isTopologicalConjugacy {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    {h : E ≃ F} {T : E → E} {S : F → F} (hc : IsSmoothConj h T S) :
    hc.toHomeomorph.IsTopologicalConjugacy T S :=
  hc.2.2

/-- Smoothly conjugate maps on normed real spaces satisfy `Dynamics.IsTopologicallyConjugate`. -/
theorem IsSmoothConj.isTopologicallyConjugate {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    {h : E ≃ F} {T : E → E} {S : F → F} (hc : IsSmoothConj h T S) :
    Dynamics.IsTopologicallyConjugate T S :=
  ⟨hc.toHomeomorph, hc.isTopologicalConjugacy⟩

/-- Asymptotic stability on a basin of attraction is preserved and reflected along a topological
conjugacy $h : X \simeq_t Y$. -/
theorem IsAsymptoticallyStableOn.of_isTopologicalConjugacy {X Y : Type*}
    [TopologicalSpace X] [TopologicalSpace Y] {h : X ≃ₜ Y} {T : X → X} {S : Y → Y}
    (hc : h.IsTopologicalConjugacy T S) {M : Set X} {xStar : X} :
    IsAsymptoticallyStableOn T M xStar ↔ IsAsymptoticallyStableOn S (h '' M) (h xStar) := by
  have horb (x₀ : X) : (fun k ↦ S^[k] (h x₀)) = fun k ↦ h (T^[k] x₀) :=
    funext fun k ↦ ((hc.iterate k) x₀).symm
  refine ⟨fun ⟨hfix, hconv⟩ ↦ ⟨hc.isFixedPt_iff.mp hfix, ?_⟩,
    fun ⟨hfix, hconv⟩ ↦ ⟨hc.isFixedPt_iff.mpr hfix, ?_⟩⟩
  · rintro _ ⟨x₀, hx₀, rfl⟩
    rw [horb]; exact (h.continuous.tendsto xStar).comp (hconv x₀ hx₀)
  · intro x₀ hx₀
    have hS := horb x₀ ▸ hconv (h x₀) ⟨x₀, hx₀, rfl⟩
    simpa only [Function.comp_def, h.symm_apply_apply] using
      (h.symm.continuous.tendsto (h xStar)).comp hS

/-- If $h$ semi-conjugates $T$ to $S$, then $h$ maps every fixed point of $T$ to a fixed point
of $S$. -/
theorem IsDynamicalSemiconj.isFixedPt_map {M N : Type*} {h : M → N} {T : M → M} {S : N → N}
    (hsc : IsDynamicalSemiconj h T S) {xStar : M} (hx : Function.IsFixedPt T xStar) :
    Function.IsFixedPt S (h xStar) :=
  hx.map hsc

/-- If $h$ conjugates $T$ to $S$, then $h(x^*)$ is a fixed point of $S$ if and only if $x^*$ is
a fixed point of $T$. -/
theorem IsDynamicalConj.isFixedPt_map_iff {M N : Type*} {h : M ≃ N} {T : M → M} {S : N → N}
    (hc : IsDynamicalConj h T S) (xStar : M) :
    Function.IsFixedPt S (h xStar) ↔ Function.IsFixedPt T xStar := by
  refine ⟨fun hS ↦ ?_, fun hT ↦ hT.map hc⟩
  apply h.injective
  rw [hc xStar]
  exact hS

/-- Koopman intertwining under semi-conjugacy (`Lemma 1` proof, ):
if $h \circ T = S \circ h$, then $U^T (\phi \circ h) = (U^S \phi) \circ h$. -/
theorem koopmanOp_comp_of_semiconj (𝕜 : Type*) {M N V : Type*}
    [Semiring 𝕜] [AddCommMonoid V] [Module 𝕜 V]
    {h : M → N} {T : M → M} {S : N → N} (hsc : IsDynamicalSemiconj h T S)
    (φ : N → V) :
    koopmanOp 𝕜 T (φ ∘ h) = (koopmanOp 𝕜 S φ) ∘ h := by
  ext x
  exact congrArg φ (hsc x)

/-- Pullback of a Koopman eigenpair along a surjective semi-conjugacy (`Lemma 1`):
if $h : M \to N$ is surjective and semi-conjugates $T$ to $S$, every Koopman eigenpair
$(\lambda, \phi)$ of $S$ pulls back to a Koopman eigenpair $(\lambda, \phi \circ h)$ of $T$. -/
theorem IsKoopmanEigenpair.comp_of_semiconj {𝕜 M N : Type*} [CommRing 𝕜]
    {h : M → N} {T : M → M} {S : N → N}
    (hsc : IsDynamicalSemiconj h T S) (hsurj : Function.Surjective h)
    {lam : 𝕜} {φ : N → 𝕜} (heig : IsKoopmanEigenpair S lam φ) :
    IsKoopmanEigenpair T lam (φ ∘ h) := by
  refine ⟨?_, fun x ↦ ?_⟩
  · intro hzero
    apply heig.1
    ext y
    obtain ⟨x, rfl⟩ := hsurj y
    exact congrFun hzero x
  · dsimp only [Function.comp_apply]
    rw [hsc x, heig.2 (h x)]

/-- Koopman eigenvalue inclusion under semi-conjugacy (`Lemma 1`, ):
every eigenvalue of $U^S$ is an eigenvalue of $U^T$ whenever $h : M \to N$ is surjective and
semi-conjugates $T$ to $S$. -/
theorem hasEigenvalue_koopmanOp_of_semiconj {𝕜 M N : Type*} [CommRing 𝕜]
    {h : M → N} {T : M → M} {S : N → N}
    (hsc : IsDynamicalSemiconj h T S) (hsurj : Function.Surjective h) {lam : 𝕜}
    (hlam : Module.End.HasEigenvalue (koopmanOp 𝕜 (V := 𝕜) S) lam) :
    Module.End.HasEigenvalue (koopmanOp 𝕜 (V := 𝕜) T) lam := by
  obtain ⟨φ, hφ⟩ := hlam.exists_hasEigenvector
  have heig := (isKoopmanEigenpair_iff_hasEigenvector S lam φ).mpr hφ
  exact Module.End.hasEigenvalue_of_hasEigenvector
    ((isKoopmanEigenpair_iff_hasEigenvector T lam (φ ∘ h)).mp
      (heig.comp_of_semiconj hsc hsurj))

/-- Restricted-observable version of `Lemma 1`: if $h : M \to N$ is surjective and semi-conjugates
$T$ to $S$, and precomposition by $h$ maps $\mathcal{F}_S$ into $\mathcal{F}_T$, then every
eigenvalue of $U^S|_{\mathcal{F}_S}$ is an eigenvalue of $U^T|_{\mathcal{F}_T}$. -/
theorem hasEigenvalue_koopmanSubOp_of_semiconj {𝕜 M N : Type*} [CommRing 𝕜]
    {h : M → N} {T : M → M} {S : N → N}
    (hsc : IsDynamicalSemiconj h T S) (hsurj : Function.Surjective h)
    {ℱT : Submodule 𝕜 (M → 𝕜)} {hℱT : ∀ f ∈ ℱT, f ∘ T ∈ ℱT}
    {ℱS : Submodule 𝕜 (N → 𝕜)} {hℱS : ∀ g ∈ ℱS, g ∘ S ∈ ℱS}
    (hpull : ∀ g ∈ ℱS, g ∘ h ∈ ℱT) {lam : 𝕜}
    (hlam : Module.End.HasEigenvalue (koopmanSubOp 𝕜 S ℱS hℱS) lam) :
    Module.End.HasEigenvalue (koopmanSubOp 𝕜 T ℱT hℱT) lam := by
  obtain ⟨⟨φ, hφ_mem⟩, hφ⟩ := hlam.exists_hasEigenvector
  rw [Module.End.hasEigenvector_iff, Module.End.mem_eigenspace_iff] at hφ
  let ψ : ℱT := ⟨φ ∘ h, hpull φ hφ_mem⟩
  have hψ_ne : ψ ≠ 0 := by
    intro hzero
    apply hφ.2
    ext y
    obtain ⟨x, rfl⟩ := hsurj y
    exact congrFun (congrArg Subtype.val hzero) x
  have hψ_eig : koopmanSubOp 𝕜 T ℱT hℱT ψ = lam • ψ := by
    ext x
    change φ (h (T x)) = lam * φ (h x)
    rw [hsc x]
    exact congrFun (congrArg Subtype.val hφ.1) (h x)
  exact Module.End.hasEigenvalue_of_hasEigenvector
    (Module.End.hasEigenvector_iff.mpr
      ⟨Module.End.mem_eigenspace_iff.mpr hψ_eig, hψ_ne⟩)

/-- Full Koopman eigenvalue equality under conjugacy (`Lemma 1`, ):
if $h : M \simeq N$ conjugates $T$ to $S$, then $U^T$ and $U^S$ have the exact same eigenvalues. -/
theorem hasEigenvalue_koopmanOp_iff_of_conj {𝕜 M N : Type*} [CommRing 𝕜]
    {h : M ≃ N} {T : M → M} {S : N → N} (hc : IsDynamicalConj h T S) (lam : 𝕜) :
    Module.End.HasEigenvalue (koopmanOp 𝕜 (V := 𝕜) T) lam ↔
      Module.End.HasEigenvalue (koopmanOp 𝕜 (V := 𝕜) S) lam := by
  refine ⟨fun hT ↦ ?_, fun hS ↦ hasEigenvalue_koopmanOp_of_semiconj hc h.surjective hS⟩
  have hc_inv : IsDynamicalSemiconj h.symm S T := by
    intro y
    apply h.injective
    rw [h.apply_symm_apply, hc (h.symm y), h.apply_symm_apply]
  exact hasEigenvalue_koopmanOp_of_semiconj hc_inv h.symm.surjective hT

/-- Restricted-observable Koopman eigenvalue equality under conjugacy (`Lemma 1`): when
precomposition by $h$ and $h^{-1}$ exchange $\mathcal{F}_S$ and $\mathcal{F}_T$, the restricted
Koopman operators have identical eigenvalues. -/
theorem hasEigenvalue_koopmanSubOp_iff_of_conj {𝕜 M N : Type*} [CommRing 𝕜]
    {h : M ≃ N} {T : M → M} {S : N → N} (hc : IsDynamicalConj h T S)
    {ℱT : Submodule 𝕜 (M → 𝕜)} {hℱT : ∀ f ∈ ℱT, f ∘ T ∈ ℱT}
    {ℱS : Submodule 𝕜 (N → 𝕜)} {hℱS : ∀ g ∈ ℱS, g ∘ S ∈ ℱS}
    (hpull : ∀ g ∈ ℱS, g ∘ h ∈ ℱT) (hpush : ∀ f ∈ ℱT, f ∘ h.symm ∈ ℱS) (lam : 𝕜) :
    Module.End.HasEigenvalue (koopmanSubOp 𝕜 T ℱT hℱT) lam ↔
      Module.End.HasEigenvalue (koopmanSubOp 𝕜 S ℱS hℱS) lam := by
  refine ⟨fun hT ↦ ?_, fun hS ↦
    hasEigenvalue_koopmanSubOp_of_semiconj hc h.surjective hpull hS⟩
  have hc_inv : IsDynamicalSemiconj h.symm S T := by
    intro y
    apply h.injective
    rw [h.apply_symm_apply, hc (h.symm y), h.apply_symm_apply]
  exact hasEigenvalue_koopmanSubOp_of_semiconj hc_inv h.symm.surjective hpush hT

/-- Linear isomorphism between the $\lambda$-eigenspaces of $U^S$ and $U^T$ induced by a
conjugacy $h : M \simeq N$. -/
def eigenspaceLinearEquivOfConj (𝕜 : Type*) {M N : Type*} [CommRing 𝕜]
    {h : M ≃ N} {T : M → M} {S : N → N} (hc : IsDynamicalConj h T S) (lam : 𝕜) :
    Module.End.eigenspace (koopmanOp 𝕜 (V := 𝕜) S) lam ≃ₗ[𝕜]
      Module.End.eigenspace (koopmanOp 𝕜 (V := 𝕜) T) lam where
  toFun φ := ⟨φ.1 ∘ h, by
    have hφ := φ.2
    rw [Module.End.mem_eigenspace_iff] at hφ ⊢
    ext x
    change φ.1 (h (T x)) = lam * φ.1 (h x)
    rw [hc x]
    exact congrFun hφ (h x)⟩
  invFun ψ := ⟨ψ.1 ∘ h.symm, by
    have hψ := ψ.2
    rw [Module.End.mem_eigenspace_iff] at hψ ⊢
    ext y
    change ψ.1 (h.symm (S y)) = lam * ψ.1 (h.symm y)
    have hinv : h.symm (S y) = T (h.symm y) := by
      apply h.injective
      rw [h.apply_symm_apply, hc (h.symm y), h.apply_symm_apply]
    rw [hinv]
    exact congrFun hψ (h.symm y)⟩
  left_inv φ := by
    ext y
    simp
  right_inv ψ := by
    ext x
    simp
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

end Conjugacy

end Papers.arxiv_2209_06374
