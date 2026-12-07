module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Matthew Stevens, "Knots, Braids, and Knot
   Invariants", arXiv:2202.06118 (v1), https://arxiv.org/abs/2202.06118. Public domain dedication
   under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/), provided without
   warranties (see https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications:
   formalized in Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import PaperLib.Algebra.Algebra.CyclicQuotient
public import Papers.arxiv_2202_06118.BraidsAndHecke
public import TauCeti.Algebra.TypeAHeckeAlgebra.Cocenter.Basic

/-!
# Trace Functions, the Universal Trace, and Coxeter Cycle Blocks in the Cocenter

Formalization of Section 4 (`\section{Plan for Future Work}`) of Matthew Stevens,
*Knots, Braids, and Knot Invariants*, `arXiv:2202.06118v1`
(`confusion.tex`, lines 947–966), on general `R`-linear trace
functions on type-A Hecke algebras, the universal trace into the cocenter module
`Λ_n = H_n / [H_n, H_n]`, and spanning of `Λ_n` by Coxeter cycle-block words.

## Main declarations

- **Trace functions on `HeckeAlg R q n`**: `IsTraceFunction`, `isTraceFunction_def`,
  `isTraceFunction_iff`, closure properties (`IsTraceFunction.map_mul_comm`,
  `isTraceFunction_zero`, `IsTraceFunction.add`, `IsTraceFunction.neg`, `IsTraceFunction.smul`,
  `IsTraceFunction.comp_linearMap`, `IsTraceFunction.map_braid_conj`), and
  `isTraceFunction_jonesOcneanuTrace`.
- **Cocenter module `Λ_n` and the universal trace**: `CocenterModule`, `universalTrace`,
  `universalTrace_def`, `universalTrace_isTraceFunction`, `universalTrace_surjective`,
  `universalTrace_eq_iff`, `universalTrace_eq_zero_iff`, `universalTrace_hom_ext`,
  `universalTraceLift`, `universalTraceLift_apply`, `universalTraceLift_comp`,
  `universalTrace_universal`, `universalTraceEquiv`,
  `jonesOcneanuTrace_factors_through_universalTrace`, and
  `jonesOcneanuTrace_eq_universalTraceLift_apply`.
- **Coxeter cycle-block spanning and rank-`6` partition `(3, 2, 1)`**: `heckeCycleBlock`,
  `toInfinite_heckeCycleBlock`, `span_heckeCycleBlock_sup_commutatorSubmodule_eq_top`,
  `span_universalTrace_heckeCycleBlock_eq_top`, `traceFunction_eq_of_heckeCycleBlock_values`,
  `partitionThreeTwoOne`, `toInfinite_heckeCycleBlock_partitionThreeTwoOne`,
  `heckeCycleBlock_partitionThreeTwoOne_eq`,
  `universalTrace_heckeCycleBlock_partitionThreeTwoOne_mem_span`,
  and `jonesOcneanuTrace_heckeCycleBlock_partitionThreeTwoOne`.

## Source correspondence

Correspondence with `confusion.tex` (`arXiv:2202.06118v1`, Section 4,
`\section{Plan for Future Work}`, lines 947–966):

- Lines 949–951 (trace functions `g : H_n → V` satisfying `g(αβ) = g(βα)` and `R`-linearity):
  `IsTraceFunction`, `isTraceFunction_def`, `isTraceFunction_iff`, `IsTraceFunction.map_mul_comm`,
  `isTraceFunction_zero`, `IsTraceFunction.add`, `IsTraceFunction.neg`, `IsTraceFunction.smul`,
  `IsTraceFunction.comp_linearMap`, `IsTraceFunction.map_braid_conj`,
  `isTraceFunction_jonesOcneanuTrace`.
- Lines 953–957 (the universal trace into `Λ_n` and universal factorization of every trace
  function through `Λ_n`, including the Jones–Ocneanu trace):
  `CocenterModule`, `universalTrace`, `universalTrace_def`, `universalTrace_isTraceFunction`,
  `universalTrace_surjective`, `universalTrace_eq_iff`, `universalTrace_eq_zero_iff`,
  `universalTrace_hom_ext`, `universalTraceLift`, `universalTraceLift_apply`,
  `universalTraceLift_comp`, `universalTrace_universal`, `universalTraceEquiv`,
  `jonesOcneanuTrace_factors_through_universalTrace`,
  `jonesOcneanuTrace_eq_universalTraceLift_apply`.
- Lines 957–963 (spanning `Λ_n` by Coxeter cycle-block words and the rank-`6` Coxeter combination
  of ranks `3`, `2`, and `1` depicted in Figure 19):
  `heckeCycleBlock`, `toInfinite_heckeCycleBlock`,
  `span_heckeCycleBlock_sup_commutatorSubmodule_eq_top`,
  `span_universalTrace_heckeCycleBlock_eq_top`, `traceFunction_eq_of_heckeCycleBlock_values`,
  `partitionThreeTwoOne`, `toInfinite_heckeCycleBlock_partitionThreeTwoOne`,
  `heckeCycleBlock_partitionThreeTwoOne_eq`,
  `universalTrace_heckeCycleBlock_partitionThreeTwoOne_mem_span`,
  `jonesOcneanuTrace_heckeCycleBlock_partitionThreeTwoOne`.

## Formalization notes

None.
-/

public noncomputable section

namespace Papers.arxiv_2202_06118

open TauCeti

/-! ### Trace Functions on Type-A Hecke Algebras -/

/-- An `R`-linear map `g : HeckeAlg R q n →ₗ[R] V` is a trace function if `g (x * y) = g (y * x)`
for all `x, y : HeckeAlg R q n`. -/
def IsTraceFunction {R : Type*} [CommRing R] {q : Rˣ} {n : ℕ}
    {V : Type*} [AddCommGroup V] [Module R V] (g : HeckeAlg R q n →ₗ[R] V) : Prop :=
  ∀ x y : HeckeAlg R q n, g (x * y) = g (y * x)

/-- Unfolding equation for `IsTraceFunction`. -/
theorem isTraceFunction_def {R : Type*} [CommRing R] {q : Rˣ} {n : ℕ}
    {V : Type*} [AddCommGroup V] [Module R V] (g : HeckeAlg R q n →ₗ[R] V) :
    IsTraceFunction g = ∀ x y : HeckeAlg R q n, g (x * y) = g (y * x) :=
  (rfl)

/-- Characterization of `IsTraceFunction` in terms of multiplicative commutativity. -/
@[simp]
theorem isTraceFunction_iff {R : Type*} [CommRing R] {q : Rˣ} {n : ℕ}
    {V : Type*} [AddCommGroup V] [Module R V] (g : HeckeAlg R q n →ₗ[R] V) :
    IsTraceFunction g ↔ ∀ x y : HeckeAlg R q n, g (x * y) = g (y * x) :=
  Iff.rfl

/-- Applying a trace function to a product is invariant under swapping the two factors. -/
theorem IsTraceFunction.map_mul_comm {R : Type*} [CommRing R] {q : Rˣ} {n : ℕ}
    {V : Type*} [AddCommGroup V] [Module R V] {g : HeckeAlg R q n →ₗ[R] V}
    (hg : IsTraceFunction g) (x y : HeckeAlg R q n) :
    g (x * y) = g (y * x) :=
  hg x y

/-- The zero `R`-linear map `HeckeAlg R q n →ₗ[R] V` is a trace function. -/
theorem isTraceFunction_zero (R : Type*) [CommRing R] (q : Rˣ) (n : ℕ)
    (V : Type*) [AddCommGroup V] [Module R V] :
    IsTraceFunction (0 : HeckeAlg R q n →ₗ[R] V) :=
  fun _ _ ↦ rfl

/-- The sum of two trace functions `HeckeAlg R q n →ₗ[R] V` is a trace function. -/
theorem IsTraceFunction.add {R : Type*} [CommRing R] {q : Rˣ} {n : ℕ}
    {V : Type*} [AddCommGroup V] [Module R V] {g₁ g₂ : HeckeAlg R q n →ₗ[R] V}
    (hg₁ : IsTraceFunction g₁) (hg₂ : IsTraceFunction g₂) :
    IsTraceFunction (g₁ + g₂) := by
  intro x y
  simp only [LinearMap.add_apply, hg₁ x y, hg₂ x y]

/-- The negation of a trace function `HeckeAlg R q n →ₗ[R] V` is a trace function. -/
theorem IsTraceFunction.neg {R : Type*} [CommRing R] {q : Rˣ} {n : ℕ}
    {V : Type*} [AddCommGroup V] [Module R V] {g : HeckeAlg R q n →ₗ[R] V}
    (hg : IsTraceFunction g) :
    IsTraceFunction (-g) := by
  intro x y
  simp only [LinearMap.neg_apply, hg x y]

/-- Scaling a trace function `HeckeAlg R q n →ₗ[R] V` by a scalar `r : R` yields a trace
function. -/
theorem IsTraceFunction.smul {R : Type*} [CommRing R] {q : Rˣ} {n : ℕ}
    {V : Type*} [AddCommGroup V] [Module R V] (r : R) {g : HeckeAlg R q n →ₗ[R] V}
    (hg : IsTraceFunction g) :
    IsTraceFunction (r • g) := by
  intro x y
  simp only [LinearMap.smul_apply, hg x y]

/-- Postcomposing a trace function `g : HeckeAlg R q n →ₗ[R] V` with an `R`-linear map
`f : V →ₗ[R] W` yields a trace function. -/
theorem IsTraceFunction.comp_linearMap {R : Type*} [CommRing R] {q : Rˣ} {n : ℕ}
    {V W : Type*} [AddCommGroup V] [Module R V] [AddCommGroup W] [Module R W]
    (f : V →ₗ[R] W) {g : HeckeAlg R q n →ₗ[R] V} (hg : IsTraceFunction g) :
    IsTraceFunction (f.comp g) := by
  intro x y
  simp only [LinearMap.comp_apply, hg x y]

/-- Any trace function on `HeckeAlg R q n` is invariant under conjugation of braids in
`BraidGrp n`. -/
theorem IsTraceFunction.map_braid_conj {R : Type*} [CommRing R] {q : Rˣ} {n : ℕ}
    {V : Type*} [AddCommGroup V] [Module R V] {g : HeckeAlg R q n →ₗ[R] V}
    (hg : IsTraceFunction g) (b c : BraidGrp n) :
    g ↑(heckeOfBraid q n (c * b * c⁻¹)) = g ↑(heckeOfBraid q n b) := by
  simp only [map_mul, map_inv, Units.val_mul]
  rw [hg.map_mul_comm, ← mul_assoc, ← Units.val_mul, inv_mul_cancel, Units.val_one, one_mul]

/-- For any field `K` and units `q, a : Kˣ`, the Jones–Ocneanu trace `jonesOcneanuTrace q a n`
is a trace function on `HeckeAlg K q n`. -/
theorem isTraceFunction_jonesOcneanuTrace {K : Type*} [Field K] (q a : Kˣ) (n : ℕ) :
    IsTraceFunction (jonesOcneanuTrace q a n) :=
  fun x y ↦ jonesOcneanuTrace_mul_comm q a n x y

/-! ### Cocenter Module `Λ_n` and Universal Trace -/

/-- The cocenter `Λ_n = H_n / [H_n, H_n]` of the type-A Hecke algebra `HeckeAlg R q n`, defined as
the cyclic quotient `TauCeti.cyclicQuotient R (HeckeAlg R q n)`. -/
abbrev CocenterModule (R : Type*) [CommRing R] (q : Rˣ) (n : ℕ) : Type _ :=
  TauCeti.cyclicQuotient R (HeckeAlg R q n)

/-- The universal trace `HeckeAlg R q n →ₗ[R] CocenterModule R q n`, projecting each Hecke
algebra element to its cyclic class in `Λ_n`. -/
def universalTrace (R : Type*) [CommRing R] (q : Rˣ) (n : ℕ) :
    HeckeAlg R q n →ₗ[R] CocenterModule R q n :=
  TauCeti.cyclicQuotientMk R (HeckeAlg R q n)

/-- Defining equation for `universalTrace`. -/
theorem universalTrace_def (R : Type*) [CommRing R] (q : Rˣ) (n : ℕ) :
    universalTrace R q n = TauCeti.cyclicQuotientMk R (HeckeAlg R q n) :=
  (rfl)

/-- The universal trace `universalTrace R q n` is a trace function on `HeckeAlg R q n`. -/
theorem universalTrace_isTraceFunction (R : Type*) [CommRing R] (q : Rˣ) (n : ℕ) :
    IsTraceFunction (universalTrace R q n) :=
  fun x y ↦ TauCeti.cyclicQuotientMk_mul_comm x y

/-- The universal trace `universalTrace R q n` is surjective onto `CocenterModule R q n`. -/
theorem universalTrace_surjective (R : Type*) [CommRing R] (q : Rˣ) (n : ℕ) :
    Function.Surjective (universalTrace R q n) :=
  TauCeti.cyclicQuotientMk_surjective R (HeckeAlg R q n)

/-- Two elements of `HeckeAlg R q n` have the same universal trace if and only if their
difference lies in `TauCeti.commutatorSubmodule R (HeckeAlg R q n)`. -/
theorem universalTrace_eq_iff {R : Type*} [CommRing R] {q : Rˣ} {n : ℕ}
    (x y : HeckeAlg R q n) :
    universalTrace R q n x = universalTrace R q n y ↔
      x - y ∈ TauCeti.commutatorSubmodule R (HeckeAlg R q n) :=
  TauCeti.cyclicQuotientMk_eq_iff

/-- An element of `HeckeAlg R q n` vanishes under `universalTrace R q n` if and only if it lies
in `TauCeti.commutatorSubmodule R (HeckeAlg R q n)`. -/
@[simp]
theorem universalTrace_eq_zero_iff {R : Type*} [CommRing R] {q : Rˣ} {n : ℕ}
    (x : HeckeAlg R q n) :
    universalTrace R q n x = 0 ↔ x ∈ TauCeti.commutatorSubmodule R (HeckeAlg R q n) :=
  TauCeti.cyclicQuotientMk_eq_zero_iff

/-- Two `R`-linear maps out of `CocenterModule R q n` coincide whenever they agree on all
universal trace classes `universalTrace R q n x`. -/
theorem universalTrace_hom_ext {R : Type*} [CommRing R] {q : Rˣ} {n : ℕ}
    {V : Type*} [AddCommMonoid V] [Module R V]
    {φ₁ φ₂ : CocenterModule R q n →ₗ[R] V}
    (h : ∀ x : HeckeAlg R q n, φ₁ (universalTrace R q n x) = φ₂ (universalTrace R q n x)) :
    φ₁ = φ₂ :=
  TauCeti.cyclicQuotient_hom_ext h

/-- Induced `R`-linear map `CocenterModule R q n →ₗ[R] V` descending a trace function
`g : HeckeAlg R q n →ₗ[R] V` through `universalTrace R q n`. -/
def universalTraceLift {R : Type*} [CommRing R] {q : Rˣ} {n : ℕ}
    {V : Type*} [AddCommGroup V] [Module R V]
    (g : HeckeAlg R q n →ₗ[R] V) (hg : IsTraceFunction g) :
    CocenterModule R q n →ₗ[R] V :=
  TauCeti.cyclicQuotientLift g hg

/-- Evaluating `universalTraceLift g hg` on `universalTrace R q n x` recovers `g x`. -/
@[simp]
theorem universalTraceLift_apply {R : Type*} [CommRing R] {q : Rˣ} {n : ℕ}
    {V : Type*} [AddCommGroup V] [Module R V]
    (g : HeckeAlg R q n →ₗ[R] V) (hg : IsTraceFunction g) (x : HeckeAlg R q n) :
    universalTraceLift g hg (universalTrace R q n x) = g x :=
  TauCeti.cyclicQuotientLift_mk g hg x

/-- Precomposing `universalTraceLift g hg` with `universalTrace R q n` recovers `g`. -/
@[simp]
theorem universalTraceLift_comp {R : Type*} [CommRing R] {q : Rˣ} {n : ℕ}
    {V : Type*} [AddCommGroup V] [Module R V]
    (g : HeckeAlg R q n →ₗ[R] V) (hg : IsTraceFunction g) :
    (universalTraceLift g hg).comp (universalTrace R q n) = g :=
  TauCeti.cyclicQuotientLift_comp_mk g hg

/-- Universal property of `universalTrace R q n`: every trace function `g : HeckeAlg R q n →ₗ[R] V`
factors uniquely as `φ.comp (universalTrace R q n)` for an `R`-linear map
`φ : CocenterModule R q n →ₗ[R] V`. -/
theorem universalTrace_universal {R : Type*} [CommRing R] {q : Rˣ} {n : ℕ}
    {V : Type*} [AddCommGroup V] [Module R V]
    (g : HeckeAlg R q n →ₗ[R] V) (hg : IsTraceFunction g) :
    ∃! φ : CocenterModule R q n →ₗ[R] V, φ.comp (universalTrace R q n) = g :=
  ⟨universalTraceLift g hg, universalTraceLift_comp g hg,
    fun _ hφ ↦ TauCeti.eq_cyclicQuotientLift g hg hφ⟩

/-- Canonical `R`-linear equivalence between `CocenterModule R q n →ₗ[R] V` and the submodule of
tracial `R`-linear maps `HeckeAlg R q n →ₗ[R] V`. -/
def universalTraceEquiv (R : Type*) [CommRing R] (q : Rˣ) (n : ℕ)
    (V : Type*) [AddCommGroup V] [Module R V] :
    (CocenterModule R q n →ₗ[R] V) ≃ₗ[R]
      TauCeti.tracialLinearMapSubmodule R (HeckeAlg R q n) V :=
  TauCeti.cyclicQuotientLiftEquiv R (HeckeAlg R q n) V

/-- Explicit factorization of the Jones–Ocneanu trace `jonesOcneanuTrace q a n` through
`universalTrace K q n`. -/
theorem jonesOcneanuTrace_factors_through_universalTrace {K : Type*} [Field K]
    (q a : Kˣ) (n : ℕ) :
    (universalTraceLift (jonesOcneanuTrace q a n)
      (isTraceFunction_jonesOcneanuTrace q a n)).comp (universalTrace K q n) =
      jonesOcneanuTrace q a n :=
  universalTraceLift_comp (jonesOcneanuTrace q a n)
    (isTraceFunction_jonesOcneanuTrace q a n)

/-- Pointwise evaluation of the Jones–Ocneanu trace via its descent to `CocenterModule K q n`. -/
theorem jonesOcneanuTrace_eq_universalTraceLift_apply {K : Type*} [Field K]
    (q a : Kˣ) (n : ℕ) (x : HeckeAlg K q n) :
    jonesOcneanuTrace q a n x =
      universalTraceLift (jonesOcneanuTrace q a n)
        (isTraceFunction_jonesOcneanuTrace q a n) (universalTrace K q n x) :=
  (universalTraceLift_apply (jonesOcneanuTrace q a n)
    (isTraceFunction_jonesOcneanuTrace q a n) x).symm

/-! ### Spanning `Λ_n` by Coxeter Cycle-Block Words & Rank-`6` Partition `(3, 2, 1)` -/

/-- The Coxeter cycle-block word in `HeckeAlg R q n` attached to a partition `μ : n.Partition`,
transported from `TauCeti.InfiniteTypeAHeckeAlgebra.cycleBlock q μ` along
`(TauCeti.TypeAHeckeAlgebra.stageEquiv R q n).symm`. -/
def heckeCycleBlock {R : Type*} [CommRing R] (q : Rˣ) {n : ℕ} (μ : n.Partition) :
    HeckeAlg R q n :=
  (TauCeti.TypeAHeckeAlgebra.stageEquiv R q n).symm
    ⟨TauCeti.InfiniteTypeAHeckeAlgebra.cycleBlock q μ,
      TauCeti.InfiniteTypeAHeckeAlgebra.cycleBlock_mem_stage μ⟩

/-- Embedding `heckeCycleBlock q μ` into `TauCeti.InfiniteTypeAHeckeAlgebra R q` recovers
`TauCeti.InfiniteTypeAHeckeAlgebra.cycleBlock q μ`. -/
@[simp]
theorem toInfinite_heckeCycleBlock {R : Type*} [CommRing R] (q : Rˣ) {n : ℕ} (μ : n.Partition) :
    TauCeti.TypeAHeckeAlgebra.toInfinite R q n (heckeCycleBlock q μ) =
      TauCeti.InfiniteTypeAHeckeAlgebra.cycleBlock q μ :=
  TauCeti.TypeAHeckeAlgebra.toInfinite_stageEquiv_symm_apply _

/-- Inside `HeckeAlg R q n`, the Coxeter cycle-block words `heckeCycleBlock q μ` (`μ : n.Partition`)
together with the commutator submodule span the entire algebra. -/
theorem span_heckeCycleBlock_sup_commutatorSubmodule_eq_top
    (R : Type*) [CommRing R] (q : Rˣ) (n : ℕ) :
    Submodule.span R (Set.range fun μ : n.Partition ↦ heckeCycleBlock q μ) ⊔
      TauCeti.commutatorSubmodule R (HeckeAlg R q n) = ⊤ := by
  let e := TauCeti.TypeAHeckeAlgebra.stageEquiv R q n
  have hstage := TauCeti.InfiniteTypeAHeckeAlgebra.span_cycleBlock_sup_commutatorSubmodule
    (R := R) (q := q) n
  have hmap := congrArg (Submodule.map e.symm.toLinearMap) hstage
  rw [Submodule.map_sup, Submodule.map_span, ← Set.range_comp] at hmap
  have hrange : (e.symm.toLinearMap ∘ fun μ : n.Partition ↦
      (⟨TauCeti.InfiniteTypeAHeckeAlgebra.cycleBlock q μ,
        TauCeti.InfiniteTypeAHeckeAlgebra.cycleBlock_mem_stage μ⟩ :
        TauCeti.InfiniteTypeAHeckeAlgebra.stage R q n)) =
      fun μ : n.Partition ↦ heckeCycleBlock q μ := by
    funext μ
    rfl
  have hcomm : (TauCeti.commutatorSubmodule R
      (TauCeti.InfiniteTypeAHeckeAlgebra.stage R q n)).map e.symm.toLinearMap ≤
      TauCeti.commutatorSubmodule R (HeckeAlg R q n) := by
    rintro _ ⟨c, hc, rfl⟩
    exact TauCeti.map_mem_commutatorSubmodule e.symm hc
  have htop : (⊤ : Submodule R (TauCeti.InfiniteTypeAHeckeAlgebra.stage R q n)).map
      e.symm.toLinearMap = ⊤ :=
    Submodule.map_top _ |>.trans (LinearMap.range_eq_top.mpr e.symm.surjective)
  rw [hrange, htop] at hmap
  exact eq_top_iff.2 fun x _ ↦ by
    have hx : x ∈ Submodule.span R (Set.range fun μ : n.Partition ↦ heckeCycleBlock q μ) ⊔
        (TauCeti.commutatorSubmodule R
          (TauCeti.InfiniteTypeAHeckeAlgebra.stage R q n)).map e.symm.toLinearMap := by
      rw [hmap]
      trivial
    exact sup_le le_sup_left (hcomm.trans le_sup_right) hx

/-- The universal traces of the Coxeter cycle-block words `heckeCycleBlock q μ` (`μ : n.Partition`)
span the cocenter `CocenterModule R q n` over every commutative ring `R`. -/
theorem span_universalTrace_heckeCycleBlock_eq_top (R : Type*) [CommRing R] (q : Rˣ) (n : ℕ) :
    Submodule.span R (Set.range fun μ : n.Partition ↦
      universalTrace R q n (heckeCycleBlock q μ)) = ⊤ := by
  have hmap := congrArg (Submodule.map (universalTrace R q n))
    (span_heckeCycleBlock_sup_commutatorSubmodule_eq_top R q n)
  rw [Submodule.map_sup, Submodule.map_span, ← Set.range_comp] at hmap
  have hcomm : (TauCeti.commutatorSubmodule R (HeckeAlg R q n)).map (universalTrace R q n) = ⊥ := by
    rw [eq_bot_iff]
    rintro _ ⟨c, hc, rfl⟩
    exact (universalTrace_eq_zero_iff c).mpr hc
  have htop : (⊤ : Submodule R (HeckeAlg R q n)).map (universalTrace R q n) = ⊤ :=
    Submodule.map_top _ |>.trans (LinearMap.range_eq_top.mpr (universalTrace_surjective R q n))
  rw [hcomm, sup_bot_eq, htop] at hmap
  exact hmap

/-- Two trace functions on `HeckeAlg R q n` coincide whenever they agree on every Coxeter
cycle-block word `heckeCycleBlock q μ` (`μ : n.Partition`). -/
theorem traceFunction_eq_of_heckeCycleBlock_values {R : Type*} [CommRing R] {q : Rˣ} {n : ℕ}
    {V : Type*} [AddCommGroup V] [Module R V] {g₁ g₂ : HeckeAlg R q n →ₗ[R] V}
    (hg₁ : IsTraceFunction g₁) (hg₂ : IsTraceFunction g₂)
    (h : ∀ μ : n.Partition, g₁ (heckeCycleBlock q μ) = g₂ (heckeCycleBlock q μ)) :
    g₁ = g₂ := by
  have hle : Submodule.span R (Set.range fun μ : n.Partition ↦
      universalTrace R q n (heckeCycleBlock q μ)) ≤
      LinearMap.ker (universalTraceLift g₁ hg₁ - universalTraceLift g₂ hg₂) := by
    refine Submodule.span_le.2 ?_
    rintro _ ⟨μ, rfl⟩
    simp [h μ]
  rw [span_universalTrace_heckeCycleBlock_eq_top, top_le_iff, LinearMap.ker_eq_top,
    sub_eq_zero] at hle
  calc
    g₁ = (universalTraceLift g₁ hg₁).comp (universalTrace R q n) :=
      (universalTraceLift_comp g₁ hg₁).symm
    _ = (universalTraceLift g₂ hg₂).comp (universalTrace R q n) := by rw [hle]
    _ = g₂ := universalTraceLift_comp g₂ hg₂

/-- The partition `3 + 2 + 1 = 6` with parts `{3, 2, 1}`, indexing the rank-`6` Coxeter
cycle-block word built from blocks of ranks `3`, `2`, and `1`. -/
def partitionThreeTwoOne : Nat.Partition 6 where
  parts := {3, 2, 1}
  parts_pos := by decide
  parts_sum := by decide

/-- Sorting the parts of `partitionThreeTwoOne` in nonincreasing order yields `[3, 2, 1]`. -/
theorem partitionThreeTwoOne_parts_sort :
    partitionThreeTwoOne.parts.sort (· ≥ ·) = [3, 2, 1] := by
  have hperm : (partitionThreeTwoOne.parts.sort (· ≥ ·)).Perm [3, 2, 1] := by
    rw [← Multiset.coe_eq_coe, Multiset.sort_eq]
    rfl
  exact hperm.eq_of_pairwise (fun _ _ _ _ h1 h2 ↦ Nat.le_antisymm h2 h1)
    (Multiset.pairwise_sort _ _) (by decide)

/-- In `TauCeti.InfiniteTypeAHeckeAlgebra R q`, `heckeCycleBlock q partitionThreeTwoOne` embeds as
the product of consecutive Coxeter cycle blocks of ranks `3`, `2`, and `1`. -/
theorem toInfinite_heckeCycleBlock_partitionThreeTwoOne {R : Type*} [CommRing R] (q : Rˣ) :
    TauCeti.TypeAHeckeAlgebra.toInfinite R q 6 (heckeCycleBlock q partitionThreeTwoOne) =
      TauCeti.InfiniteTypeAHeckeAlgebra.cycleWord q 3 *
        TauCeti.InfiniteTypeAHeckeAlgebra.shift R q 3
          (TauCeti.InfiniteTypeAHeckeAlgebra.cycleWord q 2) *
        TauCeti.InfiniteTypeAHeckeAlgebra.shift R q 5
          (TauCeti.InfiniteTypeAHeckeAlgebra.cycleWord q 1) := by
  rw [toInfinite_heckeCycleBlock, TauCeti.InfiniteTypeAHeckeAlgebra.cycleBlock_def,
    partitionThreeTwoOne_parts_sort]
  simp [TauCeti.InfiniteTypeAHeckeAlgebra.cycleBlockWord_cons]

/-- Inside `HeckeAlg R q 6`, `heckeCycleBlock q partitionThreeTwoOne` equals
`(q : R) ^ 3 • (heckeGen q 1 * heckeGen q 0 * heckeGen q 3)`. -/
theorem heckeCycleBlock_partitionThreeTwoOne_eq {R : Type*} [CommRing R] (q : Rˣ) :
    heckeCycleBlock q partitionThreeTwoOne =
      ((q : R) ^ 3) •
        (heckeGen q (n := 6) (1 : Fin 5) * heckeGen q (n := 6) (0 : Fin 5) *
          heckeGen q (n := 6) (3 : Fin 5)) := by
  refine TauCeti.TypeAHeckeAlgebra.toInfinite_injective R q 6 ?_
  rw [toInfinite_heckeCycleBlock_partitionThreeTwoOne]
  simp only [TauCeti.InfiniteTypeAHeckeAlgebra.cycleWord_def,
    TauCeti.InfiniteTypeAHeckeAlgebra.cosetRep_succ (Nat.zero_le 1),
    TauCeti.InfiniteTypeAHeckeAlgebra.cosetRep_succ le_rfl,
    TauCeti.InfiniteTypeAHeckeAlgebra.cosetRep_self,
    TauCeti.InfiniteTypeAHeckeAlgebra.shift_T, heckeGen_def, map_smul, map_mul, map_one,
    TauCeti.TypeAHeckeAlgebra.toInfinite_T, smul_mul_assoc, mul_smul_comm, smul_smul,
    mul_one, ← pow_add, mul_assoc]
  rfl

/-- The universal trace of the rank-`6` Coxeter cycle-block word `heckeCycleBlock q
partitionThreeTwoOne` lies in the Coxeter-block spanning set of `CocenterModule R q 6`. -/
theorem universalTrace_heckeCycleBlock_partitionThreeTwoOne_mem_span
    (R : Type*) [CommRing R] (q : Rˣ) :
    universalTrace R q 6 (heckeCycleBlock q partitionThreeTwoOne) ∈
      Submodule.span R (Set.range fun μ : Nat.Partition 6 ↦
        universalTrace R q 6 (heckeCycleBlock q μ)) :=
  Submodule.subset_span ⟨partitionThreeTwoOne, rfl⟩

/-- Evaluation of the Jones–Ocneanu trace on the rank-`6` Coxeter cycle-block word
`heckeCycleBlock q partitionThreeTwoOne`. -/
theorem jonesOcneanuTrace_heckeCycleBlock_partitionThreeTwoOne {K : Type*} [Field K]
    (q a : Kˣ) :
    jonesOcneanuTrace q a 6 (heckeCycleBlock q partitionThreeTwoOne) =
      (joLoopFactor q a) ^ 6 * ((q : K) * joMarkovParam q a) ^ 3 := by
  rw [jonesOcneanuTrace_def, toInfinite_heckeCycleBlock,
    (TauCeti.InfiniteTypeAHeckeAlgebra.isMarkovTrace_ocneanuTrace
      (q := q) (joMarkovParam q a)).map_cycleBlock partitionThreeTwoOne,
    partitionThreeTwoOne]
  simp only [Multiset.insert_eq_cons, Multiset.map_cons, Multiset.map_singleton,
    Multiset.prod_cons, Multiset.prod_singleton]
  ring

end Papers.arxiv_2202_06118
