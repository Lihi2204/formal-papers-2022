module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Wolfgang Woess, "Some old and basic facts
   about random walks on groups", arXiv:2209.00319v2, https://arxiv.org/abs/2209.00319v2. Original
   paper copyright (c) 2022–2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.MeasureTheory.Group.Convolution
public import TauCeti.NumberTheory.FrobeniusNumber
public import TauCeti.Probability.Kernel.Composition.Power
public import TauCeti.Probability.Kernel.Reachability
public import TauCeti.Probability.MarkovChain.Period

/-!
# Random Walks on Groups: Convolution Powers, Support, and Period

This module formalizes the foundational setup of random walks on countable discrete groups:
multiplicative convolution powers `mconvolutionPower`, atomic support `atomSupport`, the
left-invariant random walk kernel `multiplicativeWalk`, irreducibility `IsIrreducibleWalk` as the
semigroup generation condition, and period `walkPeriod` and aperiodicity `IsAperiodicWalk` via
return times `walkReturnTimes`, together with their equivalences to `ProbabilityTheory.Kernel`
irreducibility, return lengths, period, and aperiodicity.

## Main declarations

* `Papers.arxiv_2209_00319.mconvolutionPower`: `n`-fold multiplicative convolution power of a
  measure.
* `Papers.arxiv_2209_00319.mconv_apply_singleton`,
  `Papers.arxiv_2209_00319.mconvolutionPower_add_apply_singleton`,
  `Papers.arxiv_2209_00319.mul_le_mconvolutionPower_add`, and `.toReal` bounds
  (`toReal_mconvolutionPower_nonneg`, `toReal_mconvolutionPower_le_one`,
  `toReal_mul_le_toReal_mconvolutionPower_add`, `toReal_mconvolutionPower_pos_iff`).
* `Papers.arxiv_2209_00319.atomSupport`, `Papers.arxiv_2209_00319.mem_pow_atomSupport_iff`,
  and `Papers.arxiv_2209_00319.atomSupport_mconvolutionPower_eq_pow`.
* `Papers.arxiv_2209_00319.multiplicativeWalk`,
  `Papers.arxiv_2209_00319.multiplicativeWalk_comp`,
  `Papers.arxiv_2209_00319.multiplicativeWalk_pow`, and singleton transition formulas.
* `Papers.arxiv_2209_00319.IsIrreducibleWalk`, `Papers.arxiv_2209_00319.walkReturnTimes`,
  `Papers.arxiv_2209_00319.walkPeriod`, `Papers.arxiv_2209_00319.IsAperiodicWalk`, and their
  equivalences with `ProbabilityTheory.Kernel.IsIrreducible`, `returnLengths`, `period`, and
  `IsAperiodic`.

## Source correspondence

* `RWold-2026-02-02.tex` (`arXiv:2209.00319v2`):
  * Section 1 (Introduction): atomic support `S_\mu` (`atomSupport`), left-invariant
    random walk kernel `p_\mu(x, y) = \mu(x^{-1}y)` (`multiplicativeWalk`), convolution powers
    `\mu^{(n)}` (`mconvolutionPower`) with support `S_\mu^n`, and semigroup irreducibility
    Equation (1) (`IsIrreducibleWalk`).
  * Section 2 (Aperiodicity): return times (`walkReturnTimes`), period `d(\mu)`
    (`walkPeriod`), and aperiodicity (`IsAperiodicWalk`).
-/

public section

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal Pointwise

namespace Papers.arxiv_2209_00319

/-! ### Multiplicative convolution powers -/

section Monoid

variable {M : Type*} [Monoid M] [MeasurableSpace M]

/-- The `n`-fold multiplicative convolution power of a measure, with zeroth power `dirac 1`. -/
@[expose] noncomputable def mconvolutionPower (μ : Measure M) : ℕ → Measure M
  | 0 => Measure.dirac 1
  | n + 1 => mconvolutionPower μ n ∗ₘ μ

/-- The zeroth multiplicative convolution power is the point mass at `1`. -/
@[simp]
theorem mconvolutionPower_zero (μ : Measure M) : mconvolutionPower μ 0 = Measure.dirac 1 := rfl

/-- A successor multiplicative convolution power convolves on the right with one copy of `μ`. -/
@[simp]
theorem mconvolutionPower_succ (μ : Measure M) (n : ℕ) :
    mconvolutionPower μ (n + 1) = mconvolutionPower μ n ∗ₘ μ := rfl

/-- Multiplicative convolution powers of an s-finite measure are s-finite. -/
instance instSFiniteMconvolutionPower (μ : Measure M) [SFinite μ] (n : ℕ) :
    SFinite (mconvolutionPower μ n) := by
  induction n with
  | zero => simp only [mconvolutionPower_zero]; infer_instance
  | succ n ih => simp only [mconvolutionPower_succ]; infer_instance

/-- Multiplicative convolution powers of a finite measure are finite. -/
instance instIsFiniteMeasureMconvolutionPower (μ : Measure M) [IsFiniteMeasure μ] (n : ℕ) :
    IsFiniteMeasure (mconvolutionPower μ n) := by
  induction n with
  | zero => simp only [mconvolutionPower_zero]; infer_instance
  | succ n ih => simp only [mconvolutionPower_succ]; infer_instance

/-- Every multiplicative convolution power of a probability measure is a probability measure. -/
instance instIsProbabilityMeasureMconvolutionPower (μ : Measure M) [IsProbabilityMeasure μ]
    (n : ℕ) : IsProbabilityMeasure (mconvolutionPower μ n) := by
  induction n with
  | zero => simp only [mconvolutionPower_zero]; infer_instance
  | succ n ih => simp only [mconvolutionPower_succ]; infer_instance

/-- Real-valued masses of multiplicative convolution powers are nonnegative. -/
theorem toReal_mconvolutionPower_nonneg (μ : Measure M) (n : ℕ) (s : Set M) :
    0 ≤ ((mconvolutionPower μ n) s).toReal := ENNReal.toReal_nonneg

/-- Real-valued masses of multiplicative convolution powers of a probability measure are at most
one. -/
theorem toReal_mconvolutionPower_le_one (μ : Measure M) [IsProbabilityMeasure μ] (n : ℕ)
    (s : Set M) : ((mconvolutionPower μ n) s).toReal ≤ 1 := by
  simpa [Measure.real] using measureReal_le_one (μ := mconvolutionPower μ n) (s := s)

/-- For a finite measure, positivity of the real-valued mass of a multiplicative convolution power
is equivalent to positivity of the extended-real mass. -/
theorem toReal_mconvolutionPower_pos_iff (μ : Measure M) [IsFiniteMeasure μ] (n : ℕ)
    (s : Set M) : 0 < ((mconvolutionPower μ n) s).toReal ↔ 0 < (mconvolutionPower μ n) s :=
  ENNReal.toReal_pos_iff.trans (and_iff_left (measure_lt_top _ _))

section MeasurableMul

variable [MeasurableMul₂ M]

/-- The first multiplicative convolution power of an s-finite measure is the measure itself. -/
theorem mconvolutionPower_one (μ : Measure M) [SFinite μ] : mconvolutionPower μ 1 = μ := by
  rw [mconvolutionPower_succ, mconvolutionPower_zero, Measure.dirac_one_mconv]

/-- Multiplicative convolution powers turn addition of exponents into convolution. -/
theorem mconvolutionPower_add (μ : Measure M) [SFinite μ] (m n : ℕ) :
    mconvolutionPower μ (m + n) = mconvolutionPower μ m ∗ₘ mconvolutionPower μ n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Nat.add_succ, mconvolutionPower_succ, mconvolutionPower_succ, ih, Measure.mconv_assoc]

/-- Multiplicative convolution powers satisfy the left-step recurrence `μ ∗ₘ μ^{(n)}`. -/
theorem mconvolutionPower_succ' (μ : Measure M) [SFinite μ] (n : ℕ) :
    mconvolutionPower μ (n + 1) = μ ∗ₘ mconvolutionPower μ n := by
  rw [Nat.add_comm, mconvolutionPower_add, mconvolutionPower_one]

/-- Multiplicative convolution powers of a Dirac point mass concentrate on the group power. -/
theorem mconvolutionPower_dirac (x : M) (n : ℕ) :
    mconvolutionPower (Measure.dirac x) n = Measure.dirac (x ^ n) := by
  induction n with
  | zero => simp
  | succ n ih => simp [ih, pow_succ]

end MeasurableMul

end Monoid

section GroupCountable

variable {Γ : Type*} [Group Γ] [Countable Γ] [MeasurableSpace Γ] [MeasurableSingletonClass Γ]

/-- On a countable group with measurable singletons, multiplicative convolution evaluates on
singletons as the discrete convolution sum. -/
theorem mconv_apply_singleton (μ ν : Measure Γ) [SFinite ν] (z : Γ) :
    (μ ∗ₘ ν) {z} = ∑' u : Γ, μ {u} * ν {u⁻¹ * z} := by
  rw [Measure.mconv, Measure.map_apply measurable_mul (measurableSet_singleton z),
    Measure.prod_apply (measurable_mul (measurableSet_singleton z))]
  have hpre (u : Γ) :
      Prod.mk u ⁻¹' ((fun p : Γ × Γ ↦ p.1 * p.2) ⁻¹' {z}) = {u⁻¹ * z} := by
    ext v
    simp [eq_inv_mul_iff_mul_eq]
  simp_rw [hpre, lintegral_countable']
  exact tsum_congr fun u ↦ mul_comm _ _

/-- Chapman–Kolmogorov singleton sum for multiplicative convolution powers. -/
theorem mconvolutionPower_add_apply_singleton (μ : Measure Γ) [SFinite μ] (m n : ℕ) (z : Γ) :
    (mconvolutionPower μ (m + n)) {z} =
      ∑' u : Γ, (mconvolutionPower μ m) {u} * (mconvolutionPower μ n) {u⁻¹ * z} := by
  rw [mconvolutionPower_add, mconv_apply_singleton]

/-- Supermultiplicativity of singleton masses along multiplicative convolution powers. -/
theorem mul_le_mconvolutionPower_add (μ : Measure Γ) [SFinite μ] (m n : ℕ) (x y : Γ) :
    (mconvolutionPower μ m) {x} * (mconvolutionPower μ n) {y} ≤
      (mconvolutionPower μ (m + n)) {x * y} := by
  rw [mconvolutionPower_add_apply_singleton]
  simpa using le_tsum
    (fun u ↦ (mconvolutionPower μ m) {u} * (mconvolutionPower μ n) {u⁻¹ * (x * y)}) x

/-- Real-valued supermultiplicativity of singleton masses along multiplicative convolution
powers. -/
theorem toReal_mul_le_toReal_mconvolutionPower_add (μ : Measure Γ) [IsFiniteMeasure μ]
    (m n : ℕ) (x y : Γ) :
    ((mconvolutionPower μ m) {x}).toReal * ((mconvolutionPower μ n) {y}).toReal ≤
      ((mconvolutionPower μ (m + n)) {x * y}).toReal := by
  rw [← ENNReal.toReal_mul]
  exact ENNReal.toReal_mono (measure_ne_top _ _) (mul_le_mconvolutionPower_add μ m n x y)

end GroupCountable

/-! ### Atomic support -/

section Support

/-- The atomic support of a measure: the set of points whose singleton receives positive mass. -/
@[expose] def atomSupport {α : Type*} [MeasurableSpace α] (μ : Measure α) : Set α :=
  {x | 0 < μ {x}}

/-- Defining identity of `atomSupport`. -/
theorem atomSupport_def {α : Type*} [MeasurableSpace α] (μ : Measure α) :
    atomSupport μ = {x | 0 < μ {x}} := rfl

/-- Membership in `atomSupport μ` means positive singleton mass. -/
@[simp, grind =]
theorem mem_atomSupport_iff {α : Type*} [MeasurableSpace α] {μ : Measure α} {x : α} :
    x ∈ atomSupport μ ↔ 0 < μ {x} := Iff.rfl

/-- A nonzero measure on a countable measurable space has nonempty atomic support. -/
theorem atomSupport_nonempty {α : Type*} [Countable α] [MeasurableSpace α]
    (μ : Measure α) [NeZero μ] : (atomSupport μ).Nonempty := by
  by_contra h
  rw [Set.not_nonempty_iff_eq_empty] at h
  have hzero : ∀ x : α, μ {x} = 0 := fun x ↦ by
    have hx : x ∉ atomSupport μ := h ▸ Set.notMem_empty x
    simpa [mem_atomSupport_iff] using hx
  have huniv : μ Set.univ = 0 := by
    have hu : (Set.univ : Set α) = ⋃ x : α, {x} := by ext x; simp
    rw [hu]
    exact measure_iUnion_null hzero
  exact NeZero.ne μ (Measure.measure_univ_eq_zero.mp huniv)

/-- An element belongs to the `n`-th pointwise power of `atomSupport μ` iff it receives positive
mass under the `n`-th multiplicative convolution power of `μ`, for every `n : ℕ`. -/
theorem mem_pow_atomSupport_iff {Γ : Type*} [Group Γ] [Countable Γ] [MeasurableSpace Γ]
    [MeasurableSingletonClass Γ] {μ : Measure Γ} [SFinite μ] (n : ℕ) (x : Γ) :
    x ∈ (atomSupport μ) ^ n ↔ 0 < (mconvolutionPower μ n) {x} := by
  induction n generalizing x with
  | zero =>
    rw [pow_zero, mconvolutionPower_zero, Set.mem_one,
      Measure.dirac_apply' _ (measurableSet_singleton x)]
    rcases eq_or_ne x 1 with rfl | hx
    · simp
    · simp [hx, hx.symm]
  | succ n ih =>
    rw [pow_succ, Set.mem_mul, mconvolutionPower_succ, mconv_apply_singleton]
    constructor
    · rintro ⟨a, ha, b, hb, rfl⟩
      have ha' : 0 < (mconvolutionPower μ n) {a} := (ih a).mp ha
      have hb' : 0 < μ {b} := mem_atomSupport_iff.mp hb
      have hterm : 0 < (mconvolutionPower μ n) {a} * μ {a⁻¹ * (a * b)} := by
        simpa using ENNReal.mul_pos ha'.ne' hb'.ne'
      exact hterm.trans_le (le_tsum
        (fun u ↦ (mconvolutionPower μ n) {u} * μ {u⁻¹ * (a * b)}) a)
    · intro hpos
      rw [pos_iff_ne_zero, Ne, tsum_eq_zero_iff] at hpos
      push Not at hpos
      obtain ⟨u, hu⟩ := hpos
      have hu1 : 0 < (mconvolutionPower μ n) {u} :=
        pos_iff_ne_zero.mpr (left_ne_zero_of_mul hu)
      have hu2 : 0 < μ {u⁻¹ * x} :=
        pos_iff_ne_zero.mpr (right_ne_zero_of_mul hu)
      exact ⟨u, (ih u).mpr hu1, u⁻¹ * x, mem_atomSupport_iff.mpr hu2, mul_inv_cancel_left u x⟩

/-- The atomic support of the `n`-th multiplicative convolution power equals the `n`-th pointwise
power of the atomic support. -/
theorem atomSupport_mconvolutionPower_eq_pow {Γ : Type*} [Group Γ] [Countable Γ]
    [MeasurableSpace Γ] [MeasurableSingletonClass Γ] (μ : Measure Γ) [SFinite μ] (n : ℕ) :
    atomSupport (mconvolutionPower μ n) = (atomSupport μ) ^ n := by
  ext x
  exact (mem_pow_atomSupport_iff n x).symm

end Support

/-! ### Left-invariant random walk kernel -/

section Walk

variable {M : Type*} [Monoid M] [MeasurableSpace M]

/-- The left-invariant Markov transition kernel of the multiplicative random walk with step law
`μ`, sending `x` to the pushforward of `μ` under left multiplication by `x`. -/
@[expose] noncomputable def multiplicativeWalk (μ : Measure M) : Kernel M M :=
  (Kernel.id ×ₖ Kernel.const M μ).map (fun p ↦ p.1 * p.2)

/-- Defining formula for `multiplicativeWalk`. -/
theorem multiplicativeWalk_def (μ : Measure M) :
    multiplicativeWalk μ = (Kernel.id ×ₖ Kernel.const M μ).map (fun p ↦ p.1 * p.2) := rfl

/-- `multiplicativeWalk μ` is always an s-finite kernel. -/
instance instIsSFiniteKernelMultiplicativeWalk (μ : Measure M) :
    IsSFiniteKernel (multiplicativeWalk μ) := by
  rw [multiplicativeWalk_def]
  infer_instance

section MeasurableMulWalk

variable [MeasurableMul₂ M]

/-- The transition measure from `a` under `multiplicativeWalk μ` is the left translate of `μ` by
`a`. -/
theorem multiplicativeWalk_apply (μ : Measure M) [SFinite μ] (a : M) :
    multiplicativeWalk μ a = μ.map (fun b ↦ a * b) := by
  rw [multiplicativeWalk_def, Kernel.map_apply _ (by fun_prop), Kernel.prod_apply,
    Kernel.id_apply, Kernel.const_apply, Measure.dirac_prod,
    Measure.map_map (by fun_prop) (by fun_prop)]
  rfl

/-- For a probability measure `μ`, `multiplicativeWalk μ` is a Markov kernel. -/
instance instIsMarkovKernelMultiplicativeWalk (μ : Measure M) [IsProbabilityMeasure μ] :
    IsMarkovKernel (multiplicativeWalk μ) :=
  ⟨fun a ↦ by rw [multiplicativeWalk_apply]; infer_instance⟩

/-- The unit point mass at `1` induces the identity kernel. -/
@[simp]
theorem multiplicativeWalk_dirac_one :
    multiplicativeWalk (Measure.dirac (1 : M)) = Kernel.id := by
  ext a : 1
  simp [multiplicativeWalk_apply, Kernel.id_apply,
    Measure.map_dirac' (by fun_prop : Measurable (fun b : M ↦ a * b))]

/-- Integrating a nonnegative measurable function against one step of `multiplicativeWalk μ`
shifts its argument on the left. -/
theorem lintegral_multiplicativeWalk (μ : Measure M) [SFinite μ] (a : M)
    {f : M → ℝ≥0∞} (hf : Measurable f) :
    ∫⁻ b, f b ∂multiplicativeWalk μ a = ∫⁻ b, f (a * b) ∂μ := by
  rw [multiplicativeWalk_apply, MeasureTheory.lintegral_map hf (by fun_prop)]

/-- Kernel composition of left-invariant random walks corresponds to multiplicative convolution of
step laws. -/
theorem multiplicativeWalk_comp (μ ν : Measure M) [SFinite μ] [SFinite ν] :
    multiplicativeWalk ν ∘ₖ multiplicativeWalk μ = multiplicativeWalk (μ ∗ₘ ν) := by
  ext a : 1
  apply Measure.ext_of_lintegral
  intro f hf
  rw [Kernel.comp_apply, Measure.lintegral_bind (Kernel.aemeasurable _) hf.aemeasurable]
  simp_rw [lintegral_multiplicativeWalk _ _ hf]
  rw [lintegral_multiplicativeWalk μ a (by fun_prop), Measure.lintegral_mconv (by fun_prop)]
  simp only [mul_assoc]

/-- The `n`-th kernel power of `multiplicativeWalk μ` is the random walk kernel of the `n`-th
multiplicative convolution power of `μ`. -/
theorem multiplicativeWalk_pow (μ : Measure M) [SFinite μ] (n : ℕ) :
    multiplicativeWalk μ ^ n = multiplicativeWalk (mconvolutionPower μ n) := by
  induction n with
  | zero => rw [pow_zero, Kernel.one_def, mconvolutionPower_zero, multiplicativeWalk_dirac_one]
  | succ n ih =>
    rw [Kernel.pow_add, pow_one, ih, multiplicativeWalk_comp, mconvolutionPower_succ']

end MeasurableMulWalk

end Walk

section WalkGroup

variable {Γ : Type*} [Group Γ] [Countable Γ] [MeasurableSpace Γ] [MeasurableSingletonClass Γ]

/-- On a countable group with measurable singletons, the one-step transition mass from `x` to `y`
equals `μ {x⁻¹ * y}`. -/
@[simp]
theorem multiplicativeWalk_apply_singleton (μ : Measure Γ) [SFinite μ] (x y : Γ) :
    multiplicativeWalk μ x {y} = μ {x⁻¹ * y} := by
  rw [multiplicativeWalk_apply, Measure.map_apply (by fun_prop) (measurableSet_singleton y),
    Set.preimage_mul_left_singleton]

/-- The `n`-step transition mass from `x` to `y` equals `(mconvolutionPower μ n) {x⁻¹ * y}`. -/
theorem multiplicativeWalk_pow_apply_singleton (μ : Measure Γ) [SFinite μ] (n : ℕ) (x y : Γ) :
    (multiplicativeWalk μ ^ n) x {y} = (mconvolutionPower μ n) {x⁻¹ * y} := by
  rw [multiplicativeWalk_pow, multiplicativeWalk_apply_singleton]

/-- The `n`-step return mass at any state `x` equals the `n`-th convolution power mass at `1`. -/
theorem multiplicativeWalk_pow_apply_singleton_self (μ : Measure Γ) [SFinite μ] (n : ℕ)
    (x : Γ) : (multiplicativeWalk μ ^ n) x {x} = (mconvolutionPower μ n) {1} := by
  rw [multiplicativeWalk_pow_apply_singleton, inv_mul_cancel]

end WalkGroup

/-! ### Irreducibility, return times, and period -/

section IrreducibilityAndPeriod

/-- A random walk with step law `μ` on a group is irreducible when the semigroup generated by
`atomSupport μ` is the whole group. -/
@[expose] def IsIrreducibleWalk {Γ : Type*} [Group Γ] [MeasurableSpace Γ] (μ : Measure Γ) : Prop :=
  (⋃ n ∈ Set.Ici 1, (atomSupport μ) ^ n) = Set.univ

/-- Defining identity of `IsIrreducibleWalk`. -/
theorem isIrreducibleWalk_def {Γ : Type*} [Group Γ] [MeasurableSpace Γ] {μ : Measure Γ} :
    IsIrreducibleWalk μ ↔ (⋃ n ∈ Set.Ici 1, (atomSupport μ) ^ n) = Set.univ := Iff.rfl

/-- Irreducibility means every group element lies in some positive pointwise power of
`atomSupport μ`. -/
theorem isIrreducibleWalk_iff {Γ : Type*} [Group Γ] [MeasurableSpace Γ] {μ : Measure Γ} :
    IsIrreducibleWalk μ ↔ ∀ x : Γ, ∃ n : ℕ, 0 < n ∧ x ∈ (atomSupport μ) ^ n := by
  simp [isIrreducibleWalk_def, Set.eq_univ_iff_forall, Nat.succ_le_iff]

section CountableGroup

variable {Γ : Type*} [Group Γ] [Countable Γ] [MeasurableSpace Γ] [MeasurableSingletonClass Γ]

/-- Irreducibility on a countable group means every group element has positive mass under some
positive multiplicative convolution power. -/
theorem isIrreducibleWalk_iff_forall_exists_pos {μ : Measure Γ} [SFinite μ] :
    IsIrreducibleWalk μ ↔ ∀ x : Γ, ∃ n : ℕ, 0 < n ∧ 0 < (mconvolutionPower μ n) {x} := by
  rw [isIrreducibleWalk_iff]
  simp only [mem_pow_atomSupport_iff]

/-- An irreducible walk assigns positive mass to every group element at some positive time. -/
theorem IsIrreducibleWalk.exists_pos_mconvolutionPower {μ : Measure Γ} [SFinite μ]
    (h : IsIrreducibleWalk μ) (x : Γ) : ∃ n : ℕ, 0 < n ∧ 0 < (mconvolutionPower μ n) {x} :=
  isIrreducibleWalk_iff_forall_exists_pos.mp h x

/-- Semigroup irreducibility of `μ` is equivalent to counting-measure irreducibility of its
random walk kernel `multiplicativeWalk μ` (for nonzero s-finite, in particular probability,
measures). -/
theorem isIrreducibleWalk_iff_isIrreducible_count {μ : Measure Γ} [SFinite μ] [NeZero μ] :
    IsIrreducibleWalk μ ↔ (multiplicativeWalk μ).IsIrreducible Measure.count := by
  rw [Kernel.isIrreducible_count_iff_forall_reaches, isIrreducibleWalk_iff_forall_exists_pos]
  constructor
  · intro h x y
    obtain ⟨n, _, hn⟩ := h (x⁻¹ * y)
    rw [Kernel.reaches_def]
    exact ⟨n, by rwa [multiplicativeWalk_pow_apply_singleton]⟩
  · intro h x
    obtain ⟨a, ha⟩ := atomSupport_nonempty μ
    have ha1 : 0 < (mconvolutionPower μ 1) {a} := by
      rwa [mconvolutionPower_one]
    obtain ⟨m, hm⟩ := (Kernel.reaches_def a x).mp (h a x)
    rw [multiplicativeWalk_pow_apply_singleton] at hm
    refine ⟨1 + m, Nat.add_pos_left one_pos m, ?_⟩
    have hmul : 0 < (mconvolutionPower μ 1) {a} * (mconvolutionPower μ m) {a⁻¹ * x} :=
      ENNReal.mul_pos ha1.ne' hm.ne'
    exact hmul.trans_le (by simpa [mul_inv_cancel_left] using
      mul_le_mconvolutionPower_add μ 1 m a (a⁻¹ * x))

end CountableGroup

/-- The positive return times of the multiplicative random walk: integers `n > 0` with
`0 < (mconvolutionPower μ n) {1}`. -/
@[expose] def walkReturnTimes {Γ : Type*} [Group Γ] [MeasurableSpace Γ] (μ : Measure Γ) : Set ℕ :=
  {n : ℕ | 0 < n ∧ 0 < (mconvolutionPower μ n) {1}}

/-- Defining identity of `walkReturnTimes`. -/
theorem walkReturnTimes_def {Γ : Type*} [Group Γ] [MeasurableSpace Γ] (μ : Measure Γ) :
    walkReturnTimes μ = {n : ℕ | 0 < n ∧ 0 < (mconvolutionPower μ n) {1}} := rfl

/-- Membership in `walkReturnTimes μ`. -/
@[simp]
theorem mem_walkReturnTimes {Γ : Type*} [Group Γ] [MeasurableSpace Γ] {μ : Measure Γ} {n : ℕ} :
    n ∈ walkReturnTimes μ ↔ 0 < n ∧ 0 < (mconvolutionPower μ n) {1} := Iff.rfl

section ReturnAndPeriod

variable {Γ : Type*} [Group Γ] [Countable Γ] [MeasurableSpace Γ] [MeasurableSingletonClass Γ]

/-- Return times of a multiplicative random walk are closed under addition. -/
theorem add_mem_walkReturnTimes {μ : Measure Γ} [SFinite μ] {m n : ℕ}
    (hm : m ∈ walkReturnTimes μ) (hn : n ∈ walkReturnTimes μ) :
    m + n ∈ walkReturnTimes μ := by
  refine ⟨Nat.add_pos_left hm.1 n, ?_⟩
  have hmul : 0 < (mconvolutionPower μ m) {1} * (mconvolutionPower μ n) {1} :=
    ENNReal.mul_pos hm.2.ne' hn.2.ne'
  exact hmul.trans_le (by simpa using mul_le_mconvolutionPower_add μ m n 1 1)

/-- The return times of the walk agree with the Markov-chain return lengths of `multiplicativeWalk`
at every state `x`. -/
theorem walkReturnTimes_eq_returnLengths (μ : Measure Γ) [SFinite μ] (x : Γ) :
    walkReturnTimes μ = (multiplicativeWalk μ).returnLengths x := by
  ext n
  simp [mem_walkReturnTimes, Kernel.mem_returnLengths,
    multiplicativeWalk_pow_apply_singleton_self]

/-- An irreducible random walk has at least one positive return time to `1`. -/
theorem IsIrreducibleWalk.walkReturnTimes_nonempty {μ : Measure Γ} [SFinite μ]
    (h : IsIrreducibleWalk μ) : (walkReturnTimes μ).Nonempty := by
  obtain ⟨n, hn_pos, hn⟩ := h.exists_pos_mconvolutionPower 1
  exact ⟨n, hn_pos, hn⟩

end ReturnAndPeriod

/-- The period of the multiplicative random walk with step law `μ`, defined as the greatest common
divisor of its positive return times to `1`. -/
@[expose] noncomputable def walkPeriod {Γ : Type*} [Group Γ] [MeasurableSpace Γ]
    (μ : Measure Γ) : ℕ :=
  Nat.setGcd (walkReturnTimes μ)

/-- Defining identity of `walkPeriod`. -/
theorem walkPeriod_def {Γ : Type*} [Group Γ] [MeasurableSpace Γ] (μ : Measure Γ) :
    walkPeriod μ = Nat.setGcd (walkReturnTimes μ) := rfl

/-- The walk period divides every positive return time to `1`. -/
theorem walkPeriod_dvd_of_mem_walkReturnTimes {Γ : Type*} [Group Γ] [MeasurableSpace Γ]
    {μ : Measure Γ} {n : ℕ} (hn : n ∈ walkReturnTimes μ) : walkPeriod μ ∣ n :=
  Nat.setGcd_dvd_of_mem hn

section PeriodProperties

variable {Γ : Type*} [Group Γ] [Countable Γ] [MeasurableSpace Γ] [MeasurableSingletonClass Γ]

/-- The walk period agrees with the Markov-chain period of `multiplicativeWalk μ` at every state
`x`. -/
theorem walkPeriod_eq_period (μ : Measure Γ) [SFinite μ] (x : Γ) :
    walkPeriod μ = (multiplicativeWalk μ).period x := by
  rw [walkPeriod_def, Kernel.period_def, walkReturnTimes_eq_returnLengths μ x]

/-- The period of an irreducible random walk is positive. -/
theorem IsIrreducibleWalk.walkPeriod_pos {μ : Measure Γ} [SFinite μ] (h : IsIrreducibleWalk μ) :
    0 < walkPeriod μ := by
  obtain ⟨n, hn⟩ := h.walkReturnTimes_nonempty
  refine Nat.pos_of_ne_zero fun h0 ↦ ?_
  rw [walkPeriod_def, Nat.setGcd_eq_zero_iff] at h0
  exact hn.1.ne' (h0 hn)

/-- Every sufficiently large multiple of the period of an irreducible walk is a return time to
`1`. -/
theorem IsIrreducibleWalk.eventually_mem_walkReturnTimes_of_dvd {μ : Measure Γ} [SFinite μ]
    (h : IsIrreducibleWalk μ) :
    ∀ᶠ k in Filter.atTop, walkPeriod μ * k ∈ walkReturnTimes μ := by
  have hmem := Nat.eventually_mem_of_setGcd_dvd (s := walkReturnTimes μ)
    fun a ha b hb ↦ add_mem_walkReturnTimes ha hb
  rw [Filter.eventually_atTop] at hmem ⊢
  obtain ⟨N, hN⟩ := hmem
  refine ⟨max N 1, fun k hk ↦ ?_⟩
  have hle : N ≤ walkPeriod μ * k :=
    (le_max_left N 1).trans (hk.trans (Nat.le_mul_of_pos_left k h.walkPeriod_pos))
  exact hN _ hle (dvd_mul_right _ _)

end PeriodProperties

/-- A multiplicative random walk is aperiodic when its period equals `1`. -/
@[expose] def IsAperiodicWalk {Γ : Type*} [Group Γ] [MeasurableSpace Γ] (μ : Measure Γ) : Prop :=
  walkPeriod μ = 1

/-- Defining identity of `IsAperiodicWalk`. -/
theorem isAperiodicWalk_def {Γ : Type*} [Group Γ] [MeasurableSpace Γ] {μ : Measure Γ} :
    IsAperiodicWalk μ ↔ walkPeriod μ = 1 := Iff.rfl

/-- Aperiodicity means the gcd of the positive return times to `1` equals `1`. -/
theorem isAperiodicWalk_iff {Γ : Type*} [Group Γ] [MeasurableSpace Γ] {μ : Measure Γ} :
    IsAperiodicWalk μ ↔ Nat.setGcd (walkReturnTimes μ) = 1 := Iff.rfl

section AperiodicProperties

variable {Γ : Type*} [Group Γ] [Countable Γ] [MeasurableSpace Γ] [MeasurableSingletonClass Γ]

private lemma isIrreducibleWalk_neZero {μ : Measure Γ} [SFinite μ] (h : IsIrreducibleWalk μ) :
    NeZero μ := by
  refine ⟨fun h0 ↦ ?_⟩
  obtain ⟨n, hn_pos, hn⟩ := h.exists_pos_mconvolutionPower 1
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn_pos.ne'
  simp [h0] at hn

/-- For an irreducible random walk, walk aperiodicity is equivalent to Markov-chain aperiodicity
of `multiplicativeWalk μ`. -/
theorem IsIrreducibleWalk.isAperiodicWalk_iff_isAperiodic {μ : Measure Γ} [SFinite μ]
    (h : IsIrreducibleWalk μ) :
    IsAperiodicWalk μ ↔ (multiplicativeWalk μ).IsAperiodic := by
  have hne : NeZero μ := isIrreducibleWalk_neZero h
  have hirr : (multiplicativeWalk μ).IsIrreducible Measure.count :=
    isIrreducibleWalk_iff_isIrreducible_count.mp h
  rw [Kernel.isAperiodic_iff_period_eq_one (1 : Γ), ← walkPeriod_eq_period μ 1, isAperiodicWalk_def]

/-- In an irreducible aperiodic walk, the identity element receives positive mass at all
sufficiently large times. -/
theorem IsAperiodicWalk.eventually_pos_mconvolutionPower_one {μ : Measure Γ} [SFinite μ]
    (ha : IsAperiodicWalk μ) (hirr : IsIrreducibleWalk μ) :
    ∀ᶠ n in Filter.atTop, 0 < (mconvolutionPower μ n) {1} := by
  have hret := hirr.eventually_mem_walkReturnTimes_of_dvd
  rw [isAperiodicWalk_def.mp ha] at hret
  filter_upwards [hret] with n hn
  simpa using hn.2

/-- In an irreducible aperiodic walk, every group element receives positive mass at all
sufficiently large times. -/
theorem IsAperiodicWalk.eventually_pos_mconvolutionPower {μ : Measure Γ} [SFinite μ]
    (ha : IsAperiodicWalk μ) (hirr : IsIrreducibleWalk μ) (x : Γ) :
    ∀ᶠ n in Filter.atTop, 0 < (mconvolutionPower μ n) {x} := by
  obtain ⟨k, _, hk⟩ := hirr.exists_pos_mconvolutionPower x
  have hone := ha.eventually_pos_mconvolutionPower_one hirr
  rw [Filter.eventually_atTop] at hone ⊢
  obtain ⟨N, hN⟩ := hone
  refine ⟨N + k, fun n hn ↦ ?_⟩
  have hsub : 0 < (mconvolutionPower μ (n - k)) {1} := hN (n - k) (by omega)
  have hmul : 0 < (mconvolutionPower μ (n - k)) {1} * (mconvolutionPower μ k) {x} :=
    ENNReal.mul_pos hsub.ne' hk.ne'
  rw [← Nat.sub_add_cancel (by omega : k ≤ n)]
  exact hmul.trans_le (by simpa using mul_le_mconvolutionPower_add μ (n - k) k 1 x)

end AperiodicProperties

end IrreducibilityAndPeriod

end Papers.arxiv_2209_00319
