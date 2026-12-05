module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Caroline Hillairet, Anthony Reveillac, "On
   the chaotic expansion for counting processes", arXiv:2209.01972,
   https://arxiv.org/abs/2209.01972, DOI: https://doi.org/10.1214/24-ejp1193. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Probability.PointProcess.PoissonConfigMeasure
public import Mathlib.Data.Fin.Tuple.Sort
public import Mathlib.Probability.Process.Filtration
public import TauCeti.MeasureTheory.Measure.NNReal

import Mathlib.MeasureTheory.Function.LpSeminorm.Basic

/-!
# Preliminaries, Poisson Configuration Space, and Iterated Difference Operators

Formalizes Section 2.1 and Section 2.2.1 of Hillairet and Réveillac, *On the chaotic expansion for
counting processes* (`arXiv:2209.01972`):

- State space $\mathbb{X} = \mathbb{R}_+ \times \mathbb{R}_+$ (`SpaceX`), product Lebesgue
  intensity `lebesgueX`, bounded rectangles `rectTM`, empty integer sum/product conventions
  (`intSum`, `intProd`), time-ordering of tuples (`orderByTime`), and symmetric / tensor-power
  kernels (`IsSymmetricFun`, `tensorPow`).
- Canonical Poisson configuration space `ConfigX := PointConfig SpaceX`, unit-rate Poisson law
  `poissonP`, canonical random measure `canonN`, natural history filtration `natFiltration`,
  multi-point insertion operators `addPoints`, and first-order and iterated Malliavin difference
  operators `diffOp`, `diffOne`, and `iterDiff` with the alternating subset-sum expansion.

## Main declarations

- `Papers.«arxiv-2209.01972».SpaceX`, `Papers.«arxiv-2209.01972».lebesgueX`,
  `Papers.«arxiv-2209.01972».rectTM`, `Papers.«arxiv-2209.01972».intSum`,
  `Papers.«arxiv-2209.01972».intProd`, `Papers.«arxiv-2209.01972».orderByTime`,
  `Papers.«arxiv-2209.01972».IsSymmetricFun`, `Papers.«arxiv-2209.01972».tensorPow`.
- `Papers.«arxiv-2209.01972».ConfigX`, `Papers.«arxiv-2209.01972».poissonP`,
  `Papers.«arxiv-2209.01972».canonN`, `Papers.«arxiv-2209.01972».isPoissonRandomMeasure_canonN`,
  `Papers.«arxiv-2209.01972».natFiltration`, `Papers.«arxiv-2209.01972».addPoints`,
  `Papers.«arxiv-2209.01972».addOnePoint`, `Papers.«arxiv-2209.01972».diffOp`,
  `Papers.«arxiv-2209.01972».diffOne`, `Papers.«arxiv-2209.01972».iterDiff`,
  `Papers.«arxiv-2209.01972».iterDiff_eq_sum_powerset`.

## Source correspondence

- `main.tex` (`\label{section:preliminaries}`):
  - `\label{convention:sums}`: `intSum`, `intSum_of_gt`, `intProd`, `intProd_of_gt`.
  - `\label{eq:X}`: `SpaceX`, `lebesgueX`, `rectTM`.
  - `\label{notation:ordered}`: `orderByTime`, `monotone_fst_orderByTime`.
  - `\label{definition:L2j}`, `\label{definition:symm2}`, `\label{eq:otimes}`:
    `IsSymmetricFun`, `tensorPow`.
  - `\label{definitin:shifts}`, `\label{eq:addjumpsum}`: `addPoints`, `addOnePoint`, `addFinset`.
  - `\label{definition:Dn}`, `\label{eq:Dn}`: `diffOp`, `diffOne`.
  - `\label{prop:Dnaltenative}`: `iterDiff`, `iterDiff_eq_sum_powerset`, `iterDiff_comp_equiv`.
-/

public section

noncomputable section

open Filter Finset Function MeasureTheory ProbabilityTheory Set TauCeti TauCeti.Probability
open scoped BigOperators ENNReal NNReal ProbabilityTheory

namespace Papers.arxiv_2209_01972

/-! ### 1. State Space, Conventions, Time Ordering, and Symmetric Kernels -/

/-- State space $\mathbb{X} := \mathbb{R}_+ \times \mathbb{R}_+$ of event times and marks. -/
abbrev SpaceX : Type := ℝ≥0 × ℝ≥0

/-- Unit Lebesgue product measure $dx = dt \, d\theta$ on $\mathbb{X} = \mathbb{R}_+^2$. -/
def lebesgueX : Measure SpaceX := Measure.prod nnvolume nnvolume

/-- Definitional unfolding of `lebesgueX`. -/
lemma lebesgueX_def : lebesgueX = Measure.prod nnvolume nnvolume := (rfl)

/-- `lebesgueX` is `σ`-finite. -/
instance instSigmaFiniteLebesgueX : SigmaFinite lebesgueX := by
  rw [lebesgueX_def]
  infer_instance

/-- `lebesgueX` is locally finite. -/
instance instIsLocallyFiniteMeasureLebesgueX : IsLocallyFiniteMeasure lebesgueX := by
  rw [lebesgueX_def]
  infer_instance

/-- `lebesgueX` has no atoms (`NullSingletonClass`). -/
instance instNullSingletonClassLebesgueX : NullSingletonClass lebesgueX := by
  refine ⟨fun p ↦ ?_⟩
  rw [lebesgueX_def, ← Set.singleton_prod_singleton, Measure.prod_prod]
  simp

/-- Bounded time-mark rectangle $[0, T] \times [0, M] \subseteq \mathbb{X}$. -/
def rectTM (T M : ℝ≥0) : Set SpaceX := Icc 0 T ×ˢ Icc 0 M

/-- Definitional unfolding of `rectTM`. -/
lemma rectTM_def (T M : ℝ≥0) : rectTM T M = Icc 0 T ×ˢ Icc 0 M := (rfl)

@[simp, grind =] lemma mem_rectTM_iff {T M : ℝ≥0} {x : SpaceX} :
    x ∈ rectTM T M ↔ x.1 ≤ T ∧ x.2 ≤ M := by
  simp [rectTM_def, Prod.le_def]

/-- Measurability of the bounded rectangle `rectTM T M`. -/
theorem measurableSet_rectTM (T M : ℝ≥0) : MeasurableSet (rectTM T M) :=
  measurableSet_Icc.prod measurableSet_Icc

/-- Finite Lebesgue product measure `M * T` of `rectTM T M`. -/
theorem lebesgueX_rectTM (T M : ℝ≥0) : lebesgueX (rectTM T M) = (T : ℝ≥0∞) * (M : ℝ≥0∞) := by
  rw [lebesgueX_def, rectTM_def, Measure.prod_prod, nnvolume_Icc, nnvolume_Icc]
  simp

/-- Finite integer-indexed sum $\sum_{i=a}^b \rho(i)$ over `Finset.Icc a b`. -/
def intSum (a b : ℤ) (ρ : ℤ → ℝ) : ℝ := ∑ i ∈ Finset.Icc a b, ρ i

/-- Definitional unfolding of `intSum`. -/
lemma intSum_def (a b : ℤ) (ρ : ℤ → ℝ) : intSum a b ρ = ∑ i ∈ Finset.Icc a b, ρ i := (rfl)

/-- Empty-range sum convention: when $a > b$, $\sum_{i=a}^b \rho(i) = 0$. -/
@[simp, grind =] theorem intSum_of_gt {a b : ℤ} (hab : b < a) (ρ : ℤ → ℝ) : intSum a b ρ = 0 := by
  simp [intSum_def, Finset.Icc_eq_empty_of_lt hab]

/-- Finite integer-indexed product $\prod_{i=a}^b \rho(i)$ over `Finset.Icc a b`. -/
def intProd (a b : ℤ) (ρ : ℤ → ℝ) : ℝ := ∏ i ∈ Finset.Icc a b, ρ i

/-- Definitional unfolding of `intProd`. -/
lemma intProd_def (a b : ℤ) (ρ : ℤ → ℝ) : intProd a b ρ = ∏ i ∈ Finset.Icc a b, ρ i := (rfl)

/-- Empty-range product convention: when $a > b$, $\prod_{i=a}^b \rho(i) = 1$. -/
@[simp, grind =] theorem intProd_of_gt {a b : ℤ} (hab : b < a) (ρ : ℤ → ℝ) : intProd a b ρ = 1 := by
  simp [intProd_def, Finset.Icc_eq_empty_of_lt hab]

/-- Time-ordered rearrangement $(x_{(1)}, \dots, x_{(k)})$ of $x \in \mathbb{X}^k$ with
$0 \le t_{(1)} \le \dots \le t_{(k)}$. -/
def orderByTime {k : ℕ} (x : Fin k → SpaceX) : Fin k → SpaceX :=
  x ∘ Tuple.sort (fun i ↦ (x i).1)

/-- Definitional unfolding of `orderByTime`. -/
lemma orderByTime_def {k : ℕ} (x : Fin k → SpaceX) :
    orderByTime x = x ∘ Tuple.sort (fun i ↦ (x i).1) := (rfl)

/-- The first coordinates (event times) of `orderByTime x` are non-decreasing. -/
theorem monotone_fst_orderByTime {k : ℕ} (x : Fin k → SpaceX) :
    Monotone (fun i ↦ (orderByTime x i).1) :=
  Tuple.monotone_sort (fun i ↦ (x i).1)

/-- The permutation induced by `orderByTime x`. -/
def orderByTimePerm {k : ℕ} (x : Fin k → SpaceX) : Equiv.Perm (Fin k) :=
  Tuple.sort (fun i ↦ (x i).1)

/-- `orderByTime x` is `x ∘ orderByTimePerm x`. -/
theorem orderByTime_eq_comp_perm {k : ℕ} (x : Fin k → SpaceX) :
    orderByTime x = x ∘ orderByTimePerm x := (rfl)

/-- Symmetry predicate for functions $f : \mathbb{X}^j \to \mathbb{R}$ invariant under all
permutations of `Fin j`. -/
def IsSymmetricFun {j : ℕ} (f : (Fin j → SpaceX) → ℝ) : Prop :=
  ∀ (σ : Equiv.Perm (Fin j)) (x : Fin j → SpaceX), f (x ∘ σ) = f x

/-- Definitional unfolding of `IsSymmetricFun`. -/
lemma isSymmetricFun_def {j : ℕ} (f : (Fin j → SpaceX) → ℝ) :
    IsSymmetricFun f =
      (∀ (σ : Equiv.Perm (Fin j)) (x : Fin j → SpaceX), f (x ∘ σ) = f x) := (rfl)

@[simp, grind =] theorem isSymmetricFun_iff {j : ℕ} {f : (Fin j → SpaceX) → ℝ} :
    IsSymmetricFun f ↔
      ∀ (σ : Equiv.Perm (Fin j)) (x : Fin j → SpaceX), f (x ∘ σ) = f x :=
  Iff.rfl

/-- Symmetric functions are invariant under `orderByTime`. -/
theorem IsSymmetricFun.apply_orderByTime {j : ℕ} {f : (Fin j → SpaceX) → ℝ}
    (hf : IsSymmetricFun f) (x : Fin j → SpaceX) :
    f (orderByTime x) = f x :=
  hf (orderByTimePerm x) x

/-- $j$-fold symmetric tensor product $h^{\otimes j}(x_1, \dots, x_j) := \prod_{i=1}^j h(x_i)$. -/
def tensorPow (h : SpaceX → ℝ) (j : ℕ) (x : Fin j → SpaceX) : ℝ :=
  ∏ i : Fin j, h (x i)

/-- Definitional unfolding of `tensorPow`. -/
lemma tensorPow_def (h : SpaceX → ℝ) (j : ℕ) :
    tensorPow h j = fun x : Fin j → SpaceX ↦ ∏ i : Fin j, h (x i) := (rfl)

@[simp, grind =] theorem tensorPow_apply (h : SpaceX → ℝ) (j : ℕ) (x : Fin j → SpaceX) :
    tensorPow h j x = ∏ i : Fin j, h (x i) := (rfl)

theorem tensorPow_zero (h : SpaceX → ℝ) (x : Fin 0 → SpaceX) :
    tensorPow h 0 x = 1 := by
  simp [tensorPow_apply]

/-- `tensorPow h j` is symmetric for every `h : SpaceX → ℝ`. -/
theorem isSymmetricFun_tensorPow (h : SpaceX → ℝ) (j : ℕ) :
    IsSymmetricFun (tensorPow h j) := by
  intro σ x
  simp only [tensorPow_apply, Function.comp_apply]
  exact Equiv.prod_comp σ (fun i ↦ h (x i))

/-- Measurability of `tensorPow h j` when `h` is measurable. -/
@[fun_prop] theorem measurable_tensorPow {h : SpaceX → ℝ} (hh : Measurable h) (j : ℕ) :
    Measurable (tensorPow h j) := by
  unfold tensorPow
  exact Finset.measurable_prod Finset.univ fun i _ ↦ hh.comp (measurable_pi_apply i)

/-! ### 2. Canonical Poisson Configuration Space and Natural History Filtration -/

/-- Locally finite simple configuration space $\Omega$ on $\mathbb{X} = \mathbb{R}_+^2$. -/
abbrev ConfigX : Type := PointConfig SpaceX

/-- Unit-intensity Poisson probability measure $\mathbb{P}$ on `ConfigX`. -/
def poissonP : Measure ConfigX := poissonConfigMeasure 1 lebesgueX

/-- Definitional unfolding of `poissonP`. -/
lemma poissonP_def : poissonP = poissonConfigMeasure 1 lebesgueX := (rfl)

/-- `poissonP` is a probability measure. -/
instance instIsProbabilityMeasurePoissonP : IsProbabilityMeasure poissonP := by
  rw [poissonP_def]
  infer_instance

/-- Canonical Poisson random measure $N(\omega) := \omega.\mathrm{toMeasure}$ on `ConfigX`. -/
def canonN (ω : ConfigX) : Measure SpaceX := ω.toMeasure

/-- Definitional unfolding of `canonN`. -/
lemma canonN_def (ω : ConfigX) : canonN ω = ω.toMeasure := (rfl)

/-- `canonN` is a Poisson random measure with unit Lebesgue intensity `lebesgueX` under
`poissonP`. -/
theorem isPoissonRandomMeasure_canonN :
    IsPoissonRandomMeasure poissonP canonN lebesgueX := by
  have h := isPoissonRandomMeasure_toMeasure_poissonConfigMeasure (1 : ℝ≥0) lebesgueX
  rw [one_smul] at h
  exact h

/-- Measurability of `canonN : ConfigX → Measure SpaceX`. -/
@[fun_prop] theorem measurable_canonN : Measurable canonN :=
  PointConfig.measurable_toMeasure

/-- Natural history `σ`-algebra $\mathcal{F}_t^N$ generated by counts of $N$ on measurable subsets
of $[0, t] \times \mathbb{R}_+$. -/
@[instance_reducible]
def natFiltrationSigma (t : ℝ≥0) : MeasurableSpace ConfigX :=
  ⨆ (A : Set SpaceX) (_ : MeasurableSet A) (_ : A ⊆ Icc 0 t ×ˢ univ),
    MeasurableSpace.comap (fun ω : ConfigX ↦ canonN ω A) inferInstance

/-- Monotonicity of `natFiltrationSigma` in $t \in \mathbb{R}_+$. -/
theorem natFiltrationSigma_mono : Monotone natFiltrationSigma := by
  intro s t hst
  refine iSup₂_le fun A hA ↦ iSup_le fun hsub ↦ ?_
  have hsub' : A ⊆ Icc 0 t ×ˢ univ := hsub.trans (prod_mono_left (Icc_subset_Icc_right hst))
  exact le_iSup₂_of_le A hA (le_iSup_of_le hsub' le_rfl)

/-- Every `natFiltrationSigma t` is a sub-`σ`-algebra of the Borel `σ`-algebra on `ConfigX`. -/
theorem natFiltrationSigma_le (t : ℝ≥0) :
    natFiltrationSigma t ≤ (inferInstance : MeasurableSpace ConfigX) := by
  refine iSup₂_le fun A hA ↦ iSup_le fun _ ↦ ?_
  exact ((Measure.measurable_coe hA).comp measurable_canonN).comap_le

/-- Natural history filtration $\mathbb{F}^N = (\mathcal{F}_t^N)_{t \ge 0}$ on `ConfigX`. -/
def natFiltration : Filtration ℝ≥0 (inferInstance : MeasurableSpace ConfigX) where
  seq := natFiltrationSigma
  mono' _ _ hst := natFiltrationSigma_mono hst
  le' := natFiltrationSigma_le

/-- Evaluation `ω ↦ canonN ω A` is `natFiltration t`-measurable whenever `A ⊆ [0, t] × ℝ_+`. -/
theorem measurable_canonN_apply_natFiltration {t : ℝ≥0} {A : Set SpaceX} (hA : MeasurableSet A)
    (hsub : A ⊆ Icc 0 t ×ˢ univ) :
    Measurable[natFiltration t] (fun ω : ConfigX ↦ canonN ω A) :=
  measurable_iff_comap_le.mpr (le_iSup₂_of_le A hA (le_iSup_of_le hsub le_rfl))

/-! ### 3. Add-Points Operators and Iterated Malliavin Difference Operators -/

/-- Multi-point insertion operator $\varepsilon^{+ , k}_{(x_1, \dots, x_k)}(\omega)$ adjoining
distinct atoms from $\{x_1, \dots, x_k\}$ without double-counting existing points of $\omega$. -/
def addPoints {k : ℕ} (x : Fin k → SpaceX) (ω : ConfigX) : ConfigX :=
  ω.union ⟨Set.range x, IsLocallyFiniteSet.of_finite (Set.finite_range x)⟩

/-- Definitional unfolding of `addPoints`. -/
lemma addPoints_def {k : ℕ} (x : Fin k → SpaceX) (ω : ConfigX) :
    addPoints x ω = ω.union ⟨Set.range x, IsLocallyFiniteSet.of_finite (Set.finite_range x)⟩ :=
  (rfl)

/-- Single-point insertion operator $\varepsilon_x^+(\omega) = \omega \cup \{x\}$. -/
def addOnePoint (x : SpaceX) (ω : ConfigX) : ConfigX := ω.insertPt x

/-- Definitional unfolding of `addOnePoint`. -/
lemma addOnePoint_def (x : SpaceX) (ω : ConfigX) : addOnePoint x ω = ω.insertPt x := (rfl)

/-- Insertion of points `{x j : j ∈ J}` indexed by a finset `J : Finset (Fin n)`. -/
def addFinset {n : ℕ} (x : Fin n → SpaceX) (J : Finset (Fin n)) (ω : ConfigX) : ConfigX :=
  ω.union ⟨(J.image x : Set SpaceX), IsLocallyFiniteSet.of_finite (Finset.finite_toSet _)⟩

/-- Definitional unfolding of `addFinset`. -/
lemma addFinset_def {n : ℕ} (x : Fin n → SpaceX) (J : Finset (Fin n)) (ω : ConfigX) :
    addFinset x J ω =
      ω.union ⟨(J.image x : Set SpaceX), IsLocallyFiniteSet.of_finite (Finset.finite_toSet _)⟩ :=
  (rfl)

/-- Inserting the empty finset leaves $\omega$ unchanged. -/
@[simp, grind =] theorem addFinset_empty {n : ℕ} (x : Fin n → SpaceX) (ω : ConfigX) :
    addFinset x ∅ ω = ω := by
  ext y
  simp [addFinset_def]

/-- Inserting `Finset.univ` coincides with `addPoints x ω`. -/
@[simp, grind =] theorem addFinset_univ {n : ℕ} (x : Fin n → SpaceX) (ω : ConfigX) :
    addFinset x Finset.univ ω = addPoints x ω := by
  ext y
  simp [addFinset_def, addPoints_def]

/-- Empty tuple insertion leaves $\omega$ unchanged. -/
@[simp, grind =] theorem addPoints_zero (x : Fin 0 → SpaceX) (ω : ConfigX) :
    addPoints x ω = ω := by
  ext y
  simp [addPoints_def]

/-- `addPoints` is invariant under permuting the tuple indices. -/
theorem addPoints_comp_equiv {k : ℕ} (σ : Equiv.Perm (Fin k)) (x : Fin k → SpaceX) (ω : ConfigX) :
    addPoints (x ∘ σ) ω = addPoints x ω := by
  ext y
  simp only [addPoints_def, PointConfig.pts_union, mem_union, Set.mem_range, Function.comp_apply]
  exact or_congr_right ⟨fun ⟨i, hi⟩ ↦ ⟨σ i, hi⟩, fun ⟨j, hj⟩ ↦ ⟨σ.symm j, by simpa using hj⟩⟩

/-- `addPoints` on `Fin (n + 1)` peels off the last point `x (Fin.last n)` via `addOnePoint`. -/
theorem addPoints_succ {n : ℕ} (x : Fin (n + 1) → SpaceX) (ω : ConfigX) :
    addPoints x ω = addOnePoint (x (Fin.last n)) (addPoints (Fin.init x) ω) := by
  ext y
  simp only [addPoints_def, addOnePoint_def, PointConfig.pts_union, PointConfig.pts_insertPt,
    mem_union, mem_insert_iff, Set.mem_range]
  constructor
  · rintro (hy | ⟨j, rfl⟩)
    · exact Or.inr (Or.inl hy)
    · rcases Fin.eq_castSucc_or_eq_last j with ⟨i, rfl⟩ | rfl
      · exact Or.inr (Or.inr ⟨i, rfl⟩)
      · exact Or.inl rfl
  · rintro (rfl | hy | ⟨i, rfl⟩)
    · exact Or.inr ⟨Fin.last n, rfl⟩
    · exact Or.inl hy
    · exact Or.inr ⟨i.castSucc, rfl⟩

/-- `addOnePoint x` is measurable on `ConfigX`. -/
@[fun_prop] theorem measurable_addOnePoint (x : SpaceX) : Measurable (addOnePoint x) :=
  measurable_insertPt_pair.comp (measurable_const.prodMk measurable_id)

/-- `addPoints x` is measurable on `ConfigX` for every tuple `x : Fin k → SpaceX`. -/
@[fun_prop] theorem measurable_addPoints {k : ℕ} (x : Fin k → SpaceX) :
    Measurable (addPoints x) := by
  induction k with
  | zero =>
    have heq : (addPoints x : ConfigX → ConfigX) = id := funext (addPoints_zero x)
    rw [heq]; exact measurable_id
  | succ n ih =>
    have heq : (addPoints x : ConfigX → ConfigX) =
        addOnePoint (x (Fin.last n)) ∘ addPoints (Fin.init x) :=
      funext (addPoints_succ x)
    rw [heq]
    exact (measurable_addOnePoint _).comp (ih _)

/-- `addFinset x J` is measurable on `ConfigX` for every `J : Finset (Fin n)`. -/
@[fun_prop] theorem measurable_addFinset {n : ℕ} (x : Fin n → SpaceX) (J : Finset (Fin n)) :
    Measurable (addFinset x J) := by
  have heq : addFinset x J = addPoints (fun i : Fin J.card ↦ x (J.orderEmbOfFin rfl i)) := by
    ext ω y
    simp only [addFinset_def, addPoints_def, PointConfig.pts_union, mem_union, Finset.coe_image,
      Set.mem_image, Finset.mem_coe, Set.mem_range]
    refine or_congr_right ⟨?_, ?_⟩
    · rintro ⟨j, hj, rfl⟩
      obtain ⟨i, hi⟩ := (J.orderIsoOfFin rfl).surjective ⟨j, hj⟩
      exact ⟨i, congrArg (fun z : J ↦ x z.1) hi⟩
    · rintro ⟨i, rfl⟩
      exact ⟨J.orderEmbOfFin rfl i, J.orderEmbOfFin_mem rfl i, rfl⟩
  rw [heq]
  exact measurable_addPoints _

/-- Simultaneous multi-point difference operator
$D_{(x_1, \dots, x_n)} F(\omega) :=
F(\varepsilon^{+ , n}_{(x_1, \dots, x_n)}(\omega)) - F(\omega)$. -/
def diffOp {n : ℕ} (x : Fin n → SpaceX) (F : ConfigX → ℝ) (ω : ConfigX) : ℝ :=
  F (addPoints x ω) - F ω

/-- Definitional unfolding of `diffOp`. -/
lemma diffOp_def {n : ℕ} (x : Fin n → SpaceX) (F : ConfigX → ℝ) (ω : ConfigX) :
    diffOp x F ω = F (addPoints x ω) - F ω := (rfl)

/-- First-order add-one Malliavin difference operator
$D_x F(\omega) := F(\varepsilon_x^+(\omega)) - F(\omega)$. -/
def diffOne (x : SpaceX) (F : ConfigX → ℝ) (ω : ConfigX) : ℝ :=
  F (addOnePoint x ω) - F ω

/-- Definitional unfolding of `diffOne`. -/
lemma diffOne_def (x : SpaceX) (F : ConfigX → ℝ) (ω : ConfigX) :
    diffOne x F ω = F (addOnePoint x ω) - F ω := (rfl)

/-- `diffOp` is symmetric in `(x_1, ..., x_n)`. -/
theorem diffOp_comp_equiv {n : ℕ} (σ : Equiv.Perm (Fin n)) (x : Fin n → SpaceX)
    (F : ConfigX → ℝ) (ω : ConfigX) :
    diffOp (x ∘ σ) F ω = diffOp x F ω := by
  simp [diffOp_def, addPoints_comp_equiv]

/-- $n$-th iterated Malliavin derivative $D^n_{(x_1, \dots, x_n)} F$, defined recursively by
$D^0 F = F$ and $D^{n+1}_{(x_0, \dots, x_n)} F = D_{x_n}(D^n_{(x_0, \dots, x_{n-1})} F)$. -/
def iterDiff : ∀ {n : ℕ}, (Fin n → SpaceX) → (ConfigX → ℝ) → ConfigX → ℝ
  | 0, _, F, ω => F ω
  | _ + 1, x, F, ω => diffOne (x (Fin.last _)) (iterDiff (Fin.init x) F) ω

@[simp, grind =] theorem iterDiff_zero (x : Fin 0 → SpaceX) (F : ConfigX → ℝ) (ω : ConfigX) :
    iterDiff x F ω = F ω := (rfl)

@[simp, grind =] theorem iterDiff_succ {n : ℕ} (x : Fin (n + 1) → SpaceX) (F : ConfigX → ℝ)
    (ω : ConfigX) :
    iterDiff x F ω = diffOne (x (Fin.last n)) (iterDiff (Fin.init x) F) ω := (rfl)

private lemma addOnePoint_addFinset_init {n : ℕ} (x : Fin (n + 1) → SpaceX)
    (J : Finset (Fin n)) (ω : ConfigX) :
    addOnePoint (x (Fin.last n)) (addFinset (Fin.init x) J ω) =
      addFinset x (insert (Fin.last n) (J.map Fin.castSuccEmb)) ω := by
  ext y
  simp only [addOnePoint_def, addFinset_def, PointConfig.pts_insertPt, PointConfig.pts_union,
    mem_insert_iff, mem_union, Finset.coe_insert, Finset.coe_image, Finset.coe_map,
    Fin.coe_castSuccEmb, Set.mem_image, Finset.mem_coe, Fin.init_def]
  constructor
  · rintro (rfl | hy | ⟨i, hi, rfl⟩)
    · exact Or.inr ⟨Fin.last n, Or.inl rfl, rfl⟩
    · exact Or.inl hy
    · exact Or.inr ⟨i.castSucc, Or.inr ⟨i, hi, rfl⟩, rfl⟩
  · rintro (hy | ⟨j, rfl | ⟨i, hi, rfl⟩, rfl⟩)
    · exact Or.inr (Or.inl hy)
    · exact Or.inl rfl
    · exact Or.inr (Or.inr ⟨i, hi, rfl⟩)

private lemma addFinset_map_castSucc {n : ℕ} (x : Fin (n + 1) → SpaceX)
    (J : Finset (Fin n)) (ω : ConfigX) :
    addFinset x (J.map Fin.castSuccEmb) ω = addFinset (Fin.init x) J ω := by
  ext y
  simp only [addFinset_def, PointConfig.pts_union, mem_union, Finset.coe_image, Finset.coe_map,
    Fin.coe_castSuccEmb, Set.mem_image, Finset.mem_coe, Fin.init_def]
  constructor
  · rintro (hy | ⟨j, ⟨i, hi, rfl⟩, rfl⟩)
    · exact Or.inl hy
    · exact Or.inr ⟨i, hi, rfl⟩
  · rintro (hy | ⟨i, hi, rfl⟩)
    · exact Or.inl hy
    · exact Or.inr ⟨i.castSucc, ⟨i, hi, rfl⟩, rfl⟩

/-- **Alternating subset-sum expansion of the iterated Malliavin derivative**:
$$D^n_{(x_1, \dots, x_n)} F(\omega) = \sum_{J \subseteq \{1,\dots,n\}} (-1)^{n - |J|}
F\left(\omega + \sum_{j \in J} \delta_{x_j}\right).$$ -/
theorem iterDiff_eq_sum_powerset :
    ∀ {n : ℕ} (x : Fin n → SpaceX) (F : ConfigX → ℝ) (ω : ConfigX),
      iterDiff x F ω =
        ∑ J : Finset (Fin n), (-1 : ℝ) ^ (n - J.card) * F (addFinset x J ω)
  | 0, x, F, ω => by
    rw [iterDiff_zero, Finset.univ_unique, Finset.sum_singleton]
    have hdef : (default : Finset (Fin 0)) = ∅ := rfl
    rw [hdef, Finset.card_empty, Nat.sub_self, pow_zero, one_mul, addFinset_empty]
  | n + 1, x, F, ω => by
    rw [iterDiff_succ, diffOne_def, iterDiff_eq_sum_powerset (Fin.init x) F (addOnePoint _ ω),
      iterDiff_eq_sum_powerset (Fin.init x) F ω, ← Finset.sum_sub_distrib]
    let term : Finset (Fin (n + 1)) → ℝ :=
      fun J ↦ (-1 : ℝ) ^ (n + 1 - J.card) * F (addFinset x J ω)
    have hsplit : (∑ J : Finset (Fin (n + 1)), term J) =
        (∑ J ∈ Finset.univ.filter (fun J ↦ Fin.last n ∈ J), term J) +
          (∑ J ∈ Finset.univ.filter (fun J ↦ Fin.last n ∉ J), term J) :=
      (Finset.sum_filter_add_sum_filter_not Finset.univ (fun J ↦ Fin.last n ∈ J) term).symm
    rw [hsplit]
    have hsum1 :
        (∑ J ∈ Finset.univ.filter (fun J : Finset (Fin (n + 1)) ↦ Fin.last n ∈ J), term J) =
        ∑ J : Finset (Fin n),
          term (insert (Fin.last n) (J.map Fin.castSuccEmb)) := by
      refine (Finset.sum_bij (fun J _ ↦ insert (Fin.last n) (J.map Fin.castSuccEmb))
        (fun J _ ↦ by simp) (fun J₁ _ J₂ _ h ↦ ?_) (fun S hS ↦ ?_) (fun _ _ ↦ rfl)).symm
      · have h1 : (insert (Fin.last n) (J₁.map Fin.castSuccEmb)).erase (Fin.last n) =
            (insert (Fin.last n) (J₂.map Fin.castSuccEmb)).erase (Fin.last n) :=
          congrArg (fun S ↦ S.erase (Fin.last n)) h
        rw [Finset.erase_insert (by simp), Finset.erase_insert (by simp)] at h1
        exact Finset.map_inj.mp h1
      · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hS
        refine ⟨Finset.univ.filter (fun i : Fin n ↦ i.castSucc ∈ S), Finset.mem_univ _, ?_⟩
        ext j
        rcases Fin.eq_castSucc_or_eq_last j with ⟨i, rfl⟩ | rfl
        · simp
        · simp [hS]
    have hsum2 :
        (∑ J ∈ Finset.univ.filter (fun J : Finset (Fin (n + 1)) ↦ Fin.last n ∉ J), term J) =
        ∑ J : Finset (Fin n), term (J.map Fin.castSuccEmb) := by
      refine (Finset.sum_bij (fun J _ ↦ J.map Fin.castSuccEmb)
        (fun J _ ↦ by simp) (fun _ _ _ _ h ↦ Finset.map_inj.mp h) (fun S hS ↦ ?_)
        (fun _ _ ↦ rfl)).symm
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hS
      refine ⟨Finset.univ.filter (fun i : Fin n ↦ i.castSucc ∈ S), Finset.mem_univ _, ?_⟩
      ext j
      rcases Fin.eq_castSucc_or_eq_last j with ⟨i, rfl⟩ | rfl
      · simp
      · simp [hS]
    rw [hsum1, hsum2, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun J _ ↦ ?_
    have hcard_le : J.card ≤ n := by simpa using Finset.card_le_univ J
    have hcard_ins : (insert (Fin.last n) (J.map Fin.castSuccEmb)).card = J.card + 1 := by
      rw [Finset.card_insert_of_notMem (by simp), Finset.card_map]
    have hpow1 : (-1 : ℝ) ^ (n + 1 - (J.card + 1)) = (-1 : ℝ) ^ (n - J.card) := by
      congr 1; omega
    have hpow2 : (-1 : ℝ) ^ (n + 1 - J.card) = -((-1 : ℝ) ^ (n - J.card)) := by
      have heq : n + 1 - J.card = (n - J.card) + 1 := by omega
      rw [heq, pow_succ, mul_neg_one]
    have hcomm : addFinset (Fin.init x) J (addOnePoint (x (Fin.last n)) ω) =
        addOnePoint (x (Fin.last n)) (addFinset (Fin.init x) J ω) := by
      ext y
      simp only [addFinset_def, addOnePoint_def, PointConfig.pts_union, PointConfig.pts_insertPt,
        mem_union, mem_insert_iff]
      tauto
    dsimp only [term]
    rw [hcomm, ← addOnePoint_addFinset_init, addFinset_map_castSucc, hcard_ins,
      Finset.card_map, hpow1, hpow2]
    ring

/-- The iterated Malliavin derivative `iterDiff x F ω` is symmetric in `(x_1, ..., x_n)`. -/
theorem iterDiff_comp_equiv {n : ℕ} (σ : Equiv.Perm (Fin n)) (x : Fin n → SpaceX)
    (F : ConfigX → ℝ) (ω : ConfigX) :
    iterDiff (x ∘ σ) F ω = iterDiff x F ω := by
  rw [iterDiff_eq_sum_powerset, iterDiff_eq_sum_powerset]
  let e : Finset (Fin n) ≃ Finset (Fin n) :=
    { toFun := fun J ↦ J.map σ.symm.toEmbedding
      invFun := fun J ↦ J.map σ.toEmbedding
      left_inv := fun J ↦ by ext i; simp
      right_inv := fun J ↦ by ext i; simp }
  rw [← e.sum_comp]
  refine Finset.sum_congr rfl fun J _ ↦ ?_
  have hcard : (e J).card = J.card := Finset.card_map _
  have hpts : addFinset (x ∘ σ) (e J) ω = addFinset x J ω := by
    ext y
    simp only [addFinset_def, PointConfig.pts_union, mem_union, Finset.coe_image,
      Set.mem_image, Finset.mem_coe, e, Equiv.coe_fn_mk, Finset.mem_map,
      Equiv.coe_toEmbedding, Function.comp_apply]
    constructor
    · rintro (hy | ⟨j, ⟨i, hi, rfl⟩, rfl⟩)
      · exact Or.inl hy
      · simp only [Equiv.apply_symm_apply]
        exact Or.inr ⟨i, hi, rfl⟩
    · rintro (hy | ⟨i, hi, rfl⟩)
      · exact Or.inl hy
      · exact Or.inr ⟨σ.symm i, ⟨i, hi, rfl⟩, by simp⟩
  rw [hcard, hpts]

/-- `iterDiff x` is additive in `F`. -/
theorem iterDiff_add {n : ℕ} (x : Fin n → SpaceX) (F G : ConfigX → ℝ) (ω : ConfigX) :
    iterDiff x (fun η ↦ F η + G η) ω = iterDiff x F ω + iterDiff x G ω := by
  simp only [iterDiff_eq_sum_powerset, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun J _ ↦ by ring

/-- `iterDiff x` is homogeneous in `F`. -/
theorem iterDiff_const_mul {n : ℕ} (x : Fin n → SpaceX) (c : ℝ) (F : ConfigX → ℝ) (ω : ConfigX) :
    iterDiff x (fun η ↦ c * F η) ω = c * iterDiff x F ω := by
  simp only [iterDiff_eq_sum_powerset, Finset.mul_sum]
  refine Finset.sum_congr rfl fun J _ ↦ by ring

/-- `iterDiff x` vanishes on constants for `n ≥ 1`. -/
theorem iterDiff_const {n : ℕ} (hn : 1 ≤ n) (x : Fin n → SpaceX) (c : ℝ) (ω : ConfigX) :
    iterDiff x (fun _ ↦ c) ω = 0 := by
  rcases Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0) with ⟨m, rfl⟩
  rw [iterDiff_succ]
  have hconst : iterDiff (Fin.init x) (fun _ ↦ c) = fun _ ↦
      iterDiff (Fin.init x) (fun _ ↦ c) ω := by
    ext η
    simp [iterDiff_eq_sum_powerset]
  rw [hconst, diffOne_def, sub_self]

/-- Iterated Malliavin derivative satisfies
$D^{n+k}_{(x_1,\dots,x_n, y_1,\dots,y_k)} F = D^k_{(y_1,\dots,y_k)} (D^n_{(x_1,\dots,x_n)} F)$. -/
theorem iterDiff_append {n k : ℕ} (x : Fin n → SpaceX) (y : Fin k → SpaceX)
    (F : ConfigX → ℝ) (ω : ConfigX) :
    iterDiff (Fin.append x y) F ω = iterDiff y (iterDiff x F) ω := by
  induction k generalizing ω with
  | zero =>
    rw [iterDiff_zero, iterDiff_eq_sum_powerset, iterDiff_eq_sum_powerset]
    refine Finset.sum_congr rfl fun J _ ↦ ?_
    have hpts : addFinset (Fin.append x y) J ω = addFinset x J ω := by
      ext z
      simp only [addFinset_def, PointConfig.pts_union, mem_union, Finset.coe_image,
        Set.mem_image, Finset.mem_coe]
      refine or_congr_right (exists_congr fun i ↦ and_congr_right fun _ ↦ ?_)
      have happ : Fin.append x y i = x i := by
        have hcast : i = Fin.castAdd 0 i := by ext; rfl
        conv_lhs => rw [hcast, Fin.append_left]
      rw [happ]
    rw [hpts]
    rfl
  | succ m ih =>
    have hlast : (Fin.append x y : Fin (n.add (m + 1)) → SpaceX) (Fin.last (n.add m)) =
        y (Fin.last m) := by
      have hcast : Fin.last (n.add m) = Fin.natAdd n (Fin.last m) := by
        ext; simp [Nat.add_eq]
      rw [hcast, Fin.append_right]
    have hinit : Fin.init (Fin.append x y : Fin (n.add (m + 1)) → SpaceX) =
        Fin.append x (Fin.init y) := by
      funext i
      rcases i with ⟨i, hi⟩
      simp only [Nat.add_eq] at hi
      by_cases hin : i < n
      · have hi1 : i < n.add (m + 1) := by simp only [Nat.add_eq]; omega
        have hi2 : i < n.add m := by simp only [Nat.add_eq]; omega
        have h1 : (⟨i, hi1⟩ : Fin (n.add (m + 1))) = Fin.castAdd (m + 1) ⟨i, hin⟩ := rfl
        have h2 : (⟨i, hi2⟩ : Fin (n.add m)) = Fin.castAdd m ⟨i, hin⟩ := rfl
        change Fin.append x y (⟨i, hi1⟩ : Fin (n.add (m + 1))) =
          Fin.append x (Fin.init y) (⟨i, hi2⟩ : Fin (n.add m))
        rw [h1, h2, Fin.append_left, Fin.append_left]
      · have hi1 : i < n.add (m + 1) := by simp only [Nat.add_eq]; omega
        have hi2 : i < n.add m := by simp only [Nat.add_eq]; omega
        have h1 : (⟨i, hi1⟩ : Fin (n.add (m + 1))) =
            Fin.natAdd n ⟨i - n, by omega⟩ := by
          ext; simp [Nat.add_eq]; omega
        have h2 : (⟨i, hi2⟩ : Fin (n.add m)) = Fin.natAdd n ⟨i - n, by omega⟩ := by
          ext; simp [Nat.add_eq]; omega
        change Fin.append x y (⟨i, hi1⟩ : Fin (n.add (m + 1))) =
          Fin.append x (Fin.init y) (⟨i, hi2⟩ : Fin (n.add m))
        rw [h1, h2, Fin.append_right, Fin.append_right]
        rfl
    have hsucc : iterDiff (Fin.append x y) F ω =
        diffOne ((Fin.append x y : Fin (n.add (m + 1)) → SpaceX) (Fin.last (n.add m)))
          (iterDiff (Fin.init (Fin.append x y : Fin (n.add (m + 1)) → SpaceX)) F) ω :=
      iterDiff_succ (Fin.append x y : Fin (n.add (m + 1)) → SpaceX) F ω
    rw [hsucc, hlast, hinit]
    simp only [diffOne_def, ih]
    rfl

/-- Measurability of `ω ↦ iterDiff x F ω` when `F` is measurable. -/
@[fun_prop] theorem measurable_iterDiff {n : ℕ} (x : Fin n → SpaceX) {F : ConfigX → ℝ}
    (hF : Measurable F) :
    Measurable (iterDiff x F) := by
  have heq : iterDiff x F = fun ω ↦
      ∑ J : Finset (Fin n), (-1 : ℝ) ^ (n - J.card) * F (addFinset x J ω) :=
    funext (iterDiff_eq_sum_powerset x F)
  rw [heq]
  exact Finset.measurable_sum Finset.univ fun J _ ↦
    measurable_const.mul (hF.comp (measurable_addFinset x J))

end Papers.arxiv_2209_01972
