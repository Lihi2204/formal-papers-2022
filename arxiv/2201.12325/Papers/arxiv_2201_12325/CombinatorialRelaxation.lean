module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sundara Rajan Srinivasavaradhan, Pavlos
   Nikolopoulos, Christina Fragouli, Suhas Diggavi, "Improving Group Testing via Gradient
   Descent", arXiv:2201.12325 (v1), https://arxiv.org/abs/2201.12325. Original paper copyright
   (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Optimization.CrossEntropy.Bernoulli
public import PaperLib.Optimization.IntegerProgramming.UnitCommitment.MatrixSum
public import PaperLib.Probability.Percolation.BernoulliProduct

/-!
# Combinatorial Relaxation over Bernoulli Product Measures

This module formalizes the combinatorial relaxation principle for minimization over the Boolean
hypercube $\iota \to \{0, 1\}$ via independent Bernoulli product measures on $[0, 1]^\iota$,
together with its optimal-value equivalence and almost-sure / support recovery of binary
minimizers.

Given an arbitrary objective $g : (\iota \to \mathrm{Bool}) \to \mathbb{R}$ over a finite index
type $\iota$, define its multilinear continuous extension $f(q) = \mathbb{E}_{X \sim
\bigotimes_i \mathrm{Ber}(q_i)}[g(X)]$. Then:

1. For every $q \in [0, 1]^\iota$, $f(q) \ge \min_x g(x)$.
2. Embedding any combinatorial minimizer $x^*$ as a deterministic parameter vector
   $q^*_i = \mathbf{1}_{x^*_i}$ achieves $f(q^*) = g(x^*)$ and minimizes $f$ on $[0, 1]^\iota$.
3. Consequently, $\inf_{q \in [0, 1]^\iota} f(q) = \min_{x \in \{0, 1\}^\iota} g(x)$ and the set
   of global minimal values coincides.
4. For **every** global minimizer $q^*$ of $f$ over $[0, 1]^\iota$, every configuration $x$ in the
   support of $\bigotimes_i \mathrm{Ber}(q^*_i)$ (in particular, every consistent binary rounding of
   $q^*$) minimizes $g$, so $X \sim \bigotimes_i \mathrm{Ber}(q^*_i)$ minimizes $g$ with
   probability $1$.
5. Equivalent formulations over the real unit box $\{q : \iota \to \mathbb{R} \mid q \in
   [0, 1]^\iota\}$ and binary vector/matrix embeddings are also established in Lean with
   standard axioms.

## Main declarations

- `Papers.arxiv_2201_12325.bernoulliRelObj`: continuous relaxation objective
  $q \mapsto \int g(x)\,d\mathbb{P}_q(x)$ on $\iota \to [0, 1]$.
- `Papers.arxiv_2201_12325.bernoulliRelObj_eq_sum_bernoulliProdWeight`: explicit multilinear sum
  expansion $\sum_x \prod_i q_i^{x_i}(1 - q_i)^{1 - x_i} g(x)$.
- `Papers.arxiv_2201_12325.boolVecToUnitInterval`, `Papers.arxiv_2201_12325.boolVecToRealVec`,
  `Papers.arxiv_2201_12325.boolMatToRealMat`: deterministic embeddings of Boolean configurations
  and matrices into $[0, 1]^\iota$, $\mathbb{R}^\iota$, and real matrices.
- `Papers.arxiv_2201_12325.exists_isMinOn_hypercube`,
  `Papers.arxiv_2201_12325.le_bernoulliRelObj_of_isMinOn`,
  `Papers.arxiv_2201_12325.isMinOn_boolVecToUnitInterval`,
  `Papers.arxiv_2201_12325.isLeast_bernoulliRelObj_iff_isLeast_hypercube`,
  `Papers.arxiv_2201_12325.sInf_range_bernoulliRelObj_eq_sInf_range`: relaxation lower bound,
  attainment, and minimum-value equivalence.
- `Papers.arxiv_2201_12325.combRelaxation_support_isMinOn`,
  `Papers.arxiv_2201_12325.combRelaxation_prob_isMinOn_eq_one`,
  `Papers.arxiv_2201_12325.ae_isMinOn_of_isMinOn_bernoulliRelObj`,
  `Papers.arxiv_2201_12325.isMinOn_round_of_isMinOn_bernoulliRelObj`: support, probability-$1$,
  almost-everywhere, and consistent-rounding recovery of optimal binary solutions.
- `Papers.arxiv_2201_12325.bernoulliRelObjReal`,
  `Papers.arxiv_2201_12325.isLeast_bernoulliRelObjReal_unitBox_iff`,
  `Papers.arxiv_2201_12325.isMinOn_unitBox_of_binary`: real unit-box relaxation counterparts.
- `Papers.arxiv_2201_12325.exists_combRelaxation_witness_fin2`,
  `Papers.arxiv_2201_12325.exists_combRelaxation_interior_witness_fin2`: non-vacuity witnesses on
  `Fin 2`.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2201.12325v1`):

- Section 2.2 (Lemma 1, Eqs. (6)–(7), `main.tex:230–254`):
  `bernoulliRelObj`, `bernoulliRelObjReal`, `isLeast_bernoulliRelObj_iff_isLeast_hypercube`,
  `sInf_range_bernoulliRelObj_eq_sInf_range`, `isLeast_bernoulliRelObjReal_unitBox_iff`.
- Appendix A (Eqs. (13)–(14), `main.tex:501–520`, and recovery of
  sampled solutions): `le_bernoulliRelObj_of_isMinOn`, `isMinOn_boolVecToUnitInterval`,
  `isMinOn_unitBox_of_binary`, `combRelaxation_support_isMinOn`,
  `combRelaxation_prob_isMinOn_eq_one`, `ae_isMinOn_of_isMinOn_bernoulliRelObj`,
  `isMinOn_round_of_isMinOn_bernoulliRelObj`.

## Formalization Notes

None.
-/

public section

open MeasureTheory Finset Set PaperLib

namespace Papers.arxiv_2201_12325

/-! ### Continuous relaxation objective and deterministic binary embeddings -/

section RelaxationObjective

variable {ι : Type*}

/-- Continuous relaxation objective `q ↦ ∫ x, g x ∂(ProbabilityTheory.bernoulliProdMeasure q)`
extending a hypercube objective `g : (ι → Bool) → ℝ` to `ι → unitInterval`. -/
@[expose, nolint defsWithUnderscore]
noncomputable def bernoulliRelObj (g : (ι → Bool) → ℝ) (q : ι → unitInterval) : ℝ :=
  ∫ x, g x ∂(ProbabilityTheory.bernoulliProdMeasure q)

/-- Definitional expansion of `bernoulliRelObj`. -/
theorem bernoulliRelObj_def (g : (ι → Bool) → ℝ) :
    bernoulliRelObj g = fun q ↦ ∫ x, g x ∂(ProbabilityTheory.bernoulliProdMeasure q) := rfl

/-- Pointwise evaluation of `bernoulliRelObj`. -/
@[simp, grind =]
theorem bernoulliRelObj_apply (g : (ι → Bool) → ℝ) (q : ι → unitInterval) :
    bernoulliRelObj g q = ∫ x, g x ∂(ProbabilityTheory.bernoulliProdMeasure q) := rfl

/-- Finite multilinear expansion of `bernoulliRelObj g q` in terms of product Bernoulli weights. -/
theorem bernoulliRelObj_eq_sum_bernoulliProdWeight [Fintype ι] [DecidableEq ι]
    (g : (ι → Bool) → ℝ) (q : ι → unitInterval) :
    bernoulliRelObj g q =
      ∑ x : ι → Bool,
        Optimization.CrossEntropy.bernoulliProdWeight (fun i ↦ (q i : ℝ)) x * g x := by
  rw [bernoulliRelObj_apply, ProbabilityTheory.integral_bernoulliProdMeasure_fintype, tsum_fintype]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  rw [Optimization.CrossEntropy.bernoulliProdWeight_apply]

/-- Embed a Boolean configuration `x : ι → Bool` into `ι → unitInterval` via `true ↦ 1` and
`false ↦ 0`. -/
@[expose, nolint defsWithUnderscore]
def boolVecToUnitInterval (x : ι → Bool) : ι → unitInterval :=
  fun i ↦ if x i then 1 else 0

/-- Definitional expansion of `boolVecToUnitInterval`. -/
theorem boolVecToUnitInterval_def (x : ι → Bool) :
    boolVecToUnitInterval x = fun i ↦ if x i then 1 else 0 := rfl

/-- Coordinatewise evaluation of `boolVecToUnitInterval`. -/
@[simp, grind =]
theorem boolVecToUnitInterval_apply (x : ι → Bool) (i : ι) :
    boolVecToUnitInterval x i = if x i then 1 else 0 := rfl

/-- The embedding `boolVecToUnitInterval` is injective. -/
theorem boolVecToUnitInterval_injective :
    Function.Injective (boolVecToUnitInterval (ι := ι)) := by
  intro x y hxy
  ext i
  have hi := congrFun hxy i
  cases hx : x i <;> cases hy : y i <;> simp_all [boolVecToUnitInterval_apply]

/-- At a deterministic binary parameter `boolVecToUnitInterval x`, the product Bernoulli measure
collapses to the Dirac mass at `x`. -/
@[simp]
theorem bernoulliProdMeasure_boolVecToUnitInterval_eq_dirac (x : ι → Bool) :
    ProbabilityTheory.bernoulliProdMeasure (boolVecToUnitInterval x) = Measure.dirac x := by
  rw [ProbabilityTheory.bernoulliProdMeasure_def]
  have hcoord :
      (fun i ↦ ProbabilityTheory.bernoulliMeasure true false (boolVecToUnitInterval x i)) =
        fun i ↦ Measure.dirac (x i) := by
    ext1 i
    cases hx : x i <;> simp [boolVecToUnitInterval_apply, hx]
  rw [hcoord, Measure.infinitePi_dirac]

/-- Evaluating the continuous relaxation objective at a binary parameter vector recovers `g x`. -/
theorem bernoulliRelObj_boolVecToUnitInterval [Finite ι] (g : (ι → Bool) → ℝ) (x : ι → Bool) :
    bernoulliRelObj g (boolVecToUnitInterval x) = g x := by
  rw [bernoulliRelObj_apply, bernoulliProdMeasure_boolVecToUnitInterval_eq_dirac,
    integral_dirac]

/-- Embed a Boolean configuration `x : ι → Bool` into `ι → ℝ` via `true ↦ 1` and `false ↦ 0`. -/
@[expose, nolint defsWithUnderscore]
def boolVecToRealVec (x : ι → Bool) : ι → ℝ :=
  fun i ↦ if x i then 1 else 0

/-- Definitional expansion of `boolVecToRealVec`. -/
theorem boolVecToRealVec_def (x : ι → Bool) :
    boolVecToRealVec x = fun i ↦ if x i then 1 else 0 := rfl

/-- Coordinatewise evaluation of `boolVecToRealVec`. -/
@[simp, grind =]
theorem boolVecToRealVec_apply (x : ι → Bool) (i : ι) :
    boolVecToRealVec x i = if x i then 1 else 0 := rfl

/-- Coercing `boolVecToUnitInterval x` coordinatewise to `ℝ` yields `boolVecToRealVec x`. -/
theorem coe_boolVecToUnitInterval (x : ι → Bool) :
    (fun i ↦ (boolVecToUnitInterval x i : ℝ)) = boolVecToRealVec x := by
  ext i
  cases hx : x i <;> simp [boolVecToUnitInterval_apply, boolVecToRealVec_apply, hx]

/-- The real embedding `boolVecToRealVec` is injective. -/
theorem boolVecToRealVec_injective : Function.Injective (boolVecToRealVec (ι := ι)) := by
  intro x y hxy
  ext i
  have hi := congrFun hxy i
  cases hx : x i <;> cases hy : y i <;> simp_all [boolVecToRealVec_apply]

/-- Every `boolVecToRealVec x` is a binary vector in `{0, 1}^ι`. -/
theorem isBinaryVec_boolVecToRealVec (x : ι → Bool) :
    UnitCommitment.IsBinaryVec (boolVecToRealVec x) := by
  intro i
  cases x i <;> simp [boolVecToRealVec_apply]

/-- Every `boolVecToRealVec x` lies in the unit box `[0, 1]^ι`. -/
theorem isUnitBoxVec_boolVecToRealVec (x : ι → Bool) :
    UnitCommitment.IsUnitBoxVec (boolVecToRealVec x) :=
  (isBinaryVec_boolVecToRealVec x).isUnitBoxVec

/-- Every binary real vector `v : ι → ℝ` arises from a unique Boolean vector via
`boolVecToRealVec`. -/
theorem exists_boolVecToRealVec_of_isBinaryVec {v : ι → ℝ} (hv : UnitCommitment.IsBinaryVec v) :
    ∃ x : ι → Bool, boolVecToRealVec x = v := by
  classical
  refine ⟨fun i ↦ decide (v i = 1), ?_⟩
  ext i
  rcases hv i with h0 | h1
  · simp [boolVecToRealVec_apply, h0]
  · simp [boolVecToRealVec_apply, h1]

/-- The range of `boolVecToRealVec` coincides with `{v : ι → ℝ | UnitCommitment.IsBinaryVec v}`. -/
theorem range_boolVecToRealVec :
    Set.range (boolVecToRealVec (ι := ι)) = {v : ι → ℝ | UnitCommitment.IsBinaryVec v} := by
  ext v
  exact ⟨fun ⟨x, hx⟩ ↦ hx ▸ isBinaryVec_boolVecToRealVec x,
    fun hv ↦ exists_boolVecToRealVec_of_isBinaryVec hv⟩

/-- Embed a Boolean matrix `G : m → n → Bool` into `Matrix m n ℝ` via `true ↦ 1` and `false ↦ 0`.
-/
@[expose, nolint defsWithUnderscore]
def boolMatToRealMat {m n : Type*} (G : m → n → Bool) : Matrix m n ℝ :=
  Matrix.of fun i j ↦ if G i j then 1 else 0

/-- Definitional expansion of `boolMatToRealMat`. -/
theorem boolMatToRealMat_def {m n : Type*} (G : m → n → Bool) :
    boolMatToRealMat G = Matrix.of fun i j ↦ if G i j then 1 else 0 := rfl

/-- Entrywise evaluation of `boolMatToRealMat`. -/
@[simp, grind =]
theorem boolMatToRealMat_apply {m n : Type*} (G : m → n → Bool) (i : m) (j : n) :
    boolMatToRealMat G i j = if G i j then 1 else 0 := rfl

/-- Uncurrying `boolMatToRealMat G` agrees with `boolVecToRealVec (Function.uncurry G)`. -/
@[simp]
theorem uncurry_boolMatToRealMat {m n : Type*} (G : m → n → Bool) :
    Function.uncurry (boolMatToRealMat G) = boolVecToRealVec (Function.uncurry G) := rfl

/-- Every `boolMatToRealMat G` is a binary matrix in `{0, 1}^{m × n}`. -/
theorem isBinaryMatrix_boolMatToRealMat {m n : Type*} (G : m → n → Bool) :
    UnitCommitment.IsBinaryMatrix (boolMatToRealMat G) := by
  intro i j
  cases G i j <;> simp [boolMatToRealMat_apply]

/-- Every `boolMatToRealMat G` lies in the matrix unit box `[0, 1]^{m × n}`. -/
theorem isUnitBoxMatrix_boolMatToRealMat {m n : Type*} (G : m → n → Bool) :
    UnitCommitment.IsUnitBoxMatrix (boolMatToRealMat G) :=
  (isBinaryMatrix_boolMatToRealMat G).isUnitBoxMatrix

/-- A real matrix `A : Matrix m n ℝ` is binary iff its uncurried vector is binary. -/
theorem isBinaryMatrix_iff_isBinaryVec_uncurry {m n R : Type*} [Zero R] [One R]
    (A : Matrix m n R) :
    UnitCommitment.IsBinaryMatrix A ↔ UnitCommitment.IsBinaryVec (Function.uncurry A) :=
  ⟨fun h ⟨i, j⟩ ↦ h i j, fun h i j ↦ h (i, j)⟩

/-- A real matrix `A : Matrix m n ℝ` lies in the unit box iff its uncurried vector does. -/
theorem isUnitBoxMatrix_iff_isUnitBoxVec_uncurry {m n R : Type*} [Zero R] [One R] [LE R]
    (A : Matrix m n R) :
    UnitCommitment.IsUnitBoxMatrix A ↔ UnitCommitment.IsUnitBoxVec (Function.uncurry A) :=
  ⟨fun h ⟨i, j⟩ ↦ h i j, fun h i j ↦ h (i, j)⟩

end RelaxationObjective

/-! ### Optimal-value equivalence and recovery of binary minimizers -/

section RelaxationEquivalence

variable {ι : Type*}

/-- Every real-valued function on the finite Boolean hypercube `ι → Bool` attains a global
minimum. -/
theorem exists_isMinOn_hypercube [Finite ι] (g : (ι → Bool) → ℝ) :
    ∃ xStar : ι → Bool, IsMinOn g Set.univ xStar := by
  classical
  let _ : Fintype (ι → Bool) := Fintype.ofFinite (ι → Bool)
  obtain ⟨xStar, _, hxStar⟩ := Finset.exists_min_image Finset.univ g
    ⟨fun _ ↦ false, Finset.mem_univ _⟩
  exact ⟨xStar, fun y _ ↦ hxStar y (Finset.mem_univ y)⟩

/-- For any global minimizer `xStar` of `g` on the hypercube and any `q : ι → unitInterval`, the
relaxed objective `bernoulliRelObj g q` is bounded below by `g xStar`. -/
theorem le_bernoulliRelObj_of_isMinOn [Finite ι] {g : (ι → Bool) → ℝ} {xStar : ι → Bool}
    (hx : IsMinOn g Set.univ xStar) (q : ι → unitInterval) :
    g xStar ≤ bernoulliRelObj g q := by
  have hconst : ∫ _, g xStar ∂(ProbabilityTheory.bernoulliProdMeasure q) = g xStar := by
    simp
  rw [bernoulliRelObj_apply, ← hconst]
  exact integral_mono (integrable_const _) Integrable.of_finite fun x ↦ hx (Set.mem_univ x)

/-- Embedding any hypercube minimizer `xStar` via `boolVecToUnitInterval` yields a global
minimizer of `bernoulliRelObj g` with equal objective value `g xStar`. -/
theorem isMinOn_boolVecToUnitInterval [Finite ι] {g : (ι → Bool) → ℝ} {xStar : ι → Bool}
    (hx : IsMinOn g Set.univ xStar) :
    IsMinOn (bernoulliRelObj g) Set.univ (boolVecToUnitInterval xStar) ∧
      bernoulliRelObj g (boolVecToUnitInterval xStar) = g xStar := by
  refine ⟨fun q _ ↦ ?_, bernoulliRelObj_boolVecToUnitInterval g xStar⟩
  rw [bernoulliRelObj_boolVecToUnitInterval]
  exact le_bernoulliRelObj_of_isMinOn hx q

/-- A real number `m` is the least value of the continuous relaxation `bernoulliRelObj g` iff it
is the least value of `g` over the Boolean hypercube `ι → Bool`. -/
theorem isLeast_bernoulliRelObj_iff_isLeast_hypercube [Finite ι] (g : (ι → Bool) → ℝ) (m : ℝ) :
    IsLeast (Set.range (bernoulliRelObj g)) m ↔ IsLeast (Set.range g) m := by
  constructor
  · rintro ⟨⟨q, hqm⟩, hm⟩
    obtain ⟨xStar, hxStar⟩ := exists_isMinOn_hypercube g
    have hge : g xStar ≤ m := by
      rw [← hqm]
      exact le_bernoulliRelObj_of_isMinOn hxStar q
    have hle : m ≤ g xStar := by
      rw [← bernoulliRelObj_boolVecToUnitInterval g xStar]
      exact hm ⟨boolVecToUnitInterval xStar, rfl⟩
    have hEq : m = g xStar := le_antisymm hle hge
    refine ⟨⟨xStar, hEq.symm⟩, ?_⟩
    rintro _ ⟨x, rfl⟩
    rw [hEq]
    exact hxStar (Set.mem_univ x)
  · rintro ⟨⟨xStar, hxm⟩, hm⟩
    have hxMin : IsMinOn g Set.univ xStar := fun x _ ↦ by
      rw [hxm]
      exact hm ⟨x, rfl⟩
    refine ⟨⟨boolVecToUnitInterval xStar, ?_⟩, ?_⟩
    · rw [bernoulliRelObj_boolVecToUnitInterval, hxm]
    · rintro _ ⟨q, rfl⟩
      rw [← hxm]
      exact le_bernoulliRelObj_of_isMinOn hxMin q

/-- Exact equality of the infimum of the continuous relaxation and the minimum over the Boolean
hypercube. -/
theorem sInf_range_bernoulliRelObj_eq_sInf_range [Finite ι] (g : (ι → Bool) → ℝ) :
    sInf (Set.range (bernoulliRelObj g)) = sInf (Set.range g) := by
  obtain ⟨xStar, hxStar⟩ := exists_isMinOn_hypercube g
  have hg : IsLeast (Set.range g) (g xStar) :=
    ⟨⟨xStar, rfl⟩, by rintro _ ⟨x, rfl⟩; exact hxStar (Set.mem_univ x)⟩
  have hf : IsLeast (Set.range (bernoulliRelObj g)) (g xStar) :=
    (isLeast_bernoulliRelObj_iff_isLeast_hypercube g (g xStar)).mpr hg
  rw [hf.csInf_eq, hg.csInf_eq]

/-- Indexed-infimum formulation of `sInf_range_bernoulliRelObj_eq_sInf_range`. -/
theorem iInf_bernoulliRelObj_eq_iInf [Finite ι] (g : (ι → Bool) → ℝ) :
    (⨅ q : ι → unitInterval, bernoulliRelObj g q) = ⨅ x : ι → Bool, g x :=
  sInf_range_bernoulliRelObj_eq_sInf_range g

/-- At any minimizer `qStar` of `bernoulliRelObj g`, the relaxed objective equals any hypercube
minimum `g xStar`. -/
theorem bernoulliRelObj_eq_of_isMinOn [Finite ι] {g : (ι → Bool) → ℝ}
    {qStar : ι → unitInterval} (hq : IsMinOn (bernoulliRelObj g) Set.univ qStar)
    {xStar : ι → Bool} (hx : IsMinOn g Set.univ xStar) :
    bernoulliRelObj g qStar = g xStar := by
  refine le_antisymm ?_ (le_bernoulliRelObj_of_isMinOn hx qStar)
  have hle := hq (Set.mem_univ (boolVecToUnitInterval xStar))
  change bernoulliRelObj g qStar ≤ bernoulliRelObj g (boolVecToUnitInterval xStar) at hle
  rwa [bernoulliRelObj_boolVecToUnitInterval] at hle

/-- **Support recovery**: for any global minimizer `qStar` of `bernoulliRelObj g`, every Boolean
configuration `x` receiving positive probability under
`ProbabilityTheory.bernoulliProdMeasure qStar` is a global minimizer of `g`. -/
theorem combRelaxation_support_isMinOn [Finite ι] {g : (ι → Bool) → ℝ}
    {qStar : ι → unitInterval} (hq : IsMinOn (bernoulliRelObj g) Set.univ qStar)
    {x : ι → Bool} (hxPos : 0 < (ProbabilityTheory.bernoulliProdMeasure qStar).real {x}) :
    IsMinOn g Set.univ x := by
  classical
  let _ := Fintype.ofFinite ι
  let _ : DecidableEq ι := Classical.decEq ι
  obtain ⟨xStar, hxStar⟩ := exists_isMinOn_hypercube g
  let w : (ι → Bool) → ℝ := fun y ↦
    Optimization.CrossEntropy.bernoulliProdWeight (fun i ↦ (qStar i : ℝ)) y
  have hw_nonneg : ∀ y : ι → Bool, 0 ≤ w y :=
    Optimization.CrossEntropy.bernoulliProdWeight_nonneg
      ((UnitCommitment.isUnitBoxVec_iff _).mpr fun i ↦ (qStar i).2)
  have hsum_w : ∑ y : ι → Bool, w y = 1 :=
    Optimization.CrossEntropy.sum_bernoulliProdWeight_eq_one _
  have hrel : ∑ y : ι → Bool, w y * g y = g xStar := by
    rw [← bernoulliRelObj_eq_sum_bernoulliProdWeight, bernoulliRelObj_eq_of_isMinOn hq hxStar]
  have hdiff_zero : ∑ y : ι → Bool, w y * (g y - g xStar) = 0 := by
    calc
      ∑ y : ι → Bool, w y * (g y - g xStar)
          = (∑ y : ι → Bool, w y * g y) - (∑ y : ι → Bool, w y) * g xStar := by
            simp_rw [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul]
      _ = g xStar - 1 * g xStar := by rw [hrel, hsum_w]
      _ = 0 := by ring
  have hterm_nonneg : ∀ y ∈ (Finset.univ : Finset (ι → Bool)), 0 ≤ w y * (g y - g xStar) :=
    fun y _ ↦ mul_nonneg (hw_nonneg y) (sub_nonneg.mpr (hxStar (Set.mem_univ y)))
  have hterm_zero := (Finset.sum_eq_zero_iff_of_nonneg hterm_nonneg).mp hdiff_zero x
    (Finset.mem_univ x)
  have hx_w_pos : 0 < w x := by
    simpa [w, ProbabilityTheory.bernoulliProdMeasure_real_singleton,
      Optimization.CrossEntropy.bernoulliProdWeight_apply] using hxPos
  have hgx : g x = g xStar := by
    rcases mul_eq_zero.mp hterm_zero with hw0 | hg0
    · exact absurd hw0 hx_w_pos.ne'
    · exact sub_eq_zero.mp hg0
  intro y _
  rw [hgx]
  exact hxStar (Set.mem_univ y)

private lemma bernoulliProdMeasure_compl_isMinOn_eq_zero [Finite ι] {g : (ι → Bool) → ℝ}
    {qStar : ι → unitInterval} (hq : IsMinOn (bernoulliRelObj g) Set.univ qStar) :
    ProbabilityTheory.bernoulliProdMeasure qStar {x | IsMinOn g Set.univ x}ᶜ = 0 := by
  classical
  have hfin : ({x : ι → Bool | IsMinOn g Set.univ x}ᶜ).Finite := Set.toFinite _
  rw [← hfin.coe_toFinset, ← sum_measure_singleton]
  refine Finset.sum_eq_zero fun x hx ↦ ?_
  have hnot : ¬ IsMinOn g Set.univ x := by simpa [hfin.mem_toFinset] using hx
  have hreal_zero : (ProbabilityTheory.bernoulliProdMeasure qStar).real {x} = 0 :=
    le_antisymm (not_lt.mp fun hpos ↦ hnot (combRelaxation_support_isMinOn hq hpos))
      measureReal_nonneg
  exact (measureReal_eq_zero_iff (measure_ne_top _ _)).mp hreal_zero

/-- **Probability-one recovery**: for any global minimizer `qStar` of `bernoulliRelObj g`, the
set of hypercube minimizers `{x | IsMinOn g Set.univ x}` has probability `1` under
`ProbabilityTheory.bernoulliProdMeasure qStar`. -/
theorem combRelaxation_prob_isMinOn_eq_one [Finite ι] {g : (ι → Bool) → ℝ}
    {qStar : ι → unitInterval} (hq : IsMinOn (bernoulliRelObj g) Set.univ qStar) :
    (ProbabilityTheory.bernoulliProdMeasure qStar).real {x | IsMinOn g Set.univ x} = 1 := by
  have hmeas : MeasurableSet {x : ι → Bool | IsMinOn g Set.univ x} :=
    Set.Countable.measurableSet (Set.to_countable _)
  have hone : ProbabilityTheory.bernoulliProdMeasure qStar {x | IsMinOn g Set.univ x} = 1 :=
    (prob_compl_eq_zero_iff hmeas).mp (bernoulliProdMeasure_compl_isMinOn_eq_zero hq)
  simp [measureReal_def, hone]

/-- **Almost-everywhere recovery**: under `ProbabilityTheory.bernoulliProdMeasure qStar` for any
global minimizer `qStar` of `bernoulliRelObj g`, almost every `x` minimizes `g`. -/
theorem ae_isMinOn_of_isMinOn_bernoulliRelObj [Finite ι] {g : (ι → Bool) → ℝ}
    {qStar : ι → unitInterval} (hq : IsMinOn (bernoulliRelObj g) Set.univ qStar) :
    ∀ᵐ x ∂(ProbabilityTheory.bernoulliProdMeasure qStar), IsMinOn g Set.univ x := by
  rw [ae_iff]
  exact bernoulliProdMeasure_compl_isMinOn_eq_zero hq

/-- Characterization of singleton positivity under `ProbabilityTheory.bernoulliProdMeasure q` over
a finite index set: `0 < μ.real {x}` iff `x` agrees with every deterministic `0`/`1` coordinate
of `q`. -/
theorem bernoulliProdMeasure_real_singleton_pos_iff [Finite ι] (q : ι → unitInterval)
    (x : ι → Bool) :
    0 < (ProbabilityTheory.bernoulliProdMeasure q).real {x} ↔
      ∀ i : ι, (q i = 0 → x i = false) ∧ (q i = 1 → x i = true) := by
  let _ := Fintype.ofFinite ι
  rw [ProbabilityTheory.bernoulliProdMeasure_real_singleton]
  constructor
  · intro hpos i
    constructor
    · intro hq0
      by_contra hxt
      have hxtrue : x i = true := Bool.eq_true_of_not_eq_false hxt
      have hprod0 : (∏ j : ι, if x j then (q j : ℝ) else 1 - (q j : ℝ)) = 0 :=
        Finset.prod_eq_zero (Finset.mem_univ i) (by simp [hxtrue, hq0])
      linarith
    · intro hq1
      by_contra hxf
      have hxfalse : x i = false := Bool.eq_false_of_not_eq_true hxf
      have hprod0 : (∏ j : ι, if x j then (q j : ℝ) else 1 - (q j : ℝ)) = 0 :=
        Finset.prod_eq_zero (Finset.mem_univ i) (by simp [hxfalse, hq1])
      linarith
  · intro hcons
    refine Finset.prod_pos fun i _ ↦ ?_
    cases hxi : x i
    · have hne1 : q i ≠ 1 := fun hq1 ↦ by simp [(hcons i).2 hq1] at hxi
      have hlt1 : (q i : ℝ) < 1 :=
        lt_of_le_of_ne (q i).2.2 fun heq ↦ hne1 (Subtype.ext heq)
      simp only [Bool.false_eq_true, ↓reduceIte, sub_pos]
      exact hlt1
    · have hne0 : q i ≠ 0 := fun hq0 ↦ by simp [(hcons i).1 hq0] at hxi
      have hpos0 : 0 < (q i : ℝ) :=
        lt_of_le_of_ne (q i).2.1 fun heq ↦ hne0 (Subtype.ext heq.symm)
      simp only [↓reduceIte]
      exact hpos0

/-- **Consistent rounding recovery**: for any global minimizer `qStar` of `bernoulliRelObj g`, any
Boolean vector `x` consistent with the boundary coordinates of `qStar` (i.e., `qStar i = 0 → x i =
false` and `qStar i = 1 → x i = true`) is a global minimizer of `g`. -/
theorem isMinOn_round_of_isMinOn_bernoulliRelObj [Finite ι] {g : (ι → Bool) → ℝ}
    {qStar : ι → unitInterval} (hq : IsMinOn (bernoulliRelObj g) Set.univ qStar)
    {x : ι → Bool} (hcons : ∀ i : ι, (qStar i = 0 → x i = false) ∧ (qStar i = 1 → x i = true)) :
    IsMinOn g Set.univ x :=
  combRelaxation_support_isMinOn hq
    ((bernoulliProdMeasure_real_singleton_pos_iff qStar x).mpr hcons)

/-- Strict-positivity rounding `i ↦ decide (0 < (qStar i : ℝ))` of any minimizer `qStar` of
`bernoulliRelObj g` minimizes `g`. -/
theorem isMinOn_decidePos_of_isMinOn_bernoulliRelObj [Finite ι] {g : (ι → Bool) → ℝ}
    {qStar : ι → unitInterval} (hq : IsMinOn (bernoulliRelObj g) Set.univ qStar) :
    IsMinOn g Set.univ (fun i ↦ decide (0 < (qStar i : ℝ))) := by
  refine isMinOn_round_of_isMinOn_bernoulliRelObj hq fun i ↦ ⟨fun h0 ↦ ?_, fun h1 ↦ ?_⟩
  · simp [h0]
  · simp [h1]

/-- Threshold rounding `i ↦ decide (τ ≤ (qStar i : ℝ))` at any threshold `τ ∈ (0, 1]` of a
minimizer `qStar` of `bernoulliRelObj g` minimizes `g`. -/
theorem isMinOn_thresholdRound_of_isMinOn_bernoulliRelObj [Finite ι] {g : (ι → Bool) → ℝ}
    {qStar : ι → unitInterval} (hq : IsMinOn (bernoulliRelObj g) Set.univ qStar)
    {τ : ℝ} (hτ0 : 0 < τ) (hτ1 : τ ≤ 1) :
    IsMinOn g Set.univ (fun i ↦ decide (τ ≤ (qStar i : ℝ))) := by
  refine isMinOn_round_of_isMinOn_bernoulliRelObj hq fun i ↦ ⟨fun h0 ↦ ?_, fun h1 ↦ ?_⟩
  · simp [h0, hτ0.not_ge]
  · simp [h1, hτ1]

end RelaxationEquivalence

/-! ### Real unit-box `[0, 1]^ι` relaxation counterparts -/

section RealUnitBox

variable {ι : Type*}

/-- Real-vector continuous relaxation objective `q ↦ ∑ x, bernoulliProdWeight q x * g x` on
`ι → ℝ`. -/
@[expose, nolint defsWithUnderscore]
def bernoulliRelObjReal [Fintype ι] [DecidableEq ι] (g : (ι → Bool) → ℝ) (q : ι → ℝ) : ℝ :=
  ∑ x : ι → Bool, Optimization.CrossEntropy.bernoulliProdWeight q x * g x

/-- Definitional expansion of `bernoulliRelObjReal`. -/
theorem bernoulliRelObjReal_def [Fintype ι] [DecidableEq ι] (g : (ι → Bool) → ℝ) :
    bernoulliRelObjReal g =
      fun q ↦ ∑ x : ι → Bool, Optimization.CrossEntropy.bernoulliProdWeight q x * g x := rfl

/-- Pointwise evaluation of `bernoulliRelObjReal`. -/
@[simp, grind =]
theorem bernoulliRelObjReal_apply [Fintype ι] [DecidableEq ι] (g : (ι → Bool) → ℝ) (q : ι → ℝ) :
    bernoulliRelObjReal g q =
      ∑ x : ι → Bool, Optimization.CrossEntropy.bernoulliProdWeight q x * g x := rfl

/-- On parameters coerced from `ι → unitInterval`, `bernoulliRelObjReal` coincides with
`bernoulliRelObj`. -/
theorem bernoulliRelObjReal_eq_bernoulliRelObj [Fintype ι] [DecidableEq ι]
    (g : (ι → Bool) → ℝ) (q : ι → unitInterval) :
    bernoulliRelObjReal g (fun i ↦ (q i : ℝ)) = bernoulliRelObj g q := by
  rw [bernoulliRelObjReal_apply, bernoulliRelObj_eq_sum_bernoulliProdWeight]

/-- For any vector `q : ι → ℝ` in the unit box `[0, 1]^ι`, `bernoulliRelObjReal g q` equals
`bernoulliRelObj g` evaluated at the corresponding `ι → unitInterval` vector. -/
theorem bernoulliRelObjReal_eq_bernoulliRelObj_of_isUnitBoxVec [Fintype ι] [DecidableEq ι]
    (g : (ι → Bool) → ℝ) {q : ι → ℝ} (hq : UnitCommitment.IsUnitBoxVec q) :
    bernoulliRelObjReal g q = bernoulliRelObj g (fun i ↦ ⟨q i, (hq i).1, (hq i).2⟩) := by
  simpa using bernoulliRelObjReal_eq_bernoulliRelObj g (fun i ↦ ⟨q i, (hq i).1, (hq i).2⟩)

/-- Evaluating `bernoulliRelObjReal g` at the real embedding `boolVecToRealVec x` recovers `g x`.
-/
theorem bernoulliRelObjReal_boolVecToRealVec [Fintype ι] [DecidableEq ι]
    (g : (ι → Bool) → ℝ) (x : ι → Bool) :
    bernoulliRelObjReal g (boolVecToRealVec x) = g x := by
  rw [← coe_boolVecToUnitInterval, bernoulliRelObjReal_eq_bernoulliRelObj,
    bernoulliRelObj_boolVecToUnitInterval]

/-- The image of `{q : ι → ℝ | UnitCommitment.IsUnitBoxVec q}` under `bernoulliRelObjReal g`
coincides with `Set.range (bernoulliRelObj g)`. -/
theorem image_bernoulliRelObjReal_unitBox_eq_range [Fintype ι] [DecidableEq ι]
    (g : (ι → Bool) → ℝ) :
    bernoulliRelObjReal g '' {q : ι → ℝ | UnitCommitment.IsUnitBoxVec q} =
      Set.range (bernoulliRelObj g) := by
  ext r
  constructor
  · rintro ⟨q, hq, rfl⟩
    exact ⟨fun i ↦ ⟨q i, (hq i).1, (hq i).2⟩,
      (bernoulliRelObjReal_eq_bernoulliRelObj_of_isUnitBoxVec g hq).symm⟩
  · rintro ⟨q, rfl⟩
    exact ⟨fun i ↦ (q i : ℝ), fun i ↦ (q i).2, bernoulliRelObjReal_eq_bernoulliRelObj g q⟩

/-- For any hypercube minimizer `xStar` and any real unit-box vector `q`, `g xStar` bounds
`bernoulliRelObjReal g q` from below. -/
theorem le_bernoulliRelObjReal_of_isMinOn [Fintype ι] [DecidableEq ι]
    {g : (ι → Bool) → ℝ} {xStar : ι → Bool} (hx : IsMinOn g Set.univ xStar)
    {q : ι → ℝ} (hq : UnitCommitment.IsUnitBoxVec q) :
    g xStar ≤ bernoulliRelObjReal g q := by
  rw [bernoulliRelObjReal_eq_bernoulliRelObj_of_isUnitBoxVec g hq]
  exact le_bernoulliRelObj_of_isMinOn hx _

/-- Embedding any hypercube minimizer `xStar` via `boolVecToRealVec` yields a global minimizer
of `bernoulliRelObjReal g` over the real unit box `{q | UnitCommitment.IsUnitBoxVec q}` with
equal objective value `g xStar`. -/
theorem isMinOn_unitBox_of_binary [Fintype ι] [DecidableEq ι]
    {g : (ι → Bool) → ℝ} {xStar : ι → Bool} (hx : IsMinOn g Set.univ xStar) :
    IsMinOn (bernoulliRelObjReal g) {q : ι → ℝ | UnitCommitment.IsUnitBoxVec q}
        (boolVecToRealVec xStar) ∧
      bernoulliRelObjReal g (boolVecToRealVec xStar) = g xStar := by
  refine ⟨fun q hq ↦ ?_, bernoulliRelObjReal_boolVecToRealVec g xStar⟩
  rw [bernoulliRelObjReal_boolVecToRealVec]
  exact le_bernoulliRelObjReal_of_isMinOn hx hq

/-- A real number `m` is the least value of `bernoulliRelObjReal g` over the unit box `[0, 1]^ι`
iff it is the least value of `g` over the Boolean hypercube `ι → Bool`. -/
theorem isLeast_bernoulliRelObjReal_unitBox_iff [Fintype ι] [DecidableEq ι]
    (g : (ι → Bool) → ℝ) (m : ℝ) :
    IsLeast (bernoulliRelObjReal g '' {q : ι → ℝ | UnitCommitment.IsUnitBoxVec q}) m ↔
      IsLeast (Set.range g) m := by
  rw [image_bernoulliRelObjReal_unitBox_eq_range]
  exact isLeast_bernoulliRelObj_iff_isLeast_hypercube g m

/-- Exact equality of the infimum of `bernoulliRelObjReal g` over `[0, 1]^ι` and the minimum of
`g` over the Boolean hypercube. -/
theorem sInf_image_bernoulliRelObjReal_unitBox_eq_sInf_range [Fintype ι] [DecidableEq ι]
    (g : (ι → Bool) → ℝ) :
    sInf (bernoulliRelObjReal g '' {q : ι → ℝ | UnitCommitment.IsUnitBoxVec q}) =
      sInf (Set.range g) := by
  rw [image_bernoulliRelObjReal_unitBox_eq_range]
  exact sInf_range_bernoulliRelObj_eq_sInf_range g

/-- **Real unit-box consistent rounding recovery**: for any `qStar ∈ [0, 1]^ι` minimizing
`bernoulliRelObjReal g` over `[0, 1]^ι`, any Boolean vector `x` consistent with the boundary
coordinates of `qStar` (`qStar i = 0 → x i = false` and `qStar i = 1 → x i = true`) minimizes `g`
on the hypercube. -/
theorem isMinOn_round_of_isMinOn_bernoulliRelObjReal_unitBox [Fintype ι] [DecidableEq ι]
    {g : (ι → Bool) → ℝ} {qStar : ι → ℝ} (hqBox : UnitCommitment.IsUnitBoxVec qStar)
    (hqMin : IsMinOn (bernoulliRelObjReal g) {q : ι → ℝ | UnitCommitment.IsUnitBoxVec q} qStar)
    {x : ι → Bool} (hcons : ∀ i : ι, (qStar i = 0 → x i = false) ∧ (qStar i = 1 → x i = true)) :
    IsMinOn g Set.univ x := by
  let qU : ι → unitInterval := fun i ↦ ⟨qStar i, (hqBox i).1, (hqBox i).2⟩
  have hqU_min : IsMinOn (bernoulliRelObj g) Set.univ qU := fun q _ ↦ by
    change bernoulliRelObj g qU ≤ bernoulliRelObj g q
    rw [← bernoulliRelObjReal_eq_bernoulliRelObj g q,
      ← bernoulliRelObjReal_eq_bernoulliRelObj_of_isUnitBoxVec g hqBox]
    exact hqMin fun i ↦ (q i).2
  refine isMinOn_round_of_isMinOn_bernoulliRelObj hqU_min fun i ↦ ⟨fun h0 ↦ ?_, fun h1 ↦ ?_⟩
  · exact (hcons i).1 (congrArg Subtype.val h0)
  · exact (hcons i).2 (congrArg Subtype.val h1)

end RealUnitBox

/-! ### Non-vacuity witnesses on `Fin 2` -/

section Witnesses

private def fin2BoolEquiv : (Fin 2 → Bool) ≃ Bool × Bool where
  toFun x := (x 0, x 1)
  invFun p := ![p.1, p.2]
  left_inv x := by ext i; fin_cases i <;> rfl
  right_inv _ := rfl

private lemma sum_fin2_bool (F : (Fin 2 → Bool) → ℝ) :
    ∑ x : Fin 2 → Bool, F x =
      F ![false, false] + F ![false, true] + F ![true, false] + F ![true, true] := by
  rw [Fintype.sum_equiv fin2BoolEquiv _ (fun p ↦ F ![p.1, p.2]) fun x ↦ ?_]
  · simp [Fintype.sum_prod_type]; ring
  · have hx : x = ![x 0, x 1] := by ext i; fin_cases i <;> rfl
    nth_rw 1 [hx]; rfl

/-- Non-vacuity witness on `Fin 2`: a nonlinear hypercube objective with distinct values
`{0, -2, 1, 2}` attains its unique minimum `-2` at `![false, true]`, strictly below its
relaxation value `1 / 4` at `(1 / 2, 1 / 2)`, with matching `sInf` and probability-`1` recovery.
-/
theorem exists_combRelaxation_witness_fin2 :
    ∃ (g : (Fin 2 → Bool) → ℝ) (xStar : Fin 2 → Bool) (qHalf : Fin 2 → unitInterval),
      IsMinOn g Set.univ xStar ∧
      IsMinOn (bernoulliRelObj g) Set.univ (boolVecToUnitInterval xStar) ∧
      bernoulliRelObj g (boolVecToUnitInterval xStar) = g xStar ∧
      g xStar < bernoulliRelObj g qHalf ∧
      sInf (Set.range (bernoulliRelObj g)) = sInf (Set.range g) ∧
      (ProbabilityTheory.bernoulliProdMeasure (boolVecToUnitInterval xStar)).real
        {x | IsMinOn g Set.univ x} = 1 := by
  let g : (Fin 2 → Bool) → ℝ := fun x ↦
    (if x 0 then 1 else 0) + (if x 1 then -2 else 0) + (if x 0 && x 1 then 3 else 0)
  let xStar : Fin 2 → Bool := ![false, true]
  let qHalf : Fin 2 → unitInterval := fun _ ↦ ⟨1 / 2, by norm_num, by norm_num⟩
  have hxStar : IsMinOn g Set.univ xStar := by
    intro y _
    have hval : g xStar = -2 := by simp [g, xStar]
    rw [hval]
    cases hy0 : y 0 <;> cases hy1 : y 1 <;> simp [g, hy0, hy1] <;> norm_num
  obtain ⟨hqStar_min, hqStar_eq⟩ := isMinOn_boolVecToUnitInterval hxStar
  have hhalf_val : bernoulliRelObj g qHalf = 1 / 4 := by
    rw [bernoulliRelObj_eq_sum_bernoulliProdWeight, sum_fin2_bool]
    have hprod (x : Fin 2 → Bool) :
        Optimization.CrossEntropy.bernoulliProdWeight (fun i ↦ (qHalf i : ℝ)) x = 1 / 4 := by
      rw [Optimization.CrossEntropy.bernoulliProdWeight_apply, Fin.prod_univ_two]
      cases x 0 <;> cases x 1 <;> simp [qHalf] <;> norm_num
    simp only [hprod, g]
    norm_num
  have hlt : g xStar < bernoulliRelObj g qHalf := by
    rw [hhalf_val]
    have hval : g xStar = -2 := by simp [g, xStar]
    linarith
  refine ⟨g, xStar, qHalf, hxStar, hqStar_min, hqStar_eq, hlt,
    sInf_range_bernoulliRelObj_eq_sInf_range g,
    combRelaxation_prob_isMinOn_eq_one hqStar_min⟩

/-- Interior-minimizer witness on `Fin 2`: a coordinate-projected objective admits an interior
minimizer `qStar = (0, 1 / 2)` of `bernoulliRelObj g` whose support `{![false, false],
![false, true]}` recovers multiple optimal binary solutions via consistent rounding. -/
theorem exists_combRelaxation_interior_witness_fin2 :
    ∃ (g : (Fin 2 → Bool) → ℝ) (qStar : Fin 2 → unitInterval),
      IsMinOn (bernoulliRelObj g) Set.univ qStar ∧
      (qStar 1 : ℝ) ∈ Set.Ioo (0 : ℝ) 1 ∧
      IsMinOn g Set.univ (fun i ↦ decide (0 < (qStar i : ℝ))) ∧
      IsMinOn g Set.univ (fun i ↦ decide (1 / 2 ≤ (qStar i : ℝ))) := by
  let g : (Fin 2 → Bool) → ℝ := fun x ↦ if x 0 then 1 else 0
  let qStar : Fin 2 → unitInterval := ![0, ⟨1 / 2, by norm_num, by norm_num⟩]
  have hx0 : IsMinOn g Set.univ ![false, false] := by
    intro y _
    cases hy0 : y 0 <;> simp [g, hy0]
  have hqStar_val : bernoulliRelObj g qStar = 0 := by
    rw [bernoulliRelObj_eq_sum_bernoulliProdWeight, sum_fin2_bool]
    simp [Optimization.CrossEntropy.bernoulliProdWeight_apply, qStar, g, Fin.prod_univ_two]
  have hqStar_min : IsMinOn (bernoulliRelObj g) Set.univ qStar := by
    intro q _
    rw [hqStar_val]
    simpa [g] using le_bernoulliRelObj_of_isMinOn hx0 q
  refine ⟨g, qStar, hqStar_min, ?_,
    isMinOn_decidePos_of_isMinOn_bernoulliRelObj hqStar_min,
    isMinOn_thresholdRound_of_isMinOn_bernoulliRelObj hqStar_min (by norm_num) (by norm_num)⟩
  simp [qStar]; norm_num

end Witnesses

end Papers.arxiv_2201_12325
