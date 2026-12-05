module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Suprova Ghosh, Debdas Ghosh, "Generalized
   Hukuhara Weak Subdifferential and its Application on Identifying Optimality Conditions for
   Nonsmooth Interval-valued Functions", arXiv:2210.01387 (v1), https://arxiv.org/abs/2210.01387.
   Public domain dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/),
   provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Analysis.IntervalCalculus.Multivariate
public import Mathlib.Analysis.Convex.Function
public import Mathlib.Data.EReal.Basic

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Core Definitions for gH-Weak Subdifferential Calculus

Core definitions and API lemmas for *Generalized Hukuhara Weak Subdifferential and its Application
on Identifying Optimality Conditions for Nonsmooth Interval-valued Functions* (`arXiv:2210.01387v1`,
source `Version9.tex`), built directly on `NonemptyInterval ℝ` and `EuclideanSpace ℝ (Fin n)`.

## Main declarations

* `Papers.arxiv_2210_01387.ivDot`, `Papers.arxiv_2210_01387.ivVecNorm`: interval-vector dot
  product and `ℓ¹` interval-vector norm on `Fin n → NonemptyInterval ℝ`.
* `Papers.arxiv_2210_01387.ExtendedInterval`, `compLeExt`, `markovSubExt`:
  extended interval codomain `I(ℝ) ∪ {-∞, +∞}` and its dominance/difference operations.
* `Papers.arxiv_2210_01387.IsConcaveIVF`, `IsGHContinuousAt`, `IsGHContinuousOn`,
  `HasGHGateauxDerivAt`, `HasGHFrechetDerivAt`, `IsEfficientPoint`, `IsWeakEfficientPoint`.
* `Papers.arxiv_2210_01387.ghWeakSubdiff`, `ghWeakSubdiffExt`, `ghFrechetLowerSubdiff`,
  `ghFrechetLowerSubdiffExt`, `IsGHLowerLocallyLipschitzAt`, `IsGHLowerLipschitzAt`,
  `augNormalCone`.

## Source correspondence

* `Version9.tex`:
  * Section 2.1: `gH`-difference (`NonemptyInterval.markovSub`), interval dominance
    (`NonemptyInterval.compLe`, `NonemptyInterval.compStrictLe`), infimum/supremum on extended
    intervals, and Section 2.3 norms
  * Section 2.2: Concave IVF, `$gH$-continuity`, univariate `$gH$-derivative`
    (`NonemptyInterval.HasMarkovDerivWithinAt`, `NonemptyInterval.HasMarkovDerivAt`),
    `$gH$-Gâteaux derivative`, `$gH$-Fréchet derivative`, efficient and weak efficient points
  * Section 3: `$gH$-weak subdifferential`, `$gH$-Fréchet lower subdifferential`, and `$gH$-lower
    Lipschitz` predicates
  * Section 4: Augmented normal cone
-/

public section

namespace Papers.arxiv_2210_01387

open Filter Set Topology

/-! ### Interval-vector operations and norms -/

/-- Dot product `G^T ⊙ v = ∑ i, v i • G i` of a vector `v : EuclideanSpace ℝ (Fin n)` with an
interval vector `G : Fin n → NonemptyInterval ℝ`. -/
def ivDot {n : ℕ} (v : EuclideanSpace ℝ (Fin n)) (G : Fin n → NonemptyInterval ℝ) :
    NonemptyInterval ℝ :=
  ∑ i : Fin n, v i • G i

/-- Definitional expansion of `ivDot`. -/
theorem ivDot_def {n : ℕ} (v : EuclideanSpace ℝ (Fin n)) (G : Fin n → NonemptyInterval ℝ) :
    ivDot v G = ∑ i : Fin n, v i • G i := by rfl

/-- Evaluation of `ivDot` in dimension `1`. -/
@[simp]
theorem ivDot_finOne (v : EuclideanSpace ℝ (Fin 1)) (G : Fin 1 → NonemptyInterval ℝ) :
    ivDot v G = v 0 • G 0 := by
  simp [ivDot]

/-- Linearity-in-vector zero law for `ivDot`. -/
@[simp]
theorem ivDot_zero_left {n : ℕ} (G : Fin n → NonemptyInterval ℝ) :
    ivDot (0 : EuclideanSpace ℝ (Fin n)) G = 0 := by
  simp [ivDot]

/-- Zero interval vector gives `0` dot product. -/
@[simp]
theorem ivDot_zero_right {n : ℕ} (v : EuclideanSpace ℝ (Fin n)) :
    ivDot v (0 : Fin n → NonemptyInterval ℝ) = 0 := by
  simp [ivDot]

/-- Scaling the real vector scales `ivDot`. -/
@[simp]
theorem ivDot_smul_left {n : ℕ} (c : ℝ) (v : EuclideanSpace ℝ (Fin n))
    (G : Fin n → NonemptyInterval ℝ) :
    ivDot (c • v) G = c • ivDot v G := by
  simp only [ivDot, NonemptyInterval.smul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [PiLp.smul_apply, smul_eq_mul, NonemptyInterval.mul_smul_real]

/-- Scaling the interval vector scales `ivDot`. -/
@[simp]
theorem ivDot_smul_right {n : ℕ} (c : ℝ) (v : EuclideanSpace ℝ (Fin n))
    (G : Fin n → NonemptyInterval ℝ) :
    ivDot v (fun i ↦ c • G i) = c • ivDot v G := by
  simp only [ivDot, NonemptyInterval.smul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [← NonemptyInterval.mul_smul_real, ← NonemptyInterval.mul_smul_real, mul_comm]

/-- Negating the real vector negates `ivDot`. -/
@[simp]
theorem ivDot_neg_left {n : ℕ} (v : EuclideanSpace ℝ (Fin n))
    (G : Fin n → NonemptyInterval ℝ) :
    ivDot (-v) G = -ivDot v G := by
  rw [show -v = (-1 : ℝ) • v by simp, ivDot_smul_left, NonemptyInterval.neg_one_smul]

/-- Negating the interval vector negates `ivDot`. -/
@[simp]
theorem ivDot_neg_right {n : ℕ} (v : EuclideanSpace ℝ (Fin n))
    (G : Fin n → NonemptyInterval ℝ) :
    ivDot v (fun i ↦ -G i) = -ivDot v G := by
  have h : (fun i ↦ -G i) = fun i ↦ (-1 : ℝ) • G i := funext fun i ↦
    (NonemptyInterval.neg_one_smul (G i)).symm
  rw [h, ivDot_smul_right, NonemptyInterval.neg_one_smul]

/-- Pure-interval dot product equals the real inner product as a singleton interval. -/
@[simp]
theorem ivDot_pure {n : ℕ} (v g : EuclideanSpace ℝ (Fin n)) :
    ivDot v (fun i ↦ NonemptyInterval.pure (g i)) =
      NonemptyInterval.pure (∑ i : Fin n, v i * g i) := by
  simp only [ivDot, NonemptyInterval.smul_pure]
  induction (Finset.univ : Finset (Fin n)) using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
    rw [Finset.sum_insert hi, Finset.sum_insert hi, ih]
    ext <;> simp

/-- Norm on `I(ℝ)^n` defined by `∑ i, ‖G i‖`. -/
def ivVecNorm {n : ℕ} (G : Fin n → NonemptyInterval ℝ) : ℝ :=
  ∑ i : Fin n, ‖G i‖

/-- Definitional expansion of `ivVecNorm`. -/
theorem ivVecNorm_def {n : ℕ} (G : Fin n → NonemptyInterval ℝ) :
    ivVecNorm G = ∑ i : Fin n, ‖G i‖ := by rfl

/-- Nonnegativity of `ivVecNorm`. -/
@[simp]
theorem ivVecNorm_nonneg {n : ℕ} (G : Fin n → NonemptyInterval ℝ) : 0 ≤ ivVecNorm G :=
  Finset.sum_nonneg fun i _ ↦ NonemptyInterval.norm_nonneg (G i)

/-- Norm of the zero interval vector is `0`. -/
@[simp]
theorem ivVecNorm_zero {n : ℕ} : ivVecNorm (0 : Fin n → NonemptyInterval ℝ) = 0 := by
  simp [ivVecNorm]

/-- Componentwise Minkowski sum of two interval vectors. -/
def ivVecAdd {n : ℕ} (G H : Fin n → NonemptyInterval ℝ) : Fin n → NonemptyInterval ℝ :=
  fun i ↦ G i + H i

/-- Componentwise scalar multiplication of an interval vector by a real scalar. -/
def ivVecSmul {n : ℕ} (c : ℝ) (G : Fin n → NonemptyInterval ℝ) : Fin n → NonemptyInterval ℝ :=
  fun i ↦ c • G i

/-- Componentwise Minkowski sum on `(I(ℝ)^n × ℝ≥0)`. -/
def weakSubgradPairAdd {n : ℕ} (p q : (Fin n → NonemptyInterval ℝ) × {c : ℝ // 0 ≤ c}) :
    (Fin n → NonemptyInterval ℝ) × {c : ℝ // 0 ≤ c} :=
  (ivVecAdd p.1 q.1, ⟨p.2.1 + q.2.1, add_nonneg p.2.2 q.2.2⟩)

/-- Componentwise nonnegative scalar action on `(I(ℝ)^n × ℝ≥0)`. -/
def weakSubgradPairSmul {n : ℕ} {β : ℝ} (hβ : 0 ≤ β)
    (p : (Fin n → NonemptyInterval ℝ) × {c : ℝ // 0 ≤ c}) :
    (Fin n → NonemptyInterval ℝ) × {c : ℝ // 0 ≤ c} :=
  (ivVecSmul β p.1, ⟨β * p.2.1, mul_nonneg hβ p.2.2⟩)

/-- Definitional expansion of `ivVecAdd`. -/
theorem ivVecAdd_def {n : ℕ} (G H : Fin n → NonemptyInterval ℝ) :
    ivVecAdd G H = fun i ↦ G i + H i := by rfl

@[simp]
theorem ivVecAdd_apply {n : ℕ} (G H : Fin n → NonemptyInterval ℝ) (i : Fin n) :
    ivVecAdd G H i = G i + H i := by rfl

@[simp]
theorem ivVecAdd_zero_left {n : ℕ} (G : Fin n → NonemptyInterval ℝ) :
    ivVecAdd 0 G = G := by
  funext i
  simp [ivVecAdd_apply]

@[simp]
theorem ivVecAdd_zero_right {n : ℕ} (G : Fin n → NonemptyInterval ℝ) :
    ivVecAdd G 0 = G := by
  funext i
  simp [ivVecAdd_apply]

@[simp]
theorem ivVecSmul_apply {n : ℕ} (c : ℝ) (G : Fin n → NonemptyInterval ℝ) (i : Fin n) :
    ivVecSmul c G i = c • G i := by rfl

@[simp]
theorem weakSubgradPairAdd_fst {n : ℕ}
    (p q : (Fin n → NonemptyInterval ℝ) × {c : ℝ // 0 ≤ c}) :
    (weakSubgradPairAdd p q).1 = ivVecAdd p.1 q.1 := by rfl

@[simp]
theorem weakSubgradPairAdd_snd_val {n : ℕ}
    (p q : (Fin n → NonemptyInterval ℝ) × {c : ℝ // 0 ≤ c}) :
    (weakSubgradPairAdd p q).2.1 = p.2.1 + q.2.1 := by rfl

@[simp]
theorem weakSubgradPairSmul_fst {n : ℕ} {β : ℝ} (hβ : 0 ≤ β)
    (p : (Fin n → NonemptyInterval ℝ) × {c : ℝ // 0 ≤ c}) :
    (weakSubgradPairSmul hβ p).1 = ivVecSmul β p.1 := by rfl

@[simp]
theorem weakSubgradPairSmul_snd_val {n : ℕ} {β : ℝ} (hβ : 0 ≤ β)
    (p : (Fin n → NonemptyInterval ℝ) × {c : ℝ // 0 ≤ c}) :
    (weakSubgradPairSmul hβ p).2.1 = β * p.2.1 := by rfl

/-- Minkowski sum of two sets of weak subgradient pairs in `(I(ℝ)^n × ℝ≥0)`. -/
def weakSubgradSetAdd {n : ℕ}
    (S₁ S₂ : Set ((Fin n → NonemptyInterval ℝ) × {c : ℝ // 0 ≤ c})) :
    Set ((Fin n → NonemptyInterval ℝ) × {c : ℝ // 0 ≤ c}) :=
  {p | ∃ p₁ ∈ S₁, ∃ p₂ ∈ S₂, p = weakSubgradPairAdd p₁ p₂}

/-- Definitional membership characterization for `weakSubgradSetAdd`. -/
@[simp]
theorem mem_weakSubgradSetAdd {n : ℕ}
    {S₁ S₂ : Set ((Fin n → NonemptyInterval ℝ) × {c : ℝ // 0 ≤ c})}
    {p : (Fin n → NonemptyInterval ℝ) × {c : ℝ // 0 ≤ c}} :
    p ∈ weakSubgradSetAdd S₁ S₂ ↔ ∃ p₁ ∈ S₁, ∃ p₂ ∈ S₂, p = weakSubgradPairAdd p₁ p₂ :=
  Iff.rfl

/-- Convexity of a subset of `(I(ℝ)^n × ℝ≥0)` under `β • p₁ ⊕ (1 - β) • p₂` for `β ∈ [0, 1]`. -/
def IsConvexWeakSubgradSet {n : ℕ}
    (S : Set ((Fin n → NonemptyInterval ℝ) × {c : ℝ // 0 ≤ c})) : Prop :=
  ∀ ⦃p₁⦄, p₁ ∈ S → ∀ ⦃p₂⦄, p₂ ∈ S → ∀ ⦃β : ℝ⦄ (h0 : 0 ≤ β) (h1 : β ≤ 1),
    weakSubgradPairAdd (weakSubgradPairSmul h0 p₁)
      (weakSubgradPairSmul (sub_nonneg.mpr h1) p₂) ∈ S

/-- Definitional expansion of `IsConvexWeakSubgradSet`. -/
theorem isConvexWeakSubgradSet_def {n : ℕ}
    (S : Set ((Fin n → NonemptyInterval ℝ) × {c : ℝ // 0 ≤ c})) :
    IsConvexWeakSubgradSet S ↔
      ∀ ⦃p₁⦄, p₁ ∈ S → ∀ ⦃p₂⦄, p₂ ∈ S → ∀ ⦃β : ℝ⦄ (h0 : 0 ≤ β) (h1 : β ≤ 1),
        weakSubgradPairAdd (weakSubgradPairSmul h0 p₁)
          (weakSubgradPairSmul (sub_nonneg.mpr h1) p₂) ∈ S :=
  Iff.rfl

/-! ### Extended intervals `\overline{I(ℝ)}` and lattice operations -/

/-- Extended compact real intervals `\overline{I(ℝ)} = I(ℝ) ∪ {-∞, +∞}`. -/
inductive ExtendedInterval : Type where
  | negInf : ExtendedInterval
  | finite (val : NonemptyInterval ℝ) : ExtendedInterval
  | posInf : ExtendedInterval

/-- Canonical embedding `I(ℝ) → \overline{I(ℝ)}`. -/
instance instCoeExtendedInterval : Coe (NonemptyInterval ℝ) ExtendedInterval :=
  ⟨ExtendedInterval.finite⟩

/-- Componentwise dominance `≤ᵢ` extended to `ExtendedInterval`. -/
def compLeExt : ExtendedInterval → ExtendedInterval → Prop
  | .negInf, _ => True
  | _, .posInf => True
  | .finite a, .finite b => NonemptyInterval.compLe a b
  | .posInf, .negInf => False
  | .posInf, .finite _ => False
  | .finite _, .negInf => False

/-- Lower endpoint in `EReal` of an `ExtendedInterval`. -/
noncomputable def extLo : ExtendedInterval → EReal
  | .negInf => ⊥
  | .finite a => (a.fst : EReal)
  | .posInf => ⊤

/-- Upper endpoint in `EReal` of an `ExtendedInterval`. -/
noncomputable def extHi : ExtendedInterval → EReal
  | .negInf => ⊥
  | .finite a => (a.snd : EReal)
  | .posInf => ⊤

/-- Generalized Hukuhara difference `X ⊖_{gH} b` for `X : ExtendedInterval` and finite
`b : NonemptyInterval ℝ`. -/
def markovSubExt (X : ExtendedInterval) (b : NonemptyInterval ℝ) : ExtendedInterval :=
  match X with
  | .negInf => .negInf
  | .finite a => .finite (NonemptyInterval.markovSub a b)
  | .posInf => .posInf

@[simp]
theorem compLeExt_negInf_left (X : ExtendedInterval) : compLeExt .negInf X := by
  cases X <;> trivial

@[simp]
theorem compLeExt_posInf_right (X : ExtendedInterval) : compLeExt X .posInf := by
  cases X <;> trivial

@[simp]
theorem compLeExt_finite_iff (a b : NonemptyInterval ℝ) :
    compLeExt (.finite a) (.finite b) ↔ NonemptyInterval.compLe a b := by rfl

@[simp]
theorem not_compLeExt_finite_negInf (a : NonemptyInterval ℝ) :
    ¬ compLeExt (.finite a) .negInf := by
  simp [compLeExt]

@[simp]
theorem not_compLeExt_posInf_finite (a : NonemptyInterval ℝ) :
    ¬ compLeExt .posInf (.finite a) := by
  simp [compLeExt]

@[simp]
theorem not_compLeExt_posInf_negInf : ¬ compLeExt .posInf .negInf := by
  simp [compLeExt]

@[simp]
theorem extLo_negInf : extLo .negInf = ⊥ := by rfl

@[simp]
theorem extLo_finite (a : NonemptyInterval ℝ) : extLo (.finite a) = (a.fst : EReal) := by rfl

@[simp]
theorem extLo_posInf : extLo .posInf = ⊤ := by rfl

@[simp]
theorem extHi_negInf : extHi .negInf = ⊥ := by rfl

@[simp]
theorem extHi_finite (a : NonemptyInterval ℝ) : extHi (.finite a) = (a.snd : EReal) := by rfl

@[simp]
theorem extHi_posInf : extHi .posInf = ⊤ := by rfl

@[simp]
theorem markovSubExt_negInf (b : NonemptyInterval ℝ) :
    markovSubExt .negInf b = .negInf := by rfl

@[simp]
theorem markovSubExt_posInf (b : NonemptyInterval ℝ) :
    markovSubExt .posInf b = .posInf := by rfl

@[simp]
theorem markovSubExt_finite (a b : NonemptyInterval ℝ) :
    markovSubExt (.finite a) b = .finite (NonemptyInterval.markovSub a b) := by rfl

theorem compLeExt_refl (X : ExtendedInterval) : compLeExt X X := by
  cases X
  · trivial
  · exact NonemptyInterval.compLe_refl _
  · trivial

theorem compLeExt_iff_extEndpoints {X Y : ExtendedInterval} :
    compLeExt X Y ↔ extLo X ≤ extLo Y ∧ extHi X ≤ extHi Y := by
  cases X <;> cases Y <;> simp [compLeExt, extLo, extHi, NonemptyInterval.compLe_def]

theorem compLeExt_trans {X Y Z : ExtendedInterval}
    (hXY : compLeExt X Y) (hYZ : compLeExt Y Z) : compLeExt X Z := by
  rw [compLeExt_iff_extEndpoints] at hXY hYZ ⊢
  exact ⟨le_trans hXY.1 hYZ.1, le_trans hXY.2 hYZ.2⟩

/-- Lower bound in `ExtendedInterval` of a set `U ⊆ ExtendedInterval`. -/
def IsExtLowerBound (U : Set ExtendedInterval) (X : ExtendedInterval) : Prop :=
  ∀ Y ∈ U, compLeExt X Y

/-- Upper bound in `ExtendedInterval` of a set `U ⊆ ExtendedInterval`. -/
def IsExtUpperBound (U : Set ExtendedInterval) (X : ExtendedInterval) : Prop :=
  ∀ Y ∈ U, compLeExt Y X

/-- Infimum predicate in `ExtendedInterval`. -/
def IsExtInf (U : Set ExtendedInterval) (X : ExtendedInterval) : Prop :=
  IsExtLowerBound U X ∧ ∀ Z, IsExtLowerBound U Z → compLeExt Z X

/-- Supremum predicate in `ExtendedInterval`. -/
def IsExtSup (U : Set ExtendedInterval) (X : ExtendedInterval) : Prop :=
  IsExtUpperBound U X ∧ ∀ Z, IsExtUpperBound U Z → compLeExt X Z

theorem isExtLowerBound_def (U : Set ExtendedInterval) (X : ExtendedInterval) :
    IsExtLowerBound U X ↔ ∀ Y ∈ U, compLeExt X Y := Iff.rfl

theorem isExtUpperBound_def (U : Set ExtendedInterval) (X : ExtendedInterval) :
    IsExtUpperBound U X ↔ ∀ Y ∈ U, compLeExt Y X := Iff.rfl

theorem isExtInf_def (U : Set ExtendedInterval) (X : ExtendedInterval) :
    IsExtInf U X ↔ IsExtLowerBound U X ∧ ∀ Z, IsExtLowerBound U Z → compLeExt Z X := Iff.rfl

theorem isExtSup_def (U : Set ExtendedInterval) (X : ExtendedInterval) :
    IsExtSup U X ↔ IsExtUpperBound U X ∧ ∀ Z, IsExtUpperBound U Z → compLeExt X Z := Iff.rfl

/-- Explicit endpoint-wise infimum of a bounded-below family of intervals. -/
noncomputable def intervalInf {ι : Type*} (a : ι → NonemptyInterval ℝ)
    (h_bdd : BddBelow (range fun i ↦ (a i).fst)) : NonemptyInterval ℝ :=
  ⟨(⨅ i, (a i).fst, ⨅ i, (a i).snd),
    ciInf_mono h_bdd (fun i ↦ (a i).fst_le_snd)⟩

/-- Explicit endpoint-wise supremum of a bounded-above family of intervals. -/
noncomputable def intervalSup {ι : Type*} (a : ι → NonemptyInterval ℝ)
    (h_bdd : BddAbove (range fun i ↦ (a i).snd)) : NonemptyInterval ℝ :=
  ⟨(⨆ i, (a i).fst, ⨆ i, (a i).snd),
    ciSup_mono h_bdd (fun i ↦ (a i).fst_le_snd)⟩

@[simp]
theorem fst_intervalInf {ι : Type*} (a : ι → NonemptyInterval ℝ)
    (h_bdd : BddBelow (range fun i ↦ (a i).fst)) :
    (intervalInf a h_bdd).fst = ⨅ i, (a i).fst := by rfl

@[simp]
theorem snd_intervalInf {ι : Type*} (a : ι → NonemptyInterval ℝ)
    (h_bdd : BddBelow (range fun i ↦ (a i).fst)) :
    (intervalInf a h_bdd).snd = ⨅ i, (a i).snd := by rfl

@[simp]
theorem fst_intervalSup {ι : Type*} (a : ι → NonemptyInterval ℝ)
    (h_bdd : BddAbove (range fun i ↦ (a i).snd)) :
    (intervalSup a h_bdd).fst = ⨆ i, (a i).fst := by rfl

@[simp]
theorem snd_intervalSup {ι : Type*} (a : ι → NonemptyInterval ℝ)
    (h_bdd : BddAbove (range fun i ↦ (a i).snd)) :
    (intervalSup a h_bdd).snd = ⨆ i, (a i).snd := by rfl

/-! ### Concavity, continuity, differentiability, and efficiency of IVFs -/

/-- Concave interval-valued function on a convex subset `Y ⊆ ℝ^n`. -/
def IsConcaveIVF {n : ℕ} (Y : Set (EuclideanSpace ℝ (Fin n)))
    (Φ : EuclideanSpace ℝ (Fin n) → NonemptyInterval ℝ) : Prop :=
  Convex ℝ Y ∧
    ∀ ⦃y₁⦄, y₁ ∈ Y → ∀ ⦃y₂⦄, y₂ ∈ Y → ∀ ⦃β₁ β₂ : ℝ⦄, 0 ≤ β₁ → 0 ≤ β₂ → β₁ + β₂ = 1 →
      NonemptyInterval.compLe (β₁ • Φ y₁ + β₂ • Φ y₂) (Φ (β₁ • y₁ + β₂ • y₂))

/-- Definitional characterization of `IsConcaveIVF`. -/
theorem isConcaveIVF_def {n : ℕ} (Y : Set (EuclideanSpace ℝ (Fin n)))
    (Φ : EuclideanSpace ℝ (Fin n) → NonemptyInterval ℝ) :
    IsConcaveIVF Y Φ ↔
      Convex ℝ Y ∧
        ∀ ⦃y₁⦄, y₁ ∈ Y → ∀ ⦃y₂⦄, y₂ ∈ Y → ∀ ⦃β₁ β₂ : ℝ⦄, 0 ≤ β₁ → 0 ≤ β₂ → β₁ + β₂ = 1 →
          NonemptyInterval.compLe (β₁ • Φ y₁ + β₂ • Φ y₂) (Φ (β₁ • y₁ + β₂ • y₂)) :=
  Iff.rfl

/-- `gH`-continuity of `Φ` at `u` within `Y`: `Φ (u + d) ⊖_{gH} Φ u → 0` as `d → 0`
along `u + d ∈ Y`. -/
def IsGHContinuousAt {n : ℕ} (Φ : EuclideanSpace ℝ (Fin n) → NonemptyInterval ℝ)
    (Y : Set (EuclideanSpace ℝ (Fin n))) (u : EuclideanSpace ℝ (Fin n)) : Prop :=
  Tendsto (fun d : EuclideanSpace ℝ (Fin n) ↦ NonemptyInterval.markovSub (Φ (u + d)) (Φ u))
    (𝓝[(fun d ↦ u + d) ⁻¹' Y] 0) (𝓝 0)

/-- `gH`-continuity of `Φ` on `Y`. -/
def IsGHContinuousOn {n : ℕ} (Φ : EuclideanSpace ℝ (Fin n) → NonemptyInterval ℝ)
    (Y : Set (EuclideanSpace ℝ (Fin n))) : Prop :=
  ∀ u ∈ Y, IsGHContinuousAt Φ Y u

theorem isGHContinuousAt_def {n : ℕ} (Φ : EuclideanSpace ℝ (Fin n) → NonemptyInterval ℝ)
    (Y : Set (EuclideanSpace ℝ (Fin n))) (u : EuclideanSpace ℝ (Fin n)) :
    IsGHContinuousAt Φ Y u ↔
      Tendsto (fun d : EuclideanSpace ℝ (Fin n) ↦ NonemptyInterval.markovSub (Φ (u + d)) (Φ u))
        (𝓝[(fun d ↦ u + d) ⁻¹' Y] 0) (𝓝 0) :=
  Iff.rfl

theorem isGHContinuousOn_def {n : ℕ} (Φ : EuclideanSpace ℝ (Fin n) → NonemptyInterval ℝ)
    (Y : Set (EuclideanSpace ℝ (Fin n))) :
    IsGHContinuousOn Φ Y ↔ ∀ u ∈ Y, IsGHContinuousAt Φ Y u :=
  Iff.rfl

/-- Linear interval-valued function `L : EuclideanSpace ℝ (Fin n) → I(ℝ)` generated by an
interval gradient vector `G ∈ I(ℝ)^n` (`h ↦ ivDot h G = ∑ i, h i • G i`). -/
def IsGHLinearIVF {n : ℕ}
    (L : EuclideanSpace ℝ (Fin n) → NonemptyInterval ℝ) : Prop :=
  ∃ G : Fin n → NonemptyInterval ℝ, ∀ h : EuclideanSpace ℝ (Fin n), L h = ivDot h G

/-- Definitional expansion of `IsGHLinearIVF`. -/
theorem isGHLinearIVF_def {n : ℕ}
    (L : EuclideanSpace ℝ (Fin n) → NonemptyInterval ℝ) :
    IsGHLinearIVF L ↔
      ∃ G : Fin n → NonemptyInterval ℝ, ∀ h : EuclideanSpace ℝ (Fin n), L h = ivDot h G :=
  Iff.rfl

/-- `gH`-Gâteaux differentiability of `Φ` at `u ∈ Y` (`Y` open) with derivative `G`. -/
def HasGHGateauxDerivAt {n : ℕ} (Φ : EuclideanSpace ℝ (Fin n) → NonemptyInterval ℝ)
    (G : Fin n → NonemptyInterval ℝ) (Y : Set (EuclideanSpace ℝ (Fin n)))
    (u : EuclideanSpace ℝ (Fin n)) : Prop :=
  u ∈ Y ∧ IsOpen Y ∧
    ∀ h : EuclideanSpace ℝ (Fin n),
      Tendsto (fun β : ℝ ↦ β⁻¹ • NonemptyInterval.markovSub (Φ (u + β • h)) (Φ u))
        (𝓝[>] 0) (𝓝 (ivDot h G))

theorem hasGHGateauxDerivAt_def {n : ℕ} (Φ : EuclideanSpace ℝ (Fin n) → NonemptyInterval ℝ)
    (G : Fin n → NonemptyInterval ℝ) (Y : Set (EuclideanSpace ℝ (Fin n)))
    (u : EuclideanSpace ℝ (Fin n)) :
    HasGHGateauxDerivAt Φ G Y u ↔
      u ∈ Y ∧ IsOpen Y ∧
        ∀ h : EuclideanSpace ℝ (Fin n),
          Tendsto (fun β : ℝ ↦ β⁻¹ • NonemptyInterval.markovSub (Φ (u + β • h)) (Φ u))
            (𝓝[>] 0) (𝓝 (ivDot h G)) :=
  Iff.rfl

/-- `gH`-Fréchet differentiability of `Φ` at `u ∈ Y` (`Y` open) with interval derivative `G`. -/
def HasGHFrechetDerivAt {n : ℕ} (Φ : EuclideanSpace ℝ (Fin n) → NonemptyInterval ℝ)
    (G : Fin n → NonemptyInterval ℝ) (Y : Set (EuclideanSpace ℝ (Fin n)))
    (u : EuclideanSpace ℝ (Fin n)) : Prop :=
  u ∈ Y ∧ IsOpen Y ∧
    Tendsto (fun h : EuclideanSpace ℝ (Fin n) ↦
        ‖h‖⁻¹ * ‖NonemptyInterval.markovSub
          (NonemptyInterval.markovSub (Φ (u + h)) (Φ u)) (ivDot h G)‖)
      (𝓝[≠] 0) (𝓝 0)

theorem hasGHFrechetDerivAt_def {n : ℕ} (Φ : EuclideanSpace ℝ (Fin n) → NonemptyInterval ℝ)
    (G : Fin n → NonemptyInterval ℝ) (Y : Set (EuclideanSpace ℝ (Fin n)))
    (u : EuclideanSpace ℝ (Fin n)) :
    HasGHFrechetDerivAt Φ G Y u ↔
      u ∈ Y ∧ IsOpen Y ∧
        Tendsto (fun h : EuclideanSpace ℝ (Fin n) ↦
            ‖h‖⁻¹ * ‖NonemptyInterval.markovSub
              (NonemptyInterval.markovSub (Φ (u + h)) (Φ u)) (ivDot h G)‖)
          (𝓝[≠] 0) (𝓝 0) :=
  Iff.rfl

/-- Efficient point of `Φ` on `Y`: `u ∈ Y` and no `y ∈ Y` strictly dominates `Φ u`. -/
def IsEfficientPoint {n : ℕ} (Φ : EuclideanSpace ℝ (Fin n) → NonemptyInterval ℝ)
    (Y : Set (EuclideanSpace ℝ (Fin n))) (u : EuclideanSpace ℝ (Fin n)) : Prop :=
  u ∈ Y ∧ ∀ y ∈ Y, ¬ NonemptyInterval.compStrictLe (Φ y) (Φ u)

/-- Weak efficient point of `Φ` on `Y`: `u ∈ Y` and `Φ u ≤ᵢ Φ y` for all `y ∈ Y`. -/
def IsWeakEfficientPoint {n : ℕ} (Φ : EuclideanSpace ℝ (Fin n) → NonemptyInterval ℝ)
    (Y : Set (EuclideanSpace ℝ (Fin n))) (u : EuclideanSpace ℝ (Fin n)) : Prop :=
  u ∈ Y ∧ ∀ y ∈ Y, NonemptyInterval.compLe (Φ u) (Φ y)

theorem isEfficientPoint_def {n : ℕ} (Φ : EuclideanSpace ℝ (Fin n) → NonemptyInterval ℝ)
    (Y : Set (EuclideanSpace ℝ (Fin n))) (u : EuclideanSpace ℝ (Fin n)) :
    IsEfficientPoint Φ Y u ↔ u ∈ Y ∧ ∀ y ∈ Y, ¬ NonemptyInterval.compStrictLe (Φ y) (Φ u) :=
  Iff.rfl

theorem isWeakEfficientPoint_def {n : ℕ} (Φ : EuclideanSpace ℝ (Fin n) → NonemptyInterval ℝ)
    (Y : Set (EuclideanSpace ℝ (Fin n))) (u : EuclideanSpace ℝ (Fin n)) :
    IsWeakEfficientPoint Φ Y u ↔ u ∈ Y ∧ ∀ y ∈ Y, NonemptyInterval.compLe (Φ u) (Φ y) :=
  Iff.rfl

/-! ### gH-weak subdifferential, Fréchet lower subdifferential, lower Lipschitz, augmented cone -/

/-- The `gH`-weak subdifferential `∂^w Φ(u)` of `Φ : ℝ^n → I(ℝ)` on `Y` at `u`:
pairs `(G, c) ∈ I(ℝ)^n × ℝ≥0` such that `G^T ⊙ (y - u) ⊖_{gH} c ‖y - u‖ ≤ᵢ Φ y ⊖_{gH} Φ u`
for all `y ∈ Y`. -/
def ghWeakSubdiff {n : ℕ} (Φ : EuclideanSpace ℝ (Fin n) → NonemptyInterval ℝ)
    (Y : Set (EuclideanSpace ℝ (Fin n))) (u : EuclideanSpace ℝ (Fin n)) :
    Set ((Fin n → NonemptyInterval ℝ) × {c : ℝ // 0 ≤ c}) :=
  {p | ∀ y ∈ Y,
    NonemptyInterval.compLe
      (NonemptyInterval.markovSub (ivDot (y - u) p.1) (NonemptyInterval.pure (p.2.1 * ‖y - u‖)))
      (NonemptyInterval.markovSub (Φ y) (Φ u))}

@[simp]
theorem mem_ghWeakSubdiff {n : ℕ} (Φ : EuclideanSpace ℝ (Fin n) → NonemptyInterval ℝ)
    (Y : Set (EuclideanSpace ℝ (Fin n))) (u : EuclideanSpace ℝ (Fin n))
    (p : (Fin n → NonemptyInterval ℝ) × {c : ℝ // 0 ≤ c}) :
    p ∈ ghWeakSubdiff Φ Y u ↔
      ∀ y ∈ Y,
        NonemptyInterval.compLe
          (NonemptyInterval.markovSub (ivDot (y - u) p.1)
            (NonemptyInterval.pure (p.2.1 * ‖y - u‖)))
          (NonemptyInterval.markovSub (Φ y) (Φ u)) :=
  Iff.rfl

/-- Extended-interval `gH`-weak subdifferential `∂^w Φ(u)` for `Φ : ℝ^n → ExtendedInterval` with
finite value `Φ u = .finite Φu`. -/
def ghWeakSubdiffExt {n : ℕ} (Φ : EuclideanSpace ℝ (Fin n) → ExtendedInterval)
    (Y : Set (EuclideanSpace ℝ (Fin n))) (u : EuclideanSpace ℝ (Fin n))
    (Φu : NonemptyInterval ℝ) :
    Set ((Fin n → NonemptyInterval ℝ) × {c : ℝ // 0 ≤ c}) :=
  {p | ∀ y ∈ Y,
    compLeExt
      (.finite (NonemptyInterval.markovSub (ivDot (y - u) p.1)
        (NonemptyInterval.pure (p.2.1 * ‖y - u‖))))
      (markovSubExt (Φ y) Φu)}

@[simp]
theorem mem_ghWeakSubdiffExt {n : ℕ} (Φ : EuclideanSpace ℝ (Fin n) → ExtendedInterval)
    (Y : Set (EuclideanSpace ℝ (Fin n))) (u : EuclideanSpace ℝ (Fin n))
    (Φu : NonemptyInterval ℝ) (p : (Fin n → NonemptyInterval ℝ) × {c : ℝ // 0 ≤ c}) :
    p ∈ ghWeakSubdiffExt Φ Y u Φu ↔
      ∀ y ∈ Y,
        compLeExt
          (.finite (NonemptyInterval.markovSub (ivDot (y - u) p.1)
            (NonemptyInterval.pure (p.2.1 * ‖y - u‖))))
          (markovSubExt (Φ y) Φu) :=
  Iff.rfl

/-- Coercing a finite IVF to `ExtendedInterval` preserves `ghWeakSubdiff`. -/
@[simp]
theorem ghWeakSubdiffExt_coe {n : ℕ} (Φ : EuclideanSpace ℝ (Fin n) → NonemptyInterval ℝ)
    (Y : Set (EuclideanSpace ℝ (Fin n))) (u : EuclideanSpace ℝ (Fin n)) :
    ghWeakSubdiffExt (fun y ↦ (Φ y : ExtendedInterval)) Y u (Φ u) = ghWeakSubdiff Φ Y u := by
  ext p
  simp [ghWeakSubdiffExt, ghWeakSubdiff]

/-- The `gH`-Fréchet lower subdifferential `∂^-_F Φ(u)` of `Φ` on `Y` at `u`: interval vectors
`G` for which the `EReal` `liminf` as `y → u` (`y ∈ Y \ {u}`) of both endpoints of
`‖y - u‖⁻¹ • ((Φ y ⊖_{gH} Φ u) ⊖_{gH} G^T ⊙ (y - u))` is nonnegative. -/
def ghFrechetLowerSubdiff {n : ℕ} (Φ : EuclideanSpace ℝ (Fin n) → NonemptyInterval ℝ)
    (Y : Set (EuclideanSpace ℝ (Fin n))) (u : EuclideanSpace ℝ (Fin n)) :
    Set (Fin n → NonemptyInterval ℝ) :=
  {G |
    0 ≤ Filter.liminf (fun y : EuclideanSpace ℝ (Fin n) ↦
        ((‖y - u‖⁻¹ • NonemptyInterval.markovSub
          (NonemptyInterval.markovSub (Φ y) (Φ u)) (ivDot (y - u) G)).fst : EReal))
      (𝓝[Y \ {u}] u) ∧
    0 ≤ Filter.liminf (fun y : EuclideanSpace ℝ (Fin n) ↦
        ((‖y - u‖⁻¹ • NonemptyInterval.markovSub
          (NonemptyInterval.markovSub (Φ y) (Φ u)) (ivDot (y - u) G)).snd : EReal))
      (𝓝[Y \ {u}] u)}

@[simp]
theorem mem_ghFrechetLowerSubdiff {n : ℕ} (Φ : EuclideanSpace ℝ (Fin n) → NonemptyInterval ℝ)
    (Y : Set (EuclideanSpace ℝ (Fin n))) (u : EuclideanSpace ℝ (Fin n))
    (G : Fin n → NonemptyInterval ℝ) :
    G ∈ ghFrechetLowerSubdiff Φ Y u ↔
      0 ≤ Filter.liminf (fun y : EuclideanSpace ℝ (Fin n) ↦
          ((‖y - u‖⁻¹ • NonemptyInterval.markovSub
            (NonemptyInterval.markovSub (Φ y) (Φ u)) (ivDot (y - u) G)).fst : EReal))
        (𝓝[Y \ {u}] u) ∧
      0 ≤ Filter.liminf (fun y : EuclideanSpace ℝ (Fin n) ↦
          ((‖y - u‖⁻¹ • NonemptyInterval.markovSub
            (NonemptyInterval.markovSub (Φ y) (Φ u)) (ivDot (y - u) G)).snd : EReal))
        (𝓝[Y \ {u}] u) :=
  Iff.rfl

/-- Extended-interval difference-quotient scaling helper for `ghFrechetLowerSubdiffExt`. -/
noncomputable def frechetQuotientExt {n : ℕ} (Φy : ExtendedInterval) (Φu : NonemptyInterval ℝ)
    (G : Fin n → NonemptyInterval ℝ) (h : EuclideanSpace ℝ (Fin n)) : ExtendedInterval :=
  match Φy with
  | .negInf => .negInf
  | .posInf => .posInf
  | .finite a =>
    .finite (‖h‖⁻¹ • NonemptyInterval.markovSub (NonemptyInterval.markovSub a Φu) (ivDot h G))

/-- Extended-interval `gH`-Fréchet lower subdifferential `∂^-_F Φ(u)` for
`Φ : ℝ^n → ExtendedInterval` finite at `u` (`Φ u = .finite Φu`). -/
def ghFrechetLowerSubdiffExt {n : ℕ} (Φ : EuclideanSpace ℝ (Fin n) → ExtendedInterval)
    (Y : Set (EuclideanSpace ℝ (Fin n))) (u : EuclideanSpace ℝ (Fin n))
    (Φu : NonemptyInterval ℝ) : Set (Fin n → NonemptyInterval ℝ) :=
  {G |
    0 ≤ Filter.liminf (fun y : EuclideanSpace ℝ (Fin n) ↦
        extLo (frechetQuotientExt (Φ y) Φu G (y - u))) (𝓝[Y \ {u}] u) ∧
    0 ≤ Filter.liminf (fun y : EuclideanSpace ℝ (Fin n) ↦
        extHi (frechetQuotientExt (Φ y) Φu G (y - u))) (𝓝[Y \ {u}] u)}

@[simp]
theorem mem_ghFrechetLowerSubdiffExt {n : ℕ} (Φ : EuclideanSpace ℝ (Fin n) → ExtendedInterval)
    (Y : Set (EuclideanSpace ℝ (Fin n))) (u : EuclideanSpace ℝ (Fin n))
    (Φu : NonemptyInterval ℝ) (G : Fin n → NonemptyInterval ℝ) :
    G ∈ ghFrechetLowerSubdiffExt Φ Y u Φu ↔
      0 ≤ Filter.liminf (fun y : EuclideanSpace ℝ (Fin n) ↦
          extLo (frechetQuotientExt (Φ y) Φu G (y - u))) (𝓝[Y \ {u}] u) ∧
      0 ≤ Filter.liminf (fun y : EuclideanSpace ℝ (Fin n) ↦
          extHi (frechetQuotientExt (Φ y) Φu G (y - u))) (𝓝[Y \ {u}] u) :=
  Iff.rfl

/-- Coercing a finite IVF to `ExtendedInterval` preserves `ghFrechetLowerSubdiff`. -/
@[simp]
theorem ghFrechetLowerSubdiffExt_coe {n : ℕ} (Φ : EuclideanSpace ℝ (Fin n) → NonemptyInterval ℝ)
    (Y : Set (EuclideanSpace ℝ (Fin n))) (u : EuclideanSpace ℝ (Fin n)) :
    ghFrechetLowerSubdiffExt (fun y ↦ (Φ y : ExtendedInterval)) Y u (Φ u) =
      ghFrechetLowerSubdiff Φ Y u := by
  ext G
  simp [ghFrechetLowerSubdiffExt, ghFrechetLowerSubdiff, frechetQuotientExt]

/-- `Φ` is `gH`-lower locally Lipschitz at `u` on `Y` if there exist `L ≥ 0` and a neighborhood
`N` of `u` such that `-L ‖y - u‖ ≤ᵢ Φ y ⊖_{gH} Φ u` for all `y ∈ Y ∩ N`. -/
def IsGHLowerLocallyLipschitzAt {n : ℕ} (Φ : EuclideanSpace ℝ (Fin n) → NonemptyInterval ℝ)
    (Y : Set (EuclideanSpace ℝ (Fin n))) (u : EuclideanSpace ℝ (Fin n)) : Prop :=
  ∃ (L : ℝ) (_ : 0 ≤ L) (N : Set (EuclideanSpace ℝ (Fin n))),
    N ∈ 𝓝 u ∧ ∀ y ∈ Y ∩ N,
      NonemptyInterval.compLe (NonemptyInterval.pure (-L * ‖y - u‖))
        (NonemptyInterval.markovSub (Φ y) (Φ u))

/-- `Φ` is `gH`-lower Lipschitz at `u` on `Y` if there exists `L ≥ 0` such that
`-L ‖y - u‖ ≤ᵢ Φ y ⊖_{gH} Φ u` for all `y ∈ Y`. -/
def IsGHLowerLipschitzAt {n : ℕ} (Φ : EuclideanSpace ℝ (Fin n) → NonemptyInterval ℝ)
    (Y : Set (EuclideanSpace ℝ (Fin n))) (u : EuclideanSpace ℝ (Fin n)) : Prop :=
  ∃ (L : ℝ), 0 ≤ L ∧ ∀ y ∈ Y,
    NonemptyInterval.compLe (NonemptyInterval.pure (-L * ‖y - u‖))
      (NonemptyInterval.markovSub (Φ y) (Φ u))

/-- Extended-interval `gH`-lower locally Lipschitz predicate at `u` (with `Φ u = .finite Φu`). -/
def IsGHLowerLocallyLipschitzExtAt {n : ℕ} (Φ : EuclideanSpace ℝ (Fin n) → ExtendedInterval)
    (Y : Set (EuclideanSpace ℝ (Fin n))) (u : EuclideanSpace ℝ (Fin n))
    (Φu : NonemptyInterval ℝ) : Prop :=
  ∃ (L : ℝ) (_ : 0 ≤ L) (N : Set (EuclideanSpace ℝ (Fin n))),
    N ∈ 𝓝 u ∧ ∀ y ∈ Y ∩ N,
      compLeExt (.finite (NonemptyInterval.pure (-L * ‖y - u‖))) (markovSubExt (Φ y) Φu)

/-- Extended-interval `gH`-lower Lipschitz predicate at `u` (with `Φ u = .finite Φu`). -/
def IsGHLowerLipschitzExtAt {n : ℕ} (Φ : EuclideanSpace ℝ (Fin n) → ExtendedInterval)
    (Y : Set (EuclideanSpace ℝ (Fin n))) (u : EuclideanSpace ℝ (Fin n))
    (Φu : NonemptyInterval ℝ) : Prop :=
  ∃ (L : ℝ), 0 ≤ L ∧ ∀ y ∈ Y,
    compLeExt (.finite (NonemptyInterval.pure (-L * ‖y - u‖))) (markovSubExt (Φ y) Φu)

theorem isGHLowerLocallyLipschitzAt_def {n : ℕ}
    (Φ : EuclideanSpace ℝ (Fin n) → NonemptyInterval ℝ)
    (Y : Set (EuclideanSpace ℝ (Fin n))) (u : EuclideanSpace ℝ (Fin n)) :
    IsGHLowerLocallyLipschitzAt Φ Y u ↔
      ∃ (L : ℝ) (_ : 0 ≤ L) (N : Set (EuclideanSpace ℝ (Fin n))),
        N ∈ 𝓝 u ∧ ∀ y ∈ Y ∩ N,
          NonemptyInterval.compLe (NonemptyInterval.pure (-L * ‖y - u‖))
            (NonemptyInterval.markovSub (Φ y) (Φ u)) :=
  Iff.rfl

theorem isGHLowerLipschitzAt_def {n : ℕ}
    (Φ : EuclideanSpace ℝ (Fin n) → NonemptyInterval ℝ)
    (Y : Set (EuclideanSpace ℝ (Fin n))) (u : EuclideanSpace ℝ (Fin n)) :
    IsGHLowerLipschitzAt Φ Y u ↔
      ∃ (L : ℝ), 0 ≤ L ∧ ∀ y ∈ Y,
        NonemptyInterval.compLe (NonemptyInterval.pure (-L * ‖y - u‖))
          (NonemptyInterval.markovSub (Φ y) (Φ u)) :=
  Iff.rfl

theorem isGHLowerLocallyLipschitzExtAt_def {n : ℕ}
    (Φ : EuclideanSpace ℝ (Fin n) → ExtendedInterval)
    (Y : Set (EuclideanSpace ℝ (Fin n))) (u : EuclideanSpace ℝ (Fin n))
    (Φu : NonemptyInterval ℝ) :
    IsGHLowerLocallyLipschitzExtAt Φ Y u Φu ↔
      ∃ (L : ℝ) (_ : 0 ≤ L) (N : Set (EuclideanSpace ℝ (Fin n))),
        N ∈ 𝓝 u ∧ ∀ y ∈ Y ∩ N,
          compLeExt (.finite (NonemptyInterval.pure (-L * ‖y - u‖))) (markovSubExt (Φ y) Φu) :=
  Iff.rfl

theorem isGHLowerLipschitzExtAt_def {n : ℕ}
    (Φ : EuclideanSpace ℝ (Fin n) → ExtendedInterval)
    (Y : Set (EuclideanSpace ℝ (Fin n))) (u : EuclideanSpace ℝ (Fin n))
    (Φu : NonemptyInterval ℝ) :
    IsGHLowerLipschitzExtAt Φ Y u Φu ↔
      ∃ (L : ℝ), 0 ≤ L ∧ ∀ y ∈ Y,
        compLeExt (.finite (NonemptyInterval.pure (-L * ‖y - u‖))) (markovSubExt (Φ y) Φu) :=
  Iff.rfl

@[simp]
theorem isGHLowerLocallyLipschitzExtAt_coe {n : ℕ}
    (Φ : EuclideanSpace ℝ (Fin n) → NonemptyInterval ℝ)
    (Y : Set (EuclideanSpace ℝ (Fin n))) (u : EuclideanSpace ℝ (Fin n)) :
    IsGHLowerLocallyLipschitzExtAt (fun y ↦ (Φ y : ExtendedInterval)) Y u (Φ u) ↔
      IsGHLowerLocallyLipschitzAt Φ Y u := by
  simp [IsGHLowerLocallyLipschitzExtAt, IsGHLowerLocallyLipschitzAt]

@[simp]
theorem isGHLowerLipschitzExtAt_coe {n : ℕ}
    (Φ : EuclideanSpace ℝ (Fin n) → NonemptyInterval ℝ)
    (Y : Set (EuclideanSpace ℝ (Fin n))) (u : EuclideanSpace ℝ (Fin n)) :
    IsGHLowerLipschitzExtAt (fun y ↦ (Φ y : ExtendedInterval)) Y u (Φ u) ↔
      IsGHLowerLipschitzAt Φ Y u := by
  simp [IsGHLowerLipschitzExtAt, IsGHLowerLipschitzAt]

/-- Augmented normal cone `N^c_Y(u)` to `Y` at `u`: pairs `(G, c) ∈ I(ℝ)^n × ℝ≥0` such that
`G^T ⊙ (y - u) ⊖_{gH} c ‖y - u‖ ≤ᵢ 0` for all `y ∈ Y`. -/
def augNormalCone {n : ℕ} (Y : Set (EuclideanSpace ℝ (Fin n))) (u : EuclideanSpace ℝ (Fin n)) :
    Set ((Fin n → NonemptyInterval ℝ) × {c : ℝ // 0 ≤ c}) :=
  {p | ∀ y ∈ Y,
    NonemptyInterval.compLe
      (NonemptyInterval.markovSub (ivDot (y - u) p.1) (NonemptyInterval.pure (p.2.1 * ‖y - u‖)))
      0}

@[simp]
theorem mem_augNormalCone {n : ℕ} (Y : Set (EuclideanSpace ℝ (Fin n)))
    (u : EuclideanSpace ℝ (Fin n)) (p : (Fin n → NonemptyInterval ℝ) × {c : ℝ // 0 ≤ c}) :
    p ∈ augNormalCone Y u ↔
      ∀ y ∈ Y,
        NonemptyInterval.compLe
          (NonemptyInterval.markovSub (ivDot (y - u) p.1)
            (NonemptyInterval.pure (p.2.1 * ‖y - u‖)))
          0 :=
  Iff.rfl

end Papers.arxiv_2210_01387
