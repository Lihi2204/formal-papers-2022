module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mohamed Gamal, Fu-Gui Shi, "Existence and
   uniqueness of fixed point on closed ball in multiplicative $\mathbf{G}_\mathcal{M}-$metric
   space", arXiv:2206.06345 (v1), https://arxiv.org/abs/2206.06345. Original paper copyright
   (c) 2022 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2206_06345.ContractionResults

import Mathlib.Tactic

/-!
# Non-Totally-Ordered Poset Strict-Separation Witness

This module constructs a complete, genuinely non-totally-ordered four-point multiplicative metric
and multiplicative $G_{\mathcal{M}}$-metric space (`FourPt`) demonstrating strict intended-domain
non-vacuity and strict separation of the ordered comparable-pair / comparable-triple closed-ball
theorems in Section 3 of `arXiv:2206.06345v1`
(`existsUnique_fixedPt_closedMulBall_of_ordered_rootContraction`,
`existsUnique_fixedPt_closedGBall_of_ordered_rootContraction`,
`exists_fixedPt_closedGBall_of_ordered_deltaImplicit`, and
`existsUnique_fixedPt_closedGBall_of_ordered_deltaImplicit_of_symm`) from their unordered
counterparts, under standard Lean axioms.
-/

public section

namespace Papers.arxiv_2206_06345

open Filter Set Metric GMetric
open scoped Topology

/-- Four-point carrier for a non-totally-ordered complete multiplicative metric and
$G_{\mathcal{M}}$-metric space, ordered by `p0 ≤ _` and `p1 ≤ p3` with `p2` incomparable to `p1`
and `p3`. -/
inductive FourPt : Type
  | p0 | p1 | p2 | p3
  deriving DecidableEq

/-- Explicit partial order on `FourPt` with bottom `p0`, chain `p0 < p1 < p3`, and a separate
branch `p0 < p2` incomparable to `p1` and `p3`. -/
@[expose] def fourPtLE : FourPt → FourPt → Prop
  | .p0, _ => True
  | .p1, .p1 => True
  | .p1, .p3 => True
  | .p2, .p2 => True
  | .p3, .p3 => True
  | _, _ => False

/-- Named `PartialOrder` instance on `FourPt`. -/
instance instPartialOrderFourPt : PartialOrder FourPt where
  le := fourPtLE
  le_refl x := by cases x <;> trivial
  le_trans x y z hxy hyz := by cases x <;> cases y <;> cases z <;> simp_all [fourPtLE]
  le_antisymm x y hxy hyx := by cases x <;> cases y <;> simp_all [fourPtLE]

/-- `FourPt.p2` and `FourPt.p3` are incomparable in `FourPt`. -/
theorem not_areComparable_p2_p3 : ¬ AreComparable FourPt.p2 FourPt.p3 := by
  rw [areComparable_iff]; rintro (h | h) <;> exact h

/-- `FourPt.p1` and `FourPt.p2` are incomparable in `FourPt`. -/
theorem not_areComparable_p1_p2 : ¬ AreComparable FourPt.p1 FourPt.p2 := by
  rw [areComparable_iff]; rintro (h | h) <;> exact h

/-- Underlying finite metric on `FourPt` with $d(p_0, p_1) = 1$, $d(p_1, p_3) = 2$,
$d(p_0, p_3) = d(p_0, p_2) = 3$, $d(p_1, p_2) = 2$, and $d(p_2, p_3) = 1$. -/
def fourPtDist : FourPt → FourPt → ℝ
  | .p0, .p0 => 0
  | .p1, .p1 => 0
  | .p2, .p2 => 0
  | .p3, .p3 => 0
  | .p0, .p1 | .p1, .p0 => 1
  | .p1, .p3 | .p3, .p1 => 2
  | .p0, .p3 | .p3, .p0 => 3
  | .p0, .p2 | .p2, .p0 => 3
  | .p1, .p2 | .p2, .p1 => 2
  | .p2, .p3 | .p3, .p2 => 1

private lemma fourPtDist_nonneg (x y : FourPt) : 0 ≤ fourPtDist x y := by
  cases x <;> cases y <;> norm_num [fourPtDist]

private lemma fourPtDist_eq_zero_iff (x y : FourPt) : fourPtDist x y = 0 ↔ x = y := by
  cases x <;> cases y <;> norm_num [fourPtDist]

private lemma fourPtDist_comm (x y : FourPt) : fourPtDist x y = fourPtDist y x := by
  cases x <;> cases y <;> rfl

private lemma fourPtDist_triangle (x y z : FourPt) :
    fourPtDist x z ≤ fourPtDist x y + fourPtDist y z := by
  cases x <;> cases y <;> cases z <;> norm_num [fourPtDist]

private lemma one_le_fourPtDist_of_ne {x y : FourPt} (hxy : x ≠ y) : 1 ≤ fourPtDist x y := by
  cases x <;> cases y <;> first | exact (hxy rfl).elim | norm_num [fourPtDist]

/-- Exponential multiplicative metric $d(x, y) = \exp(\mathrm{fourPtDist}(x, y))$ on `FourPt`. -/
noncomputable def fourPtMulMetric (x y : FourPt) : ℝ := Real.exp (fourPtDist x y)

/-- Definitional unfolding of `fourPtMulMetric`. -/
lemma fourPtMulMetric_def (x y : FourPt) :
    fourPtMulMetric x y = Real.exp (fourPtDist x y) := by rfl

/-- Pointwise evaluation of `fourPtMulMetric`. -/
@[simp, grind =]
lemma fourPtMulMetric_apply (x y : FourPt) :
    fourPtMulMetric x y = Real.exp (fourPtDist x y) := by rfl

/-- Symmetric multiplicative $G_{\mathcal{M}}$-metric induced by `fourPtMulMetric` via
`maxMulGMetric`. -/
noncomputable def fourPtGMetric (x y z : FourPt) : ℝ := maxMulGMetric fourPtMulMetric x y z

/-- Definitional unfolding of `fourPtGMetric`. -/
lemma fourPtGMetric_def (x y z : FourPt) :
    fourPtGMetric x y z = maxMulGMetric fourPtMulMetric x y z := by rfl

/-- `fourPtMulMetric` satisfies the multiplicative metric axioms on `FourPt`. -/
theorem isMultiplicativeMetric_fourPtMulMetric : IsMultiplicativeMetric fourPtMulMetric := by
  rw [show IsMultiplicativeMetric fourPtMulMetric ↔
      Metric.IsMultiplicativeMetric fourPtMulMetric from Iff.rfl, isMultiplicativeMetric_iff]
  refine ⟨fun x y ↦ Real.one_le_exp (fourPtDist_nonneg x y),
    fun x y ↦ by rw [fourPtMulMetric_apply, Real.exp_eq_one_iff, fourPtDist_eq_zero_iff],
    fun x y ↦ congrArg Real.exp (fourPtDist_comm x y),
    fun x y z ↦ ?_⟩
  simp only [fourPtMulMetric_apply, ← Real.exp_add]
  exact Real.exp_le_exp.mpr (fourPtDist_triangle x y z)

private lemma fourPt_eq_of_mulMetric_lt {x y : FourPt} (h : fourPtMulMetric x y < Real.exp 1) :
    x = y := by
  by_contra hne
  have hge : Real.exp 1 ≤ fourPtMulMetric x y :=
    Real.exp_le_exp.mpr (one_le_fourPtDist_of_ne hne)
  exact h.not_ge hge

/-- `(FourPt, fourPtMulMetric)` is sequentially multiplicative-complete. -/
theorem isMulComplete_fourPtMulMetric : IsMulComplete fourPtMulMetric := by
  rw [show IsMulComplete fourPtMulMetric ↔ Metric.IsMulComplete fourPtMulMetric from Iff.rfl,
    isMulComplete_iff]
  intro xseq hc
  have hε : 0 < Real.exp 1 - 1 := sub_pos.mpr (Real.one_lt_exp_iff.mpr zero_lt_one)
  rcases isMulCauchySeq_iff.mp hc (Real.exp 1 - 1) hε with ⟨N, hN⟩
  refine ⟨xseq N, isMultiplicativeMetric_fourPtMulMetric.mulConvergesTo_iff_eps.mpr ?_⟩
  intro ε hε'
  refine ⟨N, fun k hk ↦ ?_⟩
  have hlt := hN k N hk le_rfl
  rw [add_sub_cancel] at hlt
  rw [fourPt_eq_of_mulMetric_lt hlt, isMultiplicativeMetric_fourPtMulMetric.self]
  linarith

/-- `fourPtGMetric` satisfies the multiplicative $G_{\mathcal{M}}$-metric axioms on `FourPt`. -/
theorem isMultiplicativeGMetric_fourPtGMetric : IsMultiplicativeGMetric fourPtGMetric :=
  GMetric.isMultiplicativeGMetric_maxMulGMetric isMultiplicativeMetric_fourPtMulMetric

/-- `(FourPt, fourPtGMetric)` is sequentially $G_{\mathcal{M}}$-complete. -/
theorem isGComplete_fourPtGMetric : IsGComplete fourPtGMetric :=
  GMetric.isMulGComplete_maxMulGMetric isMultiplicativeMetric_fourPtMulMetric
    isMulComplete_fourPtMulMetric

/-- `fourPtGMetric` satisfies two-point symmetry $G(x, y, y) = G(y, x, x)$. -/
theorem fourPtGMetric_symm_pair (x y : FourPt) : fourPtGMetric x y y = fourPtGMetric y x x := by
  simp only [fourPtGMetric_def, maxMulGMetric,
    GMetric.maxMulGMetric_pair_right isMultiplicativeMetric_fourPtMulMetric,
    isMultiplicativeMetric_fourPtMulMetric.symm]

/-- Every antitone sequence in `FourPt` converging under `fourPtMulMetric` is bounded below by its
limit. -/
theorem antitone_lower_bound_fourPtMulMetric {xseq : ℕ → FourPt} {s : FourPt}
    (hanti : Antitone xseq) (hconv : MulConvergesTo fourPtMulMetric xseq s) (n : ℕ) :
    s ≤ xseq n := by
  have hε : 0 < Real.exp 1 - 1 := sub_pos.mpr (Real.one_lt_exp_iff.mpr zero_lt_one)
  rcases isMultiplicativeMetric_fourPtMulMetric.mulConvergesTo_iff_eps.mp hconv
    (Real.exp 1 - 1) hε with ⟨N, hN⟩
  have hlt := hN (max N n) (le_max_left N n)
  rw [add_sub_cancel] at hlt
  rw [← fourPt_eq_of_mulMetric_lt hlt]
  exact hanti (le_max_right N n)

/-- Every antitone sequence in `FourPt` converging under `fourPtGMetric` is bounded below by its
limit. -/
theorem antitone_lower_bound_fourPtGMetric {xseq : ℕ → FourPt} {s : FourPt}
    (hanti : Antitone xseq) (hconv : GConvergesTo fourPtGMetric xseq s) (n : ℕ) :
    s ≤ xseq n :=
  antitone_lower_bound_fourPtMulMetric hanti
    ((GMetric.mulGConvergesTo_maxMulGMetric_iff isMultiplicativeMetric_fourPtMulMetric).mp hconv) n

/-- The closed multiplicative metric ball of radius $e^4$ centered at `FourPt.p3` is all of
`FourPt`. -/
theorem closedMulBall_fourPt_eq_univ :
    closedMulBall fourPtMulMetric FourPt.p3 (Real.exp 4) = Set.univ := by
  ext x
  simp only [mem_closedMulBall_iff, fourPtMulMetric_apply, Real.exp_le_exp, mem_univ, iff_true]
  cases x <;> norm_num [fourPtDist]

/-- The closed $G_{\mathcal{M}}$-ball of radius $e^4$ centered at `FourPt.p3` is all of `FourPt`.
-/
theorem closedGBall_fourPt_eq_univ :
    closedGBall fourPtGMetric FourPt.p3 (Real.exp 4) = Set.univ := by
  ext x
  simp only [mem_closedMulGBall_iff, fourPtGMetric_def,
    GMetric.maxMulGMetric_pair_right isMultiplicativeMetric_fourPtMulMetric,
    ← mem_closedMulBall_iff, closedMulBall_fourPt_eq_univ]

/-- Monotone self-map on `FourPt` sending `p0, p1, p2 ↦ p0` and `p3 ↦ p1`. -/
def fourPtMap : FourPt → FourPt
  | .p0 => .p0
  | .p1 => .p0
  | .p2 => .p0
  | .p3 => .p1

/-- `fourPtMap` is globally monotone on `FourPt`. -/
theorem monotone_fourPtMap : Monotone fourPtMap := by
  intro x y hxy
  cases x <;> cases y <;> simp_all [fourPtMap, LE.le, fourPtLE]

/-- `fourPtMap FourPt.p3 ≤ FourPt.p3` and `fourPtMap FourPt.p3 ≠ FourPt.p3`. -/
theorem fourPtMap_p3_le : fourPtMap FourPt.p3 ≤ FourPt.p3 := by
  change fourPtLE .p1 .p3; trivial

/-- Exact sharp center-displacement equality
$d(p_3, F(p_3)) = e^2 = (e^4)^{1 - 1/2}$. -/
theorem fourPtMulMetric_p3_map :
    fourPtMulMetric FourPt.p3 (fourPtMap FourPt.p3) = (Real.exp 4) ^ (1 - (1 / 2 : ℝ)) := by
  rw [fourPtMulMetric_apply, ← Real.exp_mul]
  congr 1; norm_num [fourPtMap, fourPtDist]

/-- `fourPtMap` contracts every comparable pair in `FourPt` with exponent $\eta = 1/2$. -/
theorem fourPtMap_comparable_mulContraction {x y : FourPt} (hcomp : AreComparable x y) :
    fourPtMulMetric (fourPtMap x) (fourPtMap y) ≤ (fourPtMulMetric x y) ^ (1 / 2 : ℝ) := by
  rw [fourPtMulMetric_apply, fourPtMulMetric_apply, ← Real.exp_mul, Real.exp_le_exp]
  rw [areComparable_iff] at hcomp
  cases x <;> cases y <;> rcases hcomp with h | h <;>
    simp_all [fourPtMap, fourPtDist, LE.le, fourPtLE] <;> norm_num

/-- `fourPtMap` fails the unordered $m$-th root contraction on the incomparable pair `(p2, p3)`
for every $m > 0$ and every $\eta < 1$. -/
theorem fourPtMap_not_unordered_mulContraction {m : ℕ} (hm : 0 < m) {η : ℝ} (hη : η < 1) :
    ¬ mthRoot m (fourPtMulMetric (fourPtMap FourPt.p2) (fourPtMap FourPt.p3)) ≤
      (mthRoot m (fourPtMulMetric FourPt.p2 FourPt.p3)) ^ η := by
  rw [mthRoot_le_rpow_iff hm (isMultiplicativeMetric_fourPtMulMetric.nonneg _ _)
    (isMultiplicativeMetric_fourPtMulMetric.nonneg _ _)]
  rw [fourPtMulMetric_apply, fourPtMulMetric_apply, ← Real.exp_mul, Real.exp_le_exp]
  norm_num [fourPtMap, fourPtDist]
  linarith

/-- `fourPtMap` fails the unordered $m$-th root $G_{\mathcal{M}}$-contraction on `(p2, p3, p3)`
for every $m > 0$ and every $\eta < 1$. -/
theorem fourPtMap_not_unordered_gContraction {m : ℕ} (hm : 0 < m) {η : ℝ} (hη : η < 1) :
    ¬ mthRoot m (fourPtGMetric (fourPtMap FourPt.p2) (fourPtMap FourPt.p3)
        (fourPtMap FourPt.p3)) ≤
      (mthRoot m (fourPtGMetric FourPt.p2 FourPt.p3 FourPt.p3)) ^ η := by
  simpa only [fourPtGMetric_def,
    GMetric.maxMulGMetric_pair_right isMultiplicativeMetric_fourPtMulMetric] using
    fourPtMap_not_unordered_mulContraction hm hη

/-- Joint non-vacuity and strict-separation witness on the genuinely non-totally-ordered complete
poset `FourPt`: all four ordered closed-ball theorems (Theorem 3.1, Corollaries 3.4 & 3.5, and
ordered Theorem 3.6) apply jointly at $\nu_0 = p_3$, $\gamma = e^4$, $\eta = 1/2$ with a
nontrivial 2-step Picard orbit $p_3 \mapsto p_1 \mapsto p_0$, while unordered closed-ball
contractions fail on `(p2, p3)` and `(p2, p3, p3)` for every $\eta < 1$. -/
theorem ordered_poset_strict_separation_witness {m : ℕ} (hm : 0 < m) :
    let ν₀ : FourPt := FourPt.p3
    let γ : ℝ := Real.exp 4
    ¬ AreComparable FourPt.p2 FourPt.p3 ∧
      fourPtMap ν₀ ≠ ν₀ ∧
      Function.IsFixedPt fourPtMap FourPt.p0 ∧
      (∀ ϖ ∈ closedGBall fourPtGMetric ν₀ γ, Function.IsFixedPt fourPtMap ϖ → ϖ = FourPt.p0) ∧
      (∀ η : ℝ, η < 1 → ¬ (∀ ν ∈ closedGBall fourPtGMetric ν₀ γ,
        ∀ ϖ ∈ closedGBall fourPtGMetric ν₀ γ, ∀ ϑ ∈ closedGBall fourPtGMetric ν₀ γ,
        mthRoot m (fourPtGMetric (fourPtMap ν) (fourPtMap ϖ) (fourPtMap ϑ)) ≤
          (mthRoot m (fourPtGMetric ν ϖ ϑ)) ^ η)) ∧
      (∀ η : ℝ, η < 1 → ¬ (∀ ν ∈ closedMulBall fourPtMulMetric ν₀ γ,
        ∀ ϖ ∈ closedMulBall fourPtMulMetric ν₀ γ,
        mthRoot m (fourPtMulMetric (fourPtMap ν) (fourPtMap ϖ)) ≤
          (mthRoot m (fourPtMulMetric ν ϖ)) ^ η)) := by
  intro ν₀ γ
  have hγ1 : (1 : ℝ) ≤ γ := Real.one_le_exp (by norm_num)
  have hη0 : (0 : ℝ) ≤ 1 / 2 := by norm_num
  have hη1 : (1 / 2 : ℝ) < 1 := by norm_num
  have hball_mul : fourPtMulMetric ν₀ (fourPtMap ν₀) ≤ γ ^ (1 - (1 / 2 : ℝ)) :=
    fourPtMulMetric_p3_map.le
  have hball_g : fourPtGMetric ν₀ (fourPtMap ν₀) (fourPtMap ν₀) ≤ γ ^ (1 - (1 / 2 : ℝ)) := by
    simp only [fourPtGMetric_def, maxMulGMetric,
      GMetric.maxMulGMetric_pair_right isMultiplicativeMetric_fourPtMulMetric]
    exact hball_mul
  have hcontr_mul : ∀ ν ∈ closedMulBall fourPtMulMetric ν₀ γ,
      ∀ ϖ ∈ closedMulBall fourPtMulMetric ν₀ γ, AreComparable ν ϖ →
      mthRoot m (fourPtMulMetric (fourPtMap ν) (fourPtMap ϖ)) ≤
        (mthRoot m (fourPtMulMetric ν ϖ)) ^ (1 / 2 : ℝ) := fun ν _ ϖ _ hc ↦
    (mthRoot_le_rpow_iff hm (isMultiplicativeMetric_fourPtMulMetric.nonneg _ _)
      (isMultiplicativeMetric_fourPtMulMetric.nonneg _ _)).mpr
      (fourPtMap_comparable_mulContraction hc)
  have hcontr_g : ∀ ν ∈ closedGBall fourPtGMetric ν₀ γ, ∀ ϖ ∈ closedGBall fourPtGMetric ν₀ γ,
      ∀ ϑ ∈ closedGBall fourPtGMetric ν₀ γ, PairwiseComparableTriple ν ϖ ϑ →
      mthRoot m (fourPtGMetric (fourPtMap ν) (fourPtMap ϖ) (fourPtMap ϑ)) ≤
        (mthRoot m (fourPtGMetric ν ϖ ϑ)) ^ (1 / 2 : ℝ) := by
    intro ν _ ϖ _ ϑ _ hcomp
    rcases pairwiseComparableTriple_iff.mp hcomp with ⟨h12, h23, h13⟩
    refine (mthRoot_le_rpow_iff hm (isMultiplicativeGMetric_fourPtGMetric.nonneg _ _ _)
      (isMultiplicativeGMetric_fourPtGMetric.nonneg _ _ _)).mpr ?_
    simp only [fourPtGMetric_def, maxMulGMetric, GMetric.maxMulGMetric_apply]
    have hstep : ∀ {a b : FourPt}, AreComparable a b →
        fourPtMulMetric a b ≤ max (max (fourPtMulMetric ν ϖ) (fourPtMulMetric ϖ ϑ))
          (fourPtMulMetric ϑ ν) →
        fourPtMulMetric (fourPtMap a) (fourPtMap b) ≤
          (max (max (fourPtMulMetric ν ϖ) (fourPtMulMetric ϖ ϑ))
            (fourPtMulMetric ϑ ν)) ^ (1 / 2 : ℝ) := fun hc hle ↦
      (fourPtMap_comparable_mulContraction hc).trans
        (Real.rpow_le_rpow (isMultiplicativeMetric_fourPtMulMetric.nonneg _ _) hle hη0)
    exact max_le (max_le (hstep h12 ((le_max_left _ _).trans (le_max_left _ _)))
      (hstep h23 ((le_max_right _ _).trans (le_max_left _ _))))
      (hstep h13.symm (le_max_right _ _))
  have hcontr_delta : ∀ ν ∈ closedGBall fourPtGMetric ν₀ γ, ∀ ϖ ∈ closedGBall fourPtGMetric ν₀ γ,
      ∀ ϑ ∈ closedGBall fourPtGMetric ν₀ γ, PairwiseComparableTriple ν ϖ ϑ →
      mthRoot m (fourPtGMetric (fourPtMap ν) (fourPtMap ϖ) (fourPtMap ϑ)) ≤
        deltaImplicitBound fourPtGMetric fourPtMap m (1 / 2) ν ϖ ϑ := fun ν hν ϖ hϖ ϑ hϑ hc ↦
    (hcontr_g ν hν ϖ hϖ ϑ hϑ hc).trans
      (rpow_mthRoot_le_deltaImplicitBound isMultiplicativeGMetric_fourPtGMetric fourPtMap m hη0
        ν ϖ ϑ)
  have hlb_mul : ∀ ν ∈ closedMulBall fourPtMulMetric ν₀ γ,
      ∀ ϖ ∈ closedMulBall fourPtMulMetric ν₀ γ,
      ∃ t ∈ closedMulBall fourPtMulMetric ν₀ γ, t ≤ ν ∧ t ≤ ϖ := fun ν _ ϖ _ ↦
    ⟨.p0, by rw [closedMulBall_fourPt_eq_univ]; trivial, by trivial, by trivial⟩
  have hlb_g : ∀ ν ∈ closedGBall fourPtGMetric ν₀ γ, ∀ ϖ ∈ closedGBall fourPtGMetric ν₀ γ,
      ∃ t ∈ closedGBall fourPtGMetric ν₀ γ, t ≤ ν ∧ t ≤ ϖ := fun ν _ ϖ _ ↦
    ⟨.p0, by rw [closedGBall_fourPt_eq_univ]; trivial, by trivial, by trivial⟩
  -- Invoke all four ordered closed-ball theorems directly:
  have _ := existsUnique_fixedPt_closedMulBall_of_ordered_rootContraction
    isMultiplicativeMetric_fourPtMulMetric isMulComplete_fourPtMulMetric hm hη0 hη1 hγ1
    (monotone_fourPtMap.monotoneOn _) fourPtMap_p3_le hcontr_mul hball_mul
    (fun _ _ _ hanti hconv n ↦ antitone_lower_bound_fourPtMulMetric hanti hconv n) hlb_mul
  have _ := existsUnique_fixedPt_closedGBall_of_ordered_rootContraction
    isMultiplicativeGMetric_fourPtGMetric isGComplete_fourPtGMetric hm hη0 hη1 hγ1
    (monotone_fourPtMap.monotoneOn _) fourPtMap_p3_le hcontr_g hball_g
    (fun _ _ _ hanti hconv n ↦ antitone_lower_bound_fourPtGMetric hanti hconv n) hlb_g
  have _ := exists_fixedPt_closedGBall_of_ordered_deltaImplicit
    isMultiplicativeGMetric_fourPtGMetric isGComplete_fourPtGMetric hm hη0 hη1 hγ1
    (monotone_fourPtMap.monotoneOn _) fourPtMap_p3_le hcontr_delta hball_g
    (fun _ _ _ hanti hconv n ↦ antitone_lower_bound_fourPtGMetric hanti hconv n)
  rcases existsUnique_fixedPt_closedGBall_of_ordered_deltaImplicit_of_symm
    isMultiplicativeGMetric_fourPtGMetric isGComplete_fourPtGMetric fourPtGMetric_symm_pair hm
    hη0 hη1 hγ1 (monotone_fourPtMap.monotoneOn _) fourPtMap_p3_le hcontr_delta hball_g
    (fun _ _ _ hanti hconv n ↦ antitone_lower_bound_fourPtGMetric hanti hconv n) hlb_g with
    ⟨νStar, _, _, _, huniq⟩
  have hp0_mem : FourPt.p0 ∈ closedGBall fourPtGMetric ν₀ γ := by
    rw [closedGBall_fourPt_eq_univ]; trivial
  have hp0_eq : FourPt.p0 = νStar := huniq .p0 hp0_mem rfl
  refine ⟨not_areComparable_p2_p3, by decide, rfl,
    fun ϖ hϖ hfix ↦ (huniq ϖ hϖ hfix).trans hp0_eq.symm, ?_, ?_⟩
  · intro η hη hglob
    exact fourPtMap_not_unordered_gContraction hm (η := η) hη
      (hglob .p2 (by rw [closedGBall_fourPt_eq_univ]; trivial)
        .p3 (by rw [closedGBall_fourPt_eq_univ]; trivial)
        .p3 (by rw [closedGBall_fourPt_eq_univ]; trivial))
  · intro η hη hglob
    exact fourPtMap_not_unordered_mulContraction hm (η := η) hη
      (hglob .p2 (by rw [closedMulBall_fourPt_eq_univ]; trivial)
        .p3 (by rw [closedMulBall_fourPt_eq_univ]; trivial))

end Papers.arxiv_2206_06345
