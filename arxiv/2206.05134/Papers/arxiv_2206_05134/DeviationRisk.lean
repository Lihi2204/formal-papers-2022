module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Giorgio Costa, Garud N. Iyengar,
   "Distributionally Robust End-to-End Portfolio Construction", arXiv:2206.05134 (v1),
   https://arxiv.org/abs/2206.05134. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Convex.Function
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Papers.arxiv_2206_05134.Defs

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Deviation Risk Measure and Portfolio Error Variance

Formalization of Proposition 2.1, Appendix A, Corollary B.1, and Appendix B from Giorgio Costa and
Garud N. Iyengar, *Distributionally Robust End-to-End Portfolio Construction*:

1. **Uniform nominal distribution**: `isProbDist_uniformDist`, `uniformDist_mem_probSimplex`, and
   `uniformDist_pos`.
2. **Proposition 2.1 (real-valued deviation risk measure)**:
   - Nonnegativity (`weightedDeviationObj_nonneg`, `prop_2_1_nonneg`).
   - Joint convexity of `(c, z) ↦ weightedDeviationObj R ε c z p` (`convexOn_weightedDeviationObj`)
     and convexity of `z ↦ deviationRisk R ε z p` on `Set.univ` (`prop_2_1_convexOn_univ`) and on
     `portfolioSimplex ι` (`prop_2_1_convexOn`).
   - Shift-invariance (`prop_2_1_shift_invariant`), mean-adjusted centering invariance
     (`prop_2_1_mean_adjusted`), and reflection symmetry (`prop_2_1_symmetric`).
3. **Proposition 2.1 (extended-real `EReal` deviation risk and finiteness repair)**:
   - Epigraph convexity (`prop_2_1_ereal_convex_epigraph`, `prop_2_1_ereal_convex_epigraph_univ`),
     nonnegativity (`prop_2_1_ereal_nonneg`), shift-invariance (`prop_2_1_ereal_shift_invariant`,
     `prop_2_1_ereal_mean_adjusted`), and symmetry (`prop_2_1_ereal_symmetric`).
   - Explicit indicator counterexample showing `deviationRiskEReal R ε z p = ⊤` under all closed
     convex symmetric nonnegative hypotheses (`prop_2_1_extended_real_counterexample`), together
     with the sharp finiteness repair (`prop_2_1_ereal_finite_of_finite_dom`,
     `prop_2_1_ereal_finite_of_ne_top`).
4. **Portfolio error covariance and Corollary B.1**:
   - Symmetry (`errorCovariance_isSymm`), quadratic form identity (`errorCovariance_quadForm_eq`),
     and positive semidefiniteness (`errorCovariance_posSemidef`).
   - First and second derivatives of the quadratic deviation objective
     (`hasDerivAt_quadraticDeviationObj`, `hasDerivAt_deriv_quadraticDeviationObj`), exact
     completion of the square (`quadraticDeviationObj_eq_add_sq`), unique global minimizer
     `c* = z ⬝ᵥ errorMean ε p` (`isMinOn_quadraticDeviationObj`,
     `eq_dotProduct_errorMean_of_isMin`), variance identity (`corollary_B_1_portfolio_variance`),
     and an explicit two-asset, two-scenario witness (`prop_2_1_and_cor_B_1_witness`).

All results are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).
-/

public section

noncomputable section

open Finset Matrix ProbabilityTheory Set

namespace Papers.arxiv_2206_05134

/-! ### Private `EReal` arithmetic helpers -/

private lemma coe_finset_sum_dev {τ : Type*} (s : Finset τ) (f : τ → ℝ) :
    ((∑ j ∈ s, f j : ℝ) : EReal) = ∑ j ∈ s, (f j : EReal) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert j s hj ih =>
    rw [Finset.sum_insert hj, Finset.sum_insert hj, EReal.coe_add, ih]

private lemma ereal_add_ne_bot_dev {a b : EReal} (ha : a ≠ ⊥) (hb : b ≠ ⊥) : a + b ≠ ⊥ := by
  induction a <;> induction b <;> simp_all [← EReal.coe_add]

private lemma finset_sum_ne_bot_dev {τ : Type*} (s : Finset τ) {f : τ → EReal}
    (hf : ∀ j ∈ s, f j ≠ ⊥) :
    (∑ j ∈ s, f j) ≠ ⊥ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert j s hj ih =>
    rw [Finset.sum_insert hj]
    exact ereal_add_ne_bot_dev (hf j (Finset.mem_insert_self j s))
      (ih fun k hk ↦ hf k (Finset.mem_insert_of_mem hk))

private lemma finset_sum_ne_top_dev {τ : Type*} (s : Finset τ) {f : τ → EReal}
    (hf : ∀ j ∈ s, f j ≠ ⊤) :
    (∑ j ∈ s, f j) ≠ ⊤ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert j s hj ih =>
    rw [Finset.sum_insert hj]
    exact EReal.add_ne_top (hf j (Finset.mem_insert_self j s))
      (ih fun k hk ↦ hf k (Finset.mem_insert_of_mem hk))

private lemma finset_sum_eq_top_of_mem_dev {τ : Type*} (s : Finset τ) {f : τ → EReal}
    (hf : ∀ j ∈ s, f j ≠ ⊥) {j₀ : τ} (hj₀ : j₀ ∈ s) (htop : f j₀ = ⊤) :
    (∑ j ∈ s, f j) = ⊤ := by
  classical
  rw [← Finset.add_sum_erase s f hj₀, htop]
  exact EReal.top_add_of_ne_bot (finset_sum_ne_bot_dev (s.erase j₀) fun k hk ↦
    hf k (Finset.mem_of_mem_erase hk))

private lemma ereal_le_of_forall_pos_le_add_dev {a : EReal} {b : ℝ}
    (h : ∀ δ : ℝ, 0 < δ → a ≤ ((b + δ : ℝ) : EReal)) :
    a ≤ (b : EReal) := by
  induction a with
  | bot => exact bot_le
  | top => exact False.elim (EReal.coe_ne_top _ (top_le_iff.mp (h 1 zero_lt_one)))
  | coe r =>
    rw [EReal.coe_le_coe_iff]
    by_contra hlt
    push Not at hlt
    have hδ := EReal.coe_le_coe_iff.mp (h ((r - b) / 2) (by linarith))
    linarith

/-! ### 1. Uniform nominal distribution -/

/-- The uniform nominal distribution `uniformDist τ` on a nonempty finite scenario set `τ` is a
valid probability distribution (`ProbabilityTheory.IsProbDist`). -/
theorem isProbDist_uniformDist {τ : Type*} [Fintype τ] [Nonempty τ] :
    ProbabilityTheory.IsProbDist (uniformDist τ) := by
  refine ⟨fun _ ↦ inv_nonneg.mpr (Nat.cast_nonneg _), ?_⟩
  simp [Nat.cast_ne_zero.mpr Fintype.card_ne_zero]

/-- The uniform nominal distribution `uniformDist τ` belongs to `probSimplex τ`. -/
theorem uniformDist_mem_probSimplex {τ : Type*} [Fintype τ] [Nonempty τ] :
    uniformDist τ ∈ probSimplex τ :=
  isProbDist_uniformDist

/-- Every scenario probability `uniformDist τ j` on a nonempty finite type `τ` is strictly
positive. -/
theorem uniformDist_pos {τ : Type*} [Fintype τ] [Nonempty τ] (j : τ) :
    0 < uniformDist τ j := by
  simp only [uniformDist_apply, inv_pos, Nat.cast_pos]
  exact Fintype.card_pos

private lemma convex_portfolioSimplex {ι : Type*} [Fintype ι] :
    Convex ℝ (portfolioSimplex ι) := by
  intro z₁ hz₁ z₂ hz₂ a b ha hb hab
  refine ⟨fun j ↦ add_nonneg (mul_nonneg ha (hz₁.nonneg j)) (mul_nonneg hb (hz₂.nonneg j)), ?_⟩
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_add_distrib,
    ← Finset.mul_sum, hz₁.sum_eq_one, hz₂.sum_eq_one]
  linarith

/-! ### 2. Proposition 2.1: Real-valued deviation risk measure -/

/-- For any nonnegative loss function `R : ℝ → ℝ` and probability mass function `p ∈ probSimplex τ`,
the weighted deviation objective `weightedDeviationObj R ε c z p` is nonnegative. -/
theorem weightedDeviationObj_nonneg {τ ι : Type*} [Fintype τ] [Fintype ι]
    {R : ℝ → ℝ} (hR_nonneg : ∀ x, 0 ≤ R x)
    (ε : τ → ι → ℝ) (c : ℝ) (z : ι → ℝ) {p : τ → ℝ} (hp : p ∈ probSimplex τ) :
    0 ≤ weightedDeviationObj R ε c z p := by
  rw [weightedDeviationObj_apply]
  exact Finset.sum_nonneg fun j _ ↦ mul_nonneg (hp.nonneg j) (hR_nonneg _)

/-- **Joint convexity of the weighted deviation objective** (Appendix A, eq. `(A.1)`): when
`R : ℝ → ℝ` is convex on `ℝ` and `p ∈ probSimplex τ`, `(c, z) ↦ weightedDeviationObj R ε c z p` is
jointly convex on `ℝ × (ι → ℝ)`. -/
theorem convexOn_weightedDeviationObj {τ ι : Type*} [Fintype τ] [Fintype ι]
    {R : ℝ → ℝ} (hR_conv : ConvexOn ℝ Set.univ R)
    (ε : τ → ι → ℝ) {p : τ → ℝ} (hp : p ∈ probSimplex τ) :
    ConvexOn ℝ Set.univ
      (fun cz : ℝ × (ι → ℝ) ↦ weightedDeviationObj R ε cz.1 cz.2 p) := by
  refine ⟨convex_univ, fun cz₁ _ cz₂ _ a b ha hb hab ↦ ?_⟩
  simp only [weightedDeviationObj_apply, smul_eq_mul, Prod.smul_fst, Prod.smul_snd,
    Prod.fst_add, Prod.snd_add]
  have hlin : ∀ j : τ,
      dotProduct (ε j) (a • cz₁.2 + b • cz₂.2) - (a * cz₁.1 + b * cz₂.1) =
        a * (dotProduct (ε j) cz₁.2 - cz₁.1) + b * (dotProduct (ε j) cz₂.2 - cz₂.1) := fun j ↦ by
    rw [dotProduct_add, dotProduct_smul, dotProduct_smul, smul_eq_mul, smul_eq_mul]
    ring
  have hterm : ∀ j : τ,
      p j * R (dotProduct (ε j) (a • cz₁.2 + b • cz₂.2) - (a * cz₁.1 + b * cz₂.1)) ≤
        a * (p j * R (dotProduct (ε j) cz₁.2 - cz₁.1)) +
          b * (p j * R (dotProduct (ε j) cz₂.2 - cz₂.1)) := fun j ↦ by
    rw [hlin j]
    have hRj := hR_conv.2 (Set.mem_univ (dotProduct (ε j) cz₁.2 - cz₁.1))
      (Set.mem_univ (dotProduct (ε j) cz₂.2 - cz₂.1)) ha hb hab
    simp only [smul_eq_mul] at hRj
    have hmul := mul_le_mul_of_nonneg_left hRj (hp.nonneg j)
    rw [mul_add, mul_left_comm (p j) a, mul_left_comm (p j) b] at hmul
    exact hmul
  calc
    ∑ j, p j * R (dotProduct (ε j) (a • cz₁.2 + b • cz₂.2) - (a * cz₁.1 + b * cz₂.1))
        ≤ ∑ j, (a * (p j * R (dotProduct (ε j) cz₁.2 - cz₁.1)) +
            b * (p j * R (dotProduct (ε j) cz₂.2 - cz₂.1))) :=
          Finset.sum_le_sum fun j _ ↦ hterm j
    _ = a * ∑ j, p j * R (dotProduct (ε j) cz₁.2 - cz₁.1) +
          b * ∑ j, p j * R (dotProduct (ε j) cz₂.2 - cz₂.1) := by
        rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]

/-- **Proposition 2.1, Item 1 (global convexity)**: for convex nonnegative `R : ℝ → ℝ` and
`p ∈ probSimplex τ`, `z ↦ deviationRisk R ε z p` is convex on `ι → ℝ`. -/
theorem prop_2_1_convexOn_univ {τ ι : Type*} [Fintype τ] [Fintype ι]
    {R : ℝ → ℝ} (hR_conv : ConvexOn ℝ Set.univ R) (hR_nonneg : ∀ x, 0 ≤ R x)
    (ε : τ → ι → ℝ) {p : τ → ℝ} (hp : p ∈ probSimplex τ) :
    ConvexOn ℝ Set.univ (fun z ↦ deviationRisk R ε z p) := by
  have hjoint := convexOn_weightedDeviationObj hR_conv ε hp
  refine ⟨convex_univ, fun z₁ _ z₂ _ a b ha hb hab ↦ ?_⟩
  refine le_of_forall_pos_le_add fun δ hδ ↦ ?_
  have hδ2 : 0 < δ / 2 := half_pos hδ
  have hne₁ : (Set.range fun c : ℝ ↦ weightedDeviationObj R ε c z₁ p).Nonempty := ⟨_, 0, rfl⟩
  have hne₂ : (Set.range fun c : ℝ ↦ weightedDeviationObj R ε c z₂ p).Nonempty := ⟨_, 0, rfl⟩
  obtain ⟨_, ⟨c₁, rfl⟩, hc₁⟩ :=
    exists_lt_of_csInf_lt hne₁ (lt_add_of_pos_right (deviationRisk R ε z₁ p) hδ2)
  obtain ⟨_, ⟨c₂, rfl⟩, hc₂⟩ :=
    exists_lt_of_csInf_lt hne₂ (lt_add_of_pos_right (deviationRisk R ε z₂ p) hδ2)
  have hbdd : BddBelow (Set.range fun c : ℝ ↦ weightedDeviationObj R ε c (a • z₁ + b • z₂) p) :=
    ⟨0, Set.forall_mem_range.mpr fun c ↦ weightedDeviationObj_nonneg hR_nonneg ε c _ hp⟩
  have hinf_le : deviationRisk R ε (a • z₁ + b • z₂) p ≤
      weightedDeviationObj R ε (a * c₁ + b * c₂) (a • z₁ + b • z₂) p :=
    ciInf_le hbdd (a * c₁ + b * c₂)
  have hconv_pt := hjoint.2 (Set.mem_univ (c₁, z₁)) (Set.mem_univ (c₂, z₂)) ha hb hab
  simp only [smul_eq_mul, Prod.smul_fst, Prod.smul_snd, Prod.fst_add, Prod.snd_add] at hconv_pt
  have hmul₁ := mul_le_mul_of_nonneg_left hc₁.le ha
  have hmul₂ := mul_le_mul_of_nonneg_left hc₂.le hb
  have hlin : a * (deviationRisk R ε z₁ p + δ / 2) + b * (deviationRisk R ε z₂ p + δ / 2) =
      a * deviationRisk R ε z₁ p + b * deviationRisk R ε z₂ p + δ / 2 := by
    calc
      a * (deviationRisk R ε z₁ p + δ / 2) + b * (deviationRisk R ε z₂ p + δ / 2)
          = a * deviationRisk R ε z₁ p + b * deviationRisk R ε z₂ p + (a + b) * (δ / 2) := by ring
      _ = a * deviationRisk R ε z₁ p + b * deviationRisk R ε z₂ p + δ / 2 := by
          rw [hab, one_mul]
  simp only [smul_eq_mul]
  linarith

/-- **Proposition 2.1, Item 1 (portfolio-simplex convexity)**: for convex nonnegative `R : ℝ → ℝ`
and `p ∈ probSimplex τ`, `z ↦ deviationRisk R ε z p` is convex on `portfolioSimplex ι`. -/
theorem prop_2_1_convexOn {τ ι : Type*} [Fintype τ] [Fintype ι]
    {R : ℝ → ℝ} (hR_conv : ConvexOn ℝ Set.univ R) (hR_nonneg : ∀ x, 0 ≤ R x)
    (ε : τ → ι → ℝ) {p : τ → ℝ} (hp : p ∈ probSimplex τ) :
    ConvexOn ℝ (portfolioSimplex ι) (fun z ↦ deviationRisk R ε z p) :=
  (prop_2_1_convexOn_univ hR_conv hR_nonneg ε hp).subset (Set.subset_univ _)
    convex_portfolioSimplex

/-- **Proposition 2.1, Item 2 (nonnegativity)**: for nonnegative `R : ℝ → ℝ` and
`p ∈ probSimplex τ`, `0 ≤ deviationRisk R ε z p`. -/
theorem prop_2_1_nonneg {τ ι : Type*} [Fintype τ] [Fintype ι]
    {R : ℝ → ℝ} (hR_nonneg : ∀ x, 0 ≤ R x)
    (ε : τ → ι → ℝ) (z : ι → ℝ) {p : τ → ℝ} (hp : p ∈ probSimplex τ) :
    0 ≤ deviationRisk R ε z p := by
  rw [deviationRisk_def]
  exact le_ciInf fun c ↦ weightedDeviationObj_nonneg hR_nonneg ε c z hp

/-- **Proposition 2.1, Item 3 (shift invariance)**: shifting every prediction error vector `ε j`
by a constant vector `a : ι → ℝ` leaves `deviationRisk R ε z p` unchanged. -/
theorem prop_2_1_shift_invariant {τ ι : Type*} [Fintype τ] [Fintype ι]
    (R : ℝ → ℝ) (ε : τ → ι → ℝ) (a z : ι → ℝ) (p : τ → ℝ) :
    deviationRisk R (fun j ↦ ε j + a) z p = deviationRisk R ε z p := by
  simp only [deviationRisk_def, weightedDeviationObj_apply]
  have hshift : ∀ c : ℝ,
      (∑ j, p j * R (dotProduct (ε j + a) z - c)) =
        ∑ j, p j * R (dotProduct (ε j) z - (c - dotProduct a z)) := fun c ↦ by
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [add_dotProduct]
    congr 2
    ring
  simp_rw [hshift]
  refine congr_arg sInf ?_
  ext y
  constructor
  · rintro ⟨c, rfl⟩
    exact ⟨c - dotProduct a z, rfl⟩
  · rintro ⟨c', rfl⟩
    exact ⟨c' + dotProduct a z, by simp only [add_sub_cancel_right]⟩

/-- Mean-adjusted centering identity (`MyBib.tex:590-596`): subtracting `errorMean ε p` from every
error outcome `ε j` preserves `deviationRisk R ε z p`. -/
theorem prop_2_1_mean_adjusted {τ ι : Type*} [Fintype τ] [Fintype ι]
    (R : ℝ → ℝ) (ε : τ → ι → ℝ) (z : ι → ℝ) (p : τ → ℝ) :
    deviationRisk R (fun j ↦ ε j - errorMean ε p) z p = deviationRisk R ε z p := by
  simpa only [sub_eq_add_neg] using prop_2_1_shift_invariant R ε (-errorMean ε p) z p

/-- **Proposition 2.1, Item 4 (symmetry)**: when `R` is even (`∀ x, R (-x) = R x`), negating all
prediction error vectors `ε j` leaves `deviationRisk R ε z p` unchanged. -/
theorem prop_2_1_symmetric {τ ι : Type*} [Fintype τ] [Fintype ι]
    {R : ℝ → ℝ} (hR_symm : ∀ x, R (-x) = R x)
    (ε : τ → ι → ℝ) (z : ι → ℝ) (p : τ → ℝ) :
    deviationRisk R (fun j ↦ -ε j) z p = deviationRisk R ε z p := by
  simp only [deviationRisk_def, weightedDeviationObj_apply]
  have hneg : ∀ c : ℝ,
      (∑ j, p j * R (dotProduct (-ε j) z - c)) =
        ∑ j, p j * R (dotProduct (ε j) z - (-c)) := fun c ↦ by
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [neg_dotProduct, ← hR_symm (dotProduct (ε j) z - (-c))]
    congr 1
    ring
  simp_rw [hneg]
  refine congr_arg sInf ?_
  ext y
  constructor
  · rintro ⟨c, rfl⟩
    exact ⟨-c, rfl⟩
  · rintro ⟨c', rfl⟩
    exact ⟨-c', by simp only [neg_neg]⟩

/-! ### 3. Proposition 2.1: Extended-real `EReal` version, counterexample, and repair -/

/-- **Proposition 2.1, Item 1 in `EReal` (unrestricted epigraph convexity)**: when `R : ℝ → EReal`
is nonnegative with convex epigraph and `p ∈ probSimplex τ`, the epigraph of
`z ↦ deviationRiskEReal R ε z p` is convex in `(ι → ℝ) × ℝ`. -/
theorem prop_2_1_ereal_convex_epigraph_univ {τ ι : Type*} [Fintype τ] [Fintype ι]
    {R : ℝ → EReal}
    (hR_conv : Convex ℝ {q : ℝ × ℝ | R q.1 ≤ (q.2 : EReal)})
    (hR_nonneg : ∀ x, 0 ≤ R x)
    (ε : τ → ι → ℝ) {p : τ → ℝ} (hp : p ∈ probSimplex τ) :
    Convex ℝ {q : (ι → ℝ) × ℝ | deviationRiskEReal R ε q.1 p ≤ (q.2 : EReal)} := by
  rintro ⟨z₁, t₁⟩ hz₁ ⟨z₂, t₂⟩ hz₂ a b ha hb hab
  change deviationRiskEReal R ε z₁ p ≤ (t₁ : EReal) at hz₁
  change deviationRiskEReal R ε z₂ p ≤ (t₂ : EReal) at hz₂
  change deviationRiskEReal R ε (a • z₁ + b • z₂) p ≤ ((a * t₁ + b * t₂ : ℝ) : EReal)
  refine ereal_le_of_forall_pos_le_add_dev fun δ hδ ↦ ?_
  have hδ2 : 0 < δ / 2 := half_pos hδ
  have hlt₁ : (⨅ c : ℝ, weightedDeviationObjEReal R ε c z₁ p) < ((t₁ + δ / 2 : ℝ) : EReal) :=
    hz₁.trans_lt (EReal.coe_lt_coe_iff.mpr (lt_add_of_pos_right t₁ hδ2))
  have hlt₂ : (⨅ c : ℝ, weightedDeviationObjEReal R ε c z₂ p) < ((t₂ + δ / 2 : ℝ) : EReal) :=
    hz₂.trans_lt (EReal.coe_lt_coe_iff.mpr (lt_add_of_pos_right t₂ hδ2))
  obtain ⟨c₁, hc₁⟩ := iInf_lt_iff.mp hlt₁
  obtain ⟨c₂, hc₂⟩ := iInf_lt_iff.mp hlt₂
  let u₁ : τ → ℝ := fun j ↦ dotProduct (ε j) z₁ - c₁
  let u₂ : τ → ℝ := fun j ↦ dotProduct (ε j) z₂ - c₂
  let u : τ → ℝ := fun j ↦ dotProduct (ε j) (a • z₁ + b • z₂) - (a * c₁ + b * c₂)
  have hu_eq : ∀ j : τ, u j = a * u₁ j + b * u₂ j := fun j ↦ by
    dsimp [u, u₁, u₂]
    rw [dotProduct_add, dotProduct_smul, dotProduct_smul, smul_eq_mul, smul_eq_mul]
    ring
  have hterm_nn₁ : ∀ j ∈ Finset.univ, (0 : EReal) ≤ (p j : EReal) * R (u₁ j) := fun j _ ↦
    mul_nonneg (EReal.coe_nonneg.mpr (hp.nonneg j)) (hR_nonneg (u₁ j))
  have hterm_nn₂ : ∀ j ∈ Finset.univ, (0 : EReal) ≤ (p j : EReal) * R (u₂ j) := fun j _ ↦
    mul_nonneg (EReal.coe_nonneg.mpr (hp.nonneg j)) (hR_nonneg (u₂ j))
  have hterm_nbot₁ : ∀ j ∈ Finset.univ, (p j : EReal) * R (u₁ j) ≠ ⊥ := fun j hj ↦
    ne_bot_of_gt ((EReal.bot_lt_coe 0).trans_le (hterm_nn₁ j hj))
  have hterm_nbot₂ : ∀ j ∈ Finset.univ, (p j : EReal) * R (u₂ j) ≠ ⊥ := fun j hj ↦
    ne_bot_of_gt ((EReal.bot_lt_coe 0).trans_le (hterm_nn₂ j hj))
  have hterm_ntop₁ : ∀ j : τ, (p j : EReal) * R (u₁ j) ≠ ⊤ := fun j htop ↦ by
    have hsum_top := finset_sum_eq_top_of_mem_dev Finset.univ hterm_nbot₁ (Finset.mem_univ j) htop
    rw [weightedDeviationObjEReal_apply, hsum_top] at hc₁
    exact not_top_lt hc₁
  have hterm_ntop₂ : ∀ j : τ, (p j : EReal) * R (u₂ j) ≠ ⊤ := fun j htop ↦ by
    have hsum_top := finset_sum_eq_top_of_mem_dev Finset.univ hterm_nbot₂ (Finset.mem_univ j) htop
    rw [weightedDeviationObjEReal_apply, hsum_top] at hc₂
    exact not_top_lt hc₂
  have hpt_le : ∀ j : τ,
      (p j : EReal) * R (u j) ≤
        ((a * ((p j : EReal) * R (u₁ j)).toReal +
          b * ((p j : EReal) * R (u₂ j)).toReal : ℝ) : EReal) := fun j ↦ by
    rcases eq_or_lt_of_le (hp.nonneg j) with hp0 | hp_pos
    · simp [← hp0]
    · have hR₁_ntop : R (u₁ j) ≠ ⊤ := fun htop ↦
        hterm_ntop₁ j (by rw [htop, EReal.coe_mul_top_of_pos hp_pos])
      have hR₂_ntop : R (u₂ j) ≠ ⊤ := fun htop ↦
        hterm_ntop₂ j (by rw [htop, EReal.coe_mul_top_of_pos hp_pos])
      have hR₁_nbot : R (u₁ j) ≠ ⊥ :=
        ne_bot_of_gt ((EReal.bot_lt_coe 0).trans_le (hR_nonneg (u₁ j)))
      have hR₂_nbot : R (u₂ j) ≠ ⊥ :=
        ne_bot_of_gt ((EReal.bot_lt_coe 0).trans_le (hR_nonneg (u₂ j)))
      have hconv_j := hR_conv
        (show (u₁ j, (R (u₁ j)).toReal) ∈ {q : ℝ × ℝ | R q.1 ≤ (q.2 : EReal)} from
          by simp [EReal.coe_toReal hR₁_ntop hR₁_nbot])
        (show (u₂ j, (R (u₂ j)).toReal) ∈ {q : ℝ × ℝ | R q.1 ≤ (q.2 : EReal)} from
          by simp [EReal.coe_toReal hR₂_ntop hR₂_nbot]) ha hb hab
      change R (a * u₁ j + b * u₂ j) ≤
        ((a * (R (u₁ j)).toReal + b * (R (u₂ j)).toReal : ℝ) : EReal) at hconv_j
      rw [← hu_eq j] at hconv_j
      have hmul := mul_le_mul_of_nonneg_left hconv_j (EReal.coe_nonneg.mpr hp_pos.le)
      have hcoe₁ : ((p j : EReal) * R (u₁ j)).toReal = p j * (R (u₁ j)).toReal := by
        nth_rw 1 [← EReal.coe_toReal hR₁_ntop hR₁_nbot]
        rw [← EReal.coe_mul, EReal.toReal_coe]
      have hcoe₂ : ((p j : EReal) * R (u₂ j)).toReal = p j * (R (u₂ j)).toReal := by
        nth_rw 1 [← EReal.coe_toReal hR₂_ntop hR₂_nbot]
        rw [← EReal.coe_mul, EReal.toReal_coe]
      refine hmul.trans_eq ?_
      rw [← EReal.coe_mul, hcoe₁, hcoe₂]
      congr 1
      ring
  have hsum_obj :
      weightedDeviationObjEReal R ε (a * c₁ + b * c₂) (a • z₁ + b • z₂) p ≤
        ((a * ∑ j, ((p j : EReal) * R (u₁ j)).toReal +
          b * ∑ j, ((p j : EReal) * R (u₂ j)).toReal : ℝ) : EReal) := by
    rw [weightedDeviationObjEReal_apply]
    refine (Finset.sum_le_sum fun j _ ↦ hpt_le j).trans_eq ?_
    rw [← coe_finset_sum_dev]
    congr 1
    simp_rw [Finset.sum_add_distrib, ← Finset.mul_sum]
  have hreal₁ : ∑ j, ((p j : EReal) * R (u₁ j)).toReal < t₁ + δ / 2 := by
    rw [← EReal.coe_lt_coe_iff, coe_finset_sum_dev]
    have hcoe : (∑ j, (((p j : EReal) * R (u₁ j)).toReal : EReal)) =
        ∑ j, (p j : EReal) * R (u₁ j) :=
      Finset.sum_congr rfl fun j hj ↦
        EReal.coe_toReal (hterm_ntop₁ j) (hterm_nbot₁ j hj)
    rw [hcoe]
    exact hc₁
  have hreal₂ : ∑ j, ((p j : EReal) * R (u₂ j)).toReal < t₂ + δ / 2 := by
    rw [← EReal.coe_lt_coe_iff, coe_finset_sum_dev]
    have hcoe : (∑ j, (((p j : EReal) * R (u₂ j)).toReal : EReal)) =
        ∑ j, (p j : EReal) * R (u₂ j) :=
      Finset.sum_congr rfl fun j hj ↦
        EReal.coe_toReal (hterm_ntop₂ j) (hterm_nbot₂ j hj)
    rw [hcoe]
    exact hc₂
  have hlin_bound :
      a * ∑ j, ((p j : EReal) * R (u₁ j)).toReal +
        b * ∑ j, ((p j : EReal) * R (u₂ j)).toReal ≤ a * t₁ + b * t₂ + δ := by
    have h1 := mul_le_mul_of_nonneg_left hreal₁.le ha
    have h2 := mul_le_mul_of_nonneg_left hreal₂.le hb
    have h3 : a * (t₁ + δ / 2) + b * (t₂ + δ / 2) = a * t₁ + b * t₂ + δ / 2 := by
      calc
        a * (t₁ + δ / 2) + b * (t₂ + δ / 2)
            = a * t₁ + b * t₂ + (a + b) * (δ / 2) := by ring
        _ = a * t₁ + b * t₂ + δ / 2 := by rw [hab, one_mul]
    linarith
  exact (iInf_le (fun c ↦ weightedDeviationObjEReal R ε c (a • z₁ + b • z₂) p)
    (a * c₁ + b * c₂)).trans (hsum_obj.trans (EReal.coe_le_coe_iff.mpr hlin_bound))

/-- **Proposition 2.1, Item 1 in `EReal` (epigraph convexity on `portfolioSimplex ι`)**: when
`R : ℝ → EReal` is nonnegative with convex epigraph and `p ∈ probSimplex τ`, the restricted
epigraph of `z ↦ deviationRiskEReal R ε z p` over `portfolioSimplex ι` is convex. -/
theorem prop_2_1_ereal_convex_epigraph {τ ι : Type*} [Fintype τ] [Fintype ι]
    {R : ℝ → EReal}
    (hR_conv : Convex ℝ {q : ℝ × ℝ | R q.1 ≤ (q.2 : EReal)})
    (hR_nonneg : ∀ x, 0 ≤ R x)
    (ε : τ → ι → ℝ) {p : τ → ℝ} (hp : p ∈ probSimplex τ) :
    Convex ℝ {q : (ι → ℝ) × ℝ |
      q.1 ∈ portfolioSimplex ι ∧ deviationRiskEReal R ε q.1 p ≤ (q.2 : EReal)} := by
  have hepi : {q : (ι → ℝ) × ℝ |
      q.1 ∈ portfolioSimplex ι ∧ deviationRiskEReal R ε q.1 p ≤ (q.2 : EReal)} =
      (portfolioSimplex ι ×ˢ (Set.univ : Set ℝ)) ∩
        {q : (ι → ℝ) × ℝ | deviationRiskEReal R ε q.1 p ≤ (q.2 : EReal)} := by
    ext q
    simp [and_comm]
  rw [hepi]
  exact (convex_portfolioSimplex.prod convex_univ).inter
    (prop_2_1_ereal_convex_epigraph_univ hR_conv hR_nonneg ε hp)

/-- **Proposition 2.1, Item 2 in `EReal` (nonnegativity)**: when `∀ x, 0 ≤ R x` and
`p ∈ probSimplex τ`, `0 ≤ deviationRiskEReal R ε z p`. -/
theorem prop_2_1_ereal_nonneg {τ ι : Type*} [Fintype τ] [Fintype ι]
    {R : ℝ → EReal} (hR_nonneg : ∀ x, 0 ≤ R x)
    (ε : τ → ι → ℝ) (z : ι → ℝ) {p : τ → ℝ} (hp : p ∈ probSimplex τ) :
    0 ≤ deviationRiskEReal R ε z p := by
  rw [deviationRiskEReal_def]
  exact le_iInf fun c ↦ Finset.sum_nonneg fun j _ ↦
    mul_nonneg (EReal.coe_nonneg.mpr (hp.nonneg j)) (hR_nonneg _)

/-- **Proposition 2.1, Item 3 in `EReal` (shift invariance)**: shifting `ε` by a constant vector
`a : ι → ℝ` preserves `deviationRiskEReal R ε z p`. -/
theorem prop_2_1_ereal_shift_invariant {τ ι : Type*} [Fintype τ] [Fintype ι]
    (R : ℝ → EReal) (ε : τ → ι → ℝ) (a z : ι → ℝ) (p : τ → ℝ) :
    deviationRiskEReal R (fun j ↦ ε j + a) z p = deviationRiskEReal R ε z p := by
  simp only [deviationRiskEReal_def, weightedDeviationObjEReal_apply]
  have hshift : ∀ c : ℝ,
      (∑ j, (p j : EReal) * R (dotProduct (ε j + a) z - c)) =
        ∑ j, (p j : EReal) * R (dotProduct (ε j) z - (c - dotProduct a z)) := fun c ↦ by
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [add_dotProduct]
    congr 2
    ring
  simp_rw [hshift]
  refine congr_arg sInf ?_
  ext y
  constructor
  · rintro ⟨c, rfl⟩
    exact ⟨c - dotProduct a z, rfl⟩
  · rintro ⟨c', rfl⟩
    exact ⟨c' + dotProduct a z, by simp only [add_sub_cancel_right]⟩

/-- Mean-adjusted centering identity in `EReal`: subtracting `errorMean ε p` from every error
outcome `ε j` preserves `deviationRiskEReal R ε z p`. -/
theorem prop_2_1_ereal_mean_adjusted {τ ι : Type*} [Fintype τ] [Fintype ι]
    (R : ℝ → EReal) (ε : τ → ι → ℝ) (z : ι → ℝ) (p : τ → ℝ) :
    deviationRiskEReal R (fun j ↦ ε j - errorMean ε p) z p = deviationRiskEReal R ε z p := by
  simpa only [sub_eq_add_neg] using prop_2_1_ereal_shift_invariant R ε (-errorMean ε p) z p

/-- **Proposition 2.1, Item 4 in `EReal` (symmetry)**: when `∀ x, R (-x) = R x`, negating `ε`
preserves `deviationRiskEReal R ε z p`. -/
theorem prop_2_1_ereal_symmetric {τ ι : Type*} [Fintype τ] [Fintype ι]
    {R : ℝ → EReal} (hR_symm : ∀ x, R (-x) = R x)
    (ε : τ → ι → ℝ) (z : ι → ℝ) (p : τ → ℝ) :
    deviationRiskEReal R (fun j ↦ -ε j) z p = deviationRiskEReal R ε z p := by
  simp only [deviationRiskEReal_def, weightedDeviationObjEReal_apply]
  have hneg : ∀ c : ℝ,
      (∑ j, (p j : EReal) * R (dotProduct (-ε j) z - c)) =
        ∑ j, (p j : EReal) * R (dotProduct (ε j) z - (-c)) := fun c ↦ by
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [neg_dotProduct, ← hR_symm (dotProduct (ε j) z - (-c))]
    congr 1
    ring
  simp_rw [hneg]
  refine congr_arg sInf ?_
  ext y
  constructor
  · rintro ⟨c, rfl⟩
    exact ⟨-c, rfl⟩
  · rintro ⟨c', rfl⟩
    exact ⟨-c', by simp only [neg_neg]⟩

/-- **Extended-Real Counterexample (`MyBib.tex:542, 567`)**: the closed convex even nonnegative
indicator function `R x = if |x| ≤ 1 then 0 else ⊤` satisfies every standing hypothesis of
Proposition 2.1 (`0 ≤ R x`, `R 0 = 0`, `R (-x) = R x`, convex epigraph, lower semicontinuity), yet
for `τ = Fin 2`, `ι = Fin 1`, `ε = ![![0], ![3]]`, `z = ![1] ∈ portfolioSimplex (Fin 1)`, and
`p = ![1 / 2, 1 / 2] ∈ probSimplex (Fin 2)`, we have `deviationRiskEReal R ε z p = ⊤` (not finite
in `ℝ_+`). -/
theorem prop_2_1_extended_real_counterexample :
    ∃ (R : ℝ → EReal) (ε : Fin 2 → Fin 1 → ℝ) (z : Fin 1 → ℝ) (p : Fin 2 → ℝ),
      (∀ x, 0 ≤ R x) ∧
      R 0 = 0 ∧
      (∀ x, R (-x) = R x) ∧
      Convex ℝ {q : ℝ × ℝ | R q.1 ≤ (q.2 : EReal)} ∧
      LowerSemicontinuous R ∧
      z ∈ portfolioSimplex (Fin 1) ∧
      p ∈ probSimplex (Fin 2) ∧
      deviationRiskEReal R ε z p = ⊤ := by
  let R : ℝ → EReal := fun x ↦ if |x| ≤ 1 then 0 else ⊤
  let ε : Fin 2 → Fin 1 → ℝ := ![![0], ![3]]
  let z : Fin 1 → ℝ := ![1]
  let p : Fin 2 → ℝ := ![1 / 2, 1 / 2]
  refine ⟨R, ε, z, p, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro x
    dsimp [R]
    split_ifs <;> simp
  · simp [R]
  · intro x
    simp [R, abs_neg]
  · intro q₁ hq₁ q₂ hq₂ a b ha hb hab
    change R q₁.1 ≤ (q₁.2 : EReal) at hq₁
    change R q₂.1 ≤ (q₂.2 : EReal) at hq₂
    have h₁ : |q₁.1| ≤ 1 ∧ 0 ≤ q₁.2 := by
      dsimp [R] at hq₁
      split_ifs at hq₁ with h
      · exact ⟨h, EReal.coe_nonneg.mp hq₁⟩
      · exact False.elim (EReal.coe_ne_top _ (top_le_iff.mp hq₁))
    have h₂ : |q₂.1| ≤ 1 ∧ 0 ≤ q₂.2 := by
      dsimp [R] at hq₂
      split_ifs at hq₂ with h
      · exact ⟨h, EReal.coe_nonneg.mp hq₂⟩
      · exact False.elim (EReal.coe_ne_top _ (top_le_iff.mp hq₂))
    change R (a * q₁.1 + b * q₂.1) ≤ ((a * q₁.2 + b * q₂.2 : ℝ) : EReal)
    have habs : |a * q₁.1 + b * q₂.1| ≤ 1 := by
      calc
        |a * q₁.1 + b * q₂.1|
            ≤ |a * q₁.1| + |b * q₂.1| := abs_add_le _ _
        _ = a * |q₁.1| + b * |q₂.1| := by
            rw [abs_mul, abs_mul, abs_of_nonneg ha, abs_of_nonneg hb]
        _ ≤ a * 1 + b * 1 := add_le_add
            (mul_le_mul_of_nonneg_left h₁.1 ha) (mul_le_mul_of_nonneg_left h₂.1 hb)
        _ = 1 := by linarith
    dsimp [R]
    rw [ite_eq_left_iff.mpr fun hnot ↦ False.elim (hnot habs)]
    exact EReal.coe_nonneg.mpr (add_nonneg (mul_nonneg ha h₁.2) (mul_nonneg hb h₂.2))
  · rw [lowerSemicontinuous_iff_isClosed_preimage]
    intro a
    induction a with
    | bot =>
      have heq : R ⁻¹' Set.Iic ⊥ = ∅ := by
        ext x
        simp only [Set.mem_preimage, Set.mem_Iic, Set.mem_empty_iff_false, iff_false, not_le]
        dsimp [R]
        split_ifs
        · exact EReal.bot_lt_coe 0
        · exact bot_lt_top
      rw [heq]
      exact isClosed_empty
    | top => simp
    | coe r =>
      by_cases hr : 0 ≤ r
      · have heq : R ⁻¹' Set.Iic (r : EReal) = Set.Icc (-1 : ℝ) 1 := by
          ext x
          simp only [Set.mem_preimage, Set.mem_Iic, Set.mem_Icc]
          dsimp [R]
          split_ifs with h
          · simp [hr, abs_le.mp h]
          · exact iff_of_false (by simp [EReal.coe_ne_top]) (fun hle ↦ h (abs_le.mpr hle))
        rw [heq]
        exact isClosed_Icc
      · have heq : R ⁻¹' Set.Iic (r : EReal) = ∅ := by
          ext x
          simp only [Set.mem_preimage, Set.mem_Iic, Set.mem_empty_iff_false, iff_false, not_le]
          dsimp [R]
          split_ifs
          · exact EReal.coe_lt_coe_iff.mpr (not_le.mp hr)
          · exact EReal.coe_lt_top r
        rw [heq]
        exact isClosed_empty
  · rw [Set.mem_ofPred_eq, isProbDist_iff]
    refine ⟨fun i ↦ ?_, by simp [z]⟩
    fin_cases i
    norm_num [z]
  · rw [Set.mem_ofPred_eq, isProbDist_iff]
    refine ⟨fun j ↦ ?_, by norm_num [Fin.sum_univ_two, p]⟩
    fin_cases j <;> norm_num [p]
  · have hobj : ∀ c : ℝ, weightedDeviationObjEReal R ε c z p = ⊤ := fun c ↦ by
      rw [weightedDeviationObjEReal_apply, Fin.sum_univ_two]
      have hdot₀ : dotProduct (ε 0) z - c = -c := by
        simp [dotProduct, ε, z]
      have hdot₁ : dotProduct (ε 1) z - c = 3 - c := by
        simp [dotProduct, ε, z]
      rw [hdot₀, hdot₁]
      have hp_pos : (0 : ℝ) < 1 / 2 := by norm_num
      by_cases hc : |-c| ≤ 1
      · have hc₁ : |3 - c| > 1 := by
          have hle := (abs_le.mp hc).1
          rw [gt_iff_lt, lt_abs]
          left
          linarith
        have hR₀ : R (-c) = 0 := ite_eq_left_iff.mpr fun hnot ↦ False.elim (hnot hc)
        have hR₁ : R (3 - c) = ⊤ := ite_eq_right_iff.mpr fun hle ↦ False.elim (hc₁.not_ge hle)
        simp only [p, Matrix.cons_val_zero, Matrix.cons_val_one, hR₀, hR₁, mul_zero,
          EReal.coe_mul_top_of_pos hp_pos, zero_add]
      · have hR₀ : R (-c) = ⊤ := ite_eq_right_iff.mpr fun hle ↦ False.elim (hc hle)
        have hnn₁ : (0 : EReal) ≤ ((p 1 : ℝ) : EReal) * R (3 - c) := by
          refine mul_nonneg ?_ ?_
          · simp [p]
          · dsimp [R]
            split_ifs <;> simp
        simp only [p, Matrix.cons_val_zero, Matrix.cons_val_one, hR₀,
          EReal.coe_mul_top_of_pos hp_pos]
        exact EReal.top_add_of_ne_bot (ne_bot_of_gt ((EReal.bot_lt_coe 0).trans_le hnn₁))
    simp only [deviationRiskEReal_def, hobj, iInf_const]

/-- **Sharp finiteness repair for Proposition 2.1 (`EReal`)**: when `p ∈ probSimplex τ` and there
exists `c : ℝ` such that `R (ε j ⬝ᵥ z - c) ≠ ⊤` for all `j` in the support of `p`,
`deviationRiskEReal R ε z p` is finite (`≠ ⊤`). -/
theorem prop_2_1_ereal_finite_of_finite_dom {τ ι : Type*} [Fintype τ] [Fintype ι]
    {R : ℝ → EReal}
    (ε : τ → ι → ℝ) (z : ι → ℝ) {p : τ → ℝ} (hp : p ∈ probSimplex τ)
    (hdom : ∃ c : ℝ, ∀ j : τ, p j ≠ 0 → R (dotProduct (ε j) z - c) ≠ ⊤) :
    deviationRiskEReal R ε z p ≠ ⊤ := by
  obtain ⟨c, hc⟩ := hdom
  have hobj_ntop : weightedDeviationObjEReal R ε c z p ≠ ⊤ := by
    rw [weightedDeviationObjEReal_apply]
    refine finset_sum_ne_top_dev Finset.univ fun j _ ↦ ?_
    by_cases hp0 : p j = 0
    · simp [hp0]
    · exact (EReal.mul_ne_top (p j : EReal) (R (dotProduct (ε j) z - c))).mpr
        ⟨Or.inl (EReal.coe_ne_bot _), Or.inl (EReal.coe_nonneg.mpr (hp.nonneg j)),
          Or.inl (EReal.coe_ne_top _), Or.inr (hc j hp0)⟩
  intro htop
  have hle : (⊤ : EReal) ≤ weightedDeviationObjEReal R ε c z p := by
    calc
      (⊤ : EReal) = deviationRiskEReal R ε z p := htop.symm
      _ ≤ weightedDeviationObjEReal R ε c z p :=
        iInf_le (fun c' ↦ weightedDeviationObjEReal R ε c' z p) c
  exact hobj_ntop (top_le_iff.mp hle)

/-- **Finiteness of `deviationRiskEReal` for everywhere-finite losses**: when `∀ x, R x ≠ ⊤` and
`p ∈ probSimplex τ`, `deviationRiskEReal R ε z p ≠ ⊤` for every `ε` and `z`. -/
theorem prop_2_1_ereal_finite_of_ne_top {τ ι : Type*} [Fintype τ] [Fintype ι]
    {R : ℝ → EReal} (hR_top : ∀ x, R x ≠ ⊤)
    (ε : τ → ι → ℝ) (z : ι → ℝ) {p : τ → ℝ} (hp : p ∈ probSimplex τ) :
    deviationRiskEReal R ε z p ≠ ⊤ :=
  prop_2_1_ereal_finite_of_finite_dom ε z hp ⟨0, fun _ _ ↦ hR_top _⟩

/-- **Sharp repaired Proposition 2.1, Item 1 in `ℝ_+`**: when `R : ℝ → EReal` is nonnegative with
convex epigraph, `p ∈ probSimplex τ`, and `S` is a convex set on which
`deviationRiskEReal R ε z p ≠ ⊤`, `z ↦ (deviationRiskEReal R ε z p).toReal` is convex and
nonnegative on `S` and agrees with `deviationRiskEReal R ε z p` in `EReal`. -/
theorem prop_2_1_ereal_convexOn_toReal {τ ι : Type*} [Fintype τ] [Fintype ι]
    {R : ℝ → EReal}
    (hR_conv : Convex ℝ {q : ℝ × ℝ | R q.1 ≤ (q.2 : EReal)})
    (hR_nonneg : ∀ x, 0 ≤ R x)
    (ε : τ → ι → ℝ) {p : τ → ℝ} (hp : p ∈ probSimplex τ)
    {S : Set (ι → ℝ)} (hS : Convex ℝ S)
    (hfin : ∀ z ∈ S, deviationRiskEReal R ε z p ≠ ⊤) :
    ConvexOn ℝ S (fun z ↦ (deviationRiskEReal R ε z p).toReal) ∧
      ∀ z ∈ S, 0 ≤ (deviationRiskEReal R ε z p).toReal ∧
        ((deviationRiskEReal R ε z p).toReal : EReal) = deviationRiskEReal R ε z p := by
  have hepi := prop_2_1_ereal_convex_epigraph_univ hR_conv hR_nonneg ε hp
  have hnbot : ∀ z : ι → ℝ, deviationRiskEReal R ε z p ≠ ⊥ := fun z ↦
    ne_bot_of_gt ((EReal.bot_lt_coe 0).trans_le (prop_2_1_ereal_nonneg hR_nonneg ε z hp))
  refine ⟨⟨hS, fun z₁ hz₁ z₂ hz₂ a b ha hb hab ↦ ?_⟩, fun z hz ↦ ?_⟩
  · have h1 : (z₁, (deviationRiskEReal R ε z₁ p).toReal) ∈
        {q : (ι → ℝ) × ℝ | deviationRiskEReal R ε q.1 p ≤ (q.2 : EReal)} := by
      simp [EReal.coe_toReal (hfin z₁ hz₁) (hnbot z₁)]
    have h2 : (z₂, (deviationRiskEReal R ε z₂ p).toReal) ∈
        {q : (ι → ℝ) × ℝ | deviationRiskEReal R ε q.1 p ≤ (q.2 : EReal)} := by
      simp [EReal.coe_toReal (hfin z₂ hz₂) (hnbot z₂)]
    have hcomb := hepi h1 h2 ha hb hab
    change deviationRiskEReal R ε (a • z₁ + b • z₂) p ≤
      ((a * (deviationRiskEReal R ε z₁ p).toReal +
        b * (deviationRiskEReal R ε z₂ p).toReal : ℝ) : EReal) at hcomb
    have hcomb_mem : a • z₁ + b • z₂ ∈ S := hS hz₁ hz₂ ha hb hab
    rw [← EReal.coe_toReal (hfin _ hcomb_mem) (hnbot _), EReal.coe_le_coe_iff] at hcomb
    simpa [smul_eq_mul] using hcomb
  · refine ⟨EReal.toReal_nonneg (prop_2_1_ereal_nonneg hR_nonneg ε z hp), ?_⟩
    exact EReal.coe_toReal (hfin z hz) (hnbot z)

/-- **Sharp repaired Proposition 2.1, Item 1 on `portfolioSimplex ι` for extended-real `R`**:
under the sharp domain condition
`∀ z ∈ portfolioSimplex ι, ∃ c, ∀ j, p j ≠ 0 → R (ε j ⬝ᵥ z - c) ≠ ⊤`,
`z ↦ (deviationRiskEReal R ε z p).toReal` is convex and nonnegative on `portfolioSimplex ι`. -/
theorem prop_2_1_ereal_convexOn_portfolioSimplex {τ ι : Type*} [Fintype τ] [Fintype ι]
    {R : ℝ → EReal}
    (hR_conv : Convex ℝ {q : ℝ × ℝ | R q.1 ≤ (q.2 : EReal)})
    (hR_nonneg : ∀ x, 0 ≤ R x)
    (ε : τ → ι → ℝ) {p : τ → ℝ} (hp : p ∈ probSimplex τ)
    (hdom : ∀ z ∈ portfolioSimplex ι,
      ∃ c : ℝ, ∀ j : τ, p j ≠ 0 → R (dotProduct (ε j) z - c) ≠ ⊤) :
    ConvexOn ℝ (portfolioSimplex ι) (fun z ↦ (deviationRiskEReal R ε z p).toReal) ∧
      ∀ z ∈ portfolioSimplex ι, 0 ≤ (deviationRiskEReal R ε z p).toReal ∧
        ((deviationRiskEReal R ε z p).toReal : EReal) = deviationRiskEReal R ε z p :=
  prop_2_1_ereal_convexOn_toReal hR_conv hR_nonneg ε hp convex_portfolioSimplex
    fun z hz ↦ prop_2_1_ereal_finite_of_finite_dom ε z hp (hdom z hz)

/-! ### 4. Portfolio error covariance and Corollary B.1 -/

/-- The weighted prediction error covariance matrix `errorCovariance ε p` (Appendix B, eq.
(11)) is symmetric. -/
theorem errorCovariance_isSymm {τ ι : Type*} [Fintype τ]
    (ε : τ → ι → ℝ) (p : τ → ℝ) :
    (errorCovariance ε p).IsSymm := by
  ext i k
  simp only [Matrix.transpose_apply, errorCovariance_apply]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  ring

/-- Quadratic form identity for the weighted prediction error covariance matrix (Appendix B,
`MyBib.tex:1807-1819`):
`z ⬝ᵥ (errorCovariance ε p *ᵥ z) = ∑ j, p j * (ε j ⬝ᵥ z - z ⬝ᵥ errorMean ε p) ^ 2`. -/
theorem errorCovariance_quadForm_eq {τ ι : Type*} [Fintype τ] [Fintype ι]
    (ε : τ → ι → ℝ) (p : τ → ℝ) (z : ι → ℝ) :
    dotProduct z (errorCovariance ε p *ᵥ z) =
      ∑ j, p j * (dotProduct (ε j) z - dotProduct z (errorMean ε p)) ^ 2 := by
  have hlin : ∀ j : τ,
      dotProduct (ε j) z - dotProduct z (errorMean ε p) =
        ∑ i, z i * (ε j i - errorMean ε p i) := fun j ↦ by
    simp only [dotProduct, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    ring
  simp_rw [hlin, sq, Finset.sum_mul_sum, Finset.mul_sum]
  rw [Finset.sum_comm]
  simp only [dotProduct, Matrix.mulVec, errorCovariance_apply, Finset.sum_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  ring

/-- The weighted prediction error covariance matrix `errorCovariance ε p` is positive semidefinite
whenever `∀ j, 0 ≤ p j` (Appendix B, `MyBib.tex:1744-1746`). -/
theorem errorCovariance_posSemidef {τ ι : Type*} [Fintype τ] [Finite ι]
    (ε : τ → ι → ℝ) {p : τ → ℝ} (hp : ∀ j, 0 ≤ p j) :
    (errorCovariance ε p).PosSemidef := by
  cases nonempty_fintype ι
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg (errorCovariance_isSymm ε p) fun z ↦ ?_
  rw [star_trivial, errorCovariance_quadForm_eq]
  exact Finset.sum_nonneg fun j _ ↦ mul_nonneg (hp j) (sq_nonneg _)

/-- First derivative of the quadratic deviation objective `c ↦ weightedDeviationObj (· ^ 2) ε c z p`
for `p ∈ probSimplex τ` (Appendix B, `MyBib.tex:1778-1780`). -/
theorem hasDerivAt_quadraticDeviationObj {τ ι : Type*} [Fintype τ] [Fintype ι]
    (ε : τ → ι → ℝ) (z : ι → ℝ) {p : τ → ℝ} (hp : p ∈ probSimplex τ) (c : ℝ) :
    HasDerivAt (fun x ↦ weightedDeviationObj (fun t ↦ t ^ 2) ε x z p)
      (2 * c - 2 * ∑ j, p j * dotProduct (ε j) z) c := by
  have hterm : ∀ j ∈ Finset.univ,
      HasDerivAt (fun x ↦ p j * (dotProduct (ε j) z - x) ^ 2)
        (p j * (2 * c - 2 * dotProduct (ε j) z)) c := fun j _ ↦ by
    have h1 : HasDerivAt (fun x ↦ dotProduct (ε j) z - x) (-1) c := by
      simpa using (hasDerivAt_id c).const_sub (dotProduct (ε j) z)
    have h2 : HasDerivAt (fun x ↦ (dotProduct (ε j) z - x) ^ 2)
        (2 * (dotProduct (ε j) z - c) ^ (2 - 1) * (-1)) c := h1.pow 2
    have h3 : HasDerivAt (fun x ↦ p j * (dotProduct (ε j) z - x) ^ 2)
        (0 * (dotProduct (ε j) z - c) ^ 2 +
          p j * (2 * (dotProduct (ε j) z - c) ^ (2 - 1) * (-1))) c :=
      HasDerivAt.mul (hasDerivAt_const c (p j)) h2
    refine h3.congr_deriv ?_
    ring
  have hsum : HasDerivAt (∑ j, fun x ↦ p j * (dotProduct (ε j) z - x) ^ 2)
      (∑ j, p j * (2 * c - 2 * dotProduct (ε j) z)) c :=
    HasDerivAt.sum hterm
  have hfun : (∑ j, fun x ↦ p j * (dotProduct (ε j) z - x) ^ 2) =
      (fun x ↦ weightedDeviationObj (fun t ↦ t ^ 2) ε x z p) := by
    ext x
    simp [weightedDeviationObj_apply]
  rw [hfun] at hsum
  refine hsum.congr_deriv ?_
  have hmul2 : ∀ j : τ, p j * (2 * dotProduct (ε j) z) = 2 * (p j * dotProduct (ε j) z) :=
    fun j ↦ by ring
  calc
    (∑ j, p j * (2 * c - 2 * dotProduct (ε j) z))
        = (∑ j, p j) * (2 * c) - 2 * ∑ j, p j * dotProduct (ε j) z := by
          simp_rw [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, hmul2, ← Finset.mul_sum]
    _ = 2 * c - 2 * ∑ j, p j * dotProduct (ε j) z := by
        rw [hp.sum_eq_one, one_mul]

/-- Second derivative of `c ↦ weightedDeviationObj (· ^ 2) ε c z p` equals `2` for
`p ∈ probSimplex τ` (Appendix B, `MyBib.tex:1781`). -/
theorem hasDerivAt_deriv_quadraticDeviationObj {τ ι : Type*} [Fintype τ] [Fintype ι]
    (ε : τ → ι → ℝ) (z : ι → ℝ) {p : τ → ℝ} (hp : p ∈ probSimplex τ) (c : ℝ) :
    HasDerivAt (deriv fun x ↦ weightedDeviationObj (fun t ↦ t ^ 2) ε x z p) 2 c := by
  have hderiv : (deriv fun x ↦ weightedDeviationObj (fun t ↦ t ^ 2) ε x z p) =
      fun x ↦ 2 * x - 2 * ∑ j, p j * dotProduct (ε j) z := by
    ext x
    exact (hasDerivAt_quadraticDeviationObj ε z hp x).deriv
  rw [hderiv]
  have h2 := (HasDerivAt.mul (hasDerivAt_const c (2 : ℝ)) (hasDerivAt_id c)).sub_const
    (2 * ∑ j, p j * dotProduct (ε j) z)
  exact h2.congr_deriv (by ring)

/-- Linear identity `z ⬝ᵥ errorMean ε p = ∑ j, p j * (ε j ⬝ᵥ z)` (Appendix B,
`MyBib.tex:1800-1802`). -/
theorem dotProduct_errorMean_eq {τ ι : Type*} [Fintype τ] [Fintype ι]
    (ε : τ → ι → ℝ) (p : τ → ℝ) (z : ι → ℝ) :
    dotProduct z (errorMean ε p) = ∑ j, p j * dotProduct (ε j) z := by
  simp only [dotProduct, errorMean_apply, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  ring

/-- Exact algebraic completion of the square for the quadratic deviation objective when
`p ∈ probSimplex τ`:
`weightedDeviationObj (· ^ 2) ε c z p =
  z ⬝ᵥ (errorCovariance ε p *ᵥ z) + (c - z ⬝ᵥ errorMean ε p) ^ 2`. -/
theorem quadraticDeviationObj_eq_add_sq {τ ι : Type*} [Fintype τ] [Fintype ι]
    (ε : τ → ι → ℝ) (c : ℝ) (z : ι → ℝ) {p : τ → ℝ} (hp : p ∈ probSimplex τ) :
    weightedDeviationObj (fun x ↦ x ^ 2) ε c z p =
      dotProduct z (errorCovariance ε p *ᵥ z) + (c - dotProduct z (errorMean ε p)) ^ 2 := by
  set μz : ℝ := dotProduct z (errorMean ε p)
  have hμz : (∑ j, p j * dotProduct (ε j) z) = μz := (dotProduct_errorMean_eq ε p z).symm
  rw [weightedDeviationObj_apply, errorCovariance_quadForm_eq]
  have hexp : ∀ j : τ,
      p j * (dotProduct (ε j) z - c) ^ 2 =
        p j * (dotProduct (ε j) z - μz) ^ 2 +
          2 * (μz - c) * (p j * (dotProduct (ε j) z - μz)) +
          p j * (c - μz) ^ 2 := fun j ↦ by
    ring
  simp_rw [hexp, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_mul]
  have hcross : (∑ j, p j * (dotProduct (ε j) z - μz)) = 0 := by
    simp_rw [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, hμz, hp.sum_eq_one, one_mul,
      sub_self]
  rw [hcross, hp.sum_eq_one]
  ring

/-- Global optimality witness for `c* = z ⬝ᵥ errorMean ε p` on the quadratic deviation objective
when `p ∈ probSimplex τ`. -/
theorem isMinOn_quadraticDeviationObj {τ ι : Type*} [Fintype τ] [Fintype ι]
    (ε : τ → ι → ℝ) (z : ι → ℝ) {p : τ → ℝ} (hp : p ∈ probSimplex τ) :
    IsMinOn (fun c ↦ weightedDeviationObj (fun x ↦ x ^ 2) ε c z p) Set.univ
      (dotProduct z (errorMean ε p)) := by
  rw [isMinOn_univ_iff]
  intro c
  rw [quadraticDeviationObj_eq_add_sq ε _ z hp, quadraticDeviationObj_eq_add_sq ε c z hp]
  simp only [sub_self, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, add_zero]
  exact le_add_of_nonneg_right (sq_nonneg _)

/-- Uniqueness of the global minimizer `c* = z ⬝ᵥ errorMean ε p` of the quadratic deviation
objective for `p ∈ probSimplex τ` (Appendix B, `MyBib.tex:1784-1803`). -/
theorem eq_dotProduct_errorMean_of_isMin {τ ι : Type*} [Fintype τ] [Fintype ι]
    (ε : τ → ι → ℝ) (z : ι → ℝ) {p : τ → ℝ} (hp : p ∈ probSimplex τ) {c : ℝ}
    (hc : ∀ c' : ℝ, weightedDeviationObj (fun x ↦ x ^ 2) ε c z p ≤
      weightedDeviationObj (fun x ↦ x ^ 2) ε c' z p) :
    c = dotProduct z (errorMean ε p) := by
  have hle := hc (dotProduct z (errorMean ε p))
  rw [quadraticDeviationObj_eq_add_sq ε c z hp, quadraticDeviationObj_eq_add_sq ε _ z hp] at hle
  simp only [sub_self, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, add_zero] at hle
  have hsq : (c - dotProduct z (errorMean ε p)) ^ 2 ≤ 0 := by linarith
  exact sub_eq_zero.mp (sq_eq_zero_iff.mp (le_antisymm hsq (sq_nonneg _)))

/-- **Corollary B.1 (`coroll:variance`, `MyBib.tex:596-606, 1760-1825`)**: for any
`p ∈ probSimplex τ` and `z : ι → ℝ`, the portfolio prediction error variance
`z ⬝ᵥ (errorCovariance ε p *ᵥ z)` equals `deviationRisk (fun x ↦ x ^ 2) ε z p`. -/
theorem corollary_B_1_portfolio_variance {τ ι : Type*} [Fintype τ] [Fintype ι]
    (ε : τ → ι → ℝ) (z : ι → ℝ) {p : τ → ℝ} (hp : p ∈ probSimplex τ) :
    dotProduct z (errorCovariance ε p *ᵥ z) = deviationRisk (fun x ↦ x ^ 2) ε z p := by
  rw [deviationRisk_def]
  have hbdd : BddBelow (Set.range fun c : ℝ ↦ weightedDeviationObj (fun x ↦ x ^ 2) ε c z p) := by
    refine ⟨dotProduct z (errorCovariance ε p *ᵥ z), Set.forall_mem_range.mpr fun c ↦ ?_⟩
    rw [quadraticDeviationObj_eq_add_sq ε c z hp]
    exact le_add_of_nonneg_right (sq_nonneg _)
  refine le_antisymm ?_ ?_
  · refine le_ciInf fun c ↦ ?_
    rw [quadraticDeviationObj_eq_add_sq ε c z hp]
    exact le_add_of_nonneg_right (sq_nonneg _)
  · have hle := ciInf_le hbdd (dotProduct z (errorMean ε p))
    rwa [quadraticDeviationObj_eq_add_sq ε _ z hp, sub_self, zero_pow two_ne_zero, add_zero] at hle

/-- **Concrete two-asset, two-scenario witness for Proposition 2.1 and Corollary B.1**: for
`τ = Fin 2`, `ι = Fin 2`, `z = ![1 / 2, 1 / 2]`, `p = ![1 / 2, 1 / 2]`, and
`ε = ![![1, -1], ![-1, 3]]`, we have `z ∈ portfolioSimplex (Fin 2)`, `p ∈ probSimplex (Fin 2)`,
`errorMean ε p = ![0, 1]`, `errorCovariance ε p = ![![1, -2], ![-2, 4]]`, and
`deviationRisk (fun x ↦ x ^ 2) ε z p = dotProduct z (errorCovariance ε p *ᵥ z) = 1 / 4`. -/
theorem prop_2_1_and_cor_B_1_witness :
    let ε : Fin 2 → Fin 2 → ℝ := ![![1, -1], ![-1, 3]]
    let z : Fin 2 → ℝ := ![1 / 2, 1 / 2]
    let p : Fin 2 → ℝ := ![1 / 2, 1 / 2]
    z ∈ portfolioSimplex (Fin 2) ∧
      p ∈ probSimplex (Fin 2) ∧
      errorMean ε p = ![0, 1] ∧
      errorCovariance ε p = ![![1, -2], ![-2, 4]] ∧
      dotProduct z (errorCovariance ε p *ᵥ z) = 1 / 4 ∧
      deviationRisk (fun x ↦ x ^ 2) ε z p = 1 / 4 := by
  intro ε z p
  have hz : z ∈ portfolioSimplex (Fin 2) := by
    rw [Set.mem_ofPred_eq, isProbDist_iff]
    refine ⟨fun i ↦ ?_, by norm_num [Fin.sum_univ_two, z]⟩
    fin_cases i <;> norm_num [z]
  have hp : p ∈ probSimplex (Fin 2) := by
    rw [Set.mem_ofPred_eq, isProbDist_iff]
    refine ⟨fun j ↦ ?_, by norm_num [Fin.sum_univ_two, p]⟩
    fin_cases j <;> norm_num [p]
  have hmean : errorMean ε p = ![0, 1] := by
    ext i
    fin_cases i
    · simp [errorMean_apply, Fin.sum_univ_two, ε, p]
    · norm_num [errorMean_apply, Fin.sum_univ_two, ε, p]
  have hcov : errorCovariance ε p = ![![1, -2], ![-2, 4]] := by
    ext i k
    fin_cases i <;> fin_cases k <;>
      (simp [errorCovariance_apply, Fin.sum_univ_two, ε, p]; norm_num)
  have hquad : dotProduct z (errorCovariance ε p *ᵥ z) = 1 / 4 := by
    rw [hcov]
    simp [dotProduct, Matrix.mulVec, Fin.sum_univ_two, z]
    norm_num
  have hrisk : deviationRisk (fun x ↦ x ^ 2) ε z p = 1 / 4 := by
    rw [← corollary_B_1_portfolio_variance ε z hp, hquad]
  exact ⟨hz, hp, hmean, hcov, hquad, hrisk⟩

end Papers.arxiv_2206_05134

end
