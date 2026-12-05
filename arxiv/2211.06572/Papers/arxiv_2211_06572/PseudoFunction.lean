module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Bat-Od Battseren, "Quasi-Hermitian pair and
   co-amenability", arXiv:2211.06572, https://arxiv.org/abs/2211.06572. Original paper copyright
   (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.GroupTheory.Index
public import Mathlib.LinearAlgebra.FiniteDimensional.Defs
public import Papers.arxiv_2211_06572.BanachStarSpectral
public import Papers.arxiv_2211_06572.CosetConvolution
public import TauCeti.Analysis.CStarAlgebra.Completion

import Mathlib.Analysis.Normed.Algebra.GelfandFormula
import Mathlib.Topology.Algebra.Module.FiniteDimension
import TauCeti.Data.ENNReal.InterpolatedExponent
import TauCeti.MeasureTheory.Function.LpSeminorm.Count
import TauCeti.MeasureTheory.Integral.RieszThorin

/-!
# Pseudo-Function Banach `*`-Algebras `PF^*_p(G:H)`

This module constructs the pseudo-function Banach $*$-algebras $PF^*_p(G:H)$ for $1 \le p \le 2$
associated to a discrete group $G$ and subgroup $H \le G$, establishes the Riesz–Thorin
interpolation inequalities on $\ell^p(G/H)$ via countable $K$-orbits without assuming countability
of $G$, proves injectivity of the canonical embeddings $PF^*_{p_1}(G:H) \to PF^*_{p_2}(G:H)$
and $*$-semisimplicity, defines quasi-Hermitian and quasi-symmetric pairs, and establishes the
finite-index Hermitian property and spectral interpolation across $1 \le p_1 < p_2 < p_3 \le 2$.

All results are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Source correspondence

* Section 2.3 (`Quasi-Hermitian_pair.tex`, lines 168–205): $PF^*_p$-norm, completion
  $PF^*_p(G:H)$, identification $PF^*_2(G:H) \cong C^*_{\lambda_{G/H}}(G)$, and Lemma
  .
* Section 3.1 (`Quasi-Hermitian_pair.tex`, lines 211–234): Definition ,
  finite-index example (lines 217–219), and Proposition .
-/

public section

noncomputable section

open Filter MeasureTheory Set Topology UniformSpace
open scoped ENNReal NNReal

namespace Papers.arxiv_2211_06572

open DiscreteConvolution

/-! ## Exponents and the `PF^*_p` Norm on `ℓ¹(G:H)` -/

section PFStarNorm

/-- The extended nonnegative real exponent corresponding to a real parameter `p`. -/
@[expose] def pfExp (p : ℝ) : ℝ≥0∞ := ENNReal.ofReal p

/-- Definitional equality for `pfExp`. -/
theorem pfExp_def (p : ℝ) : pfExp p = ENNReal.ofReal p := rfl

/-- The Hölder conjugate extended exponent of `pfExp p`. -/
@[expose] def pfConjExp (p : ℝ) : ℝ≥0∞ := (pfExp p).conjExponent

/-- Definitional equality for `pfConjExp`. -/
theorem pfConjExp_def (p : ℝ) : pfConjExp p = (pfExp p).conjExponent := rfl

/-- `pfExp p` is always finite. -/
theorem pfExp_ne_top (p : ℝ) : pfExp p ≠ ∞ := ENNReal.ofReal_ne_top

/-- For `p ∈ [1, 2]`, `1 ≤ pfExp p`. -/
theorem one_le_pfExp {p : ℝ} (hp : p ∈ Set.Icc (1 : ℝ) 2) : 1 ≤ pfExp p :=
  ENNReal.one_le_ofReal.mpr hp.1

/-- For `p ∈ [1, 2]`, `pfExp p ≤ 2`. -/
theorem pfExp_le_two {p : ℝ} (hp : p ∈ Set.Icc (1 : ℝ) 2) : pfExp p ≤ 2 :=
  (ENNReal.ofReal_le_ofReal hp.2).trans_eq (by simp)

/-- For `p ∈ [1, 2]`, `1 ≤ pfConjExp p`. -/
theorem one_le_pfConjExp {p : ℝ} (_hp : p ∈ Set.Icc (1 : ℝ) 2) : 1 ≤ pfConjExp p := by
  rw [pfConjExp_def, ENNReal.conjExponent]; exact le_self_add

/-- For `p ∈ [1, 2]`, `pfExp p` and `pfConjExp p` are Hölder conjugate exponents. -/
theorem pfExp_holderConjugate {p : ℝ} (hp : p ∈ Set.Icc (1 : ℝ) 2) :
    (pfExp p).HolderConjugate (pfConjExp p) :=
  ENNReal.HolderConjugate.conjExponent (one_le_pfExp hp)

/-- At `p = 1`, `pfExp 1 = 1`. -/
@[simp] theorem pfExp_one : pfExp 1 = 1 := by simp [pfExp_def]

/-- At `p = 1`, `pfConjExp 1 = ∞`. -/
@[simp] theorem pfConjExp_one : pfConjExp 1 = ∞ := by
  simpa [pfConjExp_def] using (ENNReal.HolderConjugate.one_top).conjExponent_eq

/-- At `p = 2`, `pfExp 2 = 2`. -/
@[simp] theorem pfExp_two : pfExp 2 = 2 := by simp [pfExp_def]

/-- At `p = 2`, `pfConjExp 2 = 2`. -/
@[simp] theorem pfConjExp_two : pfConjExp 2 = 2 := by
  have h2 : (2 : ℝ≥0∞).HolderConjugate 2 := by
    rw [ENNReal.HolderConjugate, ENNReal.holderTriple_iff]
    norm_num [ENNReal.inv_two_add_inv_two]
  simpa [pfConjExp_def] using h2.conjExponent_eq

private lemma two_le_pfConjExp {p : ℝ} (hp : p ∈ Set.Icc (1 : ℝ) 2) : 2 ≤ pfConjExp p := by
  have hc := pfExp_holderConjugate hp
  refine ENNReal.inv_le_inv.mp ?_
  have hsub1 : (pfConjExp p)⁻¹ = 1 - (pfExp p)⁻¹ :=
    ENNReal.eq_sub_of_add_eq' ENNReal.one_ne_top (by rw [add_comm]; exact hc.inv_add_inv_eq_one)
  have hsub2 : (2 : ℝ≥0∞)⁻¹ = 1 - (2 : ℝ≥0∞)⁻¹ :=
    ENNReal.eq_sub_of_add_eq' ENNReal.one_ne_top ENNReal.inv_two_add_inv_two
  rw [hsub1, hsub2]
  exact tsub_le_tsub_left (ENNReal.inv_le_inv.mpr (pfExp_le_two hp)) 1

private lemma pfExp_lt_pfExp_of_lt {p₁ p₂ : ℝ} (hp₁ : 1 ≤ p₁) (h₁₂ : p₁ < p₂) :
    pfExp p₁ < pfExp p₂ :=
  (ENNReal.ofReal_lt_ofReal_iff (zero_lt_one.trans_le (hp₁.trans h₁₂.le))).mpr h₁₂

private lemma pfConjExp_lt_pfConjExp_of_lt {p₁ p₂ : ℝ} (hp₁ : p₁ ∈ Set.Icc (1 : ℝ) 2)
    (hp₂ : p₂ ∈ Set.Icc (1 : ℝ) 2) (h₁₂ : p₁ < p₂) :
    pfConjExp p₂ < pfConjExp p₁ := by
  have hc₁ := pfExp_holderConjugate hp₁
  have hc₂ := pfExp_holderConjugate hp₂
  have hinv_lt : (pfExp p₂)⁻¹ < (pfExp p₁)⁻¹ :=
    ENNReal.inv_lt_inv.mpr (pfExp_lt_pfExp_of_lt hp₁.1 h₁₂)
  have hq₂_ne0 : pfConjExp p₂ ≠ 0 := (zero_lt_one.trans_le (one_le_pfConjExp hp₂)).ne'
  by_contra! hle
  have hsum_lt : (pfExp p₂)⁻¹ + (pfConjExp p₂)⁻¹ < (pfExp p₁)⁻¹ + (pfConjExp p₁)⁻¹ :=
    ENNReal.add_lt_add_of_lt_of_le (ENNReal.inv_ne_top.mpr hq₂_ne0) hinv_lt
      (ENNReal.inv_le_inv.mpr hle)
  exact hsum_lt.ne (hc₂.inv_add_inv_eq_one.trans hc₁.inv_add_inv_eq_one.symm)

private lemma pfConjExp_ne_top_of_one_lt {p : ℝ} (hp : p ∈ Set.Icc (1 : ℝ) 2) (hp1 : 1 < p) :
    pfConjExp p ≠ ∞ := by
  have h := pfConjExp_lt_pfConjExp_of_lt (p₁ := 1) (p₂ := p) (by norm_num) hp hp1
  rw [pfConjExp_one] at h
  exact h.ne

variable {G : Type*} [Group G]

/-- The $PF^*_p$-norm on $\ell^1(G:H)$ for $1 \le p \le 2$, defined by
$\|a\|_{PF^*_p} = \max\{\|\widetilde{\lambda}^p_{G/H}(a)\|, \|\widetilde{\lambda}^q_{G/H}(a)\|\}$.
-/
@[expose] def pfStarNorm (H : Subgroup G) (p : ℝ) (hp : p ∈ Set.Icc (1 : ℝ) 2)
    (a : CosetL1Algebra G H) : ℝ :=
  have : Fact (1 ≤ pfExp p) := ⟨one_le_pfExp hp⟩
  have : Fact (1 ≤ pfConjExp p) := ⟨one_le_pfConjExp hp⟩
  max ‖lambdaLpQuot G H (pfExp p) a‖ ‖lambdaLpQuot G H (pfConjExp p) a‖

/-- Definitional formula for `pfStarNorm` with explicit `Fact` instances. -/
theorem pfStarNorm_def (H : Subgroup G) (p : ℝ) (hp : p ∈ Set.Icc (1 : ℝ) 2)
    [Fact (1 ≤ pfExp p)] [Fact (1 ≤ pfConjExp p)] (a : CosetL1Algebra G H) :
    pfStarNorm H p hp a =
      max ‖lambdaLpQuot G H (pfExp p) a‖ ‖lambdaLpQuot G H (pfConjExp p) a‖ := rfl

/-- `pfStarNorm` is nonnegative. -/
theorem pfStarNorm_nonneg (H : Subgroup G) (p : ℝ) (hp : p ∈ Set.Icc (1 : ℝ) 2)
    (a : CosetL1Algebra G H) : 0 ≤ pfStarNorm H p hp a := by
  have : Fact (1 ≤ pfExp p) := ⟨one_le_pfExp hp⟩
  have : Fact (1 ≤ pfConjExp p) := ⟨one_le_pfConjExp hp⟩
  rw [pfStarNorm_def]
  exact le_max_of_le_left (norm_nonneg _)

/-- `pfStarNorm` vanishes at `0`. -/
@[simp] theorem pfStarNorm_zero (H : Subgroup G) (p : ℝ) (hp : p ∈ Set.Icc (1 : ℝ) 2) :
    pfStarNorm H p hp 0 = 0 := by
  have : Fact (1 ≤ pfExp p) := ⟨one_le_pfExp hp⟩
  have : Fact (1 ≤ pfConjExp p) := ⟨one_le_pfConjExp hp⟩
  simp [pfStarNorm_def]

/-- `pfStarNorm` separates points from `0`. -/
@[simp] theorem pfStarNorm_eq_zero_iff (H : Subgroup G) (p : ℝ) (hp : p ∈ Set.Icc (1 : ℝ) 2)
    {a : CosetL1Algebra G H} : pfStarNorm H p hp a = 0 ↔ a = 0 := by
  have : Fact (1 ≤ pfExp p) := ⟨one_le_pfExp hp⟩
  have : Fact (1 ≤ pfConjExp p) := ⟨one_le_pfConjExp hp⟩
  refine ⟨fun h ↦ ?_, fun h ↦ by simp [h]⟩
  rw [pfStarNorm_def] at h
  have h0 : lambdaLpQuot G H (pfExp p) a = 0 :=
    norm_eq_zero.mp (le_antisymm ((le_max_left _ _).trans_eq h) (norm_nonneg _))
  exact lambdaLpQuot_injective H (pfExp p) (h0.trans (map_zero _).symm)

/-- Triangle inequality for `pfStarNorm`. -/
theorem pfStarNorm_add_le (H : Subgroup G) (p : ℝ) (hp : p ∈ Set.Icc (1 : ℝ) 2)
    (a b : CosetL1Algebra G H) :
    pfStarNorm H p hp (a + b) ≤ pfStarNorm H p hp a + pfStarNorm H p hp b := by
  have : Fact (1 ≤ pfExp p) := ⟨one_le_pfExp hp⟩
  have : Fact (1 ≤ pfConjExp p) := ⟨one_le_pfConjExp hp⟩
  simp only [pfStarNorm_def, map_add]
  exact max_le
    ((norm_add_le _ _).trans (add_le_add (le_max_left _ _) (le_max_left _ _)))
    ((norm_add_le _ _).trans (add_le_add (le_max_right _ _) (le_max_right _ _)))

/-- Complex homogeneity of `pfStarNorm`. -/
theorem pfStarNorm_smul (H : Subgroup G) (p : ℝ) (hp : p ∈ Set.Icc (1 : ℝ) 2)
    (c : ℂ) (a : CosetL1Algebra G H) :
    pfStarNorm H p hp (c • a) = ‖c‖ * pfStarNorm H p hp a := by
  have : Fact (1 ≤ pfExp p) := ⟨one_le_pfExp hp⟩
  have : Fact (1 ≤ pfConjExp p) := ⟨one_le_pfConjExp hp⟩
  simp only [pfStarNorm_def, map_smul, norm_smul, mul_max_of_nonneg _ _ (norm_nonneg c)]

/-- Submultiplicativity of `pfStarNorm`. -/
theorem pfStarNorm_mul_le (H : Subgroup G) (p : ℝ) (hp : p ∈ Set.Icc (1 : ℝ) 2)
    (a b : CosetL1Algebra G H) :
    pfStarNorm H p hp (a * b) ≤ pfStarNorm H p hp a * pfStarNorm H p hp b := by
  have : Fact (1 ≤ pfExp p) := ⟨one_le_pfExp hp⟩
  have : Fact (1 ≤ pfConjExp p) := ⟨one_le_pfConjExp hp⟩
  simp only [pfStarNorm_def, map_mul]
  exact max_le
    ((norm_mul_le _ _).trans (mul_le_mul (le_max_left _ _) (le_max_left _ _)
      (norm_nonneg _) (le_max_of_le_left (norm_nonneg _))))
    ((norm_mul_le _ _).trans (mul_le_mul (le_max_right _ _) (le_max_right _ _)
      (norm_nonneg _) (le_max_of_le_left (norm_nonneg _))))

/-- `pfStarNorm` is invariant under involution. -/
theorem pfStarNorm_star (H : Subgroup G) (p : ℝ) (hp : p ∈ Set.Icc (1 : ℝ) 2)
    (a : CosetL1Algebra G H) : pfStarNorm H p hp (star a) = pfStarNorm H p hp a := by
  have : Fact (1 ≤ pfExp p) := ⟨one_le_pfExp hp⟩
  have : Fact (1 ≤ pfConjExp p) := ⟨one_le_pfConjExp hp⟩
  have h1 : (pfExp p).HolderConjugate (pfConjExp p) := pfExp_holderConjugate hp
  have h2 : (pfConjExp p).HolderConjugate (pfExp p) := h1.symm
  rw [pfStarNorm_def, pfStarNorm_def,
    norm_lambdaLpQuot_star H (p := pfExp p) (q := pfConjExp p) a,
    norm_lambdaLpQuot_star H (p := pfConjExp p) (q := pfExp p) a, max_comm]

private lemma nontrivial_lpCoset (H : Subgroup G) (r : ℝ≥0∞) [Fact (1 ≤ r)] :
    Nontrivial (LpCoset G H r) := by
  classical
  refine ⟨⟨lp.single r ((1 : G) : G ⧸ H) (1 : ℂ), 0, fun h ↦ ?_⟩⟩
  have h1 := congrArg norm h
  rw [lp.norm_single (zero_lt_one.trans_le Fact.out), norm_one, norm_zero] at h1
  norm_num at h1

/-- `pfStarNorm` of the identity element `1` equals `1`. -/
@[simp] theorem pfStarNorm_one (H : Subgroup G) (p : ℝ) (hp : p ∈ Set.Icc (1 : ℝ) 2) :
    pfStarNorm H p hp 1 = 1 := by
  have : Fact (1 ≤ pfExp p) := ⟨one_le_pfExp hp⟩
  have : Fact (1 ≤ pfConjExp p) := ⟨one_le_pfConjExp hp⟩
  have : Nontrivial (LpCoset G H (pfExp p)) := nontrivial_lpCoset H (pfExp p)
  have : Nontrivial (LpCoset G H (pfConjExp p)) := nontrivial_lpCoset H (pfConjExp p)
  rw [pfStarNorm_def, map_one, map_one]
  change max ‖ContinuousLinearMap.id ℂ (LpCoset G H (pfExp p))‖
    ‖ContinuousLinearMap.id ℂ (LpCoset G H (pfConjExp p))‖ = 1
  simp [ContinuousLinearMap.norm_id]

/-- `pfStarNorm` is bounded above by the quotient $\ell^1$ norm. -/
theorem pfStarNorm_le_norm (H : Subgroup G) (p : ℝ) (hp : p ∈ Set.Icc (1 : ℝ) 2)
    (a : CosetL1Algebra G H) : pfStarNorm H p hp a ≤ ‖a‖ := by
  have : Fact (1 ≤ pfExp p) := ⟨one_le_pfExp hp⟩
  have : Fact (1 ≤ pfConjExp p) := ⟨one_le_pfConjExp hp⟩
  rw [pfStarNorm_def]
  exact max_le (norm_lambdaLpQuot_le H (pfExp p) a) (norm_lambdaLpQuot_le H (pfConjExp p) a)

private lemma norm_lambdaLpQuot_congr {H : Subgroup G} {r₁ r₂ : ℝ≥0∞}
    [h₁ : Fact (1 ≤ r₁)] [h₂ : Fact (1 ≤ r₂)] (h : r₁ = r₂) (a : CosetL1Algebra G H) :
    ‖lambdaLpQuot G H r₁ a‖ = ‖lambdaLpQuot G H r₂ a‖ := by
  subst h; cases Subsingleton.elim h₁ h₂; rfl

/-- At `p = 2`, `pfStarNorm` coincides with the operator norm of `lambdaTwoQuotStar`. -/
theorem pfStarNorm_two_eq (H : Subgroup G) (hp2 : (2 : ℝ) ∈ Set.Icc (1 : ℝ) 2)
    (a : CosetL1Algebra G H) : pfStarNorm H 2 hp2 a = ‖lambdaTwoQuotStar G H a‖ := by
  have : Fact (1 ≤ pfExp 2) := ⟨one_le_pfExp hp2⟩
  have : Fact (1 ≤ pfConjExp 2) := ⟨one_le_pfConjExp hp2⟩
  rw [pfStarNorm_def, lambdaTwoQuotStar_apply, norm_lambdaLpQuot_congr pfExp_two a,
    norm_lambdaLpQuot_congr pfConjExp_two a, max_self]

/-- At `p = 2`, `pfStarNorm` satisfies the C⋆-identity. -/
theorem pfStarNorm_two_star_mul_self (H : Subgroup G) (hp2 : (2 : ℝ) ∈ Set.Icc (1 : ℝ) 2)
    (a : CosetL1Algebra G H) :
    pfStarNorm H 2 hp2 (star a * a) = pfStarNorm H 2 hp2 a * pfStarNorm H 2 hp2 a := by
  rw [pfStarNorm_two_eq, map_mul, map_star, pfStarNorm_two_eq]
  exact ContinuousLinearMap.norm_adjoint_comp_self _

end PFStarNorm

/-! ## Riesz–Thorin Interpolation on Countable Orbits -/

section RieszThorinCoset

variable {G : Type*} [Group G]

omit [Group G] in
private lemma countable_support_ofConv (f : MonoidLpOneAlgebra ℂ G) :
    (Function.support f.ofConv).Countable := by
  let nnf : G → ℝ≥0 := fun g ↦ ‖f.ofConv g‖₊
  have hsum : Summable nnf := NNReal.summable_coe.mp f.summable_norm_ofConv
  have hsupp : Function.support f.ofConv = Function.support nnf := by
    ext g; simp [nnf, Function.mem_support]
  rw [hsupp]
  exact hsum.countable_support_nnreal

private def evalSignedWord {S : Set G} : List (S × Bool) → G
  | [] => 1
  | (x, b) :: xs => (if b then (x : G) else (x : G)⁻¹) * evalSignedWord xs

private lemma evalSignedWord_append {S : Set G} (w₁ w₂ : List (S × Bool)) :
    evalSignedWord (w₁ ++ w₂) = evalSignedWord w₁ * evalSignedWord w₂ := by
  induction w₁ with
  | nil => simp [evalSignedWord]
  | cons hd tl ih => simp only [List.cons_append, evalSignedWord, ih, mul_assoc]

private lemma inv_evalSignedWord {S : Set G} (w : List (S × Bool)) :
    (evalSignedWord w)⁻¹ = evalSignedWord (w.reverse.map fun p ↦ (p.1, !p.2)) := by
  induction w with
  | nil => simp [evalSignedWord]
  | cons hd tl ih =>
      rcases hd with ⟨x, b⟩
      simp only [evalSignedWord, mul_inv_rev, ih, List.reverse_cons, List.map_append,
        List.map_cons, List.map_nil, evalSignedWord_append]
      cases b <;> simp

private lemma countable_subgroup_closure {S : Set G} (hS : S.Countable) :
    (Subgroup.closure S : Set G).Countable := by
  have : Countable S := hS.to_subtype
  have hsub : (Subgroup.closure S : Set G) ⊆ Set.range (evalSignedWord (S := S)) := by
    intro g hg
    induction hg using Subgroup.closure_induction with
    | mem x hx => exact ⟨[(⟨x, hx⟩, true)], by simp [evalSignedWord]⟩
    | one => exact ⟨[], rfl⟩
    | mul _ _ _ _ ih₁ ih₂ =>
        obtain ⟨w₁, rfl⟩ := ih₁; obtain ⟨w₂, rfl⟩ := ih₂
        exact ⟨w₁ ++ w₂, evalSignedWord_append w₁ w₂⟩
    | inv _ _ ih =>
        obtain ⟨w, rfl⟩ := ih
        exact ⟨w.reverse.map fun p ↦ (p.1, !p.2), (inv_evalSignedWord w).symm⟩
  exact (Set.countable_range (evalSignedWord (S := S))).mono hsub

private def extZeroFun {H : Subgroup G} (X₀ : Set (G ⧸ H))
    (g : X₀ → ℂ) (q : G ⧸ H) : ℂ :=
  let _ := Classical.propDecidable (q ∈ X₀)
  if h : q ∈ X₀ then g ⟨q, h⟩ else 0

private lemma memLp_extZero {H : Subgroup G} {X₀ : Set (G ⧸ H)} {r : ℝ≥0∞} [Fact (1 ≤ r)]
    {g : X₀ → ℂ} (hg : Memℓp g r) : Memℓp (extZeroFun X₀ g) r := by
  classical
  rcases eq_or_ne r ∞ with rfl | hr_top
  · rw [memℓp_infty_iff] at hg ⊢
    obtain ⟨C, hC⟩ := hg
    refine ⟨max C 0, ?_⟩
    rintro _ ⟨q, rfl⟩
    by_cases hq : q ∈ X₀
    · simp only [extZeroFun, hq, ↓reduceDIte]
      exact (hC ⟨⟨q, hq⟩, rfl⟩).trans (le_max_left C 0)
    · simp [extZeroFun, hq]
  · have hr0 : 0 < r.toReal := ENNReal.toReal_pos (zero_lt_one.trans_le Fact.out).ne' hr_top
    rw [memℓp_gen_iff hr0] at hg ⊢
    let F : G ⧸ H → ℝ := fun q ↦ ‖extZeroFun X₀ g q‖ ^ r.toReal
    have hzero : ∀ q ∉ Set.range (Subtype.val : X₀ → G ⧸ H), F q = 0 := fun q hq ↦ by
      rw [Subtype.range_coe] at hq; simp [F, extZeroFun, hq, Real.zero_rpow hr0.ne']
    exact (Subtype.coe_injective.summable_iff hzero).mp
      (hg.congr fun x ↦ by simp [F, extZeroFun, x.2])

private lemma norm_extZero_le {H : Subgroup G} {X₀ : Set (G ⧸ H)} {r : ℝ≥0∞} [Fact (1 ≤ r)]
    {g : X₀ → ℂ} (hg : Memℓp g r) :
    ‖(⟨extZeroFun X₀ g, memLp_extZero hg⟩ : LpCoset G H r)‖ ≤
      ‖(⟨g, hg⟩ : lp (fun _ : X₀ ↦ ℂ) r)‖ := by
  classical
  rcases eq_or_ne r ∞ with rfl | hr_top
  · refine lp.norm_le_of_forall_le (norm_nonneg _) fun q ↦ ?_
    by_cases hq : q ∈ X₀
    · change ‖extZeroFun X₀ g q‖ ≤ _
      simp only [extZeroFun, hq, ↓reduceDIte]
      exact lp.norm_apply_le_norm ENNReal.top_ne_zero (⟨g, hg⟩ : lp (fun _ : X₀ ↦ ℂ) ∞) ⟨q, hq⟩
    · change ‖extZeroFun X₀ g q‖ ≤ _
      simp [extZeroFun, hq, norm_nonneg]
  · have hr0 : 0 < r.toReal := ENNReal.toReal_pos (zero_lt_one.trans_le Fact.out).ne' hr_top
    rw [lp.norm_eq_tsum_rpow hr0, lp.norm_eq_tsum_rpow hr0]
    refine Real.rpow_le_rpow (tsum_nonneg fun _ ↦ by positivity) ?_ (one_div_nonneg.mpr hr0.le)
    let F : G ⧸ H → ℝ := fun q ↦ ‖extZeroFun X₀ g q‖ ^ r.toReal
    have hzero : Function.support F ⊆ Set.range (Subtype.val : X₀ → G ⧸ H) := by
      intro q hq
      rw [Subtype.range_coe]
      by_contra hnot
      exact hq (by simp [F, extZeroFun, hnot, Real.zero_rpow hr0.ne'])
    change (∑' q : G ⧸ H, F q) ≤ _
    rw [← Subtype.coe_injective.tsum_eq hzero]
    exact le_of_eq (tsum_congr fun x ↦ by simp [F, extZeroFun, x.2])

private lemma norm_restrict_le {H : Subgroup G} {X₀ : Set (G ⧸ H)} {r : ℝ≥0∞} [Fact (1 ≤ r)]
    (w : LpCoset G H r) :
    ∃ hw : Memℓp (fun x : X₀ ↦ w x.1) r,
      ‖(⟨fun x : X₀ ↦ w x.1, hw⟩ : lp (fun _ : X₀ ↦ ℂ) r)‖ ≤ ‖w‖ := by
  rcases eq_or_ne r ∞ with rfl | hr_top
  · have hw : Memℓp (fun x : X₀ ↦ w x.1) ∞ :=
      memℓp_infty
        ⟨‖w‖, by rintro _ ⟨x, rfl⟩; exact lp.norm_apply_le_norm ENNReal.top_ne_zero w x.1⟩
    exact ⟨hw, lp.norm_le_of_forall_le (norm_nonneg w) fun x ↦
      lp.norm_apply_le_norm ENNReal.top_ne_zero w x.1⟩
  · have hr0 : 0 < r.toReal := ENNReal.toReal_pos (zero_lt_one.trans_le Fact.out).ne' hr_top
    have hsum_full : Summable fun q : G ⧸ H ↦ ‖w q‖ ^ r.toReal :=
      (memℓp_gen_iff hr0).mp (lp.memℓp w)
    have hw : Memℓp (fun x : X₀ ↦ w x.1) r :=
      (memℓp_gen_iff hr0).mpr (hsum_full.comp_injective Subtype.coe_injective)
    refine ⟨hw, ?_⟩
    rw [lp.norm_eq_tsum_rpow hr0, lp.norm_eq_tsum_rpow hr0]
    refine Real.rpow_le_rpow (tsum_nonneg fun _ ↦ by positivity) ?_ (one_div_nonneg.mpr hr0.le)
    have hsplit := hsum_full.tsum_subtype_add_tsum_subtype_compl X₀
    exact le_trans (le_add_of_nonneg_right (tsum_nonneg fun _ ↦ by positivity)) hsplit.le

private lemma norm_eq_restrict_of_support_subset {H : Subgroup G} {X₀ : Set (G ⧸ H)}
    {r : ℝ≥0∞} [Fact (1 ≤ r)] (w : LpCoset G H r) (hsupp : ∀ q ∉ X₀, w q = 0) :
    ∃ hw : Memℓp (fun x : X₀ ↦ w x.1) r,
      ‖w‖ = ‖(⟨fun x : X₀ ↦ w x.1, hw⟩ : lp (fun _ : X₀ ↦ ℂ) r)‖ := by
  obtain ⟨hw, hle⟩ := norm_restrict_le w
  refine ⟨hw, le_antisymm ?_ hle⟩
  classical
  have heq : w = ⟨extZeroFun X₀ fun x ↦ w x.1, memLp_extZero hw⟩ := by
    ext q
    by_cases hq : q ∈ X₀
    · simp [extZeroFun, hq]
    · simp [extZeroFun, hq, hsupp q hq]
  exact (congrArg norm heq).trans_le (norm_extZero_le hw)

private lemma simpleFunc_sum_apply {α ι : Type*} [MeasurableSpace α] (t : Finset ι)
    (F : ι → SimpleFunc α ℂ) (x : α) : (∑ i ∈ t, F i) x = ∑ i ∈ t, F i x := by
  classical
  induction t using Finset.induction with
  | empty => rfl
  | insert a s ha ih => simp [Finset.sum_insert ha, ih]

private lemma norm_lambdaLpHom_finset_le_interp (H : Subgroup G) {p₀ p₁ p : ℝ≥0∞}
    [Fact (1 ≤ p₀)] [Fact (1 ≤ p₁)] [Fact (1 ≤ p)]
    {θ : ℝ} (hθ : θ ∈ Set.Ioo (0 : ℝ) 1)
    (hp : p⁻¹ = ENNReal.ofReal (1 - θ) * p₀⁻¹ + ENNReal.ofReal θ * p₁⁻¹)
    (hp_ne_top : p ≠ ∞) (f : MonoidLpOneAlgebra ℂ G)
    (hM₀ : lambdaLpHom G H p₀ f ≠ 0) (hM₁ : lambdaLpHom G H p₁ f ≠ 0)
    [DecidableEq (G ⧸ H)] (s : Finset (G ⧸ H)) (u : LpCoset G H p) :
    ‖lambdaLpHom G H p f (∑ q ∈ s, lp.single p q (u q))‖ ≤
      ‖lambdaLpHom G H p₀ f‖ ^ (1 - θ) * ‖lambdaLpHom G H p₁ f‖ ^ θ *
        ‖∑ q ∈ s, lp.single p q (u q)‖ := by
  classical
  let Sf : Set G := Function.support f.ofConv
  let K : Subgroup G := Subgroup.closure Sf
  let X₀ : Set (G ⧸ H) := {q : G ⧸ H | ∃ k : K, ∃ q₀ ∈ s, q = (k : G) • q₀}
  have hK_cnt : (K : Set G).Countable := countable_subgroup_closure (countable_support_ofConv f)
  have : Countable K := hK_cnt.to_subtype
  have hX₀_cnt : X₀.Countable := by
    have hU : (⋃ k : K, ((k : G) • ·) '' (s : Set (G ⧸ H))).Countable :=
      Set.countable_iUnion fun k ↦ (s.countable_toSet).image _
    refine hU.mono fun q ⟨k, q₀, hq₀, hq⟩ ↦ ?_
    exact Set.mem_iUnion.mpr ⟨k, q₀, hq₀, hq.symm⟩
  have : Countable X₀ := hX₀_cnt.to_subtype
  have hs_sub : ∀ q ∈ s, q ∈ X₀ := fun q hq ↦ ⟨1, q, hq, by simp⟩
  have hX₀_inv : ∀ y ∈ Sf, ∀ q ∈ X₀, y • q ∈ X₀ ∧ y⁻¹ • q ∈ X₀ := by
    rintro y hy _ ⟨k, q₀, hq₀, rfl⟩
    have hyK : y ∈ K := Subgroup.subset_closure hy
    exact ⟨⟨⟨y * k, K.mul_mem hyK k.2⟩, q₀, hq₀, by simp [mul_smul]⟩,
      ⟨⟨y⁻¹ * k, K.mul_mem (K.inv_mem hyK) k.2⟩, q₀, hq₀, by simp [mul_smul]⟩⟩
  let _ : MeasurableSpace X₀ := ⊤
  have : MeasurableSingletonClass X₀ := ⟨fun _ ↦ trivial⟩
  let convOn : SimpleFunc X₀ ℂ → X₀ → ℂ := fun φ x ↦
    ∑' y : G, f.ofConv y * extZeroFun X₀ (⇑φ) (y⁻¹ • x.1)
  have hconv_sum : ∀ φ : SimpleFunc X₀ ℂ, ∀ x : X₀,
      Summable fun y : G ↦ f.ofConv y * extZeroFun X₀ (⇑φ) (y⁻¹ • x.1) := by
    intro φ x
    obtain ⟨C, hC⟩ := φ.exists_forall_norm_le
    refine (f.summable_norm_ofConv.mul_right C).of_norm_bounded fun y ↦ ?_
    rw [norm_mul]
    refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
    by_cases h : y⁻¹ • x.1 ∈ X₀
    · simp only [extZeroFun, h, ↓reduceDIte]; exact hC _
    · simp [extZeroFun, h, (norm_nonneg _).trans (hC x)]
  have hmeas_disc : ∀ g : X₀ → ℂ, AEStronglyMeasurable g (Measure.count : Measure X₀) := fun g ↦
    (show Measurable g from fun _ _ ↦ trivial).stronglyMeasurable.aestronglyMeasurable
  let T : SimpleFunc X₀ ℂ →ₗ[ℂ] (X₀ →ₘ[Measure.count] ℂ) :=
    { toFun := fun φ ↦ AEEqFun.mk (convOn φ) (hmeas_disc (convOn φ))
      map_add' := fun φ ψ ↦ by
        rw [AEEqFun.mk_add_mk]
        refine AEEqFun.mk_eq_mk.mpr (Filter.Eventually.of_forall fun x ↦ ?_)
        simp only [convOn, Pi.add_apply, FunLike.coe_add]
        have hsplit : (fun y : G ↦ f.ofConv y * extZeroFun X₀ (⇑φ + ⇑ψ) (y⁻¹ • x.1)) =
            (fun y : G ↦ f.ofConv y * extZeroFun X₀ (⇑φ) (y⁻¹ • x.1) +
              f.ofConv y * extZeroFun X₀ (⇑ψ) (y⁻¹ • x.1)) := by
          ext y; by_cases h : y⁻¹ • x.1 ∈ X₀ <;> simp [extZeroFun, h, mul_add]
        rw [hsplit, (hconv_sum φ x).tsum_add (hconv_sum ψ x)]
      map_smul' := fun c φ ↦ by
        rw [RingHom.id_apply, AEEqFun.smul_mk]
        refine AEEqFun.mk_eq_mk.mpr (Filter.Eventually.of_forall fun x ↦ ?_)
        simp only [convOn, Pi.smul_apply, FunLike.coe_smul, smul_eq_mul]
        have hsplit : (fun y : G ↦ f.ofConv y * extZeroFun X₀ (c • ⇑φ) (y⁻¹ • x.1)) =
            (fun y : G ↦ c * (f.ofConv y * extZeroFun X₀ (⇑φ) (y⁻¹ • x.1))) := by
          ext y; by_cases h : y⁻¹ • x.1 ∈ X₀ <;> simp [extZeroFun, h]; ring
        rw [hsplit, tsum_mul_left] }
  have hbound : ∀ (r : ℝ≥0∞) [Fact (1 ≤ r)], lambdaLpHom G H r f ≠ 0 →
      ∀ φ : SimpleFunc X₀ ℂ,
        eLpNorm (T φ) r Measure.count ≤ ‖lambdaLpHom G H r f‖₊ * eLpNorm φ r Measure.count := by
    intro r _ hMr_ne φ
    have hMr : (‖lambdaLpHom G H r f‖₊ : ℝ≥0∞) ≠ 0 := by simpa [nnNorm_eq_zero] using hMr_ne
    have hae : (T φ : X₀ → ℂ) =ᵐ[Measure.count] convOn φ := by
      change (AEEqFun.mk (convOn φ) (hmeas_disc (convOn φ)) : X₀ → ℂ) =ᵐ[Measure.count] convOn φ
      exact AEEqFun.coeFn_mk _ _
    rw [eLpNorm_congr_ae hae]
    rcases eq_or_ne (eLpNorm φ r Measure.count) ∞ with htop | hfin
    · rw [htop, ENNReal.mul_top hMr]; exact le_top
    · have hr0 : r ≠ 0 := (zero_lt_one.trans_le Fact.out).ne'
      have hmem : Memℓp (⇑φ) r := (memℓp_iff_eLpNorm_count_lt_top hr0).mpr hfin.lt_top
      let w : LpCoset G H r := ⟨extZeroFun X₀ (⇑φ), memLp_extZero hmem⟩
      have hconv_eq : convOn φ = fun x : X₀ ↦ (lambdaLpHom G H r f w) x.1 := by
        ext x; rw [lambdaLpHom_apply_apply]
      rw [hconv_eq]
      obtain ⟨hmem_res, hres_le⟩ := norm_restrict_le (lambdaLpHom G H r f w)
      let res : lp (fun _ : X₀ ↦ ℂ) r := ⟨fun x : X₀ ↦ (lambdaLpHom G H r f w) x.1, hmem_res⟩
      rw [lp.eLpNorm_count res, lp.eLpNorm_count (⟨⇑φ, hmem⟩ : lp (fun _ : X₀ ↦ ℂ) r)]
      have h3 : ‖res‖ ≤ ‖lambdaLpHom G H r f‖ * ‖(⟨⇑φ, hmem⟩ : lp (fun _ : X₀ ↦ ℂ) r)‖ :=
        calc ‖res‖ ≤ ‖lambdaLpHom G H r f w‖ := hres_le
          _ ≤ ‖lambdaLpHom G H r f‖ * ‖w‖ := ContinuousLinearMap.le_opNorm _ w
          _ ≤ ‖lambdaLpHom G H r f‖ * ‖(⟨⇑φ, hmem⟩ : lp (fun _ : X₀ ↦ ℂ) r)‖ :=
              mul_le_mul_of_nonneg_left (norm_extZero_le hmem) (norm_nonneg _)
      have h3e : (‖res‖₊ : ℝ≥0∞) ≤
          ‖lambdaLpHom G H r f‖₊ * (‖(⟨⇑φ, hmem⟩ : lp (fun _ : X₀ ↦ ℂ) r)‖₊ : ℝ≥0∞) := by
        exact_mod_cast h3
      simpa only [eNorm_eq_nnNorm] using h3e
  let us : LpCoset G H p := ∑ q ∈ s, lp.single p q (u q)
  let φs : SimpleFunc X₀ ℂ :=
    ∑ q ∈ s.attach, (SimpleFunc.const X₀ (u q.1)).restrict {(⟨q.1, hs_sub q.1 q.2⟩ : X₀)}
  have hφs_apply : ∀ x : X₀, φs x = us x.1 := fun x ↦ by
    simp only [φs, us, simpleFunc_sum_apply, lp.coeFn_sum, Finset.sum_apply, lp.coeFn_single]
    rw [← Finset.sum_attach s fun q ↦ Pi.single q (u q) x.1]
    refine Finset.sum_congr rfl fun q _ ↦ ?_
    rw [SimpleFunc.restrict_apply _ (MeasurableSet.singleton _), SimpleFunc.coe_const]
    by_cases hxq : x = ⟨q.1, hs_sub q.1 q.2⟩
    · have hxq' : x.1 = q.1 := congrArg Subtype.val hxq
      simp [Set.indicator_of_mem (Set.mem_singleton_iff.mpr hxq), hxq']
    · have hxq' : x.1 ≠ q.1 := fun h ↦ hxq (Subtype.ext h)
      simp [Set.indicator_of_notMem (Set.mem_singleton_iff.not.mpr hxq),
        Pi.single_eq_of_ne (M := fun _ ↦ ℂ) hxq']
  have hinterp := TauCeti.eLpNorm_le_rpow_mul_rpow_mul_eLpNorm_of_ne_top (T := T)
    (Fact.out : 1 ≤ p₀) (Fact.out : 1 ≤ p₁) hθ hp hp hp_ne_top
    (hbound p₀ hM₀) (hbound p₁ hM₁) φs
  have hus_supp : ∀ q ∉ X₀, us q = 0 := fun q hq ↦ by
    simp only [us, lp.coeFn_sum, Finset.sum_apply, lp.coeFn_single]
    exact Finset.sum_eq_zero fun q₀ hq₀ ↦
      Pi.single_eq_of_ne (M := fun _ ↦ ℂ) (fun h : q = q₀ ↦ hq (h ▸ hs_sub q₀ hq₀)) (u q₀)
  have hTus_supp : ∀ q ∉ X₀, (lambdaLpHom G H p f us) q = 0 := fun q hq ↦ by
    rw [lambdaLpHom_apply_apply]
    have hzero : ∀ y : G, f.ofConv y * us (y⁻¹ • q) = 0 := fun y ↦ by
      by_cases hy : f.ofConv y = 0
      · simp [hy]
      · have hyinv : y⁻¹ • q ∉ X₀ := fun hmem ↦ by
          have hback := (hX₀_inv y hy (y⁻¹ • q) hmem).1
          simp only [smul_inv_smul] at hback
          exact hq hback
        rw [hus_supp _ hyinv, mul_zero]
    simp_rw [hzero, tsum_zero]
  have hLHS : eLpNorm (T φs) p Measure.count = ‖lambdaLpHom G H p f us‖ₑ := by
    have hae : (T φs : X₀ → ℂ) =ᵐ[Measure.count] convOn φs := by
      change (AEEqFun.mk (convOn φs) (hmeas_disc (convOn φs)) : X₀ → ℂ) =ᵐ[Measure.count]
        convOn φs
      exact AEEqFun.coeFn_mk _ _
    rw [eLpNorm_congr_ae hae]
    have hconv_us : convOn φs = fun x : X₀ ↦ (lambdaLpHom G H p f us) x.1 := by
      ext x; rw [lambdaLpHom_apply_apply]
      refine tsum_congr fun y ↦ congrArg (f.ofConv y * ·) ?_
      by_cases hmem : y⁻¹ • x.1 ∈ X₀
      · simp only [extZeroFun, hmem, ↓reduceDIte]
        exact hφs_apply ⟨y⁻¹ • x.1, hmem⟩
      · simp [extZeroFun, hmem, (hus_supp _ hmem).symm]
    rw [hconv_us]
    obtain ⟨hw, heq⟩ := norm_eq_restrict_of_support_subset (lambdaLpHom G H p f us) hTus_supp
    rw [lp.eLpNorm_count (⟨fun x : X₀ ↦ (lambdaLpHom G H p f us) x.1, hw⟩ :
      lp (fun _ : X₀ ↦ ℂ) p), ← ofReal_norm, ← ofReal_norm, heq]
  have hRHS : eLpNorm (⇑φs) p Measure.count = ‖us‖ₑ := by
    rw [show (⇑φs : X₀ → ℂ) = fun x : X₀ ↦ us x.1 from funext hφs_apply]
    obtain ⟨hw, heq⟩ := norm_eq_restrict_of_support_subset us hus_supp
    rw [lp.eLpNorm_count (⟨fun x : X₀ ↦ us x.1, hw⟩ : lp (fun _ : X₀ ↦ ℂ) p),
      ← ofReal_norm, ← ofReal_norm, heq]
  rw [hLHS, hRHS] at hinterp
  have hnn : ‖lambdaLpHom G H p f us‖₊ ≤
      ‖lambdaLpHom G H p₀ f‖₊ ^ (1 - θ) * ‖lambdaLpHom G H p₁ f‖₊ ^ θ * ‖us‖₊ := by
    simpa only [eNorm_eq_nnNorm, ← ENNReal.coe_mul, ENNReal.coe_le_coe] using hinterp
  exact_mod_cast hnn

/-- Riesz–Thorin complex interpolation for `lambdaLpHom` on $\ell^p(G/H)$ without assuming
countability of $G$. -/
theorem norm_lambdaLpHom_le_interp (H : Subgroup G) {p₀ p₁ p : ℝ≥0∞}
    [Fact (1 ≤ p₀)] [Fact (1 ≤ p₁)] [Fact (1 ≤ p)]
    {θ : ℝ} (hθ : θ ∈ Set.Ioo (0 : ℝ) 1)
    (hp : p⁻¹ = ENNReal.ofReal (1 - θ) * p₀⁻¹ + ENNReal.ofReal θ * p₁⁻¹)
    (hp_ne_top : p ≠ ∞) (f : MonoidLpOneAlgebra ℂ G) :
    ‖lambdaLpHom G H p f‖ ≤ ‖lambdaLpHom G H p₀ f‖ ^ (1 - θ) * ‖lambdaLpHom G H p₁ f‖ ^ θ := by
  classical
  by_cases hM₀ : lambdaLpHom G H p₀ f = 0
  · have hp0 : lambdaLpHom G H p f = 0 :=
      (lambdaLpHom_eq_zero_iff_mem_cosetKernelSubmodule H p f).mpr
        ((lambdaLpHom_eq_zero_iff_mem_cosetKernelSubmodule H p₀ f).mp hM₀)
    rw [hM₀, hp0, norm_zero, norm_zero, Real.zero_rpow (sub_pos.mpr hθ.2).ne', zero_mul]
  by_cases hM₁ : lambdaLpHom G H p₁ f = 0
  · have hp0 : lambdaLpHom G H p f = 0 :=
      (lambdaLpHom_eq_zero_iff_mem_cosetKernelSubmodule H p f).mpr
        ((lambdaLpHom_eq_zero_iff_mem_cosetKernelSubmodule H p₁ f).mp hM₁)
    rw [hM₁, hp0, norm_zero, norm_zero, Real.zero_rpow hθ.1.ne', mul_zero]
  set M : ℝ := ‖lambdaLpHom G H p₀ f‖ ^ (1 - θ) * ‖lambdaLpHom G H p₁ f‖ ^ θ
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun u ↦ ?_
  have hsum := lp.hasSum_single hp_ne_top u
  refine le_of_tendsto_of_tendsto'
    (((lambdaLpHom G H p f).continuous.norm.continuousAt.tendsto).comp hsum)
    (((continuous_const.mul continuous_norm).continuousAt.tendsto).comp hsum) fun s ↦ ?_
  exact norm_lambdaLpHom_finset_le_interp H hθ hp hp_ne_top f hM₀ hM₁ s u

private lemma rpow_mul_rpow_le_max {A B θ : ℝ} (hA : 0 ≤ A) (hB : 0 ≤ B)
    (hθ : θ ∈ Set.Ioo (0 : ℝ) 1) : A ^ (1 - θ) * B ^ θ ≤ max A B := by
  have hM : 0 ≤ max A B := le_max_of_le_left hA
  calc A ^ (1 - θ) * B ^ θ
      ≤ (max A B) ^ (1 - θ) * (max A B) ^ θ :=
        mul_le_mul (Real.rpow_le_rpow hA (le_max_left A B) (sub_nonneg.mpr hθ.2.le))
          (Real.rpow_le_rpow hB (le_max_right A B) hθ.1.le)
          (Real.rpow_nonneg hB _) (Real.rpow_nonneg hM _)
    _ = max A B := by
        rcases eq_or_lt_of_le hM with h0 | hpos
        · rw [← h0, Real.zero_rpow (sub_pos.mpr hθ.2).ne', Real.zero_rpow hθ.1.ne', zero_mul]
        · rw [← Real.rpow_add hpos, sub_add_cancel, Real.rpow_one]

/-- The $PF^*_p$-norm is antitone in $p \in [1, 2]$. -/
theorem pfStarNorm_antitone (H : Subgroup G) {p₁ p₂ : ℝ} (hp₁ : p₁ ∈ Set.Icc (1 : ℝ) 2)
    (hp₂ : p₂ ∈ Set.Icc (1 : ℝ) 2) (h₁₂ : p₁ ≤ p₂) (a : CosetL1Algebra G H) :
    pfStarNorm H p₂ hp₂ a ≤ pfStarNorm H p₁ hp₁ a := by
  rcases h₁₂.eq_or_lt with rfl | hlt
  · exact le_rfl
  obtain ⟨f, rfl⟩ := cosetMap_surjective H a
  have : Fact (1 ≤ pfExp p₁) := ⟨one_le_pfExp hp₁⟩
  have : Fact (1 ≤ pfConjExp p₁) := ⟨one_le_pfConjExp hp₁⟩
  have : Fact (1 ≤ pfExp p₂) := ⟨one_le_pfExp hp₂⟩
  have : Fact (1 ≤ pfConjExp p₂) := ⟨one_le_pfConjExp hp₂⟩
  rw [pfStarNorm_def, pfStarNorm_def]
  simp only [lambdaLpQuot_cosetMap]
  have hp₁_lt_two : pfExp p₁ < 2 := by
    rw [← pfExp_two]; exact pfExp_lt_pfExp_of_lt hp₁.1 (hlt.trans_le hp₂.2)
  have htwo_lt_q₁ : 2 < pfConjExp p₁ := by
    rw [← pfConjExp_two]
    exact pfConjExp_lt_pfConjExp_of_lt hp₁ (by norm_num) (hlt.trans_le hp₂.2)
  have hp₁_ne0 : pfExp p₁ ≠ 0 := (zero_lt_one.trans_le (one_le_pfExp hp₁)).ne'
  have hp₂_Ioo : pfExp p₂ ∈ Set.Ioo (pfExp p₁) (pfConjExp p₁) :=
    ⟨pfExp_lt_pfExp_of_lt hp₁.1 hlt, (pfExp_le_two hp₂).trans_lt htwo_lt_q₁⟩
  have hq₂_Ioo : pfConjExp p₂ ∈ Set.Ioo (pfExp p₁) (pfConjExp p₁) :=
    ⟨hp₁_lt_two.trans_le (two_le_pfConjExp hp₂), pfConjExp_lt_pfConjExp_of_lt hp₁ hp₂ hlt⟩
  obtain ⟨θ₁, hθ₁, hinv₁⟩ := TauCeti.exists_inv_eq_of_mem_Ioo hp₁_ne0 hp₂_Ioo
  obtain ⟨θ₂, hθ₂, hinv₂⟩ := TauCeti.exists_inv_eq_of_mem_Ioo hp₁_ne0 hq₂_Ioo
  exact max_le
    ((norm_lambdaLpHom_le_interp H hθ₁ hinv₁ (pfExp_ne_top p₂) f).trans
      (rpow_mul_rpow_le_max (norm_nonneg _) (norm_nonneg _) hθ₁))
    ((norm_lambdaLpHom_le_interp H hθ₂ hinv₂ hq₂_Ioo.2.ne_top f).trans
      (rpow_mul_rpow_le_max (norm_nonneg _) (norm_nonneg _) hθ₂))

/-- Complex interpolation inequality for `pfStarNorm` across $1 \le p_1 < p_2 < p_3 \le 2$. -/
theorem pfStarNorm_interp (H : Subgroup G) {p₁ p₂ p₃ : ℝ}
    (hp₁ : p₁ ∈ Set.Icc (1 : ℝ) 2) (hp₂ : p₂ ∈ Set.Icc (1 : ℝ) 2)
    (hp₃ : p₃ ∈ Set.Icc (1 : ℝ) 2) (h₁₂ : p₁ < p₂) (h₂₃ : p₂ < p₃) :
    ∃ θ ∈ Set.Ioo (0 : ℝ) 1, ∀ a : CosetL1Algebra G H,
      pfStarNorm H p₂ hp₂ a ≤
        pfStarNorm H p₁ hp₁ a ^ (1 - θ) * pfStarNorm H p₃ hp₃ a ^ θ := by
  have hp₁_ne0 : pfExp p₁ ≠ 0 := (zero_lt_one.trans_le (one_le_pfExp hp₁)).ne'
  have hp₂_Ioo : pfExp p₂ ∈ Set.Ioo (pfExp p₁) (pfExp p₃) :=
    ⟨pfExp_lt_pfExp_of_lt hp₁.1 h₁₂, pfExp_lt_pfExp_of_lt hp₂.1 h₂₃⟩
  obtain ⟨θ, hθ, hinv_p⟩ := TauCeti.exists_inv_eq_of_mem_Ioo hp₁_ne0 hp₂_Ioo
  have hinv_q := TauCeti.inv_conjExponent_eq_of_inv_eq (one_le_pfExp hp₁) (one_le_pfExp hp₃)
    (Set.Ioo_subset_Icc_self hθ) hinv_p
  change (pfConjExp p₂)⁻¹ =
      ENNReal.ofReal (1 - θ) * (pfConjExp p₁)⁻¹ + ENNReal.ofReal θ * (pfConjExp p₃)⁻¹ at hinv_q
  have hq₂_ne_top := pfConjExp_ne_top_of_one_lt hp₂ (hp₁.1.trans_lt h₁₂)
  refine ⟨θ, hθ, fun a ↦ ?_⟩
  obtain ⟨f, rfl⟩ := cosetMap_surjective H a
  have : Fact (1 ≤ pfExp p₁) := ⟨one_le_pfExp hp₁⟩
  have : Fact (1 ≤ pfConjExp p₁) := ⟨one_le_pfConjExp hp₁⟩
  have : Fact (1 ≤ pfExp p₂) := ⟨one_le_pfExp hp₂⟩
  have : Fact (1 ≤ pfConjExp p₂) := ⟨one_le_pfConjExp hp₂⟩
  have : Fact (1 ≤ pfExp p₃) := ⟨one_le_pfExp hp₃⟩
  have : Fact (1 ≤ pfConjExp p₃) := ⟨one_le_pfConjExp hp₃⟩
  rw [pfStarNorm_def, pfStarNorm_def, pfStarNorm_def]
  simp only [lambdaLpQuot_cosetMap]
  have h1θ : 0 ≤ 1 - θ := sub_nonneg.mpr hθ.2.le
  refine max_le ?_ ?_
  · exact (norm_lambdaLpHom_le_interp H hθ hinv_p (pfExp_ne_top p₂) f).trans
      (mul_le_mul (Real.rpow_le_rpow (norm_nonneg _) (le_max_left _ _) h1θ)
        (Real.rpow_le_rpow (norm_nonneg _) (le_max_left _ _) hθ.1.le)
        (Real.rpow_nonneg (norm_nonneg _) _)
        (Real.rpow_nonneg (le_max_of_le_left (norm_nonneg _)) _))
  · exact (norm_lambdaLpHom_le_interp H hθ hinv_q hq₂_ne_top f).trans
      (mul_le_mul (Real.rpow_le_rpow (norm_nonneg _) (le_max_right _ _) h1θ)
        (Real.rpow_le_rpow (norm_nonneg _) (le_max_right _ _) hθ.1.le)
        (Real.rpow_nonneg (norm_nonneg _) _)
        (Real.rpow_nonneg (le_max_of_le_left (norm_nonneg _)) _))

end RieszThorinCoset

/-! ## Construction of `PseudoFunctionAlgebra` (`PF^*_p(G:H)`) -/

section PseudoFunctionAlgebraDef

/-- Type wrapper for `CosetL1Algebra G H` equipped with the $PF^*_p$-norm prior to Hausdorff
completion. -/
@[ext]
structure PrePseudoFunctionAlgebra (G : Type*) [Group G] (H : Subgroup G) (p : ℝ)
    (hp : p ∈ Set.Icc (1 : ℝ) 2) where
  /-- Wrap an element of `CosetL1Algebra G H`. -/
  ofCosetL1 ::
  /-- Underlying element of `CosetL1Algebra G H`. -/
  toCosetL1 : CosetL1Algebra G H

namespace PrePseudoFunctionAlgebra

variable {G : Type*} [Group G] {H : Subgroup G} {p : ℝ} {hp : p ∈ Set.Icc (1 : ℝ) 2}

/-- Additive commutative group structure on `PrePseudoFunctionAlgebra`. -/
instance instAddCommGroup : AddCommGroup (PrePseudoFunctionAlgebra G H p hp) :=
  (Equiv.mk toCosetL1 ofCosetL1 (fun _ ↦ rfl) (fun _ ↦ rfl)).addCommGroup

/-- Complex module structure on `PrePseudoFunctionAlgebra`. -/
instance instModule : Module ℂ (PrePseudoFunctionAlgebra G H p hp) :=
  (AddEquiv.mk (Equiv.mk toCosetL1 ofCosetL1 (fun _ ↦ rfl) (fun _ ↦ rfl))
    (fun _ _ ↦ rfl)).module ℂ

/-- Ring structure on `PrePseudoFunctionAlgebra`. -/
instance instRing : Ring (PrePseudoFunctionAlgebra G H p hp) :=
  { instAddCommGroup with
    one := ⟨1⟩
    mul := fun x y ↦ ⟨x.toCosetL1 * y.toCosetL1⟩
    mul_assoc := fun ⟨_⟩ ⟨_⟩ ⟨_⟩ ↦ congrArg ofCosetL1 (mul_assoc _ _ _)
    one_mul := fun ⟨_⟩ ↦ congrArg ofCosetL1 (one_mul _)
    mul_one := fun ⟨_⟩ ↦ congrArg ofCosetL1 (mul_one _)
    left_distrib := fun ⟨_⟩ ⟨_⟩ ⟨_⟩ ↦ congrArg ofCosetL1 (mul_add _ _ _)
    right_distrib := fun ⟨_⟩ ⟨_⟩ ⟨_⟩ ↦ congrArg ofCosetL1 (add_mul _ _ _)
    zero_mul := fun ⟨_⟩ ↦ congrArg ofCosetL1 (zero_mul _)
    mul_zero := fun ⟨_⟩ ↦ congrArg ofCosetL1 (mul_zero _) }

/-- Complex algebra structure on `PrePseudoFunctionAlgebra`. -/
instance instAlgebra : Algebra ℂ (PrePseudoFunctionAlgebra G H p hp) :=
  Algebra.ofModule (fun _ ⟨_⟩ ⟨_⟩ ↦ congrArg ofCosetL1 (smul_mul_assoc _ _ _))
    (fun _ ⟨_⟩ ⟨_⟩ ↦ congrArg ofCosetL1 (mul_smul_comm _ _ _))

/-- Star-ring structure on `PrePseudoFunctionAlgebra`. -/
instance instStarRing : StarRing (PrePseudoFunctionAlgebra G H p hp) where
  star x := ⟨star x.toCosetL1⟩
  star_involutive _ := congrArg ofCosetL1 (star_star _)
  star_mul _ _ := congrArg ofCosetL1 (star_mul _ _)
  star_add _ _ := congrArg ofCosetL1 (star_add _ _)

/-- Conjugate-linear involution on `PrePseudoFunctionAlgebra`. -/
instance instStarModule : StarModule ℂ (PrePseudoFunctionAlgebra G H p hp) where
  star_smul c x := congrArg ofCosetL1 (star_smul c x.toCosetL1)

private theorem toCosetL1_zero : (0 : PrePseudoFunctionAlgebra G H p hp).toCosetL1 = 0 := rfl
private theorem toCosetL1_mul (x y : PrePseudoFunctionAlgebra G H p hp) :
    (x * y).toCosetL1 = x.toCosetL1 * y.toCosetL1 := rfl
private theorem toCosetL1_star (x : PrePseudoFunctionAlgebra G H p hp) :
    (star x).toCosetL1 = star x.toCosetL1 := rfl

/-- The $PF^*_p$-norm on `PrePseudoFunctionAlgebra`. -/
instance instNorm : Norm (PrePseudoFunctionAlgebra G H p hp) :=
  ⟨fun x ↦ pfStarNorm H p hp x.toCosetL1⟩

/-- Definitional equality for the norm on `PrePseudoFunctionAlgebra`. -/
theorem norm_def (x : PrePseudoFunctionAlgebra G H p hp) :
    ‖x‖ = pfStarNorm H p hp x.toCosetL1 := rfl

/-- Normed additive commutative group structure on `PrePseudoFunctionAlgebra`. -/
instance instNormedAddCommGroup : NormedAddCommGroup (PrePseudoFunctionAlgebra G H p hp) :=
  NormedAddCommGroup.ofCore
    { norm_nonneg := fun x ↦ pfStarNorm_nonneg H p hp x.toCosetL1
      norm_smul := fun c x ↦ pfStarNorm_smul H p hp c x.toCosetL1
      norm_triangle := fun x y ↦ pfStarNorm_add_le H p hp x.toCosetL1 y.toCosetL1
      norm_eq_zero_iff := fun x ↦ by
        rw [norm_def, pfStarNorm_eq_zero_iff, PrePseudoFunctionAlgebra.ext_iff, toCosetL1_zero] }

/-- Normed ring structure on `PrePseudoFunctionAlgebra`. -/
instance instNormedRing : NormedRing (PrePseudoFunctionAlgebra G H p hp) :=
  { instNormedAddCommGroup, instRing with
    dist_eq := dist_eq_norm_neg_add
    norm_mul_le := fun x y ↦ pfStarNorm_mul_le H p hp x.toCosetL1 y.toCosetL1 }

/-- Unit norm class on `PrePseudoFunctionAlgebra`. -/
instance instNormOneClass : NormOneClass (PrePseudoFunctionAlgebra G H p hp) where
  norm_one := pfStarNorm_one H p hp

/-- Normed complex algebra structure on `PrePseudoFunctionAlgebra`. -/
instance instNormedAlgebra : NormedAlgebra ℂ (PrePseudoFunctionAlgebra G H p hp) where
  __ : Algebra ℂ (PrePseudoFunctionAlgebra G H p hp) := inferInstance
  norm_smul_le c x := (pfStarNorm_smul H p hp c x.toCosetL1).le

/-- Isometric star group structure on `PrePseudoFunctionAlgebra`. -/
instance instNormedStarGroup : NormedStarGroup (PrePseudoFunctionAlgebra G H p hp) where
  norm_star_le x := (pfStarNorm_star H p hp x.toCosetL1).le

/-- Canonical $*$-algebra equivalence
`CosetL1Algebra G H ≃⋆ₐ[ℂ] PrePseudoFunctionAlgebra G H p hp`. -/
def ofCosetL1StarEquiv : CosetL1Algebra G H ≃⋆ₐ[ℂ] PrePseudoFunctionAlgebra G H p hp where
  toFun := ofCosetL1; invFun := toCosetL1
  left_inv _ := rfl; right_inv _ := rfl
  map_mul' _ _ := rfl; map_add' _ _ := rfl; map_smul' _ _ := rfl; map_star' _ := rfl

end PrePseudoFunctionAlgebra

/-- The pseudo-function Banach $*$-algebra $PF^*_p(G:H)$ for $1 \le p \le 2$, defined as the
Hausdorff uniform completion of $\ell^1(G:H)$ in the $PF^*_p$-norm. -/
def PseudoFunctionAlgebra (G : Type*) [Group G] (H : Subgroup G) (p : ℝ)
    (hp : p ∈ Set.Icc (1 : ℝ) 2) : Type _ :=
  UniformSpace.Completion (PrePseudoFunctionAlgebra G H p hp)

namespace PseudoFunctionAlgebra

variable {G : Type*} [Group G] {H : Subgroup G} {p : ℝ} {hp : p ∈ Set.Icc (1 : ℝ) 2}

/-- Normed ring structure on `PseudoFunctionAlgebra`. -/
instance instNormedRing : NormedRing (PseudoFunctionAlgebra G H p hp) :=
  inferInstanceAs (NormedRing (UniformSpace.Completion (PrePseudoFunctionAlgebra G H p hp)))

/-- Unit norm class on `PseudoFunctionAlgebra`. -/
instance instNormOneClass : NormOneClass (PseudoFunctionAlgebra G H p hp) :=
  inferInstanceAs (NormOneClass (UniformSpace.Completion (PrePseudoFunctionAlgebra G H p hp)))

/-- Completeness of `PseudoFunctionAlgebra`. -/
instance instCompleteSpace : CompleteSpace (PseudoFunctionAlgebra G H p hp) :=
  inferInstanceAs (CompleteSpace (UniformSpace.Completion (PrePseudoFunctionAlgebra G H p hp)))

/-- Complex algebra structure on `PseudoFunctionAlgebra`. -/
instance instAlgebra : Algebra ℂ (PseudoFunctionAlgebra G H p hp) :=
  inferInstanceAs (Algebra ℂ (UniformSpace.Completion (PrePseudoFunctionAlgebra G H p hp)))

/-- Normed complex vector space structure on `PseudoFunctionAlgebra`. -/
instance instNormedSpace : NormedSpace ℂ (PseudoFunctionAlgebra G H p hp) :=
  inferInstanceAs (NormedSpace ℂ (UniformSpace.Completion (PrePseudoFunctionAlgebra G H p hp)))

/-- Normed complex algebra structure on `PseudoFunctionAlgebra`. -/
instance instNormedAlgebra : NormedAlgebra ℂ (PseudoFunctionAlgebra G H p hp) where
  __ : Algebra ℂ (PseudoFunctionAlgebra G H p hp) := inferInstance
  norm_smul_le := norm_smul_le

/-- Star-ring structure on `PseudoFunctionAlgebra`. -/
instance instStarRing : StarRing (PseudoFunctionAlgebra G H p hp) :=
  inferInstanceAs (StarRing (UniformSpace.Completion (PrePseudoFunctionAlgebra G H p hp)))

/-- Conjugate-linear involution on `PseudoFunctionAlgebra`. -/
instance instStarModule : StarModule ℂ (PseudoFunctionAlgebra G H p hp) :=
  inferInstanceAs (StarModule ℂ (UniformSpace.Completion (PrePseudoFunctionAlgebra G H p hp)))

/-- Isometric involution on `PseudoFunctionAlgebra`. -/
instance instNormedStarGroup : NormedStarGroup (PseudoFunctionAlgebra G H p hp) :=
  inferInstanceAs (NormedStarGroup (UniformSpace.Completion (PrePseudoFunctionAlgebra G H p hp)))

/-- Nontriviality of `PseudoFunctionAlgebra`. -/
instance instNontrivial : Nontrivial (PseudoFunctionAlgebra G H p hp) :=
  nontrivial_of_ne 0 1 fun h ↦ by have hn := congrArg norm h; simp at hn

/-- C*-ring structure on `PseudoFunctionAlgebra G H 2 hp2`. -/
instance instCStarRingTwo {hp2 : (2 : ℝ) ∈ Set.Icc (1 : ℝ) 2} :
    CStarRing (PseudoFunctionAlgebra G H 2 hp2) :=
  UniformSpace.Completion.cstarRing (E := PrePseudoFunctionAlgebra G H 2 hp2) fun x ↦ by
    change ‖x‖ * ‖x‖ ≤ ‖star x * x‖
    rw [PrePseudoFunctionAlgebra.norm_def, PrePseudoFunctionAlgebra.norm_def,
      PrePseudoFunctionAlgebra.toCosetL1_mul, PrePseudoFunctionAlgebra.toCosetL1_star,
      pfStarNorm_two_star_mul_self]

/-- Unital C*-algebra structure on `PseudoFunctionAlgebra G H 2 hp2`. -/
instance instCStarAlgebraPseudoFunctionTwo {hp2 : (2 : ℝ) ∈ Set.Icc (1 : ℝ) 2} :
    CStarAlgebra (PseudoFunctionAlgebra G H 2 hp2) where

end PseudoFunctionAlgebra

end PseudoFunctionAlgebraDef

section CanonicalMaps

variable {G : Type*} [Group G]

/-- The canonical dense injective $*$-homomorphism $\ell^1(G:H) \to PF^*_p(G:H)$. -/
def toPF (H : Subgroup G) (p : ℝ) (hp : p ∈ Set.Icc (1 : ℝ) 2) :
    CosetL1Algebra G H →⋆ₐ[ℂ] PseudoFunctionAlgebra G H p hp where
  toRingHom := (UniformSpace.Completion.coeRingHom :
      PrePseudoFunctionAlgebra G H p hp →+*
        UniformSpace.Completion (PrePseudoFunctionAlgebra G H p hp)).comp
    (PrePseudoFunctionAlgebra.ofCosetL1StarEquiv :
      CosetL1Algebra G H ≃⋆ₐ[ℂ] PrePseudoFunctionAlgebra G H p hp).toRingHom
  commutes' c := by
    rw [Algebra.algebraMap_eq_smul_one, Algebra.algebraMap_eq_smul_one]
    change (((c • (1 : PrePseudoFunctionAlgebra G H p hp)) :
        PrePseudoFunctionAlgebra G H p hp) :
      UniformSpace.Completion (PrePseudoFunctionAlgebra G H p hp)) = c • 1
    rw [UniformSpace.Completion.coe_smul, UniformSpace.Completion.coe_one]
  map_star' a := UniformSpace.Completion.coe_star (PrePseudoFunctionAlgebra.ofCosetL1 a)

/-- Norm preservation of `toPF` with respect to `pfStarNorm`. -/
@[simp] theorem norm_toPF (H : Subgroup G) (p : ℝ) (hp : p ∈ Set.Icc (1 : ℝ) 2)
    (a : CosetL1Algebra G H) : ‖toPF H p hp a‖ = pfStarNorm H p hp a :=
  UniformSpace.Completion.norm_coe (PrePseudoFunctionAlgebra.ofCosetL1 a)

/-- `toPF` is injective. -/
theorem toPF_injective (H : Subgroup G) (p : ℝ) (hp : p ∈ Set.Icc (1 : ℝ) 2) :
    Function.Injective (toPF H p hp) := by
  rw [injective_iff_map_eq_zero]
  intro a ha
  exact (pfStarNorm_eq_zero_iff H p hp).mp (by rw [← norm_toPF H p hp a, ha, norm_zero])

/-- `toPF` has dense range in `PseudoFunctionAlgebra G H p hp`. -/
theorem denseRange_toPF (H : Subgroup G) (p : ℝ) (hp : p ∈ Set.Icc (1 : ℝ) 2) :
    DenseRange (toPF H p hp) :=
  UniformSpace.Completion.denseRange_coe.comp
    (PrePseudoFunctionAlgebra.ofCosetL1StarEquiv).surjective.denseRange
    (UniformSpace.Completion.continuous_coe _)

/-- `toPF` is norm-decreasing relative to the quotient $\ell^1$-norm. -/
theorem norm_toPF_le (H : Subgroup G) (p : ℝ) (hp : p ∈ Set.Icc (1 : ℝ) 2)
    (a : CosetL1Algebra G H) : ‖toPF H p hp a‖ ≤ ‖a‖ :=
  (norm_toPF H p hp a).trans_le (pfStarNorm_le_norm H p hp a)

/-- `toPF` is continuous. -/
theorem continuous_toPF (H : Subgroup G) (p : ℝ) (hp : p ∈ Set.Icc (1 : ℝ) 2) :
    Continuous (toPF H p hp) :=
  AddMonoidHomClass.continuous_of_bound (toPF H p hp) 1 fun a ↦ by
    simpa only [one_mul] using norm_toPF_le H p hp a

private theorem pf_induction_on {H : Subgroup G} {p : ℝ} {hp : p ∈ Set.Icc (1 : ℝ) 2}
    {motive : PseudoFunctionAlgebra G H p hp → Prop} (T : PseudoFunctionAlgebra G H p hp)
    (hclosed : IsClosed {T | motive T}) (ih : ∀ a : CosetL1Algebra G H, motive (toPF H p hp a)) :
    motive T :=
  UniformSpace.Completion.induction_on (p := motive) T hclosed fun x ↦ ih x.toCosetL1

/-- The canonical $*$-algebra homomorphism $\mathbb{C}[G] \to PF^*_p(G:H)$. -/
def groupAlgebraToPF (H : Subgroup G) (p : ℝ) (hp : p ∈ Set.Icc (1 : ℝ) 2) :
    CStarAlgebra.GroupAlgebra G →⋆ₐ[ℂ] PseudoFunctionAlgebra G H p hp :=
  (toPF H p hp).comp (groupAlgebraToCosetL1 G H)

/-- Evaluation of `groupAlgebraToPF`. -/
@[simp] theorem groupAlgebraToPF_apply (H : Subgroup G) (p : ℝ) (hp : p ∈ Set.Icc (1 : ℝ) 2)
    (f : CStarAlgebra.GroupAlgebra G) :
    groupAlgebraToPF H p hp f = toPF H p hp (groupAlgebraToCosetL1 G H f) := by rfl

/-- The dense $*$-subalgebra $[\mathbb{C}G] \subseteq PF^*_p(G:H)$. -/
@[expose] def pfGroupAlgebra (H : Subgroup G) (p : ℝ) (hp : p ∈ Set.Icc (1 : ℝ) 2) :
    StarSubalgebra ℂ (PseudoFunctionAlgebra G H p hp) :=
  (groupAlgebraToPF H p hp).range

/-- The image of $\mathbb{C}[G]$ is dense in $PF^*_p(G:H)$. -/
theorem dense_pfGroupAlgebra (H : Subgroup G) (p : ℝ) (hp : p ∈ Set.Icc (1 : ℝ) 2) :
    Dense (pfGroupAlgebra H p hp : Set (PseudoFunctionAlgebra G H p hp)) := by
  have hdr : DenseRange (groupAlgebraToCosetL1 G H) := by
    rw [show ⇑(groupAlgebraToCosetL1 G H) = cosetMap G H ∘ groupAlgebraToL1 from
      funext (groupAlgebraToCosetL1_apply H)]
    exact (cosetMap_surjective H).denseRange.comp denseRange_groupAlgebraToL1
      (continuous_cosetMap H)
  exact (denseRange_toPF H p hp).comp hdr (continuous_toPF H p hp)

private def preRingHom {H : Subgroup G} {p : ℝ} {hp : p ∈ Set.Icc (1 : ℝ) 2}
    {B : Type*} [NormedRing B] [NormedAlgebra ℂ B] (φ : CosetL1Algebra G H →ₐ[ℂ] B) :
    PrePseudoFunctionAlgebra G H p hp →+* B :=
  φ.toRingHom.comp PrePseudoFunctionAlgebra.ofCosetL1StarEquiv.symm.toRingHom

private theorem continuous_preRingHom {H : Subgroup G} {p : ℝ} {hp : p ∈ Set.Icc (1 : ℝ) 2}
    {B : Type*} [NormedRing B] [NormedAlgebra ℂ B] (φ : CosetL1Algebra G H →ₐ[ℂ] B)
    (hφ : ∀ a : CosetL1Algebra G H, ‖φ a‖ ≤ pfStarNorm H p hp a) :
    Continuous (preRingHom (H := H) (p := p) (hp := hp) φ) :=
  AddMonoidHomClass.continuous_of_bound (preRingHom φ) 1 fun x ↦ by
    change ‖φ x.toCosetL1‖ ≤ 1 * pfStarNorm H p hp x.toCosetL1
    rw [one_mul]; exact hφ x.toCosetL1

private def extendFromPreAlgHom {H : Subgroup G} {p : ℝ} {hp : p ∈ Set.Icc (1 : ℝ) 2}
    {B : Type*} [NormedRing B] [NormedAlgebra ℂ B] [CompleteSpace B]
    (φ : CosetL1Algebra G H →ₐ[ℂ] B)
    (hφ : ∀ a : CosetL1Algebra G H, ‖φ a‖ ≤ pfStarNorm H p hp a) :
    PseudoFunctionAlgebra G H p hp →ₐ[ℂ] B where
  toRingHom := UniformSpace.Completion.extensionHom (preRingHom φ) (continuous_preRingHom φ hφ)
  commutes' c := by
    rw [← (toPF H p hp).commutes c]
    change UniformSpace.Completion.extensionHom (preRingHom φ) (continuous_preRingHom φ hφ)
      ((PrePseudoFunctionAlgebra.ofCosetL1 (algebraMap ℂ (CosetL1Algebra G H) c) :
        PrePseudoFunctionAlgebra G H p hp) :
        UniformSpace.Completion (PrePseudoFunctionAlgebra G H p hp)) = algebraMap ℂ B c
    rw [UniformSpace.Completion.extensionHom_coe]; exact φ.commutes c

private theorem extendFromPreAlgHom_toPF {H : Subgroup G} {p : ℝ} {hp : p ∈ Set.Icc (1 : ℝ) 2}
    {B : Type*} [NormedRing B] [NormedAlgebra ℂ B] [CompleteSpace B]
    (φ : CosetL1Algebra G H →ₐ[ℂ] B)
    (hφ : ∀ a : CosetL1Algebra G H, ‖φ a‖ ≤ pfStarNorm H p hp a)
    (a : CosetL1Algebra G H) :
    extendFromPreAlgHom φ hφ (toPF H p hp a) = φ a := by
  change UniformSpace.Completion.extensionHom (preRingHom φ) (continuous_preRingHom φ hφ)
    ((PrePseudoFunctionAlgebra.ofCosetL1 a : PrePseudoFunctionAlgebra G H p hp) :
      UniformSpace.Completion (PrePseudoFunctionAlgebra G H p hp)) = φ a
  rw [UniformSpace.Completion.extensionHom_coe]; rfl

private theorem continuous_extendFromPreAlgHom {H : Subgroup G} {p : ℝ}
    {hp : p ∈ Set.Icc (1 : ℝ) 2} {B : Type*} [NormedRing B] [NormedAlgebra ℂ B] [CompleteSpace B]
    (φ : CosetL1Algebra G H →ₐ[ℂ] B)
    (hφ : ∀ a : CosetL1Algebra G H, ‖φ a‖ ≤ pfStarNorm H p hp a) :
    Continuous (extendFromPreAlgHom φ hφ) := by
  change Continuous (UniformSpace.Completion.extension (preRingHom φ))
  exact UniformSpace.Completion.continuous_extension

private def extendFromPreStarAlgHom {H : Subgroup G} {p : ℝ} {hp : p ∈ Set.Icc (1 : ℝ) 2}
    {B : Type*} [NormedRing B] [StarRing B] [NormedAlgebra ℂ B] [CompleteSpace B]
    [ContinuousStar B] (φ : CosetL1Algebra G H →⋆ₐ[ℂ] B)
    (hφ : ∀ a : CosetL1Algebra G H, ‖φ a‖ ≤ pfStarNorm H p hp a) :
    PseudoFunctionAlgebra G H p hp →⋆ₐ[ℂ] B where
  toAlgHom := extendFromPreAlgHom φ.toAlgHom hφ
  map_star' T := by
    have hcont : Continuous (extendFromPreAlgHom φ.toAlgHom hφ) :=
      continuous_extendFromPreAlgHom φ.toAlgHom hφ
    refine pf_induction_on T (isClosed_eq (hcont.comp continuous_star)
      (continuous_star.comp hcont)) fun a ↦ ?_
    simp only [Function.comp_apply]
    rw [← map_star (toPF H p hp) a, extendFromPreAlgHom_toPF, extendFromPreAlgHom_toPF]
    exact map_star φ a

private theorem extendFromPreStarAlgHom_toPF {H : Subgroup G} {p : ℝ}
    {hp : p ∈ Set.Icc (1 : ℝ) 2} {B : Type*} [NormedRing B] [StarRing B] [NormedAlgebra ℂ B]
    [CompleteSpace B] [ContinuousStar B] (φ : CosetL1Algebra G H →⋆ₐ[ℂ] B)
    (hφ : ∀ a : CosetL1Algebra G H, ‖φ a‖ ≤ pfStarNorm H p hp a)
    (a : CosetL1Algebra G H) :
    extendFromPreStarAlgHom φ hφ (toPF H p hp a) = φ a :=
  extendFromPreAlgHom_toPF φ.toAlgHom hφ a

private theorem continuous_extendFromPreStarAlgHom {H : Subgroup G} {p : ℝ}
    {hp : p ∈ Set.Icc (1 : ℝ) 2} {B : Type*} [NormedRing B] [StarRing B] [NormedAlgebra ℂ B]
    [CompleteSpace B] [ContinuousStar B] (φ : CosetL1Algebra G H →⋆ₐ[ℂ] B)
    (hφ : ∀ a : CosetL1Algebra G H, ‖φ a‖ ≤ pfStarNorm H p hp a) :
    Continuous (extendFromPreStarAlgHom φ hφ) :=
  continuous_extendFromPreAlgHom φ.toAlgHom hφ

private theorem pfToLambdaP_bound (H : Subgroup G) (p : ℝ) (hp : p ∈ Set.Icc (1 : ℝ) 2)
    [Fact (1 ≤ pfExp p)] (a : CosetL1Algebra G H) :
    ‖lambdaLpQuot G H (pfExp p) a‖ ≤ pfStarNorm H p hp a := by
  have : Fact (1 ≤ pfConjExp p) := ⟨one_le_pfConjExp hp⟩
  rw [pfStarNorm_def]; exact le_max_left _ _

private theorem pfToLambdaQ_bound (H : Subgroup G) (p : ℝ) (hp : p ∈ Set.Icc (1 : ℝ) 2)
    [Fact (1 ≤ pfConjExp p)] (a : CosetL1Algebra G H) :
    ‖lambdaLpQuot G H (pfConjExp p) a‖ ≤ pfStarNorm H p hp a := by
  have : Fact (1 ≤ pfExp p) := ⟨one_le_pfExp hp⟩
  rw [pfStarNorm_def]; exact le_max_right _ _

/-- The continuous algebra representation $PF^*_p(G:H) \to \mathcal{B}(\ell^p(G/H))$. -/
def pfToLambdaP (H : Subgroup G) (p : ℝ) (hp : p ∈ Set.Icc (1 : ℝ) 2)
    [Fact (1 ≤ pfExp p)] :
    PseudoFunctionAlgebra G H p hp →ₐ[ℂ]
      (LpCoset G H (pfExp p) →L[ℂ] LpCoset G H (pfExp p)) :=
  extendFromPreAlgHom (lambdaLpQuot G H (pfExp p)) (pfToLambdaP_bound H p hp)

/-- The continuous algebra representation $PF^*_p(G:H) \to \mathcal{B}(\ell^q(G/H))$. -/
def pfToLambdaQ (H : Subgroup G) (p : ℝ) (hp : p ∈ Set.Icc (1 : ℝ) 2)
    [Fact (1 ≤ pfConjExp p)] :
    PseudoFunctionAlgebra G H p hp →ₐ[ℂ]
      (LpCoset G H (pfConjExp p) →L[ℂ] LpCoset G H (pfConjExp p)) :=
  extendFromPreAlgHom (lambdaLpQuot G H (pfConjExp p)) (pfToLambdaQ_bound H p hp)

/-- Action of `pfToLambdaP` on `toPF`. -/
@[simp] theorem pfToLambdaP_toPF (H : Subgroup G) (p : ℝ) (hp : p ∈ Set.Icc (1 : ℝ) 2)
    [Fact (1 ≤ pfExp p)] (a : CosetL1Algebra G H) :
    pfToLambdaP H p hp (toPF H p hp a) = lambdaLpQuot G H (pfExp p) a :=
  extendFromPreAlgHom_toPF (lambdaLpQuot G H (pfExp p)) (pfToLambdaP_bound H p hp) a

/-- Action of `pfToLambdaQ` on `toPF`. -/
@[simp] theorem pfToLambdaQ_toPF (H : Subgroup G) (p : ℝ) (hp : p ∈ Set.Icc (1 : ℝ) 2)
    [Fact (1 ≤ pfConjExp p)] (a : CosetL1Algebra G H) :
    pfToLambdaQ H p hp (toPF H p hp a) = lambdaLpQuot G H (pfConjExp p) a :=
  extendFromPreAlgHom_toPF (lambdaLpQuot G H (pfConjExp p)) (pfToLambdaQ_bound H p hp) a

/-- Continuity of `pfToLambdaP`. -/
theorem continuous_pfToLambdaP (H : Subgroup G) (p : ℝ) (hp : p ∈ Set.Icc (1 : ℝ) 2)
    [Fact (1 ≤ pfExp p)] :
    Continuous (pfToLambdaP H p hp) :=
  continuous_extendFromPreAlgHom (lambdaLpQuot G H (pfExp p)) (pfToLambdaP_bound H p hp)

/-- Continuity of `pfToLambdaQ`. -/
theorem continuous_pfToLambdaQ (H : Subgroup G) (p : ℝ) (hp : p ∈ Set.Icc (1 : ℝ) 2)
    [Fact (1 ≤ pfConjExp p)] :
    Continuous (pfToLambdaQ H p hp) :=
  continuous_extendFromPreAlgHom (lambdaLpQuot G H (pfConjExp p)) (pfToLambdaQ_bound H p hp)

/-- The norm on $PF^*_p(G:H)$ is the maximum of the operator norms on $\ell^p(G/H)$ and
$\ell^q(G/H)$. -/
theorem norm_pf_eq_max (H : Subgroup G) (p : ℝ) (hp : p ∈ Set.Icc (1 : ℝ) 2)
    [Fact (1 ≤ pfExp p)] [Fact (1 ≤ pfConjExp p)] (T : PseudoFunctionAlgebra G H p hp) :
    ‖T‖ = max ‖pfToLambdaP H p hp T‖ ‖pfToLambdaQ H p hp T‖ := by
  refine pf_induction_on T (isClosed_eq continuous_norm
    ((continuous_pfToLambdaP H p hp).norm.max (continuous_pfToLambdaQ H p hp).norm)) fun a ↦ ?_
  rw [norm_toPF, pfStarNorm_def, pfToLambdaP_toPF, pfToLambdaQ_toPF]

/-- Duality norm identity on $PF^*_p(G:H)$: `‖pfToLambdaQ T‖ = ‖pfToLambdaP (star T)‖`. -/
theorem norm_pfToLambdaQ_eq_norm_pfToLambdaP_star (H : Subgroup G) (p : ℝ)
    (hp : p ∈ Set.Icc (1 : ℝ) 2) [Fact (1 ≤ pfExp p)] [Fact (1 ≤ pfConjExp p)]
    (T : PseudoFunctionAlgebra G H p hp) :
    ‖pfToLambdaQ H p hp T‖ = ‖pfToLambdaP H p hp (star T)‖ := by
  have h1 : (pfExp p).HolderConjugate (pfConjExp p) := pfExp_holderConjugate hp
  have h2 : (pfConjExp p).HolderConjugate (pfExp p) := h1.symm
  refine pf_induction_on T (isClosed_eq (continuous_pfToLambdaQ H p hp).norm
    ((continuous_pfToLambdaP H p hp).comp continuous_star).norm) fun a ↦ ?_
  simp only [Function.comp_apply]
  rw [← map_star, pfToLambdaQ_toPF, pfToLambdaP_toPF]
  exact (norm_lambdaLpQuot_star H (p := pfExp p) (q := pfConjExp p) a).symm

private theorem pfTwoToBddOp_bound (H : Subgroup G) (hp2 : (2 : ℝ) ∈ Set.Icc (1 : ℝ) 2)
    (a : CosetL1Algebra G H) :
    ‖lambdaTwoQuotStar G H a‖ ≤ pfStarNorm H 2 hp2 a :=
  (pfStarNorm_two_eq H hp2 a).ge

/-- Canonical $*$-algebra homomorphism $PF^*_2(G:H) \to \mathcal{B}(\ell^2(G/H))$. -/
def pfTwoToBddOp (H : Subgroup G) (hp2 : (2 : ℝ) ∈ Set.Icc (1 : ℝ) 2) :
    PseudoFunctionAlgebra G H 2 hp2 →⋆ₐ[ℂ] (L2Coset G H →L[ℂ] L2Coset G H) :=
  extendFromPreStarAlgHom (lambdaTwoQuotStar G H) (pfTwoToBddOp_bound H hp2)

/-- Action of `pfTwoToBddOp` on `toPF`. -/
@[simp] theorem pfTwoToBddOp_toPF (H : Subgroup G) (hp2 : (2 : ℝ) ∈ Set.Icc (1 : ℝ) 2)
    (a : CosetL1Algebra G H) :
    pfTwoToBddOp H hp2 (toPF H 2 hp2 a) = lambdaTwoQuotStar G H a :=
  extendFromPreStarAlgHom_toPF (lambdaTwoQuotStar G H) (pfTwoToBddOp_bound H hp2) a

/-- Continuity of `pfTwoToBddOp`. -/
theorem continuous_pfTwoToBddOp (H : Subgroup G) (hp2 : (2 : ℝ) ∈ Set.Icc (1 : ℝ) 2) :
    Continuous (pfTwoToBddOp H hp2) :=
  continuous_extendFromPreStarAlgHom (lambdaTwoQuotStar G H) (pfTwoToBddOp_bound H hp2)

/-- `pfTwoToBddOp` preserves norms. -/
theorem norm_pfTwoToBddOp (H : Subgroup G) (hp2 : (2 : ℝ) ∈ Set.Icc (1 : ℝ) 2)
    (T : PseudoFunctionAlgebra G H 2 hp2) :
    ‖pfTwoToBddOp H hp2 T‖ = ‖T‖ := by
  refine pf_induction_on T
    (isClosed_eq (continuous_pfTwoToBddOp H hp2).norm continuous_norm) fun a ↦ ?_
  rw [pfTwoToBddOp_toPF, norm_toPF, pfStarNorm_two_eq]

/-- `pfTwoToBddOp` is an isometric $*$-homomorphism. -/
theorem isometry_pfTwoToBddOp (H : Subgroup G) (hp2 : (2 : ℝ) ∈ Set.Icc (1 : ℝ) 2) :
    Isometry (pfTwoToBddOp H hp2) :=
  AddMonoidHomClass.isometry_of_norm (pfTwoToBddOp H hp2) (norm_pfTwoToBddOp H hp2)

end CanonicalMaps

/-! ## Canonical Maps `PF^*_{p₁} → PF^*_{p₂}`, Injectivity, and `*`-Semisimplicity -/

section InjectivityAndSemisimplicity

variable {G : Type*} [Group G]

private theorem pfMap_bound (H : Subgroup G) {p₁ p₂ : ℝ} (hp₁ : p₁ ∈ Set.Icc (1 : ℝ) 2)
    (hp₂ : p₂ ∈ Set.Icc (1 : ℝ) 2) (h₁₂ : p₁ ≤ p₂) (a : CosetL1Algebra G H) :
    ‖toPF H p₂ hp₂ a‖ ≤ pfStarNorm H p₁ hp₁ a := by
  rw [norm_toPF]; exact pfStarNorm_antitone H hp₁ hp₂ h₁₂ a

/-- The canonical norm-decreasing $*$-homomorphism $PF^*_{p_1}(G:H) \to PF^*_{p_2}(G:H)$ for
$1 \le p_1 \le p_2 \le 2$ extending the identity on $\ell^1(G:H)$. -/
def pfMap (H : Subgroup G) {p₁ p₂ : ℝ} (hp₁ : p₁ ∈ Set.Icc (1 : ℝ) 2)
    (hp₂ : p₂ ∈ Set.Icc (1 : ℝ) 2) (h₁₂ : p₁ ≤ p₂) :
    PseudoFunctionAlgebra G H p₁ hp₁ →⋆ₐ[ℂ] PseudoFunctionAlgebra G H p₂ hp₂ :=
  extendFromPreStarAlgHom (toPF H p₂ hp₂) (pfMap_bound H hp₁ hp₂ h₁₂)

/-- Action of `pfMap` on `toPF`. -/
@[simp] theorem pfMap_toPF (H : Subgroup G) {p₁ p₂ : ℝ} (hp₁ : p₁ ∈ Set.Icc (1 : ℝ) 2)
    (hp₂ : p₂ ∈ Set.Icc (1 : ℝ) 2) (h₁₂ : p₁ ≤ p₂) (a : CosetL1Algebra G H) :
    pfMap H hp₁ hp₂ h₁₂ (toPF H p₁ hp₁ a) = toPF H p₂ hp₂ a :=
  extendFromPreStarAlgHom_toPF (toPF H p₂ hp₂) (pfMap_bound H hp₁ hp₂ h₁₂) a

/-- `pfMap` is continuous. -/
theorem continuous_pfMap (H : Subgroup G) {p₁ p₂ : ℝ} (hp₁ : p₁ ∈ Set.Icc (1 : ℝ) 2)
    (hp₂ : p₂ ∈ Set.Icc (1 : ℝ) 2) (h₁₂ : p₁ ≤ p₂) :
    Continuous (pfMap H hp₁ hp₂ h₁₂) :=
  continuous_extendFromPreStarAlgHom (toPF H p₂ hp₂) (pfMap_bound H hp₁ hp₂ h₁₂)

/-- `pfMap` is norm-decreasing. -/
theorem norm_pfMap_le (H : Subgroup G) {p₁ p₂ : ℝ} (hp₁ : p₁ ∈ Set.Icc (1 : ℝ) 2)
    (hp₂ : p₂ ∈ Set.Icc (1 : ℝ) 2) (h₁₂ : p₁ ≤ p₂)
    (T : PseudoFunctionAlgebra G H p₁ hp₁) :
    ‖pfMap H hp₁ hp₂ h₁₂ T‖ ≤ ‖T‖ := by
  refine pf_induction_on T
    (isClosed_le (continuous_pfMap H hp₁ hp₂ h₁₂).norm continuous_norm) fun a ↦ ?_
  rw [pfMap_toPF, norm_toPF, norm_toPF]
  exact pfStarNorm_antitone H hp₁ hp₂ h₁₂ a

/-- `pfMap` has dense range. -/
theorem denseRange_pfMap (H : Subgroup G) {p₁ p₂ : ℝ} (hp₁ : p₁ ∈ Set.Icc (1 : ℝ) 2)
    (hp₂ : p₂ ∈ Set.Icc (1 : ℝ) 2) (h₁₂ : p₁ ≤ p₂) :
    DenseRange (pfMap H hp₁ hp₂ h₁₂) := by
  refine Dense.mono ?_ (denseRange_toPF H p₂ hp₂)
  rintro _ ⟨a, rfl⟩
  exact ⟨toPF H p₁ hp₁ a, pfMap_toPF H hp₁ hp₂ h₁₂ a⟩

/-- Functorial composition of `pfMap`. -/
theorem pfMap_comp (H : Subgroup G) {p₁ p₂ p₃ : ℝ} (hp₁ : p₁ ∈ Set.Icc (1 : ℝ) 2)
    (hp₂ : p₂ ∈ Set.Icc (1 : ℝ) 2) (hp₃ : p₃ ∈ Set.Icc (1 : ℝ) 2)
    (h₁₂ : p₁ ≤ p₂) (h₂₃ : p₂ ≤ p₃) :
    (pfMap H hp₂ hp₃ h₂₃).comp (pfMap H hp₁ hp₂ h₁₂) =
      pfMap H hp₁ hp₃ (h₁₂.trans h₂₃) := by
  refine StarAlgHom.ext <| congrFun <| (denseRange_toPF H p₁ hp₁).equalizer
    ((continuous_pfMap H hp₂ hp₃ h₂₃).comp (continuous_pfMap H hp₁ hp₂ h₁₂))
    (continuous_pfMap H hp₁ hp₃ (h₁₂.trans h₂₃)) ?_
  ext a
  simp

private lemma lambdaLpQuot_apply_single_indep (H : Subgroup G) {r₁ r₂ : ℝ≥0∞}
    [Fact (1 ≤ r₁)] [Fact (1 ≤ r₂)] [DecidableEq (G ⧸ H)]
    (a : CosetL1Algebra G H) (x y : G) :
    (lambdaLpQuot G H r₁ a (lp.single r₁ (y : G ⧸ H) 1)) (x : G ⧸ H) =
      (lambdaLpQuot G H r₂ a (lp.single r₂ (y : G ⧸ H) 1)) (x : G ⧸ H) := by
  obtain ⟨f, rfl⟩ := cosetMap_surjective H a
  rw [lambdaLpQuot_cosetMap, lambdaLpQuot_cosetMap,
    lambdaLpHom_apply_single, lambdaLpHom_apply_single]

private lemma pfToLambdaP_eq_zero_of_pfMap_eq_zero (H : Subgroup G) {p₁ p₂ : ℝ}
    (hp₁ : p₁ ∈ Set.Icc (1 : ℝ) 2) (hp₂ : p₂ ∈ Set.Icc (1 : ℝ) 2) (h₁₂ : p₁ ≤ p₂)
    [Fact (1 ≤ pfExp p₁)] {T : PseudoFunctionAlgebra G H p₁ hp₁}
    (hT : pfMap H hp₁ hp₂ h₁₂ T = 0) :
    pfToLambdaP H p₁ hp₁ T = 0 := by
  classical
  have : Fact (1 ≤ pfExp p₂) := ⟨one_le_pfExp hp₂⟩
  have hentry : ∀ x y : G,
      (pfToLambdaP H p₁ hp₁ T (lp.single (pfExp p₁) (y : G ⧸ H) 1)) (x : G ⧸ H) = 0 := by
    intro x y
    let eval₁ : PseudoFunctionAlgebra G H p₁ hp₁ →L[ℂ] ℂ :=
      (lp.evalCLM ℂ _ (pfExp p₁) (x : G ⧸ H)).comp
        ((ContinuousLinearMap.apply ℂ _ (lp.single (pfExp p₁) (y : G ⧸ H) 1)).comp
          { toLinearMap := (pfToLambdaP H p₁ hp₁).toLinearMap
            cont := continuous_pfToLambdaP H p₁ hp₁ })
    let eval₂ : PseudoFunctionAlgebra G H p₂ hp₂ →L[ℂ] ℂ :=
      (lp.evalCLM ℂ _ (pfExp p₂) (x : G ⧸ H)).comp
        ((ContinuousLinearMap.apply ℂ _ (lp.single (pfExp p₂) (y : G ⧸ H) 1)).comp
          { toLinearMap := (pfToLambdaP H p₂ hp₂).toLinearMap
            cont := continuous_pfToLambdaP H p₂ hp₂ })
    have heq : ⇑eval₁ = ⇑eval₂ ∘ pfMap H hp₁ hp₂ h₁₂ :=
      (denseRange_toPF H p₁ hp₁).equalizer eval₁.continuous
        (eval₂.continuous.comp (continuous_pfMap H hp₁ hp₂ h₁₂)) (by
          ext a
          change (pfToLambdaP H p₁ hp₁ (toPF H p₁ hp₁ a)
              (lp.single (pfExp p₁) (y : G ⧸ H) 1)) (x : G ⧸ H) =
            (pfToLambdaP H p₂ hp₂ (pfMap H hp₁ hp₂ h₁₂ (toPF H p₁ hp₁ a))
              (lp.single (pfExp p₂) (y : G ⧸ H) 1)) (x : G ⧸ H)
          rw [pfMap_toPF, pfToLambdaP_toPF, pfToLambdaP_toPF]
          exact lambdaLpQuot_apply_single_indep H a x y)
    have hT0 := congrFun heq T
    change eval₁ T = eval₂ (pfMap H hp₁ hp₂ h₁₂ T) at hT0
    rw [hT, map_zero] at hT0
    exact hT0
  refine lp.ext_continuousLinearMap (pfExp_ne_top p₁) fun q ↦ ?_
  refine QuotientGroup.induction_on q fun y ↦ ?_
  refine ContinuousLinearMap.ext fun c ↦ ?_
  have hvec : pfToLambdaP H p₁ hp₁ T (lp.single (pfExp p₁) (y : G ⧸ H) 1) = 0 := by
    ext q'; exact QuotientGroup.induction_on q' fun x ↦ hentry x y
  change pfToLambdaP H p₁ hp₁ T (lp.single (pfExp p₁) (y : G ⧸ H) c) = 0
  rw [show c = c • (1 : ℂ) from by simp, lp.single_smul, map_smul, hvec, smul_zero]

/-- **Injectivity of `pfMap`**: for $1 \le p_1 \le p_2 \le 2$, the canonical homomorphism
$PF^*_{p_1}(G:H) \to PF^*_{p_2}(G:H)$ is injective. -/
theorem pfMap_injective (H : Subgroup G) {p₁ p₂ : ℝ} (hp₁ : p₁ ∈ Set.Icc (1 : ℝ) 2)
    (hp₂ : p₂ ∈ Set.Icc (1 : ℝ) 2) (h₁₂ : p₁ ≤ p₂) :
    Function.Injective (pfMap H hp₁ hp₂ h₁₂) := by
  have : Fact (1 ≤ pfExp p₁) := ⟨one_le_pfExp hp₁⟩
  have : Fact (1 ≤ pfConjExp p₁) := ⟨one_le_pfConjExp hp₁⟩
  rw [injective_iff_map_eq_zero]
  intro T hT
  have hP := pfToLambdaP_eq_zero_of_pfMap_eq_zero H hp₁ hp₂ h₁₂ hT
  have hPstar := pfToLambdaP_eq_zero_of_pfMap_eq_zero H hp₁ hp₂ h₁₂
    (by rw [map_star, hT, star_zero])
  have hQnorm : ‖pfToLambdaQ H p₁ hp₁ T‖ = 0 := by
    rw [norm_pfToLambdaQ_eq_norm_pfToLambdaP_star, hPstar, norm_zero]
  rw [← norm_eq_zero, norm_pf_eq_max, hP, norm_zero, hQnorm, max_self]

/-- `(PF^*_{p₁}(G:H), PF^*_{p₂}(G:H))` is a nested pair of Banach $*$-algebras. -/
theorem isNestedPair_pfMap (H : Subgroup G) {p₁ p₂ : ℝ} (hp₁ : p₁ ∈ Set.Icc (1 : ℝ) 2)
    (hp₂ : p₂ ∈ Set.Icc (1 : ℝ) 2) (h₁₂ : p₁ ≤ p₂) :
    IsNestedPair (pfMap H hp₁ hp₂ h₁₂) :=
  ⟨continuous_pfMap H hp₁ hp₂ h₁₂, pfMap_injective H hp₁ hp₂ h₁₂,
    denseRange_pfMap H hp₁ hp₂ h₁₂⟩

/-- `(\ell^1(G:H), PF^*_p(G:H))` is a nested pair of Banach $*$-algebras. -/
theorem isNestedPair_toPF (H : Subgroup G) (p : ℝ) (hp : p ∈ Set.Icc (1 : ℝ) 2) :
    IsNestedPair (toPF H p hp) :=
  ⟨continuous_toPF H p hp, toPF_injective H p hp, denseRange_toPF H p hp⟩

/-- Every pseudo-function Banach $*$-algebra $PF^*_p(G:H)$ ($1 \le p \le 2$) is
$*$-semisimple. -/
instance instIsStarSemisimplePseudoFunctionAlgebra (H : Subgroup G) (p : ℝ)
    (hp : p ∈ Set.Icc (1 : ℝ) 2) :
    StarAlgebra.IsStarSemisimple (PseudoFunctionAlgebra G H p hp) := by
  rw [StarAlgebra.isStarSemisimple_iff_injective_toEnveloping]
  have hp2 : (2 : ℝ) ∈ Set.Icc (1 : ℝ) 2 := ⟨one_le_two, le_rfl⟩
  let ι₂ := pfMap H hp hp2 hp.2
  let ψ := StarAlgebra.envelopingLiftEquiv.symm ι₂
  intro x y hxy
  apply pfMap_injective H hp hp2 hp.2
  have hx : ψ (StarAlgebra.toEnveloping _ x) = ι₂ x :=
    StarAlgebra.envelopingLiftEquiv_symm_apply ι₂ x
  have hy : ψ (StarAlgebra.toEnveloping _ y) = ι₂ y :=
    StarAlgebra.envelopingLiftEquiv_symm_apply ι₂ y
  rw [← hx, ← hy, hxy]

end InjectivityAndSemisimplicity

/-! ## Quasi-Hermitian Pairs, Finite-Index Example, and Spectral Interpolation -/

section QuasiHermitianPair

/-- Membership of `1` in `[1, 2]`. -/
theorem one_mem_pfIcc : (1 : ℝ) ∈ Set.Icc (1 : ℝ) 2 := ⟨le_rfl, one_le_two⟩

/-- The pair `(G, H)` is *quasi-Hermitian* if `[\mathbb{C}G]` is quasi-Hermitian in
`PF^*_1(G:H)`. -/
@[expose] def IsQuasiHermitianPair (G : Type*) [Group G] (H : Subgroup G) : Prop :=
  IsQuasiHermitianIn (pfGroupAlgebra H 1 one_mem_pfIcc)

/-- Definitional equality for `IsQuasiHermitianPair`. -/
theorem isQuasiHermitianPair_def (G : Type*) [Group G] (H : Subgroup G) :
    IsQuasiHermitianPair G H =
      IsQuasiHermitianIn (pfGroupAlgebra H 1 one_mem_pfIcc) := rfl

/-- Characterization of `IsQuasiHermitianPair`. -/
@[simp, grind =] theorem isQuasiHermitianPair_iff (G : Type*) [Group G] (H : Subgroup G) :
    IsQuasiHermitianPair G H ↔
      ∀ h ∈ pfGroupAlgebra H 1 one_mem_pfIcc,
        IsSelfAdjoint h → ∀ z ∈ spectrum ℂ h, z.im = 0 :=
  Iff.rfl

/-- The pair `(G, H)` is *quasi-symmetric* if `[\mathbb{C}G]` is quasi-symmetric in
`PF^*_1(G:H)`. -/
@[expose] def IsQuasiSymmetricPair (G : Type*) [Group G] (H : Subgroup G) : Prop :=
  IsQuasiSymmetricIn (pfGroupAlgebra H 1 one_mem_pfIcc)

/-- Definitional equality for `IsQuasiSymmetricPair`. -/
theorem isQuasiSymmetricPair_def (G : Type*) [Group G] (H : Subgroup G) :
    IsQuasiSymmetricPair G H =
      IsQuasiSymmetricIn (pfGroupAlgebra H 1 one_mem_pfIcc) := rfl

/-- Characterization of `IsQuasiSymmetricPair`. -/
@[simp, grind =] theorem isQuasiSymmetricPair_iff (G : Type*) [Group G] (H : Subgroup G) :
    IsQuasiSymmetricPair G H ↔
      ∀ a ∈ pfGroupAlgebra H 1 one_mem_pfIcc,
        ∀ z ∈ spectrum ℂ (star a * a), z.im = 0 ∧ 0 ≤ z.re :=
  Iff.rfl

/-- A discrete group `G` is *quasi-Hermitian* if `(G, ⊥)` is a quasi-Hermitian pair. -/
@[expose] def IsQuasiHermitianGroup (G : Type*) [Group G] : Prop :=
  IsQuasiHermitianPair G ⊥

/-- Definitional equality for `IsQuasiHermitianGroup`. -/
theorem isQuasiHermitianGroup_def (G : Type*) [Group G] :
    IsQuasiHermitianGroup G = IsQuasiHermitianPair G ⊥ := rfl

/-- Characterization of `IsQuasiHermitianGroup`. -/
@[simp, grind =] theorem isQuasiHermitianGroup_iff (G : Type*) [Group G] :
    IsQuasiHermitianGroup G ↔ IsQuasiHermitianPair G ⊥ := Iff.rfl

/-- A discrete group `G` is *quasi-symmetric* if `(G, ⊥)` is a quasi-symmetric pair. -/
@[expose] def IsQuasiSymmetricGroup (G : Type*) [Group G] : Prop :=
  IsQuasiSymmetricPair G ⊥

/-- Definitional equality for `IsQuasiSymmetricGroup`. -/
theorem isQuasiSymmetricGroup_def (G : Type*) [Group G] :
    IsQuasiSymmetricGroup G = IsQuasiSymmetricPair G ⊥ := rfl

/-- Characterization of `IsQuasiSymmetricGroup`. -/
@[simp, grind =] theorem isQuasiSymmetricGroup_iff (G : Type*) [Group G] :
    IsQuasiSymmetricGroup G ↔ IsQuasiSymmetricPair G ⊥ := Iff.rfl

/-- Every quasi-symmetric pair is quasi-Hermitian. -/
theorem IsQuasiSymmetricPair.toIsQuasiHermitianPair {G : Type*} [Group G] {H : Subgroup G}
    (h : IsQuasiSymmetricPair G H) : IsQuasiHermitianPair G H :=
  IsQuasiSymmetricIn.toIsQuasiHermitianIn h

/-- Every quasi-symmetric group is quasi-Hermitian. -/
theorem IsQuasiSymmetricGroup.toIsQuasiHermitianGroup {G : Type*} [Group G]
    (h : IsQuasiSymmetricGroup G) : IsQuasiHermitianGroup G :=
  h.toIsQuasiHermitianPair

private lemma finiteDimensional_l2Coset_of_finiteIndex {G : Type*} [Group G]
    (H : Subgroup G) [H.FiniteIndex] : FiniteDimensional ℂ (L2Coset G H) := by
  have : Finite (G ⧸ H) := Subgroup.finite_quotient_of_finiteIndex
  let e : (G ⧸ H → ℂ) ≃ₗ[ℂ] L2Coset G H :=
    { toFun := fun f ↦ ⟨f, Memℓp.all f⟩
      invFun := fun u ↦ ⇑u
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ by ext; rfl
      map_add' := fun _ _ ↦ by ext; rfl
      map_smul' := fun _ _ ↦ by ext; rfl }
  exact e.finiteDimensional

/-- When `H` has finite index in `G`, every pseudo-function algebra `PF^*_p(G:H)` is
finite-dimensional over `ℂ`. -/
theorem finiteDimensional_pseudoFunctionAlgebra_of_finiteIndex {G : Type*} [Group G]
    (H : Subgroup G) [H.FiniteIndex] (p : ℝ) (hp : p ∈ Set.Icc (1 : ℝ) 2) :
    FiniteDimensional ℂ (PseudoFunctionAlgebra G H p hp) := by
  have : FiniteDimensional ℂ (L2Coset G H) := finiteDimensional_l2Coset_of_finiteIndex H
  have : FiniteDimensional ℂ (L2Coset G H →L[ℂ] L2Coset G H) := inferInstance
  have hp2 : (2 : ℝ) ∈ Set.Icc (1 : ℝ) 2 := ⟨one_le_two, le_rfl⟩
  have : FiniteDimensional ℂ (PseudoFunctionAlgebra G H 2 hp2) :=
    Module.Finite.of_injective (pfTwoToBddOp H hp2).toLinearMap
      (isometry_pfTwoToBddOp H hp2).injective
  exact Module.Finite.of_injective (pfMap H hp hp2 hp.2).toLinearMap
    (pfMap_injective H hp hp2 hp.2)

/-- When `H` has finite index in `G`, every pseudo-function algebra `PF^*_p(G:H)` is a
Hermitian Banach $*$-algebra. -/
theorem isHermitianStarAlgebra_pseudoFunctionAlgebra_of_finiteIndex {G : Type*} [Group G]
    (H : Subgroup G) [H.FiniteIndex] (p : ℝ) (hp : p ∈ Set.Icc (1 : ℝ) 2) :
    StarAlgebra.IsHermitianStarAlgebra (PseudoFunctionAlgebra G H p hp) := by
  have hp2 : (2 : ℝ) ∈ Set.Icc (1 : ℝ) 2 := ⟨one_le_two, le_rfl⟩
  have : FiniteDimensional ℂ (PseudoFunctionAlgebra G H p hp) :=
    finiteDimensional_pseudoFunctionAlgebra_of_finiteIndex H p hp
  let ι := pfMap H hp hp2 hp.2
  have hinj : Function.Injective ι := pfMap_injective H hp hp2 hp.2
  let rng : Submodule ℂ (PseudoFunctionAlgebra G H 2 hp2) := LinearMap.range ι.toLinearMap
  have : FiniteDimensional ℂ rng := (LinearEquiv.ofInjective ι.toLinearMap hinj).finiteDimensional
  have hclosed : IsClosed (Set.range ι) := rng.isClosed_of_finiteDimensional
  have hsurj : Function.Surjective ι := by
    rw [← Set.range_eq_univ, ← hclosed.closure_eq, (denseRange_pfMap H hp hp2 hp.2).closure_eq]
  exact StarAlgebra.IsHermitianStarAlgebra.of_starAlgEquiv
    (StarAlgEquiv.ofBijective ι ⟨hinj, hsurj⟩).symm

/-- When `H` has finite index in `G`, the pair `(G, H)` is quasi-Hermitian. -/
theorem isQuasiHermitianPair_of_finiteIndex {G : Type*} [Group G] (H : Subgroup G)
    [H.FiniteIndex] : IsQuasiHermitianPair G H := by
  have : StarAlgebra.IsHermitianStarAlgebra (PseudoFunctionAlgebra G H 1 one_mem_pfIcc) :=
    isHermitianStarAlgebra_pseudoFunctionAlgebra_of_finiteIndex H 1 one_mem_pfIcc
  rw [isQuasiHermitianPair_iff]
  intro h _ hh z hz
  exact StarAlgebra.IsSelfAdjoint.im_eq_zero_of_mem_spectrum hh hz

/-- For $1 \le p_1 < p_2 < p_3 \le 2$, $(PF^*_{p_1}(G:H), PF^*_{p_2}(G:H), PF^*_{p_3}(G:H))$
forms a nested triple of Banach $*$-algebras. -/
theorem isNestedTriple_pfMap {G : Type*} [Group G] (H : Subgroup G) {p₁ p₂ p₃ : ℝ}
    (hp₁ : p₁ ∈ Set.Icc (1 : ℝ) 2) (hp₂ : p₂ ∈ Set.Icc (1 : ℝ) 2)
    (hp₃ : p₃ ∈ Set.Icc (1 : ℝ) 2) (h₁₂ : p₁ < p₂) (h₂₃ : p₂ < p₃) :
    IsNestedTriple (pfMap H hp₁ hp₂ h₁₂.le) (pfMap H hp₂ hp₃ h₂₃.le) :=
  ⟨isNestedPair_pfMap H hp₁ hp₂ h₁₂.le, isNestedPair_pfMap H hp₂ hp₃ h₂₃.le⟩

/-- **Spectral interpolation for pseudo-function algebras**: for $1 \le p_1 < p_2 < p_3 \le 2$,
$(PF^*_{p_1}(G:H), PF^*_{p_2}(G:H), PF^*_{p_3}(G:H))$ satisfies spectral interpolation relative
to $PF^*_{p_1}(G:H)$. -/
theorem isSpectralInterpolation_pseudoFunctionAlgebra {G : Type*} [Group G] (H : Subgroup G)
    {p₁ p₂ p₃ : ℝ} (hp₁ : p₁ ∈ Set.Icc (1 : ℝ) 2) (hp₂ : p₂ ∈ Set.Icc (1 : ℝ) 2)
    (hp₃ : p₃ ∈ Set.Icc (1 : ℝ) 2) (h₁₂ : p₁ < p₂) (h₂₃ : p₂ < p₃) :
    IsSpectralInterpolation (pfMap H hp₁ hp₂ h₁₂.le) (pfMap H hp₂ hp₃ h₂₃.le) ⊤ := by
  obtain ⟨θ, hθ, hnorm⟩ := pfStarNorm_interp H hp₁ hp₂ hp₃ h₁₂ h₂₃
  refine ⟨θ, hθ, fun T _ _ ↦ ?_⟩
  let ι₁₂ := pfMap H hp₁ hp₂ h₁₂.le
  let ι₂₃ := pfMap H hp₂ hp₃ h₂₃.le
  let ι₁₃ := pfMap H hp₁ hp₃ (h₁₂.le.trans h₂₃.le)
  have hcomp : ∀ x, ι₂₃ (ι₁₂ x) = ι₁₃ x := fun x ↦ by
    change (ι₂₃.comp ι₁₂) x = ι₁₃ x; rw [pfMap_comp]
  have h1θ : 0 ≤ 1 - θ := sub_nonneg.mpr hθ.2.le
  have hnorm_T : ∀ x : PseudoFunctionAlgebra G H p₁ hp₁,
      ‖ι₁₂ x‖ ≤ ‖x‖ ^ (1 - θ) * ‖ι₂₃ (ι₁₂ x)‖ ^ θ := fun x ↦ by
    rw [hcomp x]
    refine pf_induction_on x (isClosed_le (continuous_pfMap H hp₁ hp₂ h₁₂.le).norm
      (Continuous.mul (continuous_norm.rpow_const fun _ ↦ Or.inr h1θ)
        ((continuous_pfMap H hp₁ hp₃ _).norm.rpow_const fun _ ↦ Or.inr hθ.1.le)))
      fun a ↦ by simpa only [Pi.mul_apply, pfMap_toPF, norm_toPF] using hnorm a
  have hpow : ∀ n : ℕ, 1 ≤ n →
      ENNReal.ofReal (‖(ι₁₂ T) ^ n‖ ^ (1 / n : ℝ)) ≤
        (ENNReal.ofReal (‖T ^ n‖ ^ (1 / n : ℝ))) ^ (1 - θ) *
          (ENNReal.ofReal (‖(ι₂₃ (ι₁₂ T)) ^ n‖ ^ (1 / n : ℝ))) ^ θ := fun n _ ↦ by
    have hpow_le : ‖(ι₁₂ T) ^ n‖ ≤ ‖T ^ n‖ ^ (1 - θ) * ‖(ι₂₃ (ι₁₂ T)) ^ n‖ ^ θ := by
      simpa only [map_pow] using hnorm_T (T ^ n)
    have hrpow : ‖(ι₁₂ T) ^ n‖ ^ (1 / n : ℝ) ≤
        (‖T ^ n‖ ^ (1 / n : ℝ)) ^ (1 - θ) * (‖(ι₂₃ (ι₁₂ T)) ^ n‖ ^ (1 / n : ℝ)) ^ θ := by
      refine (Real.rpow_le_rpow (norm_nonneg _) hpow_le (by positivity)).trans_eq ?_
      rw [Real.mul_rpow (Real.rpow_nonneg (norm_nonneg _) _) (Real.rpow_nonneg (norm_nonneg _) _),
        ← Real.rpow_mul (norm_nonneg _), ← Real.rpow_mul (norm_nonneg _),
        mul_comm (1 - θ) (1 / n : ℝ), mul_comm θ (1 / n : ℝ),
        Real.rpow_mul (norm_nonneg _), Real.rpow_mul (norm_nonneg _)]
    refine (ENNReal.ofReal_le_ofReal hrpow).trans_eq ?_
    rw [ENNReal.ofReal_mul (Real.rpow_nonneg (Real.rpow_nonneg (norm_nonneg _) _) _),
      ENNReal.ofReal_rpow_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _) h1θ,
      ENNReal.ofReal_rpow_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _) hθ.1.le]
  have hL : Tendsto (fun n : ℕ ↦ ENNReal.ofReal (‖(ι₁₂ T) ^ n‖ ^ (1 / n : ℝ))) atTop
      (𝓝 (spectralRadius ℂ (ι₁₂ T))) :=
    spectrum.pow_norm_pow_one_div_tendsto_nhds_spectralRadius (ι₁₂ T)
  have hR1 : Tendsto (fun n : ℕ ↦ (ENNReal.ofReal (‖T ^ n‖ ^ (1 / n : ℝ))) ^ (1 - θ)) atTop
      (𝓝 (spectralRadius ℂ T ^ (1 - θ))) :=
    ((ENNReal.continuous_rpow_const (y := 1 - θ)).continuousAt.tendsto).comp
      (spectrum.pow_norm_pow_one_div_tendsto_nhds_spectralRadius T)
  have hR2 : Tendsto
      (fun n : ℕ ↦ (ENNReal.ofReal (‖(ι₂₃ (ι₁₂ T)) ^ n‖ ^ (1 / n : ℝ))) ^ θ) atTop
      (𝓝 (spectralRadius ℂ (ι₂₃ (ι₁₂ T)) ^ θ)) :=
    ((ENNReal.continuous_rpow_const (y := θ)).continuousAt.tendsto).comp
      (spectrum.pow_norm_pow_one_div_tendsto_nhds_spectralRadius (ι₂₃ (ι₁₂ T)))
  have hR1_top : spectralRadius ℂ T ^ (1 - θ) ≠ ∞ :=
    ENNReal.rpow_ne_top_of_nonneg h1θ
      (ne_top_of_le_ne_top ENNReal.coe_ne_top (spectralRadius_le_nnNorm (𝕜 := ℂ) T))
  have hR2_top : spectralRadius ℂ (ι₂₃ (ι₁₂ T)) ^ θ ≠ ∞ :=
    ENNReal.rpow_ne_top_of_nonneg hθ.1.le (ne_top_of_le_ne_top ENNReal.coe_ne_top
      (spectralRadius_le_nnNorm (𝕜 := ℂ) (ι₂₃ (ι₁₂ T))))
  exact le_of_tendsto_of_tendsto hL
    (ENNReal.Tendsto.mul hR1 (Or.inr hR2_top) hR2 (Or.inr hR1_top))
    (eventually_atTop.mpr ⟨1, hpow⟩)

end QuasiHermitianPair

end Papers.arxiv_2211_06572

end
