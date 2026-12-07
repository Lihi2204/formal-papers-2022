module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xinxing Wu, Zhiyi Zhu, Chuan Chen, Guanrong
   Chen, Peide Liu, "A Monotonous Intuitionistic Fuzzy TOPSIS Method under General Linear Orders
   via Admissible Distance Measures", arXiv:2206.02567 (v3), https://arxiv.org/abs/2206.02567,
   DOI: https://doi.org/10.1109/TFUZZ.2022.3205435. Original paper copyright (c) 2022 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Logic.ManyValued.Aggregation
public import PaperLib.Logic.ManyValued.IntuitionisticFuzzy.Distance
public import PaperLib.Logic.ManyValued.IntuitionisticFuzzy.Value

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Admissible Linear Orders and Similarity Measures for Intuitionistic Fuzzy Sets

This module formalizes the order structures and admissible similarity axioms from Section 2 of
Wu, Zhu, Chen, Chen, and Liu (`arXiv:2206.02567v3`):

1. **IF-admissible orders** (`IsIFAdmissibleOrder`): linear orders on `IntuitionisticFuzzy.IFV`
   refining Atanassov's partial order `≤`.
2. **Xu–Yager order `leXY`** (`leXY`, `ltXY`, `isIFAdmissibleOrder_leXY`): lexicographic order on
   score and accuracy `(s(α), h(α))`.
3. **Zhang–Xu similarity function and order `leZX`** (`zhangXuL`, `leZX`, `ltZX`,
   `isIFAdmissibleOrder_leZX`): $L(\alpha) = (1 - \nu_\alpha)/((1 - \mu_\alpha) + (1 - \nu_\alpha))$
   and its lexicographic pairing with accuracy `h(α)`.
4. **Aggregation-generated linear orders** (`evalAgg`, `leAgg`, `isIFAdmissibleOrder_leAgg`,
   `linearAgg`, `isIFAdmissibleOrder_leLinearAgg`): general construction of IF-admissible orders
   from pairs of binary aggregation functions `BinaryAggregation`, and the linear family
   $K_\gamma(x, y) = x + \gamma(y - x)$.
5. **Pointwise orders on `AIFS U` and admissible similarity measures** (`PointwiseOrder`,
   `aifsLeXY`, `aifsLeZX`, `aifsLeAgg`, `IsAdmissibleSimilarityWith`, `IsXYAdmissibleSimilarity`):
   pointwise liftings of IFV orders to `AIFS U` and axiomatic admissible similarity measures with
   respect to any order, recovering `IntuitionisticFuzzy.IsAIFSSimilarity` for Atanassov's order.

## Main declarations

- `Papers.arxiv_2206_02567.IsIFAdmissibleOrder`
- `Papers.arxiv_2206_02567.ltXY`, `Papers.arxiv_2206_02567.leXY`,
  `Papers.arxiv_2206_02567.isIFAdmissibleOrder_leXY`
- `Papers.arxiv_2206_02567.zhangXuL`, `Papers.arxiv_2206_02567.ltZX`,
  `Papers.arxiv_2206_02567.leZX`, `Papers.arxiv_2206_02567.isIFAdmissibleOrder_leZX`
- `Papers.arxiv_2206_02567.evalAgg`, `Papers.arxiv_2206_02567.leAgg`,
  `Papers.arxiv_2206_02567.isIFAdmissibleOrder_leAgg`, `Papers.arxiv_2206_02567.linearAgg`,
  `Papers.arxiv_2206_02567.isIFAdmissibleOrder_leLinearAgg`
- `Papers.arxiv_2206_02567.PointwiseOrder`, `Papers.arxiv_2206_02567.aifsLeXY`,
  `Papers.arxiv_2206_02567.IsAdmissibleSimilarityWith`,
  `Papers.arxiv_2206_02567.IsXYAdmissibleSimilarity`

## Source correspondence

All references correspond to `TFS-2022-0555R2.tex`
(`arXiv:2206.02567v3`):

- Section 2, Definition (De Miguel et al. 2016, line 343): `IsIFAdmissibleOrder`.
- Section 2, `\label{de-order(Xu)}` (lines 354–371): `ltXY`, `leXY`, `isIFAdmissibleOrder_leXY`.
- Section 2, Eq. (1) and `\label{de-order(ZX)}` (lines 391–413): `zhangXuL`,
  `zhangXuL_eq_div_one_add_hesitancy`, `zhangXuL_eq_inv_of_nonMem_lt_one`, `ltZX`, `leZX`,
  `isIFAdmissibleOrder_leZX`.
- Section 2, `\label{Prop-Linear-Order}` and linear family $K_\gamma$ (lines 434–456): `evalAgg`,
  `leAgg`, `isIFAdmissibleOrder_leAgg`, `linearAgg`, `continuous_linearAgg`,
  `isSeparatingPair_linearAgg`, `isIFAdmissibleOrder_leLinearAgg`.
- Section 2, `\label{Def-Li-Cheng}`, `\label{Def-Wu-1}`, `\label{Def-Wu-Sim}` (lines 465–509):
  `PointwiseOrder`, `aifsLeXY`, `IsAdmissibleSimilarityWith`, `IsXYAdmissibleSimilarity`,
  `isAdmissibleSimilarityWith_le_iff`, `isAIFSSimilarity_of_isAdmissibleSimilarityWith`.
-/

public section

namespace Papers.arxiv_2206_02567

open IntuitionisticFuzzy

/-- An order `r` on `IFV` is IF-admissible if it is a linear order refining Atanassov's partial
order `≤`. -/
def IsIFAdmissibleOrder (r : IFV → IFV → Prop) : Prop :=
  IsLinearOrder IFV r ∧ ∀ ⦃α β : IFV⦄, α ≤ β → r α β

/-- Unfolding characterization of `IsIFAdmissibleOrder`. -/
@[simp, grind =] lemma isIFAdmissibleOrder_iff {r : IFV → IFV → Prop} :
    IsIFAdmissibleOrder r ↔ IsLinearOrder IFV r ∧ ∀ ⦃α β : IFV⦄, α ≤ β → r α β := by rfl

namespace IsIFAdmissibleOrder

variable {r : IFV → IFV → Prop}

/-- An IF-admissible order is reflexive. -/
theorem refl (hr : IsIFAdmissibleOrder r) (α : IFV) : r α α :=
  hr.1.refl α

/-- An IF-admissible order is transitive. -/
theorem trans (hr : IsIFAdmissibleOrder r) {α β γ : IFV} (h₁ : r α β) (h₂ : r β γ) : r α γ :=
  hr.1.trans α β γ h₁ h₂

/-- An IF-admissible order is antisymmetric. -/
theorem antisymm (hr : IsIFAdmissibleOrder r) {α β : IFV} (h₁ : r α β) (h₂ : r β α) : α = β :=
  hr.1.antisymm α β h₁ h₂

/-- An IF-admissible order is total. -/
theorem total (hr : IsIFAdmissibleOrder r) (α β : IFV) : r α β ∨ r β α :=
  hr.1.total α β

/-- An IF-admissible order refines Atanassov's partial order `≤`. -/
theorem of_le (hr : IsIFAdmissibleOrder r) {α β : IFV} (h : α ≤ β) : r α β :=
  hr.2 h

end IsIFAdmissibleOrder

/-- General lexicographic relation on `IFV` induced by two real-valued evaluators `F` and `G`:
`α ≤_{F,G} β` iff `F α < F β` or `(F α = F β ∧ G α ≤ G β)`. -/
def lexOrder (F G : IFV → ℝ) (α β : IFV) : Prop :=
  F α < F β ∨ (F α = F β ∧ G α ≤ G β)

/-- Unfolding characterization of `lexOrder`. -/
@[simp, grind =] lemma lexOrder_iff (F G : IFV → ℝ) (α β : IFV) :
    lexOrder F G α β ↔ F α < F β ∨ (F α = F β ∧ G α ≤ G β) := by rfl

/-- If `(F, G)` is jointly injective on `IFV`, then `lexOrder F G` is a linear order on `IFV`. -/
theorem isLinearOrder_lexOrder {F G : IFV → ℝ}
    (hinj : ∀ ⦃α β : IFV⦄, F α = F β → G α = G β → α = β) :
    IsLinearOrder IFV (lexOrder F G) where
  refl α := Or.inr ⟨rfl, le_rfl⟩
  trans α β γ h₁ h₂ := by
    simp only [lexOrder_iff] at h₁ h₂ ⊢
    rcases h₁ with h₁ | ⟨hF₁, hG₁⟩ <;> rcases h₂ with h₂ | ⟨hF₂, hG₂⟩
    · exact Or.inl (h₁.trans h₂)
    · exact Or.inl (hF₂ ▸ h₁)
    · exact Or.inl (hF₁.symm ▸ h₂)
    · exact Or.inr ⟨hF₁.trans hF₂, hG₁.trans hG₂⟩
  antisymm α β h₁ h₂ := by
    simp only [lexOrder_iff] at h₁ h₂
    rcases h₁ with h₁ | ⟨hF₁, hG₁⟩ <;> rcases h₂ with h₂ | ⟨hF₂, hG₂⟩
    · exact (lt_asymm h₁ h₂).elim
    · exact (ne_of_lt h₁ hF₂.symm).elim
    · exact (ne_of_lt h₂ hF₁.symm).elim
    · exact hinj hF₁ (le_antisymm hG₁ hG₂)
  total α β := by
    simp only [lexOrder_iff]
    rcases lt_trichotomy (F α) (F β) with h | h | h
    · exact Or.inl (Or.inl h)
    · rcases le_total (G α) (G β) with hg | hg
      · exact Or.inl (Or.inr ⟨h, hg⟩)
      · exact Or.inr (Or.inr ⟨h.symm, hg⟩)
    · exact Or.inr (Or.inl h)

/-- Strict Xu–Yager order `α <_{XY} β` on `IFV`. -/
def ltXY (α β : IFV) : Prop :=
  α.score < β.score ∨ (α.score = β.score ∧ α.accuracy < β.accuracy)

/-- Unfolding characterization of `ltXY`. -/
@[simp, grind =] lemma ltXY_iff {α β : IFV} :
    ltXY α β ↔ α.score < β.score ∨ (α.score = β.score ∧ α.accuracy < β.accuracy) := by rfl

/-- Xu–Yager linear order `α ≤_{XY} β` on `IFV`: `α <_{XY} β ∨ α = β`. -/
def leXY (α β : IFV) : Prop :=
  ltXY α β ∨ α = β

/-- Definitional unfolding of `leXY`. -/
lemma leXY_def (α β : IFV) : leXY α β = (ltXY α β ∨ α = β) := by rfl

/-- Lexicographic characterization of `leXY`. -/
@[simp, grind =] lemma leXY_iff {α β : IFV} :
    leXY α β ↔ α.score < β.score ∨ (α.score = β.score ∧ α.accuracy ≤ β.accuracy) := by
  change (ltXY α β ∨ α = β) ↔ _
  simp only [ltXY_iff]
  constructor
  · rintro ((h | ⟨hs, ha⟩) | rfl)
    · exact Or.inl h
    · exact Or.inr ⟨hs, ha.le⟩
    · exact Or.inr ⟨rfl, le_rfl⟩
  · rintro (h | ⟨hs, ha⟩)
    · exact Or.inl (Or.inl h)
    · rcases eq_or_lt_of_le ha with heq | hlt
      · exact Or.inr (IFV.eq_iff_score_and_accuracy.mpr ⟨hs, heq⟩)
      · exact Or.inl (Or.inr ⟨hs, hlt⟩)

/-- `leXY` coincides with `lexOrder IFV.score IFV.accuracy`. -/
lemma leXY_eq_lexOrder : leXY = lexOrder IFV.score IFV.accuracy := by
  funext α β
  exact propext leXY_iff

/-- Xu–Yager's order `leXY` is an IF-admissible linear order on `IFV`. -/
theorem isIFAdmissibleOrder_leXY : IsIFAdmissibleOrder leXY := by
  rw [isIFAdmissibleOrder_iff, leXY_eq_lexOrder]
  refine ⟨isLinearOrder_lexOrder fun α β hs ha ↦ IFV.eq_iff_score_and_accuracy.mpr ⟨hs, ha⟩, ?_⟩
  intro α β hle
  rcases eq_or_lt_of_le hle with rfl | hlt
  · exact Or.inr ⟨rfl, le_rfl⟩
  · exact Or.inl (IFV.score_strictMono hlt)

/-- Zhang–Xu similarity function (L-value)
`L(α) = (1 - ν_α) / ((1 - μ_α) + (1 - ν_α))` on `IFV`. -/
noncomputable def zhangXuL (α : IFV) : ℝ :=
  (1 - α.nonMem) / ((1 - α.mem) + (1 - α.nonMem))

/-- Definitional unfolding of `zhangXuL`. -/
lemma zhangXuL_def (α : IFV) :
    zhangXuL α = (1 - α.nonMem) / ((1 - α.mem) + (1 - α.nonMem)) := by rfl

/-- Evaluation of `zhangXuL`. -/
@[simp, grind =] lemma zhangXuL_apply (α : IFV) :
    zhangXuL α = (1 - α.nonMem) / ((1 - α.mem) + (1 - α.nonMem)) := by rfl

/-- The denominator `(1 - μ_α) + (1 - ν_α)` of `zhangXuL α` is at least `1` (hence positive). -/
private lemma one_le_zhangXuL_denom (α : IFV) : 1 ≤ (1 - α.mem) + (1 - α.nonMem) := by
  linarith [α.mem_add_nonMem_le_one]

/-- Alternative form of `zhangXuL` in terms of hesitancy: `L(α) = (1 - ν_α) / (1 + π_α)`. -/
theorem zhangXuL_eq_div_one_add_hesitancy (α : IFV) :
    zhangXuL α = (1 - α.nonMem) / (1 + α.hesitancy) := by
  rw [zhangXuL_apply, IFV.hesitancy_apply]
  congr 1
  ring

/-- When `ν_α < 1`, `L(α) = 1 / ((1 - μ_α) / (1 - ν_α) + 1)`. -/
theorem zhangXuL_eq_inv_of_nonMem_lt_one {α : IFV} (h : α.nonMem < 1) :
    zhangXuL α = 1 / ((1 - α.mem) / (1 - α.nonMem) + 1) := by
  rw [zhangXuL_apply]
  have hpos : 0 < 1 - α.nonMem := by linarith
  have hden : 0 < (1 - α.mem) + (1 - α.nonMem) :=
    lt_of_lt_of_le zero_lt_one (one_le_zhangXuL_denom α)
  field_simp [hpos.ne', hden.ne']

/-- `zhangXuL α` lies in `[0, 1]`. -/
theorem zhangXuL_mem_Icc (α : IFV) : zhangXuL α ∈ Set.Icc (0 : ℝ) 1 := by
  rw [zhangXuL_apply]
  have hden : 0 < (1 - α.mem) + (1 - α.nonMem) :=
    lt_of_lt_of_le zero_lt_one (one_le_zhangXuL_denom α)
  refine ⟨div_nonneg (by linarith [α.nonMem_le_one]) hden.le, ?_⟩
  rw [div_le_one hden]
  linarith [α.mem_le_one]

/-- The absolute difference of two Zhang–Xu L-values is at most `1`. -/
theorem abs_zhangXuL_sub_le_one (α β : IFV) : |zhangXuL α - zhangXuL β| ≤ 1 := by
  have hα := zhangXuL_mem_Icc α
  have hβ := zhangXuL_mem_Icc β
  rw [abs_le]
  exact ⟨by linarith [hα.1, hβ.2], by linarith [hα.2, hβ.1]⟩

/-- `zhangXuL α = 0` if and only if `α = ⊥ = ⟨0, 1⟩`. -/
theorem zhangXuL_eq_zero_iff {α : IFV} : zhangXuL α = 0 ↔ α = ⊥ := by
  rw [zhangXuL_apply]
  have hden : (1 - α.mem) + (1 - α.nonMem) ≠ 0 :=
    (lt_of_lt_of_le zero_lt_one (one_le_zhangXuL_denom α)).ne'
  rw [div_eq_zero_iff]
  constructor
  · rintro (h | h)
    · exact IFV.eq_bot_iff_nonMem_eq_one.mpr (by linarith)
    · exact (hden h).elim
  · rintro rfl
    left
    simp

/-- `zhangXuL α = 1` if and only if `α = ⊤ = ⟨1, 0⟩`. -/
theorem zhangXuL_eq_one_iff {α : IFV} : zhangXuL α = 1 ↔ α = ⊤ := by
  rw [zhangXuL_apply]
  have hden : (1 - α.mem) + (1 - α.nonMem) ≠ 0 :=
    (lt_of_lt_of_le zero_lt_one (one_le_zhangXuL_denom α)).ne'
  rw [div_eq_one_iff_eq hden]
  constructor
  · intro h
    exact IFV.eq_top_iff_mem_eq_one.mpr (by linarith)
  · rintro rfl
    simp

/-- Two IFVs coincide if and only if their Zhang–Xu L-values and accuracy degrees coincide. -/
theorem eq_iff_zhangXuL_and_accuracy {α β : IFV} :
    α = β ↔ zhangXuL α = zhangXuL β ∧ α.accuracy = β.accuracy := by
  constructor
  · rintro rfl
    exact ⟨rfl, rfl⟩
  · rintro ⟨hL, ha⟩
    rw [zhangXuL_eq_div_one_add_hesitancy, zhangXuL_eq_div_one_add_hesitancy] at hL
    simp only [IFV.accuracy_apply] at ha
    have hπ : α.hesitancy = β.hesitancy := by
      simp only [IFV.hesitancy_apply]
      linarith
    have hden : 1 + β.hesitancy ≠ 0 := by linarith [β.hesitancy_nonneg]
    rw [hπ] at hL
    have hν : 1 - α.nonMem = 1 - β.nonMem := (div_left_inj₀ hden).mp hL
    ext <;> linarith

/-- The Zhang–Xu L-value is strictly increasing under Atanassov's partial order. -/
theorem zhangXuL_strictMono : StrictMono zhangXuL := by
  intro α β hlt
  have hle : α ≤ β := le_of_lt hlt
  have hne : α ≠ β := ne_of_lt hlt
  rw [zhangXuL_apply, zhangXuL_apply]
  have hdα : 0 < (1 - α.mem) + (1 - α.nonMem) :=
    lt_of_lt_of_le zero_lt_one (one_le_zhangXuL_denom α)
  have hdβ : 0 < (1 - β.mem) + (1 - β.nonMem) :=
    lt_of_lt_of_le zero_lt_one (one_le_zhangXuL_denom β)
  rw [div_lt_div_iff₀ hdα hdβ]
  have hμ : 1 - β.mem ≤ 1 - α.mem := by linarith [hle.1]
  have hν : 1 - α.nonMem ≤ 1 - β.nonMem := by linarith [hle.2]
  have h1 : 0 ≤ 1 - α.nonMem := by linarith [α.nonMem_le_one]
  have h2 : 0 ≤ 1 - β.mem := by linarith [β.mem_le_one]
  have h3 : 0 ≤ 1 - α.mem := by linarith [α.mem_le_one]
  have h4 : 0 ≤ 1 - β.nonMem := by linarith [β.nonMem_le_one]
  have hprod : (1 - α.nonMem) * (1 - β.mem) < (1 - β.nonMem) * (1 - α.mem) := by
    by_cases hμeq : α.mem = β.mem
    · have hνlt : β.nonMem < α.nonMem := lt_of_le_of_ne hle.2 fun heq ↦
        hne (IFV.ext hμeq heq.symm)
      have hαm : 0 < 1 - α.mem := by
        by_contra h0
        push Not at h0
        have h1' : α.mem = 1 := le_antisymm α.mem_le_one (by linarith)
        have h2' : α.nonMem = 0 := by linarith [α.nonMem_nonneg, α.mem_add_nonMem_le_one]
        linarith [β.nonMem_nonneg]
      rw [← hμeq]
      exact mul_lt_mul_of_pos_right (by linarith) hαm
    · have hμlt : α.mem < β.mem := lt_of_le_of_ne hle.1 hμeq
      by_cases hν1 : α.nonMem = 1
      · have hαm0 : α.mem = 0 := by linarith [α.mem_nonneg, α.mem_add_nonMem_le_one]
        have hβν : β.nonMem < 1 := by linarith [β.mem_add_nonMem_le_one]
        nlinarith
      · have hαn : 0 < 1 - α.nonMem := by
          have := α.nonMem_le_one
          exact sub_pos.mpr (lt_of_le_of_ne this hν1)
        have hmid : (1 - α.nonMem) * (1 - β.mem) < (1 - α.nonMem) * (1 - α.mem) :=
          mul_lt_mul_of_pos_left (by linarith) hαn
        have hmid2 : (1 - α.nonMem) * (1 - α.mem) ≤ (1 - β.nonMem) * (1 - α.mem) :=
          mul_le_mul_of_nonneg_right hν h3
        exact lt_of_lt_of_le hmid hmid2
  nlinarith

/-- Strict Zhang–Xu order `α <_{ZX} β` on `IFV`. -/
def ltZX (α β : IFV) : Prop :=
  zhangXuL α < zhangXuL β ∨ (zhangXuL α = zhangXuL β ∧ α.accuracy < β.accuracy)

/-- Unfolding characterization of `ltZX`. -/
@[simp, grind =] lemma ltZX_iff {α β : IFV} :
    ltZX α β ↔ zhangXuL α < zhangXuL β ∨ (zhangXuL α = zhangXuL β ∧ α.accuracy < β.accuracy) := by
  rfl

/-- Zhang–Xu linear order `α ≤_{ZX} β` on `IFV`: `α <_{ZX} β ∨ α = β`. -/
def leZX (α β : IFV) : Prop :=
  ltZX α β ∨ α = β

/-- Definitional unfolding of `leZX`. -/
lemma leZX_def (α β : IFV) : leZX α β = (ltZX α β ∨ α = β) := by rfl

/-- Lexicographic characterization of `leZX`. -/
@[simp, grind =] lemma leZX_iff {α β : IFV} :
    leZX α β ↔ zhangXuL α < zhangXuL β ∨ (zhangXuL α = zhangXuL β ∧ α.accuracy ≤ β.accuracy) := by
  change (ltZX α β ∨ α = β) ↔ _
  simp only [ltZX_iff]
  constructor
  · rintro ((h | ⟨hL, ha⟩) | rfl)
    · exact Or.inl h
    · exact Or.inr ⟨hL, ha.le⟩
    · exact Or.inr ⟨rfl, le_rfl⟩
  · rintro (h | ⟨hL, ha⟩)
    · exact Or.inl (Or.inl h)
    · rcases eq_or_lt_of_le ha with heq | hlt
      · exact Or.inr (eq_iff_zhangXuL_and_accuracy.mpr ⟨hL, heq⟩)
      · exact Or.inl (Or.inr ⟨hL, hlt⟩)

/-- `leZX` coincides with `lexOrder zhangXuL IFV.accuracy`. -/
lemma leZX_eq_lexOrder : leZX = lexOrder zhangXuL IFV.accuracy := by
  funext α β
  exact propext leZX_iff

/-- Zhang–Xu's order `leZX` is an IF-admissible linear order on `IFV`. -/
theorem isIFAdmissibleOrder_leZX : IsIFAdmissibleOrder leZX := by
  rw [isIFAdmissibleOrder_iff, leZX_eq_lexOrder]
  refine ⟨isLinearOrder_lexOrder fun α β hL ha ↦ eq_iff_zhangXuL_and_accuracy.mpr ⟨hL, ha⟩, ?_⟩
  intro α β hle
  rcases eq_or_lt_of_le hle with rfl | hlt
  · exact Or.inr ⟨rfl, le_rfl⟩
  · exact Or.inl (zhangXuL_strictMono hlt)

/-- Evaluation `Ā(α) = A(μ_α, 1 - ν_α) ∈ [0, 1]` of a binary aggregation function `A` on an IFV
`α`. -/
def evalAgg (A : BinaryAggregation) (α : IFV) : unitInterval :=
  A α.memUnit α.oneSubNonMemUnit

/-- Definitional unfolding of `evalAgg`. -/
lemma evalAgg_def (A : BinaryAggregation) (α : IFV) :
    evalAgg A α = A α.memUnit α.oneSubNonMemUnit := by rfl

/-- Evaluation of `evalAgg`. -/
@[simp, grind =] lemma evalAgg_apply (A : BinaryAggregation) (α : IFV) :
    evalAgg A α = A α.memUnit α.oneSubNonMemUnit := by rfl

/-- `evalAgg A ⊥ = 0` for every binary aggregation function `A`. -/
theorem evalAgg_bot (A : BinaryAggregation) : evalAgg A ⊥ = 0 := by
  simp only [evalAgg_apply, IFV.memUnit_bot, IFV.oneSubNonMemUnit_bot,
    BinaryAggregation.map_zero_zero]

/-- `evalAgg A ⊤ = 1` for every binary aggregation function `A`. -/
theorem evalAgg_top (A : BinaryAggregation) : evalAgg A ⊤ = 1 := by
  simp only [evalAgg_apply, IFV.memUnit_top, IFV.oneSubNonMemUnit_top,
    BinaryAggregation.map_one_one]

/-- `evalAgg A` is monotone with respect to Atanassov's partial order `≤`. -/
theorem evalAgg_mono (A : BinaryAggregation) : Monotone (evalAgg A) := by
  intro α β hle
  simp only [evalAgg_apply]
  have h1 : α.memUnit ≤ β.memUnit := by
    apply Subtype.coe_le_coe.mp
    simp only [IFV.coe_memUnit]
    exact hle.1
  have h2 : α.oneSubNonMemUnit ≤ β.oneSubNonMemUnit := by
    apply Subtype.coe_le_coe.mp
    simp only [IFV.coe_oneSubNonMemUnit]
    linarith [hle.2]
  exact A.mono h1 h2

/-- The absolute difference of two real-valued evaluations `(evalAgg A α : ℝ)` is at most `1`. -/
theorem abs_evalAgg_sub_le_one (A : BinaryAggregation) (α β : IFV) :
    |(evalAgg A α : ℝ) - (evalAgg A β : ℝ)| ≤ 1 := by
  have hα := (evalAgg A α).2
  have hβ := (evalAgg A β).2
  rw [abs_le]
  exact ⟨by linarith [hα.1, hβ.2], by linarith [hα.2, hβ.1]⟩

/-- Aggregation-generated linear order `≤_{A,B}` on `IFV`:
`α ≤_{A,B} β` iff `Ā(α) < Ā(β)` or `(Ā(α) = Ā(β) ∧ B̄(α) ≤ B̄(β))`. -/
def leAgg (A B : BinaryAggregation) (α β : IFV) : Prop :=
  evalAgg A α < evalAgg A β ∨ (evalAgg A α = evalAgg A β ∧ evalAgg B α ≤ evalAgg B β)

/-- Unfolding characterization of `leAgg`. -/
@[simp, grind =] lemma leAgg_iff (A B : BinaryAggregation) (α β : IFV) :
    leAgg A B α β ↔
      evalAgg A α < evalAgg A β ∨ (evalAgg A α = evalAgg A β ∧ evalAgg B α ≤ evalAgg B β) := by
  rfl

/-- `leAgg A B` coincides with `lexOrder` on real-valued evaluations of `evalAgg A` and
`evalAgg B`. -/
lemma leAgg_eq_lexOrder (A B : BinaryAggregation) :
    leAgg A B = lexOrder (fun α ↦ (evalAgg A α : ℝ)) (fun α ↦ (evalAgg B α : ℝ)) := by
  funext α β
  apply propext
  simp only [leAgg_iff, lexOrder_iff, Subtype.coe_lt_coe, Subtype.coe_inj, Subtype.coe_le_coe]

/-- Joint injectivity of a pair of binary aggregation functions `(A, B)` on `[0, 1]²`. -/
def IsSeparatingPair (A B : BinaryAggregation) : Prop :=
  ∀ ⦃x₁ y₁ x₂ y₂ : unitInterval⦄, A x₁ y₁ = A x₂ y₂ → B x₁ y₁ = B x₂ y₂ → x₁ = x₂ ∧ y₁ = y₂

/-- Unfolding characterization of `IsSeparatingPair`. -/
@[simp, grind =] lemma isSeparatingPair_iff {A B : BinaryAggregation} :
    IsSeparatingPair A B ↔
      ∀ ⦃x₁ y₁ x₂ y₂ : unitInterval⦄,
        A x₁ y₁ = A x₂ y₂ → B x₁ y₁ = B x₂ y₂ → x₁ = x₂ ∧ y₁ = y₂ := by rfl

/-- Joint injectivity of `(A, B)` transfers to `(evalAgg A, evalAgg B)` on `IFV`. -/
theorem eq_of_evalAgg_eq {A B : BinaryAggregation} (hAB : IsSeparatingPair A B) {α β : IFV}
    (hA : evalAgg A α = evalAgg A β) (hB : evalAgg B α = evalAgg B β) : α = β := by
  have ⟨hx, hy⟩ := hAB hA hB
  have h1 : α.mem = β.mem := by simpa only [IFV.coe_memUnit] using congr_arg Subtype.val hx
  have h2 : 1 - α.nonMem = 1 - β.nonMem := by
    simpa only [IFV.coe_oneSubNonMemUnit] using congr_arg Subtype.val hy
  exact IFV.ext h1 (by linarith)

/-- Proposition (`\label{Prop-Linear-Order}`): if `A` and `B` are binary aggregation functions
forming a separating pair on `[0, 1]²`, then `leAgg A B` is an IF-admissible linear order on
`IFV` (continuity of `A` and `B` is not required for this order-theoretic result). -/
theorem isIFAdmissibleOrder_leAgg {A B : BinaryAggregation} (hAB : IsSeparatingPair A B) :
    IsIFAdmissibleOrder (leAgg A B) := by
  rw [isIFAdmissibleOrder_iff, leAgg_eq_lexOrder]
  refine ⟨isLinearOrder_lexOrder fun α β hA hB ↦
    eq_of_evalAgg_eq hAB (Subtype.ext hA) (Subtype.ext hB), ?_⟩
  intro α β hle
  have hA : (evalAgg A α : ℝ) ≤ (evalAgg A β : ℝ) := Subtype.coe_le_coe.mpr (evalAgg_mono A hle)
  have hB : (evalAgg B α : ℝ) ≤ (evalAgg B β : ℝ) := Subtype.coe_le_coe.mpr (evalAgg_mono B hle)
  rcases eq_or_lt_of_le hA with heq | hlt
  · exact Or.inr ⟨heq, hB⟩
  · exact Or.inl hlt

/-- The linear convex-combination aggregation function `K_γ(x, y) = x + γ (y - x)` for
`γ ∈ [0, 1]`. -/
def linearAgg (γ : unitInterval) : BinaryAggregation where
  toFun x y :=
    ⟨(x : ℝ) + (γ : ℝ) * ((y : ℝ) - (x : ℝ)),
      ⟨by
        have h1 : 0 ≤ (1 - (γ : ℝ)) * (x : ℝ) := mul_nonneg (by linarith [γ.2.2]) x.2.1
        have h2 : 0 ≤ (γ : ℝ) * (y : ℝ) := mul_nonneg γ.2.1 y.2.1
        linarith,
       by
        have h1 : (1 - (γ : ℝ)) * (x : ℝ) ≤ 1 - (γ : ℝ) :=
          mul_le_of_le_one_right (by linarith [γ.2.2]) x.2.2
        have h2 : (γ : ℝ) * (y : ℝ) ≤ (γ : ℝ) := mul_le_of_le_one_right γ.2.1 y.2.2
        linarith⟩⟩
  map_zero_zero' := Subtype.ext (by simp)
  map_one_one' := Subtype.ext (by simp)
  mono' x₁ x₂ y₁ y₂ hx hy := by
    apply Subtype.coe_le_coe.mp
    have hx' : (x₁ : ℝ) ≤ (x₂ : ℝ) := hx
    have hy' : (y₁ : ℝ) ≤ (y₂ : ℝ) := hy
    have h1 : (1 - (γ : ℝ)) * (x₁ : ℝ) ≤ (1 - (γ : ℝ)) * (x₂ : ℝ) :=
      mul_le_mul_of_nonneg_left hx' (by linarith [γ.2.2])
    have h2 : (γ : ℝ) * (y₁ : ℝ) ≤ (γ : ℝ) * (y₂ : ℝ) :=
      mul_le_mul_of_nonneg_left hy' γ.2.1
    linarith

/-- Real coercion of `linearAgg γ x y` equals `x + γ (y - x)`. -/
@[simp, grind =] lemma coe_linearAgg_apply (γ x y : unitInterval) :
    (linearAgg γ x y : ℝ) = (x : ℝ) + (γ : ℝ) * ((y : ℝ) - (x : ℝ)) := by rfl

/-- Real value of `evalAgg (linearAgg γ) α`: `(1 - γ) μ_α + γ (1 - ν_α)`. -/
theorem coe_evalAgg_linearAgg (γ : unitInterval) (α : IFV) :
    (evalAgg (linearAgg γ) α : ℝ) = (1 - (γ : ℝ)) * α.mem + (γ : ℝ) * (1 - α.nonMem) := by
  simp only [evalAgg_apply, coe_linearAgg_apply, IFV.coe_memUnit, IFV.coe_oneSubNonMemUnit]
  ring

/-- Difference identity `K̄_γ(α) - K̄_γ(β) = (1 - γ)(μ_α - μ_β) - γ(ν_α - ν_β)`. -/
theorem coe_evalAgg_linearAgg_sub (γ : unitInterval) (α β : IFV) :
    (evalAgg (linearAgg γ) α : ℝ) - (evalAgg (linearAgg γ) β : ℝ) =
      (1 - (γ : ℝ)) * (α.mem - β.mem) - (γ : ℝ) * (α.nonMem - β.nonMem) := by
  rw [coe_evalAgg_linearAgg, coe_evalAgg_linearAgg]
  ring

/-- `linearAgg γ` is continuous as a function `unitInterval × unitInterval → unitInterval`. -/
theorem continuous_linearAgg (γ : unitInterval) :
    Continuous (fun p : unitInterval × unitInterval ↦ linearAgg γ p.1 p.2) := by
  rw [continuous_induced_rng]
  change Continuous (fun p : unitInterval × unitInterval ↦ (linearAgg γ p.1 p.2 : ℝ))
  have h1 : Continuous (fun p : unitInterval × unitInterval ↦ (p.1 : ℝ)) :=
    continuous_subtype_val.comp continuous_fst
  have h2 : Continuous (fun p : unitInterval × unitInterval ↦ (p.2 : ℝ)) :=
    continuous_subtype_val.comp continuous_snd
  have heq : (fun p : unitInterval × unitInterval ↦ (linearAgg γ p.1 p.2 : ℝ)) =
      fun p ↦ (p.1 : ℝ) + (γ : ℝ) * ((p.2 : ℝ) - (p.1 : ℝ)) :=
    funext fun p ↦ coe_linearAgg_apply γ p.1 p.2
  rw [heq]
  exact h1.add (continuous_const.mul (h2.sub h1))

/-- For distinct `γ₁ ≠ γ₂` in `[0, 1]`, `(K_{γ₁}, K_{γ₂})` is a separating pair on `[0, 1]²`. -/
theorem isSeparatingPair_linearAgg {γ₁ γ₂ : unitInterval} (hne : γ₁ ≠ γ₂) :
    IsSeparatingPair (linearAgg γ₁) (linearAgg γ₂) := by
  intro x₁ y₁ x₂ y₂ h1 h2
  have h1' : (x₁ : ℝ) + (γ₁ : ℝ) * ((y₁ : ℝ) - (x₁ : ℝ)) =
      (x₂ : ℝ) + (γ₁ : ℝ) * ((y₂ : ℝ) - (x₂ : ℝ)) := congr_arg Subtype.val h1
  have h2' : (x₁ : ℝ) + (γ₂ : ℝ) * ((y₁ : ℝ) - (x₁ : ℝ)) =
      (x₂ : ℝ) + (γ₂ : ℝ) * ((y₂ : ℝ) - (x₂ : ℝ)) := congr_arg Subtype.val h2
  have hγne : (γ₁ : ℝ) - (γ₂ : ℝ) ≠ 0 := sub_ne_zero.mpr fun h ↦ hne (Subtype.ext h)
  have hdiff : ((γ₁ : ℝ) - (γ₂ : ℝ)) * (((y₁ : ℝ) - (x₁ : ℝ)) - ((y₂ : ℝ) - (x₂ : ℝ))) = 0 := by
    linarith
  have hyx : (y₁ : ℝ) - (x₁ : ℝ) = (y₂ : ℝ) - (x₂ : ℝ) :=
    sub_eq_zero.mp ((mul_eq_zero.mp hdiff).resolve_left hγne)
  have hx : (x₁ : ℝ) = (x₂ : ℝ) := by rw [hyx] at h1'; linarith
  have hy : (y₁ : ℝ) = (y₂ : ℝ) := by linarith
  exact ⟨Subtype.ext hx, Subtype.ext hy⟩

/-- For distinct `γ₁ ≠ γ₂` in `[0, 1]`, `leAgg (linearAgg γ₁) (linearAgg γ₂)` is an IF-admissible
linear order on `IFV`. -/
theorem isIFAdmissibleOrder_leLinearAgg {γ₁ γ₂ : unitInterval} (hne : γ₁ ≠ γ₂) :
    IsIFAdmissibleOrder (leAgg (linearAgg γ₁) (linearAgg γ₂)) :=
  isIFAdmissibleOrder_leAgg (isSeparatingPair_linearAgg hne)

/-- For `0 < γ < 1`, `K̄_γ(α) = 0` if and only if `α = ⊥ = ⟨0, 1⟩`. -/
theorem evalAgg_linearAgg_eq_zero_iff {γ : unitInterval} (hγ0 : 0 < (γ : ℝ)) (hγ1 : (γ : ℝ) < 1)
    {α : IFV} : evalAgg (linearAgg γ) α = 0 ↔ α = ⊥ := by
  constructor
  · intro h
    have hval : (1 - (γ : ℝ)) * α.mem + (γ : ℝ) * (1 - α.nonMem) = 0 := by
      have := congr_arg Subtype.val h
      rwa [coe_evalAgg_linearAgg] at this
    have ht1 : 0 ≤ (1 - (γ : ℝ)) * α.mem := mul_nonneg (by linarith) α.mem_nonneg
    have ht2 : 0 ≤ (γ : ℝ) * (1 - α.nonMem) := mul_nonneg hγ0.le (by linarith [α.nonMem_le_one])
    have hμ0 : α.mem = 0 := by nlinarith
    have hν1 : α.nonMem = 1 := by nlinarith
    exact IFV.eq_bot_iff_nonMem_eq_one.mpr hν1
  · rintro rfl
    exact evalAgg_bot (linearAgg γ)

/-- For `0 < γ < 1`, `K̄_γ(α) = 1` if and only if `α = ⊤ = ⟨1, 0⟩`. -/
theorem evalAgg_linearAgg_eq_one_iff {γ : unitInterval} (hγ0 : 0 < (γ : ℝ)) (hγ1 : (γ : ℝ) < 1)
    {α : IFV} : evalAgg (linearAgg γ) α = 1 ↔ α = ⊤ := by
  constructor
  · intro h
    have hval : (1 - (γ : ℝ)) * α.mem + (γ : ℝ) * (1 - α.nonMem) = 1 := by
      have := congr_arg Subtype.val h
      rwa [coe_evalAgg_linearAgg] at this
    have ht1 : (1 - (γ : ℝ)) * α.mem ≤ 1 - (γ : ℝ) :=
      mul_le_of_le_one_right (by linarith) α.mem_le_one
    have ht2 : (γ : ℝ) * (1 - α.nonMem) ≤ (γ : ℝ) :=
      mul_le_of_le_one_right hγ0.le (by linarith [α.nonMem_nonneg])
    have hμ1 : α.mem = 1 := by nlinarith
    exact IFV.eq_top_iff_mem_eq_one.mpr hμ1
  · rintro rfl
    exact evalAgg_top (linearAgg γ)

/-- Pointwise lifting of an order `r` on `IFV` to `AIFS U`:
`PointwiseOrder r I₁ I₂ ↔ ∀ u, r (ofAIFS I₁ u) (ofAIFS I₂ u)`. -/
def PointwiseOrder {U : Type*} (r : IFV → IFV → Prop) (I₁ I₂ : AIFS U) : Prop :=
  ∀ u, r (IFV.ofAIFS I₁ u) (IFV.ofAIFS I₂ u)

/-- Unfolding characterization of `PointwiseOrder`. -/
@[simp, grind =] lemma pointwiseOrder_iff {U : Type*} {r : IFV → IFV → Prop} {I₁ I₂ : AIFS U} :
    PointwiseOrder r I₁ I₂ ↔ ∀ u, r (IFV.ofAIFS I₁ u) (IFV.ofAIFS I₂ u) := by rfl

/-- Pointwise Xu–Yager order `I₁ ≤_{XY} I₂` on `AIFS U` (`\label{Def-Wu-1}`). -/
def aifsLeXY {U : Type*} (I₁ I₂ : AIFS U) : Prop :=
  PointwiseOrder leXY I₁ I₂

/-- Unfolding characterization of `aifsLeXY`. -/
@[simp, grind =] lemma aifsLeXY_iff {U : Type*} {I₁ I₂ : AIFS U} :
    aifsLeXY I₁ I₂ ↔ ∀ u, leXY (IFV.ofAIFS I₁ u) (IFV.ofAIFS I₂ u) := by rfl

/-- Pointwise Zhang–Xu order `I₁ ≤_{ZX} I₂` on `AIFS U`. -/
def aifsLeZX {U : Type*} (I₁ I₂ : AIFS U) : Prop :=
  PointwiseOrder leZX I₁ I₂

/-- Unfolding characterization of `aifsLeZX`. -/
@[simp, grind =] lemma aifsLeZX_iff {U : Type*} {I₁ I₂ : AIFS U} :
    aifsLeZX I₁ I₂ ↔ ∀ u, leZX (IFV.ofAIFS I₁ u) (IFV.ofAIFS I₂ u) := by rfl

/-- Pointwise aggregation-generated order `I₁ ≤_{A,B} I₂` on `AIFS U`. -/
def aifsLeAgg {U : Type*} (A B : BinaryAggregation) (I₁ I₂ : AIFS U) : Prop :=
  PointwiseOrder (leAgg A B) I₁ I₂

/-- Unfolding characterization of `aifsLeAgg`. -/
@[simp, grind =] lemma aifsLeAgg_iff {U : Type*} {A B : BinaryAggregation} {I₁ I₂ : AIFS U} :
    aifsLeAgg A B I₁ I₂ ↔ ∀ u, leAgg A B (IFV.ofAIFS I₁ u) (IFV.ofAIFS I₂ u) := by rfl

/-- Axiomatic admissible similarity measure with respect to an order `R` on `AIFS U`
(generalizing `\label{Def-Li-Cheng}` and `\label{Def-Wu-Sim}`): satisfies (S1)–(S3) and chain
antitonicity `(S4')` along `R`. -/
def IsAdmissibleSimilarityWith {U : Type*} (R : AIFS U → AIFS U → Prop)
    (S : AIFS U → AIFS U → ℝ) : Prop :=
  (∀ I₁ I₂, 0 ≤ S I₁ I₂ ∧ S I₁ I₂ ≤ 1) ∧
  (∀ I₁ I₂, S I₁ I₂ = 1 ↔ I₁ = I₂) ∧
  (∀ I₁ I₂, S I₁ I₂ = S I₂ I₁) ∧
  (∀ I₁ I₂ I₃, R I₁ I₂ → R I₂ I₃ → S I₁ I₃ ≤ S I₁ I₂ ∧ S I₁ I₃ ≤ S I₂ I₃)

/-- Unfolding characterization of `IsAdmissibleSimilarityWith`. -/
@[simp, grind =] lemma isAdmissibleSimilarityWith_iff {U : Type*} {R : AIFS U → AIFS U → Prop}
    {S : AIFS U → AIFS U → ℝ} :
    IsAdmissibleSimilarityWith R S ↔
      (∀ I₁ I₂, 0 ≤ S I₁ I₂ ∧ S I₁ I₂ ≤ 1) ∧
      (∀ I₁ I₂, S I₁ I₂ = 1 ↔ I₁ = I₂) ∧
      (∀ I₁ I₂, S I₁ I₂ = S I₂ I₁) ∧
      (∀ I₁ I₂ I₃, R I₁ I₂ → R I₂ I₃ → S I₁ I₃ ≤ S I₁ I₂ ∧ S I₁ I₃ ≤ S I₂ I₃) := by rfl

/-- Admissible similarity measure with Xu–Yager's order `≤_{XY}` (`\label{Def-Wu-Sim}`). -/
def IsXYAdmissibleSimilarity {U : Type*} (S : AIFS U → AIFS U → ℝ) : Prop :=
  IsAdmissibleSimilarityWith aifsLeXY S

/-- Unfolding characterization of `IsXYAdmissibleSimilarity`. -/
@[simp, grind =] lemma isXYAdmissibleSimilarity_iff {U : Type*} {S : AIFS U → AIFS U → ℝ} :
    IsXYAdmissibleSimilarity S ↔ IsAdmissibleSimilarityWith aifsLeXY S := by rfl

/-- Admissible similarity with Atanassov's order `≤` coincides with
`IntuitionisticFuzzy.IsAIFSSimilarity` (`\label{Def-Li-Cheng}`). -/
theorem isAdmissibleSimilarityWith_le_iff {U : Type*} {S : AIFS U → AIFS U → ℝ} :
    IsAdmissibleSimilarityWith (· ≤ ·) S ↔ IsAIFSSimilarity S := by
  simp only [isAdmissibleSimilarityWith_iff, isAIFSSimilarity_iff]

/-- Every admissible similarity measure with respect to the pointwise lifting of an IF-admissible
order `r` is also an admissible similarity measure with respect to Atanassov's partial order
(`IsAIFSSimilarity`). -/
theorem isAIFSSimilarity_of_isAdmissibleSimilarityWith {U : Type*} {r : IFV → IFV → Prop}
    (hr : IsIFAdmissibleOrder r) {S : AIFS U → AIFS U → ℝ}
    (hS : IsAdmissibleSimilarityWith (PointwiseOrder r) S) : IsAIFSSimilarity S := by
  rcases hS with ⟨h1, h2, h3, h4⟩
  refine ⟨h1, h2, h3, fun I₁ I₂ I₃ h12 h23 ↦ h4 I₁ I₂ I₃ ?_ ?_⟩
  · intro u
    exact hr.of_le (IFV.le_iff.mpr (by simpa only [IFV.mem_ofAIFS, IFV.nonMem_ofAIFS] using h12 u))
  · intro u
    exact hr.of_le (IFV.le_iff.mpr (by simpa only [IFV.mem_ofAIFS, IFV.nonMem_ofAIFS] using h23 u))

end Papers.arxiv_2206_02567
