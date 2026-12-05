module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jake Ryland Williams, Hunter Scott
   Heidenreich, "To Know by the Company Words Keep and What Else Lies in the Vicinity",
   arXiv:2205.00148 (v1), https://arxiv.org/abs/2205.00148. Original paper copyright (c) 2022
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2205_00148.CoOccurrenceIFM
public import Mathlib.Analysis.InnerProductSpace.Defs
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Fintype.Basic

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# GloVe Co-Occurrence Factorizations and the Frequency-Ratios Property

Formalizes the GloVe weighted least-squares objective, clamped (`κ ∈ {0, 1}`) co-occurrence
matrix factorizations, the frequency-ratios property (FRP), and their exact consequences under the
Independent Frequencies Model (IFM) from Section 4.2 of Williams and Heidenreich
(`arXiv:2205.00148v1`).

## Main declarations

- `Papers.arxiv_2205_00148.gloveLoss`: GloVe weighted least-squares loss over positive
  co-occurrence entries `F_{t,s} > 0`.
- `Papers.arxiv_2205_00148.gloveLoss_nonneg` and
  `Papers.arxiv_2205_00148.gloveLoss_eq_zero_iff`: nonnegativity of `gloveLoss` and exact
  zero-loss factorization characterization.
- `Papers.arxiv_2205_00148.IsClampedGloveFactorization`: clamped GloVe matrix factorization
  `log F_{t,s} = ⟨u_t, v_s⟩ + κ (a_t + b_s)`.
- `Papers.arxiv_2205_00148.HasLeftFreqRatiosProp` and
  `Papers.arxiv_2205_00148.HasRightFreqRatiosProp`: left and right frequency-ratios
  properties.
- `Papers.arxiv_2205_00148.clamped_glove_ifm_left_diff`,
  `Papers.arxiv_2205_00148.clamped_glove_ifm_right_diff`, and
  `Papers.arxiv_2205_00148.clamped_glove_ifm_semantic_equiv`: constant difference action
  `log (f_t / f_s)` and semantic equivalence of equal-ratio pairs under clamped GloVe (`κ = 0`)
  and the IFM.
- `Papers.arxiv_2205_00148.unclamped_glove_ideal_pmi_zero`: vanishing inner products and
  differences under un-clamped GloVe (`κ = 1`) when biases converge to shifted log-marginals.
- `Papers.arxiv_2205_00148.unclamped_glove_power_law_left_frp`,
  `Papers.arxiv_2205_00148.unclamped_glove_power_law_right_frp`, and
  `Papers.arxiv_2205_00148.unclamped_glove_power_law_frp`: `(γ - 1)`-scaled frequency-ratios
  property under power-law bias scaling `e^{a_t} = c₁ (f^m_t)^γ`, `e^{b_s} = c₂ (f^m_s)^γ`.
- `Papers.arxiv_2205_00148.exists_clamped_glove_ifm_model` and
  `Papers.arxiv_2205_00148.exists_unclamped_glove_power_law_ifm_model`: non-degenerate
  realizability witnesses on `EuclideanSpace ℝ (Fin 2)`.

## Source correspondence

- `acl_latex.tex:112-125`: GloVe
  objective and zero-loss matrix factorization.
- `acl_latex.tex:127-135`: clamped GloVe
  factorization (`κ = 0`) on the IFM and semantic equivalence of equal-ratio pairs.
- `acl_latex.tex:136-145`: definition of the frequency-ratios property.
- `acl_latex.tex:148-150`: un-clamped GloVe (`κ = 1`) with log-marginal biases and power-law
  bias scaling `e^{a_t}, e^{b_s} ∝ (f^m_t)^γ, (f^m_s)^γ`.

## Formalization Notes

- In `acl_latex.tex:133` (`arXiv:2205.00148v1`), the clamped (`κ = 0`) IFM vector difference is
  written `(u_t - u_s) · v_w^T = log(f_s / f_t)`; from `log F̂^m_{t,w} = log(2 m f_t f_w / M)`
  and `log F̂^m_{s,w} = log(2 m f_s f_w / M)`, subtracting gives `log(f_t / f_s)`. Theorems
  `clamped_glove_ifm_left_diff` and `clamped_glove_ifm_right_diff` prove the exact sign
  `Real.log (f t / f s)`.
-/

public section

namespace Papers.arxiv_2205_00148

section GloVeObjective

variable {V E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- GloVe weighted least-squares objective over strictly positive co-occurrences
`∑_{t,s : F_{t,s} > 0} W_{t,s} (⟨u_t, v_s⟩ + a_t + b_s - log F_{t,s})^2`. -/
noncomputable def gloveLoss [Fintype V] (W F : V → V → ℝ) (u v : V → E) (a b : V → ℝ) : ℝ :=
  ∑ t : V, ∑ s : V,
    if 0 < F t s then W t s * (inner ℝ (u t) (v s) + a t + b s - Real.log (F t s)) ^ 2 else 0

/-- Definitional unfolding of `gloveLoss`. -/
lemma gloveLoss_def [Fintype V] (W F : V → V → ℝ) (u v : V → E) (a b : V → ℝ) :
    gloveLoss W F u v a b =
      ∑ t : V, ∑ s : V,
        if 0 < F t s then W t s * (inner ℝ (u t) (v s) + a t + b s - Real.log (F t s)) ^ 2
        else 0 := by
  rw [gloveLoss]

/-- GloVe loss is nonnegative whenever all weights on positive co-occurrences are nonnegative. -/
theorem gloveLoss_nonneg [Fintype V] {W F : V → V → ℝ}
    (hW : ∀ t s : V, 0 < F t s → 0 ≤ W t s) (u v : V → E) (a b : V → ℝ) :
    0 ≤ gloveLoss W F u v a b := by
  rw [gloveLoss_def]
  refine Finset.sum_nonneg fun t _ ↦ Finset.sum_nonneg fun s _ ↦ ?_
  split_ifs with hF
  · exact mul_nonneg (hW t s hF) (sq_nonneg _)
  · exact le_rfl

/-- Under strictly positive weights on positive co-occurrences, `gloveLoss` vanishes if and only
if every positive co-occurrence entry satisfies `log F_{t,s} = ⟨u_t, v_s⟩ + a_t + b_s`. -/
theorem gloveLoss_eq_zero_iff [Fintype V] {W F : V → V → ℝ}
    (hW : ∀ t s : V, 0 < F t s → 0 < W t s) (u v : V → E) (a b : V → ℝ) :
    gloveLoss W F u v a b = 0 ↔
      ∀ t s : V, 0 < F t s → Real.log (F t s) = inner ℝ (u t) (v s) + a t + b s := by
  rw [gloveLoss_def]
  have hinner_nonneg : ∀ t s : V, 0 ≤
      if 0 < F t s then W t s * (inner ℝ (u t) (v s) + a t + b s - Real.log (F t s)) ^ 2
      else 0 := by
    intro t s
    split_ifs with hF
    · exact mul_nonneg (hW t s hF).le (sq_nonneg _)
    · exact le_rfl
  rw [Finset.sum_eq_zero_iff_of_nonneg (fun t _ ↦ Finset.sum_nonneg fun s _ ↦ hinner_nonneg t s)]
  constructor
  · intro h t s hF
    have ht := Finset.sum_eq_zero_iff_of_nonneg (fun s' _ ↦ hinner_nonneg t s') |>.mp
      (h t (Finset.mem_univ t)) s (Finset.mem_univ s)
    split_ifs at ht
    rcases mul_eq_zero.mp ht with hW0 | hsq0
    · exact absurd hW0 (hW t s hF).ne'
    · linarith [sq_eq_zero_iff.mp hsq0]
  · intro h
    refine fun t _ ↦ Finset.sum_eq_zero fun s _ ↦ ?_
    split_ifs with hF
    · rw [h t s hF]
      ring
    · rfl

/-- Clamped GloVe matrix factorization condition `log F_{t,s} = ⟨u_t, v_s⟩ + κ * (a_t + b_s)`
for all strictly positive co-occurrences `F_{t,s} > 0`, where `κ = 0` clamps the bias terms
and `κ = 1` recovers standard un-clamped GloVe factorization. -/
def IsClampedGloveFactorization (κ : ℝ) (F : V → V → ℝ) (u v : V → E) (a b : V → ℝ) : Prop :=
  ∀ t s : V, 0 < F t s → Real.log (F t s) = inner ℝ (u t) (v s) + κ * (a t + b s)

/-- Definitional unfolding of `IsClampedGloveFactorization`. -/
lemma isClampedGloveFactorization_def (κ : ℝ) (F : V → V → ℝ) (u v : V → E) (a b : V → ℝ) :
    IsClampedGloveFactorization κ F u v a b =
      ∀ t s : V, 0 < F t s → Real.log (F t s) = inner ℝ (u t) (v s) + κ * (a t + b s) := by
  rw [IsClampedGloveFactorization]

/-- Characterization of `IsClampedGloveFactorization`. -/
@[simp]
lemma isClampedGloveFactorization_iff (κ : ℝ) (F : V → V → ℝ) (u v : V → E) (a b : V → ℝ) :
    IsClampedGloveFactorization κ F u v a b ↔
      ∀ t s : V, 0 < F t s → Real.log (F t s) = inner ℝ (u t) (v s) + κ * (a t + b s) :=
  Iff.rfl

/-- Zero GloVe loss under strictly positive weights is equivalent to un-clamped (`κ = 1`)
GloVe factorization. -/
theorem gloveLoss_eq_zero_iff_clamped_one [Fintype V] {W F : V → V → ℝ}
    (hW : ∀ t s : V, 0 < F t s → 0 < W t s) (u v : V → E) (a b : V → ℝ) :
    gloveLoss W F u v a b = 0 ↔ IsClampedGloveFactorization 1 F u v a b := by
  rw [gloveLoss_eq_zero_iff hW, isClampedGloveFactorization_iff]
  simp only [one_mul, add_assoc]

end GloVeObjective

section FrequencyRatiosProperty

variable {V E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Left frequency-ratios property (Eq. 5 of Williams and Heidenreich): differences of
vectors `u_t - u_s` have constant inner product `log (f_s / f_t)` with every vector `v_w`. -/
def HasLeftFreqRatiosProp (f : V → ℝ) (u v : V → E) : Prop :=
  ∀ t s w : V, inner ℝ (u t - u s) (v w) = Real.log (f s / f t)

/-- Definitional unfolding of `HasLeftFreqRatiosProp`. -/
lemma hasLeftFreqRatiosProp_def (f : V → ℝ) (u v : V → E) :
    HasLeftFreqRatiosProp f u v =
      ∀ t s w : V, inner ℝ (u t - u s) (v w) = Real.log (f s / f t) := by
  rw [HasLeftFreqRatiosProp]

/-- Characterization of `HasLeftFreqRatiosProp`. -/
@[simp]
lemma hasLeftFreqRatiosProp_iff (f : V → ℝ) (u v : V → E) :
    HasLeftFreqRatiosProp f u v ↔
      ∀ t s w : V, inner ℝ (u t - u s) (v w) = Real.log (f s / f t) :=
  Iff.rfl

/-- Right frequency-ratios property: differences `v_t - v_s` have constant inner product
`log (f_s / f_t)` with every vector `u_w`. -/
def HasRightFreqRatiosProp (f : V → ℝ) (u v : V → E) : Prop :=
  ∀ w t s : V, inner ℝ (u w) (v t - v s) = Real.log (f s / f t)

/-- Definitional unfolding of `HasRightFreqRatiosProp`. -/
lemma hasRightFreqRatiosProp_def (f : V → ℝ) (u v : V → E) :
    HasRightFreqRatiosProp f u v =
      ∀ w t s : V, inner ℝ (u w) (v t - v s) = Real.log (f s / f t) := by
  rw [HasRightFreqRatiosProp]

/-- Characterization of `HasRightFreqRatiosProp`. -/
@[simp]
lemma hasRightFreqRatiosProp_iff (f : V → ℝ) (u v : V → E) :
    HasRightFreqRatiosProp f u v ↔
      ∀ w t s : V, inner ℝ (u w) (v t - v s) = Real.log (f s / f t) :=
  Iff.rfl

end FrequencyRatiosProperty

section ClampedAndUnclampedIFM

variable {V E : Type*} [Fintype V] [NormedAddCommGroup E] [InnerProductSpace ℝ E]

private lemma ifmMatrix_pos' {m : ℕ} (hm : 0 < m) {f : V → ℝ}
    (hf : ∀ x : V, 0 < f x) (t s : V) : 0 < ifmMatrix m f t s :=
  @ifmMatrix_pos V _ ⟨t⟩ m hm f hf t s

private lemma log_ifmMatrix_sub_left {m : ℕ} (hm : 0 < m) {f : V → ℝ}
    (hf : ∀ x : V, 0 < f x) (t s w : V) :
    Real.log (ifmMatrix m f t w) - Real.log (ifmMatrix m f s w) = Real.log (f t / f s) := by
  have htw : 0 < ifmMatrix m f t w := ifmMatrix_pos' hm hf t w
  have hsw : 0 < ifmMatrix m f s w := ifmMatrix_pos' hm hf s w
  have hM : 0 < totalTokens f := @totalTokens_pos V _ ⟨t⟩ f hf
  have hm' : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  have hfw : 0 < f w := hf w
  have hfs : 0 < f s := hf s
  rw [← Real.log_div htw.ne' hsw.ne']
  congr 1
  simp only [ifmMatrix_def]
  field_simp [hM.ne', hm'.ne', hfw.ne', hfs.ne']

private lemma log_ifmMatrix_sub_right {m : ℕ} (hm : 0 < m) {f : V → ℝ}
    (hf : ∀ x : V, 0 < f x) (w t s : V) :
    Real.log (ifmMatrix m f w t) - Real.log (ifmMatrix m f w s) = Real.log (f t / f s) := by
  have hwt : 0 < ifmMatrix m f w t := ifmMatrix_pos' hm hf w t
  have hws : 0 < ifmMatrix m f w s := ifmMatrix_pos' hm hf w s
  have hM : 0 < totalTokens f := @totalTokens_pos V _ ⟨w⟩ f hf
  have hm' : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  have hfw : 0 < f w := hf w
  have hfs : 0 < f s := hf s
  rw [← Real.log_div hwt.ne' hws.ne']
  congr 1
  simp only [ifmMatrix_def]
  field_simp [hM.ne', hm'.ne', hfw.ne', hfs.ne']

/-- Under clamped GloVe (`κ = 0`) trained on the IFM `ifmMatrix m f` with `m > 0` and strictly
positive unigram frequencies `f`, vector differences `u_t - u_s` act on every `v_w` as the
constant `log (f_t / f_s)`. -/
theorem clamped_glove_ifm_left_diff {m : ℕ} (hm : 0 < m) {f : V → ℝ} (hf : ∀ x : V, 0 < f x)
    {u v : V → E} {a b : V → ℝ}
    (hfac : IsClampedGloveFactorization 0 (ifmMatrix m f) u v a b) (t s w : V) :
    inner ℝ (u t - u s) (v w) = Real.log (f t / f s) := by
  have htw := hfac t w (ifmMatrix_pos' hm hf t w)
  have hsw := hfac s w (ifmMatrix_pos' hm hf s w)
  simp only [zero_mul, add_zero] at htw hsw
  rw [inner_sub_left, ← htw, ← hsw, log_ifmMatrix_sub_left hm hf t s w]

/-- Symmetric right-hand difference formula under clamped GloVe (`κ = 0`) and IFM:
`⟨u_w, v_t - v_s⟩ = log (f_t / f_s)`. -/
theorem clamped_glove_ifm_right_diff {m : ℕ} (hm : 0 < m) {f : V → ℝ} (hf : ∀ x : V, 0 < f x)
    {u v : V → E} {a b : V → ℝ}
    (hfac : IsClampedGloveFactorization 0 (ifmMatrix m f) u v a b) (w t s : V) :
    inner ℝ (u w) (v t - v s) = Real.log (f t / f s) := by
  have hwt := hfac w t (ifmMatrix_pos' hm hf w t)
  have hws := hfac w s (ifmMatrix_pos' hm hf w s)
  simp only [zero_mul, add_zero] at hwt hws
  rw [inner_sub_right, ← hwt, ← hws, log_ifmMatrix_sub_right hm hf w t s]

/-- Semantic equivalence of equal-ratio pairs under clamped GloVe (`κ = 0`) and IFM: whenever
`f t₁ / f s₁ = f t₂ / f s₂`, the difference vectors `u t₁ - u s₁` and `u t₂ - u s₂` have
identical inner products with every `v_w`. -/
theorem clamped_glove_ifm_semantic_equiv {m : ℕ} (hm : 0 < m) {f : V → ℝ}
    (hf : ∀ x : V, 0 < f x) {u v : V → E} {a b : V → ℝ}
    (hfac : IsClampedGloveFactorization 0 (ifmMatrix m f) u v a b)
    {t₁ s₁ t₂ s₂ : V} (hratio : f t₁ / f s₁ = f t₂ / f s₂) (w : V) :
    inner ℝ (u t₁ - u s₁) (v w) = inner ℝ (u t₂ - u s₂) (v w) := by
  rw [clamped_glove_ifm_left_diff hm hf hfac t₁ s₁ w,
    clamped_glove_ifm_left_diff hm hf hfac t₂ s₂ w, hratio]

/-- Under un-clamped GloVe (`κ = 1`) on the IFM `ifmMatrix m f_m`, if the bias parameters
converge to shifted log-marginals `a_t = log c₁ + log f^m_t` and `b_s = log c₂ + log f^m_s`,
then every inner product `⟨u_t, v_s⟩` equals the constant `log (2 * m / (M * c₁ * c₂))`,
vanishes when `c₁ * c₂ = 2 * m / M`, and yields zero difference inner products on both sides. -/
theorem unclamped_glove_ideal_pmi_zero {m : ℕ} (hm : 0 < m) {f_m : V → ℝ}
    (hf : ∀ x : V, 0 < f_m x) {c₁ c₂ : ℝ} (hc₁ : 0 < c₁) (hc₂ : 0 < c₂)
    {u v : V → E} {a b : V → ℝ}
    (hfac : IsClampedGloveFactorization 1 (ifmMatrix m f_m) u v a b)
    (ha : ∀ t : V, a t = Real.log c₁ + Real.log (f_m t))
    (hb : ∀ s : V, b s = Real.log c₂ + Real.log (f_m s)) (t s w : V) :
    inner ℝ (u t) (v s) = Real.log (2 * (m : ℝ) / (totalTokens f_m * c₁ * c₂)) ∧
      (c₁ * c₂ = 2 * (m : ℝ) / totalTokens f_m → inner ℝ (u t) (v s) = 0) ∧
      inner ℝ (u t - u s) (v w) = 0 ∧ inner ℝ (u w) (v t - v s) = 0 := by
  have hM : 0 < totalTokens f_m := @totalTokens_pos V _ ⟨t⟩ f_m hf
  have hm' : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  have hinner : ∀ x y : V,
      inner ℝ (u x) (v y) = Real.log (2 * (m : ℝ) / (totalTokens f_m * c₁ * c₂)) := by
    intro x y
    have hxy := hfac x y (ifmMatrix_pos' hm hf x y)
    have hfx : 0 < f_m x := hf x
    have hfy : 0 < f_m y := hf y
    have hdecomp : ifmMatrix m f_m x y =
        (2 * (m : ℝ) / (totalTokens f_m * c₁ * c₂)) * (c₁ * f_m x) * (c₂ * f_m y) := by
      rw [ifmMatrix_def]
      field_simp [hM.ne', hc₁.ne', hc₂.ne']
    have h1 : 0 < (2 * (m : ℝ) / (totalTokens f_m * c₁ * c₂)) * (c₁ * f_m x) := by positivity
    have h2 : 0 < c₂ * f_m y := by positivity
    have h3 : 0 < 2 * (m : ℝ) / (totalTokens f_m * c₁ * c₂) := by positivity
    have h4 : 0 < c₁ * f_m x := by positivity
    have hlog : Real.log (ifmMatrix m f_m x y) =
        Real.log (2 * (m : ℝ) / (totalTokens f_m * c₁ * c₂)) +
          (Real.log c₁ + Real.log (f_m x)) + (Real.log c₂ + Real.log (f_m y)) := by
      rw [hdecomp, Real.log_mul h1.ne' h2.ne', Real.log_mul h3.ne' h4.ne',
        Real.log_mul hc₁.ne' hfx.ne', Real.log_mul hc₂.ne' hfy.ne']
    rw [hlog, ← ha x, ← hb y, one_mul] at hxy
    linarith
  refine ⟨hinner t s, ?_, ?_, ?_⟩
  · intro hprod
    rw [hinner t s]
    have hone : 2 * (m : ℝ) / (totalTokens f_m * c₁ * c₂) = 1 := by
      rw [mul_assoc, hprod]
      field_simp [hM.ne', hm'.ne']
    rw [hone, Real.log_one]
  · rw [inner_sub_left, hinner t w, hinner s w, sub_self]
  · rw [inner_sub_right, hinner w t, hinner w s, sub_self]

omit [Fintype V] in
private lemma power_law_bias_sub {f_m : V → ℝ} (hf : ∀ x : V, 0 < f_m x) {c γ : ℝ} (hc : 0 < c)
    {g : V → ℝ} (hg : ∀ x : V, Real.exp (g x) = c * (f_m x) ^ γ) (t s : V) :
    g t - g s = γ * Real.log (f_m t / f_m s) := by
  have hft : 0 < f_m t := hf t
  have hfs : 0 < f_m s := hf s
  have hgt : g t = Real.log c + γ * Real.log (f_m t) := by
    rw [← Real.log_exp (g t), hg t, Real.log_mul hc.ne' (Real.rpow_pos_of_pos hft γ).ne',
      Real.log_rpow hft]
  have hgs : g s = Real.log c + γ * Real.log (f_m s) := by
    rw [← Real.log_exp (g s), hg s, Real.log_mul hc.ne' (Real.rpow_pos_of_pos hfs γ).ne',
      Real.log_rpow hfs]
  rw [hgt, hgs, Real.log_div hft.ne' hfs.ne']
  ring

/-- Under un-clamped GloVe (`κ = 1`) on the IFM `ifmMatrix m f_m`, if the left bias parameters
follow a power-law scaling `exp (a_t) = c₁ * (f^m_t) ^ γ` with `c₁ > 0`, then left vector
differences satisfy the `(γ - 1)`-scaled frequency-ratios property
`⟨u_t - u_s, v_w⟩ = (γ - 1) * log (f^m_s / f^m_t)`. -/
theorem unclamped_glove_power_law_left_frp {m : ℕ} (hm : 0 < m) {f_m : V → ℝ}
    (hf : ∀ x : V, 0 < f_m x) {c₁ γ : ℝ} (hc₁ : 0 < c₁) {u v : V → E} {a b : V → ℝ}
    (hfac : IsClampedGloveFactorization 1 (ifmMatrix m f_m) u v a b)
    (ha : ∀ t : V, Real.exp (a t) = c₁ * (f_m t) ^ γ) (t s w : V) :
    inner ℝ (u t - u s) (v w) = (γ - 1) * Real.log (f_m s / f_m t) := by
  have htw := hfac t w (ifmMatrix_pos' hm hf t w)
  have hsw := hfac s w (ifmMatrix_pos' hm hf s w)
  rw [one_mul] at htw hsw
  rw [inner_sub_left]
  have hdiff : inner ℝ (u t) (v w) - inner ℝ (u s) (v w) =
      (Real.log (ifmMatrix m f_m t w) - Real.log (ifmMatrix m f_m s w)) - (a t - a s) := by
    linarith
  rw [hdiff, log_ifmMatrix_sub_left hm hf t s w, power_law_bias_sub hf hc₁ ha t s,
    ← inv_div (f_m t) (f_m s), Real.log_inv]
  ring

/-- Under un-clamped GloVe (`κ = 1`) on the IFM `ifmMatrix m f_m`, if the right bias parameters
follow a power-law scaling `exp (b_s) = c₂ * (f^m_s) ^ γ` with `c₂ > 0`, then right vector
differences satisfy the `(γ - 1)`-scaled frequency-ratios property
`⟨u_w, v_t - v_s⟩ = (γ - 1) * log (f^m_s / f^m_t)`. -/
theorem unclamped_glove_power_law_right_frp {m : ℕ} (hm : 0 < m) {f_m : V → ℝ}
    (hf : ∀ x : V, 0 < f_m x) {c₂ γ : ℝ} (hc₂ : 0 < c₂) {u v : V → E} {a b : V → ℝ}
    (hfac : IsClampedGloveFactorization 1 (ifmMatrix m f_m) u v a b)
    (hb : ∀ s : V, Real.exp (b s) = c₂ * (f_m s) ^ γ) (w t s : V) :
    inner ℝ (u w) (v t - v s) = (γ - 1) * Real.log (f_m s / f_m t) := by
  have hwt := hfac w t (ifmMatrix_pos' hm hf w t)
  have hws := hfac w s (ifmMatrix_pos' hm hf w s)
  rw [one_mul] at hwt hws
  rw [inner_sub_right]
  have hdiff : inner ℝ (u w) (v t) - inner ℝ (u w) (v s) =
      (Real.log (ifmMatrix m f_m w t) - Real.log (ifmMatrix m f_m w s)) - (b t - b s) := by
    linarith
  rw [hdiff, log_ifmMatrix_sub_right hm hf w t s, power_law_bias_sub hf hc₂ hb t s,
    ← inv_div (f_m t) (f_m s), Real.log_inv]
  ring

/-- Two-sided `(γ - 1)`-scaled frequency-ratios property for un-clamped GloVe (`κ = 1`) on the
IFM under power-law bias scaling `exp (a_t) = c₁ * (f^m_t) ^ γ` and
`exp (b_s) = c₂ * (f^m_s) ^ γ`. -/
theorem unclamped_glove_power_law_frp {m : ℕ} (hm : 0 < m) {f_m : V → ℝ}
    (hf : ∀ x : V, 0 < f_m x) {c₁ c₂ γ : ℝ} (hc₁ : 0 < c₁) (hc₂ : 0 < c₂)
    {u v : V → E} {a b : V → ℝ}
    (hfac : IsClampedGloveFactorization 1 (ifmMatrix m f_m) u v a b)
    (ha : ∀ t : V, Real.exp (a t) = c₁ * (f_m t) ^ γ)
    (hb : ∀ s : V, Real.exp (b s) = c₂ * (f_m s) ^ γ) (t s w : V) :
    inner ℝ (u t - u s) (v w) = (γ - 1) * Real.log (f_m s / f_m t) ∧
      inner ℝ (u w) (v t - v s) = (γ - 1) * Real.log (f_m s / f_m t) :=
  ⟨unclamped_glove_power_law_left_frp hm hf hc₁ hfac ha t s w,
    unclamped_glove_power_law_right_frp hm hf hc₂ hfac hb w t s⟩

end ClampedAndUnclampedIFM

section RealizabilityWitnesses

private noncomputable def basisVec0 : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 ![1, 0]

private noncomputable def basisVec1 : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 ![0, 1]

private lemma inner_basisVec0 (y : EuclideanSpace ℝ (Fin 2)) :
    inner ℝ basisVec0 y = y 0 := by
  simp [basisVec0, PiLp.inner_apply, Fin.sum_univ_two]

private lemma inner_basisVec1 (y : EuclideanSpace ℝ (Fin 2)) :
    inner ℝ basisVec1 y = y 1 := by
  simp [basisVec1, PiLp.inner_apply, Fin.sum_univ_two]

private lemma basisVec0_ne_basisVec1 : basisVec0 ≠ basisVec1 := by
  intro h
  have h0 : basisVec0 0 = basisVec1 0 := congrArg (fun x ↦ x 0) h
  simp [basisVec0, basisVec1] at h0

/-- Non-degenerate realizability witness on `EuclideanSpace ℝ (Fin 2)`: for the 2-word
vocabulary with frequencies `(2, 1)` and window `m = 1`, there exist distinct word vectors
`u, v : Fin 2 → EuclideanSpace ℝ (Fin 2)` realizing the clamped (`κ = 0`) IFM factorization
with zero `gloveLoss` for every weight matrix `W`. -/
theorem exists_clamped_glove_ifm_model :
    ∃ (u v : Fin 2 → EuclideanSpace ℝ (Fin 2)),
      u 0 ≠ u 1 ∧ v 0 ≠ v 1 ∧
      IsClampedGloveFactorization 0 (ifmMatrix 1 (![2, 1] : Fin 2 → ℝ)) u v 0 0 ∧
      ∀ W : Fin 2 → Fin 2 → ℝ,
        gloveLoss W (ifmMatrix 1 (![2, 1] : Fin 2 → ℝ)) u v 0 0 = 0 := by
  let f : Fin 2 → ℝ := ![2, 1]
  let F : Fin 2 → Fin 2 → ℝ := ifmMatrix 1 f
  let u : Fin 2 → EuclideanSpace ℝ (Fin 2) := ![basisVec0, basisVec1]
  let v : Fin 2 → EuclideanSpace ℝ (Fin 2) :=
    ![WithLp.toLp 2 ![Real.log (F 0 0), Real.log (F 1 0)],
      WithLp.toLp 2 ![Real.log (F 0 1), Real.log (F 1 1)]]
  have hfac : IsClampedGloveFactorization 0 F u v 0 0 := by
    intro t s _
    fin_cases t <;> fin_cases s <;>
      simp [u, v, inner_basisVec0, inner_basisVec1]
  refine ⟨u, v, basisVec0_ne_basisVec1, ?_, hfac, ?_⟩
  · intro hv
    have hv0 : (v 0) 0 = (v 1) 0 := congrArg (fun x ↦ x 0) hv
    simp only [v, Matrix.cons_val_zero, Matrix.cons_val_one] at hv0
    have hF00 : F 0 0 = 8 / 3 := by
      simp [F, f, ifmMatrix_def, totalTokens_def, Fin.sum_univ_two]
      norm_num
    have hF01 : F 0 1 = 4 / 3 := by
      simp [F, f, ifmMatrix_def, totalTokens_def, Fin.sum_univ_two]
      norm_num
    rw [hF00, hF01] at hv0
    have hlog := Real.log_injOn_pos (by norm_num : (0 : ℝ) < 8 / 3)
      (by norm_num : (0 : ℝ) < 4 / 3) hv0
    norm_num at hlog
  · intro W
    rw [gloveLoss_def]
    refine Finset.sum_eq_zero fun t _ ↦ Finset.sum_eq_zero fun s _ ↦ ?_
    split_ifs with hF
    · have hts := hfac t s hF
      simp only [zero_mul, add_zero] at hts
      dsimp only [F, f] at hts
      rw [hts]
      simp
    · rfl

/-- Non-degenerate realizability witness for un-clamped GloVe (`κ = 1`) with power-law bias
scaling exponent `γ = 2` on `EuclideanSpace ℝ (Fin 2)` and `ifmMatrix 1 ![2, 1]`. -/
theorem exists_unclamped_glove_power_law_ifm_model :
    ∃ (u v : Fin 2 → EuclideanSpace ℝ (Fin 2)) (a b : Fin 2 → ℝ),
      u 0 ≠ u 1 ∧ v 0 ≠ v 1 ∧
      (∀ t : Fin 2, Real.exp (a t) = (![2, 1] : Fin 2 → ℝ) t ^ (2 : ℝ)) ∧
      (∀ s : Fin 2, Real.exp (b s) = (![2, 1] : Fin 2 → ℝ) s ^ (2 : ℝ)) ∧
      IsClampedGloveFactorization 1 (ifmMatrix 1 (![2, 1] : Fin 2 → ℝ)) u v a b ∧
      ∀ W : Fin 2 → Fin 2 → ℝ,
        gloveLoss W (ifmMatrix 1 (![2, 1] : Fin 2 → ℝ)) u v a b = 0 := by
  let f : Fin 2 → ℝ := ![2, 1]
  let F : Fin 2 → Fin 2 → ℝ := ifmMatrix 1 f
  let a : Fin 2 → ℝ := fun t ↦ Real.log (f t ^ (2 : ℝ))
  let b : Fin 2 → ℝ := fun s ↦ Real.log (f s ^ (2 : ℝ))
  let u : Fin 2 → EuclideanSpace ℝ (Fin 2) := ![basisVec0, basisVec1]
  let v : Fin 2 → EuclideanSpace ℝ (Fin 2) :=
    ![WithLp.toLp 2 ![Real.log (F 0 0) - (a 0 + b 0), Real.log (F 1 0) - (a 1 + b 0)],
      WithLp.toLp 2 ![Real.log (F 0 1) - (a 0 + b 1), Real.log (F 1 1) - (a 1 + b 1)]]
  have hf_pos : ∀ t : Fin 2, 0 < f t := by
    intro t
    fin_cases t <;> norm_num [f]
  have ha : ∀ t : Fin 2, Real.exp (a t) = f t ^ (2 : ℝ) := by
    intro t
    exact Real.exp_log (Real.rpow_pos_of_pos (hf_pos t) 2)
  have hb : ∀ s : Fin 2, Real.exp (b s) = f s ^ (2 : ℝ) := by
    intro s
    exact Real.exp_log (Real.rpow_pos_of_pos (hf_pos s) 2)
  have hfac : IsClampedGloveFactorization 1 F u v a b := by
    intro t s _
    fin_cases t <;> fin_cases s <;>
      simp [u, v, inner_basisVec0, inner_basisVec1]
  refine ⟨u, v, a, b, basisVec0_ne_basisVec1, ?_, ha, hb, hfac, ?_⟩
  · intro hv
    have hv0 : (v 0) 0 = (v 1) 0 := congrArg (fun x ↦ x 0) hv
    simp only [v, Matrix.cons_val_zero, Matrix.cons_val_one] at hv0
    have ha0 : a 0 = Real.log 4 := by
      dsimp only [a, f]
      norm_num
    have hb0 : b 0 = Real.log 4 := by
      dsimp only [b, f]
      norm_num
    have hb1 : b 1 = 0 := by
      simp [b, f]
    have hF00 : F 0 0 = 8 / 3 := by
      simp [F, f, ifmMatrix_def, totalTokens_def, Fin.sum_univ_two]
      norm_num
    have hF01 : F 0 1 = 4 / 3 := by
      simp [F, f, ifmMatrix_def, totalTokens_def, Fin.sum_univ_two]
      norm_num
    rw [hF00, hF01, ha0, hb0, hb1] at hv0
    have h1 : Real.log (8 / 3) - (Real.log 4 + Real.log 4) = Real.log (1 / 6) := by
      rw [← Real.log_mul (by norm_num) (by norm_num),
        ← Real.log_div (by norm_num) (by norm_num)]
      norm_num
    have h2 : Real.log (4 / 3) - (Real.log 4 + 0) = Real.log (1 / 3) := by
      rw [add_zero, ← Real.log_div (by norm_num) (by norm_num)]
      norm_num
    rw [h1, h2] at hv0
    have hlog := Real.log_injOn_pos (by norm_num : (0 : ℝ) < 1 / 6)
      (by norm_num : (0 : ℝ) < 1 / 3) hv0
    norm_num at hlog
  · intro W
    rw [gloveLoss_def]
    refine Finset.sum_eq_zero fun t _ ↦ Finset.sum_eq_zero fun s _ ↦ ?_
    split_ifs with hF
    · have hts := hfac t s hF
      rw [one_mul, ← add_assoc] at hts
      dsimp only [F, f] at hts
      rw [hts]
      simp
    · rfl

end RealizabilityWitnesses

end Papers.arxiv_2205_00148

end
