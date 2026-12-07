/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Formalization of "Convergence rate of the (1+1)-evolution strategy on locally strongly
convex functions with lipschitz continuous gradient" (arXiv:2209.12467, CC BY 4.0) by
Daiki Morinaga, Kazuto Fukuchi, Jun Sakuma, and Youhei Akimoto.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Daiki Morinaga, Kazuto Fukuchi, Jun Sakuma,
   Youhei Akimoto, "Convergence rate of the (1+1)-evolution strategy on locally strongly convex
   functions with lipschitz continuous gradient", arXiv:2209.12467 (v4),
   https://arxiv.org/abs/2209.12467, DOI: https://doi.org/10.1109/TEVC.2023.3266955. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/


public import Papers.arxiv_2209_12467.Defs
public import Papers.arxiv_2209_12467.BasicProperties
public import Papers.arxiv_2209_12467.FirstOrderBounds
public import Papers.arxiv_2209_12467.SuccessProbability

/-!
# Potential Function and Pointwise Step Bounds for the (1+1)-ES

Formalizes Definition 4 (`def:potential`, L1330–1403) and Lemma 6 (`lemma:potential_decrease`,
L1443–1485; proof `apdx:lemma:potential_decrease`, L3427–3770) of Morinaga, Fukuchi, Sakuma,
and Akimoto (`arXiv:2209.12467v4`), together with the absolute one-step difference bound from
Appendix H (Eq. 113, L4243–4247).

## Main declarations
- `logPlus`, `supMeanQ`, `potentialS`, `potentialEll`, `potentialW`, `potentialV`, `potential`:
  Definition 4 (`def:potential`, Eqs. 33–35) and structural positivity/ordering properties.
- `lemma_potential_decrease_upper`, `lemma_potential_decrease_lower`,
  `lemma_potential_decrease_small`, `lemma_potential_decrease_large`, `abs_potential_next_sub_le`:
  Lemma 6 (`lemma:potential_decrease`, Eqs. 36–39 and Eq. 113).

## Source correspondence (`template.tex`, `arXiv:2209.12467v4`)
- Definition 4 (`def:potential`, L1330–1403)
- Lemma 6 (`lemma:potential_decrease`, L1443–1485; proof `apdx:lemma:potential_decrease`,
  L3427–3770)

## Formalization Notes
None.
-/

public section

open MeasureTheory ProbabilityTheory Filter Topology
open scoped Real InnerProductSpace NNReal

namespace Papers.arxiv_2209_12467

/-! ### Definition 4 (`def:potential`): Potential Function and Constants -/

/-- Positive-part logarithm `log^+(x) = max (log x) 0` (Definition 4, L1348). -/
noncomputable def logPlus (x : ℝ) : ℝ := max (Real.log x) 0

/-- Definitional equation for `logPlus`. -/
lemma logPlus_def (x : ℝ) : logPlus x = max (Real.log x) 0 := by rfl

/-- Indicator representation `log^+(x) = log(x) · 𝟙_{1 ≤ x}` for `0 ≤ x`. -/
lemma logPlus_eq_ite {x : ℝ} (hx : 0 ≤ x) : logPlus x = if 1 ≤ x then Real.log x else 0 := by
  rw [logPlus_def]; split_ifs with h
  · exact max_eq_left (Real.log_nonneg h)
  · exact max_eq_right (Real.log_nonpos hx (le_of_not_ge h))

/-- Nonnegativity `0 ≤ log^+(x)`. -/
lemma logPlus_nonneg (x : ℝ) : 0 ≤ logPlus x := le_max_right _ _

/-- Pointwise bound `log x ≤ log^+(x)`. -/
lemma log_le_logPlus (x : ℝ) : Real.log x ≤ logPlus x := le_max_left _ _

/-- Upper bound `log^+(x) ≤ |log x|`. -/
lemma logPlus_le_abs_log (x : ℝ) : logPlus x ≤ |Real.log x| :=
  max_le (le_abs_self _) (abs_nonneg _)

/-- Vanishing `log^+(x) = 0` when `0 ≤ x ≤ 1`. -/
lemma logPlus_of_le_one {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1) : logPlus x = 0 :=
  max_eq_right (Real.log_nonpos hx0 hx1)

/-- Identity `log^+(x) = log x` when `1 ≤ x`. -/
lemma logPlus_of_one_le {x : ℝ} (hx : 1 ≤ x) : logPlus x = Real.log x :=
  max_eq_left (Real.log_nonneg hx)

/-- Subadditivity `log^+(a * b) ≤ log^+(a) + log^+(b)` for `a, b > 0` (Appendix F, L3636). -/
lemma logPlus_mul_le {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    logPlus (a * b) ≤ logPlus a + logPlus b := by
  rw [logPlus_def, Real.log_mul ha.ne' hb.ne']
  exact max_le (add_le_add (log_le_logPlus a) (log_le_logPlus b))
    (add_nonneg (logPlus_nonneg a) (logPlus_nonneg b))

/-- Measurability of `logPlus`. -/
lemma measurable_logPlus : Measurable logPlus := by
  rw [show logPlus = fun x ↦ max (Real.log x) 0 from funext logPlus_def]
  exact Real.measurable_log.max measurable_const

/-- Supremum `E_𝒬 = sup_{θ ∈ Θ_0} 𝔼[𝒬_z(θ)]` (Definition 4, L1352–1353). -/
noncomputable def supMeanQ {d : ℕ} (f : EuclideanSpace ℝ (Fin d) → ℝ) : ℝ :=
  sSup ((fun θ ↦ meanQ f θ) '' esStateZero d)

/-- Definitional equation for `supMeanQ`. -/
lemma supMeanQ_def {d : ℕ} (f : EuclideanSpace ℝ (Fin d) → ℝ) :
    supMeanQ f = sSup ((fun θ ↦ meanQ f θ) '' esStateZero d) := by rfl

/-- Small-step penalty scale `s = √2 · α_↑ · B_inf^high(q^high)` (Definition 4, L1349). -/
noncomputable def potentialS {d : ℕ} (p : ESParams) (f : EuclideanSpace ℝ (Fin d) → ℝ)
    (qHigh : ℝ) : ℝ :=
  √2 * p.αUp * bInfHigh f qHigh

/-- Definitional equation for `potentialS`. -/
lemma potentialS_def {d : ℕ} (p : ESParams) (f : EuclideanSpace ℝ (Fin d) → ℝ) (qHigh : ℝ) :
    potentialS p f qHigh = √2 * p.αUp * bInfHigh f qHigh := by rfl

/-- Large-step penalty scale `ℓ = √2 · α_↓ · B_sup^low(q^low)` (Definition 4, L1350–1351). -/
noncomputable def potentialEll {d : ℕ} (p : ESParams) (f : EuclideanSpace ℝ (Fin d) → ℝ)
    (qLow : ℝ) : ℝ :=
  √2 * p.αDown * bSupLow f qLow

/-- Definitional equation for `potentialEll`. -/
lemma potentialEll_def {d : ℕ} (p : ESParams) (f : EuclideanSpace ℝ (Fin d) → ℝ) (qLow : ℝ) :
    potentialEll p f qLow = √2 * p.αDown * bSupLow f qLow := by rfl

/-- Drift constant `w` from Definition 4, Eq. `eq:w` (L1386–1400). -/
noncomputable def potentialW {d : ℕ} (L : ℝ) (f : EuclideanSpace ℝ (Fin d) → ℝ)
    (qLow qHigh : ℝ) : ℝ :=
  (L / supMeanQ f) * (bInfHigh f qHigh / kappaInf f) *
    (√(2 / Real.pi) * kappaInf f - bSupLow f qLow) * constQ f qLow

/-- Definitional equation for `potentialW`. -/
lemma potentialW_def {d : ℕ} (L : ℝ) (f : EuclideanSpace ℝ (Fin d) → ℝ) (qLow qHigh : ℝ) :
    potentialW L f qLow qHigh =
      (L / supMeanQ f) * (bInfHigh f qHigh / kappaInf f) *
        (√(2 / Real.pi) * kappaInf f - bSupLow f qLow) * constQ f qLow := by rfl

/-- Penalty weight `v = min(w / (4 log(α_↑ / α_↓)), 1)` (Definition 4, Eq. `eq:v`, L1356). -/
noncomputable def potentialV {d : ℕ} (p : ESParams) (L : ℝ) (f : EuclideanSpace ℝ (Fin d) → ℝ)
    (qLow qHigh : ℝ) : ℝ :=
  min (potentialW L f qLow qHigh / (4 * Real.log (p.αUp / p.αDown))) 1

/-- Definitional equation for `potentialV`. -/
lemma potentialV_def {d : ℕ} (p : ESParams) (L : ℝ) (f : EuclideanSpace ℝ (Fin d) → ℝ)
    (qLow qHigh : ℝ) :
    potentialV p L f qLow qHigh =
      min (potentialW L f qLow qHigh / (4 * Real.log (p.αUp / p.αDown))) 1 := by rfl

/-- Potential function `V(θ)` on `ESState d`, extended by `0` at `θ.1 = 0` and coinciding with
Definition 4, Eq. `eq:potential` (L1341–1346) for every `θ ∈ Θ_0`. -/
noncomputable def potential {d : ℕ} (p : ESParams) (L : ℝ) (f : EuclideanSpace ℝ (Fin d) → ℝ)
    (qLow qHigh : ℝ) (θ : ESState d) : ℝ :=
  if θ.1 = 0 then 0
  else
    Real.log (f θ.1) +
      potentialV p L f qLow qHigh *
        logPlus (potentialS p f qHigh * √(L * f θ.1) / (esSigma θ * supMeanQ f)) +
      potentialV p L f qLow qHigh *
        logPlus (esSigma θ * supMeanQ f / (potentialEll p f qLow * √(L * f θ.1)))

/-- Definitional equation for `potential`. -/
lemma potential_def {d : ℕ} (p : ESParams) (L : ℝ) (f : EuclideanSpace ℝ (Fin d) → ℝ)
    (qLow qHigh : ℝ) (θ : ESState d) :
    potential p L f qLow qHigh θ =
      if θ.1 = 0 then 0
      else
        Real.log (f θ.1) +
          potentialV p L f qLow qHigh *
            logPlus (potentialS p f qHigh * √(L * f θ.1) / (esSigma θ * supMeanQ f)) +
          potentialV p L f qLow qHigh *
            logPlus (esSigma θ * supMeanQ f / (potentialEll p f qLow * √(L * f θ.1))) := by rfl

/-! ### Structural Properties of Potential Constants and `potential` -/

section PotentialProps

variable {d : ℕ} {L U : ℝ} {f : EuclideanSpace ℝ (Fin d) → ℝ}

private lemma esStateZero_nonempty (hd : 0 < d) : (esStateZero d).Nonempty := by
  let e₀ : EuclideanSpace ℝ (Fin d) := WithLp.toLp 2 (Pi.single ⟨0, hd⟩ (1 : ℝ))
  exact ⟨(e₀, 0), mem_esStateZero.mpr fun h ↦ by
    have h0 : e₀ ⟨0, hd⟩ = 0 := by rw [show e₀ = 0 from h]; rfl
    simp [e₀] at h0⟩

/-- Nonemptiness of `Θ_0` at `θ` implies `0 < d`. -/
lemma pos_of_mem_esStateZero {θ : ESState d} (hθ : θ ∈ esStateZero d) : 0 < d := by
  by_contra h; obtain rfl : d = 0 := Nat.eq_zero_of_not_pos h
  exact mem_esStateZero.mp hθ (Subsingleton.elim _ _)

/-- Pointwise domination `𝔼[𝒬_z(θ)] ≤ E_𝒬` for `θ ∈ Θ_0` under Assumption 1. -/
lemma meanQ_le_supMeanQ (hf : SatisfiesAsm1 L U f) {θ : ESState d} (hθ : θ ∈ esStateZero d) :
    meanQ f θ ≤ supMeanQ f := by
  rw [supMeanQ_def]
  exact le_csSup ⟨(d : ℝ) * U, by rintro _ ⟨θ', _, rfl⟩; exact (lemma_variance_mean hf θ').2⟩
    ⟨θ, hθ, rfl⟩

/-- Lower bound `d * L ≤ E_𝒬` for `0 < d` under Assumption 1. -/
lemma mul_L_le_supMeanQ (hd : 0 < d) (hf : SatisfiesAsm1 L U f) :
    (d : ℝ) * L ≤ supMeanQ f := by
  obtain ⟨θ₀, hθ₀⟩ := esStateZero_nonempty hd
  exact (lemma_variance_mean hf θ₀).1.trans (meanQ_le_supMeanQ hf hθ₀)

/-- Upper bound `E_𝒬 ≤ d * U` for `0 < d` under Assumption 1. -/
lemma supMeanQ_le_mul_U (hd : 0 < d) (hf : SatisfiesAsm1 L U f) :
    supMeanQ f ≤ (d : ℝ) * U := by
  rw [supMeanQ_def]; refine csSup_le ((esStateZero_nonempty hd).image _) ?_
  rintro _ ⟨θ, _, rfl⟩; exact (lemma_variance_mean hf θ).2

/-- Strict positivity `0 < E_𝒬` for `0 < d` under Assumption 1. -/
lemma supMeanQ_pos (hd : 0 < d) (hf : SatisfiesAsm1 L U f) : 0 < supMeanQ f :=
  (mul_pos (Nat.cast_pos.mpr hd) hf.L_pos).trans_le (mul_L_le_supMeanQ hd hf)

/-- Strict positivity `0 < s` for `0 < d`, Assumption 1, and `q^high ∈ I_q^high(q^low)`. -/
lemma potentialS_pos (hd : 0 < d) (hf : SatisfiesAsm1 L U f) (p : ESParams)
    {qLow qHigh : ℝ} (hqHigh : qHigh ∈ intervalIqHigh p f qLow) :
    0 < potentialS p f qHigh := by
  rw [potentialS_def]
  exact mul_pos (mul_pos (Real.sqrt_pos.mpr two_pos) p.αUp_pos)
    (bInfHigh_pos hd hf (intervalIqHigh_subset_Ioo p f qLow hqHigh))

/-- Strict positivity `0 < ℓ` for `0 < d`, Assumption 1, and `q^low ∈ I_q`. -/
lemma potentialEll_pos (hd : 0 < d) (hf : SatisfiesAsm1 L U f) (p : ESParams)
    {qLow : ℝ} (hqLow : qLow ∈ intervalIq f) :
    0 < potentialEll p f qLow := by
  rw [potentialEll_def]
  obtain ⟨hv_lt, hqLow_hi, _⟩ := mem_intervalIq_bounds hd hf hqLow
  exact mul_pos (mul_pos (Real.sqrt_pos.mpr two_pos) p.αDown_pos)
    (bSupLow_pos hd hf ⟨hv_lt, hqLow_hi⟩)

/-- Strict separation `s < ℓ` for `q^low ∈ I_q` and `q^high ∈ I_q^high(q^low)` (L1405, L3435). -/
lemma potentialS_lt_potentialEll (hd : 0 < d) (hf : SatisfiesAsm1 L U f) (p : ESParams)
    {qLow qHigh : ℝ} (hqLow : qLow ∈ intervalIq f)
    (hqHigh : qHigh ∈ intervalIqHigh p f qLow) :
    potentialS p f qHigh < potentialEll p f qLow := by
  rw [potentialS_def, potentialEll_def]
  have h1 : p.αUp * bInfHigh f qHigh < p.αDown * bSupLow f qLow := by
    have := mul_lt_mul_of_pos_left
      (bInfHigh_lt_bSupLow_of_mem_intervalIqHigh hd hf hqLow hqHigh) p.αDown_pos
    rwa [← mul_assoc, mul_div_cancel₀ _ p.αDown_pos.ne'] at this
  nlinarith [Real.sqrt_pos.mpr two_pos]

/-- Strict positivity `0 < w` for `0 < d`, `f ∈ 𝒮_{d, L, U}`, `q^low ∈ I_q`, and
`q^high ∈ I_q^high(q^low)` (L3779–3781). -/
lemma potentialW_pos (hd : 0 < d) (hf : f ∈ classS d L U) {p : ESParams}
    {qLow qHigh : ℝ} (hqLow : qLow ∈ intervalIq f)
    (hqHigh : qHigh ∈ intervalIqHigh p f qLow) :
    0 < potentialW L f qLow qHigh := by
  obtain ⟨hf1, hf2⟩ := mem_classS.mp hf
  obtain ⟨_, _, hbSup_lt⟩ := mem_intervalIq_bounds hd hf1 hqLow
  rw [potentialW_def]
  refine mul_pos (mul_pos (mul_pos (div_pos hf1.L_pos (supMeanQ_pos hd hf1))
    (div_pos (bInfHigh_pos hd hf1 (intervalIqHigh_subset_Ioo p f qLow hqHigh))
      (zero_lt_one.trans_le (kappaInf_ge_one hd hf1)))) (by linarith))
    (lemma_cases_iii hd hf1 hf2 hqLow).1

/-- Strict positivity `0 < v` for `0 < d`, `f ∈ 𝒮_{d, L, U}`, `q^low ∈ I_q`, and
`q^high ∈ I_q^high(q^low)`. -/
lemma potentialV_pos (hd : 0 < d) (hf : f ∈ classS d L U) (p : ESParams)
    {qLow qHigh : ℝ} (hqLow : qLow ∈ intervalIq f)
    (hqHigh : qHigh ∈ intervalIqHigh p f qLow) :
    0 < potentialV p L f qLow qHigh := by
  rw [potentialV_def]
  exact lt_min (div_pos (potentialW_pos hd hf hqLow hqHigh)
    (mul_pos (by norm_num) p.log_ratio_pos)) zero_lt_one

/-- Upper bound `v ≤ 1` for all parameters. -/
lemma potentialV_le_one (p : ESParams) (L : ℝ) (f : EuclideanSpace ℝ (Fin d) → ℝ)
    (qLow qHigh : ℝ) :
    potentialV p L f qLow qHigh ≤ 1 := min_le_right _ _

/-- Identity `v * log(α_↑ / α_↓) = min(w / 4, log(α_↑ / α_↓))`. -/
lemma potentialV_mul_log_ratio (p : ESParams) (L : ℝ) (f : EuclideanSpace ℝ (Fin d) → ℝ)
    (qLow qHigh : ℝ) :
    potentialV p L f qLow qHigh * Real.log (p.αUp / p.αDown) =
      min (potentialW L f qLow qHigh / 4) (Real.log (p.αUp / p.αDown)) := by
  have hlog := p.log_ratio_pos
  rw [potentialV_def, min_mul_of_nonneg _ _ hlog.le, one_mul]; congr 1; field_simp [hlog.ne']

/-- Exact formula Eq. `eq:potential` (L1341–1346) for `potential` on `θ ∈ Θ_0`. -/
lemma potential_eq_of_mem_esStateZero (p : ESParams) (L : ℝ) (f : EuclideanSpace ℝ (Fin d) → ℝ)
    (qLow qHigh : ℝ) {θ : ESState d} (hθ : θ ∈ esStateZero d) :
    potential p L f qLow qHigh θ =
      Real.log (f θ.1) +
        potentialV p L f qLow qHigh *
          logPlus (potentialS p f qHigh * √(L * f θ.1) / (esSigma θ * supMeanQ f)) +
        potentialV p L f qLow qHigh *
          logPlus (esSigma θ * supMeanQ f / (potentialEll p f qLow * √(L * f θ.1))) := by
  rw [potential_def, ite_eq_right (mem_esStateZero.mp hθ)]

/-- Measurability of `potential p L f qLow qHigh` on `ESState d`. -/
lemma measurable_potential (p : ESParams) (L : ℝ) {f : EuclideanSpace ℝ (Fin d) → ℝ}
    (hf : Measurable f) (qLow qHigh : ℝ) :
    Measurable (potential p L f qLow qHigh) := by
  rw [show potential p L f qLow qHigh = fun θ : ESState d ↦
    if θ.1 = 0 then 0
    else Real.log (f θ.1) +
      potentialV p L f qLow qHigh *
        logPlus (potentialS p f qHigh * √(L * f θ.1) / (Real.exp θ.2 * supMeanQ f)) +
      potentialV p L f qLow qHigh *
        logPlus (Real.exp θ.2 * supMeanQ f / (potentialEll p f qLow * √(L * f θ.1))) from
    funext fun θ ↦ by rw [potential_def, esSigma_def]]
  have hf1 : Measurable (fun θ : ESState d ↦ f θ.1) := hf.comp measurable_fst
  have hsq : Measurable (fun θ : ESState d ↦ √(L * f θ.1)) :=
    Real.continuous_sqrt.measurable.comp (measurable_const.mul hf1)
  have hexp : Measurable (fun θ : ESState d ↦ Real.exp θ.2 * supMeanQ f) :=
    (Real.continuous_exp.measurable.comp measurable_snd).mul measurable_const
  refine Measurable.ite (measurable_fst (measurableSet_singleton 0)) measurable_const ?_
  exact ((Real.measurable_log.comp hf1).add
    (measurable_const.mul (measurable_logPlus.comp ((measurable_const.mul hsq).div hexp)))).add
    (measurable_const.mul (measurable_logPlus.comp (hexp.div (measurable_const.mul hsq))))

/-- Lower bound `log(f m) ≤ V(θ)` for `θ ∈ Θ_0` when `0 ≤ v` (Section IV.A, L1308). -/
lemma log_le_potential_of_nonneg (p : ESParams) (L : ℝ) (f : EuclideanSpace ℝ (Fin d) → ℝ)
    (qLow qHigh : ℝ) (hv : 0 ≤ potentialV p L f qLow qHigh) {θ : ESState d}
    (hθ : θ ∈ esStateZero d) :
    Real.log (f θ.1) ≤ potential p L f qLow qHigh θ := by
  rw [potential_eq_of_mem_esStateZero p L f qLow qHigh hθ]
  linarith [mul_nonneg hv (logPlus_nonneg
      (potentialS p f qHigh * √(L * f θ.1) / (esSigma θ * supMeanQ f))),
    mul_nonneg hv (logPlus_nonneg
      (esSigma θ * supMeanQ f / (potentialEll p f qLow * √(L * f θ.1))))]

/-- Lower bound `log(f m) ≤ V(θ)` for `θ ∈ Θ_0`, `f ∈ 𝒮_{d, L, U}`, `q^low ∈ I_q`, and
`q^high ∈ I_q^high(q^low)` (Section IV.A, L1308). -/
lemma log_le_potential (hf : f ∈ classS d L U) (p : ESParams) {qLow qHigh : ℝ}
    (hqLow : qLow ∈ intervalIq f) (hqHigh : qHigh ∈ intervalIqHigh p f qLow)
    {θ : ESState d} (hθ : θ ∈ esStateZero d) :
    Real.log (f θ.1) ≤ potential p L f qLow qHigh θ :=
  log_le_potential_of_nonneg p L f qLow qHigh
    (potentialV_pos (pos_of_mem_esStateZero hθ) hf p hqLow hqHigh).le hθ

end PotentialProps

/-! ### Lemma 6 (`lemma:potential_decrease`): Pointwise Potential Step Bounds -/

section Lemma6

variable {d : ℕ} {L U : ℝ} {f : EuclideanSpace ℝ (Fin d) → ℝ}

private lemma log_esNext_div_nonpos (hf1 : SatisfiesAsm1 L U f) (p : ESParams)
    {θ : ESState d} (hθ : θ ∈ esStateZero d) {y : EuclideanSpace ℝ (Fin d)}
    (hnext : (esNext p f θ y).1 ≠ 0) :
    Real.log (f (esNext p f θ y).1 / f θ.1) ≤ 0 := by
  have hfm := hf1.pos_of_ne_zero θ.1 (mem_esStateZero.mp hθ)
  have hfm' := hf1.pos_of_ne_zero _ hnext
  exact Real.log_nonpos (div_pos hfm' hfm).le ((div_le_one hfm).mpr (esNext_objective_le p f θ y))

private lemma log_esSigma_esNext_div (p : ESParams) (f : EuclideanSpace ℝ (Fin d) → ℝ)
    (θ : ESState d) (z : EuclideanSpace ℝ (Fin d)) :
    Real.log (esSigma (esNext p f θ z) / esSigma θ) =
      if f (θ.1 + esSigma θ • z) ≤ f θ.1 then Real.log p.αUp else Real.log p.αDown := by
  rw [esSigma_esNext]; split_ifs <;> rw [mul_div_cancel_left₀ _ (esSigma_pos θ).ne']

private lemma abs_log_esSigma_esNext_div_lt (p : ESParams) (f : EuclideanSpace ℝ (Fin d) → ℝ)
    (θ : ESState d) (z : EuclideanSpace ℝ (Fin d)) :
    |Real.log (esSigma (esNext p f θ z) / esSigma θ)| < Real.log (p.αUp / p.αDown) := by
  rw [log_esSigma_esNext_div, p.log_ratio_eq_add]; split_ifs
  · rw [abs_of_pos p.log_αUp_pos]; linarith [p.log_inv_αDown_pos]
  · rw [abs_of_neg p.log_αDown_neg, show -Real.log p.αDown = Real.log (1 / p.αDown) by
      rw [one_div, Real.log_inv]]
    linarith [p.log_αUp_pos]

private lemma potential_next_sub_decomp (hf : f ∈ classS d L U) (p : ESParams)
    {qLow qHigh : ℝ} (hqLow : qLow ∈ intervalIq f) (hqHigh : qHigh ∈ intervalIqHigh p f qLow)
    {θ : ESState d} (hθ : θ ∈ esStateZero d) {y : EuclideanSpace ℝ (Fin d)}
    (hnext : (esNext p f θ y).1 ≠ 0) :
    let θ' := esNext p f θ y; let E := supMeanQ f; let s := potentialS p f qHigh
    let ℓ := potentialEll p f qLow; let v := potentialV p L f qLow qHigh
    let indS : ℝ := if E * esSigma θ' ≤ s * √(L * f θ'.1) then 1 else 0
    let indL : ℝ := if ℓ * √(L * f θ'.1) ≤ E * esSigma θ' then 1 else 0
    let indUp : ℝ := if f (θ.1 + esSigma θ • y) ≤ f θ.1 then 1 else 0
    let indDown : ℝ := if f θ.1 < f (θ.1 + esSigma θ • y) then 1 else 0
    let Δs : ℝ := Real.log (p.αUp / p.αDown) * indS * indDown - Real.log p.αUp * indS +
        Real.log (s * √(L * f θ.1) / (esSigma θ * E)) * indS -
        logPlus (s * √(L * f θ.1) / (esSigma θ * E))
    let Δℓ : ℝ := Real.log (p.αUp / p.αDown) * indL * indUp - Real.log (1 / p.αDown) * indL +
        Real.log (esSigma θ * E / (ℓ * √(L * f θ.1))) * indL -
        logPlus (esSigma θ * E / (ℓ * √(L * f θ.1)))
    potential p L f qLow qHigh θ' - potential p L f qLow qHigh θ =
      (1 + (indS - indL) * (v / 2)) * Real.log (f θ'.1 / f θ.1) + v * Δs + v * Δℓ := by
  intro θ' E s ℓ v indS indL indUp indDown Δs Δℓ
  have hd := pos_of_mem_esStateZero hθ; have hf1 := (mem_classS.mp hf).1
  have hfm := hf1.pos_of_ne_zero θ.1 (mem_esStateZero.mp hθ)
  have hfm' := hf1.pos_of_ne_zero θ'.1 hnext
  have hL := hf1.L_pos; have hE := supMeanQ_pos hd hf1
  have hs := potentialS_pos hd hf1 p hqHigh; have hℓ := potentialEll_pos hd hf1 p hqLow
  have hσ := esSigma_pos θ; have hσ' := esSigma_pos θ'
  have hsq := Real.sqrt_pos.mpr (mul_pos hL hfm); have hsq' := Real.sqrt_pos.mpr (mul_pos hL hfm')
  rw [potential_eq_of_mem_esStateZero p L f qLow qHigh (mem_esStateZero.mpr hnext),
    potential_eq_of_mem_esStateZero p L f qLow qHigh hθ]
  have hlps : logPlus (s * √(L * f θ'.1) / (esSigma θ' * E)) =
      Real.log (s * √(L * f θ'.1) / (esSigma θ' * E)) * indS := by
    rw [logPlus_eq_ite (div_pos (mul_pos hs hsq') (mul_pos hσ' hE)).le]
    have hiff : 1 ≤ s * √(L * f θ'.1) / (esSigma θ' * E) ↔
        E * esSigma θ' ≤ s * √(L * f θ'.1) := by rw [one_le_div (mul_pos hσ' hE), mul_comm]
    dsimp only [indS]; split_ifs with h1 h2 h2 <;> [ring; exact (h2 (hiff.mp h1)).elim;
      exact (h1 (hiff.mpr h2)).elim; ring]
  have hlpl : logPlus (esSigma θ' * E / (ℓ * √(L * f θ'.1))) =
      Real.log (esSigma θ' * E / (ℓ * √(L * f θ'.1))) * indL := by
    rw [logPlus_eq_ite (div_pos (mul_pos hσ' hE) (mul_pos hℓ hsq')).le]
    have hiff : 1 ≤ esSigma θ' * E / (ℓ * √(L * f θ'.1)) ↔
        ℓ * √(L * f θ'.1) ≤ E * esSigma θ' := by rw [one_le_div (mul_pos hℓ hsq'), mul_comm E]
    dsimp only [indL]; split_ifs with h1 h2 h2 <;> [ring; exact (h2 (hiff.mp h1)).elim;
      exact (h1 (hiff.mpr h2)).elim; ring]
  have hlog_sq : Real.log (√(L * f θ'.1) / √(L * f θ.1)) = (1 / 2) * Real.log (f θ'.1 / f θ.1) := by
    rw [← Real.sqrt_div (mul_pos hL hfm').le,
      show L * f θ'.1 / (L * f θ.1) = f θ'.1 / f θ.1 by field_simp [hL.ne'],
      Real.log_sqrt (div_pos hfm' hfm).le, one_div_mul_eq_div]
  have hlog_sig_s : Real.log (esSigma θ / esSigma θ') =
      Real.log (p.αUp / p.αDown) * indDown - Real.log p.αUp := by
    rw [show esSigma θ / esSigma θ' = (esSigma θ' / esSigma θ)⁻¹ by rw [inv_div],
      Real.log_inv, log_esSigma_esNext_div]; dsimp only [indDown]
    by_cases hle : f (θ.1 + esSigma θ • y) ≤ f θ.1
    · rw [ite_eq_left hle, ite_eq_right (not_lt.mpr hle)]; ring
    · rw [ite_eq_right hle, ite_eq_left (not_le.mp hle),
        Real.log_div p.αUp_pos.ne' p.αDown_pos.ne']; ring
  have hlog_sig_l : Real.log (esSigma θ' / esSigma θ) =
      Real.log (p.αUp / p.αDown) * indUp - Real.log (1 / p.αDown) := by
    rw [log_esSigma_esNext_div, one_div, Real.log_inv]; dsimp only [indUp]
    by_cases hle : f (θ.1 + esSigma θ • y) ≤ f θ.1
    · rw [ite_eq_left hle, ite_eq_left hle, Real.log_div p.αUp_pos.ne' p.αDown_pos.ne']; ring
    · rw [ite_eq_right hle, ite_eq_right hle]; ring
  have hexp_s : Real.log (s * √(L * f θ'.1) / (esSigma θ' * E)) =
      Real.log (s * √(L * f θ.1) / (esSigma θ * E)) +
        (1 / 2) * Real.log (f θ'.1 / f θ.1) + Real.log (esSigma θ / esSigma θ') := by
    have hsplit : s * √(L * f θ'.1) / (esSigma θ' * E) =
        (s * √(L * f θ.1) / (esSigma θ * E)) *
          (√(L * f θ'.1) / √(L * f θ.1)) * (esSigma θ / esSigma θ') := by
      field_simp [hE.ne', hσ.ne', hσ'.ne', hsq.ne']
    rw [hsplit, Real.log_mul (by positivity) (div_pos hσ hσ').ne',
      Real.log_mul (by positivity) (div_pos hsq' hsq).ne', hlog_sq]
  have hexp_l : Real.log (esSigma θ' * E / (ℓ * √(L * f θ'.1))) =
      Real.log (esSigma θ * E / (ℓ * √(L * f θ.1))) -
        (1 / 2) * Real.log (f θ'.1 / f θ.1) + Real.log (esSigma θ' / esSigma θ) := by
    have hsplit : esSigma θ' * E / (ℓ * √(L * f θ'.1)) =
        (esSigma θ * E / (ℓ * √(L * f θ.1))) /
          (√(L * f θ'.1) / √(L * f θ.1)) * (esSigma θ' / esSigma θ) := by
      field_simp [hℓ.ne', hsq.ne', hsq'.ne', hσ.ne']
    rw [hsplit, Real.log_mul (by positivity) (div_pos hσ' hσ).ne',
      Real.log_div (by positivity) (div_pos hsq' hsq).ne', hlog_sq]
  change Real.log (f θ'.1) + v * logPlus (s * √(L * f θ'.1) / (esSigma θ' * E)) +
      v * logPlus (esSigma θ' * E / (ℓ * √(L * f θ'.1))) -
    (Real.log (f θ.1) + v * logPlus (s * √(L * f θ.1) / (esSigma θ * E)) +
      v * logPlus (esSigma θ * E / (ℓ * √(L * f θ.1)))) = _
  rw [hlps, hlpl, hexp_s, hexp_l, hlog_sig_s, hlog_sig_l]; dsimp only [Δs, Δℓ]
  linarith [(Real.log_div hfm'.ne' hfm.ne').symm]

private lemma mul_ind_sub_logPlus_nonpos (x : ℝ) {ind : ℝ} (hind : ind = 0 ∨ ind = 1) :
    Real.log x * ind - logPlus x ≤ 0 := by
  rcases hind with rfl | rfl <;> simp [logPlus_nonneg x, log_le_logPlus x]

/-- **Lemma 6, general upper bound (`lemma:potential_decrease`, Eq. 36
`eq:general_potential_decrease`)**:
`V(θ_{t+1}) - V(θ_t) ≤ (1 - v / 2) log(f(m_{t+1}) / f(m_t)) + v log(α_↑ / α_↓)`. -/
theorem lemma_potential_decrease_upper (hf : f ∈ classS d L U) (p : ESParams)
    {qLow qHigh : ℝ} (hqLow : qLow ∈ intervalIq f) (hqHigh : qHigh ∈ intervalIqHigh p f qLow)
    {θ : ESState d} (hθ : θ ∈ esStateZero d) {y : EuclideanSpace ℝ (Fin d)}
    (hnext : (esNext p f θ y).1 ≠ 0) :
    potential p L f qLow qHigh (esNext p f θ y) - potential p L f qLow qHigh θ ≤
      (1 - potentialV p L f qLow qHigh / 2) *
        Real.log (f (esNext p f θ y).1 / f θ.1) +
      potentialV p L f qLow qHigh * Real.log (p.αUp / p.αDown) := by
  have hd := pos_of_mem_esStateZero hθ; have hf1 := (mem_classS.mp hf).1
  have hv_pos := potentialV_pos hd hf p hqLow hqHigh
  have hs_lt_l := potentialS_lt_potentialEll hd hf1 p hqLow hqHigh
  have hsq' := Real.sqrt_pos.mpr (mul_pos hf1.L_pos (hf1.pos_of_ne_zero _ hnext))
  have hlog_f_nonpos := log_esNext_div_nonpos hf1 p hθ hnext
  rw [potential_next_sub_decomp hf p hqLow hqHigh hθ hnext]
  set θ' := esNext p f θ y; set E := supMeanQ f; set s := potentialS p f qHigh
  set ℓ := potentialEll p f qLow; set v := potentialV p L f qLow qHigh
  set indS : ℝ := if E * esSigma θ' ≤ s * √(L * f θ'.1) then 1 else 0
  set indL : ℝ := if ℓ * √(L * f θ'.1) ≤ E * esSigma θ' then 1 else 0
  set indUp : ℝ := if f (θ.1 + esSigma θ • y) ≤ f θ.1 then 1 else 0
  set indDown : ℝ := if f θ.1 < f (θ.1 + esSigma θ • y) then 1 else 0
  have hindS : indS = 0 ∨ indS = 1 := by dsimp only [indS]; split_ifs <;> simp
  have hindL : indL = 0 ∨ indL = 1 := by dsimp only [indL]; split_ifs <;> simp
  have hexcl : indS + indL ≤ 1 := by
    dsimp only [indS, indL]; split_ifs <;> [nlinarith [hs_lt_l, hsq']; norm_num; norm_num; norm_num]
  have hfirst : (1 + (indS - indL) * (v / 2)) * Real.log (f θ'.1 / f θ.1) ≤
      (1 - v / 2) * Real.log (f θ'.1 / f θ.1) :=
    mul_le_mul_of_nonpos_right
      (by rcases hindS with h | h <;> rcases hindL with h' | h' <;> nlinarith [hv_pos])
      hlog_f_nonpos
  have hind_prod : indS * indDown + indL * indUp ≤ 1 := by
    have hU : 0 ≤ indUp ∧ indUp ≤ 1 := by dsimp only [indUp]; split_ifs <;> norm_num
    have hD : 0 ≤ indDown ∧ indDown ≤ 1 := by dsimp only [indDown]; split_ifs <;> norm_num
    rcases hindS with h | h <;> rcases hindL with h' | h' <;> nlinarith
  have hpen_s := mul_ind_sub_logPlus_nonpos (s * √(L * f θ.1) / (esSigma θ * E)) hindS
  have hpen_l := mul_ind_sub_logPlus_nonpos (esSigma θ * E / (ℓ * √(L * f θ.1))) hindL
  have hup_nn : 0 ≤ Real.log p.αUp * indS :=
    mul_nonneg p.log_αUp_pos.le (by rcases hindS with h | h <;> linarith)
  have hdn_nn : 0 ≤ Real.log (1 / p.αDown) * indL :=
    mul_nonneg p.log_inv_αDown_pos.le (by rcases hindL with h | h <;> linarith)
  have hmul : Real.log (p.αUp / p.αDown) * (indS * indDown + indL * indUp) ≤
      Real.log (p.αUp / p.αDown) := by
    simpa [mul_one] using mul_le_mul_of_nonneg_left hind_prod p.log_ratio_pos.le
  nlinarith [mul_le_mul_of_nonneg_left (by linarith :
    (Real.log (p.αUp / p.αDown) * indS * indDown - Real.log p.αUp * indS +
      Real.log (s * √(L * f θ.1) / (esSigma θ * E)) * indS -
      logPlus (s * √(L * f θ.1) / (esSigma θ * E))) +
    (Real.log (p.αUp / p.αDown) * indL * indUp - Real.log (1 / p.αDown) * indL +
      Real.log (esSigma θ * E / (ℓ * √(L * f θ.1))) * indL -
      logPlus (esSigma θ * E / (ℓ * √(L * f θ.1)))) ≤ Real.log (p.αUp / p.αDown)) hv_pos.le]

/-- **Lemma 6, strict lower bound (`lemma:potential_decrease`, Eq. 37
`eq:constant_lower_bound_of_V`)**:
`(1 + v) log(f(m_{t+1}) / f(m_t)) - 2 v log(α_↑ / α_↓) < V(θ_{t+1}) - V(θ_t)`. -/
theorem lemma_potential_decrease_lower (hf : f ∈ classS d L U) (p : ESParams)
    {qLow qHigh : ℝ} (hqLow : qLow ∈ intervalIq f) (hqHigh : qHigh ∈ intervalIqHigh p f qLow)
    {θ : ESState d} (hθ : θ ∈ esStateZero d) {y : EuclideanSpace ℝ (Fin d)}
    (hnext : (esNext p f θ y).1 ≠ 0) :
    (1 + potentialV p L f qLow qHigh) * Real.log (f (esNext p f θ y).1 / f θ.1) -
        2 * potentialV p L f qLow qHigh * Real.log (p.αUp / p.αDown) <
      potential p L f qLow qHigh (esNext p f θ y) - potential p L f qLow qHigh θ := by
  have hd := pos_of_mem_esStateZero hθ; have hf1 := (mem_classS.mp hf).1
  have hv_pos := potentialV_pos hd hf p hqLow hqHigh
  have hfm := hf1.pos_of_ne_zero θ.1 (mem_esStateZero.mp hθ)
  have hfm' := hf1.pos_of_ne_zero _ hnext
  have hL := hf1.L_pos; have hE := supMeanQ_pos hd hf1
  have hs := potentialS_pos hd hf1 p hqHigh; have hℓ := potentialEll_pos hd hf1 p hqLow
  have hσ := esSigma_pos θ; have hσ' := esSigma_pos (esNext p f θ y)
  have hsq' := Real.sqrt_pos.mpr (mul_pos hL hfm')
  have hlog_f_nonpos := log_esNext_div_nonpos hf1 p hθ hnext
  rw [potential_eq_of_mem_esStateZero p L f qLow qHigh (mem_esStateZero.mpr hnext),
    potential_eq_of_mem_esStateZero p L f qLow qHigh hθ]
  let a₁ : ℝ := esSigma (esNext p f θ y) * √(f θ.1) / (esSigma θ * √(f (esNext p f θ y).1))
  let b₁ : ℝ := potentialS p f qHigh * √(L * f (esNext p f θ y).1) /
    (esSigma (esNext p f θ y) * supMeanQ f)
  let b₂ : ℝ := esSigma (esNext p f θ y) * supMeanQ f /
    (potentialEll p f qLow * √(L * f (esNext p f θ y).1))
  have ha₁_pos : 0 < a₁ := by positivity
  have hab₁ : a₁ * b₁ = potentialS p f qHigh * √(L * f θ.1) / (esSigma θ * supMeanQ f) := by
    dsimp only [a₁, b₁]
    rw [Real.sqrt_mul hL.le (f (esNext p f θ y).1), Real.sqrt_mul hL.le (f θ.1)]
    field_simp [hσ.ne', hσ'.ne', hE.ne', (Real.sqrt_pos.mpr hfm').ne']
  have hab₂ : a₁⁻¹ * b₂ = esSigma θ * supMeanQ f / (potentialEll p f qLow * √(L * f θ.1)) := by
    dsimp only [a₁, b₂]
    rw [Real.sqrt_mul hL.le (f (esNext p f θ y).1), Real.sqrt_mul hL.le (f θ.1)]
    field_simp [hσ.ne', hσ'.ne', hℓ.ne', (Real.sqrt_pos.mpr hL).ne',
      (Real.sqrt_pos.mpr hfm).ne', (Real.sqrt_pos.mpr hfm').ne']
  have habs_a₁ : |Real.log a₁| < Real.log (p.αUp / p.αDown) -
      (1 / 2) * Real.log (f (esNext p f θ y).1 / f θ.1) := by
    have ha₁_eq : a₁ = (esSigma (esNext p f θ y) / esSigma θ) /
        √(f (esNext p f θ y).1 / f θ.1) := by
      dsimp only [a₁]; rw [Real.sqrt_div hfm'.le]
      field_simp [hσ.ne', (Real.sqrt_pos.mpr hfm).ne', (Real.sqrt_pos.mpr hfm').ne']
    have hlog_a₁ : Real.log a₁ = Real.log (esSigma (esNext p f θ y) / esSigma θ) -
        (1 / 2) * Real.log (f (esNext p f θ y).1 / f θ.1) := by
      rw [ha₁_eq, Real.log_div (div_pos hσ' hσ).ne' (Real.sqrt_pos.mpr (div_pos hfm' hfm)).ne',
        Real.log_sqrt (div_pos hfm' hfm).le]; ring
    have htri := abs_sub (Real.log (esSigma (esNext p f θ y) / esSigma θ))
      ((1 / 2) * Real.log (f (esNext p f θ y).1 / f θ.1))
    rw [← hlog_a₁, abs_of_nonpos (by linarith :
      (1 / 2) * Real.log (f (esNext p f θ y).1 / f θ.1) ≤ 0)] at htri
    linarith [abs_log_esSigma_esNext_div_lt p f θ y]
  have hterm₁ : -Real.log (p.αUp / p.αDown) + (1 / 2) * Real.log (f (esNext p f θ y).1 / f θ.1) <
      logPlus b₁ - logPlus (potentialS p f qHigh * √(L * f θ.1) / (esSigma θ * supMeanQ f)) := by
    rw [← hab₁]; linarith [logPlus_mul_le ha₁_pos (div_pos (mul_pos hs hsq') (mul_pos hσ' hE)),
      logPlus_le_abs_log a₁, habs_a₁]
  have hterm₂ : -Real.log (p.αUp / p.αDown) + (1 / 2) * Real.log (f (esNext p f θ y).1 / f θ.1) <
      logPlus b₂ - logPlus (esSigma θ * supMeanQ f / (potentialEll p f qLow * √(L * f θ.1))) := by
    rw [← hab₂]; have hlog_inv : |Real.log a₁⁻¹| = |Real.log a₁| := by rw [Real.log_inv, abs_neg]
    linarith [logPlus_mul_le (inv_pos.mpr ha₁_pos) (div_pos (mul_pos hσ' hE) (mul_pos hℓ hsq')),
      logPlus_le_abs_log a₁⁻¹, habs_a₁, hlog_inv]
  dsimp only [b₁, b₂] at hterm₁ hterm₂
  nlinarith [mul_lt_mul_of_pos_left hterm₁ hv_pos, mul_lt_mul_of_pos_left hterm₂ hv_pos,
    (Real.log_div hfm'.ne' hfm.ne').symm]

/-- **Lemma 6(i), small step-size bound (`lemma:potential_decrease`, Eq. 38
`eq:small_sigma_potential_decrease`)**:
if `σ < s √(L f(m)) / (α_↑ E_𝒬)`, then
`V(θ_{t+1}) - V(θ_t) ≤ v (log(α_↑ / α_↓) · 𝟙_{f(m + σ y) > f(m)} - log α_↑)`. -/
theorem lemma_potential_decrease_small (hf : f ∈ classS d L U) (p : ESParams)
    {qLow qHigh : ℝ} (hqLow : qLow ∈ intervalIq f) (hqHigh : qHigh ∈ intervalIqHigh p f qLow)
    {θ : ESState d} (hθ : θ ∈ esStateZero d) {y : EuclideanSpace ℝ (Fin d)}
    (hnext : (esNext p f θ y).1 ≠ 0)
    (hσ_small : esSigma θ < potentialS p f qHigh * √(L * f θ.1) / (p.αUp * supMeanQ f)) :
    potential p L f qLow qHigh (esNext p f θ y) - potential p L f qLow qHigh θ ≤
      potentialV p L f qLow qHigh *
        (Real.log (p.αUp / p.αDown) * (if f θ.1 < f (θ.1 + esSigma θ • y) then 1 else 0) -
          Real.log p.αUp) := by
  have hd := pos_of_mem_esStateZero hθ; have hf1 := (mem_classS.mp hf).1
  have hv_pos := potentialV_pos hd hf p hqLow hqHigh
  have hs_lt_l := potentialS_lt_potentialEll hd hf1 p hqLow hqHigh
  have hE := supMeanQ_pos hd hf1; have hℓ := potentialEll_pos hd hf1 p hqLow
  have hσ := esSigma_pos θ
  have hsq := Real.sqrt_pos.mpr (mul_pos hf1.L_pos (hf1.pos_of_ne_zero θ.1 (mem_esStateZero.mp hθ)))
  have hlog_f_nonpos := log_esNext_div_nonpos hf1 p hθ hnext
  rw [potential_next_sub_decomp hf p hqLow hqHigh hθ hnext]
  set θ' := esNext p f θ y; set E := supMeanQ f; set s := potentialS p f qHigh
  set ℓ := potentialEll p f qLow; set v := potentialV p L f qLow qHigh
  set indS : ℝ := if E * esSigma θ' ≤ s * √(L * f θ'.1) then 1 else 0
  set indL : ℝ := if ℓ * √(L * f θ'.1) ≤ E * esSigma θ' then 1 else 0
  set indUp : ℝ := if f (θ.1 + esSigma θ • y) ≤ f θ.1 then 1 else 0
  set indDown : ℝ := if f θ.1 < f (θ.1 + esSigma θ • y) then 1 else 0
  have hindS : indS = 0 ∨ indS = 1 := by dsimp only [indS]; split_ifs <;> simp
  have hindL : indL = 0 ∨ indL = 1 := by dsimp only [indL]; split_ifs <;> simp
  have hfirst_nonpos : (1 + (indS - indL) * (v / 2)) * Real.log (f θ'.1 / f θ.1) ≤ 0 :=
    mul_nonpos_of_nonneg_of_nonpos
      (by have := potentialV_le_one p L f qLow qHigh
          rcases hindS with h | h <;> rcases hindL with h' | h' <;> nlinarith) hlog_f_nonpos
  have hprod_lt : p.αUp * esSigma θ * E < s * √(L * f θ.1) := by
    linarith [(lt_div_iff₀ (mul_pos p.αUp_pos hE)).mp hσ_small]
  have hs_ratio_gt : p.αUp < s * √(L * f θ.1) / (esSigma θ * E) := by
    rw [lt_div_iff₀ (mul_pos hσ hE)]; linarith
  have hl_arg_pos : 0 < esSigma θ * E / (ℓ * √(L * f θ.1)) := by positivity
  have hl_ratio_lt : p.αUp * (esSigma θ * E / (ℓ * √(L * f θ.1))) < 1 := by
    rw [mul_div_assoc', div_lt_one (mul_pos hℓ hsq)]; nlinarith [hs_lt_l, hsq]
  have hΔℓ_nonpos : Real.log (p.αUp / p.αDown) * indL * indUp - Real.log (1 / p.αDown) * indL +
      Real.log (esSigma θ * E / (ℓ * √(L * f θ.1))) * indL -
      logPlus (esSigma θ * E / (ℓ * √(L * f θ.1))) ≤ 0 := by
    rw [logPlus_of_le_one hl_arg_pos.le (by nlinarith [p.one_lt_αUp, hl_arg_pos]), sub_zero]
    rcases hindL with hl0 | hl1
    · rw [hl0]; ring_nf; exact le_rfl
    · rw [hl1, mul_one, mul_one, mul_one]
      have h1 := Real.log_lt_log (mul_pos p.αUp_pos hl_arg_pos) hl_ratio_lt
      rw [Real.log_mul p.αUp_pos.ne' hl_arg_pos.ne', Real.log_one] at h1
      have hU_le1 : indUp ≤ 1 := by dsimp only [indUp]; split_ifs <;> norm_num
      nlinarith [p.log_ratio_eq_add, p.log_ratio_pos]
  have hΔs_le : Real.log (p.αUp / p.αDown) * indS * indDown - Real.log p.αUp * indS +
      Real.log (s * √(L * f θ.1) / (esSigma θ * E)) * indS -
      logPlus (s * √(L * f θ.1) / (esSigma θ * E)) ≤
      Real.log (p.αUp / p.αDown) * indDown - Real.log p.αUp := by
    rw [logPlus_of_one_le (p.one_lt_αUp.trans hs_ratio_gt).le]
    have hindD_nn : 0 ≤ indDown := by dsimp only [indDown]; split_ifs <;> norm_num
    have hlog_gt := Real.log_lt_log p.αUp_pos hs_ratio_gt
    rcases hindS with hs0 | hs1
    · rw [hs0]; nlinarith [p.log_ratio_pos]
    · rw [hs1]; linarith
  nlinarith [mul_le_mul_of_nonneg_left hΔs_le hv_pos.le,
    mul_nonpos_of_nonneg_of_nonpos hv_pos.le hΔℓ_nonpos]

/-- **Lemma 6(ii), large step-size bound (`lemma:potential_decrease`, Eq. 39
`eq:large_sigma_potential_decrease`)**:
if `ℓ √(L f(m)) / (α_↓ E_𝒬) < σ`, then
`V(θ_{t+1}) - V(θ_t) ≤ v (log(α_↑ / α_↓) · 𝟙_{f(m + σ y) ≤ f(m)} - log(1 / α_↓))`. -/
theorem lemma_potential_decrease_large (hf : f ∈ classS d L U) (p : ESParams)
    {qLow qHigh : ℝ} (hqLow : qLow ∈ intervalIq f) (hqHigh : qHigh ∈ intervalIqHigh p f qLow)
    {θ : ESState d} (hθ : θ ∈ esStateZero d) {y : EuclideanSpace ℝ (Fin d)}
    (hnext : (esNext p f θ y).1 ≠ 0)
    (hσ_large : potentialEll p f qLow * √(L * f θ.1) / (p.αDown * supMeanQ f) < esSigma θ) :
    potential p L f qLow qHigh (esNext p f θ y) - potential p L f qLow qHigh θ ≤
      potentialV p L f qLow qHigh *
        (Real.log (p.αUp / p.αDown) * (if f (θ.1 + esSigma θ • y) ≤ f θ.1 then 1 else 0) -
          Real.log (1 / p.αDown)) := by
  have hd := pos_of_mem_esStateZero hθ; have hf1 := (mem_classS.mp hf).1
  have hv_le1 := potentialV_le_one p L f qLow qHigh
  have hs_lt_l := potentialS_lt_potentialEll hd hf1 p hqLow hqHigh
  have hL := hf1.L_pos; have hE := supMeanQ_pos hd hf1
  have hs := potentialS_pos hd hf1 p hqHigh; have hℓ := potentialEll_pos hd hf1 p hqLow
  have hσ := esSigma_pos θ
  have hsq := Real.sqrt_pos.mpr (mul_pos hL (hf1.pos_of_ne_zero θ.1 (mem_esStateZero.mp hθ)))
  have hsq' := Real.sqrt_pos.mpr (mul_pos hL (hf1.pos_of_ne_zero _ hnext))
  have hlog_f_nonpos := log_esNext_div_nonpos hf1 p hθ hnext
  rw [potential_next_sub_decomp hf p hqLow hqHigh hθ hnext]
  set θ' := esNext p f θ y; set E := supMeanQ f; set s := potentialS p f qHigh
  set ℓ := potentialEll p f qLow; set v := potentialV p L f qLow qHigh
  have hprod_gt : ℓ * √(L * f θ.1) < p.αDown * esSigma θ * E := by
    linarith [(div_lt_iff₀ (mul_pos p.αDown_pos hE)).mp hσ_large]
  have hσ'_ge : esSigma θ * p.αDown ≤ esSigma θ' := by
    dsimp only [θ']; rw [esSigma_esNext]; split_ifs
    · exact mul_le_mul_of_nonneg_left p.αDown_lt_αUp.le hσ.le
    · exact le_rfl
  have hnext_gt : ℓ * √(L * f θ'.1) < E * esSigma θ' := by
    have hsq'_le : √(L * f θ'.1) ≤ √(L * f θ.1) :=
      Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left (esNext_objective_le p f θ y) hL.le)
    calc ℓ * √(L * f θ'.1) ≤ ℓ * √(L * f θ.1) := mul_le_mul_of_nonneg_left hsq'_le hℓ.le
      _ < p.αDown * esSigma θ * E := hprod_gt
      _ = E * (esSigma θ * p.αDown) := by ring
      _ ≤ E * esSigma θ' := mul_le_mul_of_nonneg_left hσ'_ge hE.le
  have hlt_σE : p.αDown * esSigma θ * E < esSigma θ * E := by
    nlinarith [p.αDown_lt_one, mul_pos hσ hE]
  have hs_arg_lt1 : s * √(L * f θ.1) / (esSigma θ * E) < 1 := by
    rw [div_lt_one (mul_pos hσ hE)]; nlinarith [hs_lt_l, hsq]
  have hl_arg_gt1 : 1 < esSigma θ * E / (ℓ * √(L * f θ.1)) := by
    rw [one_lt_div (mul_pos hℓ hsq)]; linarith
  rw [ite_eq_right (not_le.mpr (by nlinarith [hs_lt_l, hsq'])), ite_eq_left hnext_gt.le,
    logPlus_of_le_one (by positivity) hs_arg_lt1.le, logPlus_of_one_le hl_arg_gt1.le]
  linarith [mul_nonpos_of_nonneg_of_nonpos (by linarith : 0 ≤ 1 + (0 - 1) * (v / 2)) hlog_f_nonpos]

/-- **Absolute one-step potential difference bound (Appendix H, Eq. 113, L4243–4247)**:
`|V(θ_{t+1}) - V(θ_t)| ≤ (1 + v) |log(f(m_{t+1}) / f(m_t))| + 2 v log(α_↑ / α_↓)`. -/
theorem abs_potential_next_sub_le (hf : f ∈ classS d L U) (p : ESParams)
    {qLow qHigh : ℝ} (hqLow : qLow ∈ intervalIq f) (hqHigh : qHigh ∈ intervalIqHigh p f qLow)
    {θ : ESState d} (hθ : θ ∈ esStateZero d) {y : EuclideanSpace ℝ (Fin d)}
    (hnext : (esNext p f θ y).1 ≠ 0) :
    |potential p L f qLow qHigh (esNext p f θ y) - potential p L f qLow qHigh θ| ≤
      (1 + potentialV p L f qLow qHigh) *
        |Real.log (f (esNext p f θ y).1 / f θ.1)| +
      2 * potentialV p L f qLow qHigh * Real.log (p.αUp / p.αDown) := by
  have hv_pos := potentialV_pos (pos_of_mem_esStateZero hθ) hf p hqLow hqHigh
  have hv_le1 := potentialV_le_one p L f qLow qHigh
  have hlog_nonpos := log_esNext_div_nonpos (mem_classS.mp hf).1 p hθ hnext
  have hup := lemma_potential_decrease_upper hf p hqLow hqHigh hθ hnext
  have hlo := (lemma_potential_decrease_lower hf p hqLow hqHigh hθ hnext).le
  rw [abs_of_nonpos hlog_nonpos]
  refine abs_le.mpr ⟨by linarith, ?_⟩
  have h1 := mul_nonpos_of_nonneg_of_nonpos (by linarith :
    0 ≤ 1 - potentialV p L f qLow qHigh / 2) hlog_nonpos
  have hnn := mul_nonneg (by linarith : 0 ≤ 1 + potentialV p L f qLow qHigh)
    (by linarith : 0 ≤ -Real.log (f (esNext p f θ y).1 / f θ.1))
  linarith [mul_pos hv_pos p.log_ratio_pos]

end Lemma6


end Papers.arxiv_2209_12467
