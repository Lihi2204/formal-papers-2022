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
public import Papers.arxiv_2209_12467.InvarianceAndMartingale
public import Papers.arxiv_2209_12467.FirstOrderBounds
public import Papers.arxiv_2209_12467.LogProgressBounds
public import Papers.arxiv_2209_12467.SuccessProbability
public import Papers.arxiv_2209_12467.Potential
public import Papers.arxiv_2209_12467.PotentialDrift
public import Papers.arxiv_2209_12467.PotentialVariance

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.LinearAlgebra.Matrix.Symmetric
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.Probability.Distributions.Gaussian.Fernique
import Mathlib.Topology.Instances.EReal.Lemmas

/-!
# Upper Convergence Rate Bound and Asymptotic Scaling for the (1+1)-ES

Formalizes Section IV.C (`Upper Convergence Rate Bound`, Theorem 1 `theorem:lower`, Corollary 4
`cor:upper`, and the quadratic trace identity) of Morinaga, Fukuchi, Sakuma, and Akimoto
(`arXiv:2209.12467v4`), under standard Lean axioms.

## Main declarations
- `IsAdmissiblePair`, `pairDrift`, `upperConvRateBound`: admissible `(q^low, q^high)` pairs,
  per-pair drift value, and the supremum bound `B_{d, L, U}^upper` (Eq. `eq:B`).
- `ae_limsup_log_obj_le_neg_pairDrift`, `thm_upper_convergence_rate_ae`,
  `thm_upper_convergence_rate`, `thm_upper_convergence_rate_ge`: Theorem 1 (`theorem:lower`).
- `uniform_bInfHigh_near`, `uniform_bSupLow_near`, `uniform_kappaInf_near_two`,
  `uniform_mem_intervalIq`, `uniform_constQ_near`, `uniform_potentialW_ratio_near`,
  `potentialW_le_mul_div_supMeanQ`: uniform high-dimensional asymptotics as `d → ∞`.
- `normalizedUpperRate`, `sInf_normalizedUpperRate_classP_eq`, `div_supMeanQ_ge`, `cor_upper`,
  `cor_upper_liminf_limsup`: Corollary 4 (`cor:upper`, claims (i), (ii), repaired (iii), and
  `L / E_𝒬 ≥ L / (d U)`).
- `quadFormObj`, `supMeanQ_quadFormObj_eq_trace`, `div_supMeanQ_quadFormObj_eq_div_trace`:
  exact trace identity `L / E_𝒬 = L / Tr(H)` for symmetric quadratic forms `f(x) = (1/2) xᵀ H x`
  whose eigenvalues lie in `[L, U]` (`cor:upper`, L1765).

## Source correspondence (`template.tex`, `arXiv:2209.12467v4`)
- Section IV.C, Theorem 1 (`theorem:lower`, Eq. `eq:B`, L1680–1741)
- Section IV.C, Corollary 4 (`cor:upper`, Eq. `eq:order_B`, L1744–1833)

## Formalization Notes
In Corollary 4(iii) (`cor:upper`, Eq. `eq:order_B`, L1754–1763), the paper asserts that the
limit `lim_{d → ∞} inf_h (B_{d, L, U}^upper / min(L / E_𝒬, log(α_↑ / α_↓)))` exists in `(0, ∞)`
for arbitrary `d`-dependent hyperparameters `(α_↑, α_↓)`; when `log(α_↑ / α_↓)` oscillates at
scale `1 / d`, this ratio can oscillate between positive finite constants without converging.
`cor_upper` and `cor_upper_liminf_limsup` formalize the sharp uniform two-sided asymptotic bounds
(`0 < liminf ≤ limsup < ⊤`). See `README.md#formalization-notes`.
-/

public section

open MeasureTheory ProbabilityTheory Filter Topology
open scoped Real InnerProductSpace NNReal

namespace Papers.arxiv_2209_12467

/-! ### Upper Convergence Rate Bound Constant (`eq:B`) -/

/-- Admissible pair `(q^low, q^high)` for `p_target` on `f` (`eq:ptarget_condition`, L1336). -/
def IsAdmissiblePair {d : ℕ} (p : ESParams) (f : EuclideanSpace ℝ (Fin d) → ℝ)
    (qLow qHigh : ℝ) : Prop :=
  qLow ∈ intervalIq f ∧ qHigh ∈ intervalIqHigh p f qLow ∧
    qLow < p.pTarget ∧ p.pTarget < qHigh

/-- Characterization of `IsAdmissiblePair`. -/
lemma isAdmissiblePair_iff {d : ℕ} (p : ESParams) (f : EuclideanSpace ℝ (Fin d) → ℝ)
    (qLow qHigh : ℝ) :
    IsAdmissiblePair p f qLow qHigh ↔
      qLow ∈ intervalIq f ∧ qHigh ∈ intervalIqHigh p f qLow ∧
        qLow < p.pTarget ∧ p.pTarget < qHigh := by rfl

/-- Unscaled per-pair drift value
`min (w / 4) (log (α_↑ / α_↓)) · min (p_target - q^low) (q^high - p_target)`. -/
noncomputable def pairDrift {d : ℕ} (p : ESParams) (L : ℝ) (f : EuclideanSpace ℝ (Fin d) → ℝ)
    (qLow qHigh : ℝ) : ℝ :=
  min (potentialW L f qLow qHigh / 4) (Real.log (p.αUp / p.αDown)) *
    min (p.pTarget - qLow) (qHigh - p.pTarget)

/-- Definitional equation for `pairDrift`. -/
lemma pairDrift_def {d : ℕ} (p : ESParams) (L : ℝ) (f : EuclideanSpace ℝ (Fin d) → ℝ)
    (qLow qHigh : ℝ) :
    pairDrift p L f qLow qHigh =
      min (potentialW L f qLow qHigh / 4) (Real.log (p.αUp / p.αDown)) *
        min (p.pTarget - qLow) (qHigh - p.pTarget) := by rfl

/-- Upper convergence rate bound `B_{d, L, U}^upper` (Theorem 1, Eq. `eq:B`, L1689–1698). -/
noncomputable def upperConvRateBound {d : ℕ} (p : ESParams) (L : ℝ)
    (f : EuclideanSpace ℝ (Fin d) → ℝ) : ℝ :=
  (1 / 2) * sSup {r : ℝ | ∃ qLow qHigh, IsAdmissiblePair p f qLow qHigh ∧
    r = pairDrift p L f qLow qHigh}

/-- Definitional equation for `upperConvRateBound`. -/
lemma upperConvRateBound_def {d : ℕ} (p : ESParams) (L : ℝ)
    (f : EuclideanSpace ℝ (Fin d) → ℝ) :
    upperConvRateBound p L f =
      (1 / 2) * sSup {r : ℝ | ∃ qLow qHigh, IsAdmissiblePair p f qLow qHigh ∧
        r = pairDrift p L f qLow qHigh} := by rfl

section UpperBoundProps

variable {d : ℕ} {L U : ℝ} {f : EuclideanSpace ℝ (Fin d) → ℝ}

/-- Strict positivity of `pairDrift` on any admissible pair for `f ∈ classS d L U`. -/
lemma pairDrift_pos (hd : 0 < d) (hf : f ∈ classS d L U) (p : ESParams)
    {qLow qHigh : ℝ} (hpair : IsAdmissiblePair p f qLow qHigh) :
    0 < pairDrift p L f qLow qHigh := by
  obtain ⟨hqLow, hqHigh, hlo, hhi⟩ := isAdmissiblePair_iff p f qLow qHigh |>.mp hpair
  rw [pairDrift_def]
  exact mul_pos
    (lt_min (div_pos (potentialW_pos hd hf hqLow hqHigh) (by norm_num)) p.log_ratio_pos)
    (lt_min (sub_pos.mpr hlo) (sub_pos.mpr hhi))

/-- Upper bound `pairDrift p L f qLow qHigh ≤ log(α_↑ / α_↓) * (1 / 2)` for any admissible pair. -/
lemma pairDrift_le_log_ratio_mul_half (p : ESParams) (L : ℝ)
    (f : EuclideanSpace ℝ (Fin d) → ℝ) {qLow qHigh : ℝ}
    (hpair : IsAdmissiblePair p f qLow qHigh) :
    pairDrift p L f qLow qHigh ≤ Real.log (p.αUp / p.αDown) * (1 / 2) := by
  obtain ⟨_, hqHigh, hlo, hhi⟩ := (isAdmissiblePair_iff p f qLow qHigh).mp hpair
  have hqHigh_Ioo := intervalIqHigh_subset_Ioo p f qLow hqHigh
  have hmin_nn : 0 ≤ min (p.pTarget - qLow) (qHigh - p.pTarget) :=
    le_min (sub_pos.mpr hlo).le (sub_pos.mpr hhi).le
  have hmin_le : min (p.pTarget - qLow) (qHigh - p.pTarget) ≤ 1 / 2 :=
    (min_le_right _ _).trans (by linarith [hqHigh_Ioo.2, p.pTarget_pos])
  rw [pairDrift_def]
  exact (mul_le_mul_of_nonneg_right (min_le_right _ _) hmin_nn).trans
    (mul_le_mul_of_nonneg_left hmin_le p.log_ratio_pos.le)

/-- Boundedness above of the set of admissible per-pair drifts. -/
lemma bddAbove_pairDrift_set (p : ESParams) (L : ℝ) (f : EuclideanSpace ℝ (Fin d) → ℝ) :
    BddAbove {r : ℝ | ∃ qLow qHigh, IsAdmissiblePair p f qLow qHigh ∧
      r = pairDrift p L f qLow qHigh} :=
  ⟨Real.log (p.αUp / p.αDown) * (1 / 2), by
    rintro _ ⟨qLow, qHigh, hpair, rfl⟩
    exact pairDrift_le_log_ratio_mul_half p L f hpair⟩

/-- Nonemptiness of the set of admissible per-pair drifts whenever `p_target ∈ I_q`. -/
lemma nonempty_pairDrift_set (hd : 0 < d) (hf : SatisfiesAsm1 L U f) (p : ESParams)
    (hp : p.pTarget ∈ intervalIq f) :
    {r : ℝ | ∃ qLow qHigh, IsAdmissiblePair p f qLow qHigh ∧
      r = pairDrift p L f qLow qHigh}.Nonempty := by
  obtain ⟨qLow, qHigh, hqLow, hqHigh, hlo, hhi⟩ := exists_qLow_qHigh_of_mem_intervalIq hd hf p hp
  exact ⟨pairDrift p L f qLow qHigh, qLow, qHigh,
    (isAdmissiblePair_iff p f qLow qHigh).mpr ⟨hqLow, hqHigh, hlo, hhi⟩, rfl⟩

/-- Any admissible pair gives a lower bound `(1 / 2) * pairDrift ≤ upperConvRateBound`. -/
lemma le_upperConvRateBound (p : ESParams) (L : ℝ) (f : EuclideanSpace ℝ (Fin d) → ℝ)
    {qLow qHigh : ℝ} (hpair : IsAdmissiblePair p f qLow qHigh) :
    (1 / 2) * pairDrift p L f qLow qHigh ≤ upperConvRateBound p L f := by
  rw [upperConvRateBound_def]
  exact mul_le_mul_of_nonneg_left
    (le_csSup (bddAbove_pairDrift_set p L f) ⟨qLow, qHigh, hpair, rfl⟩) (by norm_num)

/-- Strict positivity `0 < B_{d, L, U}^upper` when `0 < d`, `f ∈ classS d L U`, and
`p_target ∈ I_q` (Theorem 1, Eq. `eq:B`). -/
lemma upperConvRateBound_pos (hd : 0 < d) (hf : f ∈ classS d L U) (p : ESParams)
    (hp : p.pTarget ∈ intervalIq f) :
    0 < upperConvRateBound p L f := by
  obtain ⟨qLow, qHigh, hqLow, hqHigh, hlo, hhi⟩ :=
    exists_qLow_qHigh_of_mem_intervalIq hd (mem_classS.mp hf).1 p hp
  have hpair : IsAdmissiblePair p f qLow qHigh :=
    (isAdmissiblePair_iff p f qLow qHigh).mpr ⟨hqLow, hqHigh, hlo, hhi⟩
  exact (mul_pos (by norm_num) (pairDrift_pos hd hf p hpair)).trans_le
    (le_upperConvRateBound p L f hpair)

/-- Upper bound criterion for `upperConvRateBound`: if `(1 / 2) * pairDrift ≤ C` for every
admissible pair and `0 ≤ C`, then `upperConvRateBound ≤ C`. -/
lemma upperConvRateBound_le_of_forall (p : ESParams) (L : ℝ) (f : EuclideanSpace ℝ (Fin d) → ℝ)
    {C : ℝ} (hC : 0 ≤ C)
    (hle : ∀ qLow qHigh, IsAdmissiblePair p f qLow qHigh →
      (1 / 2) * pairDrift p L f qLow qHigh ≤ C) :
    upperConvRateBound p L f ≤ C := by
  rw [upperConvRateBound_def]
  have hsup : sSup {r : ℝ | ∃ qLow qHigh, IsAdmissiblePair p f qLow qHigh ∧
      r = pairDrift p L f qLow qHigh} ≤ 2 * C :=
    Real.sSup_le (by rintro _ ⟨qLow, qHigh, hpair, rfl⟩; linarith [hle qLow qHigh hpair])
      (by linarith)
  linarith

end UpperBoundProps

/-! ### Theorem 1: Upper Convergence Rate Bound (`theorem:lower`) -/

section Theorem1

private lemma limsup_ereal_le_of_le_add_tendsto_zero {a b ε : ℕ → ℝ}
    (hle : ∀ᶠ t in atTop, b t ≤ a t + ε t) (hε : Tendsto ε atTop (𝓝 0)) :
    limsup (fun t ↦ (b t : EReal)) atTop ≤ limsup (fun t ↦ (a t : EReal)) atTop := by
  by_contra hnot; push Not at hnot
  obtain ⟨r₁, hr₁a, hr₁b⟩ := EReal.exists_between_coe_real hnot
  obtain ⟨r₂, hr₂₁, hr₂b⟩ := EReal.exists_between_coe_real hr₁b
  have hδ : 0 < r₂ - r₁ := sub_pos.mpr (EReal.coe_lt_coe_iff.mp hr₂₁)
  have ha_ev : ∀ᶠ t in atTop, a t < r₁ :=
    (eventually_lt_of_limsup_lt hr₁a).mono fun _ ht ↦ EReal.coe_lt_coe_iff.mp ht
  have hb_ev : ∀ᶠ t in atTop, (b t : EReal) ≤ (r₂ : EReal) := by
    filter_upwards [hle, ha_ev, hε.eventually (gt_mem_nhds hδ)] with t ht ha hεt
    exact EReal.coe_le_coe_iff.mpr (by linarith)
  exact not_lt.mpr (limsup_le_of_le (by isBoundedDefault) hb_ev) hr₂b

private lemma limsup_ereal_half_mul_le {a : ℕ → ℝ} {c : ℝ}
    (h : limsup (fun t ↦ (a t : EReal)) atTop ≤ (c : EReal)) :
    limsup (fun t ↦ (((1 / 2 : ℝ) * a t : ℝ) : EReal)) atTop ≤ (((1 / 2 : ℝ) * c : ℝ) : EReal) := by
  by_contra hnot; push Not at hnot
  obtain ⟨r, hcr, hlt⟩ := EReal.exists_between_coe_real hnot
  have hr : c < 2 * r := by linarith [EReal.coe_lt_coe_iff.mp hcr]
  have ha_lt : limsup (fun t ↦ (a t : EReal)) atTop < ((2 * r : ℝ) : EReal) :=
    h.trans_lt (EReal.coe_lt_coe_iff.mpr hr)
  have hev : ∀ᶠ t in atTop, (((1 / 2 : ℝ) * a t : ℝ) : EReal) ≤ (r : EReal) :=
    (eventually_lt_of_limsup_lt ha_lt).mono fun t ht ↦
      EReal.coe_le_coe_iff.mpr (by linarith [EReal.coe_lt_coe_iff.mp ht])
  exact not_lt.mpr (limsup_le_of_le (by isBoundedDefault) hev) hlt

/-- Per-pair almost-sure logarithmic objective-value upper rate bound (key step of Theorem 1):
for `3 < d`, `f ∈ classS d L U`, an admissible pair `(qLow, qHigh)`, and `θ₀ ∈ esStateZero d`,
almost surely `limsup (1 / (2 t)) log (f(m_t) / f(m_0)) ≤ -(1 / 2) * pairDrift p L f qLow qHigh`.
-/
theorem ae_limsup_log_obj_le_neg_pairDrift {Ω : Type*} [MeasurableSpace Ω]
    {d : ℕ} (hd : 3 < d) {L U : ℝ} {P : Measure Ω} [IsProbabilityMeasure P]
    (p : ESParams) {f : EuclideanSpace ℝ (Fin d) → ℝ} (hf : f ∈ classS d L U)
    {qLow qHigh : ℝ} (hpair : IsAdmissiblePair p f qLow qHigh)
    {θ₀ : ESState d} (hθ₀ : θ₀ ∈ esStateZero d)
    {z : ℕ → Ω → EuclideanSpace ℝ (Fin d)} (hz : ∀ k, Measurable (z k))
    (hindep : iIndepFun z P)
    (hlaw : ∀ k, HasLaw (z k) (stdGaussian (EuclideanSpace ℝ (Fin d))) P) :
    ∀ᵐ ω ∂P,
      limsup (fun t : ℕ ↦
        (((2 * (t : ℝ))⁻¹ * Real.log (f (esChain p f θ₀ z t ω).1 / f θ₀.1) : ℝ) : EReal)) atTop ≤
      (((-(1 / 2 * pairDrift p L f qLow qHigh)) : ℝ) : EReal) := by
  have hd_pos : 0 < d := by omega
  have hf1 := (mem_classS.mp hf).1
  obtain ⟨hqLow, hqHigh, _, _⟩ := (isAdmissiblePair_iff p f qLow qHigh).mp hpair
  let ℱ := esFiltration p hf1.measurable θ₀ hz
  let X : ℕ → Ω → ℝ := fun k ω ↦ potential p L f qLow qHigh (esChain p f θ₀ z k ω)
  have hX_adapt : StronglyAdapted ℱ X := fun t ↦
    ((measurable_potential p L hf1.measurable qLow qHigh).comp
      (measurable_esChain_esFiltration p hf1.measurable θ₀ hz t)).stronglyMeasurable
  have hX_L2 : ∀ t, MemLp (X t) 2 P :=
    memLp_two_potential_esChain hd hf p hqLow hqHigh hθ₀ hz hindep hlaw
  have hX_int : ∀ t, Integrable (X t) P := fun t ↦ (hX_L2 t).integrable one_le_two
  have hZ_L2 : ∀ t, MemLp (fun ω ↦ X (t + 1) ω - P[X (t + 1) | ℱ t] ω) 2 P :=
    memLp_two_potential_martingaleDiff hd hf p hqLow hqHigh hθ₀ hz hindep hlaw
  have hC1 : ∀ t, P[fun ω ↦ X (t + 1) ω - X t ω | ℱ t] ≤ᵐ[P]
      fun _ ↦ -pairDrift p L f qLow qHigh := fun t ↦ by
    rw [pairDrift_def]
    exact cor_expected_potential_decrease hd_pos hf p hqLow hqHigh hθ₀ hz hindep hlaw t
      ((hX_int (t + 1)).sub (hX_int t))
  have hC3 := lemma_v_variance_bound hd hf p hqLow hqHigh hθ₀ hz hindep hlaw
  have hlimV := ae_limsup_rate_le_of_condExp_le hX_adapt hX_int hZ_L2 hC1 hC3
  have hmem_ae := ae_esChain_mem_esStateZero hd_pos p hf1.measurable hθ₀ hz hindep hlaw
  filter_upwards [hlimV, hmem_ae] with ω hV hmem
  have hfm0 : 0 < f θ₀.1 := hf1.pos_of_ne_zero θ₀.1 (mem_esStateZero.mp hθ₀)
  let c₀ : ℝ := potential p L f qLow qHigh θ₀ - Real.log (f θ₀.1)
  have hε_lim : Tendsto (fun t : ℕ ↦ (1 / 2 : ℝ) * ((t : ℝ)⁻¹ * c₀)) atTop (𝓝 0) := by
    have h1 : Tendsto (fun t : ℕ ↦ (t : ℝ)⁻¹ * c₀) atTop (𝓝 0) := by
      have hinv : Tendsto (fun t : ℕ ↦ (t : ℝ)⁻¹) atTop (𝓝 0) :=
        tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop
      simpa only [zero_mul] using hinv.mul (tendsto_const_nhds (x := c₀))
    simpa only [mul_zero] using (tendsto_const_nhds (x := (1 / 2 : ℝ))).mul h1
  have hle_ev : ∀ᶠ t : ℕ in atTop,
      (2 * (t : ℝ))⁻¹ * Real.log (f (esChain p f θ₀ z t ω).1 / f θ₀.1) ≤
        (1 / 2 : ℝ) * ((t : ℝ)⁻¹ * (X t ω - X 0 ω)) + (1 / 2 : ℝ) * ((t : ℝ)⁻¹ * c₀) := by
    refine Eventually.of_forall fun t ↦ ?_
    have hfmt : 0 < f (esChain p f θ₀ z t ω).1 :=
      hf1.pos_of_ne_zero _ (mem_esStateZero.mp (hmem t))
    have hlogV : Real.log (f (esChain p f θ₀ z t ω).1) ≤ X t ω :=
      log_le_potential hf p hqLow hqHigh (hmem t)
    have hX0 : X 0 ω = potential p L f qLow qHigh θ₀ := by simp only [X, esChain_zero]
    rw [Real.log_div hfmt.ne' hfm0.ne', show (2 * (t : ℝ))⁻¹ = (1 / 2 : ℝ) * (t : ℝ)⁻¹ by
      rw [mul_inv, one_div]]
    have ht_nn : (0 : ℝ) ≤ (t : ℝ)⁻¹ := inv_nonneg.mpr (Nat.cast_nonneg t)
    have hdiff : Real.log (f (esChain p f θ₀ z t ω).1) - Real.log (f θ₀.1) ≤
        (X t ω - X 0 ω) + c₀ := by dsimp only [c₀]; rw [hX0]; linarith
    nlinarith
  have h1 := limsup_ereal_le_of_le_add_tendsto_zero hle_ev hε_lim
  have h2 := limsup_ereal_half_mul_le hV
  have hEq : (((1 / 2 : ℝ) * -pairDrift p L f qLow qHigh : ℝ) : EReal) =
      (((-(1 / 2 * pairDrift p L f qLow qHigh)) : ℝ) : EReal) := by
    congr 1; ring
  exact h1.trans (h2.trans_eq hEq)

/-- Almost-sure upper rate formulation of **Theorem 1** (`theorem:lower`, L1680–1741):
for `3 < d`, `f ∈ classS d L U`, `h ∈ classT γ f` with unique global minimum `xOpt`,
initial state `θTilde₀` with `θTilde₀.1 ≠ xOpt` and `h θTilde₀.1 ≤ γ`, and `p_target ∈ I_q`,
almost surely `limsup_{t → ∞} (1 / t) log (‖m̃_t - xOpt‖ / ‖m̃_0 - xOpt‖) ≤ -B_{d, L, U}^upper`. -/
theorem thm_upper_convergence_rate_ae {Ω : Type*} [MeasurableSpace Ω]
    {d : ℕ} (hd : 3 < d) {L U γ : ℝ} {P : Measure Ω} [IsProbabilityMeasure P]
    (p : ESParams) {f h : EuclideanSpace ℝ (Fin d) → ℝ}
    (hf : f ∈ classS d L U) (hh : h ∈ classT γ f)
    {xOpt : EuclideanSpace ℝ (Fin d)} (hxOpt : ∀ x, x ≠ xOpt → h xOpt < h x)
    {θTilde₀ : ESState d} (hθ₀ : θTilde₀.1 ≠ xOpt) (hγ : h θTilde₀.1 ≤ γ)
    (hp : p.pTarget ∈ intervalIq f)
    {z : ℕ → Ω → EuclideanSpace ℝ (Fin d)} (hz : ∀ k, Measurable (z k))
    (hindep : iIndepFun z P)
    (hlaw : ∀ k, HasLaw (z k) (stdGaussian (EuclideanSpace ℝ (Fin d))) P) :
    ∀ᵐ ω ∂P,
      limsup (fun t : ℕ ↦ logDistRate (fun k ↦ (esChain p h θTilde₀ z k ω).1) xOpt t) atTop ≤
        ((-upperConvRateBound p L f : ℝ) : EReal) := by
  have hd_pos : 0 < d := by omega
  have hf1 := (mem_classS.mp hf).1
  let θ₀ : ESState d := esTranslateState (-xOpt) θTilde₀
  have hθ₀_ne : θ₀.1 ≠ 0 := by
    rw [esTranslateState_fst]
    intro heq
    exact hθ₀ (by simpa [add_eq_zero_iff_eq_neg] using heq)
  have hθ₀_mem : θ₀ ∈ esStateZero d := mem_esStateZero.mpr hθ₀_ne
  have htr : esTranslateState xOpt θ₀ = θTilde₀ := by
    apply Prod.ext
    · simp only [θ₀, esTranslateState_fst]; abel
    · simp only [θ₀, esTranslateState_snd]
  have hγ' : h (esTranslateState xOpt θ₀).1 ≤ γ := by rwa [htr]
  have hfnorm := prop_f_norm_limsup hd_pos hf1 hh hxOpt p hθ₀_ne hγ' hz hindep hlaw
  rw [htr] at hfnorm
  let S : Set ℝ := {r : ℝ | ∃ qLow qHigh, IsAdmissiblePair p f qLow qHigh ∧
    r = pairDrift p L f qLow qHigh}
  have hS_ne : S.Nonempty := nonempty_pairDrift_set hd_pos hf1 p hp
  have hS_bdd : BddAbove S := bddAbove_pairDrift_set p L f
  have hex : ∀ n : ℕ, ∃ qLow qHigh, IsAdmissiblePair p f qLow qHigh ∧
      sSup S - 1 / ((n : ℝ) + 1) < pairDrift p L f qLow qHigh := fun n ↦ by
    have hlt : sSup S - 1 / ((n : ℝ) + 1) < sSup S := by
      have : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
      linarith
    obtain ⟨r, ⟨qLow, qHigh, hpair, rfl⟩, hr⟩ := (lt_csSup_iff hS_bdd hS_ne).mp hlt
    exact ⟨qLow, qHigh, hpair, hr⟩
  choose qL qH hpair_seq hdrift_seq using hex
  have hae_all : ∀ᵐ ω ∂P, ∀ n : ℕ,
      limsup (fun t : ℕ ↦
        (((2 * (t : ℝ))⁻¹ * Real.log (f (esChain p f θ₀ z t ω).1 / f θ₀.1) : ℝ) : EReal)) atTop ≤
      (((-(1 / 2 * pairDrift p L f (qL n) (qH n))) : ℝ) : EReal) :=
    ae_all_iff.mpr fun n ↦
      ae_limsup_log_obj_le_neg_pairDrift hd p hf (hpair_seq n) hθ₀_mem hz hindep hlaw
  filter_upwards [hfnorm, hae_all] with ω hEq hbound
  rw [hEq]
  by_contra hnot; push Not at hnot
  obtain ⟨r, hBr, hlt_r⟩ := EReal.exists_between_coe_real hnot
  have hδ : 0 < r - (-upperConvRateBound p L f) := sub_pos.mpr (EReal.coe_lt_coe_iff.mp hBr)
  obtain ⟨n, hn⟩ := exists_nat_gt (1 / (2 * (r - (-upperConvRateBound p L f))))
  have hn_pos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  have hinv_lt : (1 / 2 : ℝ) * (1 / ((n : ℝ) + 1)) < r - (-upperConvRateBound p L f) := by
    have h1 : 1 / (2 * (r - (-upperConvRateBound p L f))) < (n : ℝ) + 1 := by linarith
    have h2 : 1 / ((n : ℝ) + 1) < 2 * (r - (-upperConvRateBound p L f)) := by
      rw [div_lt_iff₀ hn_pos]; rw [div_lt_iff₀ (by positivity)] at h1; linarith
    linarith
  have hle_n : ((-(1 / 2 * pairDrift p L f (qL n) (qH n)) : ℝ) : EReal) < (r : EReal) := by
    refine EReal.coe_lt_coe_iff.mpr ?_
    have hsup_eq : upperConvRateBound p L f = (1 / 2) * sSup S := upperConvRateBound_def p L f
    linarith [hdrift_seq n]
  exact not_lt.mpr (hbound n) (hle_n.trans hlt_r)

/-- **Theorem 1 (`theorem:lower`, L1680–1741)**: for `3 < d`, `f ∈ classS d L U`, `h ∈ classT γ f`
with unique global minimum `xOpt`, `θTilde₀` with `θTilde₀.1 ≠ xOpt` and `h θTilde₀.1 ≤ γ`, and
`p_target ∈ I_q`, any upper convergence rate `exp(-crUpper)` satisfies
`exp(-crUpper) ≤ exp(-B_{d, L, U}^upper) < 1`. -/
theorem thm_upper_convergence_rate {Ω : Type*} [MeasurableSpace Ω]
    {d : ℕ} (hd : 3 < d) {L U γ : ℝ} {P : Measure Ω} [IsProbabilityMeasure P]
    (p : ESParams) {f h : EuclideanSpace ℝ (Fin d) → ℝ}
    (hf : f ∈ classS d L U) (hh : h ∈ classT γ f)
    {xOpt : EuclideanSpace ℝ (Fin d)} (hxOpt : ∀ x, x ≠ xOpt → h xOpt < h x)
    {θTilde₀ : ESState d} (hθ₀ : θTilde₀.1 ≠ xOpt) (hγ : h θTilde₀.1 ≤ γ)
    (hp : p.pTarget ∈ intervalIq f)
    {z : ℕ → Ω → EuclideanSpace ℝ (Fin d)} (hz : ∀ k, Measurable (z k))
    (hindep : iIndepFun z P)
    (hlaw : ∀ k, HasLaw (z k) (stdGaussian (EuclideanSpace ℝ (Fin d))) P)
    {crUpper : ℝ} (hcr : IsUpperConvergenceRate P p h xOpt θTilde₀ z crUpper) :
    Real.exp (-crUpper) ≤ Real.exp (-upperConvRateBound p L f) ∧
      Real.exp (-upperConvRateBound p L f) < 1 := by
  have : (ae P).NeBot := ae_neBot.mpr (IsProbabilityMeasure.ne_zero P)
  have hae := (thm_upper_convergence_rate_ae hd p hf hh hxOpt hθ₀ hγ hp hz hindep hlaw).and
    (isUpperConvergenceRate_iff.mp hcr)
  obtain ⟨_, hle, heq⟩ := hae.exists
  rw [heq] at hle
  refine ⟨Real.exp_le_exp.mpr (EReal.coe_le_coe_iff.mp hle), ?_⟩
  rw [Real.exp_lt_one_iff, neg_lt_zero]
  exact upperConvRateBound_pos (by omega) hf p hp

/-- Logarithmic exponent form of Theorem 1 (`theorem:lower`): under the hypotheses of
`thm_upper_convergence_rate`, `0 < upperConvRateBound p L f ≤ crUpper`. -/
theorem thm_upper_convergence_rate_ge {Ω : Type*} [MeasurableSpace Ω]
    {d : ℕ} (hd : 3 < d) {L U γ : ℝ} {P : Measure Ω} [IsProbabilityMeasure P]
    (p : ESParams) {f h : EuclideanSpace ℝ (Fin d) → ℝ}
    (hf : f ∈ classS d L U) (hh : h ∈ classT γ f)
    {xOpt : EuclideanSpace ℝ (Fin d)} (hxOpt : ∀ x, x ≠ xOpt → h xOpt < h x)
    {θTilde₀ : ESState d} (hθ₀ : θTilde₀.1 ≠ xOpt) (hγ : h θTilde₀.1 ≤ γ)
    (hp : p.pTarget ∈ intervalIq f)
    {z : ℕ → Ω → EuclideanSpace ℝ (Fin d)} (hz : ∀ k, Measurable (z k))
    (hindep : iIndepFun z P)
    (hlaw : ∀ k, HasLaw (z k) (stdGaussian (EuclideanSpace ℝ (Fin d))) P)
    {crUpper : ℝ} (hcr : IsUpperConvergenceRate P p h xOpt θTilde₀ z crUpper) :
    0 < upperConvRateBound p L f ∧ upperConvRateBound p L f ≤ crUpper := by
  obtain ⟨hexp_le, hexp_lt⟩ :=
    thm_upper_convergence_rate hd p hf hh hxOpt hθ₀ hγ hp hz hindep hlaw hcr
  exact ⟨by linarith [Real.exp_lt_one_iff.mp hexp_lt],
    neg_le_neg_iff.mp (Real.exp_le_exp.mp hexp_le)⟩

end Theorem1

/-! ### Uniform High-Dimensional Asymptotics and Corollary 4 (`cor:upper`) -/

section UniformAsymptotics

/-- Uniform convergence `B_inf^high(q) → 2 Φ⁻¹(1 - q)` as `d → ∞` over all `f` satisfying
Assumption 1 with fixed `0 < L ≤ U` (proof of Corollary 4, L1800–1807). -/
theorem uniform_bInfHigh_near {L U : ℝ} (hL : 0 < L) (hLU : L ≤ U)
    {q : ℝ} (hq : q ∈ Set.Ioo (0 : ℝ) (1 / 2)) {ε : ℝ} (hε : 0 < ε) :
    ∃ D : ℕ, 0 < D ∧ ∀ d : ℕ, D ≤ d → ∀ f : EuclideanSpace ℝ (Fin d) → ℝ,
      SatisfiesAsm1 L U f → |bInfHigh f q - 2 * stdNormalInvCdf (1 - q)| < ε := by
  have hU : 0 < U := hL.trans_le hLU
  have hinv_pos : 0 < stdNormalInvCdf (1 - q) :=
    stdNormalInvCdf_pos (by linarith [hq.2]) (by linarith [hq.1])
  have h1q : 1 - q ∈ Set.Ioo (0 : ℝ) 1 := ⟨by linarith [hq.2], by linarith [hq.1]⟩
  have hcont : ContinuousAt stdNormalInvCdf (1 - q) :=
    continuousOn_stdNormalInvCdf.continuousAt (Ioo_mem_nhds h1q.1 h1q.2)
  set η : ℝ := min (1 / 2) (ε / (8 * stdNormalInvCdf (1 - q)))
  have hη_pos : 0 < η := lt_min (by norm_num) (by positivity)
  have hη_le_half : η ≤ 1 / 2 := min_le_left _ _
  have hη_mul : 2 * stdNormalInvCdf (1 - q) * η ≤ ε / 4 := by
    have h1 : η ≤ ε / (8 * stdNormalInvCdf (1 - q)) := min_le_right _ _
    have h2 : 8 * stdNormalInvCdf (1 - q) * η ≤ ε := by
      rwa [le_div_iff₀ (by positivity), mul_comm] at h1
    linarith
  obtain ⟨δ, hδ_pos, hδ⟩ := Metric.continuousAt_iff.mp hcont (ε / 4) (by positivity)
  set v₀ : ℝ := min (η ^ 2 * (1 - 2 * q) / 4) (η ^ 2 * δ / 2)
  have h12q_pos : 0 < 1 - 2 * q := by linarith [hq.2]
  have hv₀_pos : 0 < v₀ := lt_min (by positivity) (by positivity)
  obtain ⟨D, hD⟩ := exists_nat_ge (4 * U ^ 2 / (v₀ * L ^ 2))
  refine ⟨max 1 D, by omega, fun d hd f hf ↦ ?_⟩
  have hd_pos : 0 < d := by omega
  have hdR : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr hd_pos
  have hd_ge : 4 * U ^ 2 / (v₀ * L ^ 2) ≤ (d : ℝ) :=
    hD.trans (Nat.cast_le.mpr ((le_max_right 1 D).trans hd))
  have hv_le : supVStd f ≤ v₀ := by
    refine (supVStd_le hd_pos hf).trans ?_
    rw [div_le_iff₀ (by positivity)]
    rw [div_le_iff₀ (by positivity)] at hd_ge
    nlinarith
  have hη_gt : √(2 / (1 - 2 * q) * v₀) < η := by
    rw [Real.sqrt_lt' hη_pos]
    have h1 : v₀ ≤ η ^ 2 * (1 - 2 * q) / 4 := min_le_left _ _
    have h12q : 0 < 1 - 2 * q := by linarith [hq.2]
    have h2 : 2 / (1 - 2 * q) * v₀ ≤ η ^ 2 / 2 := by
      calc 2 / (1 - 2 * q) * v₀
          ≤ 2 / (1 - 2 * q) * (η ^ 2 * (1 - 2 * q) / 4) :=
            mul_le_mul_of_nonneg_left h1 (by positivity)
        _ = η ^ 2 / 2 := by field_simp [h12q.ne']; ring
    nlinarith [sq_pos_of_pos hη_pos]
  have hlb := div_le_bInfHigh_of_supVStd_le hd_pos hf hq hv_le hη_gt
  have hub := bInfHigh_le_two_invCdf hd_pos hf hq
  have hdist : dist (1 - (q + (1 / η ^ 2) * v₀)) (1 - q) < δ := by
    rw [Real.dist_eq, show 1 - (q + (1 / η ^ 2) * v₀) - (1 - q) = -((1 / η ^ 2) * v₀) by ring,
      abs_neg, abs_of_pos (by positivity)]
    have h1 : v₀ ≤ η ^ 2 * δ / 2 := min_le_right _ _
    have h2 : (1 / η ^ 2) * v₀ ≤ δ / 2 := by
      calc (1 / η ^ 2) * v₀ ≤ (1 / η ^ 2) * (η ^ 2 * δ / 2) :=
            mul_le_mul_of_nonneg_left h1 (by positivity)
        _ = δ / 2 := by field_simp [hη_pos.ne']
    linarith
  have hinv_close : |stdNormalInvCdf (1 - (q + (1 / η ^ 2) * v₀)) - stdNormalInvCdf (1 - q)| <
      ε / 4 := by
    simpa [Real.dist_eq] using hδ hdist
  have hinv_lo : stdNormalInvCdf (1 - q) - ε / 4 < stdNormalInvCdf (1 - (q + (1 / η ^ 2) * v₀)) :=
    by linarith [(abs_lt.mp hinv_close).1]
  have hdiv_lo : 2 * stdNormalInvCdf (1 - q) - ε <
      2 * stdNormalInvCdf (1 - (q + (1 / η ^ 2) * v₀)) / (1 + η) := by
    rw [lt_div_iff₀ (by linarith)]
    nlinarith [hη_le_half, hη_mul, hinv_lo]
  rw [abs_lt]; constructor <;> linarith

/-- Uniform convergence `B_sup^low(q) → 2 Φ⁻¹(1 - q)` as `d → ∞` over all `f` satisfying
Assumption 1 with fixed `0 < L ≤ U` (proof of Corollary 4, L1808–1815). -/
theorem uniform_bSupLow_near {L U : ℝ} (hL : 0 < L) (hLU : L ≤ U)
    {q : ℝ} (hq : q ∈ Set.Ioo (0 : ℝ) (1 / 2)) {ε : ℝ} (hε : 0 < ε) :
    ∃ D : ℕ, 0 < D ∧ ∀ d : ℕ, D ≤ d → ∀ f : EuclideanSpace ℝ (Fin d) → ℝ,
      SatisfiesAsm1 L U f → |bSupLow f q - 2 * stdNormalInvCdf (1 - q)| < ε := by
  have hU : 0 < U := hL.trans_le hLU
  have hq_pos : 0 < q := hq.1
  have hinv_pos : 0 < stdNormalInvCdf (1 - q) :=
    stdNormalInvCdf_pos (by linarith [hq.2]) (by linarith [hq.1])
  have h1q : 1 - q ∈ Set.Ioo (0 : ℝ) 1 := ⟨by linarith [hq.2], by linarith [hq.1]⟩
  have hcont : ContinuousAt stdNormalInvCdf (1 - q) :=
    continuousOn_stdNormalInvCdf.continuousAt (Ioo_mem_nhds h1q.1 h1q.2)
  set η : ℝ := min (1 / 2) (ε / (16 * stdNormalInvCdf (1 - q)))
  have hη_pos : 0 < η := lt_min (by norm_num) (by positivity)
  have hη_le_half : η ≤ 1 / 2 := min_le_left _ _
  have hη_mul : 4 * stdNormalInvCdf (1 - q) * η ≤ ε / 4 := by
    have h1 : η ≤ ε / (16 * stdNormalInvCdf (1 - q)) := min_le_right _ _
    have h2 : 16 * stdNormalInvCdf (1 - q) * η ≤ ε := by
      rwa [le_div_iff₀ (by positivity), mul_comm] at h1
    linarith
  obtain ⟨δ, hδ_pos, hδ⟩ := Metric.continuousAt_iff.mp hcont (ε / 8) (by positivity)
  set v₀ : ℝ := min (η ^ 2 * q / 4) (η ^ 2 * δ / 2)
  have hv₀_pos : 0 < v₀ := lt_min (by positivity) (by positivity)
  have hv₀_lt_q : v₀ < q := by
    have h1 : v₀ ≤ η ^ 2 * q / 4 := min_le_left _ _
    have h2 : η ^ 2 ≤ 1 / 4 := by nlinarith [hη_pos, hη_le_half]
    nlinarith [hq.1]
  obtain ⟨D, hD⟩ := exists_nat_ge (4 * U ^ 2 / (v₀ * L ^ 2))
  refine ⟨max 1 D, by omega, fun d hd f hf ↦ ?_⟩
  have hd_pos : 0 < d := by omega
  have hdR : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr hd_pos
  have hd_ge : 4 * U ^ 2 / (v₀ * L ^ 2) ≤ (d : ℝ) :=
    hD.trans (Nat.cast_le.mpr ((le_max_right 1 D).trans hd))
  have hv_le : supVStd f ≤ v₀ := by
    refine (supVStd_le hd_pos hf).trans ?_
    rw [div_le_iff₀ (by positivity)]
    rw [div_le_iff₀ (by positivity)] at hd_ge
    nlinarith
  have hη_gt : √(1 / q * v₀) < η := by
    rw [Real.sqrt_lt' hη_pos]
    have h1 : v₀ ≤ η ^ 2 * q / 4 := min_le_left _ _
    have h2 : 1 / q * v₀ ≤ η ^ 2 / 4 := by
      calc 1 / q * v₀ ≤ 1 / q * (η ^ 2 * q / 4) := mul_le_mul_of_nonneg_left h1 (by positivity)
        _ = η ^ 2 / 4 := by field_simp [hq_pos.ne']
    nlinarith [sq_pos_of_pos hη_pos]
  have hlb := two_invCdf_le_bSupLow hd_pos hf ⟨hv_le.trans_lt hv₀_lt_q, hq.2⟩
  have hub := bSupLow_le_div_of_supVStd_le hd_pos hf hv_le ⟨hv₀_lt_q, hq.2⟩
    ⟨hη_gt, by linarith⟩
  have hdist : dist (1 - (q - (1 / η ^ 2) * v₀)) (1 - q) < δ := by
    rw [Real.dist_eq, show 1 - (q - (1 / η ^ 2) * v₀) - (1 - q) = (1 / η ^ 2) * v₀ by ring,
      abs_of_pos (by positivity)]
    have h1 : v₀ ≤ η ^ 2 * δ / 2 := min_le_right _ _
    have h2 : (1 / η ^ 2) * v₀ ≤ δ / 2 := by
      calc (1 / η ^ 2) * v₀ ≤ (1 / η ^ 2) * (η ^ 2 * δ / 2) :=
            mul_le_mul_of_nonneg_left h1 (by positivity)
        _ = δ / 2 := by field_simp [hη_pos.ne']
    linarith
  have hinv_close : |stdNormalInvCdf (1 - (q - (1 / η ^ 2) * v₀)) - stdNormalInvCdf (1 - q)| <
      ε / 8 := by
    simpa [Real.dist_eq] using hδ hdist
  have hinv_hi : stdNormalInvCdf (1 - (q - (1 / η ^ 2) * v₀)) < stdNormalInvCdf (1 - q) + ε / 8 :=
    by linarith [(abs_lt.mp hinv_close).2]
  have hdiv_hi : 2 * stdNormalInvCdf (1 - (q - (1 / η ^ 2) * v₀)) / (1 - η) <
      2 * stdNormalInvCdf (1 - q) + ε := by
    rw [div_lt_iff₀ (by linarith)]
    nlinarith [hη_le_half, hη_mul, hinv_hi]
  rw [abs_lt]; constructor <;> linarith

/-- Uniform convergence `κ_inf → 2` as `d → ∞` over all `f` satisfying Assumption 1 with fixed
`0 < L ≤ U` (proof of Corollary 4, L1816–1817). -/
theorem uniform_kappaInf_near_two {L U : ℝ} (hL : 0 < L) (hLU : L ≤ U)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ D : ℕ, 0 < D ∧ ∀ d : ℕ, D ≤ d → ∀ f : EuclideanSpace ℝ (Fin d) → ℝ,
      SatisfiesAsm1 L U f → |kappaInf f - 2| < ε := by
  have hU : 0 < U := hL.trans_le hLU
  set δ : ℝ := min (1 / 4) (ε / 16)
  have hδ_pos : 0 < δ := lt_min (by norm_num) (by positivity)
  have hδ_le_quarter : δ ≤ 1 / 4 := min_le_left _ _
  have hδ_le_eps : δ ≤ ε / 16 := min_le_right _ _
  obtain ⟨D, hD⟩ := exists_nat_ge (2 * (U / L) ^ 2 / δ ^ 2)
  refine ⟨max 1 D, by omega, fun d hd f hf ↦ ?_⟩
  have hd_pos : 0 < d := by omega
  have hdR : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr hd_pos
  have hd_ge : 2 * (U / L) ^ 2 / δ ^ 2 ≤ (d : ℝ) :=
    hD.trans (Nat.cast_le.mpr ((le_max_right 1 D).trans hd))
  have ht_le : √(2 / (d : ℝ)) * (U / L) ≤ δ := by
    have hsq : (√(2 / (d : ℝ)) * (U / L)) ^ 2 ≤ δ ^ 2 := by
      rw [mul_pow, Real.sq_sqrt (by positivity), div_mul_eq_mul_div, div_le_iff₀ hdR]
      rw [div_le_iff₀ (sq_pos_of_pos hδ_pos)] at hd_ge
      linarith
    nlinarith [show (0 : ℝ) ≤ √(2 / (d : ℝ)) * (U / L) by positivity]
  obtain ⟨hlo, hhi⟩ := kappaInf_bounds hd_pos hf (by linarith)
  have hlo' : 2 - ε < 1 / (1 / 2 + √(2 / (d : ℝ)) * (U / L)) := by
    rw [lt_div_iff₀ (by positivity)]
    have hnn : 0 ≤ √(2 / (d : ℝ)) * (U / L) := by positivity
    nlinarith
  have hhi' : 1 / (1 / 2 - √(2 / (d : ℝ)) * (U / L)) < 2 + ε := by
    rw [div_lt_iff₀ (by linarith)]
    have hnn : 0 ≤ √(2 / (d : ℝ)) * (U / L) := by positivity
    nlinarith
  rw [abs_lt]; constructor <;> linarith

/-- Uniform membership `q^low ∈ I_q` for `d ≥ D` whenever `q^low ∈ (Φ(-√(2 / π)), 1 / 2)`
(Corollary 4(ii), L1818–1820). -/
theorem uniform_mem_intervalIq {L U : ℝ} (hL : 0 < L) (hLU : L ≤ U)
    {qLow : ℝ} (hqLow : qLow ∈ Set.Ioo (stdNormalCdf (-√(2 / Real.pi))) (1 / 2)) :
    ∃ D : ℕ, 3 < D ∧ ∀ d : ℕ, D ≤ d → ∀ f : EuclideanSpace ℝ (Fin d) → ℝ,
      SatisfiesAsm1 L U f → qLow ∈ intervalIq f := by
  have hU : 0 < U := hL.trans_le hLU
  set q₀ : ℝ := (stdNormalCdf (-√(2 / Real.pi)) + qLow) / 2
  have hq₀_gt_cdf : stdNormalCdf (-√(2 / Real.pi)) < q₀ := by dsimp only [q₀]; linarith [hqLow.1]
  have hq₀_lt_qLow : q₀ < qLow := by dsimp only [q₀]; linarith [hqLow.1]
  have hq₀_pos : 0 < q₀ := (stdNormalCdf_pos _).trans hq₀_gt_cdf
  have hq₀_Ioo : q₀ ∈ Set.Ioo (0 : ℝ) (1 / 2) := ⟨hq₀_pos, hq₀_lt_qLow.trans hqLow.2⟩
  have hinv_lt : stdNormalInvCdf (1 - q₀) < √(2 / Real.pi) := by
    rw [← stdNormalInvCdf_stdNormalCdf (√(2 / Real.pi))]
    refine strictMonoOn_stdNormalInvCdf ⟨by linarith [hq₀_Ioo.2], by linarith [hq₀_Ioo.1]⟩
      ⟨stdNormalCdf_pos _, stdNormalCdf_lt_one _⟩ ?_
    have := stdNormalCdf_neg (√(2 / Real.pi))
    linarith
  set gap : ℝ := 2 * (√(2 / Real.pi) - stdNormalInvCdf (1 - q₀))
  have hgap_pos : 0 < gap := by dsimp only [gap]; linarith
  have hsq_pos : 0 < √(2 / Real.pi) := Real.sqrt_pos.mpr (div_pos two_pos Real.pi_pos)
  obtain ⟨D₁, _, hD₁⟩ := uniform_bSupLow_near hL hLU hq₀_Ioo (ε := gap / 3) (by positivity)
  obtain ⟨D₂, _, hD₂⟩ :=
    uniform_kappaInf_near_two hL hLU (ε := gap / (3 * √(2 / Real.pi))) (by positivity)
  obtain ⟨D₃, hD₃⟩ := exists_nat_gt (4 * U ^ 2 / (q₀ * L ^ 2))
  refine ⟨max 4 (max D₁ (max D₂ D₃)), by omega, fun d hd f hf ↦ ?_⟩
  have hd_pos : 0 < d := by omega
  have hdR : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr hd_pos
  have hb := hD₁ d ((le_max_left _ _).trans ((le_max_right 4 _).trans hd)) f hf
  have hκ := hD₂ d (((le_max_left _ _).trans (le_max_right _ _)).trans
    ((le_max_right 4 _).trans hd)) f hf
  have hd3 : 4 * U ^ 2 / (q₀ * L ^ 2) < (d : ℝ) :=
    hD₃.trans_le (Nat.cast_le.mpr (((le_max_right _ _).trans (le_max_right _ _)).trans
      ((le_max_right 4 _).trans hd)))
  have hv_lt : supVStd f < q₀ := by
    refine (supVStd_le hd_pos hf).trans_lt ?_
    rw [div_lt_iff₀ (by positivity)]
    rw [div_lt_iff₀ (by positivity)] at hd3
    nlinarith
  have hκ_mul : (2 - kappaInf f) * √(2 / Real.pi) < gap / 3 := by
    have h1 : 2 - kappaInf f < gap / (3 * √(2 / Real.pi)) := by linarith [(abs_lt.mp hκ).1]
    have h2 := mul_lt_mul_of_pos_right h1 hsq_pos
    rwa [div_mul_eq_mul_div, mul_div_mul_right _ _ hsq_pos.ne'] at h2
  have hb_lt : bSupLow f q₀ < kappaInf f * √(2 / Real.pi) := by
    have h1 : bSupLow f q₀ < 2 * stdNormalInvCdf (1 - q₀) + gap / 3 := by
      linarith [(abs_lt.mp hb).2]
    dsimp only [gap] at h1 hκ_mul ⊢
    linarith
  exact mem_intervalIq_of_bSupLow_lt hd_pos hf ⟨hv_lt, hq₀_Ioo.2⟩ hb_lt hq₀_lt_qLow hqLow.2

/-- Uniform convergence `Q → q^low` as `d → ∞` for `q^low ∈ (Φ(-√(2 / π)), 1 / 2)`
(proof of Corollary 4, L1823). -/
theorem uniform_constQ_near {L U : ℝ} (hL : 0 < L) (hLU : L ≤ U)
    {qLow : ℝ} (hqLow : qLow ∈ Set.Ioo (stdNormalCdf (-√(2 / Real.pi))) (1 / 2))
    {ε : ℝ} (hε : 0 < ε) :
    ∃ D : ℕ, 3 < D ∧ ∀ d : ℕ, D ≤ d → ∀ f : EuclideanSpace ℝ (Fin d) → ℝ,
      SatisfiesAsm1 L U f → |constQ f qLow - qLow| < ε := by
  have hqLow_pos : 0 < qLow := (stdNormalCdf_pos _).trans hqLow.1
  set q₀ : ℝ := max (qLow / 2) (qLow - ε / 2)
  have hq₀_pos : 0 < q₀ := (half_pos hqLow_pos).trans_le (le_max_left _ _)
  have hq₀_lt : q₀ < qLow := max_lt (by linarith) (by linarith)
  have hq₀_Ioo : q₀ ∈ Set.Ioo (0 : ℝ) (1 / 2) := ⟨hq₀_pos, hq₀_lt.trans hqLow.2⟩
  have hqLow_Ioo : qLow ∈ Set.Ioo (0 : ℝ) (1 / 2) := ⟨hqLow_pos, hqLow.2⟩
  have hinv_lt : stdNormalInvCdf (1 - qLow) < stdNormalInvCdf (1 - q₀) :=
    strictMonoOn_stdNormalInvCdf ⟨by linarith [hqLow.2], by linarith⟩
      ⟨by linarith [hq₀_Ioo.2], by linarith⟩ (by linarith)
  set gap : ℝ := stdNormalInvCdf (1 - q₀) - stdNormalInvCdf (1 - qLow)
  have hgap_pos : 0 < gap := sub_pos.mpr hinv_lt
  obtain ⟨D₁, _, hD₁⟩ := uniform_mem_intervalIq hL hLU hqLow
  obtain ⟨D₂, _, hD₂⟩ := uniform_bSupLow_near hL hLU hqLow_Ioo (ε := gap) hgap_pos
  obtain ⟨D₃, _, hD₃⟩ := uniform_bInfHigh_near hL hLU hq₀_Ioo (ε := gap) hgap_pos
  refine ⟨max 4 (max D₁ (max D₂ D₃)), by omega, fun d hd f hf ↦ ?_⟩
  have hd_pos : 0 < d := by omega
  have hmem := hD₁ d ((le_max_left _ _).trans ((le_max_right 4 _).trans hd)) f hf
  have hsup := hD₂ d (((le_max_left _ _).trans (le_max_right _ _)).trans
    ((le_max_right 4 _).trans hd)) f hf
  have hinf := hD₃ d (((le_max_right _ _).trans (le_max_right _ _)).trans
    ((le_max_right 4 _).trans hd)) f hf
  have hble : bSupLow f qLow ≤ bInfHigh f q₀ := by
    have h1 := (abs_lt.mp hsup).2
    have h2 := (abs_lt.mp hinf).1
    dsimp only [gap] at h1 h2
    linarith
  have hQ_ge : q₀ ≤ constQ f qLow := le_constQ_of_bSupLow_le_bInfHigh hd_pos hf hmem hq₀_Ioo hble
  have hQ_le : constQ f qLow ≤ qLow := constQ_le_self hd_pos hf hmem
  have hq₀_ge : qLow - ε / 2 ≤ q₀ := le_max_right _ _
  rw [abs_lt]; constructor <;> linarith

/-- Uniform limit of the normalized drift constant `w / (L / E_𝒬)` as `d → ∞`:
`w / (L / E_𝒬) → 2 Φ⁻¹(1 - q^high) (√(2 / π) - Φ⁻¹(1 - q^low)) q^low` (Corollary 4, L1824–1832).
-/
theorem uniform_potentialW_ratio_near {L U : ℝ} (hL : 0 < L) (hLU : L ≤ U)
    {qLow : ℝ} (hqLow : qLow ∈ Set.Ioo (stdNormalCdf (-√(2 / Real.pi))) (1 / 2))
    {qHigh : ℝ} (hqHigh : qHigh ∈ Set.Ioo (0 : ℝ) (1 / 2)) {ε : ℝ} (hε : 0 < ε) :
    ∃ D : ℕ, 3 < D ∧ ∀ d : ℕ, D ≤ d → ∀ f : EuclideanSpace ℝ (Fin d) → ℝ,
      SatisfiesAsm1 L U f →
        |potentialW L f qLow qHigh / (L / supMeanQ f) -
          2 * stdNormalInvCdf (1 - qHigh) *
            (√(2 / Real.pi) - stdNormalInvCdf (1 - qLow)) * qLow| < ε := by
  have hqLow_pos : 0 < qLow := (stdNormalCdf_pos _).trans hqLow.1
  have hqLow_Ioo : qLow ∈ Set.Ioo (0 : ℝ) (1 / 2) := ⟨hqLow_pos, hqLow.2⟩
  let g : ℝ × ℝ × ℝ × ℝ → ℝ := fun x ↦
    (x.1 / x.2.1) * (√(2 / Real.pi) * x.2.1 - x.2.2.1) * x.2.2.2
  let x₀ : ℝ × ℝ × ℝ × ℝ :=
    (2 * stdNormalInvCdf (1 - qHigh), 2, 2 * stdNormalInvCdf (1 - qLow), qLow)
  have hg_cont : ContinuousAt g x₀ := by
    have hdiv : ContinuousAt (fun x : ℝ × ℝ × ℝ × ℝ ↦ x.1 / x.2.1) x₀ :=
      continuousAt_fst.div (continuousAt_fst.comp continuousAt_snd) (by simp [x₀])
    have hmid : ContinuousAt (fun x : ℝ × ℝ × ℝ × ℝ ↦ √(2 / Real.pi) * x.2.1 - x.2.2.1) x₀ :=
      (continuousAt_const.mul (continuousAt_fst.comp continuousAt_snd)).sub
        (continuousAt_fst.comp (continuousAt_snd.comp continuousAt_snd))
    have hlast : ContinuousAt (fun x : ℝ × ℝ × ℝ × ℝ ↦ x.2.2.2) x₀ :=
      continuousAt_snd.comp (continuousAt_snd.comp continuousAt_snd)
    exact (hdiv.mul hmid).mul hlast
  obtain ⟨δ, hδ_pos, hδ⟩ := Metric.continuousAt_iff.mp hg_cont ε hε
  obtain ⟨D₁, _, hD₁⟩ := uniform_bInfHigh_near hL hLU hqHigh hδ_pos
  obtain ⟨D₂, _, hD₂⟩ := uniform_kappaInf_near_two hL hLU hδ_pos
  obtain ⟨D₃, _, hD₃⟩ := uniform_bSupLow_near hL hLU hqLow_Ioo hδ_pos
  obtain ⟨D₄, _, hD₄⟩ := uniform_constQ_near hL hLU hqLow hδ_pos
  refine ⟨max 4 (max D₁ (max D₂ (max D₃ D₄))), by omega, fun d hd f hf ↦ ?_⟩
  have hd_pos : 0 < d := by omega
  have h1 := hD₁ d ((le_max_left _ _).trans ((le_max_right 4 _).trans hd)) f hf
  have h2 := hD₂ d (((le_max_left _ _).trans (le_max_right _ _)).trans
    ((le_max_right 4 _).trans hd)) f hf
  have h3 := hD₃ d ((((le_max_left _ _).trans (le_max_right _ _)).trans (le_max_right _ _)).trans
    ((le_max_right 4 _).trans hd)) f hf
  have h4 := hD₄ d ((((le_max_right _ _).trans (le_max_right _ _)).trans (le_max_right _ _)).trans
    ((le_max_right 4 _).trans hd)) f hf
  let x : ℝ × ℝ × ℝ × ℝ := (bInfHigh f qHigh, kappaInf f, bSupLow f qLow, constQ f qLow)
  have hdist : dist x x₀ < δ := by
    rw [Prod.dist_eq, max_lt_iff]
    refine ⟨by simpa [x, x₀, Real.dist_eq] using h1, ?_⟩
    rw [Prod.dist_eq, max_lt_iff]
    refine ⟨by simpa [x, x₀, Real.dist_eq] using h2, ?_⟩
    rw [Prod.dist_eq, max_lt_iff]
    exact ⟨by simpa [x, x₀, Real.dist_eq] using h3, by simpa [x, x₀, Real.dist_eq] using h4⟩
  have hg_close : |g x - g x₀| < ε := by simpa [Real.dist_eq] using hδ hdist
  have hLE_pos : 0 < L / supMeanQ f := div_pos hL (supMeanQ_pos hd_pos hf)
  have hgx : g x = potentialW L f qLow qHigh / (L / supMeanQ f) := by
    rw [potentialW_def]
    dsimp only [g, x]
    have hκ_ne : kappaInf f ≠ 0 := (zero_lt_one.trans_le (kappaInf_ge_one hd_pos hf)).ne'
    have hsup_ne : supMeanQ f ≠ 0 := (supMeanQ_pos hd_pos hf).ne'
    field_simp [hL.ne', hsup_ne, hκ_ne]
  have hgx₀ : g x₀ =
      2 * stdNormalInvCdf (1 - qHigh) * (√(2 / Real.pi) - stdNormalInvCdf (1 - qLow)) * qLow := by
    dsimp only [g, x₀]; ring
  rwa [hgx, hgx₀] at hg_close

/-- Uniform upper bound `w ≤ (4 / π) * (L / E_𝒬)` whenever `κ_inf ≤ 4` and `(q^low, q^high)` is
admissible. -/
lemma potentialW_le_mul_div_supMeanQ {d : ℕ} (hd : 0 < d) {L U : ℝ}
    {f : EuclideanSpace ℝ (Fin d) → ℝ} (hf : SatisfiesAsm1 L U f) (p : ESParams)
    {qLow qHigh : ℝ} (hqLow : qLow ∈ intervalIq f) (hqHigh : qHigh ∈ intervalIqHigh p f qLow)
    (hκ : kappaInf f ≤ 4) :
    potentialW L f qLow qHigh ≤ (4 / Real.pi) * (L / supMeanQ f) := by
  obtain ⟨hv_lt, hqLow_hi, hbSup_lt⟩ := mem_intervalIq_bounds hd hf hqLow
  have hκ_pos : 0 < kappaInf f := zero_lt_one.trans_le (kappaInf_ge_one hd hf)
  have hLE_pos : 0 < L / supMeanQ f := div_pos hf.L_pos (supMeanQ_pos hd hf)
  have hbInf_pos : 0 < bInfHigh f qHigh :=
    bInfHigh_pos hd hf (intervalIqHigh_subset_Ioo p f qLow hqHigh)
  have hbInf_lt : bInfHigh f qHigh < bSupLow f qLow := by
    have h1 := bInfHigh_lt_bSupLow_of_mem_intervalIqHigh hd hf hqLow hqHigh
    have hratio : 1 < p.αUp / p.αDown := (one_lt_div p.αDown_pos).mpr p.αDown_lt_αUp
    nlinarith
  have hbInf_div_le : bInfHigh f qHigh / kappaInf f ≤ √(2 / Real.pi) := by
    rw [div_le_iff₀ hκ_pos]; linarith
  have hbSup_pos : 0 < bSupLow f qLow := bSupLow_pos hd hf ⟨hv_lt, hqLow_hi⟩
  have hdiff_le : √(2 / Real.pi) * kappaInf f - bSupLow f qLow ≤ √(2 / Real.pi) * kappaInf f := by
    linarith
  have hdiff_nn : 0 ≤ √(2 / Real.pi) * kappaInf f - bSupLow f qLow := by linarith
  have hQ_le : constQ f qLow ≤ 1 / 2 := (constQ_le_self hd hf hqLow).trans hqLow_hi.le
  have h1 : (bInfHigh f qHigh / kappaInf f) * (√(2 / Real.pi) * kappaInf f - bSupLow f qLow) ≤
      √(2 / Real.pi) * (√(2 / Real.pi) * kappaInf f) :=
    mul_le_mul hbInf_div_le hdiff_le hdiff_nn (Real.sqrt_nonneg _)
  have hsq : √(2 / Real.pi) * √(2 / Real.pi) = 2 / Real.pi :=
    Real.mul_self_sqrt (div_nonneg zero_le_two Real.pi_pos.le)
  have h2 : (bInfHigh f qHigh / kappaInf f) * (√(2 / Real.pi) * kappaInf f - bSupLow f qLow) ≤
      8 / Real.pi := by
    have h3 : √(2 / Real.pi) * (√(2 / Real.pi) * kappaInf f) = (2 / Real.pi) * kappaInf f := by
      rw [← mul_assoc, hsq]
    have h4 : (2 / Real.pi) * kappaInf f ≤ (2 / Real.pi) * 4 :=
      mul_le_mul_of_nonneg_left hκ (by positivity)
    have h5 : (2 / Real.pi) * 4 = 8 / Real.pi := by ring
    linarith
  have hprod_nn : 0 ≤ (L / supMeanQ f) *
      (bInfHigh f qHigh / kappaInf f) * (√(2 / Real.pi) * kappaInf f - bSupLow f qLow) :=
    mul_nonneg (mul_nonneg hLE_pos.le (div_nonneg hbInf_pos.le hκ_pos.le)) hdiff_nn
  rw [potentialW_def]
  calc (L / supMeanQ f) * (bInfHigh f qHigh / kappaInf f) *
        (√(2 / Real.pi) * kappaInf f - bSupLow f qLow) * constQ f qLow
      ≤ (L / supMeanQ f) * (bInfHigh f qHigh / kappaInf f) *
        (√(2 / Real.pi) * kappaInf f - bSupLow f qLow) * (1 / 2) :=
        mul_le_mul_of_nonneg_left hQ_le hprod_nn
    _ = (L / supMeanQ f) * ((bInfHigh f qHigh / kappaInf f) *
        (√(2 / Real.pi) * kappaInf f - bSupLow f qLow)) * (1 / 2) := by ring
    _ ≤ (L / supMeanQ f) * (8 / Real.pi) * (1 / 2) := by
        have := mul_le_mul_of_nonneg_left h2 hLE_pos.le
        linarith
    _ = (4 / Real.pi) * (L / supMeanQ f) := by ring

/-- Normalized upper convergence rate ratio
`B_{d, L, U}^upper / min(L / E_𝒬, log(α_↑ / α_↓))` (Corollary 4, Eq. `eq:order_B`). -/
noncomputable def normalizedUpperRate {d : ℕ} (p : ESParams) (L : ℝ)
    (f : EuclideanSpace ℝ (Fin d) → ℝ) : ℝ :=
  upperConvRateBound p L f / min (L / supMeanQ f) (Real.log (p.αUp / p.αDown))

/-- Definitional equation for `normalizedUpperRate`. -/
lemma normalizedUpperRate_def {d : ℕ} (p : ESParams) (L : ℝ)
    (f : EuclideanSpace ℝ (Fin d) → ℝ) :
    normalizedUpperRate p L f =
      upperConvRateBound p L f / min (L / supMeanQ f) (Real.log (p.αUp / p.αDown)) := by rfl

/-- Dimension-scaling lower bound `L / (d * U) ≤ L / E_𝒬` for `0 < d` under Assumption 1
(Corollary 4, L1765). -/
lemma div_supMeanQ_ge {d : ℕ} (hd : 0 < d) {L U : ℝ} {f : EuclideanSpace ℝ (Fin d) → ℝ}
    (hf : SatisfiesAsm1 L U f) :
    L / ((d : ℝ) * U) ≤ L / supMeanQ f :=
  div_le_div_of_nonneg_left hf.L_pos.le (supMeanQ_pos hd hf) (supMeanQ_le_mul_U hd hf)

/-! ### Quadratic Forms, Sphere Witness, and Trace Identity (`cor:upper`, L1765) -/

/-- Symmetric quadratic objective `f(x) = (1 / 2) * ⟪x, H x⟫` on `ℝ^d` (Corollary 4, L1765). -/
noncomputable def quadFormObj {d : ℕ} (H : Matrix (Fin d) (Fin d) ℝ)
    (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  (1 / 2 : ℝ) * ⟪x, WithLp.toLp 2 (H.mulVec x.ofLp)⟫_ℝ

/-- Definitional equation for `quadFormObj`. -/
lemma quadFormObj_def {d : ℕ} (H : Matrix (Fin d) (Fin d) ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    quadFormObj H x = (1 / 2 : ℝ) * ⟪x, WithLp.toLp 2 (H.mulVec x.ofLp)⟫_ℝ := by rfl

private lemma inner_toLp_mulVec_symm {d : ℕ} {H : Matrix (Fin d) (Fin d) ℝ} (hH : H.IsSymm)
    (x y : EuclideanSpace ℝ (Fin d)) :
    ⟪x, WithLp.toLp 2 (H.mulVec y.ofLp)⟫_ℝ = ⟪WithLp.toLp 2 (H.mulVec x.ofLp), y⟫_ℝ := by
  simp only [EuclideanSpace.inner_eq_star_dotProduct, star_trivial]
  rw [dotProduct_comm, Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, hH.eq, dotProduct_comm]

private lemma hasGradientAt_quadFormObj {d : ℕ} {H : Matrix (Fin d) (Fin d) ℝ} (hH : H.IsSymm)
    (x : EuclideanSpace ℝ (Fin d)) :
    HasGradientAt (quadFormObj H) (WithLp.toLp 2 (H.mulVec x.ofLp)) x := by
  let A : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d) :=
    LinearMap.toContinuousLinearMap
      { toFun := fun v ↦ WithLp.toLp 2 (H.mulVec v.ofLp)
        map_add' := fun u v ↦ by ext i; simp [Matrix.mulVec_add]
        map_smul' := fun c v ↦ by ext i; simp [Matrix.mulVec_smul] }
  have hA_symm : ∀ u v, ⟪u, A v⟫_ℝ = ⟪A u, v⟫_ℝ := fun u v ↦ inner_toLp_mulVec_symm hH u v
  have hfd : HasFDerivAt (fun y ↦ (1 / 2 : ℝ) * ⟪y, A y⟫_ℝ)
      (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin d)) (A x)) x := by
    have h1 := ((hasFDerivAt_id (𝕜 := ℝ) x).inner ℝ (A.hasFDerivAt (x := x))).const_mul (1 / 2 : ℝ)
    refine h1.congr_fderiv ?_
    ext v
    simp only [FunLike.coe_smul, Pi.smul_apply, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.prod_apply, ContinuousLinearMap.id_apply, fderivInnerCLM_apply,
      InnerProductSpace.toDual_apply_apply, smul_eq_mul, id_eq]
    rw [hA_symm x v, real_inner_comm v (A x)]
    ring
  rw [hasGradientAt_iff_hasFDerivAt]
  exact hfd

private lemma quadFormObj_satisfiesAsm1 {d : ℕ} {L U : ℝ} (hL : 0 < L) (hLU : L ≤ U)
    {H : Matrix (Fin d) (Fin d) ℝ} (hH : H.IsSymm)
    (heig : ∀ x : EuclideanSpace ℝ (Fin d),
      L * ‖x‖ ^ 2 ≤ ⟪x, WithLp.toLp 2 (H.mulVec x.ofLp)⟫_ℝ ∧
        ⟪x, WithLp.toLp 2 (H.mulVec x.ofLp)⟫_ℝ ≤ U * ‖x‖ ^ 2) :
    SatisfiesAsm1 L U (quadFormObj H) := by
  let A : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d) :=
    LinearMap.toContinuousLinearMap
      { toFun := fun v ↦ WithLp.toLp 2 (H.mulVec v.ofLp)
        map_add' := fun u v ↦ by ext i; simp [Matrix.mulVec_add]
        map_smul' := fun c v ↦ by ext i; simp [Matrix.mulVec_smul] }
  have hcd : ContDiff ℝ 1 (quadFormObj H) := by
    have heq : quadFormObj H = fun x ↦ (1 / 2 : ℝ) * ⟪x, A x⟫_ℝ := rfl
    rw [heq]
    exact contDiff_const.mul (contDiff_id.inner ℝ A.contDiff)
  have hdiff : Differentiable ℝ (quadFormObj H) := hcd.differentiable (by decide)
  have hgrad : ∀ x, gradient (quadFormObj H) x = A x :=
    fun x ↦ (hasGradientAt_quadFormObj hH x).gradient
  have hexpand (x y : EuclideanSpace ℝ (Fin d)) :
      quadFormObj H y - quadFormObj H x - ⟪y - x, gradient (quadFormObj H) x⟫_ℝ =
        (1 / 2 : ℝ) * ⟪y - x, WithLp.toLp 2 (H.mulVec (y - x).ofLp)⟫_ℝ := by
    rw [hgrad x]
    have hq (v : EuclideanSpace ℝ (Fin d)) : quadFormObj H v = (1 / 2 : ℝ) * ⟪v, A v⟫_ℝ := rfl
    have hA_eq (v : EuclideanSpace ℝ (Fin d)) :
        WithLp.toLp 2 (H.mulVec v.ofLp) = A v := rfl
    have hsymm : ⟪x, A y⟫_ℝ = ⟪A x, y⟫_ℝ := inner_toLp_mulVec_symm hH x y
    rw [hq y, hq x, hA_eq (y - x), map_sub, inner_sub_left, inner_sub_right, inner_sub_left,
      inner_sub_left, hsymm, real_inner_comm (A x) y]
    ring
  refine
    { L_pos := hL
      L_le_U := hLU
      measurable := hcd.continuous.measurable
      contDiff := hcd
      strongConvex := (isStronglyConvexOn_iff).mpr ⟨hdiff, fun x _ y _ ↦ by
        have h1 := hexpand x y
        have h2 := (heig (y - x)).1
        rw [norm_sub_rev] at h2
        linarith⟩
      lipschitzSmooth := (isLipschitzSmoothOn_iff).mpr ⟨hdiff, fun x _ y _ ↦ by
        have h1 := hexpand x y
        have h2 := (heig (y - x)).2
        rw [norm_sub_rev] at h2
        linarith⟩
      map_zero := by simp [quadFormObj_def]
      pos_of_ne_zero := fun x hx ↦ by
        rw [quadFormObj_def]
        have hnx : 0 < ‖x‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hx)
        nlinarith [(heig x).1] }

private lemma sphereObj_satisfiesAsm1 {d : ℕ} {L U : ℝ} (hL : 0 < L) (hLU : L ≤ U) :
    SatisfiesAsm1 L U (quadFormObj (L • (1 : Matrix (Fin d) (Fin d) ℝ))) := by
  have hH : (L • (1 : Matrix (Fin d) (Fin d) ℝ)).IsSymm := by
    rw [Matrix.IsSymm, Matrix.transpose_smul, Matrix.transpose_one]
  refine quadFormObj_satisfiesAsm1 hL hLU hH fun x ↦ ?_
  have hmul : WithLp.toLp 2 ((L • (1 : Matrix (Fin d) (Fin d) ℝ)).mulVec x.ofLp) = L • x := by
    ext i; simp [Matrix.smul_mulVec]
  rw [hmul, real_inner_smul_right, real_inner_self_eq_norm_sq]
  exact ⟨le_rfl, mul_le_mul_of_nonneg_right hLU (sq_nonneg _)⟩

private lemma integrable_norm_sq_stdGaussian_aux (d : ℕ) :
    Integrable (fun z : EuclideanSpace ℝ (Fin d) ↦ ‖z‖ ^ 2)
      (stdGaussian (EuclideanSpace ℝ (Fin d))) := by
  have h2 : Integrable (fun z : EuclideanSpace ℝ (Fin d) ↦ ‖z‖ ^ (2 : ℝ))
      (stdGaussian (EuclideanSpace ℝ (Fin d))) := by
    simpa [id_eq] using (IsGaussian.memLp_id (stdGaussian (EuclideanSpace ℝ (Fin d))) 2
      (by simp)).integrable_norm_rpow (by norm_num) (by simp)
  refine h2.congr (ae_of_all _ fun z ↦ ?_)
  dsimp only
  rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]

private lemma integral_inner_sq_unit_stdGaussian {d : ℕ} {w : EuclideanSpace ℝ (Fin d)}
    (hw : ‖w‖ = 1) :
    ∫ z, (⟪w, z⟫_ℝ) ^ 2 ∂stdGaussian (EuclideanSpace ℝ (Fin d)) = 1 := by
  have hlaw := hasLaw_inner_unit_stdGaussian hw
  have hcomm : (fun z : EuclideanSpace ℝ (Fin d) ↦ (⟪w, z⟫_ℝ) ^ 2) =
      fun z ↦ (⟪z, w⟫_ℝ) ^ 2 := funext fun z ↦ by rw [real_inner_comm]
  rw [hcomm]
  have hmap : ∫ z, (⟪z, w⟫_ℝ) ^ 2 ∂stdGaussian (EuclideanSpace ℝ (Fin d)) =
      ∫ t : ℝ, t ^ 2 ∂gaussianReal 0 1 := by
    rw [← hlaw.map_eq, integral_map (by fun_prop) (by fun_prop)]
  rw [hmap]
  have hvar := variance_id_gaussianReal (μ := 0) (v := 1)
  have hmean0 : ∫ t : ℝ, t ∂gaussianReal 0 1 = 0 := integral_id_gaussianReal
  rw [variance_eq_integral (aemeasurable_id)] at hvar
  simp only [id_eq, hmean0, sub_zero, NNReal.coe_one] at hvar
  exact hvar

/-- Exact trace identity `E_𝒬 = Tr(H)` for any symmetric quadratic form
`f(x) = (1 / 2) xᵀ H x` (`cor:upper`, L1765). -/
theorem supMeanQ_quadFormObj_eq_trace {d : ℕ} (hd : 0 < d)
    {H : Matrix (Fin d) (Fin d) ℝ} (hH : H.IsSymm) :
    supMeanQ (quadFormObj H) = H.trace := by
  have hmean : ∀ θ : ESState d, meanQ (quadFormObj H) θ = H.trace := fun θ ↦ by
    have hσ : esSigma θ ≠ 0 := (esSigma_pos θ).ne'
    have hq_eq : quadRem (quadFormObj H) θ =
        fun z ↦ ∑ i : Fin d, ∑ j : Fin d, H i j * (z.ofLp i * z.ofLp j) := by
      ext z
      rw [quadRem_def, (hasGradientAt_quadFormObj hH θ.1).gradient]
      have hexp : quadFormObj H (θ.1 + esSigma θ • z) - quadFormObj H θ.1 -
          ⟪WithLp.toLp 2 (H.mulVec θ.1.ofLp), esSigma θ • z⟫_ℝ =
          (1 / 2 : ℝ) * esSigma θ ^ 2 * ⟪z, WithLp.toLp 2 (H.mulVec z.ofLp)⟫_ℝ := by
        simp only [quadFormObj_def, WithLp.ofLp_add, WithLp.ofLp_smul,
          Matrix.mulVec_add, Matrix.mulVec_smul, WithLp.toLp_add, WithLp.toLp_smul,
          inner_add_left, inner_add_right, real_inner_smul_left, real_inner_smul_right,
          inner_toLp_mulVec_symm hH θ.1 z, real_inner_comm (WithLp.toLp 2 (H.mulVec θ.1.ofLp)) z]
        ring
      rw [hexp]
      have hcancel : 2 / esSigma θ ^ 2 *
          ((1 / 2 : ℝ) * esSigma θ ^ 2 * ⟪z, WithLp.toLp 2 (H.mulVec z.ofLp)⟫_ℝ) =
          ⟪z, WithLp.toLp 2 (H.mulVec z.ofLp)⟫_ℝ := by field_simp [hσ]
      rw [hcancel, EuclideanSpace.inner_eq_star_dotProduct]
      simp only [star_trivial, dotProduct, Matrix.mulVec]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun j _ ↦ by ring
    let μ := stdGaussian (EuclideanSpace ℝ (Fin d))
    have hcoord : ∀ i j : Fin d, Integrable (fun z : EuclideanSpace ℝ (Fin d) ↦
        z.ofLp i * z.ofLp j) μ := by
      intro i j
      refine (integrable_norm_sq_stdGaussian_aux d).mono'
        (((PiLp.continuous_apply 2 (fun _ : Fin d ↦ ℝ) i).measurable.mul
          (PiLp.continuous_apply 2 (fun _ : Fin d ↦ ℝ) j).measurable).aestronglyMeasurable)
        (ae_of_all _ fun z ↦ ?_)
      rw [Real.norm_eq_abs, abs_mul]
      have hi : |z.ofLp i| ≤ ‖z‖ := by
        simpa [Real.norm_eq_abs] using PiLp.norm_apply_le (p := 2) z i
      have hj : |z.ofLp j| ≤ ‖z‖ := by
        simpa [Real.norm_eq_abs] using PiLp.norm_apply_le (p := 2) z j
      nlinarith [abs_nonneg (z.ofLp i), abs_nonneg (z.ofLp j)]
    have hdiag : ∀ i : Fin d, ∫ z, z.ofLp i * z.ofLp i ∂μ = 1 := fun i ↦ by
      let eᵢ : EuclideanSpace ℝ (Fin d) := EuclideanSpace.single i 1
      have he : ‖eᵢ‖ = 1 := by simp [eᵢ]
      have hinner : (fun z : EuclideanSpace ℝ (Fin d) ↦ z.ofLp i * z.ofLp i) =
          fun z ↦ (⟪eᵢ, z⟫_ℝ) ^ 2 := by
        ext z; simp [eᵢ, EuclideanSpace.inner_single_left, sq]
      rw [hinner]
      exact integral_inner_sq_unit_stdGaussian he
    have hoff : ∀ i j : Fin d, i ≠ j → ∫ z, z.ofLp i * z.ofLp j ∂μ = 0 := fun i j hij ↦ by
      let u : EuclideanSpace ℝ (Fin d) :=
        ((√2)⁻¹ : ℝ) • (EuclideanSpace.single i (1 : ℝ) + EuclideanSpace.single j (1 : ℝ))
      let v : EuclideanSpace ℝ (Fin d) :=
        ((√2)⁻¹ : ℝ) • (EuclideanSpace.single i (1 : ℝ) - EuclideanSpace.single j (1 : ℝ))
      have hsq2 : (√(2 : ℝ)) ^ 2 = 2 := Real.sq_sqrt zero_le_two
      have hij_inner :
          ⟪EuclideanSpace.single i (1 : ℝ), EuclideanSpace.single j (1 : ℝ)⟫_ℝ = 0 := by
        simp [EuclideanSpace.inner_single_left, hij.symm]
      have hu_norm : ‖u‖ = 1 := by
        have hsq : ‖u‖ ^ 2 = 1 := by
          rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr (Real.sqrt_pos.mpr two_pos)),
            mul_pow, inv_pow, hsq2, norm_add_sq_real, hij_inner]
          simp
          norm_num
        nlinarith [norm_nonneg u]
      have hv_norm : ‖v‖ = 1 := by
        have hsq : ‖v‖ ^ 2 = 1 := by
          rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr (Real.sqrt_pos.mpr two_pos)),
            mul_pow, inv_pow, hsq2, norm_sub_sq_real, hij_inner]
          simp
          norm_num
        nlinarith [norm_nonneg v]
      have hpol : ∀ z : EuclideanSpace ℝ (Fin d),
          (⟪u, z⟫_ℝ) ^ 2 - (⟪v, z⟫_ℝ) ^ 2 = 2 * (z.ofLp i * z.ofLp j) := fun z ↦ by
        simp only [u, v, real_inner_smul_left, inner_add_left, inner_sub_left,
          EuclideanSpace.inner_single_left, starRingEnd_apply, star_one, one_mul]
        have hinv2 : ((√(2 : ℝ))⁻¹) ^ 2 = 1 / 2 := by rw [inv_pow, hsq2]; norm_num
        have h1 : ((√(2 : ℝ))⁻¹ * (z.ofLp i + z.ofLp j)) ^ 2 -
            ((√(2 : ℝ))⁻¹ * (z.ofLp i - z.ofLp j)) ^ 2 =
            ((√(2 : ℝ))⁻¹) ^ 2 * ((z.ofLp i + z.ofLp j) ^ 2 - (z.ofLp i - z.ofLp j) ^ 2) := by
          ring
        rw [h1, hinv2]
        ring
      have hint_u : Integrable (fun z ↦ (⟪u, z⟫_ℝ) ^ 2) μ := by
        refine (integrable_norm_sq_stdGaussian_aux d).mono'
          ((continuous_const.inner continuous_id).measurable.pow_const 2).aestronglyMeasurable
          (ae_of_all _ fun z ↦ ?_)
        rw [Real.norm_of_nonneg (sq_nonneg _)]
        have hcs := abs_real_inner_le_norm u z
        rw [hu_norm, one_mul] at hcs
        nlinarith [sq_abs (⟪u, z⟫_ℝ), abs_nonneg (⟪u, z⟫_ℝ)]
      have hint_v : Integrable (fun z ↦ (⟪v, z⟫_ℝ) ^ 2) μ := by
        refine (integrable_norm_sq_stdGaussian_aux d).mono'
          ((continuous_const.inner continuous_id).measurable.pow_const 2).aestronglyMeasurable
          (ae_of_all _ fun z ↦ ?_)
        rw [Real.norm_of_nonneg (sq_nonneg _)]
        have hcs := abs_real_inner_le_norm v z
        rw [hv_norm, one_mul] at hcs
        nlinarith [sq_abs (⟪v, z⟫_ℝ), abs_nonneg (⟪v, z⟫_ℝ)]
      have hsub := integral_sub hint_u hint_v
      rw [integral_inner_sq_unit_stdGaussian hu_norm, integral_inner_sq_unit_stdGaussian hv_norm,
        sub_self] at hsub
      have heq : (fun z ↦ (⟪u, z⟫_ℝ) ^ 2 - (⟪v, z⟫_ℝ) ^ 2) =
          fun z ↦ 2 * (z.ofLp i * z.ofLp j) := funext hpol
      rw [heq, integral_const_mul] at hsub
      linarith
    have hint_sum : ∀ (s : Finset (Fin d)) (g : Fin d → EuclideanSpace ℝ (Fin d) → ℝ),
        (∀ k ∈ s, Integrable (g k) μ) →
        Integrable (fun z ↦ ∑ k ∈ s, g k z) μ ∧
          ∫ z, (∑ k ∈ s, g k z) ∂μ = ∑ k ∈ s, ∫ z, g k z ∂μ := by
      intro s g hg
      induction s using Finset.induction_on with
      | empty => exact ⟨by simp, by simp⟩
      | insert a s ha ih =>
        have h1 : (fun z ↦ ∑ k ∈ insert a s, g k z) = fun z ↦ g a z + ∑ k ∈ s, g k z :=
          funext fun z ↦ Finset.sum_insert ha
        obtain ⟨hs_int, hs_eq⟩ := ih (fun k hk ↦ hg k (Finset.mem_insert_of_mem hk))
        have ha_int := hg a (Finset.mem_insert_self a s)
        refine ⟨h1 ▸ ha_int.add hs_int, ?_⟩
        rw [h1, integral_add ha_int hs_int, hs_eq, Finset.sum_insert ha]
    have hrow_int : ∀ i ∈ (Finset.univ : Finset (Fin d)),
        Integrable (fun z ↦ ∑ j : Fin d, H i j * (z.ofLp i * z.ofLp j)) μ := fun i _ ↦
      (hint_sum Finset.univ (fun j z ↦ H i j * (z.ofLp i * z.ofLp j))
        fun j _ ↦ (hcoord i j).const_mul (H i j)).1
    rw [meanQ_def, hq_eq, (hint_sum Finset.univ _ hrow_int).2, Matrix.trace]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [(hint_sum Finset.univ (fun j z ↦ H i j * (z.ofLp i * z.ofLp j))
      fun j _ ↦ (hcoord i j).const_mul (H i j)).2, Matrix.diag_apply]
    rw [Finset.sum_eq_single i]
    · rw [integral_const_mul, hdiag i, mul_one]
    · intro j _ hji; rw [integral_const_mul, hoff i j hji.symm, mul_zero]
    · intro hi; exact absurd (Finset.mem_univ i) hi
  have hne : (esStateZero d).Nonempty := by
    let i₀ : Fin d := ⟨0, hd⟩
    refine ⟨(EuclideanSpace.single i₀ (1 : ℝ), 0), mem_esStateZero.mpr fun h ↦ ?_⟩
    have h' : EuclideanSpace.single i₀ (1 : ℝ) = 0 := h
    have h0 : (EuclideanSpace.single i₀ (1 : ℝ)).ofLp i₀ = 0 := by rw [h']; rfl
    simp [EuclideanSpace.single] at h0
  rw [supMeanQ_def]
  have himg : (fun θ ↦ meanQ (quadFormObj H) θ) '' esStateZero d = {H.trace} := by
    ext r; simp only [Set.mem_image, Set.mem_singleton_iff, hmean]
    exact ⟨fun ⟨_, _, h⟩ ↦ h.symm, fun hr ↦ let ⟨θ, hθ⟩ := hne; ⟨θ, hθ, hr.symm⟩⟩
  rw [himg, csSup_singleton]

/-- Exact rate factor identity `L / E_𝒬 = L / Tr(H)` and Assumption 1 satisfaction for symmetric
quadratic forms `f(x) = (1 / 2) xᵀ H x` with eigenvalues in `[L, U]` (`cor:upper`, L1765). -/
theorem div_supMeanQ_quadFormObj_eq_div_trace {d : ℕ} (hd : 0 < d) {L U : ℝ} (hL : 0 < L)
    (hLU : L ≤ U) {H : Matrix (Fin d) (Fin d) ℝ} (hH : H.IsSymm)
    (heig : ∀ x : EuclideanSpace ℝ (Fin d),
      L * ‖x‖ ^ 2 ≤ ⟪x, WithLp.toLp 2 (H.mulVec x.ofLp)⟫_ℝ ∧
        ⟪x, WithLp.toLp 2 (H.mulVec x.ofLp)⟫_ℝ ≤ U * ‖x‖ ^ 2) :
    SatisfiesAsm1 L U (quadFormObj H) ∧ L / supMeanQ (quadFormObj H) = L / H.trace :=
  ⟨quadFormObj_satisfiesAsm1 hL hLU hH heig, by rw [supMeanQ_quadFormObj_eq_trace hd hH]⟩

/-- For every `f` satisfying Assumption 1 and every threshold `γ : ℝ`, `classT γ f` is nonempty
(witnessed by `h(x) = f(x) + γ` with `g(y) = y + γ` and `xOpt = 0`), so taking the infimum of
`normalizedUpperRate p L f` over all `(f, h)` with `f ∈ classS d L U` and `h ∈ classT γ f`
(`h ∈ classP d L U γ`, Eq. `eq:order_B`, L1755) coincides identically with
`sInf (normalizedUpperRate p L '' classS d L U)`. -/
theorem sInf_normalizedUpperRate_classP_eq {d : ℕ} {L U : ℝ} (γ : ℝ) (p : ESParams) :
    sInf {r : ℝ | ∃ f ∈ classS d L U, ∃ _h ∈ classT γ f, r = normalizedUpperRate p L f} =
      sInf (normalizedUpperRate p L '' classS d L U) := by
  congr 1
  ext r
  simp only [Set.mem_ofPred_eq, Set.mem_image]
  constructor
  · rintro ⟨f, hf, _, _, rfl⟩
    exact ⟨f, hf, rfl⟩
  · rintro ⟨f, hf, rfl⟩
    have hf1 := (mem_classS.mp hf).1
    refine ⟨f, hf, fun x ↦ f x + γ, ?_, rfl⟩
    refine mem_classT.mpr ⟨hf1.measurable.add_const γ, fun y ↦ y + γ, 0,
      fun _ _ hxy ↦ by linarith, fun x hx ↦ ?_,
      by ext x; simp only [sub_zero], fun x _ ↦ by simp only [sub_zero]⟩
    linarith [hf1.map_zero, hf1.pos_of_ne_zero x hx]

private lemma cor_upper_of_margin {L U : ℝ} (hL : 0 < L) (hLU : L ≤ U)
    {qLow : ℝ} (hqLow : qLow ∈ Set.Ioo (stdNormalCdf (-√(2 / Real.pi))) (1 / 2))
    (p : ℕ → ESParams) {qHigh : ℝ} (hqHigh_lt : qHigh < 1 / 2)
    (hqHigh_lo : ∀ d, stdNormalCdf (((p d).αDown / (p d).αUp) * stdNormalInvCdf qLow) < qHigh)
    (hp_lo : ∀ d, qLow < (p d).pTarget) (hp_hi : ∀ d, (p d).pTarget < qHigh)
    (hmargin : ∃ δ > 0, ∀ d, δ ≤ min ((p d).pTarget - qLow) (qHigh - (p d).pTarget)) :
    ∃ D : ℕ, 3 < D ∧ ∃ cLo cHi : ℝ, 0 < cLo ∧ cLo ≤ cHi ∧ ∀ d : ℕ, D ≤ d →
      (∀ f : EuclideanSpace ℝ (Fin d) → ℝ, SatisfiesAsm1 L U f → SatisfiesAsm2 f) ∧
      (∀ f ∈ classS d L U, qLow ∈ intervalIq f ∧ qHigh ∈ intervalIqHigh (p d) f qLow) ∧
      (∀ f ∈ classS d L U,
        cLo ≤ normalizedUpperRate (p d) L f ∧ normalizedUpperRate (p d) L f ≤ cHi) ∧
      (cLo ≤ sInf (normalizedUpperRate (p d) L '' classS d L U) ∧
        sInf (normalizedUpperRate (p d) L '' classS d L U) ≤ cHi) := by
  obtain ⟨δ, hδ_pos, hδ⟩ := hmargin
  have hqLow_pos : 0 < qLow := (stdNormalCdf_pos _).trans hqLow.1
  have hqHigh_pos : 0 < qHigh := (stdNormalCdf_pos _).trans (hqHigh_lo 0)
  have hqHigh_Ioo : qHigh ∈ Set.Ioo (0 : ℝ) (1 / 2) := ⟨hqHigh_pos, hqHigh_lt⟩
  have hinv_qLow_lt : stdNormalInvCdf (1 - qLow) < √(2 / Real.pi) := by
    rw [← stdNormalInvCdf_stdNormalCdf (√(2 / Real.pi))]
    refine strictMonoOn_stdNormalInvCdf ⟨by linarith [hqLow.2], by linarith⟩
      ⟨stdNormalCdf_pos _, stdNormalCdf_lt_one _⟩ ?_
    have hneg := stdNormalCdf_neg (√(2 / Real.pi))
    linarith [hqLow.1]
  have hinv_qHigh_pos : 0 < stdNormalInvCdf (1 - qHigh) :=
    stdNormalInvCdf_pos (by linarith) (by linarith)
  set wLim : ℝ :=
    2 * stdNormalInvCdf (1 - qHigh) * (√(2 / Real.pi) - stdNormalInvCdf (1 - qLow)) * qLow
  have hwLim_pos : 0 < wLim := by
    dsimp only [wLim]; exact mul_pos (mul_pos (by positivity) (by linarith)) hqLow_pos
  obtain ⟨D₁, hD₁_gt, hD₁⟩ := cor_tr_cond hL hLU
  obtain ⟨D₂, _, hD₂⟩ := uniform_mem_intervalIq hL hLU hqLow
  obtain ⟨D₃, _, hD₃⟩ := uniform_potentialW_ratio_near hL hLU hqLow hqHigh_Ioo (ε := wLim / 2)
    (by positivity)
  obtain ⟨D₄, _, hD₄⟩ := uniform_kappaInf_near_two hL hLU (ε := 2) two_pos
  set cLo : ℝ := (1 / 2) * min (wLim / 8) 1 * δ
  set cHi : ℝ := max (1 / Real.pi) 1 / 4
  have hcLo_pos : 0 < cLo := mul_pos (mul_pos (by norm_num) (lt_min (by positivity) one_pos)) hδ_pos
  have hδ_le_half : δ ≤ 1 / 2 :=
    (hδ 0).trans ((min_le_right _ _).trans (by linarith [hqHigh_lt, (p 0).pTarget_pos]))
  have hcLo_le_cHi : cLo ≤ cHi := by
    have hmin1 : min (wLim / 8) 1 ≤ 1 := min_le_right _ _
    have hmax1 : 1 ≤ max (1 / Real.pi) 1 := le_max_right _ _
    dsimp only [cLo, cHi]
    nlinarith
  refine ⟨max D₁ (max D₂ (max D₃ D₄)), by omega, cLo, cHi, hcLo_pos, hcLo_le_cHi, fun d hd ↦ ?_⟩
  have hd_pos : 0 < d := by omega
  have hAsm2 : ∀ f : EuclideanSpace ℝ (Fin d) → ℝ, SatisfiesAsm1 L U f → SatisfiesAsm2 f :=
    hD₁ d ((le_max_left _ _).trans hd)
  have hMem : ∀ f ∈ classS d L U, qLow ∈ intervalIq f ∧ qHigh ∈ intervalIqHigh (p d) f qLow := by
    intro f hf
    have hf1 := (mem_classS.mp hf).1
    have hqL := hD₂ d (((le_max_left _ _).trans (le_max_right _ _)).trans hd) f hf1
    exact ⟨hqL, mem_intervalIqHigh_of_gt hd_pos hf1 (p d) hqL (hqHigh_lo d) hqHigh_lt⟩
  have hRate : ∀ f ∈ classS d L U,
      cLo ≤ normalizedUpperRate (p d) L f ∧ normalizedUpperRate (p d) L f ≤ cHi := by
    intro f hf
    have hf1 := (mem_classS.mp hf).1
    obtain ⟨hqL, hqH⟩ := hMem f hf
    have hLE_pos : 0 < L / supMeanQ f := div_pos hL (supMeanQ_pos hd_pos hf1)
    have hlog_pos : 0 < Real.log ((p d).αUp / (p d).αDown) := (p d).log_ratio_pos
    set M : ℝ := min (L / supMeanQ f) (Real.log ((p d).αUp / (p d).αDown))
    have hM_pos : 0 < M := lt_min hLE_pos hlog_pos
    have hW_near := hD₃ d ((((le_max_left _ _).trans (le_max_right _ _)).trans
      (le_max_right _ _)).trans hd) f hf1
    have hW_lo : (wLim / 2) * (L / supMeanQ f) ≤ potentialW L f qLow qHigh := by
      have h1 : wLim / 2 < potentialW L f qLow qHigh / (L / supMeanQ f) := by
        linarith [(abs_lt.mp hW_near).1]
      exact (lt_div_iff₀ hLE_pos).mp h1 |>.le
    have hκ_near := hD₄ d ((((le_max_right _ _).trans (le_max_right _ _)).trans
      (le_max_right _ _)).trans hd) f hf1
    have hκ_le : kappaInf f ≤ 4 := by linarith [(abs_lt.mp hκ_near).2]
    refine ⟨?_, ?_⟩
    · rw [normalizedUpperRate_def, le_div_iff₀ hM_pos]
      have hpair : IsAdmissiblePair (p d) f qLow qHigh :=
        (isAdmissiblePair_iff _ _ _ _).mpr ⟨hqL, hqH, hp_lo d, hp_hi d⟩
      have hmin_ge : min (wLim / 8) 1 * M ≤
          min (potentialW L f qLow qHigh / 4) (Real.log ((p d).αUp / (p d).αDown)) := by
        refine le_min ?_ ?_
        · calc min (wLim / 8) 1 * M
              ≤ (wLim / 8) * (L / supMeanQ f) :=
                mul_le_mul (min_le_left _ _) (min_le_left _ _) hM_pos.le (by positivity)
            _ ≤ potentialW L f qLow qHigh / 4 := by linarith
        · calc min (wLim / 8) 1 * M
              ≤ 1 * Real.log ((p d).αUp / (p d).αDown) :=
                mul_le_mul (min_le_right _ _) (min_le_right _ _) hM_pos.le zero_le_one
            _ = Real.log ((p d).αUp / (p d).αDown) := one_mul _
      have hmin_nn : 0 ≤ min (potentialW L f qLow qHigh / 4)
          (Real.log ((p d).αUp / (p d).αDown)) :=
        (mul_nonneg (le_min (by positivity) zero_le_one) hM_pos.le).trans hmin_ge
      have hdrift_ge : (1 / 2) * (min (wLim / 8) 1 * M * δ) ≤
          (1 / 2) * pairDrift (p d) L f qLow qHigh := by
        rw [pairDrift_def]
        have := mul_le_mul hmin_ge (hδ d) hδ_pos.le hmin_nn
        linarith
      calc cLo * M = (1 / 2) * (min (wLim / 8) 1 * M * δ) := by dsimp only [cLo]; ring
        _ ≤ (1 / 2) * pairDrift (p d) L f qLow qHigh := hdrift_ge
        _ ≤ upperConvRateBound (p d) L f := le_upperConvRateBound (p d) L f hpair
    · rw [normalizedUpperRate_def, div_le_iff₀ hM_pos]
      refine upperConvRateBound_le_of_forall (p d) L f (by positivity) fun qL' qH' hpair' ↦ ?_
      obtain ⟨hqL', hqH', hlo', hhi'⟩ := (isAdmissiblePair_iff _ _ _ _).mp hpair'
      have hW_hi := potentialW_le_mul_div_supMeanQ hd_pos hf1 (p d) hqL' hqH' hκ_le
      have hqH'_Ioo := intervalIqHigh_subset_Ioo (p d) f qL' hqH'
      have hgap_le : min ((p d).pTarget - qL') (qH' - (p d).pTarget) ≤ 1 / 2 :=
        (min_le_right _ _).trans (by linarith [hqH'_Ioo.2, (p d).pTarget_pos])
      have hgap_nn : 0 ≤ min ((p d).pTarget - qL') (qH' - (p d).pTarget) :=
        le_min (sub_pos.mpr hlo').le (sub_pos.mpr hhi').le
      have hmin_le :
          min (potentialW L f qL' qH' / 4) (Real.log ((p d).αUp / (p d).αDown)) ≤
            max (1 / Real.pi) 1 * M := by
        rcases min_cases (L / supMeanQ f) (Real.log ((p d).αUp / (p d).αDown)) with
          ⟨hM_eq, _⟩ | ⟨hM_eq, _⟩
        · rw [show M = L / supMeanQ f from hM_eq]
          calc min (potentialW L f qL' qH' / 4) (Real.log ((p d).αUp / (p d).αDown))
              ≤ potentialW L f qL' qH' / 4 := min_le_left _ _
            _ ≤ ((4 / Real.pi) * (L / supMeanQ f)) / 4 := by linarith
            _ = (1 / Real.pi) * (L / supMeanQ f) := by ring
            _ ≤ max (1 / Real.pi) 1 * (L / supMeanQ f) :=
                mul_le_mul_of_nonneg_right (le_max_left _ _) hLE_pos.le
        · rw [show M = Real.log ((p d).αUp / (p d).αDown) from hM_eq]
          calc min (potentialW L f qL' qH' / 4) (Real.log ((p d).αUp / (p d).αDown))
              ≤ Real.log ((p d).αUp / (p d).αDown) := min_le_right _ _
            _ = 1 * Real.log ((p d).αUp / (p d).αDown) := (one_mul _).symm
            _ ≤ max (1 / Real.pi) 1 * Real.log ((p d).αUp / (p d).αDown) :=
                mul_le_mul_of_nonneg_right (le_max_right _ _) hlog_pos.le
      rw [pairDrift_def]
      have hmul := mul_le_mul hmin_le hgap_le hgap_nn (by positivity)
      dsimp only [cHi]; linarith
  have hS_ne : (classS d L U).Nonempty := by
    let f₀ := quadFormObj (L • (1 : Matrix (Fin d) (Fin d) ℝ))
    have hf₀1 : SatisfiesAsm1 L U f₀ := sphereObj_satisfiesAsm1 hL hLU
    exact ⟨f₀, mem_classS.mpr ⟨hf₀1, hAsm2 f₀ hf₀1⟩⟩
  refine ⟨hAsm2, hMem, hRate, ?_, ?_⟩
  · refine le_csInf (hS_ne.image _) ?_
    rintro _ ⟨f, hf, rfl⟩; exact (hRate f hf).1
  · obtain ⟨f₀, hf₀⟩ := hS_ne
    have hbdd : BddBelow (normalizedUpperRate (p d) L '' classS d L U) :=
      ⟨cLo, by rintro _ ⟨f, hf, rfl⟩; exact (hRate f hf).1⟩
    exact (csInf_le hbdd ⟨f₀, hf₀, rfl⟩).trans (hRate f₀ hf₀).2

/-- **Corollary 4 (`cor:upper`, L1744–1766; repaired claim (iii))**: for `0 < L ≤ U`,
`d`-independent `q^low ∈ (Φ(-√(2 / π)), 1 / 2)` and `q^high < 1 / 2`, and `d`-dependent
hyperparameters `p : ℕ → ESParams` with `Φ((α_↓ / α_↑) Φ⁻¹(q^low)) < q^high` and
`q^low < p_target < q^high` for all `d`, there exist `D > 3` and constants `0 < cLo ≤ cHi` such
that for every `d ≥ D`:
1. every `f` satisfying Assumption 1 also satisfies Assumption 2 (claim (i));
2. for every `f ∈ classS d L U`, `q^low ∈ I_q` and `q^high ∈ I_q^high(q^low)` (claim (ii));
3. for every `f ∈ classS d L U`, `cLo ≤ normalizedUpperRate (p d) L f ≤ cHi` (uniformly over
   `classS d L U`, repairing claim (iii));
4. `cLo ≤ sInf (normalizedUpperRate (p d) L '' classS d L U) ≤ cHi`. -/
theorem cor_upper {L U : ℝ} (hL : 0 < L) (hLU : L ≤ U)
    {qLow : ℝ} (hqLow : qLow ∈ Set.Ioo (stdNormalCdf (-√(2 / Real.pi))) (1 / 2))
    (p : ℕ → ESParams) {qHigh : ℝ} (hqHigh_lt : qHigh < 1 / 2)
    (hqHigh_lo : ∀ d, stdNormalCdf (((p d).αDown / (p d).αUp) * stdNormalInvCdf qLow) < qHigh)
    (hp_lo : ∀ d, qLow < (p d).pTarget) (hp_hi : ∀ d, (p d).pTarget < qHigh) :
    ∃ D : ℕ, 3 < D ∧ ∃ cLo cHi : ℝ, 0 < cLo ∧ cLo ≤ cHi ∧ ∀ d : ℕ, D ≤ d →
      (∀ f : EuclideanSpace ℝ (Fin d) → ℝ, SatisfiesAsm1 L U f → SatisfiesAsm2 f) ∧
      (∀ f ∈ classS d L U, qLow ∈ intervalIq f ∧ qHigh ∈ intervalIqHigh (p d) f qLow) ∧
      (∀ f ∈ classS d L U,
        cLo ≤ normalizedUpperRate (p d) L f ∧ normalizedUpperRate (p d) L f ≤ cHi) ∧
      (cLo ≤ sInf (normalizedUpperRate (p d) L '' classS d L U) ∧
        sInf (normalizedUpperRate (p d) L '' classS d L U) ≤ cHi) := by
  let qLow' : ℝ := (stdNormalCdf (-√(2 / Real.pi)) + qLow) / 2
  let qHigh' : ℝ := (qHigh + 1 / 2) / 2
  have hqLow' : qLow' ∈ Set.Ioo (stdNormalCdf (-√(2 / Real.pi))) (1 / 2) :=
    ⟨by dsimp only [qLow']; linarith [hqLow.1],
     by dsimp only [qLow']; linarith [hqLow.1, hqLow.2]⟩
  have hqLow'_lt : qLow' < qLow := by dsimp only [qLow']; linarith [hqLow.1]
  have hqHigh'_gt : qHigh < qHigh' := by dsimp only [qHigh']; linarith [hqHigh_lt]
  have hqHigh'_lt : qHigh' < 1 / 2 := by dsimp only [qHigh']; linarith [hqHigh_lt]
  have hqLow'_pos : 0 < qLow' := (stdNormalCdf_pos _).trans hqLow'.1
  have hqLow_pos : 0 < qLow := hqLow'_pos.trans hqLow'_lt
  have hinv_lt : stdNormalInvCdf qLow' < stdNormalInvCdf qLow :=
    strictMonoOn_stdNormalInvCdf ⟨hqLow'_pos, by linarith [hqLow'.2]⟩
      ⟨hqLow_pos, by linarith [hqLow.2]⟩ hqLow'_lt
  have hqHigh'_lo : ∀ d,
      stdNormalCdf (((p d).αDown / (p d).αUp) * stdNormalInvCdf qLow') < qHigh' := fun d ↦ by
    have hmul : ((p d).αDown / (p d).αUp) * stdNormalInvCdf qLow' <
        ((p d).αDown / (p d).αUp) * stdNormalInvCdf qLow :=
      mul_lt_mul_of_pos_left hinv_lt (div_pos (p d).αDown_pos (p d).αUp_pos)
    exact ((strictMono_stdNormalCdf hmul).trans (hqHigh_lo d)).trans hqHigh'_gt
  have hp_lo' : ∀ d, qLow' < (p d).pTarget := fun d ↦ hqLow'_lt.trans (hp_lo d)
  have hp_hi' : ∀ d, (p d).pTarget < qHigh' := fun d ↦ (hp_hi d).trans hqHigh'_gt
  let δ : ℝ := min ((qLow - stdNormalCdf (-√(2 / Real.pi))) / 2) ((1 / 2 - qHigh) / 2)
  have hδ_pos : 0 < δ := lt_min (by linarith [hqLow.1]) (by linarith [hqHigh_lt])
  have hmargin' : ∃ δ > 0, ∀ d, δ ≤ min ((p d).pTarget - qLow') (qHigh' - (p d).pTarget) := by
    refine ⟨δ, hδ_pos, fun d ↦ le_min ?_ ?_⟩
    · have h1 : δ ≤ (qLow - stdNormalCdf (-√(2 / Real.pi))) / 2 := min_le_left _ _
      dsimp only [qLow']; linarith [hp_lo d]
    · have h2 : δ ≤ (1 / 2 - qHigh) / 2 := min_le_right _ _
      dsimp only [qHigh']; linarith [hp_hi d]
  obtain ⟨D, hD_gt, cLo, cHi, hcLo_pos, hcLo_le_cHi, hD⟩ :=
    cor_upper_of_margin hL hLU hqLow' p hqHigh'_lt hqHigh'_lo hp_lo' hp_hi' hmargin'
  refine ⟨D, hD_gt, cLo, cHi, hcLo_pos, hcLo_le_cHi, fun d hd ↦ ?_⟩
  obtain ⟨hAsm2, hMem', hRate, hInf⟩ := hD d hd
  have hd_pos : 0 < d := by omega
  refine ⟨hAsm2, fun f hf ↦ ?_, hRate, hInf⟩
  have hqL' : qLow' ∈ intervalIq f := (hMem' f hf).1
  have hqL : qLow ∈ intervalIq f := by
    rw [intervalIq_def, Set.mem_Ioo] at hqL' ⊢
    exact ⟨hqL'.1.trans hqLow'_lt, hqLow.2⟩
  exact ⟨hqL, mem_intervalIqHigh_of_gt hd_pos (mem_classS.mp hf).1 (p d) hqL
    (hqHigh_lo d) hqHigh_lt⟩

/-- `liminf`/`limsup` formulation of Corollary 4(iii) (`cor:upper`, Eq. `eq:order_B`):
in `EReal`, `0 < liminf_{d → ∞} inf_{f ∈ 𝒮_{d, L, U}} normalizedUpperRate (p d) L f` and
`limsup_{d → ∞} inf_{f ∈ 𝒮_{d, L, U}} normalizedUpperRate (p d) L f < ⊤`. -/
theorem cor_upper_liminf_limsup {L U : ℝ} (hL : 0 < L) (hLU : L ≤ U)
    {qLow : ℝ} (hqLow : qLow ∈ Set.Ioo (stdNormalCdf (-√(2 / Real.pi))) (1 / 2))
    (p : ℕ → ESParams) {qHigh : ℝ} (hqHigh_lt : qHigh < 1 / 2)
    (hqHigh_lo : ∀ d, stdNormalCdf (((p d).αDown / (p d).αUp) * stdNormalInvCdf qLow) < qHigh)
    (hp_lo : ∀ d, qLow < (p d).pTarget) (hp_hi : ∀ d, (p d).pTarget < qHigh) :
    (0 : EReal) < liminf (fun d : ℕ ↦
        ((sInf (normalizedUpperRate (p d) L '' classS d L U) : ℝ) : EReal)) atTop ∧
      limsup (fun d : ℕ ↦
        ((sInf (normalizedUpperRate (p d) L '' classS d L U) : ℝ) : EReal)) atTop < ⊤ := by
  obtain ⟨D, _, cLo, cHi, hcLo_pos, _, hD⟩ :=
    cor_upper hL hLU hqLow p hqHigh_lt hqHigh_lo hp_lo hp_hi
  refine ⟨?_, ?_⟩
  · have hlo : (cLo : EReal) ≤ liminf (fun d : ℕ ↦
        ((sInf (normalizedUpperRate (p d) L '' classS d L U) : ℝ) : EReal)) atTop :=
      le_liminf_of_le (by isBoundedDefault)
        (eventually_atTop.mpr ⟨D, fun d hd ↦ EReal.coe_le_coe_iff.mpr (hD d hd).2.2.2.1⟩)
    exact (EReal.coe_pos.mpr hcLo_pos).trans_le hlo
  · have hhi : limsup (fun d : ℕ ↦
        ((sInf (normalizedUpperRate (p d) L '' classS d L U) : ℝ) : EReal)) atTop ≤
        (cHi : EReal) :=
      limsup_le_of_le (by isBoundedDefault)
        (eventually_atTop.mpr ⟨D, fun d hd ↦ EReal.coe_le_coe_iff.mpr (hD d hd).2.2.2.2⟩)
    exact hhi.trans_lt (EReal.coe_lt_top cHi)

end UniformAsymptotics

end Papers.arxiv_2209_12467
