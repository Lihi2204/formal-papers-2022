module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jan Elias, Klemens Fellner, Peter Hofer,
   Monika Oberer, Renate Schreiber, Rudolf Zechner, "The potential roles of transacylation in
   intracellular lipolysis and related QSSA approximations", arXiv:2209.06667 (v1),
   https://arxiv.org/abs/2209.06667. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Papers.arxiv_2209_06667.ScalingAndGlobalBounds

import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.Monotone
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Topology.Order.IntermediateValue

/-!
# Qualitative Role of Diacylglycerol Transacylation in Lipolysis

This module formalizes under standard Lean axioms the analytical structure underlying Section 3 of
Elias, Fellner, Hofer, Oberer, Schreiber, and Zechner (`arXiv:2209.06667v1`): strict monotonicity
of downstream product concentrations, unique fractional triacylglycerol (TG) processing and
monoacylglycerol (MG) / fatty acid (FA) production times, strict precedence of TG processing before
downstream MG and FA production, the exact closed-form `κ = 0` Michaelis–Menten substrate law and
its `(V, L)`-independence, strict slowdown of TG processing under positive diacylglycerol (DG)
transacylation (`κ > 0`), and the relative DG transacylation share together with its stoichiometric
MG-yield identity, monotonicity, and asymptotic limits.

## Main declarations

- `Papers.arxiv_2209_06667.IsLipolysisSolution.strictMonoOn_p`,
  `Papers.arxiv_2209_06667.IsLipolysisSolution.strictMonoOn_f`,
  `Papers.arxiv_2209_06667.IsLipolysisSolution.p_lt_equilibrium`,
  `Papers.arxiv_2209_06667.IsLipolysisSolution.f_lt_equilibrium`: strict monotonicity and strict
  finite-time pre-equilibrium bounds for MG (`p`) and FA (`f`) concentrations on `[0, ∞)`.
- `Papers.arxiv_2209_06667.existsUnique_tgProcessTime`,
  `Papers.arxiv_2209_06667.existsUnique_mgProdTime`,
  `Papers.arxiv_2209_06667.existsUnique_faProdTime`,
  `Papers.arxiv_2209_06667.tgProcessTime`, `Papers.arxiv_2209_06667.mgProdTime`,
  `Papers.arxiv_2209_06667.faProdTime`: existence, uniqueness, positivity, and stage monotonicity
  of fractional TG processing and MG/FA production times for `α ∈ (0, 1)` from pure-TG initial data.
- `Papers.arxiv_2209_06667.tgProcessTime_lt_mgProdTime`,
  `Papers.arxiv_2209_06667.tgProcessTime_lt_faProdTime`,
  `Papers.arxiv_2209_06667.half_tgProcessTime_lt_mg_and_fa`: strict ordering between fractional
  TG processing time and downstream MG and FA production times, including at the 50% threshold.
- `Papers.arxiv_2209_06667.kappa_zero_substrate_implicit`,
  `Papers.arxiv_2209_06667.tgProcessTime_kappa_zero`,
  `Papers.arxiv_2209_06667.tgProcessTime_kappa_zero_indep`: exact implicit substrate trajectory
  `K * log(s(t)) + s(t) = 1 - t` at `κ = 0` and exact `(V, L)`-independent closed form for
  `tgProcessTime K L V 0 α`.
- `Papers.arxiv_2209_06667.lipolysisSolS_kappa_zero_lt_pos`,
  `Papers.arxiv_2209_06667.tgProcessTime_kappa_zero_lt_pos`,
  `Papers.arxiv_2209_06667.relTimeChange`,
  `Papers.arxiv_2209_06667.relTimeChange_tgProcessTime_pos`: strict substrate retention and
  strict positive relative delay of TG processing caused by DG transacylation (`κ > 0`).
- `Papers.arxiv_2209_06667.dgTransacylationShare`,
  `Papers.arxiv_2209_06667.strictMonoOn_dgTransacylationShare_kappa`,
  `Papers.arxiv_2209_06667.strictMonoOn_dgTransacylationShare_q`,
  `Papers.arxiv_2209_06667.tendsto_dgTransacylationShare_kappa_atTop`,
  `Papers.arxiv_2209_06667.tendsto_dgTransacylationShare_q_atTop`,
  `Papers.arxiv_2209_06667.mgYield_div_dgLoss_eq`: relative DG transacylation processing share
  `2 * κ * q ^ 2 / dgLoss κ q`, monotonicity and asymptotic limits in `κ` and `q`, and the exact
  stoichiometric MG-per-DG yield identity `1 - dgTransacylationShare κ q / 2`.

## Source correspondence

- `ArXiv.tex`, Section 3 (`\label{sec:role}`,
  lines 695–720): `IsLipolysisSolution.strictMonoOn_p`, `IsLipolysisSolution.strictMonoOn_f`,
  `tgProcessTime`, `mgProdTime`, `faProdTime`, `tgProcessTime_lt_mgProdTime`,
  `tgProcessTime_lt_faProdTime`, `half_tgProcessTime_lt_mg_and_fa`.
- `ArXiv.tex`, Section 3 (lines 721–728, 752–755):
  `dgTransacylationShare`, `dgTransacylationShare_mem_Ico`, `dgTransacylationShare_mem_Ioo`,
  `strictMonoOn_dgTransacylationShare_kappa`, `strictMonoOn_dgTransacylationShare_q`,
  `tendsto_dgTransacylationShare_kappa_atTop`, `tendsto_dgTransacylationShare_q_atTop`,
  `dgHydrolysisShare`, `mgYield_div_dgLoss_eq`.
- `ArXiv.tex`, Section 3 (`\label{fig:50prob}`,
  lines 729, 756–833): `kappa_zero_substrate_implicit`, `tgProcessTime_kappa_zero`,
  `tgProcessTime_kappa_zero_indep`, `lipolysisSolS_kappa_zero_lt_pos`,
  `tgProcessTime_kappa_zero_lt_pos`, `relTimeChange`, `relTimeChange_tgProcessTime_pos`,
  `strictMonoOn_tgProcessTime`, `strictMonoOn_mgProdTime`, `strictMonoOn_faProdTime`.

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

open Filter Real Set
open scoped Topology

namespace Papers.arxiv_2209_06667

/-! ## 1. Strict Monotonicity and Finite-Time Bounds of Products `p` and `f` -/

/-- Strict monotonicity of the nondimensional MG product concentration `p` on `[0, ∞)` for any
lipolysis solution with `0 < K`, `0 < L`, `0 < V`, `0 ≤ κ`, `s 0 = 1`, and `0 ≤ q 0`. -/
theorem IsLipolysisSolution.strictMonoOn_p {K L V κ : ℝ} {s q p f : ℝ → ℝ}
    (hK : 0 < K) (hL : 0 < L) (hV : 0 < V) (hκ : 0 ≤ κ)
    (hsol : IsLipolysisSolution K L V κ s q p f)
    (hs0 : s 0 = 1) (hq0 : 0 ≤ q 0) :
    StrictMonoOn p (Ici 0) := by
  refine strictMonoOn_of_deriv_pos (convex_Ici 0) hsol.continuousOn_p fun t ht ↦ ?_
  rw [interior_Ici] at ht
  rw [(hsol.hasDerivAt_p ht).deriv]
  have hq_pos : 0 < q t := hsol.toSQSubsystem.q_pos hK hL hV hκ hs0 hq0 ht
  have hm2_pos : 0 < m2 (q t) := m2_pos hq_pos
  have hquad_nn : 0 ≤ κ * q t ^ 2 := by positivity
  exact mul_pos hV (by linarith)

/-- Strict monotonicity of the nondimensional FA product concentration `f` on `[0, ∞)` for any
lipolysis solution with `0 < K`, `0 < L`, `0 < V`, `0 ≤ κ`, `s 0 = 1`, and `0 ≤ q 0`. -/
theorem IsLipolysisSolution.strictMonoOn_f {K L V κ : ℝ} {s q p f : ℝ → ℝ}
    (hK : 0 < K) (hL : 0 < L) (hV : 0 < V) (hκ : 0 ≤ κ)
    (hsol : IsLipolysisSolution K L V κ s q p f)
    (hs0 : s 0 = 1) (hq0 : 0 ≤ q 0) :
    StrictMonoOn f (Ici 0) := by
  refine strictMonoOn_of_deriv_pos (convex_Ici 0) hsol.continuousOn_f fun t ht ↦ ?_
  rw [interior_Ici] at ht
  rw [(hsol.hasDerivAt_f ht).deriv]
  have hs_pos : 0 < s t := hsol.toSQSubsystem.s_pos hK hL hV hκ hs0 hq0 ht.le
  have hq_pos : 0 < q t := hsol.toSQSubsystem.q_pos hK hL hV hκ hs0 hq0 ht
  exact add_pos (m1_pos hK hs_pos) (mul_pos hV (m2_pos hq_pos))

/-- Strict positivity `0 < p t` for all `t > 0` when `p 0 = 0`, `s 0 = 1`, and `0 ≤ q 0`. -/
theorem IsLipolysisSolution.p_pos {K L V κ : ℝ} {s q p f : ℝ → ℝ}
    (hK : 0 < K) (hL : 0 < L) (hV : 0 < V) (hκ : 0 ≤ κ)
    (hsol : IsLipolysisSolution K L V κ s q p f)
    (hs0 : s 0 = 1) (hq0 : 0 ≤ q 0) (hp0 : p 0 = 0) {t : ℝ} (ht : 0 < t) :
    0 < p t :=
  hp0 ▸ hsol.strictMonoOn_p hK hL hV hκ hs0 hq0 (le_refl 0) ht.le ht

/-- Strict positivity `0 < f t` for all `t > 0` when `f 0 = 0`, `s 0 = 1`, and `0 ≤ q 0`. -/
theorem IsLipolysisSolution.f_pos {K L V κ : ℝ} {s q p f : ℝ → ℝ}
    (hK : 0 < K) (hL : 0 < L) (hV : 0 < V) (hκ : 0 ≤ κ)
    (hsol : IsLipolysisSolution K L V κ s q p f)
    (hs0 : s 0 = 1) (hq0 : 0 ≤ q 0) (hf0 : f 0 = 0) {t : ℝ} (ht : 0 < t) :
    0 < f t :=
  hf0 ▸ hsol.strictMonoOn_f hK hL hV hκ hs0 hq0 (le_refl 0) ht.le ht

/-- At every finite time `t ≥ 0`, the MG concentration `p t` remains strictly below its asymptotic
equilibrium value `1 + q 0 / L`. -/
theorem IsLipolysisSolution.p_lt_equilibrium {K L V κ : ℝ} {s q p f : ℝ → ℝ}
    (hK : 0 < K) (hL : 0 < L) (hV : 0 < V) (hκ : 0 ≤ κ)
    (hsol : IsLipolysisSolution K L V κ s q p f)
    (hs0 : s 0 = 1) (hq0 : 0 ≤ q 0) (hp0 : p 0 = 0) {t : ℝ} (ht : 0 ≤ t) :
    p t < 1 + q 0 / L := by
  have hs_pos : 0 < s t := hsol.toSQSubsystem.s_pos hK hL hV hκ hs0 hq0 ht
  have hq_nn : 0 ≤ q t := hsol.toSQSubsystem.q_nonneg hK hL hV hκ (by linarith) hq0 ht
  have hqL_nn : 0 ≤ q t / L := div_nonneg hq_nn hL.le
  have hgl := nondim_glycerol_conservation hL hsol hs0 hp0 ht
  linarith

/-- At every finite time `t ≥ 0`, the FA concentration `f t` remains strictly below its asymptotic
equilibrium value `2 + q 0 / L`. -/
theorem IsLipolysisSolution.f_lt_equilibrium {K L V κ : ℝ} {s q p f : ℝ → ℝ}
    (hK : 0 < K) (hL : 0 < L) (hV : 0 < V) (hκ : 0 ≤ κ)
    (hsol : IsLipolysisSolution K L V κ s q p f)
    (hs0 : s 0 = 1) (hq0 : 0 ≤ q 0) (hp0 : p 0 = 0) (hf0 : f 0 = 0) {t : ℝ} (ht : 0 ≤ t) :
    f t < 2 + q 0 / L := by
  have hs_pos : 0 < s t := hsol.toSQSubsystem.s_pos hK hL hV hκ hs0 hq0 ht
  have hq_nn : 0 ≤ q t := hsol.toSQSubsystem.q_nonneg hK hL hV hκ (by linarith) hq0 ht
  have hqL_nn : 0 ≤ q t / L := div_nonneg hq_nn hL.le
  have hfa := nondim_reduced_fattyAcid_conservation hL hsol hs0 hp0 hf0 ht
  linarith

/-- Strict anti-monotonicity of the canonical pure-TG substrate trajectory
`lipolysisSolS K L V κ 0` on `[0, ∞)`. -/
theorem strictAntiOn_lipolysisSolS_zero {K L V κ : ℝ}
    (hK : 0 < K) (hL : 0 < L) (hV : 0 < V) (hκ : 0 ≤ κ) :
    StrictAntiOn (lipolysisSolS K L V κ 0) (Ici 0) := by
  obtain ⟨hsol, hs0, hq0, _, _⟩ := isLipolysisSolution_lipolysisSol hK hL hV hκ le_rfl
  have hm1_pos : 0 < m1 K 1 := m1_pos hK zero_lt_one
  exact hsol.toSQSubsystem.strictAntiOn_s hK hL hV hκ hs0 (by linarith) (by rw [hq0]; linarith)

/-- Strict monotonicity of the canonical pure-TG MG trajectory `lipolysisSolP K L V κ 0` on
`[0, ∞)`. -/
theorem strictMonoOn_lipolysisSolP_zero {K L V κ : ℝ}
    (hK : 0 < K) (hL : 0 < L) (hV : 0 < V) (hκ : 0 ≤ κ) :
    StrictMonoOn (lipolysisSolP K L V κ 0) (Ici 0) := by
  obtain ⟨hsol, hs0, hq0, _, _⟩ := isLipolysisSolution_lipolysisSol hK hL hV hκ le_rfl
  exact hsol.strictMonoOn_p hK hL hV hκ hs0 (by linarith)

/-- Strict monotonicity of the canonical pure-TG FA trajectory `lipolysisSolF K L V κ 0` on
`[0, ∞)`. -/
theorem strictMonoOn_lipolysisSolF_zero {K L V κ : ℝ}
    (hK : 0 < K) (hL : 0 < L) (hV : 0 < V) (hκ : 0 ≤ κ) :
    StrictMonoOn (lipolysisSolF K L V κ 0) (Ici 0) := by
  obtain ⟨hsol, hs0, hq0, _, _⟩ := isLipolysisSolution_lipolysisSol hK hL hV hκ le_rfl
  exact hsol.strictMonoOn_f hK hL hV hκ hs0 (by linarith)

/-! ## 2. Unique Fractional Processing and Production Times -/

private lemma existsUnique_Ici_of_strictAntiOn_tendsto {g : ℝ → ℝ} {a b y : ℝ}
    (hcont : ContinuousOn g (Ici 0)) (hanti : StrictAntiOn g (Ici 0))
    (h0 : g 0 = a) (htend : Tendsto g atTop (𝓝 b)) (hy : y ∈ Ioo b a) :
    ∃! t : ℝ, 0 ≤ t ∧ g t = y := by
  obtain ⟨T₀, hT₀⟩ := eventually_atTop.mp (htend.eventually (gt_mem_nhds hy.1))
  let T : ℝ := max T₀ 1
  have hT_nn : 0 ≤ T := le_trans zero_le_one (le_max_right T₀ 1)
  have hgT : g T < y := hT₀ T (le_max_left T₀ 1)
  have hy_mem : y ∈ Icc (g T) (g 0) := ⟨hgT.le, h0 ▸ hy.2.le⟩
  obtain ⟨t, ht_Icc, hgt⟩ :=
    intermediate_value_Icc' hT_nn (hcont.mono Icc_subset_Ici_self) hy_mem
  exact ⟨t, ⟨ht_Icc.1, hgt⟩, fun t' ⟨ht'_nn, hgt'⟩ ↦
    hanti.injOn ht'_nn ht_Icc.1 (hgt'.trans hgt.symm)⟩

private lemma existsUnique_Ici_of_strictMonoOn_tendsto {g : ℝ → ℝ} {a b y : ℝ}
    (hcont : ContinuousOn g (Ici 0)) (hmono : StrictMonoOn g (Ici 0))
    (h0 : g 0 = a) (htend : Tendsto g atTop (𝓝 b)) (hy : y ∈ Ioo a b) :
    ∃! t : ℝ, 0 ≤ t ∧ g t = y := by
  obtain ⟨T₀, hT₀⟩ := eventually_atTop.mp (htend.eventually (lt_mem_nhds hy.2))
  let T : ℝ := max T₀ 1
  have hT_nn : 0 ≤ T := le_trans zero_le_one (le_max_right T₀ 1)
  have hgT : y < g T := hT₀ T (le_max_left T₀ 1)
  have hy_mem : y ∈ Icc (g 0) (g T) := ⟨h0 ▸ hy.1.le, hgT.le⟩
  obtain ⟨t, ht_Icc, hgt⟩ :=
    intermediate_value_Icc hT_nn (hcont.mono Icc_subset_Ici_self) hy_mem
  exact ⟨t, ⟨ht_Icc.1, hgt⟩, fun t' ⟨ht'_nn, hgt'⟩ ↦
    hmono.injOn ht'_nn ht_Icc.1 (hgt'.trans hgt.symm)⟩

/-- Existence and uniqueness of the time `t ≥ 0` required to process a fraction `α ∈ (0, 1)` of
the initial TG substrate (`s(t) = 1 - α`) starting from pure-TG initial data (`q₀ = 0`). -/
theorem existsUnique_tgProcessTime {K L V κ α : ℝ}
    (hK : 0 < K) (hL : 0 < L) (hV : 0 < V) (hκ : 0 ≤ κ) (hα : α ∈ Ioo 0 1) :
    ∃! t : ℝ, 0 ≤ t ∧ lipolysisSolS K L V κ 0 t = 1 - α := by
  obtain ⟨hsol, hs0, hq0, hp0, hf0⟩ := isLipolysisSolution_lipolysisSol hK hL hV hκ le_rfl
  obtain ⟨hs_lim, _, _, _⟩ :=
    hsol.tendsto_equilibrium hK hL hV hκ hs0 (by linarith) hp0 hf0
  exact existsUnique_Ici_of_strictAntiOn_tendsto hsol.continuousOn_s
    (strictAntiOn_lipolysisSolS_zero hK hL hV hκ) hs0 hs_lim
    ⟨by linarith [hα.2], by linarith [hα.1]⟩

/-- Existence and uniqueness of the time `t ≥ 0` required to produce a fraction `α ∈ (0, 1)` of
the asymptotic MG yield (`p(t) = α`) starting from pure-TG initial data (`q₀ = 0`). -/
theorem existsUnique_mgProdTime {K L V κ α : ℝ}
    (hK : 0 < K) (hL : 0 < L) (hV : 0 < V) (hκ : 0 ≤ κ) (hα : α ∈ Ioo 0 1) :
    ∃! t : ℝ, 0 ≤ t ∧ lipolysisSolP K L V κ 0 t = α := by
  obtain ⟨hsol, hs0, hq0, hp0, hf0⟩ := isLipolysisSolution_lipolysisSol hK hL hV hκ le_rfl
  obtain ⟨_, _, hp_lim, _⟩ :=
    hsol.tendsto_equilibrium hK hL hV hκ hs0 (by linarith) hp0 hf0
  have hp_lim' : Tendsto (lipolysisSolP K L V κ 0) atTop (𝓝 1) := by
    rw [hq0, zero_div, add_zero] at hp_lim; exact hp_lim
  exact existsUnique_Ici_of_strictMonoOn_tendsto hsol.continuousOn_p
    (strictMonoOn_lipolysisSolP_zero hK hL hV hκ) hp0 hp_lim' hα

/-- Existence and uniqueness of the time `t ≥ 0` required to produce a fraction `α ∈ (0, 1)` of
the asymptotic FA yield (`f(t) = 2 * α`) starting from pure-TG initial data (`q₀ = 0`). -/
theorem existsUnique_faProdTime {K L V κ α : ℝ}
    (hK : 0 < K) (hL : 0 < L) (hV : 0 < V) (hκ : 0 ≤ κ) (hα : α ∈ Ioo 0 1) :
    ∃! t : ℝ, 0 ≤ t ∧ lipolysisSolF K L V κ 0 t = 2 * α := by
  obtain ⟨hsol, hs0, hq0, hp0, hf0⟩ := isLipolysisSolution_lipolysisSol hK hL hV hκ le_rfl
  obtain ⟨_, _, _, hf_lim⟩ :=
    hsol.tendsto_equilibrium hK hL hV hκ hs0 (by linarith) hp0 hf0
  have hf_lim' : Tendsto (lipolysisSolF K L V κ 0) atTop (𝓝 2) := by
    rw [hq0, zero_div, add_zero] at hf_lim; exact hf_lim
  exact existsUnique_Ici_of_strictMonoOn_tendsto hsol.continuousOn_f
    (strictMonoOn_lipolysisSolF_zero hK hL hV hκ) hf0 hf_lim'
    ⟨by linarith [hα.1], by linarith [hα.2]⟩

/-- Unique nondimensional time `t ≥ 0` at which a fraction `α ∈ (0, 1)` of the initial TG
substrate has been processed (`lipolysisSolS K L V κ 0 t = 1 - α`), returning `0` outside the
admissible parameter domain. -/
noncomputable def tgProcessTime (K L V κ α : ℝ) : ℝ :=
  if h : 0 < K ∧ 0 < L ∧ 0 < V ∧ 0 ≤ κ ∧ α ∈ Ioo 0 1 then
    (existsUnique_tgProcessTime h.1 h.2.1 h.2.2.1 h.2.2.2.1 h.2.2.2.2).exists.choose
  else 0

/-- Defining equality for `tgProcessTime`. -/
theorem tgProcessTime_def (K L V κ α : ℝ) :
    tgProcessTime K L V κ α =
      if h : 0 < K ∧ 0 < L ∧ 0 < V ∧ 0 ≤ κ ∧ α ∈ Ioo 0 1 then
        (existsUnique_tgProcessTime h.1 h.2.1 h.2.2.1 h.2.2.2.1 h.2.2.2.2).exists.choose
      else 0 := rfl

/-- Nonnegativity of `tgProcessTime K L V κ α` for all real parameters. -/
theorem tgProcessTime_nonneg (K L V κ α : ℝ) : 0 ≤ tgProcessTime K L V κ α := by
  rw [tgProcessTime_def]
  split_ifs with h
  · exact ((existsUnique_tgProcessTime h.1 h.2.1 h.2.2.1 h.2.2.2.1 h.2.2.2.2).exists.choose_spec).1
  · exact le_rfl

/-- Defining substrate identity `lipolysisSolS K L V κ 0 (tgProcessTime K L V κ α) = 1 - α`. -/
theorem tgProcessTime_spec {K L V κ α : ℝ}
    (hK : 0 < K) (hL : 0 < L) (hV : 0 < V) (hκ : 0 ≤ κ) (hα : α ∈ Ioo 0 1) :
    lipolysisSolS K L V κ 0 (tgProcessTime K L V κ α) = 1 - α := by
  have h : 0 < K ∧ 0 < L ∧ 0 < V ∧ 0 ≤ κ ∧ α ∈ Ioo 0 1 := ⟨hK, hL, hV, hκ, hα⟩
  rw [tgProcessTime_def, dite_eq_left_of_eq_true (eq_true h)]
  exact ((existsUnique_tgProcessTime hK hL hV hκ hα).exists.choose_spec).2

/-- Strict positivity `0 < tgProcessTime K L V κ α` in the admissible regime. -/
theorem tgProcessTime_pos {K L V κ α : ℝ}
    (hK : 0 < K) (hL : 0 < L) (hV : 0 < V) (hκ : 0 ≤ κ) (hα : α ∈ Ioo 0 1) :
    0 < tgProcessTime K L V κ α := by
  rcases eq_or_lt_of_le (tgProcessTime_nonneg K L V κ α) with h0 | hpos
  · exfalso
    have hspec := tgProcessTime_spec hK hL hV hκ hα
    have hs0 := (isLipolysisSolution_lipolysisSol hK hL hV hκ le_rfl).2.1
    rw [← h0, hs0] at hspec
    linarith [hα.1]
  · exact hpos

/-- Uniqueness characterization: any `t ≥ 0` satisfying `lipolysisSolS K L V κ 0 t = 1 - α`
equals `tgProcessTime K L V κ α`. -/
theorem eq_tgProcessTime_of_eq {K L V κ α t : ℝ}
    (hK : 0 < K) (hL : 0 < L) (hV : 0 < V) (hκ : 0 ≤ κ) (hα : α ∈ Ioo 0 1)
    (ht : 0 ≤ t) (heq : lipolysisSolS K L V κ 0 t = 1 - α) :
    t = tgProcessTime K L V κ α :=
  (strictAntiOn_lipolysisSolS_zero hK hL hV hκ).injOn ht (tgProcessTime_nonneg K L V κ α)
    (heq.trans (tgProcessTime_spec hK hL hV hκ hα).symm)

/-- Unique nondimensional time `t ≥ 0` at which a fraction `α ∈ (0, 1)` of the asymptotic MG
product has been produced (`lipolysisSolP K L V κ 0 t = α`), returning `0` outside the admissible
parameter domain. -/
noncomputable def mgProdTime (K L V κ α : ℝ) : ℝ :=
  if h : 0 < K ∧ 0 < L ∧ 0 < V ∧ 0 ≤ κ ∧ α ∈ Ioo 0 1 then
    (existsUnique_mgProdTime h.1 h.2.1 h.2.2.1 h.2.2.2.1 h.2.2.2.2).exists.choose
  else 0

/-- Defining equality for `mgProdTime`. -/
theorem mgProdTime_def (K L V κ α : ℝ) :
    mgProdTime K L V κ α =
      if h : 0 < K ∧ 0 < L ∧ 0 < V ∧ 0 ≤ κ ∧ α ∈ Ioo 0 1 then
        (existsUnique_mgProdTime h.1 h.2.1 h.2.2.1 h.2.2.2.1 h.2.2.2.2).exists.choose
      else 0 := rfl

/-- Nonnegativity of `mgProdTime K L V κ α` for all real parameters. -/
theorem mgProdTime_nonneg (K L V κ α : ℝ) : 0 ≤ mgProdTime K L V κ α := by
  rw [mgProdTime_def]
  split_ifs with h
  · exact ((existsUnique_mgProdTime h.1 h.2.1 h.2.2.1 h.2.2.2.1 h.2.2.2.2).exists.choose_spec).1
  · exact le_rfl

/-- Defining MG production identity `lipolysisSolP K L V κ 0 (mgProdTime K L V κ α) = α`. -/
theorem mgProdTime_spec {K L V κ α : ℝ}
    (hK : 0 < K) (hL : 0 < L) (hV : 0 < V) (hκ : 0 ≤ κ) (hα : α ∈ Ioo 0 1) :
    lipolysisSolP K L V κ 0 (mgProdTime K L V κ α) = α := by
  have h : 0 < K ∧ 0 < L ∧ 0 < V ∧ 0 ≤ κ ∧ α ∈ Ioo 0 1 := ⟨hK, hL, hV, hκ, hα⟩
  rw [mgProdTime_def, dite_eq_left_of_eq_true (eq_true h)]
  exact ((existsUnique_mgProdTime hK hL hV hκ hα).exists.choose_spec).2

/-- Strict positivity `0 < mgProdTime K L V κ α` in the admissible regime. -/
theorem mgProdTime_pos {K L V κ α : ℝ}
    (hK : 0 < K) (hL : 0 < L) (hV : 0 < V) (hκ : 0 ≤ κ) (hα : α ∈ Ioo 0 1) :
    0 < mgProdTime K L V κ α := by
  rcases eq_or_lt_of_le (mgProdTime_nonneg K L V κ α) with h0 | hpos
  · exfalso
    have hspec := mgProdTime_spec hK hL hV hκ hα
    have hp0 := (isLipolysisSolution_lipolysisSol hK hL hV hκ le_rfl).2.2.2.1
    rw [← h0, hp0] at hspec
    linarith [hα.1]
  · exact hpos

/-- Uniqueness characterization: any `t ≥ 0` satisfying `lipolysisSolP K L V κ 0 t = α` equals
`mgProdTime K L V κ α`. -/
theorem eq_mgProdTime_of_eq {K L V κ α t : ℝ}
    (hK : 0 < K) (hL : 0 < L) (hV : 0 < V) (hκ : 0 ≤ κ) (hα : α ∈ Ioo 0 1)
    (ht : 0 ≤ t) (heq : lipolysisSolP K L V κ 0 t = α) :
    t = mgProdTime K L V κ α :=
  (strictMonoOn_lipolysisSolP_zero hK hL hV hκ).injOn ht (mgProdTime_nonneg K L V κ α)
    (heq.trans (mgProdTime_spec hK hL hV hκ hα).symm)

/-- Unique nondimensional time `t ≥ 0` at which a fraction `α ∈ (0, 1)` of the asymptotic FA
product has been produced (`lipolysisSolF K L V κ 0 t = 2 * α`), returning `0` outside the
admissible parameter domain. -/
noncomputable def faProdTime (K L V κ α : ℝ) : ℝ :=
  if h : 0 < K ∧ 0 < L ∧ 0 < V ∧ 0 ≤ κ ∧ α ∈ Ioo 0 1 then
    (existsUnique_faProdTime h.1 h.2.1 h.2.2.1 h.2.2.2.1 h.2.2.2.2).exists.choose
  else 0

/-- Defining equality for `faProdTime`. -/
theorem faProdTime_def (K L V κ α : ℝ) :
    faProdTime K L V κ α =
      if h : 0 < K ∧ 0 < L ∧ 0 < V ∧ 0 ≤ κ ∧ α ∈ Ioo 0 1 then
        (existsUnique_faProdTime h.1 h.2.1 h.2.2.1 h.2.2.2.1 h.2.2.2.2).exists.choose
      else 0 := rfl

/-- Nonnegativity of `faProdTime K L V κ α` for all real parameters. -/
theorem faProdTime_nonneg (K L V κ α : ℝ) : 0 ≤ faProdTime K L V κ α := by
  rw [faProdTime_def]
  split_ifs with h
  · exact ((existsUnique_faProdTime h.1 h.2.1 h.2.2.1 h.2.2.2.1 h.2.2.2.2).exists.choose_spec).1
  · exact le_rfl

/-- Defining FA production identity `lipolysisSolF K L V κ 0 (faProdTime K L V κ α) = 2 * α`. -/
theorem faProdTime_spec {K L V κ α : ℝ}
    (hK : 0 < K) (hL : 0 < L) (hV : 0 < V) (hκ : 0 ≤ κ) (hα : α ∈ Ioo 0 1) :
    lipolysisSolF K L V κ 0 (faProdTime K L V κ α) = 2 * α := by
  have h : 0 < K ∧ 0 < L ∧ 0 < V ∧ 0 ≤ κ ∧ α ∈ Ioo 0 1 := ⟨hK, hL, hV, hκ, hα⟩
  rw [faProdTime_def, dite_eq_left_of_eq_true (eq_true h)]
  exact ((existsUnique_faProdTime hK hL hV hκ hα).exists.choose_spec).2

/-- Strict positivity `0 < faProdTime K L V κ α` in the admissible regime. -/
theorem faProdTime_pos {K L V κ α : ℝ}
    (hK : 0 < K) (hL : 0 < L) (hV : 0 < V) (hκ : 0 ≤ κ) (hα : α ∈ Ioo 0 1) :
    0 < faProdTime K L V κ α := by
  rcases eq_or_lt_of_le (faProdTime_nonneg K L V κ α) with h0 | hpos
  · exfalso
    have hspec := faProdTime_spec hK hL hV hκ hα
    have hf0 := (isLipolysisSolution_lipolysisSol hK hL hV hκ le_rfl).2.2.2.2
    rw [← h0, hf0] at hspec
    linarith [hα.1]
  · exact hpos

/-- Uniqueness characterization: any `t ≥ 0` satisfying `lipolysisSolF K L V κ 0 t = 2 * α` equals
`faProdTime K L V κ α`. -/
theorem eq_faProdTime_of_eq {K L V κ α t : ℝ}
    (hK : 0 < K) (hL : 0 < L) (hV : 0 < V) (hκ : 0 ≤ κ) (hα : α ∈ Ioo 0 1)
    (ht : 0 ≤ t) (heq : lipolysisSolF K L V κ 0 t = 2 * α) :
    t = faProdTime K L V κ α :=
  (strictMonoOn_lipolysisSolF_zero hK hL hV hκ).injOn ht (faProdTime_nonneg K L V κ α)
    (heq.trans (faProdTime_spec hK hL hV hκ hα).symm)

/-- Strict monotonicity of `α ↦ tgProcessTime K L V κ α` with respect to the processed substrate
fraction `α ∈ (0, 1)`. -/
theorem strictMonoOn_tgProcessTime {K L V κ : ℝ}
    (hK : 0 < K) (hL : 0 < L) (hV : 0 < V) (hκ : 0 ≤ κ) :
    StrictMonoOn (tgProcessTime K L V κ) (Ioo 0 1) := by
  intro α₁ hα₁ α₂ hα₂ hlt
  have hs_lt : lipolysisSolS K L V κ 0 (tgProcessTime K L V κ α₂) <
      lipolysisSolS K L V κ 0 (tgProcessTime K L V κ α₁) := by
    rw [tgProcessTime_spec hK hL hV hκ hα₁, tgProcessTime_spec hK hL hV hκ hα₂]
    linarith
  exact ((strictAntiOn_lipolysisSolS_zero hK hL hV hκ).lt_iff_gt
    (tgProcessTime_nonneg K L V κ α₂) (tgProcessTime_nonneg K L V κ α₁)).mp hs_lt

/-- Strict monotonicity of `α ↦ mgProdTime K L V κ α` with respect to the produced MG fraction
`α ∈ (0, 1)`. -/
theorem strictMonoOn_mgProdTime {K L V κ : ℝ}
    (hK : 0 < K) (hL : 0 < L) (hV : 0 < V) (hκ : 0 ≤ κ) :
    StrictMonoOn (mgProdTime K L V κ) (Ioo 0 1) := by
  intro α₁ hα₁ α₂ hα₂ hlt
  have hp_lt : lipolysisSolP K L V κ 0 (mgProdTime K L V κ α₁) <
      lipolysisSolP K L V κ 0 (mgProdTime K L V κ α₂) := by
    rw [mgProdTime_spec hK hL hV hκ hα₁, mgProdTime_spec hK hL hV hκ hα₂]
    exact hlt
  exact ((strictMonoOn_lipolysisSolP_zero hK hL hV hκ).lt_iff_lt
    (mgProdTime_nonneg K L V κ α₁) (mgProdTime_nonneg K L V κ α₂)).mp hp_lt

/-- Strict monotonicity of `α ↦ faProdTime K L V κ α` with respect to the produced FA fraction
`α ∈ (0, 1)`. -/
theorem strictMonoOn_faProdTime {K L V κ : ℝ}
    (hK : 0 < K) (hL : 0 < L) (hV : 0 < V) (hκ : 0 ≤ κ) :
    StrictMonoOn (faProdTime K L V κ) (Ioo 0 1) := by
  intro α₁ hα₁ α₂ hα₂ hlt
  have hf_lt : lipolysisSolF K L V κ 0 (faProdTime K L V κ α₁) <
      lipolysisSolF K L V κ 0 (faProdTime K L V κ α₂) := by
    rw [faProdTime_spec hK hL hV hκ hα₁, faProdTime_spec hK hL hV hκ hα₂]
    linarith
  exact ((strictMonoOn_lipolysisSolF_zero hK hL hV hκ).lt_iff_lt
    (faProdTime_nonneg K L V κ α₁) (faProdTime_nonneg K L V κ α₂)).mp hf_lt

/-! ## 3. Strict Precedence of TG Processing Before MG and FA Production -/

/-- For every target fraction `α ∈ (0, 1)`, the time required to produce fraction `α` of the final
MG yield is strictly greater than the time required to process fraction `α` of the initial TG
substrate, because positive intermediate DG concentration `q > 0` retains glycerol moieties at
every positive time. -/
theorem tgProcessTime_lt_mgProdTime {K L V κ α : ℝ}
    (hK : 0 < K) (hL : 0 < L) (hV : 0 < V) (hκ : 0 ≤ κ) (hα : α ∈ Ioo 0 1) :
    tgProcessTime K L V κ α < mgProdTime K L V κ α := by
  let t₁ := tgProcessTime K L V κ α
  let t₂ := mgProdTime K L V κ α
  have ht₁_pos : 0 < t₁ := tgProcessTime_pos hK hL hV hκ hα
  have ht₂_nn : 0 ≤ t₂ := mgProdTime_nonneg K L V κ α
  obtain ⟨hsol, hs0, hq0, hp0, _⟩ := isLipolysisSolution_lipolysisSol hK hL hV hκ le_rfl
  have hq_pos : 0 < lipolysisSolQ K L V κ 0 t₁ :=
    hsol.toSQSubsystem.q_pos hK hL hV hκ hs0 (by linarith) ht₁_pos
  have hqL_pos : 0 < lipolysisSolQ K L V κ 0 t₁ / L := div_pos hq_pos hL
  have hgl := nondim_glycerol_conservation hL hsol hs0 hp0 ht₁_pos.le
  rw [hq0, zero_div, add_zero, tgProcessTime_spec hK hL hV hκ hα] at hgl
  have hp_lt : lipolysisSolP K L V κ 0 t₁ < lipolysisSolP K L V κ 0 t₂ := by
    rw [mgProdTime_spec hK hL hV hκ hα]
    linarith
  exact ((strictMonoOn_lipolysisSolP_zero hK hL hV hκ).lt_iff_lt ht₁_pos.le ht₂_nn).mp hp_lt

/-- For every target fraction `α ∈ (0, 1)`, the time required to produce fraction `α` of the final
FA yield (`f = 2 * α`) is strictly greater than the time required to process fraction `α` of the
initial TG substrate (`s = 1 - α`). -/
theorem tgProcessTime_lt_faProdTime {K L V κ α : ℝ}
    (hK : 0 < K) (hL : 0 < L) (hV : 0 < V) (hκ : 0 ≤ κ) (hα : α ∈ Ioo 0 1) :
    tgProcessTime K L V κ α < faProdTime K L V κ α := by
  let t₁ := tgProcessTime K L V κ α
  let t₂ := faProdTime K L V κ α
  have ht₁_pos : 0 < t₁ := tgProcessTime_pos hK hL hV hκ hα
  have ht₂_nn : 0 ≤ t₂ := faProdTime_nonneg K L V κ α
  obtain ⟨hsol, hs0, hq0, hp0, hf0⟩ := isLipolysisSolution_lipolysisSol hK hL hV hκ le_rfl
  have hq_pos : 0 < lipolysisSolQ K L V κ 0 t₁ :=
    hsol.toSQSubsystem.q_pos hK hL hV hκ hs0 (by linarith) ht₁_pos
  have hqL_pos : 0 < lipolysisSolQ K L V κ 0 t₁ / L := div_pos hq_pos hL
  have hfa := nondim_reduced_fattyAcid_conservation hL hsol hs0 hp0 hf0 ht₁_pos.le
  rw [hq0, zero_div, add_zero, tgProcessTime_spec hK hL hV hκ hα] at hfa
  have hf_lt : lipolysisSolF K L V κ 0 t₁ < lipolysisSolF K L V κ 0 t₂ := by
    rw [faProdTime_spec hK hL hV hκ hα]
    linarith
  exact ((strictMonoOn_lipolysisSolF_zero hK hL hV hκ).lt_iff_lt ht₁_pos.le ht₂_nn).mp hf_lt

/-- Specialization to the 50% milestone (`α = 1 / 2`): both 50% MG production time and 50% FA
production time strictly exceed the 50% TG substrate processing time for all `0 < K`, `0 < L`,
`0 < V`, and `0 ≤ κ`. -/
theorem half_tgProcessTime_lt_mg_and_fa {K L V κ : ℝ}
    (hK : 0 < K) (hL : 0 < L) (hV : 0 < V) (hκ : 0 ≤ κ) :
    tgProcessTime K L V κ (1 / 2) < mgProdTime K L V κ (1 / 2) ∧
    tgProcessTime K L V κ (1 / 2) < faProdTime K L V κ (1 / 2) :=
  have hhalf : (1 / 2 : ℝ) ∈ Ioo 0 1 := ⟨by norm_num, by norm_num⟩
  ⟨tgProcessTime_lt_mgProdTime hK hL hV hκ hhalf,
   tgProcessTime_lt_faProdTime hK hL hV hκ hhalf⟩

/-! ## 4. Exact Closed-Form `κ = 0` TG Hydrolysis Law and `(V, L)`-Independence -/

/-- Without DG transacylation (`κ = 0`), the TG substrate concentration obeys the exact implicit
integrated Michaelis–Menten law `K * log(s(t)) + s(t) = 1 - t` for all `t ≥ 0`. -/
theorem kappa_zero_substrate_implicit {K L V : ℝ} {s q : ℝ → ℝ}
    (hK : 0 < K) (hL : 0 < L) (hV : 0 < V)
    (hsq : IsSQSubsystemSolution K L V 0 s q)
    (hs0 : s 0 = 1) (hq0 : 0 ≤ q 0) {t : ℝ} (ht : 0 ≤ t) :
    K * Real.log (s t) + s t = 1 - t := by
  have hconst := eq_zero_on_Ici_of_hasDerivWithinAt_zero
    (g := fun τ ↦ K * Real.log (s τ) + s τ + τ) (fun τ hτ ↦ by
      have hs_pos : 0 < s τ := hsq.s_pos hK hL hV le_rfl hs0 hq0 hτ
      have hs_d : HasDerivWithinAt s (-m1 K (s τ)) (Ici 0) τ := by
        refine (hsq τ hτ).1.congr_deriv ?_
        ring
      have hlog_d : HasDerivWithinAt (fun u ↦ Real.log (s u))
          ((s τ)⁻¹ * (-m1 K (s τ))) (Ici 0) τ :=
        (Real.hasDerivAt_log hs_pos.ne').comp_hasDerivWithinAt τ hs_d
      refine (((hlog_d.const_mul K).add hs_d).add (hasDerivWithinAt_id τ (Ici 0))).congr_deriv ?_
      rw [m1_def]
      have hs_ne : s τ ≠ 0 := hs_pos.ne'
      have hKs_ne : K + s τ ≠ 0 := (add_pos hK hs_pos).ne'
      field_simp [hs_ne, hKs_ne]
      ring) ht
  rw [hs0, Real.log_one, mul_zero, zero_add, add_zero] at hconst
  linarith

/-- Closed-form formula `tgProcessTime K L V 0 α = α - K * log(1 - α)` for the fractional TG
processing time without DG transacylation (`κ = 0`). -/
theorem tgProcessTime_kappa_zero {K L V α : ℝ}
    (hK : 0 < K) (hL : 0 < L) (hV : 0 < V) (hα : α ∈ Ioo 0 1) :
    tgProcessTime K L V 0 α = α - K * Real.log (1 - α) := by
  obtain ⟨hsol, hs0, hq0, _, _⟩ := isLipolysisSolution_lipolysisSol hK hL hV le_rfl le_rfl
  have himp := kappa_zero_substrate_implicit hK hL hV hsol.toSQSubsystem hs0 (by linarith)
    (tgProcessTime_nonneg K L V 0 α)
  rw [tgProcessTime_spec hK hL hV le_rfl hα] at himp
  linarith

/-- Complete independence of the `κ = 0` TG processing time from both `L > 0` and `V > 0`. -/
theorem tgProcessTime_kappa_zero_indep {K L₁ V₁ L₂ V₂ α : ℝ}
    (hK : 0 < K) (hL₁ : 0 < L₁) (hV₁ : 0 < V₁) (hL₂ : 0 < L₂) (hV₂ : 0 < V₂)
    (hα : α ∈ Ioo 0 1) :
    tgProcessTime K L₁ V₁ 0 α = tgProcessTime K L₂ V₂ 0 α := by
  rw [tgProcessTime_kappa_zero hK hL₁ hV₁ hα, tgProcessTime_kappa_zero hK hL₂ hV₂ hα]

/-- Sharp lower bound `α < tgProcessTime K L V 0 α` for `α ∈ (0, 1)`, reflecting Michaelis–Menten
saturation (`m1 K s < 1`). -/
theorem alpha_lt_tgProcessTime_kappa_zero {K L V α : ℝ}
    (hK : 0 < K) (hL : 0 < L) (hV : 0 < V) (hα : α ∈ Ioo 0 1) :
    α < tgProcessTime K L V 0 α := by
  rw [tgProcessTime_kappa_zero hK hL hV hα]
  have hlog_neg : Real.log (1 - α) < 0 := Real.log_neg (by linarith [hα.2]) (by linarith [hα.1])
  nlinarith

/-! ## 5. Strict Slowdown of TG Processing by DG Transacylation (`κ > 0`) -/

private lemma strictMonoOn_log_linear {K : ℝ} (hK : 0 < K) :
    StrictMonoOn (fun x : ℝ ↦ K * Real.log x + x) (Ioi 0) := by
  refine strictMonoOn_of_deriv_pos (convex_Ioi 0) ?_ fun x hx ↦ ?_
  · intro x (hx : 0 < x)
    exact (((Real.hasDerivAt_log hx.ne').const_mul K).add
      (hasDerivAt_id x)).continuousAt.continuousWithinAt
  · rw [interior_Ioi] at hx
    have hx_pos : 0 < x := hx
    have hd : HasDerivAt (fun u : ℝ ↦ K * Real.log u + u) (K * x⁻¹ + 1) x :=
      ((Real.hasDerivAt_log hx_pos.ne').const_mul K).add (hasDerivAt_id x)
    rw [hd.deriv]
    positivity

/-- Positive DG transacylation (`κ > 0`) strictly elevates the TG substrate concentration at every
positive time `t > 0` relative to the transacylation-free (`κ = 0`) dynamics:
`lipolysisSolS K L V 0 q₀ t < lipolysisSolS K L V κ q₀ t`. -/
theorem lipolysisSolS_kappa_zero_lt_pos {K L V κ q₀ t : ℝ}
    (hK : 0 < K) (hL : 0 < L) (hV : 0 < V) (hκ : 0 < κ) (hq₀ : 0 ≤ q₀) (ht : 0 < t) :
    lipolysisSolS K L V 0 q₀ t < lipolysisSolS K L V κ q₀ t := by
  let s₀ := lipolysisSolS K L V 0 q₀
  let sκ := lipolysisSolS K L V κ q₀
  let qκ := lipolysisSolQ K L V κ q₀
  obtain ⟨hsol₀, hs₀0, hq₀0, _, _⟩ := isLipolysisSolution_lipolysisSol hK hL hV le_rfl hq₀
  obtain ⟨hsolκ, hsκ0, hqκ0, _, _⟩ := isLipolysisSolution_lipolysisSol hK hL hV hκ.le hq₀
  have hsqκ := hsolκ.toSQSubsystem
  let H : ℝ → ℝ := fun τ ↦ K * Real.log (sκ τ) + sκ τ + τ
  have hH_cont : ContinuousOn H (Icc 0 t) := by
    have hsκ_c : ContinuousOn sκ (Icc 0 t) := hsqκ.continuousOn_s.mono Icc_subset_Ici_self
    have hlog_c : ContinuousOn (fun τ ↦ Real.log (sκ τ)) (Icc 0 t) :=
      hsκ_c.log fun τ hτ ↦ (hsqκ.s_pos hK hL hV hκ.le hsκ0 (by linarith) hτ.1).ne'
    exact ((continuousOn_const.mul hlog_c).add hsκ_c).add continuousOn_id
  have hH_mono : StrictMonoOn H (Icc 0 t) := by
    refine strictMonoOn_of_deriv_pos (convex_Icc 0 t) hH_cont fun τ hτ ↦ ?_
    rw [interior_Icc] at hτ
    have hs_pos : 0 < sκ τ := hsqκ.s_pos hK hL hV hκ.le hsκ0 (by linarith) hτ.1.le
    have hq_pos : 0 < qκ τ := hsqκ.q_pos hK hL hV hκ.le hsκ0 (by linarith) hτ.1
    have hs_d := hsqκ.hasDerivAt_s hτ.1
    have hlog_d : HasDerivAt (fun u ↦ Real.log (sκ u))
        ((sκ τ)⁻¹ * (-m1 K (sκ τ) + V * κ * qκ τ ^ 2)) τ :=
      (Real.hasDerivAt_log hs_pos.ne').comp τ hs_d
    have hH_d : HasDerivAt H (((K + sκ τ) / sκ τ) * (V * κ * qκ τ ^ 2)) τ := by
      refine (((hlog_d.const_mul K).add hs_d).add (hasDerivAt_id τ)).congr_deriv ?_
      rw [m1_def]
      have hs_ne : sκ τ ≠ 0 := hs_pos.ne'
      have hKs_ne : K + sκ τ ≠ 0 := (add_pos hK hs_pos).ne'
      field_simp [hs_ne, hKs_ne]
      ring
    rw [hH_d.deriv]
    positivity
  have hH_lt : H 0 < H t := hH_mono ⟨le_rfl, ht.le⟩ ⟨ht.le, le_rfl⟩ ht
  have hH0 : H 0 = 1 := by
    dsimp only [H, sκ]
    rw [hsκ0, Real.log_one, mul_zero, zero_add, add_zero]
  have himp₀ : K * Real.log (s₀ t) + s₀ t = 1 - t :=
    kappa_zero_substrate_implicit hK hL hV hsol₀.toSQSubsystem hs₀0 (by linarith) ht.le
  have hG_lt : K * Real.log (s₀ t) + s₀ t < K * Real.log (sκ t) + sκ t := by
    dsimp only [H] at hH_lt
    linarith
  have hs₀_pos : s₀ t ∈ Ioi 0 := hsol₀.toSQSubsystem.s_pos hK hL hV le_rfl hs₀0 (by linarith) ht.le
  have hsκ_pos : sκ t ∈ Ioi 0 := hsqκ.s_pos hK hL hV hκ.le hsκ0 (by linarith) ht.le
  exact ((strictMonoOn_log_linear hK).lt_iff_lt hs₀_pos hsκ_pos).mp hG_lt

/-- Positive DG transacylation (`κ > 0`) strictly delays fractional TG processing for every target
fraction `α ∈ (0, 1)`: `tgProcessTime K L V 0 α < tgProcessTime K L V κ α`. -/
theorem tgProcessTime_kappa_zero_lt_pos {K L V κ α : ℝ}
    (hK : 0 < K) (hL : 0 < L) (hV : 0 < V) (hκ : 0 < κ) (hα : α ∈ Ioo 0 1) :
    tgProcessTime K L V 0 α < tgProcessTime K L V κ α := by
  let t₀ := tgProcessTime K L V 0 α
  let tκ := tgProcessTime K L V κ α
  have ht₀_pos : 0 < t₀ := tgProcessTime_pos hK hL hV le_rfl hα
  have htκ_nn : 0 ≤ tκ := tgProcessTime_nonneg K L V κ α
  have hs_lt : lipolysisSolS K L V κ 0 tκ < lipolysisSolS K L V κ 0 t₀ := by
    rw [tgProcessTime_spec hK hL hV hκ.le hα, ← tgProcessTime_spec hK hL hV le_rfl hα]
    exact lipolysisSolS_kappa_zero_lt_pos hK hL hV hκ le_rfl ht₀_pos
  exact ((strictAntiOn_lipolysisSolS_zero hK hL hV hκ.le).lt_iff_gt htκ_nn ht₀_pos.le).mp hs_lt

/-- Relative simulation-time change `(tPos - tZero) / tZero` comparing dynamics with DG
transacylation (`tPos`) against transacylation-free reference dynamics (`tZero`). -/
def relTimeChange (tPos tZero : ℝ) : ℝ := (tPos - tZero) / tZero

/-- Defining equality for `relTimeChange`. -/
theorem relTimeChange_def (tPos tZero : ℝ) :
    relTimeChange tPos tZero = (tPos - tZero) / tZero := rfl

@[simp, grind =]
theorem relTimeChange_self (t : ℝ) : relTimeChange t t = 0 := by
  rw [relTimeChange_def, sub_self, zero_div]

/-- For a positive reference time `0 < tZero`, `0 < relTimeChange tPos tZero` holds if and only if
`tZero < tPos` (net slowdown). -/
theorem relTimeChange_pos_iff {tPos tZero : ℝ} (htZero : 0 < tZero) :
    0 < relTimeChange tPos tZero ↔ tZero < tPos := by
  rw [relTimeChange_def, div_pos_iff_of_pos_right htZero, sub_pos]

/-- For a positive reference time `0 < tZero`, `relTimeChange tPos tZero < 0` holds if and only if
`tPos < tZero` (net acceleration). -/
theorem relTimeChange_neg_iff {tPos tZero : ℝ} (htZero : 0 < tZero) :
    relTimeChange tPos tZero < 0 ↔ tPos < tZero := by
  rw [relTimeChange_def, div_neg_iff]
  exact ⟨fun h ↦ h.elim (fun h1 ↦ by linarith [h1.2]) (fun h2 ↦ sub_neg.mp h2.1),
    fun h ↦ Or.inr ⟨sub_neg.mpr h, htZero⟩⟩

/-- Strict positivity of the relative TG processing time change
`0 < relTimeChange (tgProcessTime K L V κ α) (tgProcessTime K L V 0 α)` for all `0 < K`, `0 < L`,
`0 < V`, `0 < κ`, and `α ∈ (0, 1)`. -/
theorem relTimeChange_tgProcessTime_pos {K L V κ α : ℝ}
    (hK : 0 < K) (hL : 0 < L) (hV : 0 < V) (hκ : 0 < κ) (hα : α ∈ Ioo 0 1) :
    0 < relTimeChange (tgProcessTime K L V κ α) (tgProcessTime K L V 0 α) :=
  (relTimeChange_pos_iff (tgProcessTime_pos hK hL hV le_rfl hα)).mpr
    (tgProcessTime_kappa_zero_lt_pos hK hL hV hκ hα)

/-! ## 6. Relative DG Transacylation Share, MG Yield Ratio, and Asymptotic Regimes -/

/-- Relative share `2 * κ * q ^ 2 / dgLoss κ q` of DG transacylation within total DG processing
`dgLoss κ q = m2(q) + 2 * κ * q ^ 2`. -/
def dgTransacylationShare (κ q : ℝ) : ℝ := 2 * κ * q ^ 2 / dgLoss κ q

/-- Defining equality for `dgTransacylationShare`. -/
theorem dgTransacylationShare_def (κ q : ℝ) :
    dgTransacylationShare κ q = 2 * κ * q ^ 2 / dgLoss κ q := rfl

/-- Relative share `m2(q) / dgLoss κ q` of DG hydrolysis within total DG processing. -/
def dgHydrolysisShare (κ q : ℝ) : ℝ := m2 q / dgLoss κ q

/-- Defining equality for `dgHydrolysisShare`. -/
theorem dgHydrolysisShare_def (κ q : ℝ) :
    dgHydrolysisShare κ q = m2 q / dgLoss κ q := rfl

@[simp, grind =]
theorem dgTransacylationShare_zero_kappa (q : ℝ) : dgTransacylationShare 0 q = 0 := by
  rw [dgTransacylationShare_def, mul_zero, zero_mul, zero_div]

@[simp, grind =]
theorem dgTransacylationShare_zero_q (κ : ℝ) : dgTransacylationShare κ 0 = 0 := by
  rw [dgTransacylationShare_def, sq, mul_zero, mul_zero, zero_div]

/-- Partition of unity for DG processing rates: for `0 ≤ κ` and `0 < q`, the DG hydrolysis share
and DG transacylation share sum to `1`. -/
theorem dgHydrolysisShare_add_dgTransacylationShare {κ q : ℝ} (hκ : 0 ≤ κ) (hq : 0 < q) :
    dgHydrolysisShare κ q + dgTransacylationShare κ q = 1 := by
  have hdg : dgLoss κ q ≠ 0 := (dgLoss_pos hκ hq).ne'
  rw [dgHydrolysisShare_def, dgTransacylationShare_def, ← add_div, ← dgLoss_def, div_self hdg]

/-- Stoichiometric MG-per-DG yield identity: because DG hydrolysis produces `1` MG per DG consumed
whereas DG transacylation produces `1 / 2` MG per DG consumed (`2 DG → TG + MG`), the ratio of MG
formation rate `V * (m2 q + κ * q ^ 2)` to total DG consumption rate `V * dgLoss κ q` equals
`1 - dgTransacylationShare κ q / 2`. -/
theorem mgYield_div_dgLoss_eq {V κ q : ℝ} (hV : 0 < V) (hκ : 0 ≤ κ) (hq : 0 < q) :
    (V * (m2 q + κ * q ^ 2)) / (V * dgLoss κ q) = 1 - dgTransacylationShare κ q / 2 := by
  have hdg : dgLoss κ q ≠ 0 := (dgLoss_pos hκ hq).ne'
  rw [mul_div_mul_left _ _ hV.ne', dgTransacylationShare_def]
  have hnum : m2 q + κ * q ^ 2 = dgLoss κ q - (2 * κ * q ^ 2) / 2 := by
    rw [dgLoss_def]; ring
  rw [hnum, sub_div, div_self hdg, div_right_comm]

/-- For `0 ≤ κ` and `0 < q`, `dgTransacylationShare κ q` lies in `[0, 1)`. -/
theorem dgTransacylationShare_mem_Ico {κ q : ℝ} (hκ : 0 ≤ κ) (hq : 0 < q) :
    dgTransacylationShare κ q ∈ Ico 0 1 := by
  have hdg : 0 < dgLoss κ q := dgLoss_pos hκ hq
  have hm2 : 0 < m2 q := m2_pos hq
  rw [dgTransacylationShare_def]
  refine ⟨div_nonneg (by positivity) hdg.le, (div_lt_one hdg).mpr ?_⟩
  rw [dgLoss_def]
  linarith

/-- For `0 < κ` and `0 < q`, `dgTransacylationShare κ q` lies strictly in `(0, 1)`. -/
theorem dgTransacylationShare_mem_Ioo {κ q : ℝ} (hκ : 0 < κ) (hq : 0 < q) :
    dgTransacylationShare κ q ∈ Ioo 0 1 :=
  ⟨by rw [dgTransacylationShare_def]; exact div_pos (by positivity) (dgLoss_pos hκ.le hq),
   (dgTransacylationShare_mem_Ico hκ.le hq).2⟩

private lemma dgTransacylationShare_eq_one_sub_inv {κ q : ℝ} (hκ : 0 ≤ κ) (hq : 0 < q) :
    dgTransacylationShare κ q = 1 - (1 + 2 * κ * q * (1 + q))⁻¹ := by
  have hdg_pos : 0 < dgLoss κ q := dgLoss_pos hκ hq
  rw [dgTransacylationShare_def, dgLoss_def, m2_def]
  rw [dgLoss_def, m2_def] at hdg_pos
  have hdg : q / (1 + q) + 2 * κ * q ^ 2 ≠ 0 := hdg_pos.ne'
  have h1q : 1 + q ≠ 0 := by linarith
  have hden : 1 + 2 * κ * q * (1 + q) ≠ 0 := by positivity
  field_simp [hdg, h1q, hden]
  ring

/-- Strict monotonicity of `κ ↦ dgTransacylationShare κ q` on `[0, ∞)` for any fixed `0 < q`. -/
theorem strictMonoOn_dgTransacylationShare_kappa {q : ℝ} (hq : 0 < q) :
    StrictMonoOn (fun κ ↦ dgTransacylationShare κ q) (Ici 0) := by
  intro κ₁ (hκ₁ : 0 ≤ κ₁) κ₂ (hκ₂ : 0 ≤ κ₂) hlt
  dsimp only
  rw [dgTransacylationShare_eq_one_sub_inv hκ₁ hq, dgTransacylationShare_eq_one_sub_inv hκ₂ hq]
  have h1 : 0 < 1 + 2 * κ₁ * q * (1 + q) := by positivity
  have h2 : 1 + 2 * κ₁ * q * (1 + q) < 1 + 2 * κ₂ * q * (1 + q) := by
    have hq1 : 0 < 2 * q * (1 + q) := by positivity
    nlinarith
  linarith [inv_strictAnti₀ h1 h2]

/-- Strict monotonicity of `q ↦ dgTransacylationShare κ q` on `(0, ∞)` for any fixed `0 < κ`. -/
theorem strictMonoOn_dgTransacylationShare_q {κ : ℝ} (hκ : 0 < κ) :
    StrictMonoOn (dgTransacylationShare κ) (Ioi 0) := by
  intro q₁ (hq₁ : 0 < q₁) q₂ (hq₂ : 0 < q₂) hlt
  rw [dgTransacylationShare_eq_one_sub_inv hκ.le hq₁,
    dgTransacylationShare_eq_one_sub_inv hκ.le hq₂]
  have h1 : 0 < 1 + 2 * κ * q₁ * (1 + q₁) := by positivity
  have hq_prod : q₁ * (1 + q₁) < q₂ * (1 + q₂) := by nlinarith
  have h2 : 1 + 2 * κ * q₁ * (1 + q₁) < 1 + 2 * κ * q₂ * (1 + q₂) := by nlinarith
  linarith [inv_strictAnti₀ h1 h2]

/-- As `κ → ∞` at fixed `q > 0`, DG transacylation completely dominates DG processing:
`dgTransacylationShare κ q → 1`. -/
theorem tendsto_dgTransacylationShare_kappa_atTop {q : ℝ} (hq : 0 < q) :
    Tendsto (fun κ ↦ dgTransacylationShare κ q) atTop (𝓝 1) := by
  have hev : (fun κ : ℝ ↦ 1 - (1 + (2 * q * (1 + q)) * κ)⁻¹) =ᶠ[atTop]
      fun κ ↦ dgTransacylationShare κ q := by
    filter_upwards [eventually_ge_atTop (0 : ℝ)] with κ hκ
    rw [dgTransacylationShare_eq_one_sub_inv hκ hq]
    ring
  have hlin : Tendsto (fun κ : ℝ ↦ 1 + (2 * q * (1 + q)) * κ) atTop atTop :=
    tendsto_atTop_add_const_left atTop 1 (Tendsto.const_mul_atTop (by positivity) tendsto_id)
  have hlim : Tendsto (fun κ : ℝ ↦ 1 - (1 + (2 * q * (1 + q)) * κ)⁻¹) atTop (𝓝 (1 - 0)) :=
    tendsto_const_nhds.sub (tendsto_inv_atTop_zero.comp hlin)
  rw [sub_zero] at hlim
  exact hlim.congr' hev

/-- As `q → ∞` at fixed `κ > 0`, quadratic DG transacylation dominates saturating DG hydrolysis:
`dgTransacylationShare κ q → 1`. -/
theorem tendsto_dgTransacylationShare_q_atTop {κ : ℝ} (hκ : 0 < κ) :
    Tendsto (dgTransacylationShare κ) atTop (𝓝 1) := by
  have hev : (fun q : ℝ ↦ 1 - (1 + 2 * κ * q * (1 + q))⁻¹) =ᶠ[atTop]
      dgTransacylationShare κ := by
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with q hq
    exact (dgTransacylationShare_eq_one_sub_inv hκ.le hq).symm
  have hlin : Tendsto (fun q : ℝ ↦ 1 + (2 * κ) * q) atTop atTop :=
    tendsto_atTop_add_const_left atTop 1 (Tendsto.const_mul_atTop (by positivity) tendsto_id)
  have hquad : Tendsto (fun q : ℝ ↦ 1 + 2 * κ * q * (1 + q)) atTop atTop := by
    refine tendsto_atTop_mono' atTop ?_ hlin
    filter_upwards [eventually_ge_atTop (0 : ℝ)] with q hq
    have hq2 : 0 ≤ 2 * κ * q ^ 2 := by positivity
    linarith
  have hlim : Tendsto (fun q : ℝ ↦ 1 - (1 + 2 * κ * q * (1 + q))⁻¹) atTop (𝓝 (1 - 0)) :=
    tendsto_const_nhds.sub (tendsto_inv_atTop_zero.comp hquad)
  rw [sub_zero] at hlim
  exact hlim.congr' hev

/-- In the low-DG regime `q → 0⁺` for any `0 ≤ κ`, linear Michaelis–Menten DG hydrolysis dominates
quadratic DG transacylation: `dgTransacylationShare κ q → 0`. -/
theorem tendsto_dgTransacylationShare_nhdsGT_zero {κ : ℝ} (hκ : 0 ≤ κ) :
    Tendsto (dgTransacylationShare κ) (𝓝[>] 0) (𝓝 0) := by
  have hev : (fun q : ℝ ↦ 1 - (1 + 2 * κ * q * (1 + q))⁻¹) =ᶠ[𝓝[>] (0 : ℝ)]
      dgTransacylationShare κ := by
    filter_upwards [self_mem_nhdsWithin] with q (hq : 0 < q)
    exact (dgTransacylationShare_eq_one_sub_inv hκ hq).symm
  have hcont : ContinuousAt (fun q : ℝ ↦ 1 - (1 + 2 * κ * q * (1 + q))⁻¹) 0 := by
    have hpoly : ContinuousAt (fun q : ℝ ↦ 1 + 2 * κ * q * (1 + q)) 0 := by fun_prop
    exact continuousAt_const.sub (hpoly.inv₀ (by norm_num))
  have hlim : Tendsto (fun q : ℝ ↦ 1 - (1 + 2 * κ * q * (1 + q))⁻¹) (𝓝[>] 0) (𝓝 0) := by
    have h0 : Tendsto (fun q : ℝ ↦ 1 - (1 + 2 * κ * q * (1 + q))⁻¹) (𝓝[>] (0 : ℝ))
        (𝓝 (1 - (1 + 2 * κ * 0 * (1 + 0))⁻¹)) :=
      hcont.tendsto.mono_left nhdsWithin_le_nhds
    norm_num at h0
    exact h0
  exact hlim.congr' hev

/-- Along every lipolysis trajectory (`0 < K`, `0 < L`, `0 < V`, `0 ≤ κ`, `s 0 = 1`, `0 ≤ q 0`),
the instantaneous DG transacylation share `dgTransacylationShare κ (q t)` decays to `0` as
`t → ∞`. -/
theorem tendsto_dgTransacylationShare_along_sol {K L V κ : ℝ} {s q p f : ℝ → ℝ}
    (hK : 0 < K) (hL : 0 < L) (hV : 0 < V) (hκ : 0 ≤ κ)
    (hsol : IsLipolysisSolution K L V κ s q p f)
    (hs0 : s 0 = 1) (hq0 : 0 ≤ q 0) (hp0 : p 0 = 0) (hf0 : f 0 = 0) :
    Tendsto (fun t ↦ dgTransacylationShare κ (q t)) atTop (𝓝 0) := by
  have hq_lim := (hsol.tendsto_equilibrium hK hL hV hκ hs0 hq0 hp0 hf0).2.1
  have hq_nhdsGT : Tendsto q atTop (𝓝[>] 0) :=
    tendsto_nhdsWithin_iff.mpr ⟨hq_lim, eventually_atTop.mpr ⟨1, fun t ht ↦
      hsol.toSQSubsystem.q_pos hK hL hV hκ hs0 hq0 (lt_of_lt_of_le zero_lt_one ht)⟩⟩
  exact (tendsto_dgTransacylationShare_nhdsGT_zero hκ).comp hq_nhdsGT

end Papers.arxiv_2209_06667
end
