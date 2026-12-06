module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zulkarnain, H. Susanto, C. G. Antonopoulos,
   "Energy-recurrence Breakdown and Chaos in Disordered Fermi-Pasta-Ulam-Tsingou Lattices",
   arXiv:2212.05644, https://arxiv.org/abs/2212.05644v1, DOI:
   https://doi.org/10.1016/j.chaos.2022.112850. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Analysis.ODE.AutonomousFlow
public import PaperLib.Analysis.ODE.CompactExit
public import Papers.arxiv_2212_05644.EnvelopeInvariants

import PaperLib.Analysis.ODE.RiccatiBlowUp
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.ODE.ExistUnique
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Tactic.FieldSimp

/-!
# Scalar Envelope ODE, Boundedness Threshold, Global Continuation, and Finite-Time Blow-Up

Local existence, the scalar ODE for `‖q₂‖²`, the boundedness threshold
`1 + 16 * Atilde * Btilde * r₁ ^ 2 ≥ 0`, blow-up lifespan upper bound, global continuation, and
finite-time norm blow-up for Eqs. (16a)–(16b) in `arXiv:2212.05644v1` (Secs. 4.1–4.2).

## Main declarations

* `Papers.arxiv_2212_05644.exists_isEnvelopeSolOn_local`, `envelopeQuadPoly`,
  `mode2_norm_sq_deriv_sq_eq`, `mode2_norm_sq_le_of_nonneg_disc`, `lifespan_le_of_blowup`:
  local existence, scalar `‖q₂‖²` ODE, boundedness threshold, and blow-up lifespan bound.
* `blowup_regime_witness`, `bounded_negative_B_regime_witness`,
  `twoModeCoeffs_connection_witness`: regime and coefficient connection witnesses.
* `contDiff_envelopeRHS`, `locallyLipschitzOn_envelopeRHS`,
  `existsUnique_globalForward_envelopeSol_of_B_zero`,
  `existsUnique_globalForward_envelopeSol_of_mul_pos`,
  `existsUnique_globalForward_envelopeSol_of_nonneg_disc`,
  `exists_maximal_envelopeSol_blowup`: global forward continuation and maximal finite-time blow-up.

## Source correspondence

`fput_csf_arXiv.tex` Secs. 4.1–4.2 (`lines 364–405`,
Eqs. (16a)–(16b)): scalar `‖q₂‖²` ODE, threshold `1 + 16 A B r₁²`, global continuation, and
finite-time blow-up.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2212_05644

open Filter Metric Set
open scoped Topology

/-! ### 1. Regularity, Local Existence, Scalar ODE for `‖q₂‖²`, and Blow-Up Lifespan -/

/-- The complex envelope ODE right-hand side `p ↦ envelopeRHS e p.1 p.2` is `C¹` on `ℂ × ℂ`. -/
theorem contDiff_envelopeRHS (e : EnvelopeCoeffs) :
    ContDiff ℝ 1 (fun p : ℂ × ℂ ↦ envelopeRHS e p.1 p.2) := by
  simpa only [envelopeRHS_apply e, Function.comp_def, Complex.conjCLE_apply, Complex.star_def] using
    (contDiff_const.mul (contDiff_fst.add ((contDiff_const.mul
      (Complex.conjCLE.contDiff.comp contDiff_fst)).mul contDiff_snd))).prodMk
    (contDiff_const.mul (contDiff_snd.add (contDiff_const.mul (contDiff_fst.pow 2))))

/-- The complex envelope ODE right-hand side is locally Lipschitz on `Set.univ`. -/
theorem locallyLipschitzOn_envelopeRHS (e : EnvelopeCoeffs) :
    LocallyLipschitzOn univ (fun p : ℂ × ℂ ↦ envelopeRHS e p.1 p.2) := fun p _ ↦
  let ⟨K, U, hU, hK⟩ := (contDiff_envelopeRHS e).contDiffAt (x := p) |>.exists_lipschitzOnWith
  ⟨K, U, nhdsWithin_le_nhds hU, hK⟩

/-- Unconditional local existence for the envelope ODE: for any `e : EnvelopeCoeffs` and any
initial condition `(q₁₀, q₂₀) : ℂ × ℂ`, there exist `T > 0` and `(q₁, q₂)` solving
`IsEnvelopeSolOn e q₁ q₂ T` with `q₁ 0 = q₁₀` and `q₂ 0 = q₂₀`. -/
theorem exists_isEnvelopeSolOn_local (e : EnvelopeCoeffs) (q₁₀ q₂₀ : ℂ) :
    ∃ q₁ q₂ : ℝ → ℂ, ∃ T : ℝ, 0 < T ∧
      IsEnvelopeSolOn e q₁ q₂ T ∧ q₁ 0 = q₁₀ ∧ q₂ 0 = q₂₀ := by
  obtain ⟨α, hα0, T, hT_pos, hα_deriv⟩ := ((contDiff_envelopeRHS e).contDiffAt
    (x := (q₁₀, q₂₀))).exists_forall_mem_closedBall_exists_eq_forall_mem_Ioo_hasDerivAt₀ 0
  have hdiff : ∀ t ∈ Ico 0 T, HasDerivAt α (envelopeRHS e (α t).1 (α t).2) t := fun t ht ↦
    hα_deriv t ⟨by linarith [hT_pos, ht.1], by linarith [ht.2]⟩
  refine ⟨fun t ↦ (α t).1, fun t ↦ (α t).2, T, hT_pos,
    (isEnvelopeSolOn_iff e _ _ T).mpr ⟨fun t ht ↦
      ((ContinuousLinearMap.fst ℝ ℂ ℂ).hasFDerivAt.comp_hasDerivAt t
        (hdiff t ht)).continuousAt.continuousWithinAt,
      fun t ht ↦ ((ContinuousLinearMap.snd ℝ ℂ ℂ).hasFDerivAt.comp_hasDerivAt t
        (hdiff t ht)).continuousAt.continuousWithinAt, fun t ht ↦
        let hdt := hdiff t (Ioo_subset_Ico_self ht)
        ⟨(ContinuousLinearMap.fst ℝ ℂ ℂ).hasFDerivAt.comp_hasDerivAt t hdt,
         (ContinuousLinearMap.snd ℝ ℂ ℂ).hasFDerivAt.comp_hasDerivAt t hdt⟩⟩,
    congrArg Prod.fst hα0, congrArg Prod.snd hα0⟩

/-- Quadratic factor `4 * Atilde^2 * y^2 - (8 * Atilde * Btilde * r₁^2 + 1) * y + 4 * Btilde^2 *
r₁^4` governing `(u')^2 = u * envelopeQuadPoly e r₁ u` for `u = ‖q₂‖^2`. -/
def envelopeQuadPoly (e : EnvelopeCoeffs) (r₁ y : ℝ) : ℝ :=
  4 * e.Atilde ^ 2 * y ^ 2 - (8 * e.Atilde * e.Btilde * r₁ ^ 2 + 1) * y + 4 * e.Btilde ^ 2 * r₁ ^ 4

/-- Definitional formula for `envelopeQuadPoly`. -/
theorem envelopeQuadPoly_def (e : EnvelopeCoeffs) (r₁ : ℝ) :
    envelopeQuadPoly e r₁ = fun y ↦ 4 * e.Atilde ^ 2 * y ^ 2 -
      (8 * e.Atilde * e.Btilde * r₁ ^ 2 + 1) * y + 4 * e.Btilde ^ 2 * r₁ ^ 4 := by rfl

/-- Pointwise evaluation formula for `envelopeQuadPoly`. -/
@[simp, grind =] theorem envelopeQuadPoly_apply (e : EnvelopeCoeffs) (r₁ y : ℝ) :
    envelopeQuadPoly e r₁ y = 4 * e.Atilde ^ 2 * y ^ 2 -
      (8 * e.Atilde * e.Btilde * r₁ ^ 2 + 1) * y + 4 * e.Btilde ^ 2 * r₁ ^ 4 := by rfl

private lemma inv_relations_of_zero_mode2 {e : EnvelopeCoeffs} {q₁ q₂ : ℝ → ℂ} {T r₁ : ℝ}
    (hsol : IsEnvelopeSolOn e q₁ q₂ T) (hq₂ : q₂ 0 = 0) (hq₁ : ‖q₁ 0‖ = r₁)
    {t : ℝ} (ht : t ∈ Ico 0 T) :
    2 * e.Btilde * (star (q₁ t) ^ 2 * q₂ t).re = ‖q₂ t‖ ^ 2 ∧
      e.Btilde * ‖q₁ t‖ ^ 2 = e.Btilde * r₁ ^ 2 - e.Atilde * ‖q₂ t‖ ^ 2 := by
  have hI1 := invI1_eq_on hsol t ht; have hI3 := invI3_eq_on hsol t ht
  simp only [invI1_apply, invI3_apply, hq₂, hq₁, norm_zero, mul_zero, Complex.zero_re, add_zero,
    ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow] at hI1 hI3
  exact ⟨by linarith, by linarith⟩

private lemma deriv_sq_mode2_eq_poly {e : EnvelopeCoeffs} {q₁ q₂ : ℝ → ℂ} {T r₁ : ℝ}
    (hsol : IsEnvelopeSolOn e q₁ q₂ T) (hq₂ : q₂ 0 = 0) (hq₁ : ‖q₁ 0‖ = r₁)
    {t : ℝ} (ht : t ∈ Ico 0 T) :
    (-2 * e.Btilde * (star (q₁ t) ^ 2 * q₂ t).im) ^ 2 =
      ‖q₂ t‖ ^ 2 * envelopeQuadPoly e r₁ (‖q₂ t‖ ^ 2) := by
  obtain ⟨hWr, hBq1⟩ := inv_relations_of_zero_mode2 hsol hq₂ hq₁ ht
  let W := star (q₁ t) ^ 2 * q₂ t
  have hW_norm_sq : W.re ^ 2 + W.im ^ 2 = (‖q₁ t‖ ^ 2) ^ 2 * ‖q₂ t‖ ^ 2 := by
    have hnorm : ‖W‖ ^ 2 = W.re ^ 2 + W.im ^ 2 := by
      rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, sq, sq]
    rw [show ‖W‖ = ‖q₁ t‖ ^ 2 * ‖q₂ t‖ by simp [W, norm_pow]] at hnorm
    linarith [show (‖q₁ t‖ ^ 2 * ‖q₂ t‖) ^ 2 = (‖q₁ t‖ ^ 2) ^ 2 * ‖q₂ t‖ ^ 2 by ring]
  have h1 : (-2 * e.Btilde * W.im) ^ 2 =
      4 * (e.Btilde * ‖q₁ t‖ ^ 2) ^ 2 * ‖q₂ t‖ ^ 2 - (2 * e.Btilde * W.re) ^ 2 := by
    linear_combination 4 * e.Btilde ^ 2 * hW_norm_sq
  rw [h1, hWr, hBq1]; simp only [envelopeQuadPoly_apply]; ring

/-- Exact autonomous scalar ODE `(u')^2 = u * (4 * Atilde^2 * u^2 - (8 * Atilde * Btilde * r₁^2
+ 1) * u + 4 * Btilde^2 * r₁^4)` satisfied by `u(t) = ‖q₂ t‖^2` whenever `q₂ 0 = 0` and
`‖q₁ 0‖ = r₁`. -/
theorem mode2_norm_sq_deriv_sq_eq {e : EnvelopeCoeffs} {q₁ q₂ : ℝ → ℂ} {T r₁ : ℝ}
    (hsol : IsEnvelopeSolOn e q₁ q₂ T) (hq₂ : q₂ 0 = 0) (hq₁ : ‖q₁ 0‖ = r₁) :
    ∀ t ∈ Ioo 0 T,
      HasDerivAt (fun s ↦ ‖q₂ s‖ ^ 2) (-2 * e.Btilde * (star (q₁ t) ^ 2 * q₂ t).im) t ∧
        (deriv (fun s ↦ ‖q₂ s‖ ^ 2) t) ^ 2 = ‖q₂ t‖ ^ 2 * (4 * e.Atilde ^ 2 * (‖q₂ t‖ ^ 2) ^ 2 -
          (8 * e.Atilde * e.Btilde * r₁ ^ 2 + 1) * ‖q₂ t‖ ^ 2 + 4 * e.Btilde ^ 2 * r₁ ^ 4) := by
  intro t ht
  have hd := hasDerivAt_norm_sq_mode2 (((isEnvelopeSolOn_iff e q₁ q₂ T).mp hsol).2.2 t ht).2
  refine ⟨hd, ?_⟩
  rw [hd.deriv]; simpa [envelopeQuadPoly_apply] using deriv_sq_mode2_eq_poly hsol hq₂ hq₁
    (Ioo_subset_Ico_self ht)

private lemma envelopeQuadPoly_root_factor {e : EnvelopeCoeffs} {r₁ : ℝ} (hA : 0 < e.Atilde)
    (hdisc : 0 ≤ 1 + 16 * e.Atilde * e.Btilde * r₁ ^ 2) (y : ℝ) :
    let d := Real.sqrt (1 + 16 * e.Atilde * e.Btilde * r₁ ^ 2)
    let uMinus := ((8 * e.Atilde * e.Btilde * r₁ ^ 2 + 1) - d) / (8 * e.Atilde ^ 2)
    let uPlus := ((8 * e.Atilde * e.Btilde * r₁ ^ 2 + 1) + d) / (8 * e.Atilde ^ 2)
    envelopeQuadPoly e r₁ y = 4 * e.Atilde ^ 2 * (y - uMinus) * (y - uPlus) := by
  intro d uMinus uPlus
  have hd2 : d ^ 2 = 1 + 16 * e.Atilde * e.Btilde * r₁ ^ 2 := Real.sq_sqrt hdisc
  have hA0 : e.Atilde ≠ 0 := hA.ne'
  let b := 8 * e.Atilde * e.Btilde * r₁ ^ 2 + 1
  have hu : 4 * e.Atilde ^ 2 * (y - uMinus) * (y - uPlus) =
      4 * e.Atilde ^ 2 * y ^ 2 - b * y + (b ^ 2 - d ^ 2) / (16 * e.Atilde ^ 2) := by
    dsimp only [uMinus, uPlus, b]; field_simp [hA0]; ring
  rw [hu, hd2, show (b ^ 2 - (1 + 16 * e.Atilde * e.Btilde * r₁ ^ 2)) / (16 * e.Atilde ^ 2) =
    4 * e.Btilde ^ 2 * r₁ ^ 4 by dsimp only [b]; field_simp [hA0]; ring]
  simp only [envelopeQuadPoly_apply, b]

private lemma first_ge_on_Ioc {f : ℝ → ℝ} {a t c : ℝ} (hat : a ≤ t)
    (hf : ContinuousOn f (Icc a t)) (hfa : f a < c) (hft : c ≤ f t) :
    ∃ s₀ ∈ Ioc a t, f s₀ = c ∧ ∀ x ∈ Ico a s₀, f x < c := by
  let S : Set ℝ := Icc a t ∩ f ⁻¹' Ici c
  have hS_bdd : BddBelow S := ⟨a, fun _ hs ↦ hs.1.1⟩
  have hs0_mem : sInf S ∈ S := (hf.preimage_isClosed_of_isClosed isClosed_Icc
    isClosed_Ici).csInf_mem ⟨t, right_mem_Icc.mpr hat, hft⟩ hS_bdd
  have ha_lt : a < sInf S := lt_of_le_of_ne hs0_mem.1.1 fun h ↦ by
    have hmem := hs0_mem.2; simp only [mem_preimage, mem_Ici, ← h] at hmem; linarith
  have hlt : ∀ x ∈ Ico a (sInf S), f x < c := fun x hx ↦ by
    by_contra hge; push Not at hge
    exact (csInf_le hS_bdd ⟨⟨hx.1, hx.2.le.trans hs0_mem.1.2⟩, hge⟩).not_gt hx.2
  have hs0_le : f (sInf S) ≤ c := by
    refine le_of_tendsto ((hf _ hs0_mem.1).tendsto.mono_left (nhdsWithin_le_of_mem
      (mem_of_superset (Ioo_mem_nhdsLT ha_lt) fun x hx ↦ ⟨hx.1.le, hx.2.le.trans hs0_mem.1.2⟩)))
      ?_
    filter_upwards [Ioo_mem_nhdsLT ha_lt] with x hx; exact (hlt x ⟨hx.1.le, hx.2⟩).le
  exact ⟨sInf S, ⟨ha_lt, hs0_mem.1.2⟩, le_antisymm hs0_le hs0_mem.2, hlt⟩

private lemma mode2_ivt_contradiction {e : EnvelopeCoeffs} {q₁ q₂ : ℝ → ℂ} {T r₁ m : ℝ}
    (hsol : IsEnvelopeSolOn e q₁ q₂ T) (hq₂ : q₂ 0 = 0) (hq₁ : ‖q₁ 0‖ = r₁)
    {t : ℝ} (ht : t ∈ Ico 0 T) (hm_pos : 0 < m) (hm_le : m ≤ ‖q₂ t‖ ^ 2)
    (hpoly : envelopeQuadPoly e r₁ m < 0) : False := by
  have hsol' := (isEnvelopeSolOn_iff e q₁ q₂ T).mp hsol
  have huCont : ContinuousOn (fun s ↦ ‖q₂ s‖ ^ 2) (Ico 0 T) := hsol'.2.1.norm.pow 2
  have hu0 : ‖q₂ 0‖ ^ 2 = 0 := by simp [hq₂]
  obtain ⟨s, hsIcc, hsu⟩ := (intermediate_value_Icc (f := fun s ↦ ‖q₂ s‖ ^ 2) ht.1
    (huCont.mono (Icc_subset_Ico_right ht.2))) ⟨by linarith, hm_le⟩
  dsimp only at hsu
  have hs0 : s ≠ 0 := fun h0 ↦ by rw [h0, hu0] at hsu; linarith
  have hode := (mode2_norm_sq_deriv_sq_eq hsol hq₂ hq₁ s
    ⟨lt_of_le_of_ne hsIcc.1 hs0.symm, hsIcc.2.trans_lt ht.2⟩).2
  change (deriv (fun x ↦ ‖q₂ x‖ ^ 2) s) ^ 2 =
    ‖q₂ s‖ ^ 2 * envelopeQuadPoly e r₁ (‖q₂ s‖ ^ 2) at hode
  rw [hsu] at hode
  linarith [sq_nonneg (deriv (fun x ↦ ‖q₂ x‖ ^ 2) s), mul_neg_of_pos_of_neg hm_pos hpoly]

private lemma mode2_norm_sq_eq_zero_of_zero_r1 {e : EnvelopeCoeffs} {q₁ q₂ : ℝ → ℂ} {T : ℝ}
    (hsol : IsEnvelopeSolOn e q₁ q₂ T) (hA : 0 < e.Atilde) (hq₂ : q₂ 0 = 0)
    (hq₁ : ‖q₁ 0‖ = 0) {t : ℝ} (ht : t ∈ Ico 0 T) : ‖q₂ t‖ ^ 2 ≤ 0 := by
  by_contra hnot; push Not at hnot
  have hlt_root : ‖q₂ t‖ ^ 2 < 1 / (4 * e.Atilde ^ 2) := by
    by_contra hge; push Not at hge
    have h18 : (1 / (8 * e.Atilde ^ 2) : ℝ) ≤ 1 / (4 * e.Atilde ^ 2) := by
      rw [div_le_div_iff₀ (by positivity) (by positivity)]; nlinarith [sq_pos_of_pos hA]
    refine mode2_ivt_contradiction hsol hq₂ hq₁ ht (by positivity) (h18.trans hge) ?_
    simp only [envelopeQuadPoly_apply, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
      mul_zero, zero_add, one_mul, add_zero]
    rw [show 4 * e.Atilde ^ 2 * (1 / (8 * e.Atilde ^ 2)) ^ 2 - 1 / (8 * e.Atilde ^ 2) =
      -(1 / (16 * e.Atilde ^ 2)) by field_simp [hA.ne']; ring]
    norm_num; positivity
  have ht_ne0 : t ≠ 0 := fun h0 ↦ by simp [h0, hq₂] at hnot
  have hode := (mode2_norm_sq_deriv_sq_eq hsol hq₂ hq₁ t
    ⟨lt_of_le_of_ne ht.1 ht_ne0.symm, ht.2⟩).2
  have h1 : 4 * e.Atilde ^ 2 * ‖q₂ t‖ ^ 2 < 1 := by
    rw [← mul_inv_cancel₀ (show 4 * e.Atilde ^ 2 ≠ 0 by positivity)]
    exact mul_lt_mul_of_pos_left (by simpa [one_div] using hlt_root) (by positivity)
  have hneg : ‖q₂ t‖ ^ 2 * (4 * e.Atilde ^ 2 * (‖q₂ t‖ ^ 2) ^ 2 - (8 * e.Atilde * e.Btilde *
      0 ^ 2 + 1) * ‖q₂ t‖ ^ 2 + 4 * e.Btilde ^ 2 * 0 ^ 4) < 0 := by
    simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero, zero_add,
      one_mul, add_zero]; exact mul_neg_of_pos_of_neg hnot (by nlinarith)
  linarith [hode, hneg, sq_nonneg (deriv (fun s ↦ ‖q₂ s‖ ^ 2) t)]

private lemma mode2_norm_sq_le_of_zero_disc {e : EnvelopeCoeffs} {q₁ q₂ : ℝ → ℂ} {T r₁ : ℝ}
    (hsol : IsEnvelopeSolOn e q₁ q₂ T) (hA : 0 < e.Atilde) (hq₂ : q₂ 0 = 0) (hq₁ : ‖q₁ 0‖ = r₁)
    (hdisc0 : 1 + 16 * e.Atilde * e.Btilde * r₁ ^ 2 = 0) {t : ℝ} (ht : t ∈ Ico 0 T) :
    ‖q₂ t‖ ^ 2 ≤ (8 * e.Atilde * e.Btilde * r₁ ^ 2 + 1) / (8 * e.Atilde ^ 2) := by
  let u : ℝ → ℝ := fun s ↦ ‖q₂ s‖ ^ 2
  let u' : ℝ → ℝ := fun s ↦ -2 * e.Btilde * (star (q₁ s) ^ 2 * q₂ s).im
  let uMinus : ℝ := (8 * e.Atilde * e.Btilde * r₁ ^ 2 + 1) / (8 * e.Atilde ^ 2)
  have huMinus_pos : 0 < uMinus := by
    dsimp only [uMinus]; rw [div_pos_iff_of_pos_right (by positivity)]; linarith
  have hu0 : u 0 = 0 := by simp [u, hq₂]
  by_contra hnot; push Not at hnot
  have hsol' := (isEnvelopeSolOn_iff e q₁ q₂ T).mp hsol
  have hIcc_cont : ContinuousOn u (Icc 0 t) :=
    (hsol'.2.1.norm.pow 2).mono (Icc_subset_Ico_right ht.2)
  obtain ⟨s0, hs0_Ioc, hs0_eq, hlt_on⟩ := first_ge_on_Ioc ht.1 hIcc_cont
    (by linarith [hu0, huMinus_pos]) hnot.le
  let M : ℝ := 2 * e.Atilde * Real.sqrt uMinus; have hM_pos : 0 < M := by positivity
  let g : ℝ → ℝ := fun x ↦ Real.exp (M * x) * (uMinus - u x)
  have hg_mono : MonotoneOn g (Icc 0 s0) := monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc 0 s0)
    ((Real.continuous_exp.comp (continuous_const.mul continuous_id)).continuousOn.mul
      (continuousOn_const.sub (hIcc_cont.mono (Icc_subset_Icc_right hs0_Ioc.2))))
    (fun x hx ↦ by
      rw [interior_Icc] at hx
      have hux := hasDerivAt_norm_sq_mode2
        (hsol'.2.2 x ⟨hx.1, hx.2.trans (hs0_Ioc.2.trans_lt ht.2)⟩).2
      have hexp : HasDerivAt (fun y ↦ Real.exp (M * y)) (M * Real.exp (M * x)) x := by
        simpa [mul_comm] using ((hasDerivAt_id x).const_mul M).exp
      exact (hexp.mul (hux.const_sub uMinus)).hasDerivWithinAt)
    (fun x hx ↦ by
      rw [interior_Icc] at hx
      have hu'sq := deriv_sq_mode2_eq_poly hsol hq₂ hq₁
        (Ioo_subset_Ico_self ⟨hx.1, hx.2.trans (hs0_Ioc.2.trans_lt ht.2)⟩)
      have hfac := envelopeQuadPoly_root_factor hA hdisc0.ge (u x); dsimp only at hfac
      have hQ : envelopeQuadPoly e r₁ (u x) = 4 * e.Atilde ^ 2 * (uMinus - u x) ^ 2 := by
        rw [hfac, show Real.sqrt (1 + 16 * e.Atilde * e.Btilde * r₁ ^ 2) = 0 by simp [hdisc0],
          sub_zero, add_zero]; dsimp only [uMinus]; ring
      have hMsq : M ^ 2 = 4 * e.Atilde ^ 2 * uMinus := by
        dsimp only [M]; rw [mul_pow, Real.sq_sqrt huMinus_pos.le]; ring
      have hlt_x : u x < uMinus := hlt_on x ⟨hx.1.le, hx.2⟩
      have hle_sq : (u' x) ^ 2 ≤ (M * (uMinus - u x)) ^ 2 := by
        change (u' x) ^ 2 = u x * envelopeQuadPoly e r₁ (u x) at hu'sq
        rw [hu'sq, hQ, mul_pow, hMsq]
        nlinarith [hlt_x, show 0 ≤ 4 * e.Atilde ^ 2 * (uMinus - u x) ^ 2 by positivity]
      have hu'_le := (abs_le_of_sq_le_sq' hle_sq
        (mul_nonneg hM_pos.le (sub_nonneg.mpr hlt_x.le))).2
      rw [show M * Real.exp (M * x) * (uMinus - u x) + Real.exp (M * x) * (-u' x) =
        Real.exp (M * x) * (M * (uMinus - u x) - u' x) by ring]
      exact mul_nonneg (Real.exp_pos _).le (by linarith))
  have hg_le := hg_mono (left_mem_Icc.mpr hs0_Ioc.1.le) (right_mem_Icc.mpr hs0_Ioc.1.le)
    hs0_Ioc.1.le
  simp only [g, mul_zero, Real.exp_zero, one_mul, hu0, sub_zero, hs0_eq] at hg_le; linarith

/-- Energy boundedness in the non-negative discriminant regime (`Btilde < 0 < Atilde`,
`1 + 16 * Atilde * Btilde * r₁^2 ≥ 0`): if `q₂ 0 = 0` and `‖q₁ 0‖ = r₁`, then `‖q₂ t‖^2` remains
bounded by the smaller equilibrium root `((8 * Atilde * Btilde * r₁^2 + 1) - √(1 + 16 * Atilde *
Btilde * r₁^2)) / (8 * Atilde^2)` for all `t ∈ [0, T)`. -/
theorem mode2_norm_sq_le_of_nonneg_disc {e : EnvelopeCoeffs} {q₁ q₂ : ℝ → ℂ} {T r₁ : ℝ}
    (hsol : IsEnvelopeSolOn e q₁ q₂ T) (hA : 0 < e.Atilde) (hB : e.Btilde < 0)
    (hq₂ : q₂ 0 = 0) (hq₁ : ‖q₁ 0‖ = r₁) (hdisc : 0 ≤ 1 + 16 * e.Atilde * e.Btilde * r₁ ^ 2) :
    ∀ t ∈ Ico 0 T, ‖q₂ t‖ ^ 2 ≤ ((8 * e.Atilde * e.Btilde * r₁ ^ 2 + 1) -
      Real.sqrt (1 + 16 * e.Atilde * e.Btilde * r₁ ^ 2)) / (8 * e.Atilde ^ 2) := by
  intro t ht
  rcases eq_or_ne r₁ 0 with rfl | hr₁_ne
  · simpa using mode2_norm_sq_eq_zero_of_zero_r1 hsol hA hq₂ hq₁ ht
  rcases eq_or_lt_of_le hdisc with hdisc0 | hdisc_pos
  · simpa [← hdisc0] using mode2_norm_sq_le_of_zero_disc hsol hA hq₂ hq₁ hdisc0.symm ht
  let d := Real.sqrt (1 + 16 * e.Atilde * e.Btilde * r₁ ^ 2)
  let b := 8 * e.Atilde * e.Btilde * r₁ ^ 2 + 1
  let uMinus := (b - d) / (8 * e.Atilde ^ 2); let uPlus := (b + d) / (8 * e.Atilde ^ 2)
  have hd_lt_b : d < b := by
    have hb_pos : 0 < b := by dsimp only [b]; linarith
    have hsq : d ^ 2 < b ^ 2 := by
      rw [Real.sq_sqrt hdisc]; dsimp only [b]
      nlinarith [sq_pos_of_neg (mul_neg_of_neg_of_pos (mul_neg_of_pos_of_neg hA hB)
        (sq_pos_of_ne_zero hr₁_ne))]
    nlinarith [Real.sqrt_pos.mpr hdisc_pos]
  have huMinus_pos : 0 < uMinus := div_pos (by linarith) (by positivity)
  have huMinus_lt_uPlus : uMinus < uPlus := by
    dsimp only [uMinus, uPlus]; rw [div_lt_div_iff_of_pos_right (by positivity)]
    linarith [Real.sqrt_pos.mpr hdisc_pos]
  by_contra hnot; push Not at hnot
  let m : ℝ := min ((uMinus + ‖q₂ t‖ ^ 2) / 2) ((uMinus + uPlus) / 2)
  have hm_gt : uMinus < m := lt_min (by linarith) (by linarith)
  refine mode2_ivt_contradiction hsol hq₂ hq₁ ht (huMinus_pos.trans hm_gt)
    ((min_le_left _ _).trans_lt (by linarith)).le ?_
  rw [envelopeQuadPoly_root_factor hA hdisc m]
  exact mul_neg_of_pos_of_neg (mul_pos (by positivity) (sub_pos.mpr hm_gt))
    (sub_neg.mpr ((min_le_right _ _).trans_lt (by linarith)))

private lemma quadPoly_lower_qMin {e : EnvelopeCoeffs} {r₁ : ℝ} (hA : 0 < e.Atilde) (y : ℝ) :
    -(1 + 16 * e.Atilde * e.Btilde * r₁ ^ 2) / (16 * e.Atilde ^ 2) ≤ envelopeQuadPoly e r₁ y := by
  rw [div_le_iff₀ (by positivity)]
  have hsq : 0 ≤ (8 * e.Atilde ^ 2 * y - (8 * e.Atilde * e.Btilde * r₁ ^ 2 + 1)) ^ 2 :=
    sq_nonneg _
  simp only [envelopeQuadPoly_apply]; linarith

private lemma quadPoly_lower_c2 {e : EnvelopeCoeffs} {r₁ : ℝ} (hB : e.Btilde < 0) (hr₁ : 0 < r₁)
    (y : ℝ) : (-(1 + 16 * e.Atilde * e.Btilde * r₁ ^ 2) / (16 * e.Btilde ^ 2 * r₁ ^ 4)) * y ^ 2 ≤
      envelopeQuadPoly e r₁ y := by
  have hB0 : e.Btilde ≠ 0 := hB.ne; rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
  have hsq : 0 ≤ ((8 * e.Atilde * e.Btilde * r₁ ^ 2 + 1) * y - 8 * e.Btilde ^ 2 * r₁ ^ 4) ^ 2 :=
    sq_nonneg _
  simp only [envelopeQuadPoly_apply]; linarith

private lemma mode2_deriv_pos_on_Ioo {e : EnvelopeCoeffs} {q₁ q₂ : ℝ → ℂ} {T r₁ : ℝ}
    (hsol : IsEnvelopeSolOn e q₁ q₂ T) (hA : 0 < e.Atilde) (hB : e.Btilde < 0)
    (hq₂ : q₂ 0 = 0) (hr₁ : 0 < r₁) (hq₁ : ‖q₁ 0‖ = r₁)
    (hdisc : 1 + 16 * e.Atilde * e.Btilde * r₁ ^ 2 < 0) (hT : 0 < T) :
    ∀ t ∈ Ioo 0 T, 0 < -2 * e.Btilde * (star (q₁ t) ^ 2 * q₂ t).im := by
  let u : ℝ → ℝ := fun s ↦ ‖q₂ s‖ ^ 2
  let u' : ℝ → ℝ := fun s ↦ -2 * e.Btilde * (star (q₁ s) ^ 2 * q₂ s).im
  let u'' : ℝ → ℝ := fun s ↦ 6 * e.Atilde ^ 2 * (u s) ^ 2 -
    (8 * e.Atilde * e.Btilde * r₁ ^ 2 + 1) * u s + 2 * e.Btilde ^ 2 * r₁ ^ 4
  have hsol' := (isEnvelopeSolOn_iff e q₁ q₂ T).mp hsol
  have huCont : ContinuousOn u (Ico 0 T) := hsol'.2.1.norm.pow 2
  have hu'Cont : ContinuousOn u' (Ico 0 T) := continuousOn_const.mul
    (Complex.continuous_im.comp_continuousOn
      (((Complex.continuous_conj.comp_continuousOn hsol'.1).pow 2).mul hsol'.2.1))
  have hu0 : u 0 = 0 := by simp [u, hq₂]
  have hu'0 : u' 0 = 0 := by simp [u', hq₂]
  have hu''0_pos : 0 < u'' 0 := by
    rw [show u'' 0 = 2 * e.Btilde ^ 2 * r₁ ^ 4 by simp [u'', hu0]]; have hB0 := hB.ne; positivity
  obtain ⟨r, hr_pos, hr⟩ := Metric.mem_nhdsWithin_iff.mp
    ((((continuousOn_const.mul (huCont.pow 2)).sub (continuousOn_const.mul huCont)).add
      continuousOn_const : ContinuousOn u'' (Ico 0 T)) 0
      (left_mem_Ico.mpr hT) |>.eventually (Ioi_mem_nhds hu''0_pos))
  let δ : ℝ := min (T / 2) (r / 2)
  have hδ_pos : 0 < δ := lt_min (half_pos hT) (half_pos hr_pos)
  have hδ_lt_T : δ < T := (min_le_left _ _).trans_lt (half_lt_self hT)
  have hu'_deriv : ∀ s ∈ Ioo 0 T, HasDerivAt u' (u'' s) s := fun s hs ↦ by
    have him := (hasDerivAt_cubicTerm_im (hsol'.2.2 s hs).1 (hsol'.2.2 s hs).2).const_mul
      (-2 * e.Btilde)
    obtain ⟨hWr, hBq1⟩ := inv_relations_of_zero_mode2 hsol hq₂ hq₁ (Ioo_subset_Ico_self hs)
    have heq : -2 * e.Btilde * ((star (q₁ s) ^ 2 * q₂ s).re +
        2 * e.Atilde * ‖q₁ s‖ ^ 2 * ‖q₂ s‖ ^ 2 - e.Btilde * (‖q₁ s‖ ^ 2) ^ 2) = u'' s := by
      dsimp only [u'', u]
      have h1 : -2 * e.Btilde * (star (q₁ s) ^ 2 * q₂ s).re = -‖q₂ s‖ ^ 2 := by linarith
      have h2 := congrArg (fun x ↦ -4 * e.Atilde * x * ‖q₂ s‖ ^ 2) hBq1
      have h3 := congrArg (fun x ↦ 2 * x ^ 2) hBq1
      linear_combination h1 + h2 + h3
    rwa [heq] at him
  have hu'_pos_δ : ∀ s ∈ Ioo 0 δ, 0 < u' s := fun s hs ↦ by
    have hsm := strictMonoOn_of_hasDerivWithinAt_pos (convex_Ico 0 δ)
      (hu'Cont.mono (Ico_subset_Ico_right hδ_lt_T.le))
      (fun x hx ↦ by
        rw [interior_Ico] at hx; exact (hu'_deriv x ⟨hx.1, hx.2.trans hδ_lt_T⟩).hasDerivWithinAt)
      (fun x hx ↦ by
        rw [interior_Ico] at hx; refine hr ⟨?_, ⟨hx.1.le, hx.2.trans hδ_lt_T⟩⟩
        rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos hx.1]
        exact hx.2.trans_le ((min_le_right _ _).trans (half_lt_self hr_pos).le))
    rw [← hu'0]; exact hsm (left_mem_Ico.mpr hδ_pos) (Ioo_subset_Ico_self hs) hs.1
  have hu_pos_δ : ∀ s ∈ Ioo 0 δ, 0 < u s := fun s hs ↦ by
    have hsm := strictMonoOn_of_hasDerivWithinAt_pos (convex_Ico 0 δ)
      (huCont.mono (Ico_subset_Ico_right hδ_lt_T.le))
      (fun x hx ↦ by rw [interior_Ico] at hx; exact (@hasDerivAt_norm_sq_mode2 e q₁ q₂ x
        (hsol'.2.2 x ⟨hx.1, hx.2.trans hδ_lt_T⟩).2).hasDerivWithinAt)
      (fun x hx ↦ by rw [interior_Ico] at hx; exact hu'_pos_δ x hx)
    rw [← hu0]; exact hsm (left_mem_Ico.mpr hδ_pos) (Ioo_subset_Ico_self hs) hs.1
  intro t ht; by_contra hle; push Not at hle
  let a : ℝ := δ / 2; have ha_mem : a ∈ Ioo 0 δ := ⟨half_pos hδ_pos, half_lt_self hδ_pos⟩
  have ha_le_t : a ≤ t := by
    by_contra hlt; push Not at hlt; linarith [hu'_pos_δ t ⟨ht.1, hlt.trans ha_mem.2⟩]
  obtain ⟨s0, hs0_Ioc, hs0_neg_eq, hu'_neg_before⟩ := first_ge_on_Ioc (f := fun s ↦ -u' s) (c := 0)
    ha_le_t ((hu'Cont.neg).mono fun x hx ↦ ⟨ha_mem.1.le.trans hx.1, hx.2.trans_lt ht.2⟩)
    (by linarith [hu'_pos_δ a ha_mem]) (by linarith)
  have hu_mono : MonotoneOn u (Icc a s0) := monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc a s0)
    (huCont.mono fun x hx ↦ ⟨ha_mem.1.le.trans hx.1, hx.2.trans_lt (hs0_Ioc.2.trans_lt ht.2)⟩)
    (fun x hx ↦ by
      rw [interior_Icc] at hx; exact (@hasDerivAt_norm_sq_mode2 e q₁ q₂ x (hsol'.2.2 x
        ⟨ha_mem.1.trans hx.1, hx.2.trans (hs0_Ioc.2.trans_lt ht.2)⟩).2).hasDerivWithinAt)
    (fun x hx ↦ by rw [interior_Icc] at hx; linarith [hu'_neg_before x ⟨hx.1.le, hx.2⟩])
  have hus0_pos : 0 < u s0 := (hu_pos_δ a ha_mem).trans_le
    (hu_mono (left_mem_Icc.mpr hs0_Ioc.1.le) (right_mem_Icc.mpr hs0_Ioc.1.le) hs0_Ioc.1.le)
  have hode := deriv_sq_mode2_eq_poly hsol hq₂ hq₁
    ⟨ha_mem.1.le.trans hs0_Ioc.1.le, hs0_Ioc.2.trans_lt ht.2⟩
  change (u' s0) ^ 2 = u s0 * envelopeQuadPoly e r₁ (u s0) at hode
  have hQ_pos : 0 < envelopeQuadPoly e r₁ (u s0) :=
    (div_pos (by linarith) (by positivity)).trans_le (quadPoly_lower_qMin hA _)
  rw [show u' s0 = 0 by linarith, zero_pow two_ne_zero] at hode
  linarith [mul_pos hus0_pos hQ_pos]

/-- Explicit finite-time blow-up lifespan upper bound when `0 < Atilde`, `Btilde < 0`,
`q₂ 0 = 0`, `0 < r₁`, `‖q₁ 0‖ = r₁`, and `1 + 16 * Atilde * Btilde * r₁^2 < 0`. -/
theorem lifespan_le_of_blowup {e : EnvelopeCoeffs} {q₁ q₂ : ℝ → ℂ} {T r₁ : ℝ}
    (hsol : IsEnvelopeSolOn e q₁ q₂ T) (hA : 0 < e.Atilde) (hB : e.Btilde < 0)
    (hq₂ : q₂ 0 = 0) (hr₁ : 0 < r₁) (hq₁ : ‖q₁ 0‖ = r₁)
    (hdisc : 1 + 16 * e.Atilde * e.Btilde * r₁ ^ 2 < 0) :
    T ≤ 2 / Real.sqrt (-(1 + 16 * e.Atilde * e.Btilde * r₁ ^ 2) / (16 * e.Atilde ^ 2)) +
      2 / Real.sqrt (-(1 + 16 * e.Atilde * e.Btilde * r₁ ^ 2) / (16 * e.Btilde ^ 2 * r₁ ^ 4)) := by
  have hB0 : e.Btilde ≠ 0 := hB.ne
  let qMin := -(1 + 16 * e.Atilde * e.Btilde * r₁ ^ 2) / (16 * e.Atilde ^ 2)
  let c₂ := -(1 + 16 * e.Atilde * e.Btilde * r₁ ^ 2) / (16 * e.Btilde ^ 2 * r₁ ^ 4)
  have hqMin_pos : 0 < qMin := div_pos (by linarith) (by positivity)
  have hc₂_pos : 0 < c₂ := div_pos (by linarith) (by positivity)
  let t₁ := 2 / Real.sqrt qMin
  have ht₁_pos : 0 < t₁ := div_pos two_pos (Real.sqrt_pos.mpr hqMin_pos)
  by_cases hT : T ≤ t₁
  · exact hT.trans (le_add_of_nonneg_right (div_nonneg two_pos.le (Real.sqrt_nonneg _)))
  push Not at hT; have hT_pos : 0 < T := ht₁_pos.trans hT
  let u : ℝ → ℝ := fun s ↦ ‖q₂ s‖ ^ 2
  let u' : ℝ → ℝ := fun s ↦ -2 * e.Btilde * (star (q₁ s) ^ 2 * q₂ s).im
  have hsol' := (isEnvelopeSolOn_iff e q₁ q₂ T).mp hsol
  have huCont : ContinuousOn u (Ico 0 T) := hsol'.2.1.norm.pow 2
  have huDeriv : ∀ s ∈ Ioo 0 T, HasDerivAt u (u' s) s :=
    fun s hs ↦ hasDerivAt_norm_sq_mode2 (hsol'.2.2 s hs).2
  have hu'_pos := mode2_deriv_pos_on_Ioo hsol hA hB hq₂ hr₁ hq₁ hdisc hT_pos
  have hu_pos : ∀ s ∈ Ioo 0 T, 0 < u s := fun s hs ↦ by
    have hu_mono := strictMonoOn_of_hasDerivWithinAt_pos (convex_Ico 0 T) huCont
      (fun x hx ↦ by rw [interior_Ico] at hx; exact (huDeriv x hx).hasDerivWithinAt)
      (fun x hx ↦ by rw [interior_Ico] at hx; exact hu'_pos x hx)
    rw [← show u 0 = 0 by simp [u, hq₂]]
    exact hu_mono (left_mem_Ico.mpr hT_pos) (Ioo_subset_Ico_self hs) hs.1
  let v : ℝ → ℝ := fun s ↦ Real.sqrt (u s) - (Real.sqrt qMin / 2) * s
  have hvMono : MonotoneOn v (Ico 0 T) := monotoneOn_of_hasDerivWithinAt_nonneg (convex_Ico 0 T)
    (huCont.sqrt.sub (continuousOn_const.mul continuousOn_id))
    (fun s hs ↦ by
      rw [interior_Ico] at hs
      have hlin : HasDerivAt (fun x ↦ (Real.sqrt qMin / 2) * x) (Real.sqrt qMin / 2) s := by
        simpa using (hasDerivAt_id s).const_mul (Real.sqrt qMin / 2)
      exact ((huDeriv s hs).sqrt (hu_pos s hs).ne').sub hlin |>.hasDerivWithinAt)
    (fun s hs ↦ by
      rw [interior_Ico] at hs; have hus_pos := hu_pos s hs
      have hode := deriv_sq_mode2_eq_poly hsol hq₂ hq₁ (Ioo_subset_Ico_self hs)
      change (u' s) ^ 2 = u s * envelopeQuadPoly e r₁ (u s) at hode
      have hsq_le : (Real.sqrt qMin * Real.sqrt (u s)) ^ 2 ≤ (u' s) ^ 2 := by
        rw [mul_pow, Real.sq_sqrt hqMin_pos.le, Real.sq_sqrt hus_pos.le]
        nlinarith [quadPoly_lower_qMin (r₁ := r₁) hA (u s)]
      have hlin_le := (abs_le_of_sq_le_sq' hsq_le (hu'_pos s hs).le).2
      rw [sub_nonneg, div_le_div_iff₀ two_pos (by positivity)]; linarith)
  have hut₁ : 1 ≤ u t₁ := by
    have hv_ge := hvMono (left_mem_Ico.mpr hT_pos) ⟨ht₁_pos.le, hT⟩ ht₁_pos.le
    have hval : (Real.sqrt qMin / 2) * t₁ = 1 := by
      dsimp only [t₁]; field_simp [(Real.sqrt_pos.mpr hqMin_pos).ne']
    have hv0 : v 0 = 0 := by simp [v, u, hq₂]
    have hsq := Real.sq_sqrt (sq_nonneg ‖q₂ t₁‖)
    dsimp only [v] at hv_ge; change (Real.sqrt (u t₁)) ^ 2 = u t₁ at hsq; nlinarith
  let z : ℝ → ℝ := fun s ↦ u (t₁ + s)
  have hblow := ODE.positive_power_lifespan_le (z := z) (z' := fun s ↦ u' (t₁ + s))
    (a := Real.sqrt c₂) (p := 3 / 2) (T := T - t₁) (Real.sqrt_pos.mpr hc₂_pos) (by norm_num)
    (huCont.comp (continuous_id.const_add t₁).continuousOn fun s hs ↦
      ⟨by linarith [ht₁_pos, hs.1], by linarith [hs.2]⟩)
    (fun s hs ↦ by
      have h := (huDeriv (t₁ + s) ⟨by linarith [ht₁_pos, hs.1], by linarith [hs.2]⟩).comp s
        ((hasDerivAt_id s).const_add t₁)
      simpa only [Function.comp_def, id_eq, mul_one] using h)
    (fun s hs ↦ by
      have hsT : t₁ + s ∈ Ioo 0 T := ⟨by linarith [ht₁_pos, hs.1], by linarith [hs.2]⟩
      have hzs_pos : 0 < z s := hu_pos (t₁ + s) hsT
      have hode := deriv_sq_mode2_eq_poly hsol hq₂ hq₁ (Ioo_subset_Ico_self hsT)
      change (u' (t₁ + s)) ^ 2 = z s * envelopeQuadPoly e r₁ (z s) at hode
      have hpow : ((z s) ^ (3 / 2 : ℝ)) ^ 2 = (z s) ^ 3 := by
        rw [← Real.rpow_natCast ((z s) ^ (3 / 2 : ℝ)) 2, ← Real.rpow_mul hzs_pos.le]; norm_num
      have hsq_le : (Real.sqrt c₂ * (z s) ^ (3 / 2 : ℝ)) ^ 2 ≤ (u' (t₁ + s)) ^ 2 := by
        rw [mul_pow, Real.sq_sqrt hc₂_pos.le, hpow]
        nlinarith [quadPoly_lower_c2 (r₁ := r₁) hB hr₁ (z s)]
      exact (abs_le_of_sq_le_sq' hsq_le (hu'_pos (t₁ + s) hsT).le).2)
    (by simpa [z] using zero_lt_one.trans_le hut₁)
  have hrpow_le : (z 0) ^ (1 - (3 / 2 : ℝ)) ≤ 1 := by
    simpa using Real.rpow_le_rpow_of_nonpos zero_lt_one (by simpa [z] using hut₁)
      (by norm_num : 1 - (3 / 2 : ℝ) ≤ 0)
  have hrem : T - t₁ ≤ 2 / Real.sqrt c₂ :=
    hblow.trans ((div_le_div_of_nonneg_right hrpow_le
      (mul_pos (Real.sqrt_pos.mpr hc₂_pos) (by norm_num)).le).trans_eq (by
        have hsc : Real.sqrt c₂ ≠ 0 := (Real.sqrt_pos.mpr hc₂_pos).ne'
        field_simp [hsc]; norm_num))
  linarith

/-- Joint non-vacuity witness for the finite-time blow-up regime (`⟨1, -1/10⟩`, `r₁ = 1`),
combining local existence with the universal lifespan upper bound over all solutions. -/
theorem blowup_regime_witness :
    let e : EnvelopeCoeffs := ⟨1, -1 / 10⟩
    0 < e.Atilde ∧ e.Btilde < 0 ∧ 1 + 16 * e.Atilde * e.Btilde * (1 : ℝ) ^ 2 < 0 ∧
      (∃ q₁ q₂ : ℝ → ℂ, ∃ T : ℝ, 0 < T ∧
        IsEnvelopeSolOn e q₁ q₂ T ∧ q₂ 0 = 0 ∧ ‖q₁ 0‖ = 1) ∧
      (∀ (q₁ q₂ : ℝ → ℂ) (T : ℝ),
        IsEnvelopeSolOn e q₁ q₂ T → q₂ 0 = 0 → ‖q₁ 0‖ = 1 →
        T ≤ 2 / Real.sqrt (-(1 + 16 * e.Atilde * e.Btilde * (1 : ℝ) ^ 2) / (16 * e.Atilde ^ 2)) +
          2 / Real.sqrt (-(1 + 16 * e.Atilde * e.Btilde * (1 : ℝ) ^ 2) /
            (16 * e.Btilde ^ 2 * (1 : ℝ) ^ 4))) := by
  let e : EnvelopeCoeffs := ⟨1, -1 / 10⟩
  obtain ⟨q₁, q₂, T, hT, hsol, hq₁0, hq₂0⟩ := exists_isEnvelopeSolOn_local e 1 0
  exact ⟨by norm_num [e], by norm_num [e], by norm_num [e],
    ⟨q₁, q₂, T, hT, hsol, hq₂0, by simp [hq₁0]⟩,
    fun q₁' q₂' T' hsol' hq₂' hq₁' ↦
      lifespan_le_of_blowup hsol' (by norm_num [e]) (by norm_num [e]) hq₂' one_pos hq₁'
        (by norm_num [e])⟩

/-- Joint non-vacuity witness for the bounded negative-`Btilde` regime (`⟨1, -1/20⟩`, `r₁ = 1`). -/
theorem bounded_negative_B_regime_witness :
    let e : EnvelopeCoeffs := ⟨1, -1 / 20⟩
    0 < e.Atilde ∧ e.Btilde < 0 ∧ 0 ≤ 1 + 16 * e.Atilde * e.Btilde * (1 : ℝ) ^ 2 ∧
      ∃ q₁ q₂ : ℝ → ℂ, ∃ T : ℝ, 0 < T ∧
        IsEnvelopeSolOn e q₁ q₂ T ∧ q₂ 0 = 0 ∧ ‖q₁ 0‖ = 1 ∧
        ∀ t ∈ Ico 0 T, ‖q₂ t‖ ^ 2 ≤ ((8 * e.Atilde * e.Btilde * (1 : ℝ) ^ 2 + 1) -
          Real.sqrt (1 + 16 * e.Atilde * e.Btilde * (1 : ℝ) ^ 2)) / (8 * e.Atilde ^ 2) := by
  let e : EnvelopeCoeffs := ⟨1, -1 / 20⟩
  obtain ⟨q₁, q₂, T, hT, hsol, hq₁0, hq₂0⟩ := exists_isEnvelopeSolOn_local e 1 0
  exact ⟨by norm_num [e], by norm_num [e], by norm_num [e], q₁, q₂, T, hT, hsol, hq₂0,
    by simp [hq₁0], mode2_norm_sq_le_of_nonneg_disc hsol (by norm_num [e]) (by norm_num [e]) hq₂0
      (by simp [hq₁0]) (by norm_num [e])⟩

/-- Active witness connecting concrete two normal-mode coefficients `TwoModeCoeffs` via
`envelopeCoeffsOfTwoMode` to both the exact nonlinear rotating-wave solution and the blow-up /
bounded parameter regimes. -/
theorem twoModeCoeffs_connection_witness :
    let cRot : TwoModeCoeffs := ⟨1, 2, 0, 0, 2, 4, 0, 0⟩
    let cBlow : TwoModeCoeffs := ⟨1, 2, 0, 0, 2, -2 / 5, 0, 0⟩
    let cBdd : TwoModeCoeffs := ⟨1, 2, 0, 0, 2, -1 / 5, 0, 0⟩
    envelopeCoeffsOfTwoMode cRot = ⟨1, 1⟩ ∧ envelopeCoeffsOfTwoMode cBlow = ⟨1, -1 / 10⟩ ∧
      envelopeCoeffsOfTwoMode cBdd = ⟨1, -1 / 20⟩ := by
  constructor <;> [skip; constructor] <;> ext <;> norm_num [envelopeCoeffsOfTwoMode_apply]

/-! ### 2. Global Continuation and Finite-Time Norm Blow-Up of the Envelope ODE -/

private lemma isEnvelopeSolOn_of_isForwardODESolIco {e : EnvelopeCoeffs} {p₀ : ℂ × ℂ} {T : ℝ}
    {x : ℝ → ℂ × ℂ}
    (hx : ODE.IsForwardODESolIco (fun p : ℂ × ℂ ↦ envelopeRHS e p.1 p.2) univ p₀ T x) :
    IsEnvelopeSolOn e (fun t ↦ (x t).1) (fun t ↦ (x t).2) T := (isEnvelopeSolOn_iff _ _ _ _).mpr
  ⟨continuous_fst.comp_continuousOn hx.continuousOn, continuous_snd.comp_continuousOn
    hx.continuousOn, fun t ht ↦
      ⟨(ContinuousLinearMap.fst ℝ ℂ ℂ).hasFDerivAt.comp_hasDerivAt t (hx.hasDerivAt ht),
       (ContinuousLinearMap.snd ℝ ℂ ℂ).hasFDerivAt.comp_hasDerivAt t (hx.hasDerivAt ht)⟩⟩

private lemma isEnvelopeSolOn_of_hasDerivWithinAt_Ico {e : EnvelopeCoeffs} {T : ℝ}
    {γ : ℝ → ℂ × ℂ} (hγ : ∀ t ∈ Ico 0 T,
      HasDerivWithinAt γ (envelopeRHS e (γ t).1 (γ t).2) (Ici 0) t) :
    IsEnvelopeSolOn e (fun t ↦ (γ t).1) (fun t ↦ (γ t).2) T := by
  rw [isEnvelopeSolOn_iff]; have hcont : ContinuousOn γ (Ico 0 T) := fun t ht ↦
    (hγ t ht).continuousWithinAt.mono Ico_subset_Ici_self
  refine ⟨continuous_fst.comp_continuousOn hcont, continuous_snd.comp_continuousOn hcont,
    fun t ht ↦ let hd := (hγ t (Ioo_subset_Ico_self ht)).hasDerivAt (Ici_mem_nhds ht.1)
    ⟨(ContinuousLinearMap.fst ℝ ℂ ℂ).hasFDerivAt.comp_hasDerivAt t hd,
     (ContinuousLinearMap.snd ℝ ℂ ℂ).hasFDerivAt.comp_hasDerivAt t hd⟩⟩

private lemma mem_closedBall_of_sq_bounds {z₁ z₂ : ℂ} {M₁ M₂ : ℝ}
    (h1 : ‖z₁‖ ^ 2 ≤ M₁) (h2 : ‖z₂‖ ^ 2 ≤ M₂) :
    (z₁, z₂) ∈ closedBall (0 : ℂ × ℂ) (max (Real.sqrt M₁) (Real.sqrt M₂)) :=
  mem_closedBall_zero_iff.mpr <| max_le
    (((Real.sqrt_sq (norm_nonneg _)).symm.trans_le (Real.sqrt_le_sqrt h1)).trans (le_max_left _ _))
    (((Real.sqrt_sq (norm_nonneg _)).symm.trans_le (Real.sqrt_le_sqrt h2)).trans
      (le_max_right _ _))

/-- Global forward existence and uniqueness for Eqs. (16a)–(16b) at `Btilde = 0, q₂ 0 = 0`. -/
theorem existsUnique_globalForward_envelopeSol_of_B_zero (e : EnvelopeCoeffs) (hB : e.Btilde = 0)
    (q₁₀ : ℂ) :
    ∃ q₁ q₂ : ℝ → ℂ, IsEnvelopeSol e q₁ q₂ ∧
      ODE.IsGlobalForwardODESol (fun p : ℂ × ℂ ↦ envelopeRHS e p.1 p.2) univ (q₁₀, 0)
        (fun t ↦ (q₁ t, q₂ t)) ∧
      q₁ 0 = q₁₀ ∧ q₂ 0 = 0 ∧ (∀ t : ℝ, q₂ t = 0 ∧ q₁ t = q₁₀ * Complex.exp (-Complex.I * t)) ∧
      ∀ y : ℝ → ℂ × ℂ,
        ODE.IsGlobalForwardODESol (fun p : ℂ × ℂ ↦ envelopeRHS e p.1 p.2) univ (q₁₀, 0) y →
        EqOn y (fun t ↦ (q₁ t, q₂ t)) (Ici 0) := by
  have he : e = ⟨e.Atilde, 0⟩ := EnvelopeCoeffs.ext rfl hB
  let q₁ : ℝ → ℂ := fun t ↦ q₁₀ * Complex.exp (-Complex.I * t); let q₂ : ℝ → ℂ := fun _ ↦ 0
  have hsol : IsEnvelopeSol e q₁ q₂ := he ▸ isEnvelopeSol_localized_witness e.Atilde q₁₀
  have hglob : ODE.IsGlobalForwardODESol (fun p : ℂ × ℂ ↦ envelopeRHS e p.1 p.2) univ (q₁₀, 0)
      (fun t ↦ (q₁ t, q₂ t)) := ODE.isGlobalForwardODESol_iff.mpr ⟨by simp [q₁, q₂],
    fun _ _ ↦ mem_univ _, fun t _ ↦ let h := (isEnvelopeSol_iff _ _ _).mp hsol t
      (h.1.prodMk h.2).hasDerivWithinAt⟩
  exact ⟨q₁, q₂, hsol, hglob, by simp [q₁], rfl, fun _ ↦ ⟨rfl, rfl⟩, fun y hy ↦
    ODE.eqOn_Ici_of_contDiffOn_open isOpen_univ (contDiff_envelopeRHS e).contDiffOn
      (fun t ht ↦ ⟨mem_univ _, hy.hasDerivWithinAt ht⟩) (fun t ht ↦
        ⟨mem_univ _, hglob.hasDerivWithinAt ht⟩) (hy.apply_zero.trans hglob.apply_zero.symm)⟩

private lemma existsUnique_globalForward_envelopeSol_of_ball (e : EnvelopeCoeffs) (q₁₀ q₂₀ : ℂ)
    {R : ℝ} (htrap : ∀ (T : ℝ) (γ : ℝ → ℂ × ℂ), 0 < T → γ 0 = (q₁₀, q₂₀) →
      (∀ t ∈ Ico 0 T,
        γ t ∈ univ ∧ HasDerivWithinAt γ (envelopeRHS e (γ t).1 (γ t).2) (Ici 0) t) →
      ∀ t ∈ Ico 0 T, γ t ∈ closedBall (0 : ℂ × ℂ) R) :
    ∃ q₁ q₂ : ℝ → ℂ, q₁ 0 = q₁₀ ∧ q₂ 0 = q₂₀ ∧
      ODE.IsGlobalForwardODESol (fun p : ℂ × ℂ ↦ envelopeRHS e p.1 p.2) univ (q₁₀, q₂₀)
        (fun t ↦ (q₁ t, q₂ t)) ∧
      (∀ t ∈ Ici (0 : ℝ), HasDerivAt q₁ (envelopeRHS e (q₁ t) (q₂ t)).1 t ∧
        HasDerivAt q₂ (envelopeRHS e (q₁ t) (q₂ t)).2 t ∧ IsEnvelopeSolOn e q₁ q₂ (t + 1)) ∧
      ∀ y : ℝ → ℂ × ℂ,
        ODE.IsGlobalForwardODESol (fun p : ℂ × ℂ ↦ envelopeRHS e p.1 p.2) univ (q₁₀, q₂₀) y →
        EqOn y (fun t ↦ (q₁ t, q₂ t)) (Ici 0) := by
  obtain ⟨γ, hγ0, hγ, huniq⟩ := ODE.existsUnique_globalForward_of_compactTrapping isOpen_univ
    (contDiff_envelopeRHS e).contDiffOn (mem_univ (q₁₀, q₂₀))
    (isCompact_closedBall 0 R) (subset_univ _) htrap
  let q₁ : ℝ → ℂ := fun t ↦ (γ t).1; let q₂ : ℝ → ℂ := fun t ↦ (γ t).2
  have hglob : ODE.IsGlobalForwardODESol (fun p : ℂ × ℂ ↦ envelopeRHS e p.1 p.2) univ (q₁₀, q₂₀)
      (fun t ↦ (q₁ t, q₂ t)) := ODE.isGlobalForwardODESol_iff.mpr ⟨hγ0, fun _ _ ↦ mem_univ _,
    fun t ht ↦ (hγ t ht).2.2.hasDerivWithinAt⟩
  exact ⟨q₁, q₂, congrArg Prod.fst hγ0, congrArg Prod.snd hγ0, hglob, fun t ht ↦
    ⟨(ContinuousLinearMap.fst ℝ ℂ ℂ).hasFDerivAt.comp_hasDerivAt t (hγ t ht).2.2,
     (ContinuousLinearMap.snd ℝ ℂ ℂ).hasFDerivAt.comp_hasDerivAt t (hγ t ht).2.2,
     isEnvelopeSolOn_of_hasDerivWithinAt_Ico (T := t + 1) fun s hs ↦
       (hγ s hs.1).2.2.hasDerivWithinAt⟩,
    fun y hy ↦ huniq y hy.apply_zero fun t ht ↦ ⟨mem_univ _, hy.hasDerivWithinAt ht⟩⟩

/-- Global forward existence and uniqueness for Eqs. (16a)–(16b) when `0 < Atilde * Btilde`. -/
theorem existsUnique_globalForward_envelopeSol_of_mul_pos (e : EnvelopeCoeffs)
    (hmul : 0 < e.Atilde * e.Btilde) (q₁₀ q₂₀ : ℂ) :
    ∃ q₁ q₂ : ℝ → ℂ, q₁ 0 = q₁₀ ∧ q₂ 0 = q₂₀ ∧
      ODE.IsGlobalForwardODESol (fun p : ℂ × ℂ ↦ envelopeRHS e p.1 p.2) univ (q₁₀, q₂₀)
        (fun t ↦ (q₁ t, q₂ t)) ∧
      (∀ t ∈ Ici (0 : ℝ), HasDerivAt q₁ (envelopeRHS e (q₁ t) (q₂ t)).1 t ∧
        HasDerivAt q₂ (envelopeRHS e (q₁ t) (q₂ t)).2 t ∧
        ‖q₁ t‖ ^ 2 ≤ invI1 e q₁₀ q₂₀ / e.Btilde ∧ ‖q₂ t‖ ^ 2 ≤ invI1 e q₁₀ q₂₀ / e.Atilde) ∧
      ∀ y : ℝ → ℂ × ℂ,
        ODE.IsGlobalForwardODESol (fun p : ℂ × ℂ ↦ envelopeRHS e p.1 p.2) univ (q₁₀, q₂₀) y →
        EqOn y (fun t ↦ (q₁ t, q₂ t)) (Ici 0) := by
  let R := max (Real.sqrt (invI1 e q₁₀ q₂₀ / e.Btilde)) (Real.sqrt (invI1 e q₁₀ q₂₀ / e.Atilde))
  obtain ⟨q₁, q₂, hq₁0, hq₂0, hglob, hinfo, huniq⟩ :=
    existsUnique_globalForward_envelopeSol_of_ball e q₁₀ q₂₀ (R := R) fun T γ _ hγ0 hγ t ht ↦ by
      have hbd := norm_sq_le_of_mul_pos_on
        (isEnvelopeSolOn_of_hasDerivWithinAt_Ico fun s hs ↦ (hγ s hs).2) hmul t ht
      rw [congrArg Prod.fst hγ0, congrArg Prod.snd hγ0] at hbd
      exact mem_closedBall_of_sq_bounds hbd.1 hbd.2
  refine ⟨q₁, q₂, hq₁0, hq₂0, hglob, fun t ht ↦ ?_, huniq⟩
  have hbd := norm_sq_le_of_mul_pos_on (hinfo t ht).2.2 hmul t ⟨ht, lt_add_one t⟩
  rw [hq₁0, hq₂0] at hbd; exact ⟨(hinfo t ht).1, (hinfo t ht).2.1, hbd.1, hbd.2⟩

private lemma invI1_of_zero_mode2 {e : EnvelopeCoeffs} {q₁ q₂ : ℝ → ℂ} {T : ℝ}
    (hsol : IsEnvelopeSolOn e q₁ q₂ T) (hq₂ : q₂ 0 = 0) {t : ℝ} (ht : t ∈ Ico 0 T) :
    (-e.Btilde) * ‖q₁ t‖ ^ 2 = (-e.Btilde) * ‖q₁ 0‖ ^ 2 + e.Atilde * ‖q₂ t‖ ^ 2 := by
  have hI1 := invI1_eq_on hsol t ht
  simp only [invI1_apply, hq₂, norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
    zero_pow, mul_zero, add_zero] at hI1; linarith

/-- Global forward existence and uniqueness for Eqs. (16a)–(16b) in the bounded
negative-`Btilde` regime (`0 < Atilde`, `Btilde < 0`, `q₂ 0 = 0`, `0 ≤ 1 + 16 A B ‖q₁₀‖²`). -/
theorem existsUnique_globalForward_envelopeSol_of_nonneg_disc (e : EnvelopeCoeffs)
    (hA : 0 < e.Atilde) (hB : e.Btilde < 0) (q₁₀ : ℂ)
    (hdisc : 0 ≤ 1 + 16 * e.Atilde * e.Btilde * ‖q₁₀‖ ^ 2) :
    ∃ q₁ q₂ : ℝ → ℂ, q₁ 0 = q₁₀ ∧ q₂ 0 = 0 ∧
      ODE.IsGlobalForwardODESol (fun p : ℂ × ℂ ↦ envelopeRHS e p.1 p.2) univ (q₁₀, 0)
        (fun t ↦ (q₁ t, q₂ t)) ∧
      (∀ t ∈ Ici (0 : ℝ), HasDerivAt q₁ (envelopeRHS e (q₁ t) (q₂ t)).1 t ∧
        HasDerivAt q₂ (envelopeRHS e (q₁ t) (q₂ t)).2 t ∧
        ‖q₂ t‖ ^ 2 ≤ ((8 * e.Atilde * e.Btilde * ‖q₁₀‖ ^ 2 + 1) -
          Real.sqrt (1 + 16 * e.Atilde * e.Btilde * ‖q₁₀‖ ^ 2)) / (8 * e.Atilde ^ 2) ∧
        (-e.Btilde) * ‖q₁ t‖ ^ 2 = (-e.Btilde) * ‖q₁₀‖ ^ 2 + e.Atilde * ‖q₂ t‖ ^ 2) ∧
      ∀ y : ℝ → ℂ × ℂ,
        ODE.IsGlobalForwardODESol (fun p : ℂ × ℂ ↦ envelopeRHS e p.1 p.2) univ (q₁₀, 0) y →
        EqOn y (fun t ↦ (q₁ t, q₂ t)) (Ici 0) := by
  let M₂ := ((8 * e.Atilde * e.Btilde * ‖q₁₀‖ ^ 2 + 1) -
    Real.sqrt (1 + 16 * e.Atilde * e.Btilde * ‖q₁₀‖ ^ 2)) / (8 * e.Atilde ^ 2)
  let M₁ := ‖q₁₀‖ ^ 2 + (e.Atilde / (-e.Btilde)) * M₂; have hnegB : 0 < -e.Btilde := neg_pos.mpr hB
  obtain ⟨q₁, q₂, hq₁0, hq₂0, hglob, hinfo, huniq⟩ :=
    existsUnique_globalForward_envelopeSol_of_ball e q₁₀ 0 (R := max (Real.sqrt M₁) (Real.sqrt M₂))
      fun T γ _ hγ0 hγ t ht ↦ by
      have hsol := isEnvelopeSolOn_of_hasDerivWithinAt_Ico fun s hs ↦ (hγ s hs).2
      have h01 : (γ 0).1 = q₁₀ := congrArg Prod.fst hγ0
      have h02 : (γ 0).2 = 0 := congrArg Prod.snd hγ0
      have h2 := mode2_norm_sq_le_of_nonneg_disc hsol hA hB h02 (by rw [h01]) hdisc t ht
      have hI1 := invI1_of_zero_mode2 hsol h02 ht; rw [h01] at hI1
      have hM1 : (-e.Btilde) * M₁ = (-e.Btilde) * ‖q₁₀‖ ^ 2 + e.Atilde * M₂ := by
        dsimp only [M₁]; field_simp [hB.ne]; ring
      exact mem_closedBall_of_sq_bounds (le_of_mul_le_mul_left (by nlinarith [hI1, h2]) hnegB) h2
  refine ⟨q₁, q₂, hq₁0, hq₂0, hglob, fun t ht ↦ ?_, huniq⟩
  have h2 := mode2_norm_sq_le_of_nonneg_disc (hinfo t ht).2.2 hA hB hq₂0 (by rw [hq₁0]) hdisc t
    ⟨ht, lt_add_one t⟩
  have hI1 := invI1_of_zero_mode2 (hinfo t ht).2.2 hq₂0 ⟨ht, lt_add_one t⟩; rw [hq₁0] at hI1
  exact ⟨(hinfo t ht).1, (hinfo t ht).2.1, h2, hI1⟩

/-- **Finite-time norm blow-up of Eqs. (16a)–(16b)**: when `0 < Atilde`, `Btilde < 0`, `0 < r₁`,
`‖q₁₀‖ = r₁`, and `1 + 16 * Atilde * Btilde * r₁ ^ 2 < 0`, both `‖q₂ t‖ → ∞` and `‖q₁ t‖ → ∞` as
`t → T_max⁻` for a finite maximal lifespan `T_max > 0`. -/
theorem exists_maximal_envelopeSol_blowup (e : EnvelopeCoeffs) (hA : 0 < e.Atilde)
    (hB : e.Btilde < 0) {q₁₀ : ℂ} {r₁ : ℝ} (hr₁ : 0 < r₁) (hq₁₀ : ‖q₁₀‖ = r₁)
    (hdisc : 1 + 16 * e.Atilde * e.Btilde * r₁ ^ 2 < 0) :
    ∃ T_max > (0 : ℝ), ∃ q₁ q₂ : ℝ → ℂ,
      T_max ≤ 2 / Real.sqrt (-(1 + 16 * e.Atilde * e.Btilde * r₁ ^ 2) / (16 * e.Atilde ^ 2)) +
        2 / Real.sqrt (-(1 + 16 * e.Atilde * e.Btilde * r₁ ^ 2) / (16 * e.Btilde ^ 2 * r₁ ^ 4)) ∧
      ODE.forwardExistenceSet (fun p : ℂ × ℂ ↦ envelopeRHS e p.1 p.2) univ (q₁₀, 0) =
        Ico 0 T_max ∧ ODE.IsForwardODESolIco (fun p : ℂ × ℂ ↦ envelopeRHS e p.1 p.2)
        univ (q₁₀, 0) T_max (fun t ↦ (q₁ t, q₂ t)) ∧ IsEnvelopeSolOn e q₁ q₂ T_max ∧
      q₁ 0 = q₁₀ ∧ q₂ 0 = 0 ∧ (∀ y : ℝ → ℂ × ℂ,
        ODE.IsForwardODESolIco (fun p : ℂ × ℂ ↦ envelopeRHS e p.1 p.2) univ (q₁₀, 0) T_max y →
        EqOn y (fun t ↦ (q₁ t, q₂ t)) (Ico 0 T_max)) ∧
      Tendsto (fun t ↦ ‖q₂ t‖) (𝓝[<] T_max) atTop ∧
      Tendsto (fun t ↦ ‖q₁ t‖) (𝓝[<] T_max) atTop := by
  let L := 2 / Real.sqrt (-(1 + 16 * e.Atilde * e.Btilde * r₁ ^ 2) / (16 * e.Atilde ^ 2)) +
    2 / Real.sqrt (-(1 + 16 * e.Atilde * e.Btilde * r₁ ^ 2) / (16 * e.Btilde ^ 2 * r₁ ^ 4))
  rcases ODE.exists_globalForwardODESol_or_compact_exit isOpen_univ
      (locallyLipschitzOn_envelopeRHS e) (mem_univ (q₁₀, 0)) with
    ⟨x, hx, _⟩ | ⟨T_max, hT_pos, x, hset, hx, huniq, hexit⟩
  · exfalso; linarith [lifespan_le_of_blowup (isEnvelopeSolOn_of_isForwardODESolIco
      (hx.restrict_Ico (by linarith [show 0 ≤ L by positivity] : 0 < L + 1)))
      hA hB (congrArg Prod.snd hx.apply_zero) hr₁ (by simpa [hx.apply_zero] using hq₁₀) hdisc]
  · let q₁ : ℝ → ℂ := fun t ↦ (x t).1; let q₂ : ℝ → ℂ := fun t ↦ (x t).2
    have hsol := isEnvelopeSolOn_of_isForwardODESolIco hx
    have hq₁0 : (x 0).1 = q₁₀ := congrArg Prod.fst hx.apply_zero
    have hq₂0 : (x 0).2 = 0 := congrArg Prod.snd hx.apply_zero
    have hnorm_top := ODE.tendsto_norm_atTop_of_compact_exit fun K hK ↦ hexit K hK (subset_univ _)
    have hinv_ev : ∀ᶠ t in 𝓝[<] T_max,
        (-e.Btilde) * ‖q₁ t‖ ^ 2 = (-e.Btilde) * r₁ ^ 2 + e.Atilde * ‖q₂ t‖ ^ 2 := by
      filter_upwards [Ioo_mem_nhdsLT hT_pos] with t ht
      have hI1 := invI1_of_zero_mode2 hsol hq₂0 (Ioo_subset_Ico_self ht)
      rwa [hq₁0, hq₁₀] at hI1
    have hnegB : 0 < -e.Btilde := neg_pos.mpr hB
    have hq₂_top : Tendsto (fun t ↦ ‖q₂ t‖) (𝓝[<] T_max) atTop := by
      rw [Filter.tendsto_atTop]; intro M
      let Aarg := r₁ ^ 2 + (1 + e.Atilde / (-e.Btilde)) * (max M 0) ^ 2
      filter_upwards [(Filter.tendsto_atTop.mp hnorm_top) (Real.sqrt Aarg + 1), hinv_ev]
        with t htR hI1
      have hsum_sq : ‖x t‖ ^ 2 ≤ ‖q₁ t‖ ^ 2 + ‖q₂ t‖ ^ 2 := by
        change (max ‖q₁ t‖ ‖q₂ t‖) ^ 2 ≤ ‖q₁ t‖ ^ 2 + ‖q₂ t‖ ^ 2
        rcases max_cases ‖q₁ t‖ ‖q₂ t‖ with ⟨hm, _⟩ | ⟨hm, _⟩ <;> rw [hm] <;>
          nlinarith [sq_nonneg ‖q₁ t‖, sq_nonneg ‖q₂ t‖]
      have hR_sq : Aarg < ‖x t‖ ^ 2 := (Real.sq_sqrt (by positivity : 0 ≤ Aarg)) ▸
        pow_lt_pow_left₀ (lt_of_lt_of_le (lt_add_one _) htR) (Real.sqrt_nonneg _) two_ne_zero
      have hmul := mul_lt_mul_of_pos_left (hR_sq.trans_le hsum_sq) hnegB
      rw [show (-e.Btilde) * Aarg = (-e.Btilde) * r₁ ^ 2 + (-e.Btilde + e.Atilde) * (max M 0) ^ 2
        by dsimp only [Aarg]; field_simp [hB.ne]; ring] at hmul
      exact (le_max_left M 0).trans (lt_of_pow_lt_pow_left₀ 2 (norm_nonneg _)
        (lt_of_mul_lt_mul_left (by nlinarith [hmul, hI1]) (by linarith))).le
    have hq₁_top : Tendsto (fun t ↦ ‖q₁ t‖) (𝓝[<] T_max) atTop := by
      rw [Filter.tendsto_atTop]; intro M
      filter_upwards [(Filter.tendsto_atTop.mp hq₂_top)
        (Real.sqrt ((-e.Btilde) / e.Atilde) * max M 0), hinv_ev] with t htM₂ hI1
      have hsq : (-e.Btilde) / e.Atilde * (max M 0) ^ 2 ≤ ‖q₂ t‖ ^ 2 := by
        nlinarith [mul_self_le_mul_self (by positivity) htM₂,
          Real.sq_sqrt (by positivity : 0 ≤ (-e.Btilde) / e.Atilde), sq_nonneg (max M 0)]
      have hle : (-e.Btilde) * (max M 0) ^ 2 ≤ e.Atilde * ‖q₂ t‖ ^ 2 := by
        have := mul_le_mul_of_nonneg_left hsq hA.le; field_simp [hA.ne'] at this ⊢; exact this
      exact (le_max_left M 0).trans (le_of_sq_le_sq (by nlinarith [sq_nonneg r₁]) (norm_nonneg _))
    exact ⟨T_max, hT_pos, q₁, q₂, lifespan_le_of_blowup hsol hA hB hq₂0 hr₁ (by rw [hq₁0, hq₁₀])
      hdisc, hset, hx, hsol, hq₁0, hq₂0, huniq, hq₂_top, hq₁_top⟩
end Papers.arxiv_2212_05644
