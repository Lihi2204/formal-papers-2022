module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Evgeny Bobrov, Boris Chinyaev, Viktor
   Kuznetsov, Dmitrii Minenkov, Daniil Yudakov, "Power Allocation Algorithms for Massive MIMO
   Systems with Multi-Antenna Users", arXiv:2201.08068 (v4), https://arxiv.org/abs/2201.08068.
   Original paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Papers.arxiv_2201_08068.PerAntennaKKT
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Dimension.Finite
import Mathlib.Tactic

/-!
# EESM Spectral Efficiency, KKT Closed-Form Solutions, Algorithm 2, and MCS-$\beta$ Tables

Formalizes Sections 4.2, 4.4, 4.5 (Algorithm 2), Appendices A–B, and Section 3.4 sandwich bounds
of Evgeny Bobrov, Boris Chinyaev, Viktor Kuznetsov, Dmitrii Minenkov, and Daniil Yudakov,
*"Power Allocation Algorithms for Massive MIMO Systems with Multi-Antenna Users"*
(`arXiv:2201.08068v4`).

## Main declarations

- `Papers.arxiv_2201_08068.eesmSumSE`, `Papers.arxiv_2201_08068.eesmTPCLagrangian`,
  `Papers.arxiv_2201_08068.eesmPAPCLagrangian`, `Papers.arxiv_2201_08068.eesmDerivTerm`,
  `Papers.arxiv_2201_08068.hasDerivAt_eesmTPCLagrangian_update`,
  `Papers.arxiv_2201_08068.hasDerivAt_eesmPAPCLagrangian_update`: fixed-$\beta$ EESM sum spectral
  efficiency and exact coordinate partial derivatives of the TPC and PAPC Lagrangians.
- `Papers.arxiv_2201_08068.eesmClosedFormPower`, `Papers.arxiv_2201_08068.eesmInvLagrangeMult`,
  `Papers.arxiv_2201_08068.IsEESMTPCKKT`, `Papers.arxiv_2201_08068.isEESMTPCKKT_iff_closedForm`:
  Appendix B derivations and closed-form TPC EESM KKT equivalence.
- `Papers.arxiv_2201_08068.IsEESMPAPCKKT`,
  `Papers.arxiv_2201_08068.isEESMPAPCKKT_single_active_iff`,
  `Papers.arxiv_2201_08068.eesmIntersectionAlg2`,
  `Papers.arxiv_2201_08068.eesmIntersectionAlg2_isPerAntennaPowerFeasible`:
  PAPC EESM active-set KKT analysis and Algorithm 2 feasibility/hyperplane preservation (reusing
  `mimoActiveGainSubmatrix`, `papcEqualStart`, and `papcRayStep` from `PerAntennaKKT`).
- `Papers.arxiv_2201_08068.McsBetaTable`, `Papers.arxiv_2201_08068.mcsBetaTable1`,
  `Papers.arxiv_2201_08068.mcsBetaTable2`, `Papers.arxiv_2201_08068.mcsBetaIterate`,
  `Papers.arxiv_2201_08068.mcsBetaIterate_mem_Icc`: 3GPP Tables 1–2 and fixed-point SINR
  sandwich bounds.

## Source correspondence

- Sec. 4.2 & App. B (`\label{SE_calc_beta_fixed}`, `\label{eq:func_derivative}`,
  `\label{system_KKT_hard}`, `\label{p_1lambd_QAM_simple}`, `\label{xl_calc}`–`\label{lambd_calc}`,
  `interacttfssample.tex:607-667, 1180-1243`): `eesmLayerSINR`..`isEESMTPCKKT_iff_closedForm`,
  `eesmClosedFormPower_conjugateBase_eq`, `eesmInvLagrangeMult_conjugateBase_eq`.
- Sec. 4.4–4.5 (`\label{system_KKT_hard_2}`, `\label{p_1lambd_QAM}`, `\label{OPT Scheme QAM}`,
  `interacttfssample.tex:744-920`): `eesmPAPCLagrangian`..`eesmIntersectionAlg2`.
- App. A & Sec. 3.4 (`\label{tab:beta}`, `\label{tab:se}`, `interacttfssample.tex:511-525,
  1003-1178`): `McsBetaTable`..`mcsBetaIterate_mem_Icc`.
-/
public section
open scoped BigOperators Matrix
namespace Papers.arxiv_2201_08068
section EESM
variable {K T : ℕ} {L : Fin K → ℕ}
local notation "LayerIdx" => (Σ k : Fin K, Fin (L k))
/-! ### 1. Fixed-$\beta$ EESM Spectral Efficiency and Exact Partial Derivatives -/
/-- Interferenceless per-layer SINR $p_{k,l} / (\|\bm g_{k,l}\|^2 \sigma^2)$. -/
noncomputable def eesmLayerSINR (sigmaSq : ℝ) (gNormSq p : LayerIdx → ℝ) (i : LayerIdx) : ℝ :=
  p i / (gNormSq i * sigmaSq)
theorem eesmLayerSINR_def (sigmaSq : ℝ) (gNormSq p : LayerIdx → ℝ) (i : LayerIdx) :
    eesmLayerSINR sigmaSq gNormSq p i = p i / (gNormSq i * sigmaSq) := by rfl
/-- Per-layer EESM exponential $x_{k,l} = \exp(-p_{k,l}/(\beta_k\sigma^2\|\bm g_{k,l}\|^2))$. -/
noncomputable def eesmExpTerm (beta : Fin K → ℝ) (sigmaSq : ℝ) (gNormSq p : LayerIdx → ℝ)
    (i : LayerIdx) : ℝ := Real.exp (-p i / (beta i.1 * sigmaSq * gNormSq i))
theorem eesmExpTerm_def (beta : Fin K → ℝ) (sigmaSq : ℝ) (gNormSq p : LayerIdx → ℝ)
    (i : LayerIdx) : eesmExpTerm beta sigmaSq gNormSq p i =
      Real.exp (-p i / (beta i.1 * sigmaSq * gNormSq i)) := by rfl
/-- Per-user average exponential term $X_k = \frac{1}{L_k} \sum_{l=1}^{L_k} x_{k,l}$. -/
noncomputable def eesmUserAvg (beta : Fin K → ℝ) (sigmaSq : ℝ) (gNormSq p : LayerIdx → ℝ)
    (k : Fin K) : ℝ := (1 / (L k : ℝ)) * ∑ l, eesmExpTerm beta sigmaSq gNormSq p ⟨k, l⟩
theorem eesmUserAvg_def (beta : Fin K → ℝ) (sigmaSq : ℝ) (gNormSq p : LayerIdx → ℝ)
    (k : Fin K) : eesmUserAvg beta sigmaSq gNormSq p k =
      (1 / (L k : ℝ)) * ∑ l, eesmExpTerm beta sigmaSq gNormSq p ⟨k, l⟩ := by rfl
/-- Natural-log EESM sum spectral efficiency $\sum_k L_k \ln(1 - \beta_k \ln X_k)$. -/
noncomputable def eesmSumSE (beta : Fin K → ℝ) (sigmaSq : ℝ) (gNormSq p : LayerIdx → ℝ) : ℝ :=
  ∑ k, (L k : ℝ) * Real.log (1 - beta k * Real.log (eesmUserAvg beta sigmaSq gNormSq p k))
theorem eesmSumSE_def (beta : Fin K → ℝ) (sigmaSq : ℝ) (gNormSq p : LayerIdx → ℝ) :
    eesmSumSE beta sigmaSq gNormSq p = ∑ k, (L k : ℝ) *
      Real.log (1 - beta k * Real.log (eesmUserAvg beta sigmaSq gNormSq p k)) := by rfl
/-- Total Power Constraint (TPC) Lagrangian for fixed-$\beta$ EESM maximization. -/
noncomputable def eesmTPCLagrangian (W' : Matrix (Fin T) LayerIdx ℂ) (P_tot : ℝ) (beta : Fin K → ℝ)
    (sigmaSq : ℝ) (gNormSq p : LayerIdx → ℝ) (lam : ℝ) : ℝ :=
  -eesmSumSE beta sigmaSq gNormSq p + lam * (mimoTotalPower W' p - P_tot)
theorem eesmTPCLagrangian_def (W' : Matrix (Fin T) LayerIdx ℂ) (P_tot : ℝ) (beta : Fin K → ℝ)
    (sigmaSq : ℝ) (gNormSq p : LayerIdx → ℝ) (lam : ℝ) :
    eesmTPCLagrangian W' P_tot beta sigmaSq gNormSq p lam =
      -eesmSumSE beta sigmaSq gNormSq p + lam * (mimoTotalPower W' p - P_tot) := by rfl
/-- Per-Antenna Power Constraint (PAPC) Lagrangian for fixed-$\beta$ EESM maximization. -/
noncomputable def eesmPAPCLagrangian (W' : Matrix (Fin T) LayerIdx ℂ) (P_tot : ℝ)
    (beta : Fin K → ℝ) (sigmaSq : ℝ) (gNormSq p : LayerIdx → ℝ) (lam : Fin T → ℝ) : ℝ :=
  -eesmSumSE beta sigmaSq gNormSq p + ∑ t, lam t * (mimoAntennaPower W' p t - P_tot / (T : ℝ))
theorem eesmPAPCLagrangian_def (W' : Matrix (Fin T) LayerIdx ℂ) (P_tot : ℝ)
    (beta : Fin K → ℝ) (sigmaSq : ℝ) (gNormSq p : LayerIdx → ℝ) (lam : Fin T → ℝ) :
    eesmPAPCLagrangian W' P_tot beta sigmaSq gNormSq p lam = -eesmSumSE beta sigmaSq gNormSq p +
      ∑ t, lam t * (mimoAntennaPower W' p t - P_tot / (T : ℝ)) := by rfl
/-- Objective derivative term $x_{k,l} / (\sigma^2 \|\bm g_{k,l}\|^2 (1 - \beta_k \ln X_k) X_k)$. -/
noncomputable def eesmDerivTerm (beta : Fin K → ℝ) (sigmaSq : ℝ) (gNormSq p : LayerIdx → ℝ)
    (i : LayerIdx) : ℝ := ((1 / (sigmaSq * gNormSq i)) * eesmExpTerm beta sigmaSq gNormSq p i) /
  ((1 - beta i.1 * Real.log (eesmUserAvg beta sigmaSq gNormSq p i.1)) *
    eesmUserAvg beta sigmaSq gNormSq p i.1)
theorem eesmDerivTerm_def (beta : Fin K → ℝ) (sigmaSq : ℝ) (gNormSq p : LayerIdx → ℝ)
    (i : LayerIdx) : eesmDerivTerm beta sigmaSq gNormSq p i =
      ((1 / (sigmaSq * gNormSq i)) * eesmExpTerm beta sigmaSq gNormSq p i) /
        ((1 - beta i.1 * Real.log (eesmUserAvg beta sigmaSq gNormSq p i.1)) *
          eesmUserAvg beta sigmaSq gNormSq p i.1) := by rfl
/-- Equivalence of `eesmSumSE` with $\sum_k L_k \ln(1 + \mathrm{SINR}^\mathrm{eff})$. -/
theorem eesmSumSE_eq_sum_log_one_add_mimoEffectiveSINRExp (beta : Fin K → ℝ) (sigmaSq : ℝ)
    (gNormSq p : LayerIdx → ℝ) : eesmSumSE beta sigmaSq gNormSq p =
    ∑ k, (L k : ℝ) * Real.log (1 + mimoEffectiveSINRExp (beta k) Finset.univ
      (fun l ↦ eesmLayerSINR sigmaSq gNormSq p ⟨k, l⟩)) := by
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [mimoEffectiveSINRExp_def, eesmUserAvg, Finset.card_univ, Fintype.card_fin]
  have hs : (∑ l : Fin (L k), Real.exp (-eesmLayerSINR sigmaSq gNormSq p ⟨k, l⟩ / beta k)) =
      ∑ l : Fin (L k), eesmExpTerm beta sigmaSq gNormSq p ⟨k, l⟩ :=
    Finset.sum_congr rfl fun l _ ↦ by rw [eesmExpTerm, eesmLayerSINR]; congr 1; ring
  rw [hs]; ring_nf
/-- Conversion $\mathrm{eesmSumSE} = \ln 2 \cdot \mathrm{mimoSpectralEfficiency}$. -/
theorem eesmSumSE_eq_log_two_mul_mimoSpectralEfficiency (beta : Fin K → ℝ) (sigmaSq : ℝ)
    (gNormSq p : LayerIdx → ℝ) : eesmSumSE beta sigmaSq gNormSq p = Real.log 2 *
    mimoSpectralEfficiency L (fun k ↦ mimoEffectiveSINRExp (beta k) Finset.univ
      (fun l ↦ eesmLayerSINR sigmaSq gNormSq p ⟨k, l⟩)) := by
  rw [eesmSumSE_eq_sum_log_one_add_mimoEffectiveSINRExp, mimoSpectralEfficiency_def, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_; rw [Real.logb]
  field_simp [(Real.log_pos (by norm_num : (1 : ℝ) < 2)).ne']
private lemma eesmUserAvg_pos (beta : Fin K → ℝ) (sigmaSq : ℝ) (gNormSq p : LayerIdx → ℝ)
    {k : Fin K} (hLk : 0 < L k) : 0 < eesmUserAvg beta sigmaSq gNormSq p k := by
  have : Nonempty (Fin (L k)) := ⟨⟨0, hLk⟩⟩
  exact mul_pos (one_div_pos.mpr (Nat.cast_pos.mpr hLk))
    (Finset.sum_pos (fun _ _ ↦ Real.exp_pos _) Finset.univ_nonempty)
private lemma one_sub_beta_log_eesmUserAvg_pos {beta : Fin K → ℝ} {sigmaSq : ℝ}
    {gNormSq p : LayerIdx → ℝ} {k : Fin K} (hLk : 0 < L k) (hbeta : 0 < beta k)
    (hsigma : 0 < sigmaSq) (hg : ∀ l, 0 < gNormSq ⟨k, l⟩) (hp : ∀ l, 0 < p ⟨k, l⟩) :
    0 < 1 - beta k * Real.log (eesmUserAvg beta sigmaSq gNormSq p k) := by
  have : Nonempty (Fin (L k)) := ⟨⟨0, hLk⟩⟩; have hLk_pos : (0 : ℝ) < L k := Nat.cast_pos.mpr hLk
  have hs : ∑ l : Fin (L k), eesmExpTerm beta sigmaSq gNormSq p ⟨k, l⟩ < ∑ _ : Fin (L k), (1 : ℝ) :=
    Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty fun l _ ↦ Real.exp_lt_one_iff.mpr <|
      div_neg_of_neg_of_pos (neg_neg_of_pos (hp l)) (mul_pos (mul_pos hbeta hsigma) (hg l))
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one] at hs
  have hm := mul_lt_mul_of_pos_left hs (one_div_pos.mpr hLk_pos)
  rw [one_div_mul_cancel hLk_pos.ne'] at hm
  nlinarith [Real.log_neg (eesmUserAvg_pos beta sigmaSq gNormSq p hLk) hm]
private lemma hasDerivAt_sum_update_ite {α : Type*} [Fintype α] (f : α → ℝ → ℝ) (a : α) (x₀ d : ℝ)
    (ha : HasDerivAt (f a) d x₀) (hne : ∀ b ≠ a, ∀ x, f b x = f b x₀) :
    HasDerivAt (fun x ↦ ∑ b, f b x) d x₀ := by
  classical
  have hs : HasDerivAt (fun x ↦ ∑ b, f b x) (∑ b : α, if b = a then d else 0) x₀ := by
    refine HasDerivAt.fun_sum fun b _ ↦ ?_; by_cases hb : b = a
    · subst hb; simpa using ha
    · rw [funext (hne b hb)]; simp only [hb, ↓reduceIte]; exact hasDerivAt_const _ _
  simpa using hs
private lemma hasDerivAt_eesmSumSE_update (beta : Fin K → ℝ) (sigmaSq : ℝ)
    (gNormSq p : LayerIdx → ℝ) (k : Fin K) (l : Fin (L k)) (hLk : 0 < L k) (hbeta : 0 < beta k)
    (hsigma : 0 < sigmaSq) (hg : ∀ j, 0 < gNormSq ⟨k, j⟩) (hp : ∀ j, 0 < p ⟨k, j⟩) :
    HasDerivAt (fun x ↦ eesmSumSE beta sigmaSq gNormSq (Function.update p ⟨k, l⟩ x))
      (eesmDerivTerm beta sigmaSq gNormSq p ⟨k, l⟩) (p ⟨k, l⟩) := by
  classical
  have hX_pos := eesmUserAvg_pos beta sigmaSq gNormSq p hLk
  have hD_pos := one_sub_beta_log_eesmUserAvg_pos hLk hbeta hsigma hg hp
  let c := beta k * sigmaSq * gNormSq ⟨k, l⟩
  let dExp := eesmExpTerm beta sigmaSq gNormSq p ⟨k, l⟩ * (-1 / c)
  have hExp : HasDerivAt (fun x ↦ eesmExpTerm beta sigmaSq gNormSq (Function.update p ⟨k, l⟩ x)
      ⟨k, l⟩) dExp (p ⟨k, l⟩) := by
    simpa [eesmExpTerm, dExp, c] using (((hasDerivAt_id (p ⟨k, l⟩)).neg).div_const c).exp
  have hne_l : ∀ j ≠ l, (⟨k, j⟩ : LayerIdx) ≠ ⟨k, l⟩ :=
    fun _ hj h ↦ hj (eq_of_heq (Sigma.mk.inj_iff.mp h).2)
  have hAvg : HasDerivAt (fun x ↦ eesmUserAvg beta sigmaSq gNormSq (Function.update p ⟨k, l⟩ x) k)
      ((1 / (L k : ℝ)) * dExp) (p ⟨k, l⟩) := (hasDerivAt_sum_update_ite
    (fun j x ↦ eesmExpTerm beta sigmaSq gNormSq (Function.update p ⟨k, l⟩ x) ⟨k, j⟩) l (p ⟨k, l⟩)
    dExp hExp fun j hj x ↦ by simp [eesmExpTerm, Function.update_of_ne (hne_l j hj)]).const_mul _
  have hAt : eesmUserAvg beta sigmaSq gNormSq (Function.update p ⟨k, l⟩ (p ⟨k, l⟩)) k =
      eesmUserAvg beta sigmaSq gNormSq p k := by simp
  have hLogX := hAvg.log (by rw [hAt]; exact hX_pos.ne'); rw [hAt] at hLogX
  have hTerm := ((hLogX.const_mul (beta k)).const_sub 1 |>.log
    (by rw [hAt]; exact hD_pos.ne')).const_mul (L k : ℝ); rw [hAt] at hTerm
  refine (hasDerivAt_sum_update_ite (fun k' x ↦ (L k' : ℝ) * Real.log (1 - beta k' *
      Real.log (eesmUserAvg beta sigmaSq gNormSq (Function.update p ⟨k, l⟩ x) k'))) k (p ⟨k, l⟩) _
    hTerm fun k' hk' x ↦ ?_).congr_deriv ?_
  · simp [eesmUserAvg, eesmExpTerm, show ∀ j, (⟨k', j⟩ : LayerIdx) ≠ ⟨k, l⟩ from
      fun _ h ↦ hk' (congrArg Sigma.fst h)]
  · dsimp only [eesmDerivTerm, dExp, c]; have hLk_ne : (L k : ℝ) ≠ 0 := (Nat.cast_pos.mpr hLk).ne'
    field_simp [hLk_ne, hbeta.ne', hsigma.ne', (hg l).ne', hX_pos.ne', hD_pos.ne']
private lemma hasDerivAt_linear_update {ι : Type*} [Fintype ι] [DecidableEq ι] (a p : ι → ℝ)
    (c d : ℝ) (i : ι) : HasDerivAt (fun x ↦ c * ((∑ j, a j * Function.update p i x j) - d))
      (c * a i) (p i) := by
  simpa [sub_eq_add_neg] using ((hasDerivAt_sum_update_ite (fun j x ↦ a j * Function.update p i x j)
    i (p i) (a i) (by simpa using (hasDerivAt_id (p i)).const_mul (a i))
    fun j hj x ↦ by simp [Function.update_of_ne hj]).add (hasDerivAt_const (p i) (-d))).const_mul c
/-- Exact coordinate partial derivative of the TPC EESM Lagrangian with respect to $p_{k,l}$. -/
theorem hasDerivAt_eesmTPCLagrangian_update (W' : Matrix (Fin T) LayerIdx ℂ) (P_tot : ℝ)
    (beta : Fin K → ℝ) (sigmaSq : ℝ) (gNormSq p : LayerIdx → ℝ) (lam : ℝ) (k : Fin K)
    (l : Fin (L k)) (hLk : 0 < L k) (hbeta : 0 < beta k) (hsigma : 0 < sigmaSq)
    (hg : ∀ j, 0 < gNormSq ⟨k, j⟩) (hp : ∀ j, 0 < p ⟨k, j⟩) :
    HasDerivAt (fun x ↦ eesmTPCLagrangian W' P_tot beta sigmaSq gNormSq
        (Function.update p ⟨k, l⟩ x) lam)
      (-eesmDerivTerm beta sigmaSq gNormSq p ⟨k, l⟩ + lam * mimoColNormSq W' ⟨k, l⟩)
      (p ⟨k, l⟩) := by
  classical
  exact (hasDerivAt_eesmSumSE_update beta sigmaSq gNormSq p k l hLk hbeta hsigma hg hp).neg.add
    (by simpa [mimoTotalPower_def] using hasDerivAt_linear_update (mimoColNormSq W') p lam P_tot _)
/-- Exact coordinate partial derivative of the PAPC EESM Lagrangian with respect to $p_{k,l}$. -/
theorem hasDerivAt_eesmPAPCLagrangian_update (W' : Matrix (Fin T) LayerIdx ℂ) (P_tot : ℝ)
    (beta : Fin K → ℝ) (sigmaSq : ℝ) (gNormSq p : LayerIdx → ℝ) (lam : Fin T → ℝ) (k : Fin K)
    (l : Fin (L k)) (hLk : 0 < L k) (hbeta : 0 < beta k) (hsigma : 0 < sigmaSq)
    (hg : ∀ j, 0 < gNormSq ⟨k, j⟩) (hp : ∀ j, 0 < p ⟨k, j⟩) :
    HasDerivAt (fun x ↦ eesmPAPCLagrangian W' P_tot beta sigmaSq gNormSq
        (Function.update p ⟨k, l⟩ x) lam)
      (-eesmDerivTerm beta sigmaSq gNormSq p ⟨k, l⟩ + ∑ t, lam t * Complex.normSq (W' t ⟨k, l⟩))
      (p ⟨k, l⟩) := by
  classical
  refine (hasDerivAt_eesmSumSE_update beta sigmaSq gNormSq p k l hLk hbeta hsigma hg hp).neg.add
    (HasDerivAt.fun_sum fun t _ ↦ ?_)
  simpa [mimoAntennaPower_def] using
    hasDerivAt_linear_update (fun j ↦ Complex.normSq (W' t j)) p (lam t) (P_tot / (T : ℝ)) ⟨k, l⟩
/-! ### 2. Closed-Form EESM KKT Solution -/
/-- Per-layer logarithmic weight shift $f_{k,l}$. -/
noncomputable def eesmWeightShift (beta : Fin K → ℝ) (gNormSq w : LayerIdx → ℝ) (i : LayerIdx) :
    ℝ := beta i.1 * Real.log ((gNormSq i * w i) /
  ((1 / (L i.1 : ℝ)) * ∑ v, gNormSq ⟨i.1, v⟩ * w ⟨i.1, v⟩)) + 1
theorem eesmWeightShift_def (beta : Fin K → ℝ) (gNormSq w : LayerIdx → ℝ) (i : LayerIdx) :
    eesmWeightShift beta gNormSq w i = beta i.1 * Real.log ((gNormSq i * w i) /
      ((1 / (L i.1 : ℝ)) * ∑ v, gNormSq ⟨i.1, v⟩ * w ⟨i.1, v⟩)) + 1 := by rfl
/-- Closed-form inverse Lagrange multiplier $\lambda^{-1}$ for $\sum_v w_v p_v = P$. -/
noncomputable def eesmInvLagrangeMult (P_bound : ℝ) (beta : Fin K → ℝ) (sigmaSq : ℝ)
    (gNormSq w : LayerIdx → ℝ) : ℝ := P_bound / (Fintype.card LayerIdx : ℝ) +
  (1 / (Fintype.card LayerIdx : ℝ)) *
    ∑ v, sigmaSq * gNormSq v * w v * eesmWeightShift beta gNormSq w v
theorem eesmInvLagrangeMult_def (P_bound : ℝ) (beta : Fin K → ℝ) (sigmaSq : ℝ)
    (gNormSq w : LayerIdx → ℝ) : eesmInvLagrangeMult P_bound beta sigmaSq gNormSq w =
      P_bound / (Fintype.card LayerIdx : ℝ) + (1 / (Fintype.card LayerIdx : ℝ)) *
        ∑ v, sigmaSq * gNormSq v * w v * eesmWeightShift beta gNormSq w v := by rfl
/-- Closed-form EESM KKT power allocation for $\sum_v w_v p_v = P_{\mathrm{bound}}$. -/
noncomputable def eesmClosedFormPower (P_bound : ℝ) (beta : Fin K → ℝ) (sigmaSq : ℝ)
    (gNormSq w : LayerIdx → ℝ) (i : LayerIdx) : ℝ := sigmaSq * gNormSq i *
  ((P_bound / (sigmaSq * (Fintype.card LayerIdx : ℝ)) + (1 / (Fintype.card LayerIdx : ℝ)) *
    ∑ v, gNormSq v * w v * eesmWeightShift beta gNormSq w v) /
    ((1 / (L i.1 : ℝ)) * ∑ v, gNormSq ⟨i.1, v⟩ * w ⟨i.1, v⟩) - eesmWeightShift beta gNormSq w i)
theorem eesmClosedFormPower_def (P_bound : ℝ) (beta : Fin K → ℝ) (sigmaSq : ℝ)
    (gNormSq w : LayerIdx → ℝ) (i : LayerIdx) :
    eesmClosedFormPower P_bound beta sigmaSq gNormSq w i =
      sigmaSq * gNormSq i * ((P_bound / (sigmaSq * (Fintype.card LayerIdx : ℝ)) +
        (1 / (Fintype.card LayerIdx : ℝ)) *
          ∑ v, gNormSq v * w v * eesmWeightShift beta gNormSq w v) /
        ((1 / (L i.1 : ℝ)) * ∑ v, gNormSq ⟨i.1, v⟩ * w ⟨i.1, v⟩) -
          eesmWeightShift beta gNormSq w i) := by rfl
private lemma eesm_sum_weighted_linear (sigmaSq : ℝ)
    (gNormSq w f p : LayerIdx → ℝ) (c : ℝ) (hL : ∀ k, 0 < L k) (hg : ∀ i, 0 < gNormSq i)
    (hw : ∀ i, 0 < w i) (hp : ∀ i, p i = sigmaSq * gNormSq i *
      (c / ((1 / (L i.1 : ℝ)) * ∑ v, gNormSq ⟨i.1, v⟩ * w ⟨i.1, v⟩) - f i)) :
    ∑ i, w i * p i = sigmaSq * c * (Fintype.card LayerIdx : ℝ) -
      sigmaSq * ∑ v, gNormSq v * w v * f v := by
  have hLtot : (Fintype.card LayerIdx : ℝ) = ∑ k : Fin K, (L k : ℝ) := by
    simp [Fintype.card_sigma, Nat.cast_sum]
  rw [Fintype.sum_sigma]
  have hu : ∀ k : Fin K, ∑ l, w ⟨k, l⟩ * p ⟨k, l⟩ = sigmaSq * c * (L k : ℝ) -
      sigmaSq * ∑ l, gNormSq ⟨k, l⟩ * w ⟨k, l⟩ * f ⟨k, l⟩ := fun k ↦ by
    have : Nonempty (Fin (L k)) := ⟨⟨0, hL k⟩⟩; let S_k : ℝ := ∑ v, gNormSq ⟨k, v⟩ * w ⟨k, v⟩
    have hSk_ne : S_k ≠ 0 :=
      (Finset.sum_pos (fun v _ ↦ mul_pos (hg ⟨k, v⟩) (hw ⟨k, v⟩)) Finset.univ_nonempty).ne'
    have ht : ∀ l, w ⟨k, l⟩ * p ⟨k, l⟩ = sigmaSq * (c / ((1 / (L k : ℝ)) * S_k)) *
        (gNormSq ⟨k, l⟩ * w ⟨k, l⟩) - sigmaSq * (gNormSq ⟨k, l⟩ * w ⟨k, l⟩ * f ⟨k, l⟩) :=
      fun l ↦ by rw [hp ⟨k, l⟩]; dsimp only [S_k]; ring
    simp_rw [ht, Finset.sum_sub_distrib, ← Finset.mul_sum]; dsimp only [S_k] at hSk_ne ⊢
    field_simp [(Nat.cast_pos.mpr (hL k)).ne', hSk_ne]
  simp_rw [hu, Finset.sum_sub_distrib, ← Finset.mul_sum, ← hLtot, Fintype.sum_sigma]
/-- Exact weighted sum identity $\sum_v w_v p_v = P_{\mathrm{bound}}$ for `eesmClosedFormPower`. -/
theorem sum_mul_eesmClosedFormPower [Nonempty LayerIdx] (P_bound : ℝ) (beta : Fin K → ℝ)
    (sigmaSq : ℝ) (gNormSq w : LayerIdx → ℝ) (hL : ∀ k, 0 < L k) (hsigma : 0 < sigmaSq)
    (hg : ∀ i, 0 < gNormSq i) (hw : ∀ i, 0 < w i) :
    ∑ i, w i * eesmClosedFormPower P_bound beta sigmaSq gNormSq w i = P_bound := by
  rw [eesm_sum_weighted_linear sigmaSq gNormSq w (eesmWeightShift beta gNormSq w)
    (eesmClosedFormPower P_bound beta sigmaSq gNormSq w) _ hL hg hw (fun _ ↦ rfl)]
  field_simp [(Nat.cast_pos.mpr Fintype.card_pos).ne', hsigma.ne']; ring
/-- Solving single-constraint stationarity `eesmDerivTerm = lam * w i` for `x_i = eesmExpTerm`. -/
theorem eesmExpTerm_eq_of_stationarity {beta : Fin K → ℝ} {sigmaSq : ℝ} {gNormSq p w : LayerIdx → ℝ}
    {lam : ℝ} {k : Fin K} {l : Fin (L k)} (hLk : 0 < L k) (hbeta : 0 < beta k)
    (hsigma : 0 < sigmaSq) (hg : ∀ j, 0 < gNormSq ⟨k, j⟩) (hp : ∀ j, 0 < p ⟨k, j⟩)
    (hstat : -eesmDerivTerm beta sigmaSq gNormSq p ⟨k, l⟩ + lam * w ⟨k, l⟩ = 0) :
    eesmExpTerm beta sigmaSq gNormSq p ⟨k, l⟩ =
      (1 - beta k * Real.log (eesmUserAvg beta sigmaSq gNormSq p k)) *
        eesmUserAvg beta sigmaSq gNormSq p k * (sigmaSq * gNormSq ⟨k, l⟩ * lam * w ⟨k, l⟩) := by
  have h1 := (div_eq_iff (mul_ne_zero (one_sub_beta_log_eesmUserAvg_pos hLk hbeta hsigma hg hp).ne'
      (eesmUserAvg_pos beta sigmaSq gNormSq p hLk).ne')).mp
    (show eesmDerivTerm beta sigmaSq gNormSq p ⟨k, l⟩ = lam * w ⟨k, l⟩ by linarith)
  rw [one_div, mul_comm (sigmaSq * gNormSq ⟨k, l⟩)⁻¹, ← div_eq_mul_inv,
    div_eq_iff (mul_pos hsigma (hg l)).ne'] at h1; linarith
/-- Averaged per-user stationarity identity summing $x_{k,l}$ over $l \in \mathcal{L}_k$. -/
theorem eesmUserAvg_eq_of_stationarity {beta : Fin K → ℝ} {sigmaSq : ℝ} {gNormSq p w : LayerIdx → ℝ}
    {lam : ℝ} {k : Fin K} (hLk : 0 < L k) (hbeta : 0 < beta k) (hsigma : 0 < sigmaSq)
    (hg : ∀ j, 0 < gNormSq ⟨k, j⟩) (hp : ∀ j, 0 < p ⟨k, j⟩)
    (hstat : ∀ l, -eesmDerivTerm beta sigmaSq gNormSq p ⟨k, l⟩ + lam * w ⟨k, l⟩ = 0) :
    eesmUserAvg beta sigmaSq gNormSq p k =
      (1 - beta k * Real.log (eesmUserAvg beta sigmaSq gNormSq p k)) *
        eesmUserAvg beta sigmaSq gNormSq p k *
        ((1 / (L k : ℝ)) * ∑ l, sigmaSq * gNormSq ⟨k, l⟩ * lam * w ⟨k, l⟩) := by
  change (1 / (L k : ℝ)) * ∑ l, eesmExpTerm beta sigmaSq gNormSq p ⟨k, l⟩ = _
  simp_rw [eesmExpTerm_eq_of_stationarity hLk hbeta hsigma hg hp (hstat _), ← Finset.mul_sum]; ring
private lemma eesm_lam_pos_of_stationarity {beta : Fin K → ℝ} {sigmaSq : ℝ}
    {gNormSq p w : LayerIdx → ℝ} {lam : ℝ} {k : Fin K} (l : Fin (L k)) (hLk : 0 < L k)
    (hbeta : 0 < beta k) (hsigma : 0 < sigmaSq) (hg : ∀ j, 0 < gNormSq ⟨k, j⟩)
    (hp : ∀ j, 0 < p ⟨k, j⟩) (hw : 0 < w ⟨k, l⟩)
    (hstat : -eesmDerivTerm beta sigmaSq gNormSq p ⟨k, l⟩ + lam * w ⟨k, l⟩ = 0) : 0 < lam := by
  have hxl := eesmExpTerm_eq_of_stationarity hLk hbeta hsigma hg hp hstat
  have hfac := mul_pos (mul_pos (one_sub_beta_log_eesmUserAvg_pos hLk hbeta hsigma hg hp)
    (eesmUserAvg_pos beta sigmaSq gNormSq p hLk)) (mul_pos (mul_pos hsigma (hg l)) hw)
  have hexp : 0 < eesmExpTerm beta sigmaSq gNormSq p ⟨k, l⟩ := Real.exp_pos _
  nlinarith
private lemma sum_sigmaSq_lam (sigmaSq lam : ℝ) (gNormSq w : LayerIdx → ℝ) (k : Fin K) :
    (∑ v, sigmaSq * gNormSq ⟨k, v⟩ * lam * w ⟨k, v⟩) =
      sigmaSq * lam * ∑ v, gNormSq ⟨k, v⟩ * w ⟨k, v⟩ := by
  rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
/-- Per-layer ratio identity $x_{k,l} / X_k$ under stationarity. -/
theorem eesmExpTerm_div_eesmUserAvg_eq {beta : Fin K → ℝ} {sigmaSq : ℝ} {gNormSq p w : LayerIdx → ℝ}
    {lam : ℝ} {k : Fin K} (l : Fin (L k)) (hLk : 0 < L k) (hbeta : 0 < beta k)
    (hsigma : 0 < sigmaSq) (hg : ∀ j, 0 < gNormSq ⟨k, j⟩) (hp : ∀ j, 0 < p ⟨k, j⟩)
    (hw : ∀ j, 0 < w ⟨k, j⟩)
    (hstat : ∀ j, -eesmDerivTerm beta sigmaSq gNormSq p ⟨k, j⟩ + lam * w ⟨k, j⟩ = 0) :
    eesmExpTerm beta sigmaSq gNormSq p ⟨k, l⟩ / eesmUserAvg beta sigmaSq gNormSq p k =
      (gNormSq ⟨k, l⟩ * w ⟨k, l⟩) / ((1 / (L k : ℝ)) * ∑ v, gNormSq ⟨k, v⟩ * w ⟨k, v⟩) := by
  have : Nonempty (Fin (L k)) := ⟨⟨0, hLk⟩⟩
  have hX_pos := eesmUserAvg_pos beta sigmaSq gNormSq p hLk
  have hlam_pos := eesm_lam_pos_of_stationarity l hLk hbeta hsigma hg hp (hw l) (hstat l)
  have hDM : (1 - beta k * Real.log (eesmUserAvg beta sigmaSq gNormSq p k)) *
      ((1 / (L k : ℝ)) * (sigmaSq * lam * ∑ v, gNormSq ⟨k, v⟩ * w ⟨k, v⟩)) = 1 :=
    mul_left_cancel₀ hX_pos.ne' (by linarith [sum_sigmaSq_lam sigmaSq lam gNormSq w k ▸
      eesmUserAvg_eq_of_stationarity hLk hbeta hsigma hg hp hstat])
  have hSk_pos := Finset.sum_pos (fun v _ ↦ mul_pos (hg v) (hw v)) Finset.univ_nonempty
  rw [eesmExpTerm_eq_of_stationarity hLk hbeta hsigma hg hp (hstat l),
    (eq_div_iff (by positivity)).mpr hDM]
  field_simp [hX_pos.ne', (Nat.cast_pos.mpr hLk).ne', hsigma.ne', hlam_pos.ne', hSk_pos.ne']
/-- Exponential formula for the user average $X_k$ in terms of $\lambda$ under stationarity. -/
theorem eesmUserAvg_eq_exp_of_stationarity {beta : Fin K → ℝ} {sigmaSq : ℝ}
    {gNormSq p w : LayerIdx → ℝ} {lam : ℝ} {k : Fin K} (hLk : 0 < L k) (hbeta : 0 < beta k)
    (hsigma : 0 < sigmaSq) (hg : ∀ j, 0 < gNormSq ⟨k, j⟩) (hp : ∀ j, 0 < p ⟨k, j⟩)
    (hw : ∀ j, 0 < w ⟨k, j⟩)
    (hstat : ∀ j, -eesmDerivTerm beta sigmaSq gNormSq p ⟨k, j⟩ + lam * w ⟨k, j⟩ = 0) :
    eesmUserAvg beta sigmaSq gNormSq p k = Real.exp (1 / beta k - 1 / (beta k *
      ((1 / (L k : ℝ)) * ∑ l, sigmaSq * gNormSq ⟨k, l⟩ * lam * w ⟨k, l⟩))) := by
  have : Nonempty (Fin (L k)) := ⟨⟨0, hLk⟩⟩
  have hX_pos := eesmUserAvg_pos beta sigmaSq gNormSq p hLk
  have hlam_pos := eesm_lam_pos_of_stationarity ⟨0, hLk⟩ hLk hbeta hsigma hg hp
    (hw ⟨0, hLk⟩) (hstat ⟨0, hLk⟩)
  set M := (1 / (L k : ℝ)) * ∑ l, sigmaSq * gNormSq ⟨k, l⟩ * lam * w ⟨k, l⟩
  have hM_pos : 0 < M := mul_pos (one_div_pos.mpr (Nat.cast_pos.mpr hLk))
    (Finset.sum_pos (fun l _ ↦ mul_pos (mul_pos (mul_pos hsigma (hg l)) hlam_pos) (hw l))
      Finset.univ_nonempty)
  have hDM : (1 - beta k * Real.log (eesmUserAvg beta sigmaSq gNormSq p k)) * M = 1 :=
    mul_left_cancel₀ hX_pos.ne'
      (by linarith [eesmUserAvg_eq_of_stationarity hLk hbeta hsigma hg hp hstat])
  have hlog : Real.log (eesmUserAvg beta sigmaSq gNormSq p k) = 1 / beta k - 1 / (beta k * M) := by
    field_simp [hbeta.ne', hM_pos.ne']; linarith
  rw [← hlog, Real.exp_log hX_pos]
private theorem eesm_single_constraint_kkt_iff [Nonempty LayerIdx] (P_bound : ℝ) (beta : Fin K → ℝ)
    (sigmaSq : ℝ) (gNormSq w p : LayerIdx → ℝ) (lam : ℝ) (hL : ∀ k, 0 < L k)
    (hbeta : ∀ k, 0 < beta k) (hsigma : 0 < sigmaSq) (hg : ∀ i, 0 < gNormSq i)
    (hw : ∀ i, 0 < w i) (hp : ∀ i, 0 < p i) :
    ((∀ i, -eesmDerivTerm beta sigmaSq gNormSq p i + lam * w i = 0) ∧
      (∑ i, w i * p i ≤ P_bound) ∧ lam * (∑ i, w i * p i - P_bound) = 0 ∧ 0 ≤ lam) ↔
      (p = eesmClosedFormPower P_bound beta sigmaSq gNormSq w ∧
        lam = (eesmInvLagrangeMult P_bound beta sigmaSq gNormSq w)⁻¹ ∧ 0 < lam) := by
  let L_tot : ℝ := (Fintype.card LayerIdx : ℝ)
  have hLtot_ne : L_tot ≠ 0 := (Nat.cast_pos.mpr Fintype.card_pos).ne'
  have hsum_all : (∑ v, sigmaSq * gNormSq v * w v * eesmWeightShift beta gNormSq w v) =
      sigmaSq * ∑ v, gNormSq v * w v * eesmWeightShift beta gNormSq w v := by
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
  constructor
  · rintro ⟨hstat, _, hcomp, _⟩; obtain ⟨i₀⟩ := ‹Nonempty LayerIdx›
    have hlam_pos := eesm_lam_pos_of_stationarity i₀.2 (hL i₀.1) (hbeta i₀.1) hsigma
      (fun j ↦ hg ⟨i₀.1, j⟩) (fun j ↦ hp ⟨i₀.1, j⟩) (hw i₀) (hstat i₀)
    have htight := sub_eq_zero.mp ((mul_eq_zero.mp hcomp).resolve_left hlam_pos.ne')
    have hp_lam : ∀ i : LayerIdx, p i = sigmaSq * gNormSq i * ((lam⁻¹ / sigmaSq) /
        ((1 / (L i.1 : ℝ)) * ∑ v, gNormSq ⟨i.1, v⟩ * w ⟨i.1, v⟩) -
          eesmWeightShift beta gNormSq w i) := fun ⟨k, l⟩ ↦ by
      have : Nonempty (Fin (L k)) := ⟨⟨0, hL k⟩⟩
      have hratio := eesmExpTerm_div_eesmUserAvg_eq l (hL k) (hbeta k) hsigma
        (fun j ↦ hg ⟨k, j⟩) (fun j ↦ hp ⟨k, j⟩) (fun j ↦ hw ⟨k, j⟩) (fun j ↦ hstat ⟨k, j⟩)
      have hXk := eesmUserAvg_eq_exp_of_stationarity (hL k) (hbeta k) hsigma
        (fun j ↦ hg ⟨k, j⟩) (fun j ↦ hp ⟨k, j⟩) (fun j ↦ hw ⟨k, j⟩) (fun j ↦ hstat ⟨k, j⟩)
      have hX_pos := eesmUserAvg_pos beta sigmaSq gNormSq p (hL k)
      have hSk_pos := Finset.sum_pos (fun v _ ↦ mul_pos (hg ⟨k, v⟩) (hw ⟨k, v⟩))
        Finset.univ_nonempty
      have hr_pos := div_pos (mul_pos (hg ⟨k, l⟩) (hw ⟨k, l⟩))
        (mul_pos (one_div_pos.mpr (Nat.cast_pos.mpr (hL k))) hSk_pos)
      have hlog := congrArg Real.log (show eesmExpTerm beta sigmaSq gNormSq p ⟨k, l⟩ =
          eesmUserAvg beta sigmaSq gNormSq p k * ((gNormSq ⟨k, l⟩ * w ⟨k, l⟩) /
            ((1 / (L k : ℝ)) * ∑ v, gNormSq ⟨k, v⟩ * w ⟨k, v⟩)) by
        rw [← hratio, mul_div_cancel₀ _ hX_pos.ne'])
      rw [eesmExpTerm, Real.log_exp, Real.log_mul hX_pos.ne' hr_pos.ne', hXk, Real.log_exp,
        sum_sigmaSq_lam] at hlog; rw [eesmWeightShift]
      field_simp [(hbeta k).ne', hsigma.ne', (hg ⟨k, l⟩).ne',
        (Nat.cast_pos.mpr (hL k)).ne', hlam_pos.ne', hSk_pos.ne'] at hlog ⊢; linarith
    have hP := eesm_sum_weighted_linear sigmaSq gNormSq w (eesmWeightShift beta gNormSq w) p
      (lam⁻¹ / sigmaSq) hL hg hw hp_lam
    have hlam_inv : lam⁻¹ = eesmInvLagrangeMult P_bound beta sigmaSq gNormSq w := by
      rw [htight] at hP; dsimp only [eesmInvLagrangeMult]; rw [hsum_all]
      field_simp [hsigma.ne', hLtot_ne, hlam_pos.ne'] at hP ⊢; linarith
    refine ⟨funext fun ⟨k, l⟩ ↦ ?_, by rw [← hlam_inv, inv_inv], hlam_pos⟩
    have : Nonempty (Fin (L k)) := ⟨⟨0, hL k⟩⟩
    rw [hp_lam ⟨k, l⟩, hlam_inv]; dsimp only [eesmInvLagrangeMult, eesmClosedFormPower]
    rw [hsum_all]; field_simp [hsigma.ne', hLtot_ne, (Nat.cast_pos.mpr (hL k)).ne',
      (Finset.sum_pos (fun v _ ↦ mul_pos (hg ⟨k, v⟩) (hw ⟨k, v⟩)) Finset.univ_nonempty).ne']
  · rintro ⟨rfl, rfl, hlam_pos⟩
    have htight := sum_mul_eesmClosedFormPower P_bound beta sigmaSq gNormSq w hL hsigma hg hw
    refine ⟨fun ⟨k, l⟩ ↦ ?_, htight.le, by rw [htight, sub_self, mul_zero], hlam_pos.le⟩
    have : Nonempty (Fin (L k)) := ⟨⟨0, hL k⟩⟩
    have hLk_ne : (L k : ℝ) ≠ 0 := (Nat.cast_pos.mpr (hL k)).ne'
    let M_k : ℝ := (1 / (L k : ℝ)) * ∑ v, gNormSq ⟨k, v⟩ * w ⟨k, v⟩
    have hMk_pos : 0 < M_k := mul_pos (one_div_pos.mpr (Nat.cast_pos.mpr (hL k)))
      (Finset.sum_pos (fun v _ ↦ mul_pos (hg ⟨k, v⟩) (hw ⟨k, v⟩)) Finset.univ_nonempty)
    set invL : ℝ := eesmInvLagrangeMult P_bound beta sigmaSq gNormSq w
    let c : ℝ := (1 - invL / (sigmaSq * M_k)) / beta k
    have hexp : ∀ j, eesmExpTerm beta sigmaSq gNormSq
          (eesmClosedFormPower P_bound beta sigmaSq gNormSq w) ⟨k, j⟩ =
        Real.exp c * ((gNormSq ⟨k, j⟩ * w ⟨k, j⟩) / M_k) := fun j ↦ by
      have harg : -(eesmClosedFormPower P_bound beta sigmaSq gNormSq w ⟨k, j⟩) /
          (beta k * sigmaSq * gNormSq ⟨k, j⟩) =
            c + Real.log ((gNormSq ⟨k, j⟩ * w ⟨k, j⟩) / M_k) := by
        dsimp only [c, invL, eesmInvLagrangeMult]; rw [hsum_all]
        change -(sigmaSq * gNormSq ⟨k, j⟩ * ((P_bound / (sigmaSq * L_tot) + (1 / L_tot) *
            ∑ v, gNormSq v * w v * eesmWeightShift beta gNormSq w v) / M_k -
          (beta k * Real.log ((gNormSq ⟨k, j⟩ * w ⟨k, j⟩) / M_k) + 1))) /
          (beta k * sigmaSq * gNormSq ⟨k, j⟩) = _
        field_simp [(hbeta k).ne', hsigma.ne', (hg ⟨k, j⟩).ne', hMk_pos.ne', hLtot_ne]; ring
      rw [eesmExpTerm, harg, Real.exp_add,
        Real.exp_log (div_pos (mul_pos (hg ⟨k, j⟩) (hw ⟨k, j⟩)) hMk_pos)]
    have hX_eq : eesmUserAvg beta sigmaSq gNormSq
          (eesmClosedFormPower P_bound beta sigmaSq gNormSq w) k = Real.exp c := by
      rw [eesmUserAvg]; simp_rw [hexp, ← Finset.mul_sum, ← Finset.sum_div]
      have hsum_eq : (∑ j, gNormSq ⟨k, j⟩ * w ⟨k, j⟩) / M_k = (L k : ℝ) := by
        rw [div_eq_iff hMk_pos.ne']; dsimp only [M_k]; field_simp [hLk_ne]
      rw [hsum_eq]; field_simp [hLk_ne]
    have hden : 1 - beta k * c = invL / (sigmaSq * M_k) := by
      dsimp only [c]; field_simp [(hbeta k).ne', hsigma.ne', hMk_pos.ne']; ring
    dsimp only [eesmDerivTerm]; rw [hexp l, hX_eq, Real.log_exp, hden]
    field_simp [hsigma.ne', (hg ⟨k, l⟩).ne', hMk_pos.ne', (inv_pos.mp hlam_pos).ne',
      (Real.exp_pos c).ne']; ring
/-- TPC EESM KKT system: stationarity, total power feasibility, slackness, and nonnegativity. -/
def IsEESMTPCKKT (W' : Matrix (Fin T) LayerIdx ℂ) (P_tot : ℝ) (beta : Fin K → ℝ) (sigmaSq : ℝ)
    (gNormSq p : LayerIdx → ℝ) (lam : ℝ) : Prop :=
  (∀ i, -eesmDerivTerm beta sigmaSq gNormSq p i + lam * mimoColNormSq W' i = 0) ∧
    mimoTotalPower W' p ≤ P_tot ∧ lam * (mimoTotalPower W' p - P_tot) = 0 ∧ 0 ≤ lam
/-- Definitional expansion of `IsEESMTPCKKT`. -/
@[simp, grind =] theorem isEESMTPCKKT_iff (W' : Matrix (Fin T) LayerIdx ℂ) (P_tot : ℝ)
    (beta : Fin K → ℝ) (sigmaSq : ℝ) (gNormSq p : LayerIdx → ℝ) (lam : ℝ) :
    IsEESMTPCKKT W' P_tot beta sigmaSq gNormSq p lam ↔
      (∀ i, -eesmDerivTerm beta sigmaSq gNormSq p i + lam * mimoColNormSq W' i = 0) ∧
        mimoTotalPower W' p ≤ P_tot ∧ lam * (mimoTotalPower W' p - P_tot) = 0 ∧ 0 ≤ lam := by rfl
/-- Closed-form inverse Lagrange multiplier identity for any positive TPC EESM KKT solution. -/
theorem eesmInvLagrangeMult_eq_of_kkt [Nonempty LayerIdx] (W' : Matrix (Fin T) LayerIdx ℂ)
    (P_tot : ℝ) (beta : Fin K → ℝ) (sigmaSq : ℝ) (gNormSq p : LayerIdx → ℝ) (lam : ℝ)
    (hL : ∀ k, 0 < L k) (hbeta : ∀ k, 0 < beta k) (hsigma : 0 < sigmaSq) (hg : ∀ i, 0 < gNormSq i)
    (hW : ∀ i, 0 < mimoColNormSq W' i) (hp : ∀ i, 0 < p i)
    (hKKT : IsEESMTPCKKT W' P_tot beta sigmaSq gNormSq p lam) :
    lam⁻¹ = eesmInvLagrangeMult P_tot beta sigmaSq gNormSq (mimoColNormSq W') := by
  have h := (eesm_single_constraint_kkt_iff P_tot beta sigmaSq gNormSq (mimoColNormSq W') p lam
    hL hbeta hsigma hg hW hp).mp (by simpa [isEESMTPCKKT_iff, mimoTotalPower_def] using hKKT)
  rw [h.2.1, inv_inv]
/-- Bidirectional characterization of the TPC EESM KKT system in closed form. -/
theorem isEESMTPCKKT_iff_closedForm [Nonempty LayerIdx] (W' : Matrix (Fin T) LayerIdx ℂ) (P_tot : ℝ)
    (beta : Fin K → ℝ) (sigmaSq : ℝ) (gNormSq p : LayerIdx → ℝ) (lam : ℝ) (hL : ∀ k, 0 < L k)
    (hbeta : ∀ k, 0 < beta k) (hsigma : 0 < sigmaSq) (hg : ∀ i, 0 < gNormSq i)
    (hW : ∀ i, 0 < mimoColNormSq W' i) (hp : ∀ i, 0 < p i) :
    IsEESMTPCKKT W' P_tot beta sigmaSq gNormSq p lam ↔
      p = eesmClosedFormPower P_tot beta sigmaSq gNormSq (mimoColNormSq W') ∧
        lam = (eesmInvLagrangeMult P_tot beta sigmaSq gNormSq (mimoColNormSq W'))⁻¹ ∧ 0 < lam := by
  simpa [isEESMTPCKKT_iff, mimoTotalPower_def] using eesm_single_constraint_kkt_iff P_tot beta
    sigmaSq gNormSq (mimoColNormSq W') p lam hL hbeta hsigma hg hW hp
/-- Specialization of `eesmClosedFormPower` to unscaled Conjugate Detection rows $s_{k,l}^{-2}$. -/
theorem eesmClosedFormPower_conjugateBase_eq {R : Fin K → ℕ} (d : MimoChannelDecomposition K T R)
    (hLR : ∀ k, L k ≤ R k) (P_bound : ℝ) (beta : Fin K → ℝ) (sigmaSq : ℝ) (w : LayerIdx → ℝ)
    (i : LayerIdx) : eesmClosedFormPower P_bound beta sigmaSq
      (fun j ↦ mimoVecNormSq ((d.user j.1).conjugateBase (hLR j.1) j.2)) w i =
    eesmClosedFormPower P_bound beta sigmaSq
      (fun j ↦ ((d.user j.1).s (Fin.castLE (hLR j.1) j.2))⁻¹ ^ 2) w i := by
  congr 1; funext ⟨k, l⟩; rw [(d.user k).mimoVecNormSq_conjugateBase_row, one_div, inv_pow]
/-- Specialization of `eesmInvLagrangeMult` to unscaled Conjugate Detection rows $s_{k,l}^{-2}$. -/
theorem eesmInvLagrangeMult_conjugateBase_eq {R : Fin K → ℕ} (d : MimoChannelDecomposition K T R)
    (hLR : ∀ k, L k ≤ R k) (P_bound : ℝ) (beta : Fin K → ℝ) (sigmaSq : ℝ) (w : LayerIdx → ℝ) :
    eesmInvLagrangeMult P_bound beta sigmaSq
      (fun j ↦ mimoVecNormSq ((d.user j.1).conjugateBase (hLR j.1) j.2)) w =
    eesmInvLagrangeMult P_bound beta sigmaSq
      (fun j ↦ ((d.user j.1).s (Fin.castLE (hLR j.1) j.2))⁻¹ ^ 2) w := by
  congr 1; funext ⟨k, l⟩; rw [(d.user k).mimoVecNormSq_conjugateBase_row, one_div, inv_pow]
/-! ### 3. PAPC EESM KKT System and Active-Set Analysis -/
/-- PAPC EESM KKT system: stationarity, per-antenna feasibility, slackness, and nonnegativity. -/
def IsEESMPAPCKKT (W' : Matrix (Fin T) LayerIdx ℂ) (P_tot : ℝ) (beta : Fin K → ℝ) (sigmaSq : ℝ)
    (gNormSq p : LayerIdx → ℝ) (lam : Fin T → ℝ) : Prop :=
  (∀ i, -eesmDerivTerm beta sigmaSq gNormSq p i + ∑ t, lam t * Complex.normSq (W' t i) = 0) ∧
    (∀ t, mimoAntennaPower W' p t ≤ P_tot / (T : ℝ)) ∧
    (∀ t, lam t * (mimoAntennaPower W' p t - P_tot / (T : ℝ)) = 0) ∧ (∀ t, 0 ≤ lam t)
/-- Definitional expansion of `IsEESMPAPCKKT`. -/
@[simp, grind =] theorem isEESMPAPCKKT_iff (W' : Matrix (Fin T) LayerIdx ℂ) (P_tot : ℝ)
    (beta : Fin K → ℝ) (sigmaSq : ℝ) (gNormSq p : LayerIdx → ℝ) (lam : Fin T → ℝ) :
    IsEESMPAPCKKT W' P_tot beta sigmaSq gNormSq p lam ↔
      (∀ i, -eesmDerivTerm beta sigmaSq gNormSq p i + ∑ t, lam t * Complex.normSq (W' t i) = 0) ∧
        (∀ t, mimoAntennaPower W' p t ≤ P_tot / (T : ℝ)) ∧
        (∀ t, lam t * (mimoAntennaPower W' p t - P_tot / (T : ℝ)) = 0) ∧ (∀ t, 0 ≤ lam t) := by rfl
/-- Inconsistency of PAPC EESM KKT on `S` when $(P/T)\bm 1_S \notin \mathrm{range}(\bm A_S)$. -/
theorem eesmPAPCKKT_inconsistent_of_not_mem_range (W' : Matrix (Fin T) LayerIdx ℂ) (P_tot : ℝ)
    (beta : Fin K → ℝ) (sigmaSq : ℝ) (gNormSq : LayerIdx → ℝ) (S : Finset (Fin T))
    (hNotMem : (fun _ : S ↦ P_tot / (T : ℝ)) ∉
      LinearMap.range (mimoActiveGainSubmatrix W' S).mulVecLin) :
    ¬ ∃ p lam, IsEESMPAPCKKT W' P_tot beta sigmaSq gNormSq p lam ∧ (∀ t ∈ S, lam t ≠ 0) := by
  rintro ⟨p, lam, hKKT, hSupp⟩; apply hNotMem; refine ⟨p, ?_⟩; ext ⟨t, ht⟩
  have hcomp := ((isEESMPAPCKKT_iff W' P_tot beta sigmaSq gNormSq p lam).mp hKKT).2.2.1 t
  simpa [Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct, mimoActiveGainSubmatrix_apply,
    mimoAntennaPower_def] using sub_eq_zero.mp ((mul_eq_zero.mp hcomp).resolve_left (hSupp t ht))
/-- Dimension obstruction for overdetermined active sets ($|S| > L$). -/
theorem eesmActiveGainSubmatrix_range_ne_top_of_card_gt (W' : Matrix (Fin T) LayerIdx ℂ)
    (S : Finset (Fin T)) (hgt : Fintype.card LayerIdx < S.card) :
    LinearMap.range (mimoActiveGainSubmatrix W' S).mulVecLin ≠ ⊤ := by
  intro htop
  have h1 := LinearMap.finrank_range_add_finrank_ker (mimoActiveGainSubmatrix W' S).mulVecLin
  rw [htop, finrank_top, Module.finrank_fintype_fun_eq_card, Fintype.card_coe,
    Module.finrank_fintype_fun_eq_card] at h1; omega
/-- Square invertible active-set uniqueness when $\bm A_S$ is invertible via $e : S \simeq L$. -/
theorem eesmPAPCKKT_existsUnique_active_eq_of_isUnit_det (W' : Matrix (Fin T) LayerIdx ℂ)
    (P_tot : ℝ) (beta : Fin K → ℝ) (sigmaSq : ℝ) (gNormSq : LayerIdx → ℝ) (S : Finset (Fin T))
    (e : S ≃ LayerIdx)
    (hDet : IsUnit ((mimoActiveGainSubmatrix W' S).reindex e (Equiv.refl _)).det) :
    (∃! p : LayerIdx → ℝ, ∀ t ∈ S, mimoAntennaPower W' p t = P_tot / (T : ℝ)) ∧
      ∀ p₁ p₂ lam₁ lam₂, IsEESMPAPCKKT W' P_tot beta sigmaSq gNormSq p₁ lam₁ →
        (∀ t ∈ S, lam₁ t ≠ 0) → IsEESMPAPCKKT W' P_tot beta sigmaSq gNormSq p₂ lam₂ →
        (∀ t ∈ S, lam₂ t ≠ 0) → p₁ = p₂ := by
  let B : Matrix LayerIdx LayerIdx ℝ := (mimoActiveGainSubmatrix W' S).reindex e (Equiv.refl _)
  have hmul : ∀ p i, (B *ᵥ p) i = mimoAntennaPower W' p (e.symm i).1 := fun p i ↦ by
    simp [B, Matrix.mulVec, dotProduct, mimoAntennaPower_def, mimoActiveGainSubmatrix_apply]
  have hUniq : ∃! p : LayerIdx → ℝ, ∀ t ∈ S, mimoAntennaPower W' p t = P_tot / (T : ℝ) := by
    refine ⟨B⁻¹ *ᵥ (fun _ ↦ P_tot / (T : ℝ)), fun t ht ↦ ?_, fun p hp ↦ ?_⟩
    · have h1 := hmul (B⁻¹ *ᵥ (fun _ ↦ P_tot / (T : ℝ))) (e ⟨t, ht⟩)
      simp only [Equiv.symm_apply_apply] at h1
      rw [← h1, Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv B hDet, Matrix.one_mulVec]
    · have hBp : B *ᵥ p = fun _ ↦ P_tot / (T : ℝ) :=
        funext fun i ↦ (hmul p i).trans (hp (e.symm i).1 (e.symm i).2)
      rw [← hBp, Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul B hDet, Matrix.one_mulVec]
  refine ⟨hUniq, fun p₁ p₂ lam₁ lam₂ hK₁ hS₁ hK₂ hS₂ ↦ hUniq.unique
    (fun t ht ↦ sub_eq_zero.mp ((mul_eq_zero.mp (((isEESMPAPCKKT_iff W' P_tot beta sigmaSq gNormSq
      p₁ lam₁).mp hK₁).2.2.1 t)).resolve_left (hS₁ t ht)))
    (fun t ht ↦ sub_eq_zero.mp ((mul_eq_zero.mp (((isEESMPAPCKKT_iff W' P_tot beta sigmaSq gNormSq
      p₂ lam₂).mp hK₂).2.2.1 t)).resolve_left (hS₂ t ht)))⟩
/-- Active-set reduction on `T'` when multipliers vanish outside `T'` and are nonzero inside. -/
theorem isEESMPAPCKKT_iff_active_set (W' : Matrix (Fin T) LayerIdx ℂ) (P_tot : ℝ)
    (beta : Fin K → ℝ) (sigmaSq : ℝ) (gNormSq p : LayerIdx → ℝ) (lam : Fin T → ℝ)
    (T' : Finset (Fin T)) (hZeroOut : ∀ t, t ∉ T' → lam t = 0) (hNzIn : ∀ t ∈ T', lam t ≠ 0) :
    IsEESMPAPCKKT W' P_tot beta sigmaSq gNormSq p lam ↔
      (∀ i, -eesmDerivTerm beta sigmaSq gNormSq p i +
          ∑ t ∈ T', lam t * Complex.normSq (W' t i) = 0) ∧
        (∀ t ∈ T', mimoAntennaPower W' p t = P_tot / (T : ℝ)) ∧
        (∀ t, t ∉ T' → mimoAntennaPower W' p t ≤ P_tot / (T : ℝ)) ∧ (∀ t ∈ T', 0 ≤ lam t) := by
  have hsum : ∀ i, ∑ t, lam t * Complex.normSq (W' t i) =
      ∑ t ∈ T', lam t * Complex.normSq (W' t i) := fun i ↦ by
    rw [← Finset.sum_subset (Finset.subset_univ T')]; intro t _ ht; rw [hZeroOut t ht, zero_mul]
  simp_rw [isEESMPAPCKKT_iff, hsum]; refine ⟨fun ⟨hs, hf, hc, hn⟩ ↦
    ⟨hs, fun t ht ↦ sub_eq_zero.mp ((mul_eq_zero.mp (hc t)).resolve_left (hNzIn t ht)),
      fun t _ ↦ hf t, fun t _ ↦ hn t⟩, fun ⟨hs, heq, hle, hnn⟩ ↦
    ⟨hs, fun t ↦ if ht : t ∈ T' then (heq t ht).le else hle t ht,
      fun t ↦ if ht : t ∈ T' then by rw [heq t ht, sub_self, mul_zero]
        else by rw [hZeroOut t ht, zero_mul],
      fun t ↦ if ht : t ∈ T' then hnn t ht else by rw [hZeroOut t ht]⟩⟩
/-- Single-active-antenna equivalence ($|S| = 1$) with closed-form PAPC allocation on `i₀`. -/
theorem isEESMPAPCKKT_single_active_iff [Nonempty LayerIdx] (W' : Matrix (Fin T) LayerIdx ℂ)
    (P_tot : ℝ) (beta : Fin K → ℝ) (sigmaSq : ℝ) (gNormSq p : LayerIdx → ℝ) (lam : Fin T → ℝ)
    (i₀ : Fin T) (hZeroOut : ∀ t, t ≠ i₀ → lam t = 0) (hL : ∀ k, 0 < L k) (hbeta : ∀ k, 0 < beta k)
    (hsigma : 0 < sigmaSq) (hg : ∀ i, 0 < gNormSq i) (hWi : ∀ i, W' i₀ i ≠ 0) (hp : ∀ i, 0 < p i) :
    IsEESMPAPCKKT W' P_tot beta sigmaSq gNormSq p lam ↔
      p = eesmClosedFormPower (P_tot / (T : ℝ)) beta sigmaSq gNormSq
            (fun v ↦ Complex.normSq (W' i₀ v)) ∧
        lam i₀ = (eesmInvLagrangeMult (P_tot / (T : ℝ)) beta sigmaSq gNormSq
            (fun v ↦ Complex.normSq (W' i₀ v)))⁻¹ ∧
        0 < lam i₀ ∧ (∀ t, t ≠ i₀ → mimoAntennaPower W' p t ≤ P_tot / (T : ℝ)) := by
  have hw : ∀ i, 0 < Complex.normSq (W' i₀ i) := fun i ↦ Complex.normSq_pos.mpr (hWi i)
  have hsum : ∀ i, ∑ t, lam t * Complex.normSq (W' t i) = lam i₀ * Complex.normSq (W' i₀ i) :=
    fun i ↦ Finset.sum_eq_single i₀ (fun t _ ht ↦ by rw [hZeroOut t ht, zero_mul])
      (fun hi ↦ absurd (Finset.mem_univ i₀) hi)
  have hcore := eesm_single_constraint_kkt_iff (P_tot / (T : ℝ)) beta sigmaSq gNormSq
    (fun v ↦ Complex.normSq (W' i₀ v)) p (lam i₀) hL hbeta hsigma hg hw hp
  rw [isEESMPAPCKKT_iff]; refine ⟨fun ⟨hstat, hfeas, hcomp, hnn⟩ ↦ ?_,
    fun ⟨hpEq, hlamEq, hlamPos, hother⟩ ↦ ?_⟩
  · obtain ⟨hpEq, hlamEq, hlamPos⟩ := hcore.mp ⟨fun i ↦ by simpa [hsum i] using hstat i,
      by simpa [mimoAntennaPower_def] using hfeas i₀,
      by simpa [mimoAntennaPower_def] using hcomp i₀, hnn i₀⟩
    exact ⟨hpEq, hlamEq, hlamPos, fun t _ ↦ hfeas t⟩
  · obtain ⟨hstat, hle, hcomp, hnn⟩ := hcore.mpr ⟨hpEq, hlamEq, hlamPos⟩
    exact ⟨fun i ↦ by simpa [hsum i] using hstat i,
      fun t ↦ if ht : t = i₀ then by subst ht; simpa [mimoAntennaPower_def] using hle
        else hother t ht,
      fun t ↦ if ht : t = i₀ then by subst ht; simpa [mimoAntennaPower_def] using hcomp
        else by rw [hZeroOut t ht, zero_mul],
      fun t ↦ if ht : t = i₀ then by subst ht; exact hnn else by rw [hZeroOut t ht]⟩
/-! ### 4. Heuristic Intersection Method for EESM -/
/-- Heuristic intersection method for fixed-$\beta$ EESM starting from `p₁` on hyperplane `i₀`. -/
noncomputable def eesmIntersectionAlg2 (W' : Matrix (Fin T) LayerIdx ℂ) (P_tot : ℝ)
    (beta : Fin K → ℝ) (sigmaSq : ℝ) (gNormSq p₁ : LayerIdx → ℝ) (i₀ : Fin T) : LayerIdx → ℝ := by
  classical
  let p₂ := eesmClosedFormPower (P_tot / (T : ℝ)) beta sigmaSq gNormSq
    (fun v ↦ Complex.normSq (W' i₀ v))
  exact if ∃ v, p₂ v ≤ 0 then p₁ else if IsPerAntennaPowerFeasible W' p₂ P_tot then p₂
    else fun v ↦ p₁ v + papcRayStep W' P_tot p₁ p₂ * (p₂ v - p₁ v)
theorem eesmIntersectionAlg2_def (W' : Matrix (Fin T) LayerIdx ℂ) (P_tot : ℝ) (beta : Fin K → ℝ)
    (sigmaSq : ℝ) (gNormSq p₁ : LayerIdx → ℝ) (i₀ : Fin T) :
    eesmIntersectionAlg2 W' P_tot beta sigmaSq gNormSq p₁ i₀ = by
      classical
      let p₂ := eesmClosedFormPower (P_tot / (T : ℝ)) beta sigmaSq gNormSq
        (fun v ↦ Complex.normSq (W' i₀ v))
      exact if ∃ v, p₂ v ≤ 0 then p₁ else if IsPerAntennaPowerFeasible W' p₂ P_tot then p₂
        else fun v ↦ p₁ v + papcRayStep W' P_tot p₁ p₂ * (p₂ v - p₁ v) := by rfl
/-- Guaranteed PAPC feasibility and hyperplane preservation of `eesmIntersectionAlg2`. -/
theorem eesmIntersectionAlg2_isPerAntennaPowerFeasible [Nonempty LayerIdx]
    (W' : Matrix (Fin T) LayerIdx ℂ) (P_tot : ℝ) (beta : Fin K → ℝ) (sigmaSq : ℝ)
    (gNormSq p₁ : LayerIdx → ℝ) (i₀ : Fin T) (hL : ∀ k, 0 < L k) (hsigma : 0 < sigmaSq)
    (hg : ∀ i, 0 < gNormSq i) (hWi : ∀ i, W' i₀ i ≠ 0) (hp₁ : IsPerAntennaPowerFeasible W' p₁ P_tot)
    (hOn : mimoAntennaPower W' p₁ i₀ = P_tot / (T : ℝ)) :
    IsPerAntennaPowerFeasible W' (eesmIntersectionAlg2 W' P_tot beta sigmaSq gNormSq p₁ i₀) P_tot ∧
      mimoAntennaPower W' (eesmIntersectionAlg2 W' P_tot beta sigmaSq gNormSq p₁ i₀) i₀ =
        P_tot / (T : ℝ) := by
  classical
  let p₂ := eesmClosedFormPower (P_tot / (T : ℝ)) beta sigmaSq gNormSq
    (fun v ↦ Complex.normSq (W' i₀ v))
  have hp₂_on : mimoAntennaPower W' p₂ i₀ = P_tot / (T : ℝ) := by
    rw [mimoAntennaPower_def]
    exact sum_mul_eesmClosedFormPower _ _ _ _ _ hL hsigma hg fun i ↦ Complex.normSq_pos.mpr (hWi i)
  dsimp only [eesmIntersectionAlg2]; split_ifs with hNeg hFeas
  · exact ⟨hp₁, hOn⟩
  · exact ⟨hFeas, hp₂_on⟩
  · push Not at hNeg
    obtain ⟨hp₁_pos, hp₁_ant⟩ := (isPerAntennaPowerFeasible_iff W' p₁ P_tot).mp hp₁
    let V := Finset.univ.filter fun t : Fin T ↦ P_tot / (T : ℝ) < mimoAntennaPower W' p₂ t
    have hV : V.Nonempty := by
      by_contra hEmp; apply hFeas; rw [isPerAntennaPowerFeasible_iff]; refine ⟨hNeg, fun t ↦ ?_⟩
      by_contra! hlt; exact hEmp ⟨t, Finset.mem_filter.mpr ⟨Finset.mem_univ t, hlt⟩⟩
    set α := papcRayStep W' P_tot p₁ p₂
    have hα_eq : α = V.inf' hV fun t ↦ (P_tot / (T : ℝ) - mimoAntennaPower W' p₁ t) /
        (mimoAntennaPower W' p₂ t - mimoAntennaPower W' p₁ t) := by
      simp [α, papcRayStep_def, V, hV]
    have hα_nn : 0 ≤ α := by
      rw [hα_eq, Finset.le_inf'_iff]; intro t ht
      exact div_nonneg (sub_nonneg.mpr (hp₁_ant t))
        (by linarith [(Finset.mem_filter.mp ht).2, hp₁_ant t])
    have hα_le1 : α ≤ 1 := by
      obtain ⟨t₀, ht₀⟩ := hV; rw [hα_eq]; refine (Finset.inf'_le _ ht₀).trans ?_
      exact ((div_lt_one (by linarith [(Finset.mem_filter.mp ht₀).2, hp₁_ant t₀])).mpr
        (by linarith [(Finset.mem_filter.mp ht₀).2])).le
    have hLine : ∀ t, mimoAntennaPower W' (fun v ↦ p₁ v + α * (p₂ v - p₁ v)) t =
        (1 - α) * mimoAntennaPower W' p₁ t + α * mimoAntennaPower W' p₂ t := fun t ↦ by
      simp only [mimoAntennaPower_def, Finset.mul_sum, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun _ _ ↦ by ring
    refine ⟨(isPerAntennaPowerFeasible_iff W' _ P_tot).mpr ⟨fun v ↦ ?_, fun t ↦ ?_⟩,
      by rw [hLine i₀, hOn, hp₂_on]; ring⟩
    · rcases eq_or_lt_of_le hα_nn with h0 | _
      · rw [← h0]; linarith [hp₁_pos v]
      · nlinarith [hp₁_pos v, hNeg v, hα_le1]
    · rw [hLine t]; by_cases ht : t ∈ V
      · linarith [(le_div_iff₀ (by linarith [(Finset.mem_filter.mp ht).2, hp₁_ant t])).mp
          (hα_eq ▸ Finset.inf'_le _ ht)]
      · have hp₂_le : mimoAntennaPower W' p₂ t ≤ P_tot / (T : ℝ) := by
          by_contra! hlt; exact ht (Finset.mem_filter.mpr ⟨Finset.mem_univ t, hlt⟩)
        nlinarith [hp₁_ant t, hp₂_le, hα_nn, hα_le1]
end EESM
/-! ### 5. 3GPP MCS-$\beta$ Tables, Fixed-Point Iteration, and EESM Sandwich Bounds -/
/-- 3GPP 28-entry MCS lookup pairing $\beta(m) > 0$ and $\mathrm{SE}(m) > 0$. -/
structure McsBetaTable where
  /-- EESM calibration parameter $\beta(m)$ for $m \in \{0, \dots, 27\}$. -/
  betaVal : Fin 28 → ℝ
  /-- Reference spectral efficiency $\mathrm{SE}(m)$ for $m \in \{0, \dots, 27\}$. -/
  seVal : Fin 28 → ℝ
  /-- Strict positivity $\beta(m) > 0$. -/
  betaVal_pos : ∀ m : Fin 28, 0 < betaVal m
  /-- Strict positivity $\mathrm{SE}(m) > 0$. -/
  seVal_pos : ∀ m : Fin 28, 0 < seVal m
  /-- Monotonicity of $\beta$. -/
  betaVal_mono : Monotone betaVal
  /-- Monotonicity of $\mathrm{SE}$. -/
  seVal_mono : Monotone seVal
/-- First 3GPP MCS-$\beta$ / SE lookup structure. -/
noncomputable def mcsBetaTable1 : McsBetaTable where
  betaVal m := (![160, 161, 163, 165, 167, 170, 173, 176, 179, 182, 397, 427, 471, 516, 566, 616,
    650, 995, 1097, 1292, 1496, 1706, 1933, 2185, 2451, 2714, 2994, 3205] m : ℝ) / 100
  seVal m := (![2344, 3066, 3770, 4902, 6016, 7402, 8770, 10273, 11758, 13262, 13281, 14766, 16953,
    19141, 21602, 24063, 25703, 27305, 30293, 33223, 36094, 39023, 42129, 45234, 48164, 51152,
    53320, 55547] m : ℝ) / 10000
  betaVal_pos m := by fin_cases m <;> norm_num
  seVal_pos m := by fin_cases m <;> norm_num
  betaVal_mono := Fin.monotone_iff_le_succ.mpr fun m ↦ by fin_cases m <;> norm_num
  seVal_mono := Fin.monotone_iff_le_succ.mpr fun m ↦ by fin_cases m <;> norm_num
/-- Second 3GPP MCS-$\beta$ / SE lookup structure. -/
noncomputable def mcsBetaTable2 : McsBetaTable where
  betaVal m := (![160, 163, 167, 173, 179, 427, 471, 516, 566, 616, 650, 1097, 1292, 1496, 1706,
    1933, 2185, 2451, 2714, 2994, 5648, 6500, 7858, 9248, 10627, 11874, 12636, 13254] m : ℝ) / 100
  seVal m := (![2344, 3770, 6016, 8770, 11758, 14766, 16953, 19141, 21602, 24063, 25703, 27305,
    30293, 33223, 36094, 39023, 42129, 45234, 48164, 51152, 53320, 55547, 58906, 62266, 65703,
    69141, 71602, 74063] m : ℝ) / 10000
  betaVal_pos m := by fin_cases m <;> norm_num
  seVal_pos m := by fin_cases m <;> norm_num
  betaVal_mono := Fin.monotone_iff_le_succ.mpr fun m ↦ by fin_cases m <;> norm_num
  seVal_mono := Fin.monotone_iff_le_succ.mpr fun m ↦ by fin_cases m <;> norm_num
/-- Highest MCS index supported by `sinrEff` via $\mathrm{SE}(m) \le \log_2(1 + x)$. -/
noncomputable def McsBetaTable.selectMCS (tbl : McsBetaTable) (sinrEff : ℝ) : Fin 28 := by
  classical
  let A := Finset.univ.filter fun m : Fin 28 ↦ tbl.seVal m ≤ Real.logb 2 (1 + sinrEff)
  exact if hA : A.Nonempty then A.max' hA else 0
theorem McsBetaTable.selectMCS_def (tbl : McsBetaTable) (sinrEff : ℝ) :
    tbl.selectMCS sinrEff = by
      classical
      let A := Finset.univ.filter fun m : Fin 28 ↦ tbl.seVal m ≤ Real.logb 2 (1 + sinrEff)
      exact if hA : A.Nonempty then A.max' hA else 0 := by rfl
/-- One fixed-point step updating the effective SINR estimate using $\beta(\mathrm{MCS})$. -/
noncomputable def mcsBetaIterStep {ιL : Type*} (tbl : McsBetaTable) (layers : Finset ιL)
    (sinr : ιL → ℝ) (sinrEff : ℝ) : ℝ :=
  mimoEffectiveSINRExp (tbl.betaVal (tbl.selectMCS sinrEff)) layers sinr
theorem mcsBetaIterStep_def {ιL : Type*} (tbl : McsBetaTable) (layers : Finset ιL)
    (sinr : ιL → ℝ) (sinrEff : ℝ) :
    mcsBetaIterStep tbl layers sinr sinrEff =
      mimoEffectiveSINRExp (tbl.betaVal (tbl.selectMCS sinrEff)) layers sinr := by rfl
/-- Multi-step MCS-$\beta$ fixed-point iteration initialized at `mimoEffectiveSINRGeom`. -/
noncomputable def mcsBetaIterate {ιL : Type*} (tbl : McsBetaTable) (layers : Finset ιL)
    (sinr : ιL → ℝ) (n : ℕ) : ℝ :=
  (mcsBetaIterStep tbl layers sinr)^[n] (mimoEffectiveSINRGeom layers sinr)
theorem mcsBetaIterate_def {ιL : Type*} (tbl : McsBetaTable) (layers : Finset ιL)
    (sinr : ιL → ℝ) (n : ℕ) :
    mcsBetaIterate tbl layers sinr n =
      (mcsBetaIterStep tbl layers sinr)^[n] (mimoEffectiveSINRGeom layers sinr) := by rfl
private lemma mimoEffectiveSINRExp_const {ιL : Type*} {beta : ℝ} (hbeta : 0 < beta)
    {layers : Finset ιL} (hne : layers.Nonempty) (c : ℝ) :
    mimoEffectiveSINRExp beta layers (fun _ ↦ c) = c := by
  have hc : (layers.card : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Finset.card_ne_zero.mpr hne)
  rw [mimoEffectiveSINRExp_def, Finset.sum_const, nsmul_eq_mul, ← mul_assoc,
    one_div_mul_cancel hc, one_mul, Real.log_exp]; field_simp [hbeta.ne']
private lemma mimoEffectiveSINRExp_mono {ιL : Type*} {beta : ℝ} (hbeta : 0 < beta)
    {layers : Finset ιL} (hne : layers.Nonempty) {f g : ιL → ℝ} (hfg : ∀ l ∈ layers, f l ≤ g l) :
    mimoEffectiveSINRExp beta layers f ≤ mimoEffectiveSINRExp beta layers g := by
  rw [mimoEffectiveSINRExp_def, mimoEffectiveSINRExp_def]
  have hc : (0 : ℝ) < layers.card := Nat.cast_pos.mpr (Finset.card_pos.mpr hne)
  have hs : ∑ l ∈ layers, Real.exp (-g l / beta) ≤ ∑ l ∈ layers, Real.exp (-f l / beta) :=
    Finset.sum_le_sum fun l hl ↦ Real.exp_le_exp.mpr
      (div_le_div_of_nonneg_right (neg_le_neg (hfg l hl)) hbeta.le)
  have hlog := Real.log_le_log (mul_pos (one_div_pos.mpr hc)
    (Finset.sum_pos (fun _ _ ↦ Real.exp_pos _) hne))
    (mul_le_mul_of_nonneg_left hs (one_div_pos.mpr hc).le)
  nlinarith
/-- Lower sandwich bound: $\min_l \mathrm{SINR}_l \le \mathrm{SINR}^\mathrm{eff}$. -/
theorem mimoEffectiveSINRExp_ge_inf' {ιL : Type*} {beta : ℝ} (hbeta : 0 < beta)
    {layers : Finset ιL} (hne : layers.Nonempty) (sinr : ιL → ℝ) :
    layers.inf' hne sinr ≤ mimoEffectiveSINRExp beta layers sinr := by
  have h := mimoEffectiveSINRExp_mono hbeta hne (f := fun _ ↦ layers.inf' hne sinr) (g := sinr)
    fun l hl ↦ Finset.inf'_le sinr hl
  rwa [mimoEffectiveSINRExp_const hbeta hne] at h
/-- Upper sandwich bound: $\mathrm{SINR}^\mathrm{eff} \le \max_l \mathrm{SINR}_l$. -/
theorem mimoEffectiveSINRExp_le_sup' {ιL : Type*} {beta : ℝ} (hbeta : 0 < beta)
    {layers : Finset ιL} (hne : layers.Nonempty) (sinr : ιL → ℝ) :
    mimoEffectiveSINRExp beta layers sinr ≤ layers.sup' hne sinr := by
  have h := mimoEffectiveSINRExp_mono hbeta hne (f := sinr) (g := fun _ ↦ layers.sup' hne sinr)
    fun l hl ↦ Finset.le_sup' sinr hl
  rwa [mimoEffectiveSINRExp_const hbeta hne] at h
/-- Sandwich bounds on every `mcsBetaIterate` step when all layer SINRs are positive. -/
theorem mcsBetaIterate_mem_Icc {ιL : Type*} (tbl : McsBetaTable) {layers : Finset ιL}
    (hne : layers.Nonempty) {sinr : ιL → ℝ} (hpos : ∀ l ∈ layers, 0 < sinr l) (n : ℕ) :
    layers.inf' hne sinr ≤ mcsBetaIterate tbl layers sinr n ∧
      mcsBetaIterate tbl layers sinr n ≤ layers.sup' hne sinr := by
  cases n with
  | zero =>
    rw [mcsBetaIterate, Function.iterate_zero, id_eq, mimoEffectiveSINRGeom_def]
    have hc := one_div_pos.mpr (Nat.cast_pos.mpr (Finset.card_pos.mpr hne) : (0 : ℝ) < layers.card)
    have hinf_pos : 0 < layers.inf' hne sinr := (Finset.lt_inf'_iff hne).mpr hpos
    have ⟨l₀, hl₀⟩ := hne
    have hsup_pos : 0 < layers.sup' hne sinr := (hpos l₀ hl₀).trans_le (Finset.le_sup' sinr hl₀)
    have hcan : ∀ x : ℝ, 0 < x → (∏ _ ∈ layers, x) ^ (1 / (layers.card : ℝ)) = x := fun x hx ↦ by
      rw [Finset.prod_const, ← Real.rpow_natCast, ← Real.rpow_mul hx.le, one_div,
        mul_inv_cancel₀ (Nat.cast_ne_zero.mpr (Finset.card_ne_zero.mpr hne)), Real.rpow_one]
    exact ⟨hcan _ hinf_pos ▸ Real.rpow_le_rpow (Finset.prod_nonneg fun _ _ ↦ hinf_pos.le)
      (Finset.prod_le_prod₀ (s := layers) (fun _ _ ↦ hinf_pos.le)
        fun l hl ↦ Finset.inf'_le sinr hl) hc.le,
      hcan _ hsup_pos ▸ Real.rpow_le_rpow (Finset.prod_nonneg fun l hl ↦ (hpos l hl).le)
      (Finset.prod_le_prod₀ (s := layers) (fun l hl ↦ (hpos l hl).le)
        fun l hl ↦ Finset.le_sup' sinr hl) hc.le⟩
  | succ m =>
    rw [mcsBetaIterate, Function.iterate_succ_apply', mcsBetaIterStep]
    exact ⟨mimoEffectiveSINRExp_ge_inf' (tbl.betaVal_pos _) hne sinr,
      mimoEffectiveSINRExp_le_sup' (tbl.betaVal_pos _) hne sinr⟩
end Papers.arxiv_2201_08068
