module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hsiao-Wen Yu, Cheng-En Lee, Ruhui Zhang,
   Cheng-Shang Chang, Duan-Shin Lee, "Degree-degree Correlated Low-density Parity-check Codes
   Over a Binary Erasure Channel", arXiv:2211.07085 (v2), https://arxiv.org/abs/2211.07085.
   Original paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.InformationTheory.ChannelCapacity.BinaryErasure
public import Papers.arxiv_2211_07085.DensityEvolution

import Mathlib.Algebra.Order.Ring.Pow
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Decoding Threshold, Area Bound, and Stability in Correlated LDPC Codes (`arXiv:2211.07085v2`)

Maximum tolerable erasure probability $\delta^*$, operational Shannon--Elias BEC converse,
unconditional Area-potential upper bound $\delta^* \le 1 / G$, and stability lower bound
$\delta^* \ge 1 / (d_{c,\max} - 1)$ with step-by-step Appendix B estimates for Hsiao-Wen Yu,
Cheng-En Lee, Ruhui Zhang, Cheng-Shang Chang, and Duan-Shin Lee, *Degree-degree Correlated
Low-density Parity-check Codes Over a Binary Erasure Channel* (`arXiv:2211.07085v2`), formalized
under standard Lean axioms.

## Main declarations

- **Decoding threshold & BEC converse**: `threshold`, `zero_mem_threshold_set`,
  `threshold_nonneg`, `threshold_le_one`, `tendsto_gamma_of_lt_threshold`,
  `not_tendsto_gamma_of_threshold_lt`, `threshold_eq_sSup_Ico`,
  `tendsto_gamma_one_of_tendsto_alpha_zero`, `le_threshold_of_tendsto_alpha_zero`,
  `designRate_eq_sub_div`, `designRate_le_one_sub_of_bec_achievable`,
  `le_inv_normalizedLoad_of_bec_achievable`.
- **Unconditional Area-potential upper bound**: `le_inv_normalizedLoad_of_tendsto_gamma`,
  `threshold_le_inv_normalizedLoad`.
- **Stability theorem, Appendix B & non-vacuity**: `alphaMax`, `betaMax`,
  `beta_le_maxCheckDeg_sub_one_mul_alphaMax`, `betaMax_le_maxCheckDeg_sub_one_mul_alphaMax`,
  `betaMax_le_maxCheckDeg_sub_one_mul_delta`, `alpha_le_pow_mul_alphaMax`,
  `alpha_le_minVarDeg_pow_mul_alphaMax`, `alphaMax_le_minVarDeg_pow_mul_alphaMax`,
  `alphaMax_le_geom`, `tendsto_alpha_zero_of_mul_lt_one`, `tendsto_alpha_zero_of_stability`,
  `inv_maxCheckDeg_sub_one_le_threshold`, `regular36Ensemble`,
  `regular36Ensemble_threshold_bounds`.

## Source correspondence

Anchored to `arXiv2023.tex` (`arXiv:2211.07085v2`), Section III
and Appendix B (`\label{sec:appproof}`, `\label{eq:stab3333}`--`\label{eq:stab8888}`).
-/

public section

namespace Papers.arxiv_2211_07085

open scoped BigOperators Topology
open Filter Finset MeasureTheory

/-! ### 1. Maximum Tolerable Erasure Probability, BEC Converse, and Area Bound -/

private noncomputable def varLin (B : BivariateEdgeEnsemble) (β : ℕ → ℝ) (x : ℕ) : ℝ :=
  ∑ y ∈ B.checkDegs, β y * B.condCheckGivenVar x y

private noncomputable def checkLin (B : BivariateEdgeEnsemble) (α : ℕ → ℝ) (y : ℕ) : ℝ :=
  ∑ x ∈ B.varDegs, α x * B.condVarGivenCheck x y

private lemma checkLin_le_one (B : BivariateEdgeEnsemble) {α : ℕ → ℝ}
    (h1 : ∀ x ∈ B.varDegs, α x ≤ 1) (y : ℕ) : checkLin B α y ≤ 1 :=
  (Finset.sum_le_sum fun x hx ↦ mul_le_of_le_one_left (B.condVarGivenCheck_nonneg x y)
    (h1 x hx)).trans (B.sum_condVarGivenCheck_le_one y)

private lemma varLin_nonneg (B : BivariateEdgeEnsemble) {β : ℕ → ℝ}
    (h0 : ∀ y ∈ B.checkDegs, 0 ≤ β y) (x : ℕ) : 0 ≤ varLin B β x :=
  Finset.sum_nonneg fun y hy ↦ mul_nonneg (h0 y hy) (B.condCheckGivenVar_nonneg x y)

private lemma varLin_le_one (B : BivariateEdgeEnsemble) {β : ℕ → ℝ}
    (h1 : ∀ y ∈ B.checkDegs, β y ≤ 1) (x : ℕ) : varLin B β x ≤ 1 :=
  (Finset.sum_le_sum fun y hy ↦ mul_le_of_le_one_left (B.condCheckGivenVar_nonneg x y)
    (h1 y hy)).trans (B.sum_condCheckGivenVar_le_one x)

private lemma varLin_mono (B : BivariateEdgeEnsemble) {β₁ β₂ : ℕ → ℝ}
    (h : ∀ y ∈ B.checkDegs, β₁ y ≤ β₂ y) (x : ℕ) : varLin B β₁ x ≤ varLin B β₂ x :=
  Finset.sum_le_sum fun y hy ↦ mul_le_mul_of_nonneg_right (h y hy) (B.condCheckGivenVar_nonneg x y)

private lemma tendsto_sum_finset {ι : Type*} (s : Finset ι) {f : ι → ℕ → ℝ} {g : ι → ℝ}
    (hf : ∀ a ∈ s, Tendsto (f a) atTop (𝓝 (g a))) :
    Tendsto (fun i ↦ ∑ a ∈ s, f a i) atTop (𝓝 (∑ a ∈ s, g a)) :=
  s.cons_induction (by simp) (fun a s _ ih h ↦ by
    simp_rw [Finset.sum_cons]
    exact (h a (Finset.mem_cons_self a s)).add (ih fun b hb ↦ h b (Finset.mem_cons_of_mem hb))) hf

/-- Maximum tolerable erasure probability
$\delta^* = \sup\{\delta \in [0, 1] \mid \lim_{i \to \infty} \gamma^{(i)}(\delta) = 1\}$. -/
noncomputable def threshold (B : BivariateEdgeEnsemble) : ℝ :=
  sSup {δ ∈ Set.Icc (0 : ℝ) 1 | Tendsto (gamma B δ) atTop (𝓝 1)}
lemma threshold_def (B : BivariateEdgeEnsemble) :
    threshold B = sSup {δ ∈ Set.Icc (0 : ℝ) 1 | Tendsto (gamma B δ) atTop (𝓝 1)} := by rfl

/-- Zero erasure belongs to the successful-decoding parameter set. -/
theorem zero_mem_threshold_set (B : BivariateEdgeEnsemble) :
    (0 : ℝ) ∈ {δ ∈ Set.Icc (0 : ℝ) 1 | Tendsto (gamma B δ) atTop (𝓝 1)} :=
  ⟨⟨le_rfl, zero_le_one⟩, (show gamma B 0 = fun _ ↦ 1 by
    ext i; rw [gamma_eq_one_sub, zero_mul, sub_zero]) ▸ tendsto_const_nhds⟩

private lemma bddAbove_threshold_set (B : BivariateEdgeEnsemble) :
    BddAbove {δ ∈ Set.Icc (0 : ℝ) 1 | Tendsto (gamma B δ) atTop (𝓝 1)} := ⟨1, fun _ h ↦ h.1.2⟩

/-- Nonnegativity $0 \le \delta^*$ of the decoding threshold. -/
theorem threshold_nonneg (B : BivariateEdgeEnsemble) : 0 ≤ threshold B :=
  le_csSup (bddAbove_threshold_set B) (zero_mem_threshold_set B)
/-- Unit upper bound $\delta^* \le 1$ of the decoding threshold. -/
theorem threshold_le_one (B : BivariateEdgeEnsemble) : threshold B ≤ 1 :=
  csSup_le ⟨0, zero_mem_threshold_set B⟩ fun _ h ↦ h.1.2

private lemma tendsto_gamma_mono (B : BivariateEdgeEnsemble) {δ₁ δ₂ : ℝ}
    (h1 : 0 ≤ δ₁) (h12 : δ₁ ≤ δ₂) (h2 : δ₂ ≤ 1) (ht : Tendsto (gamma B δ₂) atTop (𝓝 1)) :
    Tendsto (gamma B δ₁) atTop (𝓝 1) :=
  tendsto_of_tendsto_of_tendsto_of_le_of_le ht tendsto_const_nhds
    (fun i ↦ gamma_anti_delta B h1 h12 h2 i) (fun i ↦ gamma_le_one B h1 (h12.trans h2) i)

/-- Every $\delta \in [0, \delta^*)$ satisfies $\lim_{i \to \infty} \gamma^{(i)}(\delta) = 1$. -/
theorem tendsto_gamma_of_lt_threshold (B : BivariateEdgeEnsemble) {δ : ℝ}
    (hδ0 : 0 ≤ δ) (hδ : δ < threshold B) : Tendsto (gamma B δ) atTop (𝓝 1) := by
  obtain ⟨δ', ⟨⟨_, hδ'1⟩, ht⟩, hlt⟩ :=
    (lt_csSup_iff (bddAbove_threshold_set B) ⟨0, zero_mem_threshold_set B⟩).mp hδ
  exact tendsto_gamma_mono B hδ0 hlt.le hδ'1 ht

/-- No $\delta \in (\delta^*, 1]$ satisfies $\lim_{i \to \infty} \gamma^{(i)}(\delta) = 1$. -/
theorem not_tendsto_gamma_of_threshold_lt (B : BivariateEdgeEnsemble) {δ : ℝ}
    (hlt : threshold B < δ) (hδ1 : δ ≤ 1) : ¬ Tendsto (gamma B δ) atTop (𝓝 1) := fun ht ↦
  hlt.not_ge (le_csSup (bddAbove_threshold_set B) ⟨⟨(threshold_nonneg B).trans hlt.le, hδ1⟩, ht⟩)

/-- Equivalent sub-interval characterization of the decoding threshold $\delta^*$. -/
theorem threshold_eq_sSup_Ico (B : BivariateEdgeEnsemble) : threshold B =
    sSup {δ ∈ Set.Icc (0 : ℝ) 1 | ∀ δ' ∈ Set.Ico 0 δ, Tendsto (gamma B δ') atTop (𝓝 1)} := by
  refine le_antisymm (csSup_le ⟨0, zero_mem_threshold_set B⟩ fun δ hδ ↦
    le_csSup ⟨1, fun _ h ↦ h.1.2⟩
      ⟨hδ.1, fun δ' hδ' ↦ tendsto_gamma_mono B hδ'.1 hδ'.2.le hδ.1.2 hδ.2⟩) ?_
  refine csSup_le ⟨0, ⟨⟨le_rfl, zero_le_one⟩, fun _ h ↦ (lt_irrefl 0 (h.1.trans_lt h.2)).elim⟩⟩
    fun δ hδ ↦ ?_
  by_contra! hlt
  have hm : (threshold B + δ) / 2 ∈ Set.Ico 0 δ := ⟨by linarith [threshold_nonneg B], by linarith⟩
  have hle : (threshold B + δ) / 2 ≤ threshold B :=
    le_csSup (bddAbove_threshold_set B) ⟨⟨hm.1, hm.2.le.trans hδ.1.2⟩, hδ.2 _ hm⟩
  linarith

/-- Sufficient condition: if $\lim_{i \to \infty} \alpha_x^{(i)} = 0$ on `B.varDegs`, then
$\lim_{i \to \infty} \gamma^{(i)} = 1$. -/
theorem tendsto_gamma_one_of_tendsto_alpha_zero (B : BivariateEdgeEnsemble) {δ : ℝ}
    (hα : ∀ x ∈ B.varDegs, Tendsto (fun i ↦ alpha B δ i x) atTop (𝓝 0)) :
    Tendsto (gamma B δ) atTop (𝓝 1) := by
  have hβ : ∀ y : ℕ, Tendsto (fun i ↦ beta B δ (i + 1) y) atTop (𝓝 0) := fun y ↦ by
    have hsum : Tendsto (fun i ↦ ∑ x ∈ B.varDegs, alpha B δ i x * B.condVarGivenCheck x y)
        atTop (𝓝 0) := by
      simpa only [zero_mul, Finset.sum_const_zero] using
        tendsto_sum_finset B.varDegs fun x hx ↦ (hα x hx).mul_const (B.condVarGivenCheck x y)
    simpa [beta_succ] using (((tendsto_const_nhds (x := (1 : ℝ))).sub hsum).pow (y - 1)).const_sub 1
  have hγx : ∀ x ∈ B.varDegs, Tendsto (fun i ↦ gammaDeg B δ (i + 1) x) atTop (𝓝 1) := fun x hx ↦ by
    have hu : Tendsto (fun i ↦ ∑ y ∈ B.checkDegs, beta B δ (i + 1) y * B.condCheckGivenVar x y)
        atTop (𝓝 0) := by
      simpa only [zero_mul, Finset.sum_const_zero] using
        tendsto_sum_finset B.checkDegs fun y _ ↦ (hβ y).mul_const (B.condCheckGivenVar x y)
    simpa only [gammaDeg_apply, zero_pow (B.varDegs_pos x hx).ne', mul_zero, sub_zero] using
      (hu.pow x).const_mul δ |>.const_sub 1
  have hs := tendsto_sum_finset B.varDegs fun x hx ↦ (hγx x hx).mul_const (B.varNodeDist x)
  exact (tendsto_add_atTop_iff_nat 1).mp
    (by simpa only [gamma_apply, one_mul, B.sum_varNodeDist] using hs)

/-- If $\delta \in [0, 1]$ and $\alpha_x^{(i)}(\delta) \to 0$ on `B.varDegs`, then
$\delta \le \delta^*$. -/
theorem le_threshold_of_tendsto_alpha_zero (B : BivariateEdgeEnsemble) {δ : ℝ}
    (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1)
    (hα : ∀ x ∈ B.varDegs, Tendsto (fun i ↦ alpha B δ i x) atTop (𝓝 0)) : δ ≤ threshold B :=
  le_csSup (bddAbove_threshold_set B) ⟨⟨hδ0, hδ1⟩, tendsto_gamma_one_of_tendsto_alpha_zero B hα⟩

/-- Ensemble design rate identity $1 - 1 / G = (n - m) / n$. -/
theorem designRate_eq_sub_div (E : BipartiteLDPCEnsemble) :
    1 - 1 / E.normalizedLoad = ((E.numVarNodes : ℝ) - E.numCheckNodes) / E.numVarNodes := by
  rw [E.normalizedLoad_def]; field_simp [Nat.cast_ne_zero.mpr E.numVarNodes_pos.ne',
    Nat.cast_ne_zero.mpr E.numCheckNodes_pos.ne']
/-- Operational Shannon--Elias BEC converse for ensemble design rate $1 - 1 / G \le 1 - \delta$. -/
theorem designRate_le_one_sub_of_bec_achievable (E : BipartiteLDPCEnsemble) {δ : ℝ}
    (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1)
    (h : InformationTheory.IsAchievableAvgRate
      (InformationTheory.binaryErasureChannel δ hδ0 hδ1) (1 - 1 / E.normalizedLoad)) :
    1 - 1 / E.normalizedLoad ≤ 1 - δ := by
  simpa [InformationTheory.infoCapacity_binaryErasureChannel δ hδ0 hδ1] using
    (InformationTheory.isLUB_isAchievableAvgRate
      (InformationTheory.binaryErasureChannel δ hδ0 hδ1)).1 h
/-- Operational Shannon--Elias BEC converse bound $\delta \le 1 / G$. -/
theorem le_inv_normalizedLoad_of_bec_achievable (E : BipartiteLDPCEnsemble) {δ : ℝ}
    (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1)
    (h : InformationTheory.IsAchievableAvgRate
      (InformationTheory.binaryErasureChannel δ hδ0 hδ1) (1 - 1 / E.normalizedLoad)) :
    δ ≤ 1 / E.normalizedLoad := by linarith [designRate_le_one_sub_of_bec_achievable E hδ0 hδ1 h]

private lemma jointProb_bilinear_var (B : BivariateEdgeEnsemble) (α β : ℕ → ℝ) :
    ∑ x ∈ B.varDegs, ∑ y ∈ B.checkDegs, B.jointProb x y * α x * β y =
      ∑ x ∈ B.varDegs, B.varEdgeMarginal x * α x * varLin B β x :=
  Finset.sum_congr rfl fun x _ ↦ by
    rw [varLin, Finset.mul_sum]
    exact Finset.sum_congr rfl fun y hy ↦ by
      rw [← B.varEdgeMarginal_mul_condCheckGivenVar x hy]; ring

private lemma jointProb_bilinear_check (B : BivariateEdgeEnsemble) (α β : ℕ → ℝ) :
    ∑ x ∈ B.varDegs, ∑ y ∈ B.checkDegs, B.jointProb x y * α x * β y =
      ∑ y ∈ B.checkDegs, B.checkEdgeMarginal y * β y * checkLin B α y := by
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun y _ ↦ ?_
  rw [checkLin, Finset.mul_sum]
  exact Finset.sum_congr rfl fun x hx ↦ by
    rw [← B.checkEdgeMarginal_mul_condVarGivenCheck hx y]; ring

private lemma pow_sub_div_ge {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) {x : ℕ} (hx : 1 ≤ x) :
    a ^ (x - 1) * (b - a) ≤ (b ^ x - a ^ x) / (x : ℝ) := by
  obtain ⟨k, rfl⟩ : ∃ k, x = k + 1 := ⟨x - 1, by omega⟩
  clear hx; rw [Nat.add_sub_cancel, le_div_iff₀' (by positivity)]
  induction k with
  | zero => simp
  | succ k ih =>
    have hsq : 0 ≤ ((k + 1 : ℕ) : ℝ) * a ^ k * (b - a) ^ 2 := by positivity
    have hid : b ^ (k + 2) - a ^ (k + 2) - ((k + 2 : ℕ) : ℝ) * (a ^ (k + 1) * (b - a)) =
        b * (b ^ (k + 1) - a ^ (k + 1) - ((k + 1 : ℕ) : ℝ) * (a ^ k * (b - a))) +
          ((k + 1 : ℕ) : ℝ) * a ^ k * (b - a) ^ 2 := by push_cast; ring
    linarith [mul_nonneg hb (sub_nonneg.mpr ih)]

private noncomputable def checkPhi (y : ℕ) (z : ℝ) : ℝ := z - (1 - (1 - z) ^ y) / (y : ℝ)

private lemma checkPhi_sub_ge {z w : ℝ} (hz : z ≤ 1) (hw : w ≤ 1) {y : ℕ} (hy : 1 ≤ y) :
    (1 - (1 - z) ^ (y - 1)) * (w - z) ≤ checkPhi y w - checkPhi y z := by
  have h1 := pow_sub_div_ge (sub_nonneg.mpr hz) (sub_nonneg.mpr hw) hy
  rw [show checkPhi y w - checkPhi y z = (w - z) + ((1 - w) ^ y - (1 - z) ^ y) / (y : ℝ) by
    dsimp [checkPhi]; ring]
  linarith [show (1 - z) ^ (y - 1) * ((1 - w) - (1 - z)) = -((1 - z) ^ (y - 1) * (w - z)) by ring]

private noncomputable def areaH (B : BivariateEdgeEnsemble) (i : ℕ) (δ : ℝ) : ℝ :=
  ∑ x ∈ B.varDegs, (B.varEdgeMarginal x / (x : ℝ)) * (varLin B (beta B δ i) x) ^ x
private noncomputable def areaPsi (y : ℕ) (z : ℝ) : ℝ :=
  (1 - (1 - z) ^ y) / (y : ℝ) - z * (1 - z) ^ (y - 1)
private noncomputable def areaF (B : BivariateEdgeEnsemble) (i : ℕ) (δ : ℝ) : ℝ :=
  δ * areaH B (i + 1) δ -
    ∑ y ∈ B.checkDegs, B.checkEdgeMarginal y * areaPsi y (checkLin B (alpha B δ i) y)
private noncomputable def areaU (B : BivariateEdgeEnsemble) (α β : ℕ → ℝ) : ℝ :=
  ∑ x ∈ B.varDegs, ∑ y ∈ B.checkDegs, B.jointProb x y * α x * β y -
    ∑ x ∈ B.varDegs, (B.varEdgeMarginal x / (x : ℝ)) * (varLin B β x) ^ x -
    ∑ y ∈ B.checkDegs, B.checkEdgeMarginal y * checkPhi y (checkLin B α y)

private lemma continuous_sum_finset {ι : Type*} (s : Finset ι) {f : ι → ℝ → ℝ}
    (hf : ∀ a ∈ s, Continuous (f a)) : Continuous (fun t ↦ ∑ a ∈ s, f a t) :=
  s.cons_induction (by simpa using continuous_const) (fun a s _ ih h ↦ by
    simp_rw [Finset.sum_cons]
    exact (h a (Finset.mem_cons_self a s)).add (ih fun b hb ↦ h b (Finset.mem_cons_of_mem hb))) hf

private lemma hasDerivAt_sum_finset {ι : Type*} (s : Finset ι) {f : ι → ℝ → ℝ} {f' : ι → ℝ}
    {δ : ℝ} (hf : ∀ a ∈ s, HasDerivAt (f a) (f' a) δ) :
    HasDerivAt (fun t ↦ ∑ a ∈ s, f a t) (∑ a ∈ s, f' a) δ :=
  s.cons_induction (by simpa using hasDerivAt_const δ (0 : ℝ)) (fun a s _ ih h ↦ by
    simp_rw [Finset.sum_cons]
    exact (h a (Finset.mem_cons_self a s)).add (ih fun b hb ↦ h b (Finset.mem_cons_of_mem hb))) hf

private lemma contDiff_alpha (B : BivariateEdgeEnsemble) :
    ∀ i x : ℕ, ContDiff ℝ 1 (fun t ↦ alpha B t i x)
  | 0, _ => by simp_rw [alpha_zero]; exact contDiff_id
  | i + 1, _ => by
    simp_rw [alpha_succ_eq_nonlinear_rec]
    exact contDiff_id.mul ((ContDiff.sum fun _ _ ↦
      (contDiff_const.sub ((contDiff_const.sub (ContDiff.sum fun x' _ ↦
        (contDiff_alpha B i x').mul contDiff_const)).pow _)).mul contDiff_const).pow _)

private lemma contDiff_beta_succ (B : BivariateEdgeEnsemble) (i y : ℕ) :
    ContDiff ℝ 1 (fun t ↦ beta B t (i + 1) y) := by
  simp_rw [beta_succ]
  exact contDiff_const.sub ((contDiff_const.sub (ContDiff.sum fun x _ ↦
    (contDiff_alpha B i x).mul contDiff_const)).pow _)

private lemma contDiff_areaH_succ (B : BivariateEdgeEnsemble) (i : ℕ) :
    ContDiff ℝ 1 (areaH B (i + 1)) :=
  ContDiff.sum fun x _ ↦ contDiff_const.mul
    ((ContDiff.sum fun y _ ↦ (contDiff_beta_succ B i y).mul contDiff_const).pow x)

private lemma hasDerivAt_one_sub_pow {y : ℕ} (hy : 1 ≤ y) (z : ℝ) :
    HasDerivAt (fun t ↦ 1 - (1 - t) ^ (y - 1)) (((y - 1 : ℕ) : ℝ) * (1 - z) ^ (y - 2)) z := by
  obtain ⟨k, rfl⟩ : ∃ k, y = k + 1 := ⟨y - 1, by omega⟩
  rcases k with _ | m
  · simpa using hasDerivAt_const z (0 : ℝ)
  · have hsub : HasDerivAt (fun t : ℝ ↦ 1 - t) (-1) z := by
      simpa using (hasDerivAt_id z).const_sub 1
    have hd : HasDerivAt (fun t ↦ 1 - (1 - t) ^ (m + 1)) _ z := (hsub.pow (m + 1)).const_sub 1
    exact hd.congr_deriv (by simp only [Nat.add_sub_cancel]; push_cast; ring)

private lemma hasDerivAt_areaPsi {y : ℕ} (hy : 1 ≤ y) (z : ℝ) :
    HasDerivAt (areaPsi y) (z * (((y - 1 : ℕ) : ℝ) * (1 - z) ^ (y - 2))) z := by
  obtain ⟨k, rfl⟩ : ∃ k, y = k + 1 := ⟨y - 1, by omega⟩
  rcases k with _ | m
  · rw [show areaPsi 1 = fun _ ↦ (0 : ℝ) by ext t; dsimp [areaPsi]; ring]
    simpa using hasDerivAt_const z (0 : ℝ)
  · have hm : ((m + 2 : ℕ) : ℝ) ≠ 0 := by positivity
    have hsub : HasDerivAt (fun t : ℝ ↦ 1 - t) (-1) z := by
      simpa using (hasDerivAt_id z).const_sub 1
    have h1 : HasDerivAt (fun t ↦ (1 - (1 - t) ^ (m + 2)) / ((m + 2 : ℕ) : ℝ)) _ z :=
      ((hsub.pow (m + 2)).const_sub 1).div_const ((m + 2 : ℕ) : ℝ)
    have hd : HasDerivAt (areaPsi (m + 2)) _ z := h1.sub ((hasDerivAt_id z).mul (hsub.pow (m + 1)))
    exact hd.congr_deriv (by
      simp only [id_eq, Nat.add_sub_cancel]; field_simp [hm]; push_cast; ring)

private lemma areaU_step_beta (B : BivariateEdgeEnsemble) (j : ℕ) :
    areaU B (alpha B 1 j) (beta B 1 (j + 1)) ≤ areaU B (alpha B 1 j) (beta B 1 j) := by
  have hp_pow : ∀ x ∈ B.varDegs, B.varEdgeMarginal x * (varLin B (beta B 1 j) x) ^ (x - 1) =
      B.varEdgeMarginal x * alpha B 1 j x := fun x _ ↦ by
    rcases j with _ | k
    · rcases eq_or_lt_of_le (B.varEdgeMarginal_nonneg x) with h0 | hpos
      · rw [← h0, zero_mul, zero_mul]
      · have hv0 : varLin B (beta B 1 0) x = 1 := by
          simp_rw [varLin, beta_zero, one_mul]; exact B.sum_condCheckGivenVar hpos
        rw [hv0, one_pow, alpha_zero]
    · rw [alpha_succ, one_mul, ← varLin]
  suffices h : areaU B (alpha B 1 j) (beta B 1 (j + 1)) - areaU B (alpha B 1 j) (beta B 1 j) ≤ 0 by
    linarith
  rw [areaU, areaU, jointProb_bilinear_var, jointProb_bilinear_var]
  have hle : ∑ x ∈ B.varDegs, (B.varEdgeMarginal x * alpha B 1 j x *
        (varLin B (beta B 1 (j + 1)) x - varLin B (beta B 1 j) x) -
      (B.varEdgeMarginal x / (x : ℝ)) *
        ((varLin B (beta B 1 (j + 1)) x) ^ x - (varLin B (beta B 1 j) x) ^ x)) ≤ 0 :=
    Finset.sum_nonpos fun x hx ↦ by
      have hp := mul_le_mul_of_nonneg_left (pow_sub_div_ge
        (varLin_nonneg B (β := beta B 1 j) (fun y _ ↦ beta_nonneg B zero_le_one le_rfl j y) x)
        (varLin_nonneg B (β := beta B 1 (j + 1))
          (fun y _ ↦ beta_nonneg B zero_le_one le_rfl (j + 1) y) x)
        (B.varDegs_pos x hx)) (B.varEdgeMarginal_nonneg x)
      rw [← mul_assoc, hp_pow x hx, ← mul_div_assoc] at hp
      rw [div_mul_eq_mul_div]; linarith
  simp_rw [mul_sub, Finset.sum_sub_distrib] at hle; linarith

private lemma areaU_step_alpha (B : BivariateEdgeEnsemble) (j : ℕ) :
    areaU B (alpha B 1 (j + 1)) (beta B 1 (j + 1)) ≤ areaU B (alpha B 1 j) (beta B 1 (j + 1)) := by
  suffices h : areaU B (alpha B 1 (j + 1)) (beta B 1 (j + 1)) -
      areaU B (alpha B 1 j) (beta B 1 (j + 1)) ≤ 0 by linarith
  rw [areaU, areaU, jointProb_bilinear_check, jointProb_bilinear_check]
  have hle : ∑ y ∈ B.checkDegs, (B.checkEdgeMarginal y * beta B 1 (j + 1) y *
        (checkLin B (alpha B 1 (j + 1)) y - checkLin B (alpha B 1 j) y) -
      B.checkEdgeMarginal y * (checkPhi y (checkLin B (alpha B 1 (j + 1)) y) -
        checkPhi y (checkLin B (alpha B 1 j) y))) ≤ 0 :=
    Finset.sum_nonpos fun y hy ↦ by
      have hp := mul_le_mul_of_nonneg_left (checkPhi_sub_ge
        (checkLin_le_one B (α := alpha B 1 j) (fun x _ ↦ alpha_le_delta B zero_le_one le_rfl j x) y)
        (checkLin_le_one B (α := alpha B 1 (j + 1))
          (fun x _ ↦ alpha_le_delta B zero_le_one le_rfl (j + 1) x) y)
        (B.checkDegs_pos y hy)) (B.checkEdgeMarginal_nonneg y)
      rw [beta_succ, ← checkLin, mul_assoc]; linarith
  simp_rw [mul_sub, Finset.sum_sub_distrib] at hle; linarith

private lemma areaU_zero (B : BivariateEdgeEnsemble) :
    areaU B (alpha B 1 0) (beta B 1 0) = B.invAvgCheckDeg - B.invAvgVarDeg := by
  have h1 : ∑ x ∈ B.varDegs, ∑ y ∈ B.checkDegs,
      B.jointProb x y * alpha B 1 0 x * beta B 1 0 y = 1 := by
    simp_rw [alpha_zero, beta_zero, mul_one]; exact B.sum_jointProb
  have h2 : ∑ x ∈ B.varDegs, (B.varEdgeMarginal x / (x : ℝ)) * (varLin B (beta B 1 0) x) ^ x =
      B.invAvgVarDeg := by
    rw [B.invAvgVarDeg_def]; refine Finset.sum_congr rfl fun x _ ↦ ?_
    rcases eq_or_lt_of_le (B.varEdgeMarginal_nonneg x) with h0 | hpos
    · rw [← h0, zero_div, zero_mul]
    · simp_rw [varLin, beta_zero, one_mul]; rw [B.sum_condCheckGivenVar hpos, one_pow, mul_one]
  have h3 : ∑ y ∈ B.checkDegs, B.checkEdgeMarginal y * checkPhi y (checkLin B (alpha B 1 0) y) =
      1 - B.invAvgCheckDeg := by
    have hterm : ∀ y ∈ B.checkDegs,
        B.checkEdgeMarginal y * checkPhi y (checkLin B (alpha B 1 0) y) =
          B.checkEdgeMarginal y - B.checkEdgeMarginal y / (y : ℝ) := fun y hy ↦ by
      rcases eq_or_lt_of_le (B.checkEdgeMarginal_nonneg y) with h0 | hpos
      · rw [← h0, zero_mul, zero_div, sub_zero]
      · simp_rw [checkLin, alpha_zero, one_mul]; rw [B.sum_condVarGivenCheck hpos, checkPhi,
          sub_self, zero_pow (B.checkDegs_pos y hy).ne', sub_zero]; ring
    rw [Finset.sum_congr rfl hterm, Finset.sum_sub_distrib, B.sum_checkEdgeMarginal,
      ← B.invAvgCheckDeg_def]
  rw [areaU, h1, h2, h3]; ring

private lemma areaF_one_ge (B : BivariateEdgeEnsemble) (i : ℕ) :
    B.invAvgVarDeg - B.invAvgCheckDeg ≤ areaF B i 1 := by
  have hind : ∀ j : ℕ, areaU B (alpha B 1 j) (beta B 1 j) ≤
      areaU B (alpha B 1 0) (beta B 1 0) :=
    Nat.rec le_rfl fun j ih ↦ (areaU_step_alpha B j).trans ((areaU_step_beta B j).trans ih)
  have hle := (areaU_step_beta B i).trans ((hind i).trans_eq (areaU_zero B))
  have heq : areaF B i 1 = -areaU B (alpha B 1 i) (beta B 1 (i + 1)) := by
    rw [areaF, areaU, areaH, one_mul, jointProb_bilinear_check]
    have hpsi : ∀ y ∈ B.checkDegs,
        B.checkEdgeMarginal y * areaPsi y (checkLin B (alpha B 1 i) y) =
          B.checkEdgeMarginal y * beta B 1 (i + 1) y * checkLin B (alpha B 1 i) y -
            B.checkEdgeMarginal y * checkPhi y (checkLin B (alpha B 1 i) y) := fun y _ ↦ by
      dsimp [areaPsi, checkPhi]; rw [beta_succ, ← checkLin]; ring
    rw [Finset.sum_congr rfl hpsi, Finset.sum_sub_distrib]; ring
  linarith

private lemma area_integral_ge (B : BivariateEdgeEnsemble) (i : ℕ) :
    B.invAvgVarDeg - B.invAvgCheckDeg ≤ ∫ δ in (0 : ℝ)..1, areaH B (i + 1) δ := by
  let b' : ℕ → ℝ → ℝ := fun y ↦ deriv (fun t ↦ beta B t (i + 1) y)
  have hb'_deriv : ∀ y δ, HasDerivAt (fun t ↦ beta B t (i + 1) y) (b' y δ) δ := fun y _ ↦
    ((contDiff_beta_succ B i y).differentiable one_ne_zero).differentiableAt.hasDerivAt
  have hv_cd : ∀ y, ContDiff ℝ 1 (fun t ↦ checkLin B (alpha B t i) y) := fun y ↦
    ContDiff.sum fun x _ ↦ (contDiff_alpha B i x).mul contDiff_const
  have hv_deriv : ∀ y δ, HasDerivAt (fun t ↦ checkLin B (alpha B t i) y)
      (deriv (fun t ↦ checkLin B (alpha B t i) y) δ) δ := fun y _ ↦
    ((hv_cd y).differentiable one_ne_zero).differentiableAt.hasDerivAt
  have hb'_eq : ∀ y ∈ B.checkDegs, ∀ δ, b' y δ =
      (((y - 1 : ℕ) : ℝ) * (1 - checkLin B (alpha B δ i) y) ^ (y - 2)) *
        deriv (fun t ↦ checkLin B (alpha B t i) y) δ := fun y hy δ ↦ by
    have hfn : (fun t ↦ beta B t (i + 1) y) =
        ((fun z ↦ 1 - (1 - z) ^ (y - 1)) ∘ (fun t ↦ checkLin B (alpha B t i) y)) := by
      ext t; simp [beta_succ, checkLin]
    exact (hb'_deriv y δ).unique (hfn ▸ (hasDerivAt_one_sub_pow (B.checkDegs_pos y hy) _).comp δ
      (hv_deriv y δ))
  have hu'_deriv : ∀ x δ, HasDerivAt (fun t ↦ varLin B (beta B t (i + 1)) x)
      (varLin B (fun y ↦ b' y δ) x) δ := fun x δ ↦
    hasDerivAt_sum_finset B.checkDegs fun y _ ↦ (hb'_deriv y δ).mul_const (B.condCheckGivenVar x y)
  have hh_cont : Continuous (areaH B (i + 1)) := (contDiff_areaH_succ B i).continuous
  let F' : ℝ → ℝ := fun δ ↦ areaH B (i + 1) δ + ∑ x ∈ B.varDegs, ∑ y ∈ B.checkDegs,
      B.jointProb x y * (alpha B δ (i + 1) x - alpha B δ i x) * b' y δ
  have hF'_cont : Continuous F' := hh_cont.add (continuous_sum_finset _ fun x _ ↦
    continuous_sum_finset _ fun y _ ↦ (continuous_const.mul
      ((contDiff_alpha B (i + 1) x).continuous.sub (contDiff_alpha B i x).continuous)).mul
      (contDiff_beta_succ B i y).continuous_deriv_one)
  have hF_deriv : ∀ δ : ℝ, HasDerivAt (areaF B i) (F' δ) δ := fun δ ↦ by
    have hh_deriv : HasDerivAt (areaH B (i + 1)) (∑ x ∈ B.varDegs, B.varEdgeMarginal x *
        (varLin B (beta B δ (i + 1)) x) ^ (x - 1) * varLin B (fun y ↦ b' y δ) x) δ :=
      hasDerivAt_sum_finset B.varDegs fun x hx ↦
        (((hu'_deriv x δ).pow x).const_mul (B.varEdgeMarginal x / (x : ℝ))).congr_deriv
          (by field_simp [Nat.cast_ne_zero.mpr (B.varDegs_pos x hx).ne'])
    have h2 : HasDerivAt (fun t ↦ ∑ y ∈ B.checkDegs, B.checkEdgeMarginal y *
        areaPsi y (checkLin B (alpha B t i) y))
        (∑ y ∈ B.checkDegs, B.checkEdgeMarginal y * (b' y δ * checkLin B (alpha B δ i) y)) δ :=
      hasDerivAt_sum_finset B.checkDegs fun y hy ↦ by
        have hpsi_d : HasDerivAt ((areaPsi y) ∘ (fun t ↦ checkLin B (alpha B t i) y)) _ δ :=
          (hasDerivAt_areaPsi (B.checkDegs_pos y hy) _).comp δ (hv_deriv y δ)
        exact (hpsi_d.const_mul (B.checkEdgeMarginal y)).congr_deriv (by rw [hb'_eq y hy δ]; ring)
    refine (((hasDerivAt_id δ).mul hh_deriv).sub h2).congr_deriv ?_
    dsimp only [F', id_eq]; rw [one_mul]
    have hsum1 : δ * ∑ x ∈ B.varDegs, B.varEdgeMarginal x *
          (varLin B (beta B δ (i + 1)) x) ^ (x - 1) * varLin B (fun y ↦ b' y δ) x =
        ∑ x ∈ B.varDegs, ∑ y ∈ B.checkDegs, B.jointProb x y * alpha B δ (i + 1) x * b' y δ := by
      rw [jointProb_bilinear_var, Finset.mul_sum]
      exact Finset.sum_congr rfl fun x _ ↦ by rw [alpha_succ, ← varLin]; ring
    have hsum2 : ∑ y ∈ B.checkDegs, B.checkEdgeMarginal y * (b' y δ * checkLin B (alpha B δ i) y) =
        ∑ x ∈ B.varDegs, ∑ y ∈ B.checkDegs, B.jointProb x y * alpha B δ i x * b' y δ := by
      rw [jointProb_bilinear_check]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
    rw [hsum1, hsum2, add_sub_assoc, ← Finset.sum_sub_distrib]; congr 1
    exact Finset.sum_congr rfl fun _ _ ↦ by
      rw [← Finset.sum_sub_distrib]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
  have hF0 : areaF B i 0 = 0 := by
    have ha0 : ∀ x, alpha B 0 i x = 0 := fun x ↦ by cases i <;> simp
    simp [areaF, checkLin, ha0, areaPsi]
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun δ _ ↦ hF_deriv δ)
    (hF'_cont.intervalIntegrable (μ := volume) 0 1)
  have hle_Ioo : ∀ δ ∈ Set.Ioo (0 : ℝ) 1, F' δ ≤ areaH B (i + 1) δ := fun δ hδ ↦ by
    have hb'_nn : ∀ y ∈ B.checkDegs, 0 ≤ b' y δ := fun y _ ↦ by
      have hm : MonotoneOn (fun t ↦ beta B t (i + 1) y) (Set.Icc 0 1) :=
        fun t₁ ht₁ t₂ ht₂ h12 ↦ beta_mono_delta B ht₁.1 h12 ht₂.2 (i + 1) y
      dsimp only [b']; rw [← derivWithin_of_mem_nhds (Icc_mem_nhds hδ.1 hδ.2)]
      exact hm.derivWithin_nonneg
    have hnp := Finset.sum_nonpos (s := B.varDegs) fun x _ ↦
      Finset.sum_nonpos (s := B.checkDegs) fun y hy ↦
        mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos (B.jointProb_nonneg x y)
          (sub_nonpos.mpr (antitone_alpha B hδ.1.le hδ.2.le x (Nat.le_succ i)))) (hb'_nn y hy)
    dsimp only [F']; linarith
  have hint_le := intervalIntegral.integral_mono_on_of_le_Ioo zero_le_one
    (hF'_cont.intervalIntegrable (μ := volume) 0 1)
    (hh_cont.intervalIntegrable (μ := volume) 0 1) hle_Ioo
  linarith [areaF_one_ge B i]

/-- If $\delta_0 \in [0, 1]$ satisfies $\lim_{i \to \infty} \gamma^{(i)}(\delta_0) = 1$, then
$\delta_0 \le 1 / G$. -/
theorem le_inv_normalizedLoad_of_tendsto_gamma (B : BivariateEdgeEnsemble) {δ₀ : ℝ}
    (hδ0 : 0 ≤ δ₀) (hδ1 : δ₀ ≤ 1) (ht : Tendsto (gamma B δ₀) atTop (𝓝 1)) :
    δ₀ ≤ 1 / B.normalizedLoad := by
  have hload_eq : 1 / B.normalizedLoad = B.invAvgCheckDeg / B.invAvgVarDeg := by
    rw [B.normalizedLoad_def, B.avgCheckDeg_def, B.avgVarDeg_def]
    field_simp [B.invAvgVarDeg_pos.ne', B.invAvgCheckDeg_pos.ne']
  rcases eq_or_lt_of_le hδ0 with rfl | hδ0_pos
  · exact div_nonneg zero_le_one B.normalizedLoad_pos.le
  · have hh_cont : ∀ i, Continuous (areaH B (i + 1)) := fun i ↦ (contDiff_areaH_succ B i).continuous
    have hstep : ∀ i : ℕ, B.invAvgVarDeg - B.invAvgCheckDeg ≤
        (1 - gamma B δ₀ (i + 1)) * B.invAvgVarDeg + (1 - δ₀) * B.invAvgVarDeg := fun i ↦ by
      have hint_split := intervalIntegral.integral_add_adjacent_intervals
        ((hh_cont i).intervalIntegrable (μ := volume) 0 δ₀)
        ((hh_cont i).intervalIntegrable (μ := volume) δ₀ 1)
      have hleft : (∫ δ in (0 : ℝ)..δ₀, areaH B (i + 1) δ) ≤ δ₀ * areaH B (i + 1) δ₀ := by
        have hc := intervalIntegral.integral_mono_on hδ0_pos.le
          ((hh_cont i).intervalIntegrable (μ := volume) 0 δ₀)
          (intervalIntegrable_const (μ := volume)) (fun δ hδ ↦ Finset.sum_le_sum fun x _ ↦
            mul_le_mul_of_nonneg_left (pow_le_pow_left₀
              (varLin_nonneg B (fun y _ ↦ beta_nonneg B hδ.1 (hδ.2.trans hδ1) (i + 1) y) x)
              (varLin_mono B (fun y _ ↦ beta_mono_delta B hδ.1 hδ.2 hδ1 (i + 1) y) x) x)
              (div_nonneg (B.varEdgeMarginal_nonneg x) (Nat.cast_nonneg x)))
        rwa [intervalIntegral.integral_const, smul_eq_mul, sub_zero] at hc
      have hright : (∫ δ in δ₀..1, areaH B (i + 1) δ) ≤ (1 - δ₀) * B.invAvgVarDeg := by
        have hc := intervalIntegral.integral_mono_on hδ1
          ((hh_cont i).intervalIntegrable (μ := volume) δ₀ 1)
          (intervalIntegrable_const (c := B.invAvgVarDeg) (μ := volume)) fun δ hδ ↦ by
            rw [areaH, B.invAvgVarDeg_def]
            refine Finset.sum_le_sum fun x _ ↦ mul_le_of_le_one_right
              (div_nonneg (B.varEdgeMarginal_nonneg x) (Nat.cast_nonneg x)) (pow_le_one₀
                (varLin_nonneg B (fun y _ ↦ beta_nonneg B (hδ0_pos.le.trans hδ.1) hδ.2 (i + 1) y) x)
                (varLin_le_one B (fun y _ ↦ beta_le_one B (hδ0_pos.le.trans hδ.1) hδ.2 (i + 1) y)
                  x))
        rwa [intervalIntegral.integral_const, smul_eq_mul] at hc
      have hrel : δ₀ * areaH B (i + 1) δ₀ = (1 - gamma B δ₀ (i + 1)) * B.invAvgVarDeg := by
        rw [gamma_eq_one_sub, sub_sub_cancel, mul_assoc, Finset.sum_mul]; congr 1
        rw [areaH]; refine Finset.sum_congr rfl fun x hx ↦ ?_
        rw [B.varNodeDist_of_mem hx, mul_assoc, div_mul_cancel₀ _ B.invAvgVarDeg_pos.ne',
          mul_comm, varLin]
      linarith [area_integral_ge B i]
    have ht1 : Tendsto (fun i ↦ (1 - gamma B δ₀ (i + 1)) * B.invAvgVarDeg +
        (1 - δ₀) * B.invAvgVarDeg) atTop (𝓝 ((1 - δ₀) * B.invAvgVarDeg)) := by
      have hg1 := (tendsto_add_atTop_iff_nat 1).mpr ht
      simpa using (((tendsto_const_nhds (x := (1 : ℝ))).sub hg1).mul_const B.invAvgVarDeg).add
        (tendsto_const_nhds (x := (1 - δ₀) * B.invAvgVarDeg))
    have hlim := ge_of_tendsto ht1 (Filter.Eventually.of_forall hstep)
    rw [hload_eq, le_div_iff₀ B.invAvgVarDeg_pos]; linarith

/-- Unconditional Area-potential upper bound $\delta^* \le 1 / G$ on the decoding threshold of any
bivariate degree-degree correlated LDPC ensemble `B`. -/
theorem threshold_le_inv_normalizedLoad (B : BivariateEdgeEnsemble) :
    threshold B ≤ 1 / B.normalizedLoad :=
  csSup_le ⟨0, zero_mem_threshold_set B⟩ fun _ h ↦
    le_inv_normalizedLoad_of_tendsto_gamma B h.1.1 h.1.2 h.2

/-! ### 2. Stability Lower Bound and Step-by-Step Appendix B Estimates -/

/-- Maximum undecoded variable-stub probability $\alpha_{\max}^{(i)} = \max_x \alpha_x^{(i)}$. -/
noncomputable def alphaMax (B : BivariateEdgeEnsemble) (δ : ℝ) (i : ℕ) : ℝ :=
  B.varDegs.sup' B.varDegs_nonempty (alpha B δ i)
lemma alphaMax_def (B : BivariateEdgeEnsemble) (δ : ℝ) :
    alphaMax B δ = fun i : ℕ ↦ B.varDegs.sup' B.varDegs_nonempty (alpha B δ i) := by rfl
@[simp, grind =] theorem alphaMax_apply (B : BivariateEdgeEnsemble) (δ : ℝ) (i : ℕ) :
    alphaMax B δ i = B.varDegs.sup' B.varDegs_nonempty (alpha B δ i) := by rfl

/-- Maximum undecoded check-stub probability $\beta_{\max}^{(i)} = \max_y \beta_y^{(i)}$. -/
noncomputable def betaMax (B : BivariateEdgeEnsemble) (δ : ℝ) (i : ℕ) : ℝ :=
  B.checkDegs.sup' B.checkDegs_nonempty (beta B δ i)
lemma betaMax_def (B : BivariateEdgeEnsemble) (δ : ℝ) :
    betaMax B δ = fun i : ℕ ↦ B.checkDegs.sup' B.checkDegs_nonempty (beta B δ i) := by rfl
@[simp, grind =] theorem betaMax_apply (B : BivariateEdgeEnsemble) (δ : ℝ) (i : ℕ) :
    betaMax B δ i = B.checkDegs.sup' B.checkDegs_nonempty (beta B δ i) := by rfl

/-- Pointwise bound $\alpha_x^{(i)} \le \alpha_{\max}^{(i)}$ for $x \in B.\mathrm{varDegs}$. -/
theorem le_alphaMax (B : BivariateEdgeEnsemble) (δ : ℝ) (i : ℕ) {x : ℕ} (hx : x ∈ B.varDegs) :
    alpha B δ i x ≤ alphaMax B δ i := by rw [alphaMax_apply]; exact Finset.le_sup' (alpha B δ i) hx
/-- Pointwise bound $\beta_y^{(i)} \le \beta_{\max}^{(i)}$ for $y \in B.\mathrm{checkDegs}$. -/
theorem le_betaMax (B : BivariateEdgeEnsemble) (δ : ℝ) (i : ℕ) {y : ℕ} (hy : y ∈ B.checkDegs) :
    beta B δ i y ≤ betaMax B δ i := by rw [betaMax_apply]; exact Finset.le_sup' (beta B δ i) hy
/-- Initial value $\alpha_{\max}^{(0)} = \delta$. -/
@[grind =] theorem alphaMax_zero (B : BivariateEdgeEnsemble) (δ : ℝ) :
    alphaMax B δ 0 = δ := by simp
/-- Nonnegativity $0 \le \alpha_{\max}^{(i)}$ for $\delta \in [0, 1]$. -/
theorem alphaMax_nonneg (B : BivariateEdgeEnsemble) {δ : ℝ} (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1) (i : ℕ) :
    0 ≤ alphaMax B δ i := by
  obtain ⟨x₀, hx₀⟩ := B.varDegs_nonempty
  exact (alpha_nonneg B hδ0 hδ1 i x₀).trans (le_alphaMax B δ i hx₀)
/-- Upper bound $\alpha_{\max}^{(i)} \le \delta$ for $\delta \in [0, 1]$. -/
theorem alphaMax_le_delta (B : BivariateEdgeEnsemble) {δ : ℝ} (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1) (i : ℕ) :
    alphaMax B δ i ≤ δ := Finset.sup'_le _ _ fun x _ ↦ alpha_le_delta B hδ0 hδ1 i x
/-- Nonnegativity $0 \le \beta_{\max}^{(i)}$ for $\delta \in [0, 1]$. -/
theorem betaMax_nonneg (B : BivariateEdgeEnsemble) {δ : ℝ} (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1) (i : ℕ) :
    0 ≤ betaMax B δ i := by
  obtain ⟨y₀, hy₀⟩ := B.checkDegs_nonempty
  exact (beta_nonneg B hδ0 hδ1 i y₀).trans (le_betaMax B δ i hy₀)

private lemma one_sub_pow_ge {z : ℝ} (hz : z ≤ 1) (k : ℕ) : 1 - (k : ℝ) * z ≤ (1 - z) ^ k := by
  have h := one_add_mul_le_pow (a := -z) (by linarith) k
  rwa [← sub_eq_add_neg, mul_neg, ← sub_eq_add_neg] at h

/-- Check-message linear bound $\beta_y^{(i)} \le (d_{c,\max} - 1) \alpha_{\max}^{(i-1)}$ for
$i \ge 1$ and $y \in B.\mathrm{checkDegs}$. -/
theorem beta_le_maxCheckDeg_sub_one_mul_alphaMax (B : BivariateEdgeEnsemble) {δ : ℝ}
    (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1) {i : ℕ} (hi : 1 ≤ i) {y : ℕ} (hy : y ∈ B.checkDegs) :
    beta B δ i y ≤ ((B.maxCheckDeg : ℝ) - 1) * alphaMax B δ (i - 1) := by
  obtain ⟨k, rfl⟩ : ∃ k, i = k + 1 := ⟨i - 1, by omega⟩
  rw [Nat.add_sub_cancel, beta_succ, ← checkLin]
  have hs1 := checkLin_le_one B (fun x _ ↦ (alpha_le_delta B hδ0 hδ1 k x).trans hδ1) y
  have hbern : 1 - (1 - checkLin B (alpha B δ k) y) ^ (y - 1) ≤
      ((y - 1 : ℕ) : ℝ) * checkLin B (alpha B δ k) y := by linarith [one_sub_pow_ge hs1 (y - 1)]
  have hsum : checkLin B (alpha B δ k) y ≤ alphaMax B δ k :=
    (Finset.sum_le_sum fun x hx ↦ mul_le_mul_of_nonneg_right (le_alphaMax B δ k hx)
      (B.condVarGivenCheck_nonneg x y)).trans <| by
      rw [← Finset.mul_sum]
      exact mul_le_of_le_one_right (alphaMax_nonneg B hδ0 hδ1 k) (B.sum_condVarGivenCheck_le_one y)
  have hy_le : ((y - 1 : ℕ) : ℝ) ≤ (B.maxCheckDeg : ℝ) - 1 := by
    rw [Nat.cast_sub (B.checkDegs_pos y hy), Nat.cast_one]
    exact sub_le_sub_right (Nat.cast_le.mpr (B.le_maxCheckDeg hy)) (1 : ℝ)
  exact hbern.trans ((mul_le_mul_of_nonneg_left hsum (Nat.cast_nonneg _)).trans
    (mul_le_mul_of_nonneg_right hy_le (alphaMax_nonneg B hδ0 hδ1 k)))

/-- Uniform check-message bound $\beta_{\max}^{(i)} \le (d_{c,\max} - 1) \alpha_{\max}^{(i-1)}$. -/
theorem betaMax_le_maxCheckDeg_sub_one_mul_alphaMax (B : BivariateEdgeEnsemble) {δ : ℝ}
    (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1) {i : ℕ} (hi : 1 ≤ i) :
    betaMax B δ i ≤ ((B.maxCheckDeg : ℝ) - 1) * alphaMax B δ (i - 1) :=
  Finset.sup'_le _ _ fun _ hy ↦ beta_le_maxCheckDeg_sub_one_mul_alphaMax B hδ0 hδ1 hi hy
/-- Uniform check-message bound $\beta_{\max}^{(i)} \le (d_{c,\max} - 1) \delta$. -/
theorem betaMax_le_maxCheckDeg_sub_one_mul_delta (B : BivariateEdgeEnsemble) {δ : ℝ}
    (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1) {i : ℕ} (hi : 1 ≤ i) :
    betaMax B δ i ≤ ((B.maxCheckDeg : ℝ) - 1) * δ :=
  (betaMax_le_maxCheckDeg_sub_one_mul_alphaMax B hδ0 hδ1 hi).trans
    (mul_le_mul_of_nonneg_left (alphaMax_le_delta B hδ0 hδ1 (i - 1))
      (sub_nonneg.mpr (Nat.one_le_cast.mpr B.maxCheckDeg_pos)))

/-- Variable-message contraction step
$\alpha_x^{(i)} \le ((d_{c,\max} - 1) \delta)^{x - 1} \alpha_{\max}^{(i - 1)}$ for $x \ge 2$. -/
theorem alpha_le_pow_mul_alphaMax (B : BivariateEdgeEnsemble) {δ : ℝ}
    (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1) {i : ℕ} (hi : 1 ≤ i) {x : ℕ} (hx2 : 2 ≤ x) :
    alpha B δ i x ≤ (((B.maxCheckDeg : ℝ) - 1) * δ) ^ (x - 1) * alphaMax B δ (i - 1) := by
  obtain ⟨k, rfl⟩ : ∃ k, i = k + 1 := ⟨i - 1, by omega⟩
  rw [Nat.add_sub_cancel, alpha_succ, ← varLin]
  have hu_le : varLin B (beta B δ (k + 1)) x ≤ betaMax B δ (k + 1) :=
    (varLin_mono B (fun _ hy ↦ le_betaMax B δ (k + 1) hy) x).trans <| by
      rw [varLin, ← Finset.mul_sum]
      exact mul_le_of_le_one_right (betaMax_nonneg B hδ0 hδ1 (k + 1))
        (B.sum_condCheckGivenVar_le_one x)
  have hu0 := varLin_nonneg B (fun y _ ↦ beta_nonneg B hδ0 hδ1 (k + 1) y) x
  have hb0 := betaMax_nonneg B hδ0 hδ1 (k + 1)
  have hdc : (0 : ℝ) ≤ (B.maxCheckDeg : ℝ) - 1 :=
    sub_nonneg.mpr (Nat.one_le_cast.mpr B.maxCheckDeg_pos)
  have hx_eq : x - 1 = (x - 2) + 1 := by omega
  calc δ * (varLin B (beta B δ (k + 1)) x) ^ (x - 1)
      ≤ δ * ((betaMax B δ (k + 1)) ^ (x - 2) * betaMax B δ (k + 1)) := by
        rw [← pow_succ, ← hx_eq]; exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hu0 hu_le _) hδ0
    _ ≤ δ * ((((B.maxCheckDeg : ℝ) - 1) * δ) ^ (x - 2) *
          (((B.maxCheckDeg : ℝ) - 1) * alphaMax B δ k)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul
          (pow_le_pow_left₀ hb0
            (betaMax_le_maxCheckDeg_sub_one_mul_delta B hδ0 hδ1 (Nat.succ_pos k)) _)
          (betaMax_le_maxCheckDeg_sub_one_mul_alphaMax B hδ0 hδ1 (Nat.succ_pos k))
          hb0 (pow_nonneg (mul_nonneg hdc hδ0) _)) hδ0
    _ = (((B.maxCheckDeg : ℝ) - 1) * δ) ^ (x - 1) * alphaMax B δ k := by rw [hx_eq, pow_succ]; ring

/-- Degree-independent bound
$\alpha_x^{(i)} \le ((d_{c,\max} - 1) \delta)^{d_{v,\min} - 1} \alpha_{\max}^{(i - 1)}$. -/
theorem alpha_le_minVarDeg_pow_mul_alphaMax (B : BivariateEdgeEnsemble) {δ : ℝ}
    (hdv : 2 ≤ B.minVarDeg) (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1)
    (hprod : ((B.maxCheckDeg : ℝ) - 1) * δ < 1) {i : ℕ} (hi : 1 ≤ i) {x : ℕ} (hx : x ∈ B.varDegs) :
    alpha B δ i x ≤
      (((B.maxCheckDeg : ℝ) - 1) * δ) ^ (B.minVarDeg - 1) * alphaMax B δ (i - 1) := by
  have hmin_le : B.minVarDeg ≤ x := B.minVarDeg_le hx
  have hdc := mul_nonneg (sub_nonneg.mpr (Nat.one_le_cast.mpr B.maxCheckDeg_pos)) hδ0
  exact (alpha_le_pow_mul_alphaMax B hδ0 hδ1 hi (hdv.trans hmin_le)).trans
    (mul_le_mul_of_nonneg_right (pow_le_pow_of_le_one hdc hprod.le (Nat.sub_le_sub_right hmin_le 1))
      (alphaMax_nonneg B hδ0 hδ1 (i - 1)))

/-- One-step contraction
$\alpha_{\max}^{(i)} \le ((d_{c,\max} - 1) \delta)^{d_{v,\min} - 1} \alpha_{\max}^{(i - 1)}$. -/
theorem alphaMax_le_minVarDeg_pow_mul_alphaMax (B : BivariateEdgeEnsemble) {δ : ℝ}
    (hdv : 2 ≤ B.minVarDeg) (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1)
    (hprod : ((B.maxCheckDeg : ℝ) - 1) * δ < 1) {i : ℕ} (hi : 1 ≤ i) :
    alphaMax B δ i ≤ (((B.maxCheckDeg : ℝ) - 1) * δ) ^ (B.minVarDeg - 1) * alphaMax B δ (i - 1) :=
  Finset.sup'_le _ _ fun _ hx ↦ alpha_le_minVarDeg_pow_mul_alphaMax B hdv hδ0 hδ1 hprod hi hx

/-- Geometric decay bound
$\alpha_{\max}^{(i)} \le (((d_{c,\max} - 1) \delta)^{d_{v,\min} - 1})^i \delta$. -/
theorem alphaMax_le_geom (B : BivariateEdgeEnsemble) {δ : ℝ}
    (hdv : 2 ≤ B.minVarDeg) (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1)
    (hprod : ((B.maxCheckDeg : ℝ) - 1) * δ < 1) :
    ∀ i : ℕ, alphaMax B δ i ≤ ((((B.maxCheckDeg : ℝ) - 1) * δ) ^ (B.minVarDeg - 1)) ^ i * δ
  | 0 => by simp
  | i + 1 => by
    have hr0 := pow_nonneg
      (mul_nonneg (sub_nonneg.mpr (Nat.one_le_cast.mpr B.maxCheckDeg_pos)) hδ0) (B.minVarDeg - 1)
    exact (alphaMax_le_minVarDeg_pow_mul_alphaMax B hdv hδ0 hδ1 hprod (Nat.succ_pos i)).trans
      ((mul_le_mul_of_nonneg_left (alphaMax_le_geom B hdv hδ0 hδ1 hprod i) hr0).trans_eq
        (by rw [pow_succ']; ring))

/-- Division-free stability theorem: if $d_{v,\min} \ge 2$, $\delta \in [0, 1]$, and
$(d_{c,\max} - 1) \delta < 1$, then $\lim_{i \to \infty} \alpha_x^{(i)} = 0$ on `B.varDegs`. -/
theorem tendsto_alpha_zero_of_mul_lt_one (B : BivariateEdgeEnsemble) {δ : ℝ}
    (hdv : 2 ≤ B.minVarDeg) (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1)
    (hprod : ((B.maxCheckDeg : ℝ) - 1) * δ < 1) :
    ∀ x ∈ B.varDegs, Tendsto (fun i ↦ alpha B δ i x) atTop (𝓝 0) := fun x hx ↦ by
  have hb0 := mul_nonneg (sub_nonneg.mpr (Nat.one_le_cast.mpr B.maxCheckDeg_pos)) hδ0
  have hr1 := pow_lt_one₀ hb0 hprod (n := B.minVarDeg - 1) (by omega)
  have hgeom : Tendsto
      (fun i ↦ ((((B.maxCheckDeg : ℝ) - 1) * δ) ^ (B.minVarDeg - 1)) ^ i * δ) atTop (𝓝 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (pow_nonneg hb0 _) hr1).mul_const δ
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hgeom
    (fun i ↦ alpha_nonneg B hδ0 hδ1 i x)
    (fun i ↦ (le_alphaMax B δ i hx).trans (alphaMax_le_geom B hdv hδ0 hδ1 hprod i))

/-- Stability theorem: if $d_{v,\min} \ge 2$, $d_{c,\max} \ge 2$, and
$0 \le \delta < 1 / (d_{c,\max} - 1)$, then $\lim_{i \to \infty} \alpha_x^{(i)} = 0$ for all
$x \in B.\mathrm{varDegs}$. -/
theorem tendsto_alpha_zero_of_stability (B : BivariateEdgeEnsemble) {δ : ℝ}
    (hdv : 2 ≤ B.minVarDeg) (hdc : 2 ≤ B.maxCheckDeg) (hδ0 : 0 ≤ δ)
    (hδ : δ < 1 / ((B.maxCheckDeg : ℝ) - 1)) :
    ∀ x ∈ B.varDegs, Tendsto (fun i ↦ alpha B δ i x) atTop (𝓝 0) := by
  have hdc1 : (1 : ℝ) ≤ (B.maxCheckDeg : ℝ) - 1 := by
    linarith [show (2 : ℝ) ≤ B.maxCheckDeg from Nat.ofNat_le_cast.mpr hdc]
  exact tendsto_alpha_zero_of_mul_lt_one B hdv hδ0
    (hδ.le.trans (div_le_one_of_le₀ hdc1 (by linarith))) ((lt_div_iff₀' (by linarith)).mp hδ)

/-- Threshold lower bound $\delta^* \ge 1 / (d_{c,\max} - 1)$ whenever $d_{v,\min} \ge 2$ and
$d_{c,\max} \ge 2$. -/
theorem inv_maxCheckDeg_sub_one_le_threshold (B : BivariateEdgeEnsemble)
    (hdv : 2 ≤ B.minVarDeg) (hdc : 2 ≤ B.maxCheckDeg) :
    1 / ((B.maxCheckDeg : ℝ) - 1) ≤ threshold B := by
  have hdc1 : (1 : ℝ) ≤ (B.maxCheckDeg : ℝ) - 1 := by
    linarith [show (2 : ℝ) ≤ B.maxCheckDeg from Nat.ofNat_le_cast.mpr hdc]
  have hc_le : 1 / ((B.maxCheckDeg : ℝ) - 1) ≤ 1 := div_le_one_of_le₀ hdc1 (by linarith)
  by_contra! hlt
  let m := (threshold B + 1 / ((B.maxCheckDeg : ℝ) - 1)) / 2
  have hm0 : 0 ≤ m := by dsimp [m]; linarith [threshold_nonneg B]
  have hm_lt : m < 1 / ((B.maxCheckDeg : ℝ) - 1) := by dsimp [m]; linarith
  have hle := le_threshold_of_tendsto_alpha_zero B hm0 (hm_lt.le.trans hc_le)
    (tendsto_alpha_zero_of_stability B hdv hdc hm0 hm_lt)
  dsimp [m] at hle; linarith

/-- Concrete `(3, 6)` regular bivariate edge ensemble witnessing joint satisfiability of
`2 ≤ minVarDeg` and `2 ≤ maxCheckDeg` with explicit sandwich bounds $1/5 \le \delta^* \le 1/2$. -/
noncomputable def regular36Ensemble : BivariateEdgeEnsemble where
  varDegs := {3}
  checkDegs := {6}
  jointProb := fun x y ↦ if x = 3 ∧ y = 6 then 1 else 0
  varDegs_pos := fun _ hx ↦ by simp only [Finset.mem_singleton] at hx; omega
  checkDegs_pos := fun _ hy ↦ by simp only [Finset.mem_singleton] at hy; omega
  jointProb_nonneg := fun _ _ ↦ by split_ifs <;> norm_num
  jointProb_support := fun _ _ hxy ↦ by
    simp only [Finset.mem_singleton] at hxy; rcases hxy with h | h <;> simp [h]
  sum_jointProb := by simp only [Finset.sum_singleton, and_self, ↓reduceIte]

/-- Non-vacuous threshold sandwich $1 / 5 \le \delta^* \le 1 / 2$ on `regular36Ensemble`. -/
theorem regular36Ensemble_threshold_bounds :
    (1 : ℝ) / 5 ≤ threshold regular36Ensemble ∧ threshold regular36Ensemble ≤ 1 / 2 := by
  have hdv : 2 ≤ regular36Ensemble.minVarDeg := by
    rw [BivariateEdgeEnsemble.le_minVarDeg_iff]; simp [regular36Ensemble]
  have hdc : regular36Ensemble.maxCheckDeg = 6 := le_antisymm
    (by rw [BivariateEdgeEnsemble.maxCheckDeg_le_iff]; simp [regular36Ensemble])
    (regular36Ensemble.le_maxCheckDeg (by simp [regular36Ensemble]))
  have hload : regular36Ensemble.normalizedLoad = 2 := by
    rw [BivariateEdgeEnsemble.normalizedLoad_def, BivariateEdgeEnsemble.avgCheckDeg_def,
      BivariateEdgeEnsemble.avgVarDeg_def, BivariateEdgeEnsemble.invAvgCheckDeg_def,
      BivariateEdgeEnsemble.invAvgVarDeg_def]
    have hm3 : regular36Ensemble.varEdgeMarginal 3 = 1 := by
      simp [BivariateEdgeEnsemble.varEdgeMarginal_apply, regular36Ensemble]
    have hm6 : regular36Ensemble.checkEdgeMarginal 6 = 1 := by
      simp [BivariateEdgeEnsemble.checkEdgeMarginal_apply, regular36Ensemble]
    rw [show regular36Ensemble.varDegs = {3} from rfl,
      show regular36Ensemble.checkDegs = {6} from rfl, Finset.sum_singleton, Finset.sum_singleton,
      hm3, hm6]
    norm_num
  refine ⟨by have h := inv_maxCheckDeg_sub_one_le_threshold regular36Ensemble hdv (by omega)
             rw [hdc] at h; norm_num at h; exact h,
    by have h := threshold_le_inv_normalizedLoad regular36Ensemble; rwa [hload] at h⟩

end Papers.arxiv_2211_07085

end
