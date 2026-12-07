module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Bikshapathi Gouda, Italo Atzeni, Antti
   Tölli, "Pilot-Aided Distributed Multi-Group Multicast Precoding Design for Cell-Free Massive
   MIMO", arXiv:2211.07172 (v1), https://arxiv.org/abs/2211.07172. Original paper copyright (c)
   2022 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2211_07172.Defs
public import Papers.arxiv_2211_07172.RealCalculus
public import Papers.arxiv_2211_07172.ProblemFormulation
public import Papers.arxiv_2211_07172.BestResponse
public import Papers.arxiv_2211_07172.GradientBased
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

/-!
# Formalization Notes Counterexamples and Joint Non-Vacuity Witnesses

Formalizes under standard Lean axioms genuine-carrier counterexamples and repaired identities for
all discrepancies in `README.md#formalization-notes` (`arXiv:2211.07172v2`, `JournalSC.tex`:
Proposition 1 `pro:1` lines 426–465, `eq:localMMSE` line 535, Theorem 1 `th:disStepDis` lines
564–589, Theorem 2 `th:grEqui`, `eq:Disulrx3`–`eq:bsbflocal` lines 716–734, Theorem 3 `th:disGsud`
lines 753–774), plus a `B = 2, G = 2, K = 4, M = 2, N = 2` joint non-vacuity witness.
-/

public section

namespace Papers.arxiv_2211_07172

open scoped BigOperators ComplexOrder InnerProductSpace Matrix

private lemma toEuclideanLin_ofLp_err {m n : Type*} [Fintype n] [DecidableEq n]
    (A : Matrix m n ℂ) (x : EuclideanSpace ℂ n) : (A.toEuclideanLin x).ofLp = A *ᵥ x.ofLp := rfl
private lemma sum_fin2_pair (g₀ : Fin 2) (f : Fin 2 → ℝ) :
    ∑ g : Fin 2, f g = f g₀ + f (1 - g₀) := by fin_cases g₀ <;> simp [Fin.sum_univ_two]; ring
private lemma erase_fin2 (g₀ : Fin 2) : Finset.univ.erase g₀ = {1 - g₀} := by
  fin_cases g₀ <;> decide
private lemma ne_one_sub_fin2 (g₀ : Fin 2) : g₀ ≠ 1 - g₀ := by fin_cases g₀ <;> decide
private lemma norm_sq_fin1 (x : EuclideanSpace ℂ (Fin 1)) : ‖x‖ ^ 2 = ‖x 0‖ ^ 2 := by
  simp [EuclideanSpace.norm_sq_eq]
private lemma sum_star_mul_eq_inner {n : ℕ} (p q : EuclideanSpace ℂ (Fin n)) :
    ∑ j : Fin n, star (p j) * q j = ⟪p, q⟫_ℂ := by
  rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct]
  exact Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _
private lemma vecMulVec_star_mulVec_apply {m n : ℕ} (u : EuclideanSpace ℂ (Fin m))
    (p q : EuclideanSpace ℂ (Fin n)) (i : Fin m) :
    (Matrix.vecMulVec u.ofLp (star p.ofLp) *ᵥ q.ofLp) i = ⟪p, q⟫_ℂ * u i := by
  simp only [Matrix.mulVec, dotProduct, Matrix.vecMulVec_apply, Pi.star_apply, mul_assoc,
    ← Finset.mul_sum, sum_star_mul_eq_inner, mul_comm]
private lemma effUplink_fin1 {B K : ℕ} (H : Fin B → Fin K → Matrix (Fin 1) (Fin 1) ℂ)
    (v : Fin K → EuclideanSpace ℂ (Fin 1)) (b : Fin B) (k : Fin K) :
    effUplinkChannel H v b k 0 = H b k 0 0 * v k 0 := by
  rw [effUplinkChannel_def]; change (H b k *ᵥ (v k).ofLp) 0 = _
  simp [Matrix.mulVec, dotProduct]
private lemma logb_two_strictMono_add_one {x y : ℝ} (hx : 0 ≤ x) (hxy : x < y) :
    Real.logb 2 (1 + x) < Real.logb 2 (1 + y) :=
  Real.logb_lt_logb (by norm_num) (by linarith) (by linarith)
private noncomputable def scalarOptCombiner {K M : ℕ}
    (H : Fin 1 → Fin K → Matrix (Fin M) (Fin 1) ℂ) (groupOf : Fin K → Fin 2)
    (w : Fin 1 → Fin 2 → EuclideanSpace ℂ (Fin M)) (k : Fin K) : EuclideanSpace ℂ (Fin 1) :=
  let a := effDownlinkChannel H w k (groupOf k) 0
  let b := effDownlinkChannel H w k (1 - groupOf k) 0
  WithLp.toLp 2 fun _ ↦ a / ((‖a‖ ^ 2 + ‖b‖ ^ 2 + 1 : ℝ) : ℂ)
private lemma fin2_scalar_mse_sinr {K M : ℕ} (H : Fin 1 → Fin K → Matrix (Fin M) (Fin 1) ℂ)
    (groupOf : Fin K → Fin 2) (w : Fin 1 → Fin 2 → EuclideanSpace ℂ (Fin M))
    (v : Fin K → EuclideanSpace ℂ (Fin 1)) (k : Fin K) :
    let a := effDownlinkChannel H w k (groupOf k) 0
    let b := effDownlinkChannel H w k (1 - groupOf k) 0; let D : ℝ := ‖a‖ ^ 2 + ‖b‖ ^ 2 + 1
    mse H groupOf 1 w (scalarOptCombiner H groupOf w) k = (‖b‖ ^ 2 + 1) / D ∧
    (‖b‖ ^ 2 + 1) / D ≤ mse H groupOf 1 w v k ∧ 1 / (1 + ‖a‖ ^ 2) ≤ mse H groupOf 1 w v k ∧
    (a = 0 → sinr H groupOf 1 w v k = 0) ∧ (0 < ‖a‖ ^ 2 → mse H groupOf 1 w v k ≤
      1 / (1 + ‖a‖ ^ 2) → sinr H groupOf 1 w v k = ‖a‖ ^ 2) := by
  intro a b D; have hD : 0 < D := by dsimp [D]; positivity
  have hin : ∀ (v' : Fin K → EuclideanSpace ℂ (Fin 1)) (g : Fin 2),
      ⟪v' k, effDownlinkChannel H w k g⟫_ℂ = star (v' k 0) * effDownlinkChannel H w k g 0 :=
    fun v' g ↦ by rw [← sum_star_mul_eq_inner, Fin.sum_univ_one]
  have hdecomp : ∀ v' : Fin K → EuclideanSpace ℂ (Fin 1), mse H groupOf 1 w v' k =
      (‖b‖ ^ 2 + 1) / D + ‖(D : ℂ) * v' k 0 - a‖ ^ 2 / D := fun v' ↦ by
    have hsq : ‖(D : ℂ) * v' k 0 - a‖ ^ 2 =
        D ^ 2 * ‖v' k 0‖ ^ 2 - 2 * (D * (star (v' k 0) * a).re) + ‖a‖ ^ 2 := by
      simp only [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, Complex.sub_re,
        Complex.sub_im, Complex.mul_re, Complex.mul_im, Complex.star_def, Complex.conj_re,
        Complex.conj_im, Complex.ofReal_re, Complex.ofReal_im]; ring
    rw [mse_def, sum_fin2_pair (groupOf k)]; simp only [hin, norm_mul, norm_star, mul_pow,
      norm_sq_fin1]
    change ‖v' k 0‖ ^ 2 * ‖a‖ ^ 2 + ‖v' k 0‖ ^ 2 * ‖b‖ ^ 2 - 2 * (star (v' k 0) * a).re +
      1 * ‖v' k 0‖ ^ 2 + 1 = _
    field_simp [hD.ne']; rw [hsq]; dsimp [D]; ring
  have hfr : 1 / (1 + ‖a‖ ^ 2) ≤ (‖b‖ ^ 2 + 1) / D := by
    rw [div_le_div_iff₀ (by positivity) hD]; dsimp [D]; nlinarith [sq_nonneg ‖b‖]
  have hlb : (‖b‖ ^ 2 + 1) / D ≤ mse H groupOf 1 w v k :=
    (hdecomp v).symm ▸ le_add_of_nonneg_right (by positivity)
  refine ⟨?_, hlb, hfr.trans hlb, fun ha0 ↦ ?_, fun ha hle ↦ ?_⟩
  · rw [hdecomp, show (D : ℂ) * scalarOptCombiner H groupOf w k 0 - a = 0 from by
      change (D : ℂ) * (a / D) - a = 0
      rw [mul_div_cancel₀ _ (Complex.ofReal_ne_zero.mpr hD.ne'), sub_self]]; simp
  · rw [sinr_def, hin, show effDownlinkChannel H w k (groupOf k) 0 = 0 from ha0]; simp
  · have hb0 : b = 0 := norm_eq_zero.mp (sq_eq_zero_iff.mp (by
      have hcr := (div_eq_div_iff hD.ne' (by positivity : 0 < 1 + ‖a‖ ^ 2).ne').mp
        (le_antisymm (hlb.trans hle) hfr)
      dsimp [D] at hcr; nlinarith [sq_nonneg ‖b‖]))
    have hy0 : (D : ℂ) * v k 0 - a = 0 := by
      have hd := hdecomp v; rw [le_antisymm (hle.trans hfr) hlb, left_eq_add] at hd
      simpa [hD.ne'] using hd
    have hv_ne : v k 0 ≠ 0 := fun hv0 ↦ by simp [hv0] at hy0; simp [hy0] at ha
    rw [sinr_def, erase_fin2 (groupOf k), Finset.sum_singleton, hin, hin, norm_sq_fin1]
    change ‖star (v k 0) * a‖ ^ 2 / (‖star (v k 0) * b‖ ^ 2 + 1 * ‖v k 0‖ ^ 2) = ‖a‖ ^ 2
    simp [hb0, mul_pow, hv_ne]

/-- Two-group assignment placing user `0` in group `0` and users `1, 2, 3, 4` in group `1`. -/
def ce1GroupOf (k : Fin 5) : Fin 2 := if k = 0 then 0 else 1
/-- Mutually orthogonal unit-norm single-receive-antenna channels `e_k ∈ ℂ^{5 × 1}`. -/
def ce1Channel : Fin 1 → Fin 5 → Matrix (Fin 5) (Fin 1) ℂ :=
  fun _ k ↦ Matrix.of fun m _ ↦ if m = k then 1 else 0

private lemma ce1_effDownlink (w : Fin 1 → Fin 2 → EuclideanSpace ℂ (Fin 5)) (k : Fin 5)
    (g : Fin 2) : effDownlinkChannel ce1Channel w k g 0 = w 0 g k := by
  rw [effDownlinkChannel_eq_sum, Fin.sum_univ_one]
  change ((ce1Channel 0 k)ᴴ *ᵥ (w 0 g).ofLp) 0 = _; simp [Matrix.mulVec, dotProduct, ce1Channel]
private noncomputable def ce1DiagPrec (p : Fin 5 → ℝ) :
    Fin 1 → Fin 2 → EuclideanSpace ℂ (Fin 5) :=
  fun _ g ↦ WithLp.toLp 2 fun m ↦ if ce1GroupOf m = g then (Real.sqrt (p m) : ℂ) else 0
private lemma ce1DiagPrec_spec {ρBs : ℝ} (p : Fin 5 → ℝ) (hp : ∀ k, 0 ≤ p k) :
    (∑ k : Fin 5, p k ≤ ρBs → perBsPowerFeasible ρBs (ce1DiagPrec p)) ∧
    ∀ k : Fin 5, mse ce1Channel ce1GroupOf 1 (ce1DiagPrec p)
      (scalarOptCombiner ce1Channel ce1GroupOf (ce1DiagPrec p)) k = 1 / (p k + 1) := by
  refine ⟨fun hsum ↦ ?_, fun k ↦ ?_⟩
  · rw [perBsPowerFeasible_iff]; intro b; fin_cases b; simp only [EuclideanSpace.norm_sq_eq]
    rw [Finset.sum_comm]; exact le_trans (Finset.sum_le_sum fun m _ ↦ by
      rw [sum_fin2_pair (ce1GroupOf m)]
      simp [ce1DiagPrec, ne_one_sub_fin2 (ce1GroupOf m), Real.sq_sqrt (hp m)]) hsum
  · rw [(fin2_scalar_mse_sinr ce1Channel ce1GroupOf (ce1DiagPrec p) 0 k).1]
    simp only [ce1_effDownlink, ce1DiagPrec, ↓reduceIte, ne_one_sub_fin2, norm_zero,
      Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _), Real.sq_sqrt (hp k)]; ring
private lemma weighted_inv_sum_bound {B C : ℝ} (c x : Fin 5 → ℝ) (hC : ∑ k, c k = C)
    (hc : ∀ k, 0 < c k) (hx : ∀ k, 0 < x k) (hS : ∑ k, x k ≤ B) :
    C ^ 2 / B ≤ ∑ k, c k ^ 2 / x k ∧
    (∑ k, c k ^ 2 / x k ≤ C ^ 2 / B → ∀ k, x k = c k * B / C) := by
  have hB : 0 < B := lt_of_lt_of_le (Finset.sum_pos (fun k _ ↦ hx k) Finset.univ_nonempty) hS
  have hC_pos : 0 < C := hC ▸ Finset.sum_pos (fun k _ ↦ hc k) Finset.univ_nonempty
  have hid : ∑ k, c k ^ 2 / x k - C ^ 2 / B = (C / B) ^ 2 * (B - ∑ k, x k) +
      ∑ k, (C * x k - c k * B) ^ 2 / (B ^ 2 * x k) := by
    have ht : ∀ k, c k ^ 2 / x k = 2 * (C / B) * c k - (C / B) ^ 2 * x k +
        (C * x k - c k * B) ^ 2 / (B ^ 2 * x k) := fun k ↦ by
      field_simp [hB.ne', (hx k).ne']; ring
    simp only [ht, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, hC]
    field_simp [hB.ne']; ring
  have hr2 : ∀ k, 0 ≤ (C * x k - c k * B) ^ 2 / (B ^ 2 * x k) := fun k ↦
    div_nonneg (sq_nonneg _) (mul_pos (sq_pos_of_pos hB) (hx k)).le
  have hr1 : 0 ≤ (C / B) ^ 2 * (B - ∑ k, x k) := mul_nonneg (sq_nonneg _) (by linarith)
  refine ⟨by linarith [Finset.sum_nonneg (s := Finset.univ) fun k _ ↦ hr2 k], fun hopt k ↦ ?_⟩
  have hk0 : (C * x k - c k * B) ^ 2 / (B ^ 2 * x k) = 0 := le_antisymm
    (le_trans (Finset.single_le_sum (fun j _ ↦ hr2 j) (Finset.mem_univ k)) (by linarith)) (hr2 k)
  rw [div_eq_zero_iff, sq_eq_zero_iff] at hk0
  exact (eq_div_iff hC_pos.ne').mpr
    (by linarith [hk0.resolve_right (mul_pos (sq_pos_of_pos hB) (hx k)).ne'])
private lemma ce1_x_sum_le {ρBs : ℝ} {w : Fin 1 → Fin 2 → EuclideanSpace ℂ (Fin 5)}
    (hw : perBsPowerFeasible ρBs w) :
    ∑ k : Fin 5, (1 + ‖w 0 (ce1GroupOf k) k‖ ^ 2) ≤ ρBs + 5 := by
  have hw0 := (perBsPowerFeasible_iff ρBs w).mp hw 0
  simp only [EuclideanSpace.norm_sq_eq] at hw0; rw [Finset.sum_comm] at hw0
  have hp : ∑ k : Fin 5, ‖w 0 (ce1GroupOf k) k‖ ^ 2 ≤ ρBs := le_trans (Finset.sum_le_sum fun k _ ↦
    by rw [sum_fin2_pair (ce1GroupOf k)]; linarith [sq_nonneg ‖w 0 (1 - ce1GroupOf k) k‖]) hw0
  simp [Finset.sum_add_distrib]; linarith

/-- Multi-group violation of the intra-group rate-sandwich inequalities: on `(ce1Channel,
ce1GroupOf)` with unit noise variance and uniform weights, group `0`'s high-SNR sum-MSE power
share `ρBs / 5` is strictly smaller than its sum-group-MSE share `ρBs / 3`, and for every
`ρBs > 1`, global minimizers exist and every global sum-MSE minimizer and sum-group-MSE minimizer
violate both intra-group rate-sandwich bounds. -/
theorem ce1_rate_sandwich_violation {ρBs : ℝ} (hρ : 1 < ρBs) :
    let fS := weightedSumMse ce1Channel ce1GroupOf 1 (fun _ ↦ 1)
    let fSG := sumGroupMse ce1Channel ce1GroupOf 1
    let R := fun w v k ↦ Real.logb 2 (1 + sinr ce1Channel ce1GroupOf 1 w v k)
    ρBs * (1 / (1 + Real.sqrt 16)) < ρBs * (1 / (1 + Real.sqrt 4)) ∧
    (∃ wS vS, perBsPowerFeasible ρBs wS ∧ ∀ w v, perBsPowerFeasible ρBs w → fS wS vS ≤ fS w v) ∧
    (∃ wSG vSG, perBsPowerFeasible ρBs wSG ∧
      ∀ w v, perBsPowerFeasible ρBs w → fSG wSG vSG ≤ fSG w v) ∧
    ∀ wS vS wSG vSG, perBsPowerFeasible ρBs wS →
      (∀ w v, perBsPowerFeasible ρBs w → fS wS vS ≤ fS w v) → perBsPowerFeasible ρBs wSG →
      (∀ w v, perBsPowerFeasible ρBs w → fSG wSG vSG ≤ fSG w v) →
      (∀ k' ∈ groupMembers ce1GroupOf 0, R wS vS k' < R wSG vSG 0) ∧
      (∀ k ∈ groupMembers ce1GroupOf 1, ∀ k' ∈ groupMembers ce1GroupOf 1,
        R wSG vSG k < R wS vS k') := by
  intro fS fSG R; have hρ5 : ρBs + 5 ≠ 0 := by linarith
  have hpow : ρBs * (1 / (1 + Real.sqrt 16)) < ρBs * (1 / (1 + Real.sqrt 4)) := by
    rw [show (16 : ℝ) = 4 ^ 2 by norm_num, show (4 : ℝ) = 2 ^ 2 by norm_num,
      Real.sqrt_sq (by norm_num), Real.sqrt_sq (by norm_num)]; linarith
  have hG0 : groupMembers ce1GroupOf 0 = {0} := by
    ext k; simp only [mem_groupMembers]; revert k; decide
  have hGne : ∀ g : Fin 2, (groupMembers ce1GroupOf g).Nonempty := fun g ↦ by
    fin_cases g; exacts [⟨0, by simp [ce1GroupOf]⟩, ⟨1, by simp [ce1GroupOf]⟩]
  have hm_lb : ∀ w v (k : Fin 5), 1 / (1 + ‖w 0 (ce1GroupOf k) k‖ ^ 2) ≤
      mse ce1Channel ce1GroupOf 1 w v k := fun w v k ↦ by
    simpa [ce1_effDownlink] using (fin2_scalar_mse_sinr ce1Channel ce1GroupOf w v k).2.2.1
  have hs_char : ∀ w v (k : Fin 5) {s : ℝ}, 0 < s → ‖w 0 (ce1GroupOf k) k‖ ^ 2 = s →
      mse ce1Channel ce1GroupOf 1 w v k ≤ 1 / (1 + s) → sinr ce1Channel ce1GroupOf 1 w v k = s :=
    fun w v k s hs hw hle ↦ by
      have h := (fin2_scalar_mse_sinr ce1Channel ce1GroupOf w v k).2.2.2.2
      simp only [ce1_effDownlink, hw] at h; exact h hs hle
  let pS : Fin 5 → ℝ := fun _ ↦ ρBs / 5; let wS₀ := ce1DiagPrec pS
  let vS₀ := scalarOptCombiner ce1Channel ce1GroupOf wS₀
  have hpS := ce1DiagPrec_spec (ρBs := ρBs) pS fun _ ↦ by dsimp [pS]; linarith
  have hwS₀ : perBsPowerFeasible ρBs wS₀ := hpS.1 (by simp [pS]; linarith)
  have hvS₀ : fS wS₀ vS₀ = 25 / (ρBs + 5) := by
    simp only [fS, weightedSumMse_def, one_mul, wS₀, vS₀, hpS.2, pS, Finset.sum_const,
      Finset.card_fin, nsmul_eq_mul, Nat.cast_ofNat]; field_simp [hρ5]; ring
  let pSG : Fin 5 → ℝ := fun m ↦ if m = 0 then (ρBs + 2) / 3 else (ρBs - 1) / 6
  let wSG₀ := ce1DiagPrec pSG; let vSG₀ := scalarOptCombiner ce1Channel ce1GroupOf wSG₀
  have hpSG := ce1DiagPrec_spec (ρBs := ρBs) pSG fun m ↦ by dsimp [pSG]; split_ifs <;> linarith
  have hwSG₀ : perBsPowerFeasible ρBs wSG₀ := hpSG.1 (by
    rw [Fin.sum_univ_five]; simp only [pSG, Fin.isValue, ↓reduceIte, one_ne_zero, Fin.reduceEq]
    linarith)
  have hvSG₀ : fSG wSG₀ vSG₀ = 9 / (ρBs + 5) := by
    have hm1 : ∀ k ∈ groupMembers ce1GroupOf 1,
        mse ce1Channel ce1GroupOf 1 wSG₀ vSG₀ k = 6 / (ρBs + 5) := fun k hk ↦ by
      have hk0 : k ≠ 0 := fun h ↦ by subst h; simp [ce1GroupOf] at hk
      rw [hpSG.2 k]; simp only [pSG, hk0, ↓reduceIte]; field_simp [hρ5]; ring
    dsimp only [fSG]; rw [sumGroupMse_of_nonempty _ _ _ _ _ hGne, Fin.sum_univ_two,
      show (groupMembers ce1GroupOf 0).sup' (hGne 0) _ = 3 / (ρBs + 5) by
        simp only [hG0, Finset.sup'_singleton, wSG₀, vSG₀, hpSG.2 0, pSG, ↓reduceIte]
        field_simp [hρ5]; ring,
      le_antisymm (Finset.sup'_le _ _ fun k hk ↦ (hm1 k hk).le) ((hm1 1 (by simp [ce1GroupOf])
        ).symm.trans_le (Finset.le_sup' (f := mse ce1Channel ce1GroupOf 1 wSG₀ vSG₀)
          (by simp [ce1GroupOf])))]
    ring
  have hS_char : ∀ w v, perBsPowerFeasible ρBs w → 25 / (ρBs + 5) ≤ fS w v ∧
      (fS w v ≤ 25 / (ρBs + 5) → ∀ k : Fin 5, sinr ce1Channel ce1GroupOf 1 w v k = ρBs / 5) :=
    fun w v hw ↦ by
      let x : Fin 5 → ℝ := fun k ↦ 1 + ‖w 0 (ce1GroupOf k) k‖ ^ 2
      have hcs := weighted_inv_sum_bound (C := 5) (fun _ ↦ 1) x (by simp) (fun _ ↦ zero_lt_one)
        (fun k ↦ by dsimp [x]; positivity) (ce1_x_sum_le hw)
      simp only [one_pow, one_mul, show (5 : ℝ) ^ 2 = 25 by norm_num] at hcs
      have hge : ∑ k : Fin 5, 1 / x k ≤ fS w v := by
        dsimp [fS]; rw [weightedSumMse_def]
        exact Finset.sum_le_sum fun k _ ↦ by simp only [one_mul]; exact hm_lb w v k
      refine ⟨hcs.1.trans hge, fun hopt k ↦ ?_⟩
      have hxk := hcs.2 (hge.trans hopt)
      have hsub := Finset.single_le_sum (f := fun j ↦ mse ce1Channel ce1GroupOf 1 w v j - 1 / x j)
        (fun j _ ↦ sub_nonneg.mpr (hm_lb w v j)) (Finset.mem_univ k)
      rw [Finset.sum_sub_distrib] at hsub
      dsimp [fS] at hopt; rw [weightedSumMse_def] at hopt; simp only [one_mul] at hopt
      exact hs_char w v k (by linarith) (by have := hxk k; dsimp [x] at this; linarith) (by
        rw [show 1 / (1 + ρBs / 5) = 1 / ((ρBs + 5) / 5) by field_simp [hρ5]; ring, ← hxk k]
        linarith [hcs.1])
  have hSG_char : ∀ w v, perBsPowerFeasible ρBs w → 9 / (ρBs + 5) ≤ fSG w v ∧
      (fSG w v ≤ 9 / (ρBs + 5) → sinr ce1Channel ce1GroupOf 1 w v 0 = (ρBs + 2) / 3 ∧
        ∀ k ∈ groupMembers ce1GroupOf 1, sinr ce1Channel ce1GroupOf 1 w v k = (ρBs - 1) / 6) :=
    fun w v hw ↦ by
      let x : Fin 5 → ℝ := fun k ↦ 1 + ‖w 0 (ce1GroupOf k) k‖ ^ 2
      let c : Fin 5 → ℝ := fun k ↦ if k = 0 then 1 else 1 / 2
      have hcs := weighted_inv_sum_bound (C := 3) c x (by simp [Fin.sum_univ_five, c]; norm_num)
        (fun k ↦ by dsimp [c]; split_ifs <;> norm_num) (fun k ↦ by dsimp [x]; positivity)
        (ce1_x_sum_le hw)
      rw [show (3 : ℝ) ^ 2 = 9 by norm_num] at hcs
      dsimp [fSG]; rw [sumGroupMse_of_nonempty ce1Channel ce1GroupOf 1 w v hGne, Fin.sum_univ_two]
      set M₀ := (groupMembers ce1GroupOf 0).sup' (hGne 0) (mse ce1Channel ce1GroupOf 1 w v)
      set M₁ := (groupMembers ce1GroupOf 1).sup' (hGne 1) (mse ce1Channel ce1GroupOf 1 w v)
      have hm0 : 1 / x 0 ≤ M₀ := by simp only [M₀, hG0, Finset.sup'_singleton]; exact hm_lb w v 0
      have hm_mem : ∀ k ∈ groupMembers ce1GroupOf 1, 1 / x k ≤ M₁ := fun k hk ↦
        le_trans (hm_lb w v k) (Finset.le_sup' (f := mse ce1Channel ce1GroupOf 1 w v) hk)
      have hcs_le_M : ∑ k : Fin 5, c k ^ 2 / x k ≤ M₀ + M₁ := by
        have hm' : ∀ k : Fin 5, k ≠ 0 → 1 / x k ≤ M₁ := fun k hk ↦
          hm_mem k (by simp [ce1GroupOf, hk])
        rw [Fin.sum_univ_five]; simp only [c, Fin.isValue, ↓reduceIte, one_ne_zero, Fin.reduceEq,
          one_pow, show ∀ t : ℝ, (1 / 2 : ℝ) ^ 2 / t = (1 / 4) * (1 / t) from fun _ ↦ by ring]
        linarith [hm0, hm' 1 (by decide), hm' 2 (by decide), hm' 3 (by decide), hm' 4 (by decide)]
      refine ⟨hcs.1.trans hcs_le_M, fun hopt ↦ ?_⟩
      have hxk := hcs.2 (hcs_le_M.trans hopt)
      have hx0 : x 0 = (ρBs + 5) / 3 := by simpa [c] using hxk 0
      have hx1 : ∀ k ∈ groupMembers ce1GroupOf 1, x k = (ρBs + 5) / 6 := fun k hk ↦ by
        have hne : k ≠ 0 := fun h0 ↦ by subst h0; simp [ce1GroupOf] at hk
        have h := hxk k; simp only [c, hne, ↓reduceIte] at h; linarith
      have hm0' : 3 / (ρBs + 5) ≤ M₀ := by
        calc (3 : ℝ) / (ρBs + 5) = 1 / x 0 := by rw [hx0]; field_simp [hρ5]
          _ ≤ M₀ := hm0
      have hm1' : 6 / (ρBs + 5) ≤ M₁ := by
        have h1m : (1 : Fin 5) ∈ groupMembers ce1GroupOf 1 := by simp [ce1GroupOf]
        calc (6 : ℝ) / (ρBs + 5) = 1 / x 1 := by rw [hx1 1 h1m]; field_simp [hρ5]
          _ ≤ M₁ := hm_mem 1 h1m
      have hsum9 : (3 : ℝ) / (ρBs + 5) + 6 / (ρBs + 5) = 9 / (ρBs + 5) := by ring
      refine ⟨hs_char w v 0 (by linarith) (by dsimp [x] at hx0; linarith) (by
          have : M₀ = mse ce1Channel ce1GroupOf 1 w v 0 := by simp [M₀, hG0]
          rw [show 1 / (1 + (ρBs + 2) / 3) = 3 / (ρBs + 5) by field_simp [hρ5]; ring]; linarith),
        fun k hk ↦ hs_char w v k (by linarith)
          (by have h := hx1 k hk; dsimp [x] at h; linarith) (by
          have := Finset.le_sup' (f := mse ce1Channel ce1GroupOf 1 w v) hk
          rw [show 1 / (1 + (ρBs - 1) / 6) = 6 / (ρBs + 5) by field_simp [hρ5]; ring]; linarith)⟩
  refine ⟨hpow, ⟨wS₀, vS₀, hwS₀, fun w v hw ↦ hvS₀ ▸ (hS_char w v hw).1⟩,
    ⟨wSG₀, vSG₀, hwSG₀, fun w v hw ↦ hvSG₀ ▸ (hSG_char w v hw).1⟩,
    fun wS vS wSG vSG hwS hS_opt hwSG hSG_opt ↦ ?_⟩
  have hS_sinr := (hS_char wS vS hwS).2 (hvS₀ ▸ hS_opt wS₀ vS₀ hwS₀)
  have hSG_sinr := (hSG_char wSG vSG hwSG).2 (hvSG₀ ▸ hSG_opt wSG₀ vSG₀ hwSG₀)
  exact ⟨fun k' _ ↦ by
      dsimp only [R]; rw [hS_sinr k', hSG_sinr.1]
      exact logb_two_strictMono_add_one (by linarith) (by linarith),
    fun k hk k' _ ↦ by
      dsimp only [R]; rw [hSG_sinr.2 k hk, hS_sinr k']
      exact logb_two_strictMono_add_one (by linarith) (by linarith)⟩

/-- Two-group assignment placing user `0` in group `0` and users `1, 2` in group `1`. -/
def ce2GroupOf (k : Fin 3) : Fin 2 := if k = 0 then 0 else 1
/-- Single-antenna nonzero scalar channels with gain `2` for user `0` and `1` for users `1, 2`. -/
def ce2Channel : Fin 1 → Fin 3 → Matrix (Fin 1) (Fin 1) ℂ :=
  fun _ k ↦ Matrix.of fun _ _ ↦ if k = 0 then 2 else 1

private lemma ce2_effDownlink (w : Fin 1 → Fin 2 → EuclideanSpace ℂ (Fin 1)) (k : Fin 3)
    (g : Fin 2) : effDownlinkChannel ce2Channel w k g 0 =
      (if k = 0 then (2 : ℂ) else 1) * w 0 g 0 := by
  rw [effDownlinkChannel_eq_sum, Fin.sum_univ_one]
  change ((ce2Channel 0 k)ᴴ *ᵥ (w 0 g).ofLp) 0 = _
  simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_one, Matrix.conjTranspose_apply, ce2Channel,
    Matrix.of_apply]; fin_cases k <;> simp
private lemma ce2_real_opt {ρBs p₀ p₁ : ℝ} (hρ : 1 / 2 < ρBs) (hp₀ : 0 ≤ p₀) (hp₁ : 0 ≤ p₁)
    (hp : p₀ + p₁ ≤ ρBs) :
    let f₀ := (4 * p₁ + 1) / (4 * (p₀ + p₁) + 1); let f₁ := (p₀ + 1) / (p₀ + p₁ + 1)
    (1 + 2 / (ρBs + 1) ≤ f₀ + 2 * f₁ ∧ (f₀ + 2 * f₁ ≤ 1 + 2 / (ρBs + 1) → p₀ = 0 ∧ p₁ = ρBs)) ∧
    (1 + 1 / (4 * ρBs + 1) ≤ f₀ + f₁ ∧
      (f₀ + f₁ ≤ 1 + 1 / (4 * ρBs + 1) → p₀ = ρBs ∧ p₁ = 0)) := by
  intro f₀ f₁; set S := p₀ + p₁
  have hS0 : 0 ≤ S := add_nonneg hp₀ hp₁
  have hD₁ : 0 < (4 * S + 1) * (S + 1) * (ρBs + 1) := by positivity
  have hD₂ : 0 < (4 * S + 1) * (S + 1) * (4 * ρBs + 1) := by positivity
  have h2ρ : 0 < 2 * ρBs - 1 := by linarith
  have hpS : 0 ≤ ρBs - S := by linarith
  have h4 : 0 ≤ p₀ + 4 * p₁ + 1 := by positivity
  have hid₁ : (f₀ + 2 * f₁ - (1 + 2 / (ρBs + 1))) * ((4 * S + 1) * (S + 1) * (ρBs + 1)) =
      2 * p₀ * (2 * ρBs - 1) * (S + 1) + 2 * (ρBs - S) * (p₀ + 4 * p₁ + 1) := by
    dsimp [f₀, f₁, S]
    field_simp [show 4 * S + 1 ≠ 0 by linarith, show S + 1 ≠ 0 by linarith,
      show ρBs + 1 ≠ 0 by linarith]; ring
  have hid₂ : (f₀ + f₁ - (1 + 1 / (4 * ρBs + 1))) * ((4 * S + 1) * (S + 1) * (4 * ρBs + 1)) =
      3 * p₁ * (4 * S + 1) + 4 * (ρBs - S) * (p₀ + 4 * p₁ + 1) := by
    dsimp [f₀, f₁, S]
    field_simp [show 4 * S + 1 ≠ 0 by linarith, show S + 1 ≠ 0 by linarith,
      show 4 * ρBs + 1 ≠ 0 by linarith]; ring
  have hnn₁ : 0 ≤ 2 * p₀ * (2 * ρBs - 1) * (S + 1) + 2 * (ρBs - S) * (p₀ + 4 * p₁ + 1) :=
    by positivity
  have hnn₂ : 0 ≤ 3 * p₁ * (4 * S + 1) + 4 * (ρBs - S) * (p₀ + 4 * p₁ + 1) := by positivity
  refine ⟨⟨by linarith [nonneg_of_mul_nonneg_left (hid₁.symm ▸ hnn₁) hD₁], fun hle ↦ ?_⟩,
    ⟨by linarith [nonneg_of_mul_nonneg_left (hid₂.symm ▸ hnn₂) hD₂], fun hle ↦ ?_⟩⟩
  · have hle0 : 2 * p₀ * (2 * ρBs - 1) * (S + 1) + 2 * (ρBs - S) * (p₀ + 4 * p₁ + 1) ≤ 0 :=
      hid₁ ▸ mul_nonpos_of_nonpos_of_nonneg (by linarith) hD₁.le
    have hpos : 0 < (2 * ρBs - 1) * (S + 1) := mul_pos h2ρ (by linarith)
    have hmul₁ : 0 ≤ (ρBs - S) * (p₀ + 4 * p₁ + 1) := mul_nonneg hpS h4
    have hmul₂ : 0 ≤ p₀ * ((2 * ρBs - 1) * (S + 1)) := mul_nonneg hp₀ hpos.le
    have hp0 : p₀ = 0 := (mul_eq_zero.mp (le_antisymm (by linarith) hmul₂)).resolve_right hpos.ne'
    have hS : ρBs - S = 0 := (mul_eq_zero.mp (le_antisymm (by linarith) hmul₁)).resolve_right
      (by linarith)
    exact ⟨hp0, by dsimp [S] at hS; linarith⟩
  · have hle0 : 3 * p₁ * (4 * S + 1) + 4 * (ρBs - S) * (p₀ + 4 * p₁ + 1) ≤ 0 :=
      hid₂ ▸ mul_nonpos_of_nonpos_of_nonneg (by linarith) hD₂.le
    have h4S : 0 ≤ 4 * S + 1 := by linarith
    have hmul₁ : 0 ≤ (ρBs - S) * (p₀ + 4 * p₁ + 1) := mul_nonneg hpS h4
    have hmul₂ : 0 ≤ p₁ * (4 * S + 1) := mul_nonneg hp₁ h4S
    have hp1 : p₁ = 0 := (mul_eq_zero.mp (le_antisymm (by linarith) hmul₂)).resolve_right
      (by linarith)
    have hS : ρBs - S = 0 := (mul_eq_zero.mp (le_antisymm (by linarith) hmul₁)).resolve_right
      (by linarith)
    exact ⟨by dsimp [S] at hS; linarith, hp1⟩

/-- Necessity of spatial degrees of freedom for asymptotic sum-MSE and sum-group-MSE rate
equivalence: on `(ce2Channel, ce2GroupOf)` (`B = M = N = 1 < G = 2`), for every `ρBs > 1 / 2`,
global minimizers exist and every global sum-MSE and sum-group-MSE minimizer yield
`R_0^{S-MSE} = 0`, `R_0^{SG-MSE} = log₂(1 + 4 ρBs)`, `R_1^{S-MSE} = log₂(1 + ρBs)`,
`R_1^{SG-MSE} = 0`, and `|R_1^{S-MSE} - R_1^{SG-MSE}| / R_1^{S-MSE} = 1`. -/
theorem ce2_no_spatial_dof_rate_divergence {ρBs : ℝ} (hρ : 1 / 2 < ρBs) :
    let fS := weightedSumMse ce2Channel ce2GroupOf 1 (fun _ ↦ 1)
    let fSG := sumGroupMse ce2Channel ce2GroupOf 1
    let R := fun w v k ↦ Real.logb 2 (1 + sinr ce2Channel ce2GroupOf 1 w v k)
    (∃ wS vS, perBsPowerFeasible ρBs wS ∧ ∀ w v, perBsPowerFeasible ρBs w → fS wS vS ≤ fS w v) ∧
    (∃ wSG vSG, perBsPowerFeasible ρBs wSG ∧
      ∀ w v, perBsPowerFeasible ρBs w → fSG wSG vSG ≤ fSG w v) ∧
    ∀ wS vS wSG vSG, perBsPowerFeasible ρBs wS →
      (∀ w v, perBsPowerFeasible ρBs w → fS wS vS ≤ fS w v) → perBsPowerFeasible ρBs wSG →
      (∀ w v, perBsPowerFeasible ρBs w → fSG wSG vSG ≤ fSG w v) →
      R wS vS 0 = 0 ∧ R wSG vSG 0 = Real.logb 2 (1 + 4 * ρBs) ∧
        R wS vS 1 = Real.logb 2 (1 + ρBs) ∧ R wSG vSG 1 = 0 ∧
        |R wS vS 1 - R wSG vSG 1| / R wS vS 1 = 1 := by
  intro fS fSG R; have hρ0 : 0 < ρBs := by linarith
  let wU : Fin 2 → Fin 1 → Fin 2 → EuclideanSpace ℂ (Fin 1) :=
    fun g₀ _ g ↦ WithLp.toLp 2 fun _ ↦ if g = g₀ then (Real.sqrt ρBs : ℂ) else 0
  have hwU_feas : ∀ g₀, perBsPowerFeasible ρBs (wU g₀) := fun g₀ ↦ by
    rw [perBsPowerFeasible_iff]; intro b; fin_cases b; fin_cases g₀ <;>
      simp [Fin.sum_univ_two, norm_sq_fin1, wU, Real.sq_sqrt hρ0.le]
  have hGne : ∀ g : Fin 2, (groupMembers ce2GroupOf g).Nonempty := fun g ↦ by
    fin_cases g; exacts [⟨0, by simp [ce2GroupOf]⟩, ⟨1, by simp [ce2GroupOf]⟩]
  have hG0 : groupMembers ce2GroupOf 0 = {0} := by
    ext k; simp only [mem_groupMembers]; revert k; decide
  have h0m : (0 : Fin 3) ∈ groupMembers ce2GroupOf 0 := by simp [ce2GroupOf]
  have h1m : (1 : Fin 3) ∈ groupMembers ce2GroupOf 1 := by simp [ce2GroupOf]
  have hm_char : ∀ w v, perBsPowerFeasible ρBs w →
      let p₀ := ‖w 0 0 0‖ ^ 2; let p₁ := ‖w 0 1 0‖ ^ 2; let S := p₀ + p₁
      let v₀ := scalarOptCombiner ce2Channel ce2GroupOf w
      S ≤ ρBs ∧ mse ce2Channel ce2GroupOf 1 w v₀ 0 = (4 * p₁ + 1) / (4 * S + 1) ∧
      (∀ k : Fin 3, k ≠ 0 → mse ce2Channel ce2GroupOf 1 w v₀ k = (p₀ + 1) / (S + 1)) ∧
      (4 * p₁ + 1) / (4 * S + 1) ≤ mse ce2Channel ce2GroupOf 1 w v 0 ∧
      (∀ k : Fin 3, k ≠ 0 → (p₀ + 1) / (S + 1) ≤ mse ce2Channel ce2GroupOf 1 w v k) :=
    fun w v hw ↦ by
      have hp : ‖w 0 0 0‖ ^ 2 + ‖w 0 1 0‖ ^ 2 ≤ ρBs := by
        simpa [Fin.sum_univ_two, norm_sq_fin1] using (perBsPowerFeasible_iff ρBs w).mp hw 0
      have h := fun k ↦ fin2_scalar_mse_sinr ce2Channel ce2GroupOf w v k
      have h00 := (h 0).1; have h01 := (h 0).2.1
      simp only [ce2_effDownlink, ce2GroupOf, ↓reduceIte, sub_zero, norm_mul,
        Complex.norm_ofNat, mul_pow] at h00 h01
      have h1 : (2 : ℝ) ^ 2 * ‖w 0 0 0‖ ^ 2 + 2 ^ 2 * ‖w 0 1 0‖ ^ 2 + 1 =
          4 * (‖w 0 0 0‖ ^ 2 + ‖w 0 1 0‖ ^ 2) + 1 := by ring
      have h2 : (2 : ℝ) ^ 2 * ‖w 0 1 0‖ ^ 2 + 1 = 4 * ‖w 0 1 0‖ ^ 2 + 1 := by ring
      have hk : ∀ k : Fin 3, k ≠ 0 →
          mse ce2Channel ce2GroupOf 1 w (scalarOptCombiner ce2Channel ce2GroupOf w) k =
            (‖w 0 0 0‖ ^ 2 + 1) / (‖w 0 0 0‖ ^ 2 + ‖w 0 1 0‖ ^ 2 + 1) ∧
          (‖w 0 0 0‖ ^ 2 + 1) / (‖w 0 0 0‖ ^ 2 + ‖w 0 1 0‖ ^ 2 + 1) ≤
            mse ce2Channel ce2GroupOf 1 w v k := fun k hk ↦ by
        have hk1 := (h k).1; have hk2 := (h k).2.1
        simp only [ce2_effDownlink, ce2GroupOf, hk, ↓reduceIte, sub_self, one_mul,
          add_comm (‖w 0 1 0‖ ^ 2)] at hk1 hk2
        exact ⟨hk1, hk2⟩
      exact ⟨hp, by simpa [h1, h2] using h00, fun k hne ↦ (hk k hne).1,
        by simpa [h1, h2] using h01, fun k hne ↦ (hk k hne).2⟩
  have hwU_sq : ∀ g₀ g : Fin 2, ‖wU g₀ 0 g 0‖ ^ 2 = if g = g₀ then ρBs else 0 := fun g₀ g ↦ by
    fin_cases g₀ <;> fin_cases g <;> simp [wU, Real.sq_sqrt hρ0.le]
  let vS₀ := scalarOptCombiner ce2Channel ce2GroupOf (wU 1)
  let vSG₀ := scalarOptCombiner ce2Channel ce2GroupOf (wU 0)
  have hwS₀_val : fS (wU 1) vS₀ = 1 + 2 / (ρBs + 1) := by
    obtain ⟨_, he0, hek, _⟩ := hm_char (wU 1) vS₀ (hwU_feas 1)
    dsimp [fS]; rw [weightedSumMse_def, Fin.sum_univ_three, one_mul, one_mul, one_mul, he0,
      hek 1 (by decide), hek 2 (by decide), hwU_sq 1 0, hwU_sq 1 1]
    simp only [Fin.isValue, zero_ne_one, ↓reduceIte, zero_add]
    field_simp [show 4 * ρBs + 1 ≠ 0 by linarith, show ρBs + 1 ≠ 0 by linarith]; ring
  have hwSG₀_val : fSG (wU 0) vSG₀ = 1 + 1 / (4 * ρBs + 1) := by
    obtain ⟨_, he0, hek, _⟩ := hm_char (wU 0) vSG₀ (hwU_feas 0)
    have h12 : ∀ k ∈ groupMembers ce2GroupOf 1,
        mse ce2Channel ce2GroupOf 1 (wU 0) vSG₀ k = 1 := fun k hk ↦ by
      rw [hek k (fun h0 ↦ by subst h0; simp [ce2GroupOf] at hk), hwU_sq 0 0, hwU_sq 0 1]
      simp only [Fin.isValue, ↓reduceIte, one_ne_zero, add_zero]; exact div_self (by linarith)
    dsimp [fSG]; rw [sumGroupMse_of_nonempty _ _ _ _ _ hGne, Fin.sum_univ_two,
      le_antisymm (Finset.sup'_le _ _ fun k hk ↦ (h12 k hk).le) ((h12 1 h1m).symm.trans_le
        (Finset.le_sup' (f := mse ce2Channel ce2GroupOf 1 (wU 0) vSG₀) h1m))]
    simp only [hG0, Finset.sup'_singleton]; rw [he0, hwU_sq 0 0, hwU_sq 0 1]
    simp only [Fin.isValue, ↓reduceIte, one_ne_zero, add_zero]; ring
  refine ⟨⟨wU 1, vS₀, hwU_feas 1, fun w v hw ↦ by
      obtain ⟨hp, _, _, hm0, hmk⟩ := hm_char w v hw
      have hr := (ce2_real_opt hρ (sq_nonneg _) (sq_nonneg _) hp).1.1
      rw [hwS₀_val]; simp only [fS, weightedSumMse_def, Fin.sum_univ_three, one_mul]
      linarith [hmk 1 (by decide), hmk 2 (by decide)]⟩,
    ⟨wU 0, vSG₀, hwU_feas 0, fun w v hw ↦ by
      obtain ⟨hp, _, _, hm0, hmk⟩ := hm_char w v hw
      have hr := (ce2_real_opt hρ (sq_nonneg _) (sq_nonneg _) hp).2.1
      rw [hwSG₀_val]; dsimp [fSG]; rw [sumGroupMse_of_nonempty _ _ _ _ _ hGne, Fin.sum_univ_two]
      linarith [hmk 1 (by decide), Finset.le_sup' (f := mse ce2Channel ce2GroupOf 1 w v) h0m,
        Finset.le_sup' (f := mse ce2Channel ce2GroupOf 1 w v) h1m]⟩,
    fun wS vS wSG vSG hwS hS_opt hwSG hSG_opt ↦ ?_⟩
  have hR_zero : ∀ w v k, ‖w 0 (ce2GroupOf k) 0‖ ^ 2 = 0 → R w v k = 0 := fun w v k hw0 ↦ by
    simp [R, (fin2_scalar_mse_sinr ce2Channel ce2GroupOf w v k).2.2.2.1
      (by simp [ce2_effDownlink, norm_eq_zero.mp (sq_eq_zero_iff.mp hw0)])]
  have hR_eq : ∀ w v k s, 0 < s → ‖effDownlinkChannel ce2Channel w k (ce2GroupOf k) 0‖ ^ 2 = s →
      mse ce2Channel ce2GroupOf 1 w v k ≤ 1 / (1 + s) → R w v k = Real.logb 2 (1 + s) :=
    fun w v k s hs ha hle ↦ by
      have h := (fin2_scalar_mse_sinr ce2Channel ce2GroupOf w v k).2.2.2.2
      rw [ha] at h; simp [R, h hs hle]
  have hS_le : fS wS vS ≤ 1 + 2 / (ρBs + 1) := hwS₀_val ▸ hS_opt _ _ (hwU_feas 1)
  obtain ⟨hpS, _, _, hm0S, hmkS⟩ := hm_char wS vS hwS
  simp only [fS, weightedSumMse_def, Fin.sum_univ_three, one_mul] at hS_le
  have hpS_vals := (ce2_real_opt hρ (sq_nonneg _) (sq_nonneg _) hpS).1.2 (by
    linarith [hmkS 1 (by decide), hmkS 2 (by decide)])
  have hRS1 : R wS vS 1 = Real.logb 2 (1 + ρBs) := by
    have hm0 := hm0S; have hm2 := hmkS 2 (by decide)
    rw [hpS_vals.1, hpS_vals.2, zero_add, div_self (by linarith)] at hm0
    rw [hpS_vals.1, hpS_vals.2, zero_add, zero_add] at hm2
    refine hR_eq wS vS 1 ρBs hρ0 (by simp [ce2_effDownlink, ce2GroupOf, hpS_vals.2]) ?_
    rw [add_comm 1 ρBs]; linarith [show 1 + 2 / (ρBs + 1) = 1 + 2 * (1 / (ρBs + 1)) by ring]
  have hSG_le : fSG wSG vSG ≤ 1 + 1 / (4 * ρBs + 1) := hwSG₀_val ▸ hSG_opt _ _ (hwU_feas 0)
  obtain ⟨hpSG, _, _, hm0SG, hmkSG⟩ := hm_char wSG vSG hwSG
  dsimp [fSG] at hSG_le
  rw [sumGroupMse_of_nonempty ce2Channel ce2GroupOf 1 wSG vSG hGne, Fin.sum_univ_two] at hSG_le
  have hpSG_vals := (ce2_real_opt hρ (sq_nonneg _) (sq_nonneg _) hpSG).2.2 (by
    linarith [hmkSG 1 (by decide), Finset.le_sup' (f := mse ce2Channel ce2GroupOf 1 wSG vSG) h0m,
      Finset.le_sup' (f := mse ce2Channel ce2GroupOf 1 wSG vSG) h1m])
  have hRSG0 : R wSG vSG 0 = Real.logb 2 (1 + 4 * ρBs) := by
    have hm1 := hmkSG 1 (by decide)
    rw [hpSG_vals.1, hpSG_vals.2, add_zero, div_self (by linarith)] at hm1
    refine hR_eq wSG vSG 0 (4 * ρBs) (by linarith) (by
      rw [ce2_effDownlink]; simp only [ce2GroupOf, Fin.isValue, ↓reduceIte, norm_mul,
        Complex.norm_ofNat, mul_pow, hpSG_vals.1]; ring) ?_
    rw [add_comm 1 (4 * ρBs)]
    linarith [Finset.le_sup' (f := mse ce2Channel ce2GroupOf 1 wSG vSG) h0m,
      Finset.le_sup' (f := mse ce2Channel ce2GroupOf 1 wSG vSG) h1m]
  have hRS1_pos : 0 < R wS vS 1 := hRS1 ▸ by simpa using logb_two_strictMono_add_one le_rfl hρ0
  have hRSG1 : R wSG vSG 1 = 0 := hR_zero wSG vSG 1 hpSG_vals.2
  exact ⟨hR_zero wS vS 0 hpS_vals.1, hRSG0, hRS1, hRSG1, by
    rw [hRSG1, sub_zero, abs_of_pos hRS1_pos, div_self hRS1_pos.ne']⟩

/-- Noiseless over-the-air cross-term training received signal matrix at base station `b`. -/
noncomputable def noiselessUl3Signal {B K G M N τDl : ℕ}
    (H : Fin B → Fin K → Matrix (Fin M) (Fin N) ℂ) (ω : Fin K → ℝ)
    (v : Fin K → EuclideanSpace ℂ (Fin N)) (w : Fin B → Fin G → EuclideanSpace ℂ (Fin M))
    (pDl : Fin G → EuclideanSpace ℂ (Fin τDl)) (βUl3 : ℝ) (b : Fin B) :
    Matrix (Fin M) (Fin τDl) ℂ :=
  (Real.sqrt βUl3 : ℂ) • ∑ k : Fin K, ∑ g' : Fin G,
    ((ω k : ℂ) * ⟪v k, effDownlinkChannel H w k g'⟫_ℂ) •
      Matrix.vecMulVec (effUplinkChannel H v b k).ofLp (star (pDl g').ofLp)

/-- Exact noiseless least-squares correlation identity for `noiselessUl3Signal`: under orthogonal
downlink pilots of squared norm `τDl > 0` and scaling `βUl3 > 0`, correlating with `pDl g` yields
`crossTerms H ω v w b g` plus base station `b`'s own self-interference term. -/
theorem noiselessUl3Signal_ls_eq_crossTerms_add_selfBs {B K G M N τDl : ℕ}
    (H : Fin B → Fin K → Matrix (Fin M) (Fin N) ℂ) (ω : Fin K → ℝ)
    (v : Fin K → EuclideanSpace ℂ (Fin N)) (w : Fin B → Fin G → EuclideanSpace ℂ (Fin M))
    (pDl : Fin G → EuclideanSpace ℂ (Fin τDl)) {βUl3 : ℝ} (hτ : 0 < τDl) (hβ : 0 < βUl3)
    (horth : ∀ g' g : Fin G, ⟪pDl g', pDl g⟫_ℂ = if g' = g then (τDl : ℂ) else 0)
    (b : Fin B) (g : Fin G) :
    ((1 / ((τDl : ℝ) * Real.sqrt βUl3) : ℝ) : ℂ) •
        (noiselessUl3Signal H ω v w pDl βUl3 b).toEuclideanLin (pDl g) =
      crossTerms H ω v w b g + ∑ k : Fin K,
        (ω k : ℂ) • (⟪effUplinkChannel H v b k, w b g⟫_ℂ • effUplinkChannel H v b k) := by
  have hτc : (τDl : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hτ.ne'
  have hβc : (Real.sqrt βUl3 : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr hβ).ne'
  have hinner_dl : ∀ k : Fin K, ⟪v k, effDownlinkChannel H w k g⟫_ℂ =
      ∑ b' : Fin B, ⟪effUplinkChannel H v b' k, w b' g⟫_ℂ := fun k ↦ by
    rw [effDownlinkChannel_def, inner_aggChannel_conjTranspose_aggPrecoder]
    exact Finset.sum_congr rfl fun b' _ ↦ by rw [← effUplinkChannel_def]
  ext m
  change ((1 / ((τDl : ℝ) * Real.sqrt βUl3) : ℝ) : ℂ) *
      ((noiselessUl3Signal H ω v w pDl βUl3 b).toEuclideanLin (pDl g)).ofLp m = _
  rw [congrFun (toEuclideanLin_ofLp_err (noiselessUl3Signal H ω v w pDl βUl3 b) (pDl g)) m]
  simp only [noiselessUl3Signal, Matrix.smul_mulVec, Matrix.sum_mulVec, Pi.smul_apply,
    Finset.sum_apply, smul_eq_mul, vecMulVec_star_mulVec_apply, horth, ite_mul, zero_mul, mul_ite,
    mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  rw [← mul_assoc, Complex.ofReal_div, Complex.ofReal_one, Complex.ofReal_mul,
    Complex.ofReal_natCast, div_mul_eq_div_div, div_mul_cancel₀ _ hβc, Finset.mul_sum]
  have hcancel : ∀ k : Fin K, (1 / (τDl : ℂ)) * ((ω k : ℂ) *
      ⟪v k, effDownlinkChannel H w k g⟫_ℂ * ((τDl : ℂ) * effUplinkChannel H v b k m)) =
      ∑ b' : Fin B, (ω k : ℂ) *
        (⟪effUplinkChannel H v b' k, w b' g⟫_ℂ * effUplinkChannel H v b k m) := fun k ↦ by
    rw [hinner_dl k, Finset.mul_sum, Finset.sum_mul, Finset.mul_sum]
    exact Finset.sum_congr rfl fun b' _ ↦ by field_simp [hτc]
  simp only [hcancel]; rw [Finset.sum_comm, ← Finset.add_sum_erase Finset.univ _
    (Finset.mem_univ b), add_comm, crossTerms_def]
  simp [WithLp.ofLp_sum, Finset.sum_apply, smul_eq_mul]

/-- Explicit noiseless orthogonal-pilot two-base-station instance where the normalized correlation
of `noiselessUl3Signal` with `pDl 0` differs from `crossTerms` by the nonzero self-base-station
term. -/
theorem ce3_ul3_ls_ne_crossTerms :
    let H : Fin 2 → Fin 1 → Matrix (Fin 1) (Fin 1) ℂ := fun _ _ ↦ 1
    let ω : Fin 1 → ℝ := fun _ ↦ 1
    let v : Fin 1 → EuclideanSpace ℂ (Fin 1) := fun _ ↦ WithLp.toLp 2 fun _ ↦ 1
    let w : Fin 2 → Fin 1 → EuclideanSpace ℂ (Fin 1) := fun _ _ ↦ WithLp.toLp 2 fun _ ↦ 1
    let pDl : Fin 1 → EuclideanSpace ℂ (Fin 1) := fun _ ↦ WithLp.toLp 2 fun _ ↦ 1
    (∀ g' g : Fin 1, ⟪pDl g', pDl g⟫_ℂ = if g' = g then ((1 : ℕ) : ℂ) else 0) ∧
      ((1 / (((1 : ℕ) : ℝ) * Real.sqrt 1) : ℝ) : ℂ) •
        (noiselessUl3Signal H ω v w pDl 1 0).toEuclideanLin (pDl 0) ≠
      crossTerms H ω v w 0 0 := by
  intro H ω v w pDl
  have horth : ∀ g' g : Fin 1, ⟪pDl g', pDl g⟫_ℂ = if g' = g then ((1 : ℕ) : ℂ) else 0 :=
    fun g' g ↦ by fin_cases g'; fin_cases g; rw [← sum_star_mul_eq_inner]; simp [pDl]
  refine ⟨horth, fun heq ↦ ?_⟩
  rw [noiselessUl3Signal_ls_eq_crossTerms_add_selfBs H ω v w pDl Nat.one_pos zero_lt_one
    horth 0 0] at heq
  have h0 : (∑ k : Fin 1, (ω k : ℂ) •
      (⟪effUplinkChannel H v 0 k, w 0 0⟫_ℂ • effUplinkChannel H v 0 k)) 0 = 0 := by
    simpa using congrArg (fun x : EuclideanSpace ℂ (Fin 1) ↦ x 0) (add_eq_left.mp heq)
  have h1 : effUplinkChannel H v 0 0 0 = 1 := by simp [effUplink_fin1, H, v]
  rw [Fin.sum_univ_one, ← sum_star_mul_eq_inner, Fin.sum_univ_one] at h0; simp [ω, w, h1] at h0

/-- Whenever the aggregated Lagrangian gradient `∇_{w_g} L` is nonzero, the unnegated vectors
`+Δw_g* = C⁻¹ ∇_{w_g} L` and `+Δw_g^{GS,*} = D⁻¹ ∇_{w_g} L` have strictly positive real inner
product with `∇_{w_g} L` (steepest ascent) and are not steepest descent directions. -/
theorem ce4_unnegated_steps_not_steepestDescent {B K G M N : ℕ}
    (H : Fin B → Fin K → Matrix (Fin M) (Fin N) ℂ) (groupOf : Fin K → Fin G) (ω : Fin K → ℝ)
    (v : Fin K → EuclideanSpace ℂ (Fin N)) (w : Fin B → Fin G → EuclideanSpace ℂ (Fin M))
    (lam : Fin B → ℝ) (g : Fin G) (hω : ∀ k : Fin K, 0 ≤ ω k) (hlam : ∀ b : Fin B, 0 < lam b)
    (hgrad : lagrangianGradAgg H groupOf ω v w lam g ≠ 0) :
    let grad := lagrangianGradAgg H groupOf ω v w lam g
    let dBr := stackBsVec fun b ↦ distBrStep H groupOf ω v w lam b g
    let dGs := stackBsVec fun b ↦ distBrGsStep H groupOf ω v w lam b g
    0 < Complex.re ⟪grad, dBr⟫_ℂ ∧ 0 < Complex.re ⟪grad, dGs⟫_ℂ ∧
      ¬ IsSteepestDescentDir (brBlockCovMatrix H ω v lam) grad dBr ∧
      ¬ IsSteepestDescentDir (brGsBlockCovMatrix H groupOf ω v lam) grad dGs := by
  intro grad dBr dGs
  have hC := brBlockCovMatrix_posDef H ω v lam hω hlam
  have hD := brGsBlockCovMatrix_posDef H groupOf ω v lam hlam
  have hdBr := aggDistBrStep_eq_inv_grad H groupOf ω v w lam g hω hlam
  have hdGs := aggDistBrGsStep_eq_inv_grad H groupOf ω v w lam g hlam
  have hnot : ∀ (P : Matrix (Fin M × Fin B) (Fin M × Fin B) ℂ) (d : EuclideanSpace ℂ _),
      P.PosDef → d = P⁻¹.toEuclideanLin grad →
      0 < Complex.re ⟪grad, d⟫_ℂ ∧ ¬ IsSteepestDescentDir P grad d := fun P d hP hdeq ↦ by
    have hp : 0 < Complex.re ⟪grad, d⟫_ℂ := by
      rw [hdeq, ← quadNormSq_def]; exact quadNormSq_pos hP.inv hgrad
    refine ⟨hp, fun hsd ↦ ?_⟩
    have huniq := isSteepestDescentDir_unique hP hsd; rw [← hdeq] at huniq
    have hneg : Complex.re ⟪grad, d⟫_ℂ = -Complex.re ⟪grad, d⟫_ℂ := by
      conv_lhs => rw [show d = _ from huniq]; rw [inner_neg_right, Complex.neg_re]
    linarith
  exact ⟨(hnot _ _ hC hdBr).1, (hnot _ _ hD hdGs).1,
    (hnot _ _ hC hdBr).2, (hnot _ _ hD hdGs).2⟩

/-- Concrete non-stationary state where stepping in `+Δw*` strictly increases
`weightedSumMseLagrangian` for every `α > 0`, whereas `distBrUpdate α` (`w - α Δw*`) strictly
decreases `weightedSumMseLagrangian` for every `α ∈ (0, 2)`. -/
theorem ce4_sign_convention_witness :
    let H : Fin 1 → Fin 1 → Matrix (Fin 1) (Fin 1) ℂ := fun _ _ ↦ 1
    let grp : Fin 1 → Fin 1 := fun _ ↦ 0; let ω : Fin 1 → ℝ := fun _ ↦ 1
    let lam : Fin 1 → ℝ := fun _ ↦ 1
    let v : Fin 1 → EuclideanSpace ℂ (Fin 1) := fun _ ↦ WithLp.toLp 2 fun _ ↦ 1
    let w : Fin 1 → Fin 1 → EuclideanSpace ℂ (Fin 1) := fun _ _ ↦ 0
    let Δw := distBrStep H grp ω v w lam
    (∀ α : ℝ, 0 < α → weightedSumMseLagrangian H grp 1 10 ω w v lam <
      weightedSumMseLagrangian H grp 1 10 ω (fun b g ↦ w b g + α • Δw b g) v lam) ∧
    (∀ α ∈ Set.Ioo (0 : ℝ) 2, weightedSumMseLagrangian H grp 1 10 ω (distBrUpdate α w Δw) v lam <
      weightedSumMseLagrangian H grp 1 10 ω w v lam) := by
  intro H grp ω lam v w Δw
  have heff_u : effUplinkChannel H v 0 0 0 = 1 := by simp [effUplink_fin1, H, v]
  have hΔ : Δw 0 0 0 = (-1 / 2 : ℂ) := by
    have hM : distBrLocalMatrix H ω v lam 0 = ((2 : ℂ) • (1 : Matrix (Fin 1) (Fin 1) ℂ)) := by
      ext i j; fin_cases i; fin_cases j; rw [distBrLocalMatrix_def, Fin.sum_univ_one]
      simp [ω, lam, outerProd_apply, heff_u]; norm_num
    have hinv : ((2 : ℂ) • (1 : Matrix (Fin 1) (Fin 1) ℂ))⁻¹ =
        ((1 / 2 : ℂ) • (1 : Matrix (Fin 1) (Fin 1) ℂ)) :=
      Matrix.inv_eq_left_inv (by ext i j; fin_cases i; fin_cases j; simp)
    have hgrp : groupMembers grp 0 = {0} := by ext k; fin_cases k; simp [grp]
    rw [show Δw = distBrStep H grp ω v w lam from rfl,
      distBrStep_eq_explicit H grp ω v w lam 0 0 (fun _ ↦ zero_le_one) zero_lt_one, hM, hinv]
    change -(((1 / 2 : ℂ) • (1 : Matrix (Fin 1) (Fin 1) ℂ)) *ᵥ _) 0 = _
    simp [Matrix.mulVec, dotProduct, groupEffUplinkChannel_def, hgrp, heff_u, w, ω, lam]; norm_num
  have heval : ∀ c : ℝ, weightedSumMseLagrangian H grp 1 10 ω
      (fun _ _ ↦ WithLp.toLp 2 fun _ ↦ (c : ℂ)) v lam = 2 * c ^ 2 - 2 * c - 8 := fun c ↦ by
    let wc : Fin 1 → Fin 1 → EuclideanSpace ℂ (Fin 1) := fun _ _ ↦ WithLp.toLp 2 fun _ ↦ (c : ℂ)
    have heff : effDownlinkChannel H wc 0 0 0 = (c : ℂ) := by
      rw [effDownlinkChannel_eq_sum, Fin.sum_univ_one]
      change ((1 : Matrix (Fin 1) (Fin 1) ℂ)ᴴ *ᵥ _) 0 = _; simp [wc]
    have hin : ⟪v 0, effDownlinkChannel H wc 0 0⟫_ℂ = (c : ℂ) := by
      rw [← sum_star_mul_eq_inner, Fin.sum_univ_one, heff]; simp [v]
    change weightedSumMseLagrangian H grp 1 10 ω wc v lam = _
    simp only [weightedSumMseLagrangian_def, weightedSumMse_def, Fin.sum_univ_one, ω, lam, grp,
      one_mul, mse_def, norm_sq_fin1, hin, wc, v, norm_one, Complex.norm_real, Real.norm_eq_abs,
      sq_abs, Complex.ofReal_re]; ring
  have hw0 : w = fun _ _ ↦ WithLp.toLp 2 fun _ ↦ ((0 : ℝ) : ℂ) := by funext b g; ext i; simp [w]
  refine ⟨fun α hα ↦ ?_, fun α hα ↦ ?_⟩
  · rw [show (fun b g ↦ w b g + α • Δw b g) = fun _ _ ↦ WithLp.toLp 2 fun _ ↦ ((-α / 2 : ℝ) : ℂ)
        by funext b g; fin_cases b; fin_cases g; ext i; fin_cases i
           simp [w, hΔ, Complex.real_smul]; ring,
      hw0, heval 0, heval (-α / 2)]; nlinarith
  · rw [show distBrUpdate α w Δw = fun _ _ ↦ WithLp.toLp 2 fun _ ↦ ((α / 2 : ℝ) : ℂ) by
        funext b g; fin_cases b; fin_cases g; ext i; fin_cases i
        rw [distBrUpdate_def]; simp [w, hΔ, Complex.real_smul]; ring,
      hw0, heval (α / 2), heval 0]; nlinarith [hα.1, hα.2]

/-- Noiseless user-specific uplink pilot received signal matrix at base station `b`. -/
noncomputable def noiselessUl1Signal {B K M N τUl1 : ℕ}
    (H : Fin B → Fin K → Matrix (Fin M) (Fin N) ℂ) (v : Fin K → EuclideanSpace ℂ (Fin N))
    (pUl1 : Fin K → EuclideanSpace ℂ (Fin τUl1)) (βUl1 : ℝ) (b : Fin B) :
    Matrix (Fin M) (Fin τUl1) ℂ :=
  (Real.sqrt βUl1 : ℂ) • ∑ k : Fin K,
    Matrix.vecMulVec (effUplinkChannel H v b k).ofLp (star (pUl1 k).ofLp)

/-- Pilot-projected weighted uplink covariance identity: under orthogonal uplink pilots of squared
norm `τUl1 > 0` and scaling `βUl1 > 0`, weighting after per-user pilot projection recovers
`∑_k ω_k h_{b,k} h_{b,k}ᴴ` for arbitrary non-uniform weights `ω`. -/
theorem noiselessUl1Signal_pilot_projected_cov {B K M N τUl1 : ℕ}
    (H : Fin B → Fin K → Matrix (Fin M) (Fin N) ℂ) (ω : Fin K → ℝ)
    (v : Fin K → EuclideanSpace ℂ (Fin N)) (pUl1 : Fin K → EuclideanSpace ℂ (Fin τUl1))
    {βUl1 : ℝ} (hτ : 0 < τUl1) (hβ : 0 < βUl1)
    (horth : ∀ k' k : Fin K, ⟪pUl1 k', pUl1 k⟫_ℂ = if k' = k then (τUl1 : ℂ) else 0) (b : Fin B) :
    let hHat : Fin K → EuclideanSpace ℂ (Fin M) := fun k ↦
      ((1 / ((τUl1 : ℝ) * Real.sqrt βUl1) : ℝ) : ℂ) •
        (noiselessUl1Signal H v pUl1 βUl1 b).toEuclideanLin (pUl1 k)
    ∑ k : Fin K, (ω k : ℂ) • outerProd (hHat k) =
      ∑ k : Fin K, (ω k : ℂ) • outerProd (effUplinkChannel H v b k) := by
  intro hHat; have hτc : (τUl1 : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hτ.ne'
  have hβc : (Real.sqrt βUl1 : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr hβ).ne'
  suffices hh : ∀ k : Fin K, hHat k = effUplinkChannel H v b k by simp [hh]
  intro k; ext m
  change ((1 / ((τUl1 : ℝ) * Real.sqrt βUl1) : ℝ) : ℂ) *
      ((noiselessUl1Signal H v pUl1 βUl1 b).toEuclideanLin (pUl1 k)).ofLp m = _
  rw [congrFun (toEuclideanLin_ofLp_err (noiselessUl1Signal H v pUl1 βUl1 b) (pUl1 k)) m]
  simp only [noiselessUl1Signal, Matrix.smul_mulVec, Matrix.sum_mulVec, Pi.smul_apply,
    Finset.sum_apply, smul_eq_mul, vecMulVec_star_mulVec_apply, horth, ite_mul, zero_mul,
    Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, Complex.ofReal_div, Complex.ofReal_one,
    Complex.ofReal_mul, Complex.ofReal_natCast]; field_simp [hτc, hβc]

/-- Explicit two-user orthogonal Hadamard pilot instance with non-uniform positive weights
`ω = (1, 3)` where `(1 / (K βUl1)) Y Diag(ω) Yᴴ` fails to equal `∑_k ω_k h_{b,k} h_{b,k}ᴴ`. -/
theorem ce5_nonuniform_omega_hadamard_ne :
    let H : Fin 1 → Fin 2 → Matrix (Fin 1) (Fin 1) ℂ :=
      fun _ k ↦ Matrix.of fun _ _ ↦ if k.1 = 0 then 2 else 1
    let v : Fin 2 → EuclideanSpace ℂ (Fin 1) := fun _ ↦ WithLp.toLp 2 fun _ ↦ 1
    let pUl1 : Fin 2 → EuclideanSpace ℂ (Fin 2) :=
      fun k ↦ WithLp.toLp 2 fun j ↦ if k.1 = 1 ∧ j.1 = 1 then -1 else 1
    let ω : Fin 2 → ℝ := fun k ↦ if k.1 = 0 then 1 else 3
    let Y := noiselessUl1Signal H v pUl1 1 0
    (∀ k' k : Fin 2, ⟪pUl1 k', pUl1 k⟫_ℂ = if k' = k then (2 : ℂ) else 0) ∧
      ((1 / (2 * (1 : ℝ)) : ℝ) : ℂ) • (Y * Matrix.diagonal (fun k ↦ (ω k : ℂ)) * Yᴴ) ≠
        ∑ k : Fin 2, (ω k : ℂ) • outerProd (effUplinkChannel H v 0 k) := by
  intro H v pUl1 ω Y
  have horth : ∀ k' k : Fin 2, ⟪pUl1 k', pUl1 k⟫_ℂ = if k' = k then (2 : ℂ) else 0 :=
    fun k' k ↦ by
      rw [← sum_star_mul_eq_inner, Fin.sum_univ_two]
      fin_cases k' <;> fin_cases k <;> simp [pUl1] <;> norm_num
  refine ⟨horth, fun heq ↦ ?_⟩
  have h00 := congrArg (fun M : Matrix (Fin 1) (Fin 1) ℂ ↦ M 0 0) heq
  have heff0 : effUplinkChannel H v 0 0 0 = 2 := by simp [effUplink_fin1, H, v]
  have heff1 : effUplinkChannel H v 0 1 0 = 1 := by simp [effUplink_fin1, H, v]
  simp only [Y, noiselessUl1Signal, Real.sqrt_one, Complex.ofReal_one, one_smul, Fin.sum_univ_two,
    Matrix.mul_apply, Matrix.diagonal_apply, Matrix.conjTranspose_apply, Matrix.add_apply,
    Matrix.smul_apply, outerProd_apply, Matrix.vecMulVec_apply, Pi.star_apply, smul_eq_mul,
    heff0, heff1, pUl1, ω] at h00; norm_num at h00

/-- Balanced two-group assignment `K_0 = {0, 1}`, `K_1 = {2, 3}` for four users. -/
def nwGroupOf (k : Fin 4) : Fin 2 := if k.1 < 2 then 0 else 1
/-- Pairwise-distinct, non-diagonal, complex, invertible `2 × 2` channel matrices across `B = 2`
base stations and `K = 4` users. -/
def nwChannel (b : Fin 2) (k : Fin 4) : Matrix (Fin 2) (Fin 2) ℂ :=
  Matrix.of fun m n ↦ if m.1 = 0 then (if n.1 = 0 then 1 else 0)
    else (if n.1 = 0 then Complex.I else ((4 * b.1 + k.1 + 1 : ℕ) : ℂ) + Complex.I)
/-- Nonzero power-feasible initial precoders `w_{b,g} = [1, 0]ᵀ ∈ ℂ^2` across `B = 2` base
stations and `G = 2` groups. -/
def nwPrecoder : Fin 2 → Fin 2 → EuclideanSpace ℂ (Fin 2) :=
  fun _ _ ↦ WithLp.toLp 2 fun m ↦ if m.1 = 0 then 1 else 0

private lemma nw_effDownlink (k : Fin 4) (g : Fin 2) :
    effDownlinkChannel nwChannel nwPrecoder k g =
      WithLp.toLp 2 fun n ↦ if n.1 = 0 then 2 else 0 := by
  ext n; rw [effDownlinkChannel_eq_sum, Fin.sum_univ_two, WithLp.ofLp_add, Pi.add_apply]
  change ((nwChannel 0 k)ᴴ *ᵥ (nwPrecoder 0 g).ofLp) n +
      ((nwChannel 1 k)ᴴ *ᵥ (nwPrecoder 1 g).ofLp) n = _
  fin_cases n <;> simp [Matrix.mulVec, dotProduct, nwChannel, nwPrecoder]; norm_num
private lemma nw_mmseCombiner (k : Fin 4) : mmseCombiner nwChannel nwGroupOf 1 nwPrecoder k =
    WithLp.toLp 2 fun n ↦ if n.1 = 0 then (2 / 9 : ℂ) else 0 := by
  let u : EuclideanSpace ℂ (Fin 2) := WithLp.toLp 2 fun n ↦ if n.1 = 0 then (2 / 9 : ℂ) else 0
  let Q := combinerCovMatrix nwChannel nwPrecoder 1 k
  have hQ : Q.PosDef := combinerCovMatrix_posDef nwChannel nwPrecoder zero_lt_one k
  have hQu : Q.toEuclideanLin u = effDownlinkChannel nwChannel nwPrecoder k (nwGroupOf k) := by
    ext n; rw [congrFun (toEuclideanLin_ofLp_err Q u) n, nw_effDownlink]
    dsimp [Q]; rw [combinerCovMatrix_def, Fin.sum_univ_two]
    fin_cases n <;> simp [Matrix.mulVec, dotProduct, Matrix.add_apply, nw_effDownlink,
      outerProd_apply, u, map_ofNat]; norm_num
  rw [mmseCombiner_def, ← hQu]; ext n; change (Q⁻¹ *ᵥ Q *ᵥ u.ofLp) n = u.ofLp n
  rw [Matrix.mulVec_mulVec, Q.nonsing_inv_mul ((Matrix.isUnit_iff_isUnit_det Q).mp hQ.isUnit),
    Matrix.one_mulVec]

/-- Joint non-vacuity witness on `(nwChannel, nwGroupOf, nwPrecoder)` (`B = 2, G = 2, K = 4,
M = 2, N = 2`) with unit noise variance, transmit budget `ρBs = 10`, uniform weights and dual
multipliers, and closed-form MMSE combiners: verifies simultaneous group nonemptiness, channel
distinctness and invertibility, power feasibility, strictly positive SINRs and sum-group rate,
non-stationarity, quadratic-norm steepest descent and strict Lagrangian decrease for both
distributed best-response updates, exact centralized equivalence of distributed
projected-gradient updates, and strict local sum-MSE decrease. -/
theorem intendedDomain_joint_nonvacuity :
    let ω : Fin 4 → ℝ := fun _ ↦ 1; let lam : Fin 2 → ℝ := fun _ ↦ 1
    let v := mmseCombiner nwChannel nwGroupOf 1 nwPrecoder
    let L := weightedSumMseLagrangian nwChannel nwGroupOf 1 10 ω
    let gAgg := lagrangianGradAgg nwChannel nwGroupOf ω v nwPrecoder lam
    let ΔBr := distBrStep nwChannel nwGroupOf ω v nwPrecoder lam
    let ΔGs := distBrGsStep nwChannel nwGroupOf ω v nwPrecoder lam
    (∀ g : Fin 2, (groupMembers nwGroupOf g).card = 2) ∧
    Function.Injective (fun p : Fin 2 × Fin 4 ↦ nwChannel p.1 p.2) ∧
    (∀ b k, (nwChannel b k).det ≠ 0) ∧ perBsPowerFeasible 10 nwPrecoder ∧
    (∀ b g, nwPrecoder b g ≠ 0) ∧ (∀ k, v k ≠ 0) ∧
    (∀ k : Fin 4, 0 < sinr nwChannel nwGroupOf 1 nwPrecoder v k) ∧
    0 < sumGroupRate nwChannel nwGroupOf 1 nwPrecoder v ∧ (∀ g : Fin 2, gAgg g ≠ 0) ∧
    (∀ b g, sumMseGradBs nwChannel nwGroupOf ω v nwPrecoder b g ≠ 0) ∧
    (∀ g : Fin 2,
      IsSteepestDescentDir (brBlockCovMatrix nwChannel ω v lam) (gAgg g)
        (-(stackBsVec fun b ↦ ΔBr b g)) ∧
      (∃ ε > 0, ∀ α ∈ Set.Ioo (0 : ℝ) ε,
        L (fun b ↦ Function.update (nwPrecoder b) g (distBrUpdate α nwPrecoder ΔBr b g)) v lam <
          L nwPrecoder v lam) ∧
      IsSteepestDescentDir (brGsBlockCovMatrix nwChannel nwGroupOf ω v lam) (gAgg g)
        (-(stackBsVec fun b ↦ ΔGs b g)) ∧
      (∃ ε > 0, ∀ α ∈ Set.Ioo (0 : ℝ) ε,
        L (fun b ↦ Function.update (nwPrecoder b) g (distBrUpdate α nwPrecoder ΔGs b g)) v lam <
          L nwPrecoder v lam) ∧
      (∀ α : ℝ, aggPrecoder (distGbStep nwChannel nwGroupOf ω v 10 α nwPrecoder) =
        centGbStep nwChannel nwGroupOf ω v 10 α (aggPrecoder nwPrecoder)) ∧
      (∀ b : Fin 2, ∃ ε > 0, ∀ α ∈ Set.Ioo (0 : ℝ) ε, weightedSumMse nwChannel nwGroupOf 1 ω
        (Function.update nwPrecoder b (Function.update (nwPrecoder b) g
          (distGbUnprojStep nwChannel nwGroupOf ω v α nwPrecoder b g))) v <
        weightedSumMse nwChannel nwGroupOf 1 ω nwPrecoder v)) := by
  intro ω lam v L gAgg ΔBr ΔGs
  have hG0 : groupMembers nwGroupOf 0 = {0, 1} := by
    ext k; simp only [mem_groupMembers]; revert k; decide
  have hG1 : groupMembers nwGroupOf 1 = {2, 3} := by
    ext k; simp only [mem_groupMembers]; revert k; decide
  have hcard : ∀ g : Fin 2, (groupMembers nwGroupOf g).card = 2 := fun g ↦ by
    fin_cases g <;> simp [hG0, hG1]
  have hsinr_pos : ∀ k : Fin 4, 0 < sinr nwChannel nwGroupOf 1 nwPrecoder v k := fun k ↦ by
    have hv_eq : v k = WithLp.toLp 2 fun n ↦ if n.1 = 0 then (2 / 9 : ℂ) else 0 :=
      nw_mmseCombiner k
    have hin : ∀ g : Fin 2, ⟪v k, effDownlinkChannel nwChannel nwPrecoder k g⟫_ℂ = 4 / 9 :=
      fun g ↦ by rw [← sum_star_mul_eq_inner, Fin.sum_univ_two, hv_eq, nw_effDownlink]; norm_num
    rw [sinr_def, erase_fin2 (nwGroupOf k), Finset.sum_singleton, hin, hin,
      EuclideanSpace.norm_sq_eq, Fin.sum_univ_two, hv_eq]; norm_num
  have heff_up : ∀ b k, effUplinkChannel nwChannel v b k =
      WithLp.toLp 2 fun m ↦ if m.1 = 0 then (2 / 9 : ℂ) else (2 / 9 : ℂ) * Complex.I :=
    fun b k ↦ by
      ext m; rw [effUplinkChannel_def, show v k = _ from nw_mmseCombiner k]
      change (nwChannel b k *ᵥ _) m = _
      fin_cases m <;> simp [Matrix.mulVec, dotProduct, nwChannel]; ring
  have hgrp_im : ∀ b g, (groupEffUplinkChannel nwChannel nwGroupOf ω v b g 1).im = 4 / 9 :=
    fun b g ↦ by
      rw [groupEffUplinkChannel_def]; fin_cases g <;> simp [hG0, hG1, ω, heff_up] <;> norm_num
  have hcross_im : ∀ b g, ((∑ b' : Fin 2, ∑ k : Fin 4, (ω k : ℂ) • (⟪effUplinkChannel nwChannel
      v b' k, nwPrecoder b' g⟫_ℂ • effUplinkChannel nwChannel v b k)) 1).im = 32 / 81 :=
    fun b g ↦ by
      have hinner : ∀ b' k, ⟪effUplinkChannel nwChannel v b' k, nwPrecoder b' g⟫_ℂ = 2 / 9 :=
        fun b' k ↦ by
          rw [← sum_star_mul_eq_inner, Fin.sum_univ_two, heff_up, nwPrecoder]; norm_num
      simp_rw [hinner]; simp [heff_up, ω]; norm_num
  have hsum_gb_nz : ∀ b g, sumMseGradBs nwChannel nwGroupOf ω v nwPrecoder b g ≠ 0 :=
    fun b g h0 ↦ by
      have him := congrArg (fun x : EuclideanSpace ℂ (Fin 2) ↦ (x 1).im) h0
      simp only [sumMseGradBs_def, PiLp.smul_apply, PiLp.sub_apply, Complex.real_smul,
        Complex.mul_im, Complex.sub_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero,
        hgrp_im, hcross_im, PiLp.zero_apply, Complex.zero_im] at him; norm_num at him
  have hlag_agg_nz : ∀ g : Fin 2, gAgg g ≠ 0 := fun g h0 ↦ by
    have him := congrArg (fun x : EuclideanSpace ℂ (Fin 2 × Fin 2) ↦ (x (1, 0)).im) h0
    have hw1 : nwPrecoder 0 g 1 = 0 := rfl
    simp only [gAgg, lagrangianGradAgg_def, stackBsVec_apply, lagrangianGradBs_def,
      PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul, hw1, lam, mul_zero, sub_zero, Complex.mul_im,
      Complex.sub_im, hgrp_im, hcross_im] at him; norm_num at him
  have hω_nn : ∀ k : Fin 4, 0 ≤ ω k := fun _ ↦ zero_le_one
  have hlam_pos : ∀ b : Fin 2, 0 < lam b := fun _ ↦ zero_lt_one
  refine ⟨hcard, ?_, fun b k h0 ↦ ?_, ?_, fun b g h0 ↦ ?_, fun k h0 ↦ ?_, hsinr_pos, ?_,
      hlag_agg_nz, hsum_gb_nz, fun g ↦ ⟨distBrStep_isSteepestDescentDir _ _ _ _ _ _ g hω_nn
        hlam_pos, distBrStep_exists_strict_decrease _ _ _ _ _ _ _ _ g hω_nn hlam_pos
        (hlag_agg_nz g), distBrGsStep_isSteepestDescentDir _ _ _ _ _ _ g hlam_pos,
        distBrGsStep_exists_strict_decrease _ _ _ _ _ _ _ _ g hlam_pos (hlag_agg_nz g),
        fun α ↦ distGbStep_eq_centGbStep _ _ _ _ 10 α nwPrecoder,
        fun b ↦ exists_pos_step_weightedSumMse_lt_distGbUnprojStep _ _ _ _ _ _ b g
          (hsum_gb_nz b g)⟩⟩
  · rintro ⟨b₁, k₁⟩ ⟨b₂, k₂⟩ heq
    have h11 := congrArg (fun z : ℂ ↦ z.re) (congrArg (fun M ↦ M 1 1) heq)
    simp only [nwChannel, Matrix.of_apply, Fin.val_one, one_ne_zero, ↓reduceIte,
      Complex.add_re, Complex.natCast_re, Complex.I_re, add_zero] at h11
    have hnat : 4 * (b₁ : ℕ) + (k₁ : ℕ) + 1 = 4 * (b₂ : ℕ) + (k₂ : ℕ) + 1 := by exact_mod_cast h11
    have hk1 := k₁.isLt; have hk2 := k₂.isLt
    exact Prod.ext (Fin.ext (by dsimp; omega)) (Fin.ext (by dsimp; omega))
  · rw [Matrix.det_fin_two] at h0; have him := congrArg Complex.im h0; simp [nwChannel] at him
  · rw [perBsPowerFeasible_iff]; intro b
    simp [Fin.sum_univ_two, EuclideanSpace.norm_sq_eq, nwPrecoder]; norm_num
  · have := congrArg (fun x : EuclideanSpace ℂ (Fin 2) ↦ x 0) h0; simp [nwPrecoder] at this
  · have := congrArg (fun x : EuclideanSpace ℂ (Fin 2) ↦ x 0) h0
    rw [show v k = _ from nw_mmseCombiner k] at this; simp at this
  · have hgr : ∀ g : Fin 2, 0 < groupRate nwChannel nwGroupOf 1 nwPrecoder v g := fun g ↦ by
      rw [groupRate_of_nonempty _ _ _ _ _ g (Finset.card_pos.mp (by rw [hcard g]; norm_num)),
        Finset.lt_inf'_iff]
      intro k _; simpa using logb_two_strictMono_add_one le_rfl (hsinr_pos k)
    rw [sumGroupRate_def, Fin.sum_univ_two]; linarith [hgr 0, hgr 1]

end Papers.arxiv_2211_07172

end
