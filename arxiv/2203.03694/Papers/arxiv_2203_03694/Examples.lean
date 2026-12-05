module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lucas Backes, Davor Dragičević, "Multiscale
   linearization of nonautonomous systems", arXiv:2203.03694, https://arxiv.org/abs/2203.03694,
   DOI: https://doi.org/10.1017/prm.2022.63. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2203_03694.Discrete
public import Papers.arxiv_2203_03694.Continuous
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Normed.Lp.lpSpace

import Papers.arxiv_2203_03694.NonlinearPropagator
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.SpecificLimits.Basic

/-!
# Examples 2.1, 3.1, and Infinite-Dimensional Hilbert-Space Witnesses

Formalization of Examples 2.1 (`\label{EXM}`, `main.tex:275–291`) and 3.1 (`main.tex:866–882`)
on `EuclideanSpace ℝ (Fin 5)` and infinite-dimensional witnesses on `lp (fun _ : ℕ ↦ ℝ) 2`,
proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).
-/

public section

open Filter MeasureTheory Set
open scoped ENNReal

namespace Papers.arxiv_2203_03694

/-! ### Shared constant-operator Green-sum and Green-integral helpers -/

section SharedHelpers

private lemma sum_Icc_half_pow_sub_le (n : ℕ) :
    ∑ l ∈ Finset.Icc 1 n, (2⁻¹ : ℝ) ^ (n - l) ≤ 2 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_Icc_succ_top (by omega), Nat.sub_self, pow_zero]
    have : ∑ l ∈ Finset.Icc 1 n, (2⁻¹ : ℝ) ^ (n + 1 - l) =
        2⁻¹ * ∑ l ∈ Finset.Icc 1 n, (2⁻¹ : ℝ) ^ (n - l) := by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun l hl ↦ by
        rw [show n + 1 - l = n - l + 1 by have := (Finset.mem_Icc.mp hl).2; omega, pow_succ']
    linarith

private lemma sum_Icc_half_pow_eq (n : ℕ) :
    ∑ l ∈ Finset.Icc 1 n, (2⁻¹ : ℝ) ^ l = 1 - (2⁻¹ : ℝ) ^ n := by
  induction n with
  | zero => simp
  | succ n ih => rw [Finset.sum_Icc_succ_top (by omega), ih, pow_succ']; ring

private lemma summable_tsum_half_pow (k : ℕ) :
    Summable (fun j : ℕ ↦ (2⁻¹ : ℝ) ^ (k + j)) ∧
    ∑' j : ℕ, (2⁻¹ : ℝ) ^ (k + j) = (2⁻¹ : ℝ) ^ k * 2 := by
  have heq : (fun j : ℕ ↦ (2⁻¹ : ℝ) ^ (k + j)) = fun j ↦ (2⁻¹ : ℝ) ^ k * (1 / 2) ^ j :=
    funext fun j ↦ by simp [pow_add]
  exact ⟨heq ▸ summable_geometric_two.mul_left _, by rw [heq, tsum_mul_left, tsum_geometric_two]⟩

private lemma discrete_Ks_assump {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    (E : ℕ → X ≃L[ℝ] X) (Q : X →L[ℝ] X) (r c lam C0 : ℝ) (nu mu : ℕ → ℝ)
    (hEQ : (E 0 : X →L[ℝ] X).comp Q = r • Q) (hQ : ‖Q‖ = 1) (hr0 : 0 ≤ r)
    (hmu : ∀ n, mu n = c * nu n) (hc : 0 ≤ c) (hlam : c * C0 ≤ lam)
    (hsum : ∀ n, ∑ l ∈ Finset.Icc 1 n, r ^ (n - l) * nu l ≤ C0)
    (hE : ∀ n, E n = E 0 := by intro _; rfl) :
    (∃ C, ∀ n, ∑ l ∈ Finset.Icc 1 n,
      ‖(Dynamics.discreteEvolEquiv E n l : X →L[ℝ] X).comp Q‖ * nu l ≤ C) ∧
    (∀ n, ∑ l ∈ Finset.Icc 1 n,
      ‖(Dynamics.discreteEvolEquiv E n l : X →L[ℝ] X).comp Q‖ * mu l ≤ lam) := by
  have hEQx x : E 0 (Q x) = r • Q x := by simpa [smul_apply] using DFunLike.congr_fun hEQ x
  have hnorm {n l : ℕ} (hln : l ≤ n) :
      ‖(Dynamics.discreteEvolEquiv E n l : X →L[ℝ] X).comp Q‖ = r ^ (n - l) := by
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hln; rw [Nat.add_sub_cancel_left]; clear hln
    have hc : (Dynamics.discreteEvolEquiv E (l + d) l : X →L[ℝ] X).comp Q = r ^ d • Q := by
      refine ContinuousLinearMap.ext fun x ↦ ?_; simp only [ContinuousLinearMap.comp_apply,
        ContinuousLinearEquiv.coe_coe, smul_apply]
      induction d with
      | zero => simp
      | succ d ih =>
        rw [← add_assoc, discreteEvolEquiv_succ_left_apply, ih, map_smul, hE _, hEQx,
          smul_smul, pow_succ]
    rw [hc, norm_smul, Real.norm_of_nonneg (pow_nonneg hr0 _), hQ, mul_one]
  have hs n : ∑ l ∈ Finset.Icc 1 n,
      ‖(Dynamics.discreteEvolEquiv E n l : X →L[ℝ] X).comp Q‖ * nu l ≤ C0 :=
    (Finset.sum_congr rfl fun l hl ↦ by rw [hnorm (Finset.mem_Icc.mp hl).2]).trans_le (hsum n)
  refine ⟨⟨C0, hs⟩, fun n ↦ ?_⟩
  simp only [hmu, mul_left_comm _ c, ← Finset.mul_sum]
  exact (mul_le_mul_of_nonneg_left (hs n) hc).trans hlam

private lemma discrete_Ku_assump {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    (E : ℕ → X ≃L[ℝ] X) (Q : X →L[ℝ] X) (r c lam C0 : ℝ) (nu mu : ℕ → ℝ)
    (hEQ : (E 0 : X →L[ℝ] X).comp Q = r • Q) (hQ : ‖Q‖ = 1) (hr : 0 < r)
    (hmu : ∀ n, mu n = c * nu n) (hc : 0 ≤ c) (hlam : c * C0 ≤ lam)
    (hsum : ∀ n, Summable (fun j ↦ r⁻¹ ^ (1 + j) * nu (n + 1 + j)) ∧
      ∑' j, r⁻¹ ^ (1 + j) * nu (n + 1 + j) ≤ C0)
    (hE : ∀ n, E n = E 0 := by intro _; rfl) :
    (∀ n, Summable fun j ↦
      ‖(Dynamics.discreteEvolEquiv E n (n + 1 + j) : X →L[ℝ] X).comp Q‖ * nu (n + 1 + j)) ∧
    (∃ C, ∀ n, ∑' j, ‖(Dynamics.discreteEvolEquiv E n (n + 1 + j) : X →L[ℝ] X).comp Q‖ *
      nu (n + 1 + j) ≤ C) ∧
    (∀ n, Summable fun j ↦
      ‖(Dynamics.discreteEvolEquiv E n (n + 1 + j) : X →L[ℝ] X).comp Q‖ * mu (n + 1 + j)) ∧
    (∀ n, ∑' j, ‖(Dynamics.discreteEvolEquiv E n (n + 1 + j) : X →L[ℝ] X).comp Q‖ *
      mu (n + 1 + j) ≤ lam) := by
  have hEQx x : E 0 (Q x) = r • Q x := by simpa [smul_apply] using DFunLike.congr_fun hEQ x
  have hnorm (n j : ℕ) :
      ‖(Dynamics.discreteEvolEquiv E n (n + 1 + j) : X →L[ℝ] X).comp Q‖ = r⁻¹ ^ (1 + j) := by
    have hd d x : Dynamics.discreteEvolEquiv E n (n + d) (Q x) = r⁻¹ ^ d • Q x := by
      induction d with
      | zero => simp
      | succ d ih =>
        have hstep : E (n + d) (r⁻¹ • Q x) = Q x := by
          rw [hE _, map_smul, hEQx, smul_smul, inv_mul_cancel₀ hr.ne', one_smul]
        have hrw := discreteEvolEquiv_succ_right_apply E n (n + d) (r⁻¹ • Q x)
        rw [hstep] at hrw; rw [← add_assoc, hrw, map_smul, ih, smul_smul, pow_succ']
    have hc : (Dynamics.discreteEvolEquiv E n (n + 1 + j) : X →L[ℝ] X).comp Q =
        r⁻¹ ^ (1 + j) • Q :=
      ContinuousLinearMap.ext fun x ↦ by simpa [Nat.add_assoc, smul_apply] using hd (1 + j) x
    rw [hc, norm_smul, Real.norm_of_nonneg (pow_nonneg (inv_nonneg.mpr hr.le) _), hQ, mul_one]
  have hw n : (fun j ↦ ‖(Dynamics.discreteEvolEquiv E n (n + 1 + j) : X →L[ℝ] X).comp Q‖ *
      nu (n + 1 + j)) = fun j ↦ r⁻¹ ^ (1 + j) * nu (n + 1 + j) :=
    funext fun j ↦ by rw [hnorm n j]
  have hm n : (fun j ↦ ‖(Dynamics.discreteEvolEquiv E n (n + 1 + j) : X →L[ℝ] X).comp Q‖ *
      mu (n + 1 + j)) = fun j ↦ c * (r⁻¹ ^ (1 + j) * nu (n + 1 + j)) :=
    funext fun j ↦ by rw [hmu, hnorm n j]; ring
  refine ⟨fun n ↦ hw n ▸ (hsum n).1, ⟨C0, fun n ↦ hw n ▸ (hsum n).2⟩,
    fun n ↦ hm n ▸ (hsum n).1.mul_left c, fun n ↦ ?_⟩
  rw [hm n, tsum_mul_left]; exact (mul_le_mul_of_nonneg_left (hsum n).2 hc).trans hlam

private lemma norm_halfLineLinearEvol_const_comp_proj {X : Type*} [NormedAddCommGroup X]
    [NormedSpace ℝ X] [CompleteSpace X] (B : ℝ → X →L[ℝ] X) (hB : ∀ t, B t = B 0)
    (Q : X →L[ℝ] X) (r : ℝ) (hBQ : (B 0).comp Q = r • Q) (hQ : ‖Q‖ = 1)
    {t s : ℝ} (ht : 0 ≤ t) (hs : 0 ≤ s) :
    ‖(halfLineLinearEvol B t s).comp Q‖ = Real.exp (r * (t - s)) := by
  suffices h : (halfLineLinearEvol B t s).comp Q = Real.exp (r * (t - s)) • Q by
    rw [h, norm_smul, Real.norm_of_nonneg (Real.exp_pos _).le, hQ, mul_one]
  ext x; let φ : ℝ → X := fun τ ↦ Real.exp (r * (τ - s)) • Q x
  have hsol : IsHalfLineLinearSol B φ := by
    rw [isHalfLineLinearSol_iff]; intro τ _
    have hBQx := DFunLike.congr_fun hBQ x
    simp only [ContinuousLinearMap.comp_apply, smul_apply] at hBQx
    rw [hB τ, show B 0 (φ τ) = (Real.exp (r * (τ - s)) * r) • Q x by
      dsimp only [φ]; rw [map_smul, hBQx, smul_smul]]
    exact ((by simpa [mul_one] using (((hasDerivAt_id τ).sub_const s).const_mul r).exp :
      HasDerivAt (fun u : ℝ ↦ Real.exp (r * (u - s)))
        (Real.exp (r * (τ - s)) * r) τ).smul_const (Q x)).hasDerivWithinAt
  have heq := hsol.eq_evol ((continuousOn_const (c := B 0)).congr fun τ _ ↦ hB τ) ht hs
  rw [show φ s = Q x by simp [φ]] at heq; exact heq.symm

private lemma cont_Ks_assump {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [CompleteSpace X] (B : ℝ → X →L[ℝ] X) (Q : X →L[ℝ] X) (r c lam C0 : ℝ) (nu mu : ℝ → ℝ)
    (hBQ : (B 0).comp Q = r • Q) (hQ : ‖Q‖ = 1) (hmu : ∀ t, mu t = c * nu t) (hc : 0 ≤ c)
    (hlam : c * C0 ≤ lam)
    (hint : ∀ t, 0 ≤ t → IntervalIntegrable (fun s ↦ Real.exp (r * (t - s)) * nu s)
      volume 0 t ∧ (∫ s in (0 : ℝ)..t, Real.exp (r * (t - s)) * nu s) ≤ C0)
    (hB : ∀ t, B t = B 0 := by intro _; rfl) :
    (∀ t, 0 ≤ t → IntervalIntegrable
      (fun s ↦ ‖(halfLineLinearEvol B t s).comp Q‖ * nu s) volume 0 t) ∧
    (∃ C, ∀ t, 0 ≤ t → (∫ s in (0 : ℝ)..t, ‖(halfLineLinearEvol B t s).comp Q‖ * nu s) ≤ C) ∧
    (∀ t, 0 ≤ t → IntervalIntegrable
      (fun s ↦ ‖(halfLineLinearEvol B t s).comp Q‖ * mu s) volume 0 t) ∧
    (∀ t, 0 ≤ t → (∫ s in (0 : ℝ)..t, ‖(halfLineLinearEvol B t s).comp Q‖ * mu s) ≤ lam) := by
  have heq t (ht : 0 ≤ t) : EqOn (fun s ↦ Real.exp (r * (t - s)) * nu s)
      (fun s ↦ ‖(halfLineLinearEvol B t s).comp Q‖ * nu s) (uIcc 0 t) := fun s hs ↦ by
    dsimp only; rw [norm_halfLineLinearEvol_const_comp_proj B hB Q r hBQ hQ ht
      (uIcc_of_le ht ▸ hs).1]
  have hi t (ht : 0 ≤ t) :
      IntervalIntegrable (fun s ↦ ‖(halfLineLinearEvol B t s).comp Q‖ * nu s) volume 0 t ∧
      (∫ s in (0 : ℝ)..t, ‖(halfLineLinearEvol B t s).comp Q‖ * nu s) ≤ C0 :=
    ⟨(hint t ht).1.congr ((heq t ht).mono uIoc_subset_uIcc),
      (intervalIntegral.integral_congr (heq t ht)).symm.trans_le (hint t ht).2⟩
  refine ⟨fun t ht ↦ (hi t ht).1, ⟨C0, fun t ht ↦ (hi t ht).2⟩, fun t ht ↦ ?_, fun t ht ↦ ?_⟩
  · simpa only [hmu, mul_left_comm _ c] using (hi t ht).1.const_mul c
  · simp only [hmu, mul_left_comm _ c, intervalIntegral.integral_const_mul]
    exact (mul_le_mul_of_nonneg_left (hi t ht).2 hc).trans hlam

private lemma cont_Ku_assump {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [CompleteSpace X] (B : ℝ → X →L[ℝ] X) (Q : X →L[ℝ] X) (r c lam C0 : ℝ) (nu mu : ℝ → ℝ)
    (hBQ : (B 0).comp Q = r • Q) (hQ : ‖Q‖ = 1) (hmu : ∀ t, mu t = c * nu t) (hc : 0 ≤ c)
    (hlam : c * C0 ≤ lam)
    (hint : ∀ t, 0 ≤ t → IntegrableOn (fun s ↦ Real.exp (r * (t - s)) * nu s) (Ioi t) volume ∧
      (∫ s in Ioi t, Real.exp (r * (t - s)) * nu s) ≤ C0)
    (hB : ∀ t, B t = B 0 := by intro _; rfl) :
    (∀ t, 0 ≤ t → IntegrableOn
      (fun s ↦ ‖(halfLineLinearEvol B t s).comp Q‖ * nu s) (Ioi t) volume) ∧
    (∃ C, ∀ t, 0 ≤ t → (∫ s in Ioi t, ‖(halfLineLinearEvol B t s).comp Q‖ * nu s) ≤ C) ∧
    (∀ t, 0 ≤ t → IntegrableOn
      (fun s ↦ ‖(halfLineLinearEvol B t s).comp Q‖ * mu s) (Ioi t) volume) ∧
    (∀ t, 0 ≤ t → (∫ s in Ioi t, ‖(halfLineLinearEvol B t s).comp Q‖ * mu s) ≤ lam) := by
  have heq t (ht : 0 ≤ t) : EqOn (fun s ↦ Real.exp (r * (t - s)) * nu s)
      (fun s ↦ ‖(halfLineLinearEvol B t s).comp Q‖ * nu s) (Ioi t) := fun s hs ↦ by
    dsimp only; rw [norm_halfLineLinearEvol_const_comp_proj B hB Q r hBQ hQ ht (ht.trans hs.le)]
  have hi t (ht : 0 ≤ t) :
      IntegrableOn (fun s ↦ ‖(halfLineLinearEvol B t s).comp Q‖ * nu s) (Ioi t) volume ∧
      (∫ s in Ioi t, ‖(halfLineLinearEvol B t s).comp Q‖ * nu s) ≤ C0 :=
    ⟨(hint t ht).1.congr_fun (heq t ht) measurableSet_Ioi,
      (setIntegral_congr_fun measurableSet_Ioi (heq t ht)).symm.trans_le (hint t ht).2⟩
  refine ⟨fun t ht ↦ (hi t ht).1, ⟨C0, fun t ht ↦ (hi t ht).2⟩, fun t ht ↦ ?_, fun t ht ↦ ?_⟩
  · simp only [hmu, mul_left_comm _ c]; exact (hi t ht).1.const_mul c
  · simp only [hmu, mul_left_comm _ c, integral_const_mul]
    exact (mul_le_mul_of_nonneg_left (hi t ht).2 hc).trans hlam

private lemma int_Icc_exp_neg_sub_le (t : ℝ) :
    IntervalIntegrable (fun s : ℝ ↦ Real.exp (-1 * (t - s)) * 1) volume 0 t ∧
    (∫ s in (0 : ℝ)..t, Real.exp (-1 * (t - s)) * 1) ≤ 1 := by
  have hc : Continuous (fun s : ℝ ↦ Real.exp (-1 * (t - s)) * 1) := by fun_prop
  have hi := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun s _ ↦ by simpa using ((hasDerivAt_const s t).sub (hasDerivAt_id s)).neg.exp)
    (hc.intervalIntegrable 0 t)
  exact ⟨hc.intervalIntegrable 0 t, by
    simp only [hi, sub_self, zero_sub, Real.exp_zero]; linarith [Real.exp_pos (-t)]⟩

private lemma int_Ioi_exp_sub_le {t : ℝ} :
    IntegrableOn (fun s : ℝ ↦ Real.exp (1 * (t - s)) * 1) (Ioi t) volume ∧
    (∫ s in Ioi t, Real.exp (1 * (t - s)) * 1) ≤ 1 := by
  have heq : EqOn (fun s : ℝ ↦ Real.exp (1 * (t - s)) * 1)
      (fun s ↦ Real.exp t * Real.exp (-s)) (Ioi t) := fun s _ ↦ by
    dsimp only; rw [one_mul, mul_one, Real.exp_sub, div_eq_mul_inv, Real.exp_neg]
  refine ⟨IntegrableOn.congr_fun ((integrableOn_exp_neg_Ioi t).const_mul (Real.exp t))
    heq.symm measurableSet_Ioi, ?_⟩
  rw [setIntegral_congr_fun measurableSet_Ioi heq, integral_const_mul, integral_exp_neg_Ioi,
    ← Real.exp_add, add_neg_cancel, Real.exp_zero]

private lemma cont_H_nontriv {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    (H : ℝ → X → X) (q w : X)
    (h : (∀ t x, 0 ≤ t → H t x = x) → HasDerivWithinAt (fun t ↦ H t q) w (Ici 0) 0)
    (hw : w ≠ 0) : ∃ t x, 0 ≤ t ∧ H t x ≠ x := by
  by_contra hid; push Not at hid
  exact hw ((uniqueDiffWithinAt_Ici (0 : ℝ)).eq_deriv (Ici 0)
    ((hasDerivWithinAt_const 0 (Ici (0 : ℝ)) q).congr_of_eventuallyEq
      (Eventually.mono self_mem_nhdsWithin fun t ht ↦ hid t q ht) (hid 0 q le_rfl)) (h hid)).symm

private lemma cont_barH_nontriv {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {B : ℝ → X →L[ℝ] X} {F : ℝ → X → X} {U : ℝ → ℝ → X → X} (barH : ℝ → X → X)
    (hU : IsHalfLineNonlinearEvol B F U) (q : X) (w : X → X → X)
    (h : ∀ y : ℝ → X, IsHalfLineNonlinearSol B F y →
      HasDerivWithinAt (fun t ↦ barH t (y t)) (w (barH 0 (y 0)) (y 0)) (Ici 0) 0)
    (hne : B 0 q + F 0 q ≠ w q q) : ∃ t x, 0 ≤ t ∧ barH t x ≠ x := by
  by_contra hid; push Not at hid
  rcases isHalfLineNonlinearEvol_iff.mp hU with ⟨hUd, -, -, hUs, -⟩
  have hyn := hUs 0 le_rfl q
  have huniq := (uniqueDiffWithinAt_Ici (0 : ℝ)).eq_deriv (Ici 0)
    ((isHalfLineNonlinearSol_iff.mp hyn) 0 le_rfl) ((h _ hyn).congr_of_eventuallyEq
      (Eventually.mono self_mem_nhdsWithin fun t ht ↦ (hid t _ ht).symm) (hid 0 _ le_rfl).symm)
  rw [hid 0 _ le_rfl, hUd 0 le_rfl q] at huniq; exact hne (by simpa [hUd 0 le_rfl q] using huniq)

private lemma abs_clip01_sub (a b : ℝ) : |min (max a 0) 1 - min (max b 0) 1| ≤ |a - b| := by
  have hm := abs_max_sub_max_le_abs (-max a 0) (-max b 0) (-1)
  rw [max_neg_neg, max_neg_neg,
    show -min (max a 0) 1 - -min (max b 0) 1 = -(min (max a 0) 1 - min (max b 0) 1) by ring,
    abs_neg, show -max a 0 - -max b 0 = -(max a 0 - max b 0) by ring, abs_neg] at hm
  exact hm.trans (abs_max_sub_max_le_abs a b 0)

end SharedHelpers

/-! ### Part 1: Example 2.1 (`\label{EXM}`) on `EuclideanSpace ℝ (Fin 5)` -/

section Example2

/-- Stable index set `K^s = {0, 1}` for Examples 2.1 and 3.1. -/
def exmKs : Finset (Fin 5) := {0, 1}
/-- Unfolding identity for `exmKs`. -/
lemma exmKs_def : exmKs = {0, 1} := by rfl
/-- Center index set `K^c = {2}` for Examples 2.1 and 3.1. -/
def exmKc : Finset (Fin 5) := {2}
/-- Unfolding identity for `exmKc`. -/
lemma exmKc_def : exmKc = {2} := by rfl
/-- Unstable index set `K^u = {3, 4}` for Examples 2.1 and 3.1. -/
def exmKu : Finset (Fin 5) := {3, 4}
/-- Unfolding identity for `exmKu`. -/
lemma exmKu_def : exmKu = {3, 4} := by rfl

/-- Orthogonal coordinate projection onto index `k : Fin 5` in `EuclideanSpace ℝ (Fin 5)`. -/
noncomputable def exmProj (k : Fin 5) :
    EuclideanSpace ℝ (Fin 5) →L[ℝ] EuclideanSpace ℝ (Fin 5) :=
  LinearMap.mkContinuous
    { toFun := fun x ↦ EuclideanSpace.single k (x k)
      map_add' := fun x y ↦ by ext j; simp [PiLp.single_apply]; split_ifs <;> ring
      map_smul' := fun c x ↦ by ext j; simp [PiLp.single_apply, smul_eq_mul] }
    1 (fun x ↦ by simpa [PiLp.norm_single, Real.norm_eq_abs] using PiLp.norm_apply_le x k)

/-- Pointwise evaluation of `exmProj`. -/
@[simp, grind =] lemma exmProj_apply (k : Fin 5) (x : EuclideanSpace ℝ (Fin 5)) :
    exmProj k x = EuclideanSpace.single k (x k) := by rfl

private lemma exmProj_comp_ne {k l : Fin 5} (hkl : k ≠ l) : (exmProj k).comp (exmProj l) = 0 := by
  ext x j; simp only [ContinuousLinearMap.comp_apply, exmProj_apply, PiLp.single_apply,
    zero_apply, PiLp.zero_apply]; by_cases hj : j = k <;> simp [hj, hkl]

private lemma exmProj_sum_eq_id :
    (∑ k : Fin 5, exmProj k) = ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 5)) := by
  ext x j; fin_cases j <;> simp

private lemma norm_exmProj_eq_one (k : Fin 5) : ‖exmProj k‖ = 1 :=
  le_antisymm (LinearMap.mkContinuous_norm_le _ zero_le_one _)
    (by simpa [PiLp.norm_single] using (exmProj k).le_opNorm (EuclideanSpace.single k (1 : ℝ)))

private noncomputable def exmDiagCLM (d : Fin 5 → ℝ) :
    EuclideanSpace ℝ (Fin 5) →L[ℝ] EuclideanSpace ℝ (Fin 5) := ∑ k : Fin 5, d k • exmProj k

private lemma exmDiagCLM_apply (d : Fin 5 → ℝ) (x : EuclideanSpace ℝ (Fin 5)) (j : Fin 5) :
    (exmDiagCLM d x) j = d j * x j := by fin_cases j <;> simp [exmDiagCLM, Fin.sum_univ_five]

private lemma exmDiagCLM_comp_proj (d : Fin 5 → ℝ) (k : Fin 5) :
    (exmDiagCLM d).comp (exmProj k) = d k • exmProj k := by
  ext x j; rw [ContinuousLinearMap.comp_apply, exmDiagCLM_apply]
  simp only [exmProj_apply, PiLp.single_apply, mul_ite, mul_zero, smul_apply, PiLp.smul_apply,
    smul_eq_mul]
  split_ifs with h <;> [subst h; skip] <;> simp

private lemma abs_sin2_sub_le (x y : EuclideanSpace ℝ (Fin 5)) :
    |Real.sin (x 2) - Real.sin (y 2)| ≤ ‖x - y‖ :=
  (Real.abs_sin_sub_sin_le (x 2) (y 2)).trans
    (by simpa [Real.norm_eq_abs, PiLp.sub_apply] using PiLp.norm_apply_le (x - y) 2)

private lemma mem_exmKs_union_exmKu {k : Fin 5} (hk : k ∈ exmKs ∪ exmKu) : k ≠ 2 := by
  simp only [exmKs_def, exmKu_def, Finset.mem_union, Finset.mem_insert,
    Finset.mem_singleton] at hk
  rcases hk with (rfl | rfl) | (rfl | rfl) <;> decide

private lemma exm_sin_nonlin (F : EuclideanSpace ℝ (Fin 5) → EuclideanSpace ℝ (Fin 5))
    {c : ℝ} (hc : c ≠ 0) (h0 : ∀ x, (F x) 0 = c * Real.sin (x 2)) :
    ¬ (∀ x y, F (x + y) = F x + F y) := fun h ↦ by
  let q := EuclideanSpace.single (2 : Fin 5) (Real.pi / 2)
  have hv := congrArg (fun v : EuclideanSpace ℝ (Fin 5) ↦ v 0) (h q q)
  simp only [PiLp.add_apply, h0, q, PiLp.single_apply, Fin.isValue, ↓reduceIte, ← two_mul,
    mul_div_cancel₀ _ (by norm_num : (2 : ℝ) ≠ 0), Real.sin_pi, Real.sin_pi_div_two] at hv
  exact hc (by linarith)

/-- Constant coordinate projection family `P^k_n = exmProj k` for Example 2.1. -/
noncomputable def exm2P (k : Fin 5) (_ : ℕ) :
    EuclideanSpace ℝ (Fin 5) →L[ℝ] EuclideanSpace ℝ (Fin 5) := exmProj k
/-- Unfolding identity for `exm2P`. -/
lemma exm2P_def (k : Fin 5) (n : ℕ) : exm2P k n = exmProj k := by rfl
/-- Pointwise evaluation of `exm2P`. -/
@[simp, grind =] lemma exm2P_apply (k : Fin 5) (n : ℕ) (x : EuclideanSpace ℝ (Fin 5)) :
    exm2P k n x = EuclideanSpace.single k (x k) := by rfl

/-- Diagonal entries `(2⁻¹, 1, 1, 1, 2)` for Example 2.1. -/
noncomputable def exm2Diag (k : Fin 5) : ℝ := if k = 0 then 2⁻¹ else if k = 4 then 2 else 1
/-- Unfolding identity for `exm2Diag` as `![2⁻¹, 1, 1, 1, 2]`. -/
lemma exm2Diag_def : exm2Diag = ![2⁻¹, 1, 1, 1, 2] := by ext k; fin_cases k <;> rfl

/-- Constant diagonal linear automorphism `A_n = diag(2⁻¹, 1, 1, 1, 2)` for Example 2.1. -/
noncomputable def exm2A (_ : ℕ) : EuclideanSpace ℝ (Fin 5) ≃L[ℝ] EuclideanSpace ℝ (Fin 5) where
  toFun := exmDiagCLM exm2Diag
  invFun := exmDiagCLM (fun k ↦ (exm2Diag k)⁻¹)
  map_add' := (exmDiagCLM exm2Diag).map_add
  map_smul' := (exmDiagCLM exm2Diag).map_smul
  left_inv x := by ext j; fin_cases j <;> simp [exmDiagCLM_apply, exm2Diag]
  right_inv x := by ext j; fin_cases j <;> simp [exmDiagCLM_apply, exm2Diag]
  continuous_toFun := (exmDiagCLM exm2Diag).continuous
  continuous_invFun := (exmDiagCLM (fun k ↦ (exm2Diag k)⁻¹)).continuous

/-- Coordinate evaluation of `exm2A`. -/
@[simp, grind =] lemma exm2A_apply (n : ℕ) (x : EuclideanSpace ℝ (Fin 5)) (j : Fin 5) :
    (exm2A n x) j = exm2Diag j * x j := exmDiagCLM_apply exm2Diag x j

/-- Contraction weight `λ_k = 1 / 5` for Example 2.1. -/
noncomputable def exm2Lam (_ : Fin 5) : ℝ := 5⁻¹
/-- Pointwise evaluation of `exm2Lam`. -/
@[simp, grind =] lemma exm2Lam_apply (k : Fin 5) : exm2Lam k = 5⁻¹ := by rfl

/-- Bound weight `ν^k_n` for Example 2.1: `1` for `k ∈ {0, 4}` and `2⁻ⁿ` otherwise. -/
noncomputable def exm2Nu (k : Fin 5) (n : ℕ) : ℝ :=
  if k = 0 ∨ k = 4 then 1 else (2 : ℝ)⁻¹ ^ n
/-- Pointwise evaluation of `exm2Nu`. -/
@[simp, grind =] lemma exm2Nu_apply (k : Fin 5) (n : ℕ) :
    exm2Nu k n = if k = 0 ∨ k = 4 then 1 else (2 : ℝ)⁻¹ ^ n := by rfl

/-- Lipschitz weight `μ^k_n` for Example 2.1: `1 / 10` for `k ∈ {0, 4}` and `2⁻ⁿ / 5`. -/
noncomputable def exm2Mu (k : Fin 5) (n : ℕ) : ℝ :=
  if k = 0 ∨ k = 4 then (10 : ℝ)⁻¹ else (5 : ℝ)⁻¹ * (2 : ℝ)⁻¹ ^ n
/-- Pointwise evaluation of `exm2Mu`. -/
@[simp, grind =] lemma exm2Mu_apply (k : Fin 5) (n : ℕ) :
    exm2Mu k n = if k = 0 ∨ k = 4 then (10 : ℝ)⁻¹ else (5 : ℝ)⁻¹ * (2 : ℝ)⁻¹ ^ n := by rfl

/-- Multiscale projection splitting holds for Example 2.1. -/
theorem exm2_isDiscreteMultiscale : IsDiscreteMultiscale exmKs exmKu exmKc exm2P := by
  rw [isDiscreteMultiscale_iff]; refine ⟨by decide, by decide, by decide, fun _ ↦ ?_,
    fun _ _ _ _ _ hkl ↦ exmProj_comp_ne hkl⟩
  simp only [exmKs_def, exmKu_def, exmKc_def, exm2P_def]
  rw [← exmProj_sum_eq_id, Fin.sum_univ_five]
  simp [Finset.sum_insert, Finset.sum_singleton]; abel

/-- Standing Green-sum assumptions hold for Example 2.1 (`\label{EXM}`). -/
theorem exm2_hasDiscreteStandingAssumptions :
    HasDiscreteStandingAssumptions exm2A exmKs exmKu exm2P exm2Lam exm2Mu exm2Nu := by
  rw [hasDiscreteStandingAssumptions_iff]
  have hc k : ((exm2A 0 : EuclideanSpace ℝ (Fin 5) ≃L[ℝ] _) :
      EuclideanSpace ℝ (Fin 5) →L[ℝ] _).comp (exmProj k) = exm2Diag k • exmProj k :=
    exmDiagCLM_comp_proj exm2Diag k
  refine ⟨fun k _ ↦ ⟨by simp, fun _ ↦ by simp only [exm2Mu_apply]; split_ifs <;> positivity,
    fun _ ↦ by simp only [exm2Nu_apply]; split_ifs <;> positivity⟩, ?_, ?_⟩
  · intro k hk; rcases (by simpa [exmKs_def] using hk : k = 0 ∨ k = 1) with rfl | rfl
    · exact discrete_Ks_assump exm2A (exmProj 0) 2⁻¹ 10⁻¹ (exm2Lam 0) 2 (exm2Nu 0) (exm2Mu 0)
        (by simpa [exm2Diag] using hc 0) (norm_exmProj_eq_one 0) (by norm_num)
        (fun _ ↦ by norm_num) (by norm_num) (by norm_num [exm2Lam_apply])
        (fun n ↦ by simpa [exm2Nu_apply] using sum_Icc_half_pow_sub_le n)
    · exact discrete_Ks_assump exm2A (exmProj 1) 1 5⁻¹ (exm2Lam 1) 1 (exm2Nu 1) (exm2Mu 1)
        (by simpa [exm2Diag] using hc 1) (norm_exmProj_eq_one 1) zero_le_one (fun _ ↦ by simp)
        (by norm_num) (by simp) fun n ↦ by
          simp only [exm2Nu_apply, Fin.reduceEq, or_self, ↓reduceIte, one_pow, one_mul,
            sum_Icc_half_pow_eq]
          exact sub_le_self 1 (by positivity)
  · intro k hk; rcases (by simpa [exmKu_def] using hk : k = 3 ∨ k = 4) with rfl | rfl
    · exact discrete_Ku_assump exm2A (exmProj 3) 1 5⁻¹ (exm2Lam 3) 1 (exm2Nu 3) (exm2Mu 3)
        (by simpa [exm2Diag] using hc 3) (norm_exmProj_eq_one 3) zero_lt_one (fun _ ↦ by simp)
        (by norm_num) (by simp) fun n ↦ by
          obtain ⟨hs, ht⟩ := summable_tsum_half_pow (n + 1)
          refine ⟨by simpa [exm2Nu_apply] using hs, ?_⟩
          have h1 : (∑' j : ℕ, (1 : ℝ)⁻¹ ^ (1 + j) * exm2Nu 3 (n + 1 + j)) =
              (2⁻¹ : ℝ) ^ (n + 1) * 2 := by simpa [exm2Nu_apply] using ht
          rw [h1, pow_succ, mul_assoc]; norm_num; exact pow_le_one₀ (by norm_num) (by norm_num)
    · exact discrete_Ku_assump exm2A (exmProj 4) 2 10⁻¹ (exm2Lam 4) 1 (exm2Nu 4) (exm2Mu 4)
        (by simpa [exm2Diag] using hc 4) (norm_exmProj_eq_one 4) (by norm_num)
        (fun _ ↦ by norm_num) (by norm_num) (by norm_num [exm2Lam_apply])
        (fun _ ↦ ⟨(summable_tsum_half_pow 1).1.congr (fun j ↦ by simp [exm2Nu_apply]),
          by simpa [exm2Nu_apply, pow_one] using le_of_eq (summable_tsum_half_pow 1).2⟩)

/-- General Example 2.1 (`\label{EXM}`) linearization theorem including the omitted homeomorphism
hypothesis along `K^c`. -/
theorem exm2_linearization {f : ℕ → EuclideanSpace ℝ (Fin 5) → EuclideanSpace ℝ (Fin 5)}
    (hf_homeo : ∀ n, IsHomeomorph (fun x ↦ exm2A n x + f n x))
    (hf_bound : ∀ k ∈ exmKs ∪ exmKu, ∀ n, 1 ≤ n → ∀ x, ‖exm2P k n (f (n - 1) x)‖ ≤ exm2Nu k n)
    (hf_lip : ∀ k ∈ exmKs ∪ exmKu, ∀ n, 1 ≤ n → ∀ x y,
      ‖exm2P k n (f (n - 1) x) - exm2P k n (f (n - 1) y)‖ ≤ exm2Mu k n * ‖x - y‖) :
    ∃ H barH τ barτ : ℕ → EuclideanSpace ℝ (Fin 5) → EuclideanSpace ℝ (Fin 5),
      (∀ n, Continuous (H n)) ∧ (∀ n, Continuous (τ n)) ∧
      (∀ n x, τ n x ∈ ⨆ k ∈ exmKc,
        LinearMap.range (exm2P k (n + 1) : EuclideanSpace ℝ (Fin 5) →ₗ[ℝ] _)) ∧
      (∀ n x, H (n + 1) (exm2A n x) = exm2A n (H n x) + f n (H n x) + τ n (H n x)) ∧
      (∃ C, ∀ n x, ‖H n x - x‖ ≤ C) ∧ (∀ n x, τ n x = -∑ k ∈ exmKc, exm2P k (n + 1) (f n x)) ∧
      (∀ n, Continuous (barH n)) ∧ (∀ n, Continuous (barτ n)) ∧
      (∀ n x, barτ n x ∈ ⨆ k ∈ exmKc,
        LinearMap.range (exm2P k (n + 1) : EuclideanSpace ℝ (Fin 5) →ₗ[ℝ] _)) ∧
      (∀ n x, barH (n + 1) (exm2A n x + f n x) = exm2A n (barH n x) + barτ n x) ∧
      (∃ C, ∀ n x, ‖barH n x - x‖ ≤ C) ∧ (∀ n x, barτ n x = -τ n x) ∧
      ((exmKc = ∅ ∨ ∀ k ∈ exmKc, ∀ n, 1 ≤ n → ∀ x, exm2P k n (f (n - 1) x) = 0) →
        (∀ n, IsHomeomorph (H n)) ∧ (∀ n, IsHomeomorph (barH n)) ∧
        (∀ n x, H n (barH n x) = x) ∧ (∀ n x, barH n (H n x) = x) ∧
        (∀ n x, H (n + 1) (exm2A n x) = exm2A n (H n x) + f n (H n x)) ∧
        (∀ n x, barH (n + 1) (exm2A n x + f n x) = exm2A n (barH n x)) ∧
        (∀ m n x, H m (Dynamics.discreteEvolEquiv exm2A m n x) =
          homeomorphCocycle (fun k y ↦ exm2A k y + f k y) hf_homeo m n (H n x)) ∧
        (∀ m n x, barH m (homeomorphCocycle (fun k y ↦ exm2A k y + f k y) hf_homeo m n x) =
          Dynamics.discreteEvolEquiv exm2A m n (barH n x))) :=
  discrete_multiscale_linearization exm2_isDiscreteMultiscale exm2_hasDiscreteStandingAssumptions
    hf_homeo (fun k hk ↦ hf_bound k (Finset.mem_union.mpr hk))
    (fun k hk ↦ hf_lip k (Finset.mem_union.mpr hk))
    (by simp [exmKs_def, exmKu_def, exm2Lam_apply]; norm_num)

/-- Center-supported perturbation failing the omitted homeomorphism condition in Example 2.1. -/
noncomputable def exm2BadF (_ : ℕ) (x : EuclideanSpace ℝ (Fin 5)) :
    EuclideanSpace ℝ (Fin 5) := -(exmProj 2 x)
/-- Pointwise evaluation of `exm2BadF`. -/
@[simp, grind =] lemma exm2BadF_apply (n : ℕ) (x : EuclideanSpace ℝ (Fin 5)) :
    exm2BadF n x = -(EuclideanSpace.single 2 (x 2)) := by rfl

/-- Counterexample recording the omitted homeomorphism condition along `K^c` in Example 2.1. -/
theorem exm2_missing_homeo_counterexample :
    (∀ n, Continuous (exm2BadF n)) ∧
    (∀ k ∈ exmKs ∪ exmKu, ∀ n, 1 ≤ n → ∀ x, ‖exm2P k n (exm2BadF (n - 1) x)‖ ≤ exm2Nu k n) ∧
    (∀ k ∈ exmKs ∪ exmKu, ∀ n, 1 ≤ n → ∀ x y,
      ‖exm2P k n (exm2BadF (n - 1) x) - exm2P k n (exm2BadF (n - 1) y)‖ ≤
        exm2Mu k n * ‖x - y‖) ∧
    ¬ IsHomeomorph (fun x ↦ exm2A 0 x + exm2BadF 0 x) := by
  have horth k (hk : k ∈ exmKs ∪ exmKu) n x : exm2P k n (exm2BadF (n - 1) x) = 0 := by
    rw [exm2P_def, show exm2BadF (n - 1) x = -(exmProj 2 x) from rfl, map_neg,
      ← ContinuousLinearMap.comp_apply, exmProj_comp_ne (mem_exmKs_union_exmKu hk), zero_apply,
      neg_zero]
  refine ⟨fun _ ↦ (exmProj 2).continuous.neg, fun k hk n _ x ↦ ?_,
    fun k hk n _ x y ↦ ?_, fun hhom ↦ ?_⟩
  · rw [horth k hk n x, norm_zero]; simp only [exm2Nu_apply]; split_ifs <;> positivity
  · rw [horth k hk n x, horth k hk n y, sub_self, norm_zero]
    exact mul_nonneg (by simp only [exm2Mu_apply]; split_ifs <;> positivity) (norm_nonneg _)
  · simpa using congrArg (fun v : EuclideanSpace ℝ (Fin 5) ↦ v 2) <| hhom.bijective.injective
      (by ext j; fin_cases j <;> simp [exm2Diag] :
        (fun x ↦ exm2A 0 x + exm2BadF 0 x) (EuclideanSpace.single 2 1) =
        (fun x ↦ exm2A 0 x + exm2BadF 0 x) 0)

/-- Explicit non-zero nonlinear perturbation for Example 2.1. -/
noncomputable def exm2WitF (n : ℕ) (x : EuclideanSpace ℝ (Fin 5)) : EuclideanSpace ℝ (Fin 5) :=
  WithLp.toLp 2 fun j : Fin 5 ↦ if j = 0 ∨ j = 4 then (10 : ℝ)⁻¹ * Real.sin (x 2)
    else if j = 2 then x 2 else (5 : ℝ)⁻¹ * (2 : ℝ)⁻¹ ^ (n + 1) * Real.sin (x 2)
/-- Coordinate evaluation of `exm2WitF`. -/
@[simp, grind =] lemma exm2WitF_apply (n : ℕ) (x : EuclideanSpace ℝ (Fin 5)) (j : Fin 5) :
    exm2WitF n x j = if j = 0 ∨ j = 4 then (10 : ℝ)⁻¹ * Real.sin (x 2)
      else if j = 2 then x 2 else (5 : ℝ)⁻¹ * (2 : ℝ)⁻¹ ^ (n + 1) * Real.sin (x 2) := by rfl

private lemma exm2WitF_cont (n : ℕ) : Continuous (exm2WitF n) :=
  (PiLp.continuous_toLp 2 _).comp (continuous_pi fun j ↦ by dsimp only; split_ifs <;> fun_prop)

private lemma exm2WitF_homeo (n : ℕ) : IsHomeomorph (fun x ↦ exm2A n x + exm2WitF n x) :=
  (Homeomorph.mk
    ⟨fun x ↦ exm2A n x + exm2WitF n x, fun y ↦ WithLp.toLp 2 fun j : Fin 5 ↦
      if j = 0 then 2 * (y 0 - 10⁻¹ * Real.sin (2⁻¹ * y 2))
      else if j = 4 then 2⁻¹ * (y 4 - 10⁻¹ * Real.sin (2⁻¹ * y 2))
      else if j = 2 then 2⁻¹ * y 2 else y j - 5⁻¹ * (2 : ℝ)⁻¹ ^ (n + 1) * Real.sin (2⁻¹ * y 2),
      fun x ↦ by ext j; fin_cases j <;>
        simp [exm2Diag, show (2⁻¹ : ℝ) * (x 2 + x 2) = x 2 by ring],
      fun y ↦ by ext j; fin_cases j <;>
        simp [exm2Diag, show (2⁻¹ : ℝ) * y 2 + 2⁻¹ * y 2 = y 2 by ring]⟩
    ((exm2A n).continuous.add (exm2WitF_cont n))
    ((PiLp.continuous_toLp 2 _).comp (continuous_pi fun j ↦ by
      dsimp only; split_ifs <;> fun_prop))).isHomeomorph

/-- Non-trivial nonlinear witness for Example 2.1. -/
theorem exm2_witness_nonlinear :
    (∀ n, Continuous (exm2WitF n)) ∧
    (∀ n, IsHomeomorph (fun x ↦ exm2A n x + exm2WitF n x)) ∧
    ¬ (∀ x y : EuclideanSpace ℝ (Fin 5), exm2WitF 0 (x + y) = exm2WitF 0 x + exm2WitF 0 y) ∧
    (∃ H barH τ barτ : ℕ → EuclideanSpace ℝ (Fin 5) → EuclideanSpace ℝ (Fin 5),
      (∀ n, Continuous (H n)) ∧ (∀ n, Continuous (τ n)) ∧
      (∀ n x, τ n x ∈ ⨆ k ∈ exmKc,
        LinearMap.range (exm2P k (n + 1) : EuclideanSpace ℝ (Fin 5) →ₗ[ℝ] _)) ∧
      (∀ n x, H (n + 1) (exm2A n x) = exm2A n (H n x) + exm2WitF n (H n x) + τ n (H n x)) ∧
      (∃ C, ∀ n x, ‖H n x - x‖ ≤ C) ∧ (∀ n, Continuous (barH n)) ∧ (∀ n, Continuous (barτ n)) ∧
      (∀ n x, barτ n x ∈ ⨆ k ∈ exmKc,
        LinearMap.range (exm2P k (n + 1) : EuclideanSpace ℝ (Fin 5) →ₗ[ℝ] _)) ∧
      (∀ n x, barH (n + 1) (exm2A n x + exm2WitF n x) = exm2A n (barH n x) + barτ n x) ∧
      (∃ C, ∀ n x, ‖barH n x - x‖ ≤ C) ∧ (∃ n x, H n x ≠ x) ∧ (∃ n x, barH n x ≠ x) ∧
      (∀ n, τ n (EuclideanSpace.single 2 1) ≠ 0) ∧
      (∀ n, barτ n (EuclideanSpace.single 2 1) ≠ 0)) := by
  have hf_bd k (hk : k ∈ exmKs ∪ exmKu) n (hn : 1 ≤ n) x :
      ‖exm2P k n (exm2WitF (n - 1) x)‖ ≤ exm2Nu k n := by
    have hsin := Real.abs_sin_le_one (x 2); have hk2 := mem_exmKs_union_exmKu hk
    rw [exm2P_apply, PiLp.norm_single, Real.norm_eq_abs, exm2WitF_apply, exm2Nu_apply,
      Nat.sub_add_cancel hn]
    split_ifs <;> rw [abs_mul, abs_of_nonneg (by positivity)] <;>
      nlinarith [pow_nonneg (by norm_num : (0 : ℝ) ≤ 2⁻¹) n]
  have hf_lip k (hk : k ∈ exmKs ∪ exmKu) n (hn : 1 ≤ n) x y :
      ‖exm2P k n (exm2WitF (n - 1) x) - exm2P k n (exm2WitF (n - 1) y)‖ ≤
        exm2Mu k n * ‖x - y‖ := by
    have hsin := abs_sin2_sub_le x y; have hk2 := mem_exmKs_union_exmKu hk
    rw [exm2P_def, ← map_sub, exmProj_apply, PiLp.norm_single, Real.norm_eq_abs, PiLp.sub_apply,
      exm2WitF_apply, exm2WitF_apply, exm2Mu_apply, Nat.sub_add_cancel hn]
    split_ifs <;> rw [← mul_sub, abs_mul, abs_of_nonneg (by positivity)] <;> gcongr
  obtain ⟨H, barH, τ, barτ, hHc, hτc, hτm, hHe, hHb, hτe, hbarHc, hbarτc, hbarτm, hbarHe,
    hbarHb, hbarτe, -⟩ := exm2_linearization exm2WitF_homeo hf_bd hf_lip
  let q := EuclideanSpace.single (2 : Fin 5) (Real.pi / 2)
  have hτn n : τ n (EuclideanSpace.single 2 1) ≠ 0 := fun h0 ↦ by
    have hc := congrArg (fun v : EuclideanSpace ℝ (Fin 5) ↦ v 2) h0
    rw [hτe n _] at hc; simp [exmKc_def] at hc
  exact ⟨exm2WitF_cont, exm2WitF_homeo,
    exm_sin_nonlin (exm2WitF 0) (c := 10⁻¹) (by norm_num) (fun _ ↦ by simp), H, barH, τ, barτ,
    hHc, hτc, hτm, hHe, hHb, hbarHc, hbarτc, hbarτm, hbarHe, hbarHb,
    by by_contra hid; push Not at hid
       have hq := congrArg (fun v : EuclideanSpace ℝ (Fin 5) ↦ v 0) (hHe 0 q)
       rw [hid 1 _, hid 0 q, hτe 0 q] at hq; simp [exm2Diag, exmKc_def, q] at hq,
    by by_contra hid; push Not at hid
       have hq := congrArg (fun v : EuclideanSpace ℝ (Fin 5) ↦ v 0) (hbarHe 0 q)
       rw [hid 1 _, hid 0 q, hbarτe 0 q, hτe 0 q, neg_neg] at hq
       simp [exm2Diag, exmKc_def, q] at hq,
    hτn, fun n h0 ↦ hτn n (by simpa [hbarτe n _] using h0)⟩

end Example2

/-! ### Part 2: Example 3.1 (`main.tex`, lines 866–882) on `EuclideanSpace ℝ (Fin 5)` -/

section Example3

/-- Constant coordinate projection family `P^k(t) = exmProj k` for Example 3.1. -/
noncomputable def exm3P (k : Fin 5) (_ : ℝ) :
    EuclideanSpace ℝ (Fin 5) →L[ℝ] EuclideanSpace ℝ (Fin 5) := exmProj k
/-- Unfolding identity for `exm3P`. -/
lemma exm3P_def (k : Fin 5) (t : ℝ) : exm3P k t = exmProj k := by rfl
/-- Pointwise evaluation of `exm3P`. -/
@[simp, grind =] lemma exm3P_apply (k : Fin 5) (t : ℝ) (x : EuclideanSpace ℝ (Fin 5)) :
    exm3P k t x = EuclideanSpace.single k (x k) := by rfl

/-- Contraction weight `λ_k = 1 / 5` for Example 3.1. -/
noncomputable def exm3Lam (k : Fin 5) : ℝ := exm2Lam k
/-- Pointwise evaluation of `exm3Lam`. -/
@[simp, grind =] lemma exm3Lam_apply (k : Fin 5) : exm3Lam k = 5⁻¹ := by rfl

/-- Diagonal entries `(-1, 0, 0, 0, 1)` for Example 3.1. -/
def exm3Diag (k : Fin 5) : ℝ := if k = 0 then -1 else if k = 4 then 1 else 0
/-- Unfolding identity for `exm3Diag` as `![-1, 0, 0, 0, 1]`. -/
lemma exm3Diag_def : exm3Diag = ![-1, 0, 0, 0, 1] := by ext k; fin_cases k <;> rfl

/-- Constant diagonal linear generator `A(t) = diag(-1, 0, 0, 0, 1)` for Example 3.1. -/
noncomputable def exm3A (_ : ℝ) : EuclideanSpace ℝ (Fin 5) →L[ℝ] EuclideanSpace ℝ (Fin 5) :=
  exmDiagCLM exm3Diag
/-- Coordinate evaluation of `exm3A`. -/
@[simp, grind =] lemma exm3A_apply (t : ℝ) (x : EuclideanSpace ℝ (Fin 5)) (j : Fin 5) :
    (exm3A t x) j = exm3Diag j * x j := exmDiagCLM_apply exm3Diag x j

/-- Bound weight `ν^k(t)` for Example 3.1: `1` for `k ∈ {0, 4}` and `exp(-t)` otherwise. -/
noncomputable def exm3Nu (k : Fin 5) (t : ℝ) : ℝ := if k = 0 ∨ k = 4 then 1 else Real.exp (-t)
/-- Pointwise evaluation of `exm3Nu`. -/
@[simp, grind =] lemma exm3Nu_apply (k : Fin 5) (t : ℝ) :
    exm3Nu k t = if k = 0 ∨ k = 4 then 1 else Real.exp (-t) := by rfl

/-- Lipschitz weight `μ^k(t)` for Example 3.1: `1 / 5` for `k ∈ {0, 4}` and `exp(-t) / 5`. -/
noncomputable def exm3Mu (k : Fin 5) (t : ℝ) : ℝ :=
  if k = 0 ∨ k = 4 then (5 : ℝ)⁻¹ else (5 : ℝ)⁻¹ * Real.exp (-t)
/-- Pointwise evaluation of `exm3Mu`. -/
@[simp, grind =] lemma exm3Mu_apply (k : Fin 5) (t : ℝ) :
    exm3Mu k t = if k = 0 ∨ k = 4 then (5 : ℝ)⁻¹ else (5 : ℝ)⁻¹ * Real.exp (-t) := by rfl

/-- Multiscale projection splitting holds for Example 3.1. -/
theorem exm3_isContinuousMultiscale : IsContinuousMultiscale exmKs exmKu exmKc exm3P := by
  rw [isContinuousMultiscale_iff]; refine ⟨by decide, by decide, by decide, fun _ _ ↦ ?_,
    fun _ _ _ _ _ _ hkl ↦ exmProj_comp_ne hkl, fun _ _ ↦ aestronglyMeasurable_const⟩
  simp only [exmKs_def, exmKu_def, exmKc_def, exm3P_def]
  rw [← exmProj_sum_eq_id, Fin.sum_univ_five]
  simp [Finset.sum_insert, Finset.sum_singleton]; abel

/-- Standing Green-integral assumptions `\eqref{c1}`–`\eqref{c4}` hold for Example 3.1. -/
theorem exm3_hasContinuousStandingAssumptions :
    HasContinuousStandingAssumptions exm3A exmKs exmKu exm3P exm3Lam exm3Mu exm3Nu := by
  rw [hasContinuousStandingAssumptions_iff]
  have hc k : (exm3A 0).comp (exmProj k) = exm3Diag k • exmProj k :=
    exmDiagCLM_comp_proj exm3Diag k
  have hae (c : Prop) [Decidable c] (a : ℝ) {g : ℝ → ℝ} (hg : Continuous g) {μ : Measure ℝ} :
      AEStronglyMeasurable (fun t ↦ if c then a else g t) μ :=
    Continuous.aestronglyMeasurable <| by
      by_cases h : c <;> simp only [h, ↓reduceIte] <;> [exact continuous_const; exact hg]
  refine ⟨fun k _ ↦ ⟨by simp, hae _ _ (by fun_prop), hae _ _ (by fun_prop),
      fun _ _ ↦ by simp only [exm3Mu_apply]; split_ifs <;> positivity,
      fun _ _ ↦ by simp only [exm3Nu_apply]; split_ifs <;> positivity⟩, ?_, ?_⟩
  · intro k hk; rcases (by simpa [exmKs_def] using hk : k = 0 ∨ k = 1) with rfl | rfl
    · exact cont_Ks_assump exm3A (exmProj 0) (-1) 5⁻¹ (exm3Lam 0) 1 (exm3Nu 0) (exm3Mu 0)
        (by rw [hc 0]; congr 1) (norm_exmProj_eq_one 0) (fun _ ↦ by simp)
        (by norm_num) (by norm_num [exm3Lam_apply])
        (fun t _ ↦ by simpa [exm3Nu_apply] using int_Icc_exp_neg_sub_le t)
    · exact cont_Ks_assump exm3A (exmProj 1) 0 5⁻¹ (exm3Lam 1) 1 (exm3Nu 1) (exm3Mu 1)
        (by rw [hc 1]; congr 1) (norm_exmProj_eq_one 1) (fun _ ↦ by simp)
        (by norm_num) (by norm_num [exm3Lam_apply]) fun t _ ↦ by
          have hce : Continuous (fun s : ℝ ↦ Real.exp (-s)) := by fun_prop
          have hi := intervalIntegral.integral_eq_sub_of_hasDerivAt
            (fun s _ ↦ by simpa using (hasDerivAt_id s).neg.exp.fun_neg)
            (hce.intervalIntegrable 0 t)
          exact ⟨by simpa [exm3Nu_apply] using hce.intervalIntegrable 0 t,
            by simpa [exm3Nu_apply, hi] using (Real.exp_pos (-t)).le⟩
  · intro k hk; rcases (by simpa [exmKu_def] using hk : k = 3 ∨ k = 4) with rfl | rfl
    · exact cont_Ku_assump exm3A (exmProj 3) 0 5⁻¹ (exm3Lam 3) 1 (exm3Nu 3) (exm3Mu 3)
        (by rw [hc 3]; congr 1) (norm_exmProj_eq_one 3) (fun _ ↦ by simp)
        (by norm_num) (by norm_num [exm3Lam_apply]) fun t ht ↦
          ⟨by simpa [exm3Nu_apply] using integrableOn_exp_neg_Ioi t, by
            rw [setIntegral_congr_fun measurableSet_Ioi (g := fun s ↦ Real.exp (-s))
              (fun _ _ ↦ by simp [exm3Nu_apply]), integral_exp_neg_Ioi]
            exact Real.exp_le_one_iff.mpr (neg_nonpos.mpr ht)⟩
    · exact cont_Ku_assump exm3A (exmProj 4) 1 5⁻¹ (exm3Lam 4) 1 (exm3Nu 4) (exm3Mu 4)
        (by simpa [exm3Diag] using hc 4) (norm_exmProj_eq_one 4) (fun _ ↦ by simp) (by norm_num)
        (by norm_num [exm3Lam_apply])
        (fun _ _ ↦ by simpa [exm3Nu_apply] using int_Ioi_exp_sub_le)

/-- Forward quasi-conjugacy for Example 3.1, upgraded to classical solutions of `\eqref{sde1}`. -/
theorem exm3_forward_quasi_conjugacy
    {f : ℝ → EuclideanSpace ℝ (Fin 5) → EuclideanSpace ℝ (Fin 5)}
    (hf_cont : ContinuousOn (fun p : ℝ × EuclideanSpace ℝ (Fin 5) ↦ f p.1 p.2) (Ici 0 ×ˢ univ))
    (hf_bound : ∀ k ∈ exmKs ∪ exmKu, ∀ t, 0 ≤ t → ∀ x, ‖exm3P k t (f t x)‖ ≤ exm3Nu k t)
    (hf_lip : ∀ k ∈ exmKs ∪ exmKu, ∀ t, 0 ≤ t → ∀ x y,
      ‖exm3P k t (f t x) - exm3P k t (f t y)‖ ≤ exm3Mu k t * ‖x - y‖) :
    ∃ H : ℝ → EuclideanSpace ℝ (Fin 5) → EuclideanSpace ℝ (Fin 5),
      ContinuousOn (fun p : ℝ × EuclideanSpace ℝ (Fin 5) ↦ H p.1 p.2) (Ici 0 ×ˢ univ) ∧
      (∃ C, ∀ t, 0 ≤ t → ∀ x, ‖H t x - x‖ ≤ C) ∧
      (∀ x, IsHalfLineLinearSol exm3A x →
        IsHalfLineForcedIntegralSol exm3A (fun t ↦ (∑ k ∈ exmKs, exm3P k t (f t (H t (x t)))) +
          (∑ k ∈ exmKu, exm3P k t (f t (H t (x t))))) (fun t ↦ H t (x t))) ∧
      (∀ x, IsHalfLineLinearSol exm3A x →
        IsHalfLineForcedSol exm3A (fun t ↦ (∑ k ∈ exmKs, exm3P k t (f t (H t (x t)))) +
          (∑ k ∈ exmKu, exm3P k t (f t (H t (x t))))) (fun t ↦ H t (x t))) ∧
      (∀ t s, 0 ≤ t → 0 ≤ s → ∀ x,
        H t (halfLineLinearEvol exm3A t s x) = halfLineLinearEvol exm3A t s (H s x) +
          ∫ r in s..t, halfLineLinearEvol exm3A t r
            ((∑ k ∈ exmKs, exm3P k r (f r (H r (halfLineLinearEvol exm3A r s x)))) +
              (∑ k ∈ exmKu, exm3P k r (f r (H r (halfLineLinearEvol exm3A r s x)))))) := by
  obtain ⟨H, hHc, hHb, hHi, _, hHcl, hHm⟩ := continuous_multiscale_forward_quasi_conjugacy
    continuousOn_const hf_cont exm3_isContinuousMultiscale exm3_hasContinuousStandingAssumptions
    (fun k hk ↦ hf_bound k (Finset.mem_union.mpr hk))
    (fun k hk ↦ hf_lip k (Finset.mem_union.mpr hk))
    (by simp [exmKs_def, exmKu_def, exm3Lam_apply]; norm_num)
  exact ⟨H, hHc, hHb, hHi, hHcl (fun k _ ↦ continuousOn_const), hHm⟩

/-- Full quasi-conjugacy for Example 3.1 given a global nonlinear evolution family `U`. -/
theorem exm3_quasi_conjugacy
    {f : ℝ → EuclideanSpace ℝ (Fin 5) → EuclideanSpace ℝ (Fin 5)}
    (hf_cont : ContinuousOn (fun p : ℝ × EuclideanSpace ℝ (Fin 5) ↦ f p.1 p.2) (Ici 0 ×ˢ univ))
    (hf_bound : ∀ k ∈ exmKs ∪ exmKu, ∀ t, 0 ≤ t → ∀ x, ‖exm3P k t (f t x)‖ ≤ exm3Nu k t)
    (hf_lip : ∀ k ∈ exmKs ∪ exmKu, ∀ t, 0 ≤ t → ∀ x y,
      ‖exm3P k t (f t x) - exm3P k t (f t y)‖ ≤ exm3Mu k t * ‖x - y‖)
    {U : ℝ → ℝ → EuclideanSpace ℝ (Fin 5) → EuclideanSpace ℝ (Fin 5)}
    (hU : IsHalfLineNonlinearEvol exm3A f U) :
    ∃ H barH : ℝ → EuclideanSpace ℝ (Fin 5) → EuclideanSpace ℝ (Fin 5),
      ContinuousOn (fun p : ℝ × EuclideanSpace ℝ (Fin 5) ↦ H p.1 p.2) (Ici 0 ×ˢ univ) ∧
      (∃ C, ∀ t, 0 ≤ t → ∀ x, ‖H t x - x‖ ≤ C) ∧
      (∀ x, IsHalfLineLinearSol exm3A x →
        IsHalfLineForcedSol exm3A (fun t ↦ (∑ k ∈ exmKs, exm3P k t (f t (H t (x t)))) +
          (∑ k ∈ exmKu, exm3P k t (f t (H t (x t))))) (fun t ↦ H t (x t))) ∧
      (∀ t s, 0 ≤ t → 0 ≤ s → ∀ x,
        H t (halfLineLinearEvol exm3A t s x) = halfLineLinearEvol exm3A t s (H s x) +
          ∫ r in s..t, halfLineLinearEvol exm3A t r
            ((∑ k ∈ exmKs, exm3P k r (f r (H r (halfLineLinearEvol exm3A r s x)))) +
              (∑ k ∈ exmKu, exm3P k r (f r (H r (halfLineLinearEvol exm3A r s x)))))) ∧
      ContinuousOn (fun p : ℝ × EuclideanSpace ℝ (Fin 5) ↦ barH p.1 p.2) (Ici 0 ×ˢ univ) ∧
      (∃ C, ∀ t, 0 ≤ t → ∀ x, ‖barH t x - x‖ ≤ C) ∧
      (∀ y, IsHalfLineNonlinearSol exm3A f y →
        IsHalfLineForcedIntegralSol exm3A
          (fun t ↦ ∑ k ∈ exmKc, exm3P k t (f t (y t))) (fun t ↦ barH t (y t))) ∧
      (∀ y, IsHalfLineNonlinearSol exm3A f y →
        IsHalfLineForcedSol exm3A
          (fun t ↦ ∑ k ∈ exmKc, exm3P k t (f t (y t))) (fun t ↦ barH t (y t))) := by
  obtain ⟨H, barH, hHc, hHb, _, _, hHcl, hHm, hbarHc, hbarHb, hbarHi, _, hbarHcl⟩ :=
    continuous_multiscale_quasi_conjugacy continuousOn_const hf_cont exm3_isContinuousMultiscale
      exm3_hasContinuousStandingAssumptions (fun k hk ↦ hf_bound k (Finset.mem_union.mpr hk))
      (fun k hk ↦ hf_lip k (Finset.mem_union.mpr hk))
      (by simp [exmKs_def, exmKu_def, exm3Lam_apply]; norm_num) hU
  exact ⟨H, barH, hHc, hHb, hHcl (fun k _ ↦ continuousOn_const), hHm,
    hbarHc, hbarHb, hbarHi, hbarHcl (fun k _ ↦ continuousOn_const)⟩

/-- Unconditional topological linearization for Example 3.1 when `f` vanishes along `exmKc`. -/
theorem exm3_linearization_center_zero
    {f : ℝ → EuclideanSpace ℝ (Fin 5) → EuclideanSpace ℝ (Fin 5)}
    (hf_cont : ContinuousOn (fun p : ℝ × EuclideanSpace ℝ (Fin 5) ↦ f p.1 p.2) (Ici 0 ×ˢ univ))
    (hf_bound : ∀ k ∈ exmKs ∪ exmKu, ∀ t, 0 ≤ t → ∀ x, ‖exm3P k t (f t x)‖ ≤ exm3Nu k t)
    (hf_lip : ∀ k ∈ exmKs ∪ exmKu, ∀ t, 0 ≤ t → ∀ x y,
      ‖exm3P k t (f t x) - exm3P k t (f t y)‖ ≤ exm3Mu k t * ‖x - y‖)
    (hKc : ∀ k ∈ exmKc, ∀ t, 0 ≤ t → ∀ x, exm3P k t (f t x) = 0) :
    ∃ (U : ℝ → ℝ → EuclideanSpace ℝ (Fin 5) → EuclideanSpace ℝ (Fin 5))
      (H barH : ℝ → EuclideanSpace ℝ (Fin 5) → EuclideanSpace ℝ (Fin 5)),
      IsHalfLineNonlinearEvol exm3A f U ∧
      ContinuousOn (fun p : ℝ × EuclideanSpace ℝ (Fin 5) ↦ H p.1 p.2) (Ici 0 ×ˢ univ) ∧
      ContinuousOn (fun p : ℝ × EuclideanSpace ℝ (Fin 5) ↦ barH p.1 p.2) (Ici 0 ×ˢ univ) ∧
      (∃ C, ∀ t, 0 ≤ t → ∀ x, ‖H t x - x‖ ≤ C) ∧ (∃ C, ∀ t, 0 ≤ t → ∀ x, ‖barH t x - x‖ ≤ C) ∧
      (∀ t, 0 ≤ t → IsHomeomorph (H t)) ∧ (∀ t, 0 ≤ t → IsHomeomorph (barH t)) ∧
      (∀ t, 0 ≤ t → ∀ x, H t (barH t x) = x) ∧ (∀ t, 0 ≤ t → ∀ x, barH t (H t x) = x) ∧
      (∀ x, IsHalfLineLinearSol exm3A x → IsHalfLineNonlinearSol exm3A f (fun t ↦ H t (x t))) ∧
      (∀ y, IsHalfLineNonlinearSol exm3A f y → IsHalfLineLinearSol exm3A (fun t ↦ barH t (y t))) ∧
      (∀ t s, 0 ≤ t → 0 ≤ s → ∀ x, H t (halfLineLinearEvol exm3A t s x) = U t s (H s x)) ∧
      (∀ t s, 0 ≤ t → 0 ≤ s → ∀ x,
        barH t (U t s x) = halfLineLinearEvol exm3A t s (barH s x)) :=
  continuous_multiscale_linearization continuousOn_const hf_cont
    exm3_isContinuousMultiscale exm3_hasContinuousStandingAssumptions
    (fun k hk ↦ hf_bound k (Finset.mem_union.mpr hk))
    (fun k hk ↦ hf_lip k (Finset.mem_union.mpr hk))
    (by simp [exmKs_def, exmKu_def, exm3Lam_apply]; norm_num) (Or.inr hKc)

/-- Peano-type perturbation for Example 3.1. -/
noncomputable def exm3PeanoF (_ : ℝ) (x : EuclideanSpace ℝ (Fin 5)) :
    EuclideanSpace ℝ (Fin 5) :=
  (5⁻¹ * min (max (x 2) 0) 1) • EuclideanSpace.single 4 1 +
    (2 * min (Real.sqrt (max (x 2) 0)) 1) • EuclideanSpace.single 2 1
/-- Pointwise evaluation of `exm3PeanoF`. -/
@[simp, grind =] lemma exm3PeanoF_apply (t : ℝ) (x : EuclideanSpace ℝ (Fin 5)) :
    exm3PeanoF t x = (5⁻¹ * min (max (x 2) 0) 1) • EuclideanSpace.single 4 1 +
      (2 * min (Real.sqrt (max (x 2) 0)) 1) • EuclideanSpace.single 2 1 := by rfl

private noncomputable def exm3yB2 (t : ℝ) : ℝ := if t ≤ 1 then t ^ 2 else 2 * t - 1
private noncomputable def exm3g (t : ℝ) : ℝ := 5⁻¹ * min (max (exm3yB2 t) 0) 1
private noncomputable def exm3yB4 (t : ℝ) : ℝ :=
  Real.exp t * ∫ r in (0 : ℝ)..t, Real.exp (-r) * exm3g r
private noncomputable def exm3yB (t : ℝ) : EuclideanSpace ℝ (Fin 5) :=
  exm3yB4 t • EuclideanSpace.single 4 1 + exm3yB2 t • EuclideanSpace.single 2 1

private lemma exm3g_cont : Continuous exm3g :=
  continuous_const.mul (((Continuous.if_le (by fun_prop) (by fun_prop) continuous_id
    continuous_const fun t ht ↦ by dsimp at ht; rw [ht]; norm_num).max continuous_const).min
    continuous_const)

private lemma exm3PeanoF_cont :
    ContinuousOn (fun p : ℝ × EuclideanSpace ℝ (Fin 5) ↦ exm3PeanoF p.1 p.2) (Ici 0 ×ˢ univ) :=
  have hx2 : Continuous (fun p : ℝ × EuclideanSpace ℝ (Fin 5) ↦ p.2 2) :=
    (PiLp.continuous_apply 2 (fun _ : Fin 5 ↦ ℝ) 2).comp continuous_snd
  (((continuous_const.mul ((hx2.max continuous_const).min continuous_const)).smul
    continuous_const).add ((continuous_const.mul ((hx2.max continuous_const).sqrt.min
    continuous_const)).smul continuous_const)).continuousOn

private lemma exm3yB2_hasDerivAt {t : ℝ} (ht : 0 ≤ t) :
    HasDerivAt exm3yB2 (2 * min (Real.sqrt (max (exm3yB2 t) 0)) 1) t := by
  rcases lt_trichotomy t 1 with ht1 | rfl | h1t
  · simpa [exm3yB2, ht1.le, max_eq_left (sq_nonneg t), Real.sqrt_sq ht] using
      (by simpa using hasDerivAt_pow 2 t : HasDerivAt _ (2 * t) t).congr_of_eventuallyEq
        (Eventually.mono (Iio_mem_nhds ht1) fun u hu ↦ by simp [exm3yB2, hu.le])
  · have hl : HasDerivWithinAt exm3yB2 2 (Iic 1) 1 :=
      (by simpa using (hasDerivAt_pow 2 (1 : ℝ)).hasDerivWithinAt :
        HasDerivWithinAt (fun u : ℝ ↦ u ^ 2) 2 (Iic 1) 1).congr
        (fun u hu ↦ by simp [exm3yB2, show u ≤ 1 from hu]) (by simp [exm3yB2])
    have hr : HasDerivWithinAt exm3yB2 2 (Ici 1) 1 :=
      (by simpa using (((hasDerivAt_id (1 : ℝ)).const_mul 2).sub_const 1).hasDerivWithinAt :
        HasDerivWithinAt (fun u : ℝ ↦ 2 * u - 1) 2 (Ici 1) 1).congr (fun u hu ↦ by
        by_cases h : u ≤ 1
        · rw [le_antisymm h hu]; simp [exm3yB2]; norm_num
        · simp [exm3yB2, h]) (by simp [exm3yB2]; norm_num)
    simpa [exm3yB2] using hasDerivWithinAt_univ.mp (by rw [← Iic_union_Ici]; exact hl.union hr)
  · have hsq : 1 < Real.sqrt (max (exm3yB2 t) 0) := Real.sqrt_one ▸ Real.sqrt_lt_sqrt zero_le_one
      (by simp only [exm3yB2, ite_eq_right_iff.mpr fun h ↦ absurd h (not_le.mpr h1t)]
          exact lt_max_of_lt_left (by linarith))
    simpa [min_eq_right hsq.le] using
      (by simpa using ((hasDerivAt_id t).const_mul 2).sub_const 1 :
        HasDerivAt (fun u : ℝ ↦ 2 * u - 1) 2 t).congr_of_eventuallyEq
        (Eventually.mono (Ioi_mem_nhds h1t) fun u hu ↦ by simp [exm3yB2, not_le.mpr hu])

private lemma exm3yB_sol : IsHalfLineNonlinearSol exm3A exm3PeanoF exm3yB := by
  rw [isHalfLineNonlinearSol_iff]; intro t ht
  have hc : Continuous (fun r : ℝ ↦ Real.exp (-r) * exm3g r) :=
    (Real.continuous_exp.comp continuous_neg).mul exm3g_cont
  have hm := (Real.hasDerivAt_exp t).mul (intervalIntegral.integral_hasDerivAt_right
    (hc.intervalIntegrable 0 t) (hc.stronglyMeasurableAtFilter _ _) hc.continuousAt)
  rw [show (Real.exp * fun τ ↦ ∫ r in (0 : ℝ)..τ, Real.exp (-r) * exm3g r) = exm3yB4 from rfl,
    show Real.exp t * (∫ r in (0 : ℝ)..t, Real.exp (-r) * exm3g r) +
      Real.exp t * (Real.exp (-t) * exm3g t) = exm3yB4 t + exm3g t by
      dsimp only [exm3yB4]; rw [← mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero,
        one_mul]] at hm
  rw [show exm3A t (exm3yB t) + exm3PeanoF t (exm3yB t) = (exm3yB4 t + exm3g t) •
      EuclideanSpace.single 4 1 + (2 * min (Real.sqrt (max (exm3yB2 t) 0)) 1) •
      EuclideanSpace.single 2 1 by
    ext j; fin_cases j <;> simp [exm3A_apply, exm3Diag, exm3PeanoF_apply, exm3yB, exm3g]]
  exact ((hm.smul_const _).add ((exm3yB2_hasDerivAt ht).smul_const _)).hasDerivWithinAt

private lemma exm3yB_ge {t : ℝ} (ht : 2 ≤ t) :
    5⁻¹ * Real.exp (-2) ≤ Real.exp (-t) * (exm3yB t) 4 := by
  rw [show (exm3yB t) 4 = exm3yB4 t by simp [exm3yB], exm3yB4, ← mul_assoc, ← Real.exp_add,
    neg_add_cancel, Real.exp_zero, one_mul, intervalIntegral.integral_of_le (by linarith)]
  have hc : Continuous (fun r : ℝ ↦ Real.exp (-r) * exm3g r) :=
    (Real.continuous_exp.comp continuous_neg).mul exm3g_cont
  have h12 : 5⁻¹ * Real.exp (-2) ≤ ∫ r in (1 : ℝ)..2, Real.exp (-r) * exm3g r := by
    rw [show (5 : ℝ)⁻¹ * Real.exp (-2) = ∫ _ in (1 : ℝ)..2, (5 : ℝ)⁻¹ * Real.exp (-2) by
      simp only [intervalIntegral.integral_const, smul_eq_mul]; norm_num]
    refine intervalIntegral.integral_mono_on (by norm_num) intervalIntegrable_const
      (hc.intervalIntegrable 1 2) fun r hr ↦ ?_
    have h1 : 1 ≤ exm3yB2 r := by simp only [exm3yB2]; split_ifs <;> nlinarith [hr.1]
    rw [show exm3g r = 5⁻¹ by
      simp [exm3g, max_eq_left (by linarith : 0 ≤ exm3yB2 r), min_eq_right h1],
      mul_comm (Real.exp (-r))]
    gcongr; linarith [hr.2]
  rw [intervalIntegral.integral_of_le (by norm_num)] at h12
  have hsub : Ioc (1 : ℝ) 2 ⊆ Ioc 0 t := fun _ hr ↦ ⟨zero_lt_one.trans hr.1, hr.2.trans ht⟩
  exact h12.trans <| setIntegral_mono_set
    ((intervalIntegrable_iff_integrableOn_Ioc_of_le (by linarith)).mp (hc.intervalIntegrable 0 t))
    (ae_of_all _ fun r ↦ mul_nonneg (Real.exp_pos _).le
      (mul_nonneg (by norm_num) (le_min (le_max_right _ _) zero_le_one)))
    hsub.eventuallySubset

private lemma exm3_forcing_cont {y : ℝ → EuclideanSpace ℝ (Fin 5)}
    (hy : IsHalfLineNonlinearSol exm3A exm3PeanoF y) :
    ContinuousOn (fun r ↦ ∑ k ∈ exmKc, exm3P k r (exm3PeanoF r (y r))) (Ici 0) := by
  simpa only [exmKc_def, Finset.sum_singleton, exm3P_def, Function.comp_def, id_eq] using
    (exmProj 2).continuous.comp_continuousOn (exm3PeanoF_cont.comp (continuousOn_id.prodMk
      fun r hr ↦ ((isHalfLineNonlinearSol_iff.mp hy) r hr).continuousWithinAt)
      fun _ hr ↦ ⟨hr, mem_univ _⟩)

private lemma exm3_integralSol_coord4_evol {y z : ℝ → EuclideanSpace ℝ (Fin 5)}
    (hy : IsHalfLineNonlinearSol exm3A exm3PeanoF y)
    (hz : IsHalfLineForcedIntegralSol exm3A
      (fun t ↦ ∑ k ∈ exmKc, exm3P k t (exm3PeanoF t (y t))) z)
    {t : ℝ} (ht : 0 ≤ t) : Real.exp (-t) * (z t) 4 = (z 0) 4 := by
  have hz_cl := isHalfLineForcedSol_iff.mp <|
    hz.isHalfLineForcedSol_of_continuousOn continuousOn_const (exm3_forcing_cont hy)
  let q : ℝ → ℝ := fun r ↦ Real.exp (-r) * (z r) 4
  have hq r (hr : r ∈ Ici (0 : ℝ)) : HasDerivWithinAt q 0 (Ici 0) r := by
    have hw : HasDerivWithinAt (fun τ ↦ (z τ) 4) ((z r) 4) (Ici 0) r := by
      simpa [exm3A_apply, exm3Diag, exmKc_def] using
        (hasDerivWithinAt_const r (Ici 0) (PiLp.proj 2 (fun _ : Fin 5 ↦ ℝ) 4)).clm_apply
          (hz_cl r hr)
    have hprod := (by simpa using (hasDerivAt_id r).neg.exp.hasDerivWithinAt :
      HasDerivWithinAt (fun τ ↦ Real.exp (-τ)) (-Real.exp (-r)) (Ici 0) r).mul hw
    rwa [show (-Real.exp (-r)) * (z r) 4 + Real.exp (-r) * (z r) 4 = 0 by ring] at hprod
  simpa [q] using (convex_Ici (0 : ℝ)).is_const_of_fderivWithin_eq_zero
    (fun r hr ↦ (hq r hr).differentiableWithinAt)
    (fun r hr ↦ by
      rw [(hq r hr).hasFDerivWithinAt.fderivWithin (uniqueDiffOn_Ici 0 r hr)]; ext; simp)
    ht le_rfl

/-- Center non-uniqueness witness for Example 3.1: `exm3PeanoF` satisfies every explicit
hypothesis of Example 3.1, yet admits no boundedly deviating `\bar H`. -/
theorem exm3_witness_center_nonunique :
    ContinuousOn exm3A (Ici 0) ∧
    ContinuousOn (fun p : ℝ × EuclideanSpace ℝ (Fin 5) ↦ exm3PeanoF p.1 p.2) (Ici 0 ×ˢ univ) ∧
    IsContinuousMultiscale exmKs exmKu exmKc exm3P ∧
    HasContinuousStandingAssumptions exm3A exmKs exmKu exm3P exm3Lam exm3Mu exm3Nu ∧
    (∀ k ∈ exmKs ∪ exmKu, ∀ t, 0 ≤ t → ∀ x, ‖exm3P k t (exm3PeanoF t x)‖ ≤ exm3Nu k t) ∧
    (∀ k ∈ exmKs ∪ exmKu, ∀ t, 0 ≤ t → ∀ x y,
      ‖exm3P k t (exm3PeanoF t x) - exm3P k t (exm3PeanoF t y)‖ ≤ exm3Mu k t * ‖x - y‖) ∧
    ((∑ k ∈ exmKs, exm3Lam k) + (∑ k ∈ exmKu, exm3Lam k) < 1) ∧
    (¬ ∃ barH : ℝ → EuclideanSpace ℝ (Fin 5) → EuclideanSpace ℝ (Fin 5),
      (∃ C, ∀ t, 0 ≤ t → ∀ x, ‖barH t x - x‖ ≤ C) ∧
      (∀ y, IsHalfLineNonlinearSol exm3A exm3PeanoF y → IsHalfLineForcedIntegralSol exm3A
        (fun t ↦ ∑ k ∈ exmKc, exm3P k t (exm3PeanoF t (y t))) (fun t ↦ barH t (y t)))) ∧
    (¬ ∃ barH : ℝ → EuclideanSpace ℝ (Fin 5) → EuclideanSpace ℝ (Fin 5),
      (∃ C, ∀ t, 0 ≤ t → ∀ x, ‖barH t x - x‖ ≤ C) ∧
      (∀ y, IsHalfLineNonlinearSol exm3A exm3PeanoF y → IsHalfLineForcedSol exm3A
        (fun t ↦ ∑ k ∈ exmKc, exm3P k t (exm3PeanoF t (y t))) (fun t ↦ barH t (y t)))) := by
  have hbound k (hk : k ∈ exmKs ∪ exmKu) t (_ : 0 ≤ t) x :
      ‖exm3P k t (exm3PeanoF t x)‖ ≤ exm3Nu k t := by
    have hk2 := mem_exmKs_union_exmKu hk
    have hnn : 0 ≤ min (max (x 2) 0) 1 := le_min (le_max_right _ _) zero_le_one
    have hle : min (max (x 2) 0) 1 ≤ 1 := min_le_right _ _
    rw [exm3P_apply, PiLp.norm_single, Real.norm_eq_abs, exm3Nu_apply]
    by_cases hk4 : k = 4
    · subst hk4; simp [exm3PeanoF_apply, abs_of_nonneg hnn]; linarith
    · simp only [exm3PeanoF_apply, Fin.isValue, PiLp.add_apply, PiLp.smul_apply, PiLp.single_apply,
        smul_eq_mul, mul_zero, hk4, hk2, ↓reduceIte, add_zero, abs_zero]
      split_ifs <;> positivity
  have hlip k (hk : k ∈ exmKs ∪ exmKu) t (_ : 0 ≤ t) x y :
      ‖exm3P k t (exm3PeanoF t x) - exm3P k t (exm3PeanoF t y)‖ ≤ exm3Mu k t * ‖x - y‖ := by
    have hk2 := mem_exmKs_union_exmKu hk
    rw [exm3P_def, ← map_sub, exmProj_apply, PiLp.norm_single, Real.norm_eq_abs, PiLp.sub_apply,
      exm3Mu_apply]
    by_cases hk4 : k = 4
    · subst hk4; simp only [exm3PeanoF_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
        PiLp.single_apply, Fin.isValue, ↓reduceIte, Fin.reduceEq, mul_one, mul_zero, add_zero,
        or_true, ← mul_sub, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 5⁻¹)]
      exact mul_le_mul_of_nonneg_left ((abs_clip01_sub (x 2) (y 2)).trans
        (by simpa [Real.norm_eq_abs, PiLp.sub_apply] using PiLp.norm_apply_le (x - y) 2))
        (by norm_num)
    · simp only [exm3PeanoF_apply, Fin.isValue, PiLp.add_apply, PiLp.smul_apply, PiLp.single_apply,
        smul_eq_mul, mul_zero, ite_mul, hk4, hk2, ↓reduceIte, add_zero, sub_self, abs_zero]
      split_ifs <;> positivity
  have hno_int : ¬ ∃ barH : ℝ → EuclideanSpace ℝ (Fin 5) → EuclideanSpace ℝ (Fin 5),
      (∃ C, ∀ t, 0 ≤ t → ∀ x, ‖barH t x - x‖ ≤ C) ∧
      (∀ y, IsHalfLineNonlinearSol exm3A exm3PeanoF y → IsHalfLineForcedIntegralSol exm3A
        (fun t ↦ ∑ k ∈ exmKc, exm3P k t (exm3PeanoF t (y t))) (fun t ↦ barH t (y t))) := by
    rintro ⟨barH, ⟨C, hC⟩, hsol⟩
    have hyA : IsHalfLineNonlinearSol exm3A exm3PeanoF (fun _ ↦ 0) := by
      rw [isHalfLineNonlinearSol_iff]; intro t _
      rw [map_zero (exm3A t), show exm3PeanoF t 0 = 0 by
        ext j; fin_cases j <;> simp [exm3PeanoF_apply], add_zero]
      exact hasDerivWithinAt_const t (Ici (0 : ℝ)) 0
    have hest y (hy : IsHalfLineNonlinearSol exm3A exm3PeanoF y) t (ht : 0 ≤ t) :
        |(barH 0 (y 0)) 4 - Real.exp (-t) * (y t) 4| ≤ C * Real.exp (-t) := by
      rw [show (barH 0 (y 0)) 4 - Real.exp (-t) * (y t) 4 =
        Real.exp (-t) * (barH t (y t) - y t) 4 by
          rw [← exm3_integralSol_coord4_evol hy (hsol y hy) ht, PiLp.sub_apply]; ring,
        abs_mul, abs_of_nonneg (Real.exp_pos _).le]
      exact (mul_le_mul_of_nonneg_left (by simpa [Real.norm_eq_abs] using
        (PiLp.norm_apply_le (barH t (y t) - y t) 4).trans (hC t ht (y t)))
        (Real.exp_pos _).le).trans_eq (mul_comm _ _)
    have htend : Tendsto (fun t : ℝ ↦ (2 * C) * Real.exp (-t)) atTop (nhds 0) := by
      simpa using tendsto_const_nhds.mul Real.tendsto_exp_neg_atTop_nhds_zero
    have hle : 5⁻¹ * Real.exp (-2) ≤ 0 := le_of_tendsto_of_tendsto tendsto_const_nhds htend
      (Eventually.mono (eventually_ge_atTop (2 : ℝ)) fun t ht ↦ by
        have h0 := hest (fun _ ↦ 0) hyA t (by linarith)
        have h1 := hest exm3yB exm3yB_sol t (by linarith)
        simp only [PiLp.zero_apply, mul_zero, sub_zero] at h0
        simp only [show exm3yB 0 = 0 by simp [exm3yB, exm3yB4, exm3yB2]] at h1
        have htri := (abs_sub _ _).trans (add_le_add h0 h1)
        rw [sub_sub_cancel, abs_of_nonneg (le_trans (by positivity) (exm3yB_ge ht))] at htri
        linarith [exm3yB_ge ht])
    linarith [mul_pos (by norm_num : (0 : ℝ) < 5⁻¹) (Real.exp_pos (-2))]
  refine ⟨continuousOn_const, exm3PeanoF_cont, exm3_isContinuousMultiscale,
    exm3_hasContinuousStandingAssumptions, hbound, hlip,
    by simp [exmKs_def, exmKu_def, exm3Lam_apply]; norm_num, hno_int,
    fun ⟨barH, hbd, hsol⟩ ↦ hno_int ⟨barH, hbd, fun y hy ↦ ((hsol y hy).isHalfLineForcedMildSol
      continuousOn_const fun t ht ↦ ((exm3_forcing_cont hy).mono fun r hr ↦
        (uIcc_of_le ht ▸ hr).1).intervalIntegrable).isHalfLineForcedIntegralSol
      continuousOn_const⟩⟩

/-- Explicit globally Lipschitz, non-zero center-coupled nonlinearity for Example 3.1. -/
noncomputable def exm3WitF (t : ℝ) (x : EuclideanSpace ℝ (Fin 5)) : EuclideanSpace ℝ (Fin 5) :=
  WithLp.toLp 2 fun j : Fin 5 ↦
    if j = 0 ∨ j = 2 ∨ j = 4 then 5⁻¹ * Real.sin (x 2) else 5⁻¹ * Real.exp (-t) * Real.sin (x 2)
/-- Coordinate evaluation of `exm3WitF`. -/
@[simp, grind =] lemma exm3WitF_apply (t : ℝ) (x : EuclideanSpace ℝ (Fin 5)) (j : Fin 5) :
    exm3WitF t x j = if j = 0 ∨ j = 2 ∨ j = 4 then 5⁻¹ * Real.sin (x 2)
      else 5⁻¹ * Real.exp (-t) * Real.sin (x 2) := by rfl

/-- Non-trivial globally Lipschitz witness with non-zero center component for Example 3.1. -/
theorem exm3_witness_nonlinear :
    ContinuousOn (fun p : ℝ × EuclideanSpace ℝ (Fin 5) ↦ exm3WitF p.1 p.2) (Ici 0 ×ˢ univ) ∧
    ¬ (∀ x y : EuclideanSpace ℝ (Fin 5), exm3WitF 0 (x + y) = exm3WitF 0 x + exm3WitF 0 y) ∧
    (∃ t x, (exm3P 2 t (exm3WitF t x)) ≠ 0) ∧
    (∃ U : ℝ → ℝ → EuclideanSpace ℝ (Fin 5) → EuclideanSpace ℝ (Fin 5),
      ∃ H barH : ℝ → EuclideanSpace ℝ (Fin 5) → EuclideanSpace ℝ (Fin 5),
        IsHalfLineNonlinearEvol exm3A exm3WitF U ∧
        ContinuousOn (fun p : ℝ × EuclideanSpace ℝ (Fin 5) ↦ H p.1 p.2) (Ici 0 ×ˢ univ) ∧
        ContinuousOn (fun p : ℝ × EuclideanSpace ℝ (Fin 5) ↦ barH p.1 p.2) (Ici 0 ×ˢ univ) ∧
        (∃ C, ∀ t, 0 ≤ t → ∀ x, ‖H t x - x‖ ≤ C) ∧ (∃ C, ∀ t, 0 ≤ t → ∀ x, ‖barH t x - x‖ ≤ C) ∧
        (∀ x, IsHalfLineLinearSol exm3A x →
          IsHalfLineForcedSol exm3A (fun t ↦ (∑ k ∈ exmKs, exm3P k t (exm3WitF t (H t (x t)))) +
            (∑ k ∈ exmKu, exm3P k t (exm3WitF t (H t (x t))))) (fun t ↦ H t (x t))) ∧
        (∀ y, IsHalfLineNonlinearSol exm3A exm3WitF y →
          IsHalfLineForcedSol exm3A (fun t ↦ ∑ k ∈ exmKc, exm3P k t (exm3WitF t (y t)))
            (fun t ↦ barH t (y t))) ∧
        (∃ t x, 0 ≤ t ∧ H t x ≠ x) ∧ (∃ t x, 0 ≤ t ∧ barH t x ≠ x)) := by
  have hf_cont : ContinuousOn (fun p : ℝ × EuclideanSpace ℝ (Fin 5) ↦ exm3WitF p.1 p.2)
      (Ici 0 ×ˢ univ) := ((PiLp.continuous_toLp 2 _).comp (continuous_pi fun j ↦ by
        dsimp only; split_ifs <;> fun_prop)).continuousOn
  have hlip_all t (ht : 0 ≤ t) (x y : EuclideanSpace ℝ (Fin 5)) :
      ‖exm3WitF t x - exm3WitF t y‖ ≤ 1 * ‖x - y‖ := by
    have hsin := abs_sin2_sub_le x y
    have hexp : Real.exp (-t) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
    rw [EuclideanSpace.norm_eq, one_mul]
    refine (Real.sqrt_le_sqrt ((Finset.sum_le_sum (g := fun _ ↦ (5⁻¹ * ‖x - y‖) ^ 2)
      fun j _ ↦ ?_).trans (by simp; nlinarith [sq_nonneg ‖x - y‖]))).trans_eq
      (Real.sqrt_sq (norm_nonneg _))
    rw [PiLp.sub_apply, Real.norm_eq_abs, exm3WitF_apply, exm3WitF_apply]
    refine pow_le_pow_left₀ (abs_nonneg _) ?_ 2
    split_ifs <;> rw [← mul_sub, abs_mul, abs_of_nonneg (by positivity)]
    · gcongr
    · rw [mul_assoc]; exact mul_le_mul_of_nonneg_left
        ((mul_le_mul hexp hsin (abs_nonneg _) zero_le_one).trans_eq (one_mul _)) (by norm_num)
  obtain ⟨U, hU, _⟩ := exists_isHalfLineNonlinearEvol_of_intervalIntegrable_lip
    continuousOn_const hf_cont (fun _ _ ↦ zero_le_one) (fun _ _ ↦ intervalIntegrable_const)
    hlip_all
  have hf_bd k (hk : k ∈ exmKs ∪ exmKu) t (_ : 0 ≤ t) x :
      ‖exm3P k t (exm3WitF t x)‖ ≤ exm3Nu k t := by
    have hk2 := mem_exmKs_union_exmKu hk; have hsin := Real.abs_sin_le_one (x 2)
    rw [exm3P_apply, PiLp.norm_single, Real.norm_eq_abs, exm3WitF_apply, exm3Nu_apply]
    by_cases hk04 : k = 0 ∨ k = 4 <;>
      [simp only [hk04, show k = 0 ∨ k = 2 ∨ k = 4 by tauto, ↓reduceIte, abs_mul,
        abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 5⁻¹)];
       simp only [hk04, show ¬ (k = 0 ∨ k = 2 ∨ k = 4) by tauto, ↓reduceIte, abs_mul,
        abs_of_nonneg (by positivity : 0 ≤ (5 : ℝ)⁻¹ * Real.exp (-t))]] <;>
      nlinarith [Real.exp_pos (-t)]
  have hf_lip k (hk : k ∈ exmKs ∪ exmKu) t (_ : 0 ≤ t) x y :
      ‖exm3P k t (exm3WitF t x) - exm3P k t (exm3WitF t y)‖ ≤ exm3Mu k t * ‖x - y‖ := by
    have hk2 := mem_exmKs_union_exmKu hk; have hsin := abs_sin2_sub_le x y
    rw [exm3P_def, ← map_sub, exmProj_apply, PiLp.norm_single, Real.norm_eq_abs, PiLp.sub_apply,
      exm3WitF_apply, exm3WitF_apply, exm3Mu_apply]
    by_cases hk04 : k = 0 ∨ k = 4 <;>
      [simp only [hk04, show k = 0 ∨ k = 2 ∨ k = 4 by tauto, ↓reduceIte, ← mul_sub, abs_mul,
        abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 5⁻¹)];
       simp only [hk04, show ¬ (k = 0 ∨ k = 2 ∨ k = 4) by tauto, ↓reduceIte, ← mul_sub, abs_mul,
        abs_of_nonneg (by positivity : 0 ≤ (5 : ℝ)⁻¹ * Real.exp (-t))]] <;> gcongr
  obtain ⟨H, barH, hHc, hHb, hHcl, _, hbarHc, hbarHb, _, hbarHcl⟩ :=
    exm3_quasi_conjugacy hf_cont hf_bd hf_lip hU
  let q := EuclideanSpace.single (2 : Fin 5) (Real.pi / 2)
  have hql : IsHalfLineLinearSol exm3A (fun _ ↦ q) := by
    rw [isHalfLineLinearSol_iff]; intro t _
    rw [show exm3A t q = 0 by ext j; fin_cases j <;> simp [exm3A_apply, exm3Diag, q]]
    exact hasDerivWithinAt_const t (Ici (0 : ℝ)) q
  exact ⟨hf_cont, exm_sin_nonlin (exm3WitF 0) (c := 5⁻¹) (by norm_num) (fun _ ↦ by simp),
    ⟨0, q, fun h0 ↦ by
      have := congrArg (fun v : EuclideanSpace ℝ (Fin 5) ↦ v 2) h0; simp [q] at this⟩,
    U, H, barH, hU, hHc, hbarHc, hHb, hbarHb, hHcl, hbarHcl,
    cont_H_nontriv H q _ (fun hid ↦ by
      have hd := (isHalfLineForcedSol_iff.mp (hHcl (fun _ ↦ q) hql)) 0 le_rfl
      rwa [hid 0 q le_rfl, ← add_assoc] at hd) (fun h0 ↦ by
      have := congrArg (fun v : EuclideanSpace ℝ (Fin 5) ↦ v 0) h0
      simp [exmKs_def, exmKu_def, exm3A_apply, exm3Diag, q] at this),
    cont_barH_nontriv barH hU q (fun z u ↦ exm3A 0 z + ∑ k ∈ exmKc, exm3P k 0 (exm3WitF 0 u))
      (fun y hy ↦ (isHalfLineForcedSol_iff.mp (hbarHcl y hy)) 0 le_rfl) (fun h0 ↦ by
        have := congrArg (fun v : EuclideanSpace ℝ (Fin 5) ↦ v 0) h0
        simp [exmKc_def, exm3A_apply, exm3Diag, q] at this)⟩

end Example3

/-! ### Part 3: Infinite-Dimensional Banach/Hilbert Non-Vacuity (`lp (fun _ : ℕ ↦ ℝ) 2`) -/

section Ell2Witness

private lemma lp_ext {f g : lp (fun _ : ℕ ↦ ℝ) 2} (h : ∀ m, f m = g m) : f = g :=
  lp.ext (funext h)

/-- Stable index set `K^s = {0}` on `lp (fun _ : ℕ ↦ ℝ) 2`. -/
def ell2Ks : Finset (Fin 3) := {0}
/-- Unfolding identity for `ell2Ks`. -/
lemma ell2Ks_def : ell2Ks = {0} := by rfl
/-- Center index set `K^c = {1}` on `lp (fun _ : ℕ ↦ ℝ) 2`. -/
def ell2Kc : Finset (Fin 3) := {1}
/-- Unfolding identity for `ell2Kc`. -/
lemma ell2Kc_def : ell2Kc = {1} := by rfl
/-- Unstable index set `K^u = {2}` on `lp (fun _ : ℕ ↦ ℝ) 2`. -/
def ell2Ku : Finset (Fin 3) := {2}
/-- Unfolding identity for `ell2Ku`. -/
lemma ell2Ku_def : ell2Ku = {2} := by rfl

/-- Orthogonal projection onto coordinates `m % 3 = k.val` in `lp (fun _ : ℕ ↦ ℝ) 2`. -/
noncomputable def ell2Proj (k : Fin 3) : lp (fun _ : ℕ ↦ ℝ) 2 →L[ℝ] lp (fun _ : ℕ ↦ ℝ) 2 :=
  LinearMap.mkContinuous
    { toFun := fun x ↦ ⟨fun m : ℕ ↦ if m % 3 = k.val then x m else 0,
        Memℓp.mono x.2.norm fun m ↦ by split_ifs <;> simp⟩
      map_add' := fun x y ↦ lp_ext fun m ↦ by
        change (if m % 3 = k.val then x m + y m else 0) =
          (if m % 3 = k.val then x m else 0) + (if m % 3 = k.val then y m else 0)
        split_ifs <;> ring
      map_smul' := fun c x ↦ lp_ext fun m ↦ by
        change (if m % 3 = k.val then c * x m else 0) = c * (if m % 3 = k.val then x m else 0)
        split_ifs <;> ring }
    1 (fun x ↦ by
      rw [one_mul]; exact lp.norm_mono (by norm_num) fun m ↦ by
        change ‖if m % 3 = k.val then x m else 0‖ ≤ ‖x m‖; split_ifs <;> simp)

/-- Pointwise coordinate evaluation of `ell2Proj`. -/
@[simp, grind =] lemma ell2Proj_apply (k : Fin 3) (x : lp (fun _ : ℕ ↦ ℝ) 2) (m : ℕ) :
    ell2Proj k x m = if m % 3 = k.val then x m else 0 := by rfl

private lemma ell2Proj_comp_ne {k l : Fin 3} (hkl : k ≠ l) : (ell2Proj k).comp (ell2Proj l) = 0 :=
  ContinuousLinearMap.ext fun x ↦ lp_ext fun m ↦ by
    simp only [ContinuousLinearMap.comp_apply, ell2Proj_apply, zero_apply,
      lp.coeFn_zero, Pi.zero_apply]
    split_ifs with h1 h2
    · exact absurd (Fin.ext (h1.symm.trans h2)) hkl
    all_goals rfl

private lemma ell2Proj_sum_eq_id :
    ell2Proj 0 + ell2Proj 1 + ell2Proj 2 = ContinuousLinearMap.id ℝ (lp (fun _ : ℕ ↦ ℝ) 2) :=
  ContinuousLinearMap.ext fun x ↦ lp_ext fun m ↦ by
    simp only [add_apply, lp.coeFn_add, Pi.add_apply, ell2Proj_apply,
      Fin.val_zero, Fin.val_one, Fin.val_two, ContinuousLinearMap.id_apply]
    have hm : m % 3 < 3 := Nat.mod_lt m (by norm_num); interval_cases m % 3 <;> simp

private lemma ell2Proj_single (k : Fin 3) (j : ℕ) :
    ell2Proj k (lp.single 2 (3 * j + k.val) (1 : ℝ)) = lp.single 2 (3 * j + k.val) (1 : ℝ) :=
  lp_ext fun m ↦ by
    rw [ell2Proj_apply, lp.coeFn_single]; by_cases hm : m = 3 * j + k.val
    · subst hm; simp [Nat.add_mod, Nat.mod_eq_of_lt k.isLt]
    · simp [Pi.single_eq_of_ne hm]

private lemma norm_ell2Proj_eq_one (k : Fin 3) : ‖ell2Proj k‖ = 1 := by
  refine le_antisymm (LinearMap.mkContinuous_norm_le _ zero_le_one _) ?_
  have hs := ell2Proj_single k 0; simp only [Nat.mul_zero, zero_add] at hs
  have hle := (ell2Proj k).le_opNorm (lp.single 2 k.val (1 : ℝ))
  rwa [hs, lp.norm_single (by norm_num : (0 : ℝ≥0∞) < 2), norm_one, mul_one] at hle

/-- Every subspace `LinearMap.range (ell2Proj k)` (`k : Fin 3`) in `lp (fun _ : ℕ ↦ ℝ) 2` is
infinite-dimensional. -/
theorem not_finiteDimensional_range_ell2Proj (k : Fin 3) :
    ¬ FiniteDimensional ℝ
      (LinearMap.range (ell2Proj k : lp (fun _ : ℕ ↦ ℝ) 2 →ₗ[ℝ] lp (fun _ : ℕ ↦ ℝ) 2)) := by
  intro hfin
  let v : ℕ → LinearMap.range
      (ell2Proj k : lp (fun _ : ℕ ↦ ℝ) 2 →ₗ[ℝ] lp (fun _ : ℕ ↦ ℝ) 2) :=
    fun j ↦ ⟨lp.single 2 (3 * j + k.val) 1, ⟨_, ell2Proj_single k j⟩⟩
  have hli : LinearIndependent ℝ v := by
    rw [linearIndependent_iff']; intro s c hc j hj
    have hc1 := congrArg (fun z : LinearMap.range _ ↦
      (z : lp (fun _ : ℕ ↦ ℝ) 2) (3 * j + k.val)) hc
    simp only [v, Submodule.coe_sum, SetLike.val_smul, lp.coeFn_sum, Finset.sum_apply,
      lp.coeFn_smul, Pi.smul_apply, smul_eq_mul, lp.single_apply, ZeroMemClass.coe_zero] at hc1
    rwa [Finset.sum_eq_single j (fun i _ hij ↦ by
      simp [Pi.single_eq_of_ne (by omega : 3 * j + k.val ≠ 3 * i + k.val)])
      (fun hj' ↦ absurd hj hj'), Pi.single_eq_same, mul_one] at hc1
  exact @not_finite ℕ _ hli.finite

private noncomputable def ell2DiagCLM (w : ℕ → ℝ) (C : ℝ) (hC : 0 ≤ C) (hw : ∀ m, |w m| ≤ C) :
    lp (fun _ : ℕ ↦ ℝ) 2 →L[ℝ] lp (fun _ : ℕ ↦ ℝ) 2 :=
  have hb (x : lp (fun _ : ℕ ↦ ℝ) 2) (m : ℕ) : ‖w m * x m‖ ≤ ‖(C • x) m‖ := by
    simpa [Real.norm_eq_abs, abs_mul, abs_of_nonneg hC] using
      mul_le_mul_of_nonneg_right (hw m) (abs_nonneg (x m))
  LinearMap.mkContinuous
    { toFun := fun x ↦ ⟨fun m ↦ w m * x m, Memℓp.mono (C • x).2.norm (hb x)⟩
      map_add' := fun x y ↦ lp_ext fun _ ↦ mul_add _ _ _
      map_smul' := fun c x ↦ lp_ext fun _ ↦ mul_left_comm _ _ _ }
    C (fun x ↦ (lp.norm_mono (by norm_num) (hb x)).trans_eq (by simp [norm_smul, hC]))

private lemma ell2DiagCLM_comp_proj (w : ℕ → ℝ) (C : ℝ) (hC : 0 ≤ C) (hw : ∀ m, |w m| ≤ C)
    (k : Fin 3) (r : ℝ) (hr : ∀ m, m % 3 = k.val → w m = r) :
    (ell2DiagCLM w C hC hw).comp (ell2Proj k) = r • ell2Proj k :=
  ContinuousLinearMap.ext fun x ↦ lp_ext fun m ↦ by
    change w m * ell2Proj k x m = r * ell2Proj k x m
    by_cases hm : m % 3 = k.val
    · rw [ell2Proj_apply, ite_eq_left_iff.mpr fun h ↦ absurd hm h, hr m hm]
    · rw [ell2Proj_apply, ite_eq_right_iff.mpr fun h ↦ absurd h hm, mul_zero, mul_zero]

private noncomputable def ell2SinF (c : ℝ) (x : lp (fun _ : ℕ ↦ ℝ) 2) : lp (fun _ : ℕ ↦ ℝ) 2 :=
  (c * Real.sin (x 1)) • lp.single 2 0 1 + (c * Real.sin (x 1)) • lp.single 2 2 1

private lemma ell2SinF_cont (c : ℝ) : Continuous (ell2SinF c) :=
  have hc : Continuous (fun x : lp (fun _ : ℕ ↦ ℝ) 2 ↦ c * Real.sin (x 1)) :=
    continuous_const.mul (Real.continuous_sin.comp
      ((continuous_apply 1).comp lp.uniformContinuous_coe.continuous))
  (hc.smul continuous_const).add (hc.smul continuous_const)

private lemma ell2SinF_nonlin {c : ℝ} (hc : c ≠ 0) :
    ¬ (∀ x y : lp (fun _ : ℕ ↦ ℝ) 2, ell2SinF c (x + y) = ell2SinF c x + ell2SinF c y) :=
  fun hadd ↦ by
    let q : lp (fun _ : ℕ ↦ ℝ) 2 := lp.single 2 1 (Real.pi / 2)
    have h0 := congrArg (fun z : lp (fun _ : ℕ ↦ ℝ) 2 ↦ z 0) (hadd q q)
    simp only [ell2SinF, lp.coeFn_add, Pi.add_apply, lp.coeFn_smul, Pi.smul_apply,
      smul_eq_mul, lp.single_apply, q] at h0
    norm_num [add_halves, Real.sin_pi, Real.sin_pi_div_two] at h0; exact hc (by linarith)

private lemma ell2Proj_single_fin3 (a b : Fin 3) :
    ell2Proj a (lp.single 2 b.val (1 : ℝ)) = if a = b then lp.single 2 a.val 1 else 0 := by
  by_cases h : a = b
  · subst h; simpa using ell2Proj_single a 0
  · have h1 : lp.single 2 b.val (1 : ℝ) = ell2Proj b (lp.single 2 b.val 1) := by
      simpa using (ell2Proj_single b 0).symm
    rw [ite_eq_right_iff.mpr fun h' ↦ absurd h' h, h1, ← ContinuousLinearMap.comp_apply,
      ell2Proj_comp_ne h, zero_apply]

private lemma ell2SinF_proj (c : ℝ) (k : Fin 3) (x : lp (fun _ : ℕ ↦ ℝ) 2) :
    ell2Proj k (ell2SinF c x) =
      if k = 1 then 0 else (c * Real.sin (x 1)) • lp.single 2 k.val 1 := by
  have h0 : ell2Proj k (lp.single 2 0 (1 : ℝ)) = if k = 0 then lp.single 2 k.val 1 else 0 :=
    ell2Proj_single_fin3 k 0
  have h2 : ell2Proj k (lp.single 2 2 (1 : ℝ)) = if k = 2 then lp.single 2 k.val 1 else 0 :=
    ell2Proj_single_fin3 k 2
  rw [ell2SinF, map_add, map_smul, map_smul, h0, h2]
  rcases (by omega : k = 0 ∨ k = 1 ∨ k = 2) with rfl | rfl | rfl <;> simp

private lemma ell2SinF_one (c : ℝ) (x : lp (fun _ : ℕ ↦ ℝ) 2) : ell2SinF c x 1 = 0 := by
  simpa [ell2Proj_apply] using congrArg (fun z : lp (fun _ : ℕ ↦ ℝ) 2 ↦ z 1) (ell2SinF_proj c 1 x)

private lemma ell2SinF_congr (c : ℝ) {x y : lp (fun _ : ℕ ↦ ℝ) 2} (h : x 1 = y 1) :
    ell2SinF c x = ell2SinF c y := by simp only [ell2SinF, h]

private lemma ell2SinF_bound {c : ℝ} (hc0 : 0 ≤ c) (hc1 : c ≤ 1) (k : Fin 3)
    (hk : k ∈ ell2Ks ∨ k ∈ ell2Ku) (x : lp (fun _ : ℕ ↦ ℝ) 2) :
    ‖ell2Proj k (ell2SinF c x)‖ ≤ 1 := by
  have hk1 : k ≠ 1 := by rcases hk with h | h <;> [rw [ell2Ks_def] at h; rw [ell2Ku_def] at h] <;>
    exact Finset.mem_singleton.mp h ▸ by decide
  rw [ell2SinF_proj, ite_eq_right_iff.mpr fun h ↦ absurd h hk1, norm_smul, Real.norm_eq_abs,
    lp.norm_single (by norm_num : (0 : ℝ≥0∞) < 2), norm_one, mul_one, abs_mul, abs_of_nonneg hc0]
  nlinarith [Real.abs_sin_le_one (x 1)]

private lemma ell2SinF_lip {c : ℝ} (hc0 : 0 ≤ c) (k : Fin 3) (hk : k ∈ ell2Ks ∨ k ∈ ell2Ku)
    (x y : lp (fun _ : ℕ ↦ ℝ) 2) :
    ‖ell2Proj k (ell2SinF c x) - ell2Proj k (ell2SinF c y)‖ ≤ c * ‖x - y‖ := by
  have hk1 : k ≠ 1 := by rcases hk with h | h <;> [rw [ell2Ks_def] at h; rw [ell2Ku_def] at h] <;>
    exact Finset.mem_singleton.mp h ▸ by decide
  have hsin : |Real.sin (x 1) - Real.sin (y 1)| ≤ ‖x - y‖ :=
    (Real.abs_sin_sub_sin_le (x 1) (y 1)).trans
      (by simpa [Real.norm_eq_abs] using lp.norm_apply_le_norm (by norm_num) (x - y) 1)
  simp only [ell2SinF_proj, ite_eq_right_iff.mpr fun h ↦ absurd h hk1]
  rw [← sub_smul, norm_smul, Real.norm_eq_abs, lp.norm_single (by norm_num : (0 : ℝ≥0∞) < 2),
    norm_one, mul_one, ← mul_sub, abs_mul, abs_of_nonneg hc0]
  gcongr

/-- Block-diagonal linear automorphism on `lp (fun _ : ℕ ↦ ℝ) 2` with eigenvalues
`(2⁻¹, 1, 2)`. -/
noncomputable def ell2DiscA (_ : ℕ) : lp (fun _ : ℕ ↦ ℝ) 2 ≃L[ℝ] lp (fun _ : ℕ ↦ ℝ) 2 where
  toFun := ell2DiagCLM (fun m ↦ if m % 3 = 0 then 2⁻¹ else if m % 3 = 2 then 2 else 1) 2
    (by norm_num) (fun _ ↦ by split_ifs <;> norm_num)
  invFun := ell2DiagCLM (fun m ↦ if m % 3 = 0 then 2 else if m % 3 = 2 then 2⁻¹ else 1) 2
    (by norm_num) (fun _ ↦ by split_ifs <;> norm_num)
  map_add' := fun x y ↦ map_add _ x y
  map_smul' := fun c x ↦ map_smul _ c x
  left_inv x := lp_ext fun m ↦ by change _ * (_ * x m) = x m; dsimp only; split_ifs <;> ring
  right_inv x := lp_ext fun m ↦ by change _ * (_ * x m) = x m; dsimp only; split_ifs <;> ring
  continuous_toFun :=
    (ell2DiagCLM _ 2 (by norm_num) (fun _ ↦ by split_ifs <;> norm_num)).continuous
  continuous_invFun :=
    (ell2DiagCLM _ 2 (by norm_num) (fun _ ↦ by split_ifs <;> norm_num)).continuous

/-- Coordinate evaluation of `ell2DiscA`. -/
@[simp, grind =] lemma ell2DiscA_apply (n : ℕ) (x : lp (fun _ : ℕ ↦ ℝ) 2) (m : ℕ) :
    ell2DiscA n x m = (if m % 3 = 0 then 2⁻¹ else if m % 3 = 2 then 2 else 1) * x m := by rfl

private lemma ell2DiscA_symm_apply (y : lp (fun _ : ℕ ↦ ℝ) 2) (m : ℕ) :
    (ell2DiscA 0).symm y m =
      (if m % 3 = 0 then 2 else if m % 3 = 2 then 2⁻¹ else 1) * y m := by rfl

/-- Nonlinear `sin`-based perturbation for the infinite-dimensional discrete witness. -/
noncomputable def ell2DiscF (_ : ℕ) (x : lp (fun _ : ℕ ↦ ℝ) 2) : lp (fun _ : ℕ ↦ ℝ) 2 :=
  ell2SinF 8⁻¹ x
/-- Pointwise evaluation of `ell2DiscF`. -/
@[simp, grind =] lemma ell2DiscF_apply (n : ℕ) (x : lp (fun _ : ℕ ↦ ℝ) 2) :
    ell2DiscF n x =
      (8⁻¹ * Real.sin (x 1)) • lp.single 2 0 1 + (8⁻¹ * Real.sin (x 1)) • lp.single 2 2 1 := by
  rfl

/-- Infinite-dimensional discrete multiscale linearization witness on `lp (fun _ : ℕ ↦ ℝ) 2`. -/
theorem ell2_discrete_multiscale_witness :
    (∀ k : Fin 3, ¬ FiniteDimensional ℝ
      (LinearMap.range (ell2Proj k : lp (fun _ : ℕ ↦ ℝ) 2 →ₗ[ℝ] lp (fun _ : ℕ ↦ ℝ) 2))) ∧
    ¬ (∀ x y : lp (fun _ : ℕ ↦ ℝ) 2, ell2DiscF 0 (x + y) = ell2DiscF 0 x + ell2DiscF 0 y) ∧
    (∀ n, IsHomeomorph (fun x ↦ ell2DiscA n x + ell2DiscF n x)) ∧
    ∃ H barH : ℕ → lp (fun _ : ℕ ↦ ℝ) 2 → lp (fun _ : ℕ ↦ ℝ) 2,
      (∀ n, Continuous (H n)) ∧ (∀ n, Continuous (barH n)) ∧
      (∃ C, ∀ n x, ‖H n x - x‖ ≤ C) ∧ (∃ C, ∀ n x, ‖barH n x - x‖ ≤ C) ∧
      (∀ n, IsHomeomorph (H n)) ∧ (∀ n, IsHomeomorph (barH n)) ∧
      (∀ n x, H n (barH n x) = x) ∧ (∀ n x, barH n (H n x) = x) ∧
      (∀ n x, H (n + 1) (ell2DiscA n x) = ell2DiscA n (H n x) + ell2DiscF n (H n x)) ∧
      (∀ n x, barH (n + 1) (ell2DiscA n x + ell2DiscF n x) = ell2DiscA n (barH n x)) ∧
      (∃ n x, H n x ≠ x) ∧ (∃ n x, barH n x ≠ x) := by
  have hmulti : IsDiscreteMultiscale ell2Ks ell2Ku ell2Kc (fun k _ ↦ ell2Proj k) := by
    rw [isDiscreteMultiscale_iff]; refine ⟨by decide, by decide, by decide, fun _ ↦ ?_,
      fun _ _ _ _ _ hkl ↦ ell2Proj_comp_ne hkl⟩
    simp only [ell2Ks_def, ell2Ku_def, ell2Kc_def, Finset.sum_singleton]
    rw [add_right_comm]; exact ell2Proj_sum_eq_id
  have hstand : HasDiscreteStandingAssumptions ell2DiscA ell2Ks ell2Ku (fun k _ ↦ ell2Proj k)
      (fun _ ↦ 4⁻¹) (fun _ _ ↦ 8⁻¹) (fun _ _ ↦ 1) := by
    rw [hasDiscreteStandingAssumptions_iff]
    refine ⟨fun _ _ ↦ ⟨by norm_num, fun _ ↦ by norm_num, fun _ ↦ zero_lt_one⟩, ?_, ?_⟩
    · intro k hk; rw [ell2Ks_def, Finset.mem_singleton] at hk; subst hk
      exact discrete_Ks_assump ell2DiscA (ell2Proj 0) 2⁻¹ 8⁻¹ 4⁻¹ 2 (fun _ ↦ 1) (fun _ ↦ 8⁻¹)
        (ell2DiagCLM_comp_proj _ 2 (by norm_num) (fun _ ↦ by split_ifs <;> norm_num) 0 2⁻¹
          fun _ hm ↦ ite_eq_left_iff.mpr fun h ↦ absurd hm h)
        (norm_ell2Proj_eq_one 0) (by norm_num) (fun _ ↦ (mul_one _).symm)
        (by norm_num) (by norm_num) (fun n ↦ by simpa using sum_Icc_half_pow_sub_le n)
    · intro k hk; rw [ell2Ku_def, Finset.mem_singleton] at hk; subst hk
      exact discrete_Ku_assump ell2DiscA (ell2Proj 2) 2 8⁻¹ 4⁻¹ 1 (fun _ ↦ 1) (fun _ ↦ 8⁻¹)
        (ell2DiagCLM_comp_proj _ 2 (by norm_num) (fun _ ↦ by split_ifs <;> norm_num) 2 2
          fun _ hm ↦ by rw [ite_eq_right_iff.mpr fun h ↦ by omega,
            ite_eq_left_iff.mpr fun h ↦ absurd (show _ % 3 = 2 from hm) h])
        (norm_ell2Proj_eq_one 2) (by norm_num) (fun _ ↦ (mul_one _).symm)
        (by norm_num) (by norm_num) (fun _ ↦ ⟨(summable_tsum_half_pow 1).1.congr (fun j ↦ by
          simp [mul_one]), by simpa [pow_one] using le_of_eq (summable_tsum_half_pow 1).2⟩)
  have hf_homeo : ∀ n, IsHomeomorph (fun x ↦ ell2DiscA n x + ell2DiscF n x) := fun _ ↦
    (Homeomorph.mk
      ⟨fun x ↦ ell2DiscA 0 x + ell2DiscF 0 x, fun y ↦ (ell2DiscA 0).symm (y - ell2DiscF 0 y),
        fun x ↦ by
          have h1 : (ell2DiscA 0 x + ell2DiscF 0 x) 1 = x 1 := by
            rw [lp.coeFn_add, Pi.add_apply, ell2DiscA_apply,
              show ell2DiscF 0 x 1 = 0 from ell2SinF_one 8⁻¹ x]; norm_num
          dsimp only
          rw [show ell2DiscF 0 (ell2DiscA 0 x + ell2DiscF 0 x) = ell2DiscF 0 x from
            ell2SinF_congr 8⁻¹ h1, add_sub_cancel_right, (ell2DiscA 0).symm_apply_apply],
        fun y ↦ by
          have h1 : ((ell2DiscA 0).symm (y - ell2DiscF 0 y)) 1 = y 1 := by
            rw [ell2DiscA_symm_apply, lp.coeFn_sub, Pi.sub_apply,
              show ell2DiscF 0 y 1 = 0 from ell2SinF_one 8⁻¹ y]; norm_num
          dsimp only
          rw [show ell2DiscF 0 ((ell2DiscA 0).symm (y - ell2DiscF 0 y)) = ell2DiscF 0 y from
            ell2SinF_congr 8⁻¹ h1, (ell2DiscA 0).apply_symm_apply, sub_add_cancel]⟩
      ((ell2DiscA 0).continuous.add (ell2SinF_cont 8⁻¹))
      ((ell2DiscA 0).symm.continuous.comp (continuous_id.sub (ell2SinF_cont 8⁻¹)))).isHomeomorph
  obtain ⟨H, barH, _, _, hHc, _, _, _, hHb, _, hbarHc, _, _, _, hbarHb, _, hKc⟩ :=
    discrete_multiscale_linearization hmulti hstand hf_homeo
      (fun k hk _ _ x ↦ ell2SinF_bound (by norm_num) (by norm_num) k hk x)
      (fun k hk _ _ x y ↦ ell2SinF_lip (by norm_num) k hk x y)
      (by simp [ell2Ks_def, ell2Ku_def]; norm_num)
  obtain ⟨hHh, hbarHh, hHbarH, hbarHH, hHconj, hbarHconj, -, -⟩ :=
    hKc (Or.inr fun k hk _ _ x ↦ by
      rw [ell2Kc_def, Finset.mem_singleton] at hk; subst hk; simp [ell2DiscF, ell2SinF_proj])
  let q : lp (fun _ : ℕ ↦ ℝ) 2 := lp.single 2 1 (Real.pi / 2)
  have hAq : ell2DiscA 0 q = q := lp_ext fun m ↦ by
    rw [ell2DiscA_apply]; by_cases hm : m = 1
    · subst hm; simp [q]
    · simp [q, lp.single_apply, Pi.single_eq_of_ne hm]
  have hnt {a b : lp (fun _ : ℕ ↦ ℝ) 2} (h : a = b) (ha : a = q) (hb : b = q + ell2DiscF 0 q) :
      False := by
    have h0 := congrArg (fun z : lp (fun _ : ℕ ↦ ℝ) 2 ↦ z 0) (ha.symm.trans (h.trans hb))
    simp only [ell2DiscF_apply, lp.coeFn_add, Pi.add_apply, lp.coeFn_smul, Pi.smul_apply,
      smul_eq_mul, lp.single_apply, Pi.single_apply, q] at h0
    norm_num at h0
  exact ⟨not_finiteDimensional_range_ell2Proj, ell2SinF_nonlin (by norm_num), hf_homeo, H, barH,
    hHc, hbarHc, hHb, hbarHb, hHh, hbarHh, hHbarH, hbarHH, hHconj, hbarHconj,
    by by_contra hid; push Not at hid
       exact hnt (hHconj 0 q) (by rw [hid (0 + 1) _, hAq]) (by rw [hid 0 q, hAq]),
    by by_contra hid; push Not at hid
       exact hnt (hbarHconj 0 q).symm (by rw [hid 0 q, hAq]) (by rw [hid (0 + 1) _, hAq])⟩

/-- Constant block-diagonal linear generator `A(t) = -ell2Proj 0 + ell2Proj 2` on `ℓ²(ℕ)`. -/
noncomputable def ell2ContA (_ : ℝ) : lp (fun _ : ℕ ↦ ℝ) 2 →L[ℝ] lp (fun _ : ℕ ↦ ℝ) 2 :=
  ell2DiagCLM (fun m ↦ if m % 3 = 0 then -1 else if m % 3 = 2 then 1 else 0) 1 zero_le_one
    (fun _ ↦ by split_ifs <;> norm_num)
/-- Coordinate evaluation of `ell2ContA`. -/
@[simp, grind =] lemma ell2ContA_apply (t : ℝ) (x : lp (fun _ : ℕ ↦ ℝ) 2) (m : ℕ) :
    ell2ContA t x m = (if m % 3 = 0 then -1 else if m % 3 = 2 then 1 else 0) * x m := by rfl

/-- Nonlinear `sin`-based perturbation for the infinite-dimensional continuous witness. -/
noncomputable def ell2ContF (_ : ℝ) (x : lp (fun _ : ℕ ↦ ℝ) 2) : lp (fun _ : ℕ ↦ ℝ) 2 :=
  ell2SinF 4⁻¹ x
/-- Pointwise evaluation of `ell2ContF`. -/
@[simp, grind =] lemma ell2ContF_apply (t : ℝ) (x : lp (fun _ : ℕ ↦ ℝ) 2) :
    ell2ContF t x =
      (4⁻¹ * Real.sin (x 1)) • lp.single 2 0 1 + (4⁻¹ * Real.sin (x 1)) • lp.single 2 2 1 := by
  rfl

/-- Infinite-dimensional continuous multiscale linearization witness on `lp (fun _ : ℕ ↦ ℝ) 2`. -/
theorem ell2_continuous_multiscale_witness :
    (∀ k : Fin 3, ¬ FiniteDimensional ℝ
      (LinearMap.range (ell2Proj k : lp (fun _ : ℕ ↦ ℝ) 2 →ₗ[ℝ] lp (fun _ : ℕ ↦ ℝ) 2))) ∧
    ¬ (∀ x y : lp (fun _ : ℕ ↦ ℝ) 2, ell2ContF 0 (x + y) = ell2ContF 0 x + ell2ContF 0 y) ∧
    ∃ (U : ℝ → ℝ → lp (fun _ : ℕ ↦ ℝ) 2 → lp (fun _ : ℕ ↦ ℝ) 2)
      (H barH : ℝ → lp (fun _ : ℕ ↦ ℝ) 2 → lp (fun _ : ℕ ↦ ℝ) 2),
      IsHalfLineNonlinearEvol ell2ContA ell2ContF U ∧
      ContinuousOn (fun p : ℝ × lp (fun _ : ℕ ↦ ℝ) 2 ↦ H p.1 p.2) (Ici 0 ×ˢ univ) ∧
      ContinuousOn (fun p : ℝ × lp (fun _ : ℕ ↦ ℝ) 2 ↦ barH p.1 p.2) (Ici 0 ×ˢ univ) ∧
      (∃ C, ∀ t, 0 ≤ t → ∀ x, ‖H t x - x‖ ≤ C) ∧ (∃ C, ∀ t, 0 ≤ t → ∀ x, ‖barH t x - x‖ ≤ C) ∧
      (∀ t, 0 ≤ t → IsHomeomorph (H t)) ∧ (∀ t, 0 ≤ t → IsHomeomorph (barH t)) ∧
      (∀ t, 0 ≤ t → ∀ x, H t (barH t x) = x) ∧ (∀ t, 0 ≤ t → ∀ x, barH t (H t x) = x) ∧
      (∀ x, IsHalfLineLinearSol ell2ContA x →
        IsHalfLineNonlinearSol ell2ContA ell2ContF (fun t ↦ H t (x t))) ∧
      (∀ y, IsHalfLineNonlinearSol ell2ContA ell2ContF y →
        IsHalfLineLinearSol ell2ContA (fun t ↦ barH t (y t))) ∧
      (∀ t s, 0 ≤ t → 0 ≤ s → ∀ x, H t (halfLineLinearEvol ell2ContA t s x) = U t s (H s x)) ∧
      (∀ t s, 0 ≤ t → 0 ≤ s → ∀ x,
        barH t (U t s x) = halfLineLinearEvol ell2ContA t s (barH s x)) ∧
      (∃ t x, 0 ≤ t ∧ H t x ≠ x) ∧ (∃ t x, 0 ≤ t ∧ barH t x ≠ x) := by
  have hmulti : IsContinuousMultiscale ell2Ks ell2Ku ell2Kc (fun k _ ↦ ell2Proj k) := by
    rw [isContinuousMultiscale_iff]; refine ⟨by decide, by decide, by decide, fun _ _ ↦ ?_,
      fun _ _ _ _ _ _ hkl ↦ ell2Proj_comp_ne hkl, fun _ _ ↦ aestronglyMeasurable_const⟩
    simp only [ell2Ks_def, ell2Ku_def, ell2Kc_def, Finset.sum_singleton]
    rw [add_right_comm]; exact ell2Proj_sum_eq_id
  have hstand : HasContinuousStandingAssumptions ell2ContA ell2Ks ell2Ku (fun k _ ↦ ell2Proj k)
      (fun _ ↦ 4⁻¹) (fun _ _ ↦ 4⁻¹) (fun _ _ ↦ 1) := by
    rw [hasContinuousStandingAssumptions_iff]
    refine ⟨fun _ _ ↦ ⟨by norm_num, aestronglyMeasurable_const, aestronglyMeasurable_const,
      fun _ _ ↦ by norm_num, fun _ _ ↦ zero_le_one⟩, ?_, ?_⟩
    · intro k hk; rw [ell2Ks_def, Finset.mem_singleton] at hk; subst hk
      exact cont_Ks_assump ell2ContA (ell2Proj 0) (-1) 4⁻¹ 4⁻¹ 1 (fun _ ↦ 1) (fun _ ↦ 4⁻¹)
        (ell2DiagCLM_comp_proj _ 1 zero_le_one (fun _ ↦ by split_ifs <;> norm_num) 0 (-1)
          fun _ hm ↦ ite_eq_left_iff.mpr fun h ↦ absurd (show _ % 3 = 0 from hm) h)
        (norm_ell2Proj_eq_one 0) (fun _ ↦ (mul_one _).symm) (by norm_num)
        (by norm_num) (fun t _ ↦ int_Icc_exp_neg_sub_le t)
    · intro k hk; rw [ell2Ku_def, Finset.mem_singleton] at hk; subst hk
      exact cont_Ku_assump ell2ContA (ell2Proj 2) 1 4⁻¹ 4⁻¹ 1 (fun _ ↦ 1) (fun _ ↦ 4⁻¹)
        (ell2DiagCLM_comp_proj _ 1 zero_le_one (fun _ ↦ by split_ifs <;> norm_num) 2 1
          fun _ hm ↦ by rw [ite_eq_right_iff.mpr fun h ↦ by omega,
            ite_eq_left_iff.mpr fun h ↦ absurd (show _ % 3 = 2 from hm) h])
        (norm_ell2Proj_eq_one 2) (fun _ ↦ (mul_one _).symm) (by norm_num)
        (by norm_num) (fun _ _ ↦ int_Ioi_exp_sub_le)
  have hf_cont : ContinuousOn (fun p : ℝ × lp (fun _ : ℕ ↦ ℝ) 2 ↦ ell2ContF p.1 p.2)
      (Ici 0 ×ˢ univ) := ((ell2SinF_cont 4⁻¹).comp continuous_snd).continuousOn
  obtain ⟨U, H, barH, hU, hHc, hbarHc, hHb, hbarHb, hHh, hbarHh, hHbarH, hbarHH, hHs, hbarHs,
    hHe, hbarHe⟩ := continuous_multiscale_linearization continuousOn_const hf_cont hmulti hstand
      (fun k hk _ _ x ↦ ell2SinF_bound (by norm_num) (by norm_num) k hk x)
      (fun k hk _ _ x y ↦ ell2SinF_lip (by norm_num) k hk x y)
      (by simp [ell2Ks_def, ell2Ku_def]; norm_num) (Or.inr fun k hk _ _ x ↦ by
        rw [ell2Kc_def, Finset.mem_singleton] at hk; subst hk; simp [ell2ContF, ell2SinF_proj])
  let q : lp (fun _ : ℕ ↦ ℝ) 2 := lp.single 2 1 (Real.pi / 2)
  have hAq : ∀ t, ell2ContA t q = 0 := fun _ ↦ lp_ext fun m ↦ by
    rw [ell2ContA_apply, lp.coeFn_zero, Pi.zero_apply]; by_cases hm : m = 1
    · subst hm; simp [q]
    · simp [q, lp.single_apply, Pi.single_eq_of_ne hm]
  have hql : IsHalfLineLinearSol ell2ContA (fun _ ↦ q) := by
    rw [isHalfLineLinearSol_iff]; intro t _; rw [hAq t]; exact hasDerivWithinAt_const t (Ici 0) q
  have hq0 : (ell2ContA 0 q + ell2ContF 0 q) 0 ≠ 0 := by
    rw [lp.coeFn_add, Pi.add_apply, hAq 0]
    simp only [ell2ContF_apply, lp.coeFn_add, Pi.add_apply, lp.coeFn_smul, Pi.smul_apply,
      smul_eq_mul, lp.single_apply, lp.coeFn_zero, Pi.zero_apply, q]
    norm_num
  exact ⟨not_finiteDimensional_range_ell2Proj, ell2SinF_nonlin (by norm_num), U, H, barH, hU, hHc,
    hbarHc, hHb, hbarHb, hHh, hbarHh, hHbarH, hbarHH, hHs, hbarHs, hHe, hbarHe,
    cont_H_nontriv H q _ (fun hid ↦ by
      have hd := (isHalfLineNonlinearSol_iff.mp (hHs (fun _ ↦ q) hql)) 0 le_rfl
      rwa [hid 0 q le_rfl] at hd) (fun h0 ↦ hq0 (congrArg (fun z : lp _ 2 ↦ z 0) h0)),
    cont_barH_nontriv barH hU q (fun z _ ↦ ell2ContA 0 z)
      (fun y hy ↦ (isHalfLineLinearSol_iff.mp (hbarHs y hy)) 0 le_rfl)
      (fun h0 ↦ hq0 (by
        have hc := congrArg (fun z : lp (fun _ : ℕ ↦ ℝ) 2 ↦ z 0) h0
        change (ell2ContA 0 q + ell2ContF 0 q) 0 = (ell2ContA 0 q) 0 at hc
        rw [lp.coeFn_add, Pi.add_apply, hAq 0] at hc ⊢
        simpa [lp.coeFn_zero, Pi.zero_apply] using hc))⟩

end Ell2Witness

end Papers.arxiv_2203_03694
