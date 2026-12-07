module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jaap Storm, Wouter Kager, Michel Mandjes,
   Sem Borst, "Stability of a Stochastic Ring Network", arXiv:2206.07006 (v2),
   https://arxiv.org/abs/2206.07006, DOI: https://doi.org/10.1016/j.peva.2023.102355. Original
   paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2206_07006.QueueingEquations

import Mathlib.MeasureTheory.Constructions.Polish.Basic
import Mathlib.Order.Filter.AtTopBot.CountablyGenerated
import TauCeti.Topology.ContinuousMap.Ascoli

/-!
# Stochastic Ring Network: Fluid Limit Convergence and Positive Recurrence Criterion

Formalization of the norm-scaled continuous-time queueing processes, fluid limit convergence
(`\label{Thm: main thm convergence fluid limit}`), positive recurrence from fluid model stability
(`\label{Prop: original Markov chain pos rec if fluid limit model is stable}`), and their proofs in
Appendix B (`\label{sec: appendix convergence fluid limit}`) of *Stability of a Stochastic Ring
Network* (`arXiv:2206.07006v2`, Pieter Jacob Storm, Wouter Kager, Michel Mandjes, Sem Borst),
proved under standard Lean axioms.

## Main declarations

* `contQueue`, `contService`, `scaledQueue`, `scaledService`, `scaledQueue_eq_scaled`:
  linearly interpolated and norm-scaled queueing and service processes.
* `convergence_to_fluid_limit`: almost-sure subsequential uniform-on-compacts convergence to a
  normalized fluid model solution (`\label{Thm: main thm convergence fluid limit}`).
* `isStable_of_isFluidStable`, `multiclass_isPositiveRecurrent_of_isFluidStable`,
  `multiclass_isPositiveRecurrent_reachable_of_isFluidStable`: positive recurrence from fluid
  model stability (`\label{Prop: original Markov chain pos rec if fluid limit model is stable}`).

## Source correspondence

* `Stability1_9_sec5.tex` (`\label{Thm: main thm convergence fluid limit}`,
  `\label{Prop: original Markov chain pos rec if fluid limit model is stable}`).
* `Stability1_9_secB.tex` (`\label{sec: appendix convergence fluid limit}`, lines 80–245).
-/

public section

namespace Papers.arxiv_2206_07006

open Filter Function MeasureTheory ProbabilityTheory Set TauCeti TauCeti.Probability
open scoped ENNReal BigOperators Topology Matrix Fin.NatCast unitInterval

/-! ### 1. Section 5.2 & Appendix B: Scaled Processes and Convergence to the Fluid Limit -/

private lemma linearInterpolate_add (f g : ℕ → ℝ) (t : ℝ) :
    linearInterpolate (fun n ↦ f n + g n) t = linearInterpolate f t + linearInterpolate g t := by
  simp only [linearInterpolate_def]; ring

private lemma linearInterpolate_sub (f g : ℕ → ℝ) (t : ℝ) :
    linearInterpolate (fun n ↦ f n - g n) t = linearInterpolate f t - linearInterpolate g t := by
  simp only [linearInterpolate_def]; ring

private lemma linearInterpolate_const_mul (c : ℝ) (f : ℕ → ℝ) (t : ℝ) :
    linearInterpolate (fun n ↦ c * f n) t = c * linearInterpolate f t := by
  simp only [linearInterpolate_def]; ring

private lemma linearInterpolate_const (c : ℝ) (t : ℝ) :
    linearInterpolate (fun _ : ℕ ↦ c) t = c := by simp [linearInterpolate_def]

private lemma linearInterpolate_finset_sum {ι : Type*} (s : Finset ι) (F : ι → ℕ → ℝ) (t : ℝ) :
    linearInterpolate (fun n ↦ ∑ i ∈ s, F i n) t = ∑ i ∈ s, linearInterpolate (F i) t := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [linearInterpolate_const]
  | insert a s ha ih => simp_rw [Finset.sum_insert ha]; rw [linearInterpolate_add, ih]

private lemma linearInterpolate_natCast_id (t : ℝ) :
    linearInterpolate (fun n : ℕ ↦ (n : ℝ)) t = t := by simpa using linearInterpolate_affine 0 1 t

private lemma linearInterpolate_nonneg {f : ℕ → ℝ} (hf : ∀ n, 0 ≤ f n) {t : ℝ} (ht : 0 ≤ t) :
    0 ≤ linearInterpolate f t := by
  simpa [linearInterpolate_const] using linearInterpolate_mono hf ht

private lemma monotoneOn_linearInterpolate {f : ℕ → ℝ} (hf : Monotone f) :
    MonotoneOn (linearInterpolate f) (Ici 0) := by
  intro s hs t ht hst
  change 0 ≤ s at hs; change 0 ≤ t at ht
  let j := ⌊s⌋₊; let k := ⌊t⌋₊
  have hj_le_k : j ≤ k := Nat.floor_mono hst
  have hs_lo : (j : ℝ) ≤ s := Nat.floor_le hs
  have hs_hi : s ≤ (j : ℝ) + 1 := (Nat.lt_floor_add_one s).le
  have ht_lo : (k : ℝ) ≤ t := Nat.floor_le ht
  have hfj : 0 ≤ f (j + 1) - f j := sub_nonneg.mpr (hf (Nat.le_succ j))
  have hfk : 0 ≤ f (k + 1) - f k := sub_nonneg.mpr (hf (Nat.le_succ k))
  rcases hj_le_k.eq_or_lt with hjk | hjk
  · rw [linearInterpolate_def, linearInterpolate_def]
    change f j + (s - j) * (f (j + 1) - f j) ≤ f k + (t - k) * (f (k + 1) - f k)
    rw [← hjk]; nlinarith
  · have hleft : linearInterpolate f s ≤ f (j + 1) := by
      rw [linearInterpolate_def]; change f j + (s - j) * (f (j + 1) - f j) ≤ f (j + 1); nlinarith
    have hright : f k ≤ linearInterpolate f t := by
      rw [linearInterpolate_def]; change f k ≤ f k + (t - k) * (f (k + 1) - f k); nlinarith
    exact hleft.trans ((hf (Nat.succ_le_of_lt hjk)).trans hright)

private lemma abs_linearInterpolate_sub_le {f : ℕ → ℝ} {C : ℝ}
    (hf : ∀ n, |f (n + 1) - f n| ≤ C) {s t : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t) :
    |linearInterpolate f t - linearInterpolate f s| ≤ C * |t - s| := by
  have hg₁ : Monotone (fun n : ℕ ↦ C * (n : ℝ) + f n) := monotone_nat_of_le_succ fun n ↦ by
    have h := (abs_le.mp (hf n)).1; push_cast; linarith
  have hg₂ : Monotone (fun n : ℕ ↦ C * (n : ℝ) - f n) := monotone_nat_of_le_succ fun n ↦ by
    have h := (abs_le.mp (hf n)).2; push_cast; linarith
  have bnd {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a ≤ b) :
      |linearInterpolate f b - linearInterpolate f a| ≤ C * (b - a) := by
    have m₁ := monotoneOn_linearInterpolate hg₁ ha hb hab
    have m₂ := monotoneOn_linearInterpolate hg₂ ha hb hab
    simp only [linearInterpolate_add, linearInterpolate_sub, linearInterpolate_const_mul,
      linearInterpolate_natCast_id] at m₁ m₂
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  rcases le_total s t with hst | hts
  · rw [abs_of_nonneg (sub_nonneg.mpr hst)]; exact bnd hs ht hst
  · rw [abs_sub_comm (linearInterpolate f t), abs_sub_comm t s, abs_of_nonneg (sub_nonneg.mpr hts)]
    exact bnd ht hs hts

private lemma linearInterpolate_comp_nat {T : ℕ → ℕ}
    (hT : ∀ n, T (n + 1) = T n ∨ T (n + 1) = T n + 1) (Phi : ℕ → ℝ) {t : ℝ} (ht : 0 ≤ t) :
    linearInterpolate (fun n ↦ Phi (T n)) t =
      linearInterpolate Phi (linearInterpolate (fun n ↦ (T n : ℝ)) t) := by
  let k := ⌊t⌋₊
  have htk : t ∈ Icc (k : ℝ) (k + 1) := ⟨Nat.floor_le ht, (Nat.lt_floor_add_one t).le⟩
  rw [linearInterpolate_of_mem_Icc (fun n ↦ Phi (T n)) htk,
    linearInterpolate_of_mem_Icc (fun n ↦ (T n : ℝ)) htk]
  rcases hT k with heq | hsucc
  · rw [heq, sub_self, mul_zero, add_zero, sub_self, mul_zero, add_zero, linearInterpolate_natCast]
  · have hcast : (T (k + 1) : ℝ) - (T k : ℝ) = 1 := by
      rw [hsucc, Nat.cast_add, Nat.cast_one]; ring
    rw [hcast, mul_one]
    have hu_mem : (T k : ℝ) + (t - k) ∈ Icc (T k : ℝ) ((T k : ℝ) + 1) :=
      ⟨by linarith [htk.1], by linarith [htk.2]⟩
    rw [linearInterpolate_of_mem_Icc Phi hu_mem, hsucc]; ring

private lemma abs_max_zero_sub_le (x y : ℝ) : |max 0 y - max 0 x| ≤ |y - x| := by
  rcases le_total 0 y with hy | hy <;> rcases le_total 0 x with hx | hx <;>
    simp only [max_eq_left, max_eq_right, hy, hx, sub_self, abs_zero, abs_nonneg] <;>
    rw [abs_le] <;> constructor <;> linarith [le_abs_self (y - x), neg_abs_le (y - x)]

private lemma continuousOn_Ici_of_lipschitz {g : ℝ → ℝ} {C : ℝ} (hC : 0 ≤ C)
    (hg : ∀ s ≥ 0, ∀ t ≥ 0, |g t - g s| ≤ C * |t - s|) : ContinuousOn g (Ici 0) :=
  Metric.continuousOn_iff.mpr fun x hx ε hε ↦
    ⟨ε / (C + 1), div_pos hε (by linarith), fun y hy hxy ↦ by
      rw [Real.dist_eq] at hxy ⊢
      exact (hg x hx y hy).trans_lt
        ((by nlinarith [abs_nonneg (y - x)] : C * |y - x| ≤ (C + 1) * |y - x|).trans_lt
          ((mul_lt_mul_of_pos_left hxy (by linarith)).trans_eq
            (mul_div_cancel₀ ε (by linarith))))⟩

section ScaledProcesses

variable {L : ℕ} [NeZero L] (net : RingNetwork L) (x : MulticlassState L)
  (ω : QueueingSampleSpace L)

/-- Continuous-time linearly interpolated queue-length process `Q^x_c(t)`. -/
noncomputable def contQueue (t : ℝ) (c : NetworkClass L) : ℝ :=
  linearInterpolate (fun n ↦ (queueLength net x ω n c : ℝ)) t

/-- Unfolding identity for `contQueue`. -/
theorem contQueue_def (t : ℝ) (c : NetworkClass L) :
    contQueue net x ω t c = linearInterpolate (fun n ↦ (queueLength net x ω n c : ℝ)) t := by rfl

/-- Continuous-time linearly interpolated cumulative service process `T^x_c(t)`. -/
noncomputable def contService (t : ℝ) (c : NetworkClass L) : ℝ :=
  linearInterpolate (fun n ↦ (serviceCount net x ω n c : ℝ)) t

/-- Unfolding identity for `contService`. -/
theorem contService_def (t : ℝ) (c : NetworkClass L) :
    contService net x ω t c = linearInterpolate (fun n ↦ (serviceCount net x ω n c : ℝ)) t := by rfl

/-- Fluid-scaled queue-length process `SQ^x_c(t) = (max ‖x‖ 1)⁻¹ Q^x_c(‖x‖ t)`. -/
noncomputable def scaledQueue (t : ℝ) (c : NetworkClass L) : ℝ :=
  ((max (multiclassNorm x) 1 : ℕ) : ℝ)⁻¹ * contQueue net x ω ((multiclassNorm x : ℝ) * t) c

/-- Unfolding identity for `scaledQueue`. -/
theorem scaledQueue_def (t : ℝ) (c : NetworkClass L) :
    scaledQueue net x ω t c =
      ((max (multiclassNorm x) 1 : ℕ) : ℝ)⁻¹ *
        contQueue net x ω ((multiclassNorm x : ℝ) * t) c := by rfl

/-- Fluid-scaled service-completion process `ST^x_c(t) = (max ‖x‖ 1)⁻¹ T^x_c(‖x‖ t)`. -/
noncomputable def scaledService (t : ℝ) (c : NetworkClass L) : ℝ :=
  ((max (multiclassNorm x) 1 : ℕ) : ℝ)⁻¹ * contService net x ω ((multiclassNorm x : ℝ) * t) c

/-- Unfolding identity for `scaledService`. -/
theorem scaledService_def (t : ℝ) (c : NetworkClass L) :
    scaledService net x ω t c =
      ((max (multiclassNorm x) 1 : ℕ) : ℝ)⁻¹ *
        contService net x ω ((multiclassNorm x : ℝ) * t) c := by rfl

private lemma norm_scale_lipschitz {g : ℝ → ℝ} (hg : ∀ s ≥ 0, ∀ t ≥ 0, |g t - g s| ≤ |t - s|)
    (N : ℕ) {s t : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t) :
    |((max N 1 : ℕ) : ℝ)⁻¹ * g ((N : ℝ) * t) - ((max N 1 : ℕ) : ℝ)⁻¹ * g ((N : ℝ) * s)| ≤
      |t - s| := by
  have hmax_pos : (0 : ℝ) < ((max N 1 : ℕ) : ℝ) := by positivity
  calc |((max N 1 : ℕ) : ℝ)⁻¹ * g ((N : ℝ) * t) - ((max N 1 : ℕ) : ℝ)⁻¹ * g ((N : ℝ) * s)|
      = ((max N 1 : ℕ) : ℝ)⁻¹ * |g ((N : ℝ) * t) - g ((N : ℝ) * s)| := by
          rw [← mul_sub, abs_mul, abs_of_pos (inv_pos.mpr hmax_pos)]
    _ ≤ ((max N 1 : ℕ) : ℝ)⁻¹ * |(N : ℝ) * t - (N : ℝ) * s| :=
          mul_le_mul_of_nonneg_left
            (hg _ (mul_nonneg (Nat.cast_nonneg N) hs) _ (mul_nonneg (Nat.cast_nonneg N) ht))
            (inv_nonneg.mpr hmax_pos.le)
    _ = ((N : ℝ) / ((max N 1 : ℕ) : ℝ)) * |t - s| := by
          rw [← mul_sub, abs_mul, abs_of_nonneg (Nat.cast_nonneg N)]; ring
    _ ≤ 1 * |t - s| :=
          mul_le_mul_of_nonneg_right
            (div_le_one_of_le₀ (Nat.cast_le.mpr (le_max_left N 1)) hmax_pos.le) (abs_nonneg _)
    _ = |t - s| := one_mul _

private lemma scaledQueue_nonneg {t : ℝ} (ht : 0 ≤ t) (c : NetworkClass L) :
    0 ≤ scaledQueue net x ω t c := by
  rw [scaledQueue_def, contQueue_def]
  exact mul_nonneg (by positivity)
    (linearInterpolate_nonneg (fun _ ↦ Nat.cast_nonneg _) (mul_nonneg (Nat.cast_nonneg _) ht))

private lemma scaledService_nonneg {t : ℝ} (ht : 0 ≤ t) (c : NetworkClass L) :
    0 ≤ scaledService net x ω t c := by
  rw [scaledService_def, contService_def]
  exact mul_nonneg (by positivity)
    (linearInterpolate_nonneg (fun _ ↦ Nat.cast_nonneg _) (mul_nonneg (Nat.cast_nonneg _) ht))

/-- Initial fluid-scaled cumulative service `scaledService net x ω 0 c = 0`. -/
@[simp]
theorem scaledService_at_zero (c : NetworkClass L) : scaledService net x ω 0 c = 0 := by
  rw [scaledService_def, contService_def, mul_zero,
    show (0 : ℝ) = ((0 : ℕ) : ℝ) from Nat.cast_zero.symm, linearInterpolate_natCast]
  simp

/-- Initial fluid-scaled queue length `(max ‖x‖ 1)⁻¹ Q^x_c(0)`. -/
@[simp]
theorem scaledQueue_at_zero (c : NetworkClass L) :
    scaledQueue net x ω 0 c =
      ((max (multiclassNorm x) 1 : ℕ) : ℝ)⁻¹ * (multiclassQueue x c : ℝ) := by
  rw [scaledQueue_def, contQueue_def, mul_zero,
    show (0 : ℝ) = ((0 : ℕ) : ℝ) from Nat.cast_zero.symm, linearInterpolate_natCast,
    queueLength_at_zero]

private lemma classL1Norm_scaledQueue_zero_le_one : classL1Norm (scaledQueue net x ω 0) ≤ 1 := by
  have hpos : (0 : ℝ) < ((max (multiclassNorm x) 1 : ℕ) : ℝ) := by positivity
  rw [show scaledQueue net x ω 0 =
      ((max (multiclassNorm x) 1 : ℕ) : ℝ)⁻¹ • (fun c ↦ (multiclassQueue x c : ℝ)) from
        funext (scaledQueue_at_zero net x ω),
      classL1Norm_smul, classL1Norm_multiclassQueue_cast, abs_of_pos (inv_pos.mpr hpos),
      inv_mul_eq_div]
  exact div_le_one_of_le₀ (Nat.cast_le.mpr (le_max_left _ 1)) hpos.le

private lemma abs_scaledQueue_sub_le {s t : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t) (c : NetworkClass L) :
    |scaledQueue net x ω t c - scaledQueue net x ω s c| ≤ |t - s| := by
  refine norm_scale_lipschitz (fun a ha b hb ↦ ?_) (multiclassNorm x) hs ht
  simpa only [one_mul] using abs_linearInterpolate_sub_le (C := 1) (fun n ↦ by
    have h := (queueing_eq_two net x ω n c).2
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at h
    rcases h with h | h | h <;>
      [have hc := congrArg (Int.cast (R := ℝ)) h;
       have hc := congrArg (Int.cast (R := ℝ)) h;
       have hc := congrArg (Int.cast (R := ℝ)) h] <;> push_cast at hc <;> norm_num [hc]) ha hb

private lemma abs_scaledService_sub_le {s t : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t) (c : NetworkClass L) :
    |scaledService net x ω t c - scaledService net x ω s c| ≤ |t - s| := by
  refine norm_scale_lipschitz (fun a ha b hb ↦ ?_) (multiclassNorm x) hs ht
  simpa only [one_mul] using abs_linearInterpolate_sub_le (C := 1) (fun n ↦ by
    rcases serviceCount_succ_eq_or net x ω n c with h0 | h1
    · rw [h0, sub_self, abs_zero]; exact zero_le_one
    · rw [h1, Nat.cast_add, Nat.cast_one, add_sub_cancel_left, abs_one]) ha hb

private lemma monotoneOn_scaledService (c : NetworkClass L) :
    MonotoneOn (fun t ↦ scaledService net x ω t c) (Ici 0) := fun _ hs _ ht hst ↦ by
  dsimp only; rw [scaledService_def, scaledService_def, contService_def, contService_def]
  exact mul_le_mul_of_nonneg_left
    (monotoneOn_linearInterpolate
      (fun a b hab ↦ Nat.cast_le.mpr ((queueing_eq_three net x ω c).1 hab))
      (mul_nonneg (Nat.cast_nonneg _) hs) (mul_nonneg (Nat.cast_nonneg _) ht)
      (mul_le_mul_of_nonneg_left hst (Nat.cast_nonneg _))) (by positivity)

end ScaledProcesses

section ScaledNormGeOne

variable {L : ℕ} [NeZero L] (net : RingNetwork L)

private lemma classL1Norm_scaledQueue_zero_eq_one {x : MulticlassState L}
    (hx : 1 ≤ multiclassNorm x) (ω : QueueingSampleSpace L) :
    classL1Norm (scaledQueue net x ω 0) = 1 := by
  have hpos : (0 : ℝ) < (multiclassNorm x : ℝ) := Nat.cast_pos.mpr (by omega)
  rw [show scaledQueue net x ω 0 = ((multiclassNorm x : ℝ)⁻¹) •
      (fun c ↦ (multiclassQueue x c : ℝ)) from funext fun c ↦ by
      rw [scaledQueue_at_zero, max_eq_left hx, Pi.smul_apply, smul_eq_mul],
    classL1Norm_smul, classL1Norm_multiclassQueue_cast, abs_of_pos (inv_pos.mpr hpos),
    inv_mul_cancel₀ hpos.ne']

private lemma fluidIdleTime_scaledService_eq {x : MulticlassState L} (hx : 1 ≤ multiclassNorm x)
    (ω : QueueingSampleSpace L) (t : ℝ) (i : Fin L) :
    fluidIdleTime (scaledService net x ω) t i =
      ((max (multiclassNorm x) 1 : ℕ) : ℝ)⁻¹ *
        linearInterpolate (fun n ↦ (stationIdleTime net x ω n i : ℝ))
          ((multiclassNorm x : ℝ) * t) := by
  have hN_pos : (0 : ℝ) < (multiclassNorm x : ℝ) := Nat.cast_pos.mpr (by omega)
  rw [funext fun n : ℕ ↦ (queueing_eq_four net x ω i).1 n, linearInterpolate_sub,
    linearInterpolate_natCast_id, linearInterpolate_finset_sum, fluidIdleTime_eq_sub_sum]
  simp only [scaledService_def, contService_def, max_eq_left hx, ← Finset.mul_sum]
  rw [mul_sub, inv_mul_cancel_left₀ hN_pos.ne']

private lemma monotoneOn_fluidIdleTime_scaledService {x : MulticlassState L}
    (hx : 1 ≤ multiclassNorm x) (ω : QueueingSampleSpace L) (i : Fin L) :
    MonotoneOn (fun t ↦ fluidIdleTime (scaledService net x ω) t i) (Ici 0) :=
  fun s hs t ht hst ↦ by
    dsimp only
    rw [fluidIdleTime_scaledService_eq net hx ω s i, fluidIdleTime_scaledService_eq net hx ω t i]
    exact mul_le_mul_of_nonneg_left
      (monotoneOn_linearInterpolate
        (fun a b hab ↦ Nat.cast_le.mpr ((queueing_eq_four net x ω i).2 hab))
        (mul_nonneg (Nat.cast_nonneg _) hs) (mul_nonneg (Nat.cast_nonneg _) ht)
        (mul_le_mul_of_nonneg_left hst (Nat.cast_nonneg _))) (by positivity)

private lemma abs_fluidIdleTime_scaledService_sub_le {x : MulticlassState L}
    (hx : 1 ≤ multiclassNorm x) (ω : QueueingSampleSpace L) {s t : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t)
    (i : Fin L) :
    |fluidIdleTime (scaledService net x ω) t i - fluidIdleTime (scaledService net x ω) s i| ≤
      |t - s| := by
  rw [fluidIdleTime_scaledService_eq net hx ω t i, fluidIdleTime_scaledService_eq net hx ω s i]
  refine norm_scale_lipschitz (fun a ha b hb ↦ ?_) (multiclassNorm x) hs ht
  simpa only [one_mul] using abs_linearInterpolate_sub_le (C := 1) (fun n ↦ by
    rw [stationIdleTime_succ net x ω n i, Nat.cast_add, add_sub_cancel_left,
      abs_of_nonneg (Nat.cast_nonneg _)]
    exact_mod_cast Nat.sub_le 1 _) ha hb

-- `Stability1_9_secB.tex:95-100`, `\label{queueing eq 1 scaled}`.
/-- Norm-scaled continuous-time queueing flow equation for `scaledQueue` when `1 ≤ ‖x‖`. -/
theorem scaledQueue_eq_scaled {x : MulticlassState L} (hx : 1 ≤ multiclassNorm x)
    (ω : QueueingSampleSpace L) {t : ℝ} (ht : 0 ≤ t) (c : NetworkClass L) :
    scaledQueue net x ω t c =
      scaledQueue net x ω 0 c +
        linearInterpolate (fun k ↦ (exogArrivals net ω c k : ℝ))
          ((multiclassNorm x : ℝ) * t) / (multiclassNorm x : ℝ) +
        (∑ kl : NetworkClass L,
          linearInterpolate (fun m ↦ (cumRouting net ω kl c m : ℝ))
            ((multiclassNorm x : ℝ) * scaledService net x ω t kl) / (multiclassNorm x : ℝ)) -
        scaledService net x ω t c := by
  let N := multiclassNorm x; have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (by omega)
  have hcont : contQueue net x ω ((N : ℝ) * t) c =
      (queueLength net x ω 0 c : ℝ) +
        linearInterpolate (fun k ↦ (exogArrivals net ω c k : ℝ)) ((N : ℝ) * t) +
        (∑ kl : NetworkClass L,
          linearInterpolate (fun m ↦ (cumRouting net ω kl c m : ℝ))
            (contService net x ω ((N : ℝ) * t) kl)) -
        contService net x ω ((N : ℝ) * t) c := by
    rw [contQueue_def, funext fun k ↦ queueing_eq_one net x ω k c, linearInterpolate_sub,
      linearInterpolate_add, linearInterpolate_add, linearInterpolate_const,
      linearInterpolate_finset_sum]
    congr 2; refine Finset.sum_congr rfl fun kl _ ↦ ?_; rw [contService_def]
    exact linearInterpolate_comp_nat (fun k ↦ serviceCount_succ_eq_or net x ω k kl)
      (fun m ↦ (cumRouting net ω kl c m : ℝ)) (mul_nonneg hN_pos.le ht)
  have hST (kl : NetworkClass L) :
      (multiclassNorm x : ℝ) * scaledService net x ω t kl =
        contService net x ω ((N : ℝ) * t) kl := by
    rw [scaledService_def, max_eq_left hx, mul_inv_cancel_left₀ hN_pos.ne']
  simp_rw [hST]
  rw [scaledQueue_def, scaledQueue_at_zero, scaledService_def, max_eq_left hx, hcont,
    ← queueLength_at_zero net x ω c]
  simp only [div_eq_inv_mul, ← Finset.mul_sum, N]; ring

private lemma scaledQueue_stieltjesIntegral_le {x : MulticlassState L} (hx : 1 ≤ multiclassNorm x)
    (ω : QueueingSampleSpace L) (i : Fin L) (m : ℕ) :
    let μ := nonnegStieltjesMeasure (fun t ↦ fluidIdleTime (scaledService net x ω) t i)
      (monotoneOn_fluidIdleTime_scaledService net hx ω i)
      (fun _ hs _ ht ↦ abs_fluidIdleTime_scaledService_sub_le net hx ω hs ht i)
    (0 ≤ ∫ t in Ioc 0 (m : ℝ), scaledQueue net x ω t (i, 0) ∂μ) ∧
      ∫ t in Ioc 0 (m : ℝ), scaledQueue net x ω t (i, 0) ∂μ ≤ (m : ℝ) / (multiclassNorm x : ℝ) := by
  intro μ
  let N := multiclassNorm x; have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (by omega)
  let f : ℝ → ℝ := fun t ↦ scaledQueue net x ω t (i, 0)
  have hf_cont : ContinuousOn f (Ici 0) :=
    continuousOn_Ici_of_lipschitz zero_le_one fun s hs t ht ↦ by
      simpa only [one_mul] using abs_scaledQueue_sub_le net x ω hs ht (i, 0)
  have hf_int {a b : ℝ} (ha : 0 ≤ a) : IntegrableOn f (Ioc a b) μ :=
    ((hf_cont.mono (fun u (hu : u ∈ Icc a b) ↦ ha.trans hu.1)).integrableOn_Icc (μ := μ)).mono_set
      Ioc_subset_Icc_self
  refine ⟨setIntegral_nonneg measurableSet_Ioc fun t ht ↦
    scaledQueue_nonneg net x ω ht.1.le (i, 0), ?_⟩
  have hpart (K : ℕ) :
      ∫ t in Ioc 0 ((K : ℝ) / (N : ℝ)), f t ∂μ =
        ∑ k ∈ Finset.range K,
          ∫ t in Ioc ((k : ℝ) / (N : ℝ)) (((k + 1 : ℕ) : ℝ) / (N : ℝ)), f t ∂μ := by
    induction K with
    | zero => simp
    | succ K ih =>
      have ha : (0 : ℝ) ≤ (K : ℝ) / (N : ℝ) := by positivity
      have hab := div_le_div_of_nonneg_right (Nat.cast_le.mpr (Nat.le_succ K)) hN_pos.le
      rw [← Ioc_union_Ioc_eq_Ioc ha hab,
        setIntegral_union (Ioc_disjoint_Ioc_of_le le_rfl) measurableSet_Ioc (hf_int le_rfl)
          (hf_int ha), ih, Finset.sum_range_succ]
  have hsub (k : ℕ) :
      ∫ t in Ioc ((k : ℝ) / (N : ℝ)) (((k + 1 : ℕ) : ℝ) / (N : ℝ)), f t ∂μ ≤ 1 / (N : ℝ) ^ 2 := by
    let a := (k : ℝ) / (N : ℝ); let b := ((k + 1 : ℕ) : ℝ) / (N : ℝ)
    have ha : 0 ≤ a := by positivity
    have hab : a ≤ b := div_le_div_of_nonneg_right (Nat.cast_le.mpr (Nat.le_succ k)) hN_pos.le
    have heval_I (r : ℕ) :
        fluidIdleTime (scaledService net x ω) ((r : ℝ) / (N : ℝ)) i =
          (stationIdleTime net x ω r i : ℝ) / (N : ℝ) := by
      rw [fluidIdleTime_scaledService_eq net hx ω _ i, max_eq_left hx,
        mul_div_cancel₀ _ hN_pos.ne', linearInterpolate_natCast, div_eq_inv_mul]
    let dI := stationIdleTime net x ω (k + 1) i - stationIdleTime net x ω k i
    have hdI_le : dI ≤ 1 := by
      dsimp only [dI]; rw [stationIdleTime_succ net x ω k i, Nat.add_sub_cancel_left]
      exact Nat.sub_le 1 _
    have hmeas_J : μ (Ioc a b) = ENNReal.ofReal ((dI : ℝ) / (N : ℝ)) := by
      rw [nonnegStieltjesMeasure_Ioc _ _ ha hab, heval_I (k + 1), heval_I k, ← sub_div,
        ← Nat.cast_sub ((queueing_eq_four net x ω i).2 (Nat.le_succ k))]
    let qk := queueLength net x ω k (i, 0)
    have hfa : f a = (qk : ℝ) / (N : ℝ) := by
      dsimp [f, a, qk]
      rw [scaledQueue_def, contQueue_def, max_eq_left hx, mul_div_cancel₀ _ hN_pos.ne',
        linearInterpolate_natCast, div_eq_inv_mul]
    have hf_le : ∀ t ∈ Ioc a b, f t ≤ ((qk : ℝ) + 1) / (N : ℝ) := fun t ht ↦ by
      have hlip := abs_scaledQueue_sub_le net x ω ha (ha.trans ht.1.le) (i, 0)
      change |f t - f a| ≤ |t - a| at hlip
      rw [abs_of_nonneg (sub_nonneg.mpr ht.1.le)] at hlip
      have hba : b - a = 1 / (N : ℝ) := by dsimp [a, b]; rw [Nat.cast_add, Nat.cast_one]; ring
      have := le_abs_self (f t - f a); rw [add_div]; linarith [ht.2]
    have hqdI : (qk : ℝ) * (dI : ℝ) = 0 := by
      exact_mod_cast queueLength_mul_idleTime_diff_eq_zero net x ω k i 0
    calc ∫ t in Ioc a b, f t ∂μ
        ≤ ∫ _ in Ioc a b, (((qk : ℝ) + 1) / (N : ℝ)) ∂μ :=
            setIntegral_mono_on (hf_int ha) (integrableOn_const (by rw [hmeas_J]; simp))
              measurableSet_Ioc hf_le
      _ = ((dI : ℝ) / (N : ℝ)) * (((qk : ℝ) + 1) / (N : ℝ)) := by
            rw [setIntegral_const, smul_eq_mul, Measure.real_def, hmeas_J,
              ENNReal.toReal_ofReal (by positivity)]
      _ = (dI : ℝ) / (N : ℝ) ^ 2 := by
            have : (dI : ℝ) * ((qk : ℝ) + 1) = (qk : ℝ) * (dI : ℝ) + (dI : ℝ) := by ring
            rw [div_mul_div_comm, this, hqdI, zero_add, sq]
      _ ≤ 1 / (N : ℝ) ^ 2 :=
            div_le_div_of_nonneg_right (by exact_mod_cast hdI_le) (by positivity)
  change ∫ t in Ioc 0 (m : ℝ), f t ∂μ ≤ (m : ℝ) / (N : ℝ)
  rw [show (m : ℝ) = ((m * N : ℕ) : ℝ) / (N : ℝ) by
    rw [Nat.cast_mul, mul_div_cancel_right₀ _ hN_pos.ne'], hpart (m * N)]
  exact (Finset.sum_le_sum fun k _ ↦ hsub k).trans_eq
    (by rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one_div, sq, div_div])

end ScaledNormGeOne

private lemma tendstoUniformlyOn_const_real (g : ℝ → ℝ) (s : Set ℝ) :
    TendstoUniformlyOn (fun _ : ℕ ↦ g) g atTop s :=
  Metric.tendstoUniformlyOn_iff.mpr fun _ hε ↦ Eventually.of_forall fun _ _ _ ↦ by simpa using hε

private lemma tendstoUniformlyOn_add_real {F₁ F₂ : ℕ → ℝ → ℝ} {g₁ g₂ : ℝ → ℝ} {s : Set ℝ}
    (h₁ : TendstoUniformlyOn F₁ g₁ atTop s) (h₂ : TendstoUniformlyOn F₂ g₂ atTop s) :
    TendstoUniformlyOn (fun n t ↦ F₁ n t + F₂ n t) (fun t ↦ g₁ t + g₂ t) atTop s :=
  Metric.tendstoUniformlyOn_iff.mpr fun ε hε ↦ by
    filter_upwards [Metric.tendstoUniformlyOn_iff.mp h₁ (ε / 2) (half_pos hε),
      Metric.tendstoUniformlyOn_iff.mp h₂ (ε / 2) (half_pos hε)] with n hn₁ hn₂ t ht
    have d₁ := hn₁ t ht; have d₂ := hn₂ t ht; rw [Real.dist_eq] at d₁ d₂ ⊢
    exact (show |(g₁ t + g₂ t) - (F₁ n t + F₂ n t)| ≤ |g₁ t - F₁ n t| + |g₂ t - F₂ n t| by
      rw [show (g₁ t + g₂ t) - (F₁ n t + F₂ n t) = (g₁ t - F₁ n t) + (g₂ t - F₂ n t) by ring]
      exact abs_add_le _ _).trans_lt (by linarith)

private lemma tendstoUniformlyOn_neg_real {F : ℕ → ℝ → ℝ} {g : ℝ → ℝ} {s : Set ℝ}
    (h : TendstoUniformlyOn F g atTop s) :
    TendstoUniformlyOn (fun n t ↦ -F n t) (fun t ↦ -g t) atTop s :=
  Metric.tendstoUniformlyOn_iff.mpr fun ε hε ↦
    (Metric.tendstoUniformlyOn_iff.mp h ε hε).mono fun n hn t ht ↦ by
      simpa only [Real.dist_eq, neg_sub_neg, abs_sub_comm] using hn t ht

private lemma tendstoUniformlyOn_sub_real {F₁ F₂ : ℕ → ℝ → ℝ} {g₁ g₂ : ℝ → ℝ} {s : Set ℝ}
    (h₁ : TendstoUniformlyOn F₁ g₁ atTop s) (h₂ : TendstoUniformlyOn F₂ g₂ atTop s) :
    TendstoUniformlyOn (fun n t ↦ F₁ n t - F₂ n t) (fun t ↦ g₁ t - g₂ t) atTop s := by
  simpa only [sub_eq_add_neg] using tendstoUniformlyOn_add_real h₁ (tendstoUniformlyOn_neg_real h₂)

private lemma tendstoUniformlyOn_sum_real {ι : Type*} (s_fin : Finset ι) {F : ι → ℕ → ℝ → ℝ}
    {g : ι → ℝ → ℝ} {s : Set ℝ} (h : ∀ i ∈ s_fin, TendstoUniformlyOn (F i) (g i) atTop s) :
    TendstoUniformlyOn (fun n t ↦ ∑ i ∈ s_fin, F i n t) (fun t ↦ ∑ i ∈ s_fin, g i t) atTop s := by
  classical
  induction s_fin using Finset.induction_on with
  | empty => simpa using tendstoUniformlyOn_const_real (fun _ ↦ 0) s
  | insert a s_fin ha ih =>
    simp_rw [Finset.sum_insert ha]
    exact tendstoUniformlyOn_add_real (h a (Finset.mem_insert_self a s_fin))
      (ih fun i hi ↦ h i (Finset.mem_insert_of_mem hi))

private lemma tendsto_sum_finset_real {ι : Type*} (s_fin : Finset ι) {F : ι → ℕ → ℝ} {g : ι → ℝ}
    (h : ∀ i ∈ s_fin, Tendsto (F i) atTop (𝓝 (g i))) :
    Tendsto (fun n ↦ ∑ i ∈ s_fin, F i n) atTop (𝓝 (∑ i ∈ s_fin, g i)) := by
  classical
  induction s_fin using Finset.induction_on with
  | empty => simp
  | insert a s_fin ha ih =>
    simp_rw [Finset.sum_insert ha]
    exact (h a (Finset.mem_insert_self a s_fin)).add
      (ih fun i hi ↦ h i (Finset.mem_insert_of_mem hi))

private lemma tendstoUniformlyOn_scaled_along {g : ℕ → ℕ} (hg : Monotone g) {a : ℝ} (ha : 0 ≤ a)
    (hlim : Tendsto (fun k : ℕ ↦ (g k : ℝ) / (k : ℝ)) atTop (𝓝 a)) {N : ℕ → ℕ}
    (hN : Tendsto N atTop atTop) (m : ℕ) :
    TendstoUniformlyOn (fun n u ↦ linearInterpolate (fun k ↦ (g k : ℝ)) ((N n : ℝ) * u) / (N n : ℝ))
      (fun u ↦ a * u) atTop (Icc 0 (m : ℝ)) := by
  have h1 := tendstoUniformlyOn_scaled_monotone
    (monotoneOn_linearInterpolate fun x y hxy ↦ Nat.cast_le.mpr (hg hxy))
    (fun u hu ↦ linearInterpolate_nonneg (fun _ ↦ Nat.cast_nonneg _) hu) ha
    (by simpa only [linearInterpolate_natCast] using hlim) m
  exact Metric.tendstoUniformlyOn_iff.mpr fun ε hε ↦
    hN.eventually (Metric.tendstoUniformlyOn_iff.mp h1 ε hε)

private lemma exists_subseq_scaledService_limit {L : ℕ} [NeZero L] (net : RingNetwork L)
    (z : ℕ → MulticlassState L) (ω : QueueingSampleSpace L) :
    ∃ (φ₂ : ℕ → ℕ) (Tbar : ℝ → NetworkClass L → ℝ), StrictMono φ₂ ∧
      ∀ (m : ℕ) (c : NetworkClass L),
        TendstoUniformlyOn (fun n t ↦ scaledService net (z (φ₂ n)) ω t c)
          (fun t ↦ Tbar t c) atTop (Icc 0 (m : ℝ)) := by
  let w : ℕ → ℝ → NetworkClass L → ℝ := fun n t c ↦ scaledService net (z n) ω (max 0 t) c
  have hw_lip (n : ℕ) : LipschitzWith 1 (w n) := LipschitzWith.of_dist_le_mul fun t s ↦ by
    rw [NNReal.coe_one, one_mul, dist_pi_le_iff dist_nonneg]; intro c
    rw [Real.dist_eq, Real.dist_eq]
    exact (abs_scaledService_sub_le net (z n) ω (le_max_left 0 s) (le_max_left 0 t) c).trans
      (abs_max_zero_sub_le s t)
  let G : ℕ → C(ℝ, NetworkClass L → ℝ) := fun n ↦ ⟨w n, (hw_lip n).continuous⟩
  have hG_equi : Equicontinuous (fun n ↦ ⇑(G n)) := fun t ↦
    Metric.equicontinuousAt_iff.mpr fun ε hε ↦ ⟨ε, hε, fun s hs n ↦ by
      have hd := (hw_lip n).dist_le_mul t s
      rw [NNReal.coe_one, one_mul] at hd; rw [dist_comm] at hs; exact hd.trans_lt hs⟩
  have hG_pt (t : ℝ) : ∃ K : Set (NetworkClass L → ℝ), IsCompact K ∧ ∀ n, G n t ∈ K :=
    ⟨Set.univ.pi fun _ : NetworkClass L ↦ Icc 0 (max 0 t),
     isCompact_univ_pi fun _ ↦ isCompact_Icc,
     fun n c _ ↦ ⟨scaledService_nonneg net (z n) ω (le_max_left 0 t) c, by
       have hlip := abs_scaledService_sub_le net (z n) ω le_rfl (le_max_left 0 t) c
       rwa [scaledService_at_zero, sub_zero, sub_zero,
         abs_of_nonneg (scaledService_nonneg net (z n) ω (le_max_left 0 t) c),
         abs_of_nonneg (le_max_left 0 t)] at hlip⟩⟩
  obtain ⟨g, -, φ₂, hφ₂, hG_lim⟩ :=
    (ArzelaAscoli.isCompact_closure_range_of_equicontinuous (f := G) hG_equi hG_pt).tendsto_subseq
      (fun n ↦ subset_closure (mem_range_self n))
  have hG_loc := tendstoLocallyUniformly_iff_forall_isCompact.mp
    (ContinuousMap.tendsto_iff_tendstoLocallyUniformly.mp hG_lim)
  refine ⟨φ₂, fun t c ↦ g t c, hφ₂, fun m c ↦ Metric.tendstoUniformlyOn_iff.mpr fun ε hε ↦ ?_⟩
  filter_upwards [Metric.tendstoUniformlyOn_iff.mp (hG_loc (Icc 0 (m : ℝ)) isCompact_Icc) ε hε]
    with n hn t ht
  have heq : G (φ₂ n) t c = scaledService net (z (φ₂ n)) ω t c := by
    change scaledService net (z (φ₂ n)) ω (max 0 t) c = _; rw [max_eq_right ht.1]
  rw [← heq]; exact (dist_le_pi_dist (g t) (G (φ₂ n) t) c).trans_lt (hn t ht)

private lemma tendsto_sSup_max_classL1Norm {L : ℕ} {F G : ℕ → ℝ → NetworkClass L → ℝ}
    {f g : ℝ → NetworkClass L → ℝ} (m : ℕ)
    (hF : ∀ c, TendstoUniformlyOn (fun n t ↦ F n t c) (fun t ↦ f t c) atTop (Icc 0 (m : ℝ)))
    (hG : ∀ c, TendstoUniformlyOn (fun n t ↦ G n t c) (fun t ↦ g t c) atTop (Icc 0 (m : ℝ))) :
    Tendsto (fun n ↦ sSup ((fun t : ℝ ↦ max (classL1Norm (F n t - f t))
      (classL1Norm (G n t - g t))) '' Icc 0 (m : ℝ))) atTop (𝓝 0) :=
  Metric.tendsto_nhds.mpr fun ε hε ↦ by
    let Kcard : ℝ := Fintype.card (NetworkClass L); let δ := ε / (2 * (Kcard + 1))
    have hKcard_nn : 0 ≤ Kcard := Nat.cast_nonneg _; have hδ : 0 < δ := div_pos hε (by positivity)
    filter_upwards [eventually_all.mpr fun c ↦ Metric.tendstoUniformlyOn_iff.mp (hF c) δ hδ,
      eventually_all.mpr fun c ↦ Metric.tendstoUniformlyOn_iff.mp (hG c) δ hδ] with n hnF hnG
    let D : ℝ → ℝ := fun t ↦ max (classL1Norm (F n t - f t)) (classL1Norm (G n t - g t))
    have hL1 {U : ℝ → NetworkClass L → ℝ} {u : ℝ → NetworkClass L → ℝ}
        (hU : ∀ c, ∀ x ∈ Icc 0 (m : ℝ), dist (u x c) (U x c) < δ)
        {t : ℝ} (ht : t ∈ Icc (0 : ℝ) (m : ℝ)) : classL1Norm (U t - u t) ≤ Kcard * δ := by
      rw [classL1Norm_def]; refine (Finset.sum_le_sum (g := fun _ ↦ δ) fun c _ ↦ ?_).trans_eq ?_
      · have hc := hU c t ht; rw [Real.dist_eq, abs_sub_comm] at hc; exact hc.le
      · rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    have hD_bdd : ∀ t ∈ Icc (0 : ℝ) (m : ℝ), D t ≤ Kcard * δ :=
      fun t ht ↦ max_le (hL1 hnF ht) (hL1 hnG ht)
    have himg_ne : (D '' Icc 0 (m : ℝ)).Nonempty := ⟨D 0, ⟨0, ⟨le_rfl, Nat.cast_nonneg m⟩, rfl⟩⟩
    have himg_bdd : BddAbove (D '' Icc 0 (m : ℝ)) :=
      ⟨Kcard * δ, by rintro _ ⟨t, ht, rfl⟩; exact hD_bdd t ht⟩
    have hsSup_nn : 0 ≤ sSup (D '' Icc 0 (m : ℝ)) :=
      (le_max_of_le_left (classL1Norm_nonneg _)).trans
        (le_csSup himg_bdd ⟨0, ⟨le_rfl, Nat.cast_nonneg m⟩, rfl⟩)
    have hlt : Kcard * δ < ε := by
      dsimp [δ]; rw [mul_div_assoc', div_lt_iff₀ (by positivity)]; nlinarith
    rw [Real.dist_eq, sub_zero, abs_of_nonneg hsSup_nn]
    exact (csSup_le himg_ne fun _ ⟨t, ht, hEq⟩ ↦ hEq ▸ hD_bdd t ht).trans_lt hlt

-- `Stability1_9_sec5.tex:201-216` (`\label{Thm: main thm convergence fluid limit}`),
-- proved in `Stability1_9_secB.tex:80-185`.
/-- **Fluid limit convergence**: almost-sure subsequential uniform-on-compacts convergence of
`(SQ^{x'_n}, ST^{x'_n})` to a normalized fluid model solution `(Q̄, T̄)`. -/
theorem convergence_to_fluid_limit {L : ℕ} [NeZero L] (net : RingNetwork L) :
    ∃ Ω' : Set (QueueingSampleSpace L),
      MeasurableSet Ω' ∧ queueingMeasure L Ω' = 1 ∧
      ∀ (x' : ℕ → MulticlassState L), Tendsto (fun n ↦ multiclassNorm (x' n)) atTop atTop →
        ∀ ω ∈ Ω', ∃ (φ : ℕ → ℕ) (Qbar Tbar : ℝ → NetworkClass L → ℝ),
          StrictMono φ ∧
          (∀ m : ℕ, Tendsto (fun n ↦ sSup ((fun t : ℝ ↦
            max (classL1Norm (scaledQueue net (x' (φ n)) ω t - Qbar t))
              (classL1Norm (scaledService net (x' (φ n)) ω t - Tbar t))) '' Icc 0 (m : ℝ)))
            atTop (𝓝 0)) ∧
          IsFluidModelSolution net Qbar Tbar ∧ classL1Norm (Qbar 0) = 1 := by
  let P : QueueingSampleSpace L → Prop := fun ω ↦
    (∀ c : NetworkClass L,
      Tendsto (fun n : ℕ ↦ (exogArrivals net ω c n : ℝ) / (n : ℝ)) atTop
        (𝓝 (fluidArrivalVec net c))) ∧
    (∀ kl c : NetworkClass L,
      Tendsto (fun n : ℕ ↦ (cumRouting net ω kl c n : ℝ) / (n : ℝ)) atTop
        (𝓝 (routingMatrix net kl c)))
  have hae : ∀ᵐ ω ∂queueingMeasure L, P ω := ae_slln_exogArrivals_and_cumRouting net
  let N_null := toMeasurable (queueingMeasure L) {ω | ¬ P ω}
  have hN_meas : MeasurableSet N_null := measurableSet_toMeasurable _ _
  have hN_zero : queueingMeasure L N_null = 0 :=
    (measure_toMeasurable _).trans (ae_iff.mp hae)
  have hΩ_meas : MeasurableSet N_nullᶜ := hN_meas.compl
  have hΩ_one : queueingMeasure L N_nullᶜ = 1 := by
    have hsum := measure_add_measure_compl hN_meas (μ := queueingMeasure L)
    rw [hN_zero, zero_add, measure_univ] at hsum
    exact hsum
  refine ⟨N_nullᶜ, hΩ_meas, hΩ_one, fun x' hx' ω hω_mem ↦ ?_⟩
  have hω : P ω := by
    by_contra hnot
    exact hω_mem (subset_toMeasurable (queueingMeasure L) {ω | ¬ P ω} hnot)
  obtain ⟨n₀, hn₀⟩ := Filter.eventually_atTop.mp (hx'.eventually_ge_atTop 1)
  let y : ℕ → MulticlassState L := fun n ↦ x' (n + n₀)
  have hy_ge1 (n : ℕ) : 1 ≤ multiclassNorm (y n) := hn₀ (n + n₀) (Nat.le_add_left n₀ n)
  have hy_top : Tendsto (fun n ↦ multiclassNorm (y n)) atTop atTop :=
    hx'.comp (tendsto_add_atTop_nat n₀)
  have hy0_mem (n : ℕ) :
      scaledQueue net (y n) ω 0 ∈ Set.univ.pi fun _ : NetworkClass L ↦ Icc (0 : ℝ) 1 :=
    fun c _ ↦ ⟨scaledQueue_nonneg net (y n) ω le_rfl c, by
      have h1 := (abs_apply_le_classL1Norm (scaledQueue net (y n) ω 0) c).trans
        (classL1Norm_scaledQueue_zero_le_one net (y n) ω)
      rwa [abs_of_nonneg (scaledQueue_nonneg net (y n) ω le_rfl c)] at h1⟩
  obtain ⟨q₀, _, φ₁, hφ₁, hq₀_lim⟩ :=
    (isCompact_univ_pi fun _ : NetworkClass L ↦ isCompact_Icc).tendsto_subseq hy0_mem
  have hq₀_norm : classL1Norm q₀ = 1 := by
    have hnorm_lim := (continuous_classL1Norm L).continuousAt.tendsto.comp hq₀_lim
    rw [show ((classL1Norm (L := L)) ∘ ((fun n ↦ scaledQueue net (y n) ω 0) ∘ φ₁)) = fun _ ↦ 1 from
      funext fun n ↦ classL1Norm_scaledQueue_zero_eq_one net (hy_ge1 (φ₁ n)) ω] at hnorm_lim
    exact tendsto_nhds_unique hnorm_lim tendsto_const_nhds
  obtain ⟨φ₂, Tbar, hφ₂, hT_unif⟩ := exists_subseq_scaledService_limit net (fun n ↦ y (φ₁ n)) ω
  let φ : ℕ → ℕ := fun n ↦ φ₁ (φ₂ n) + n₀
  let xn : ℕ → MulticlassState L := fun n ↦ x' (φ n)
  let Qbar : ℝ → NetworkClass L → ℝ :=
    fun t ↦ q₀ + t • fluidArrivalVec net - ((1 - (routingMatrix net)ᵀ) *ᵥ Tbar t)
  have hN_ge1 (n : ℕ) : 1 ≤ multiclassNorm (xn n) := hy_ge1 (φ₁ (φ₂ n))
  have hN_top : Tendsto (fun n ↦ multiclassNorm (xn n)) atTop atTop :=
    hy_top.comp (hφ₁.comp hφ₂).tendsto_atTop
  have hT_pt {t : ℝ} (ht : 0 ≤ t) (c : NetworkClass L) :
      Tendsto (fun n ↦ scaledService net (xn n) ω t c) atTop (𝓝 (Tbar t c)) := by
    obtain ⟨m, hm⟩ := exists_nat_ge t; exact (hT_unif m c).tendsto_at ⟨ht, hm⟩
  have hTbar_zero : Tbar 0 = 0 := funext fun c ↦ by
    have h0 := hT_pt le_rfl c; simp only [scaledService_at_zero] at h0
    exact tendsto_nhds_unique h0 tendsto_const_nhds
  have hQbar0 : Qbar 0 = q₀ := by simp [Qbar, hTbar_zero]
  have hTbar_mono : ∀ s ≥ 0, ∀ t ≥ 0, s ≤ t → ∀ c, Tbar s c ≤ Tbar t c := fun s hs t ht hst c ↦
    le_of_tendsto_of_tendsto (hT_pt hs c) (hT_pt ht c)
      (Eventually.of_forall fun n ↦ monotoneOn_scaledService net (xn n) ω c hs ht hst)
  have hTbar_lip : ∀ s ≥ 0, ∀ t ≥ 0, ∀ c, |Tbar t c - Tbar s c| ≤ |t - s| := fun s hs t ht c ↦
    le_of_tendsto (((hT_pt ht c).sub (hT_pt hs c)).abs)
      (Eventually.of_forall fun n ↦ abs_scaledService_sub_le net (xn n) ω hs ht c)
  have hQ_unif (m : ℕ) (c : NetworkClass L) :
      TendstoUniformlyOn (fun n t ↦ scaledQueue net (xn n) ω t c)
        (fun t ↦ Qbar t c) atTop (Icc 0 (m : ℝ)) := by
    have h0_unif : TendstoUniformlyOn (fun n (_ : ℝ) ↦ scaledQueue net (xn n) ω 0 c)
        (fun _ ↦ q₀ c) atTop (Icc 0 (m : ℝ)) := Metric.tendstoUniformlyOn_iff.mpr fun ε hε ↦ by
      filter_upwards [Metric.tendsto_nhds.mp
        (((continuous_apply c).tendsto q₀).comp (hq₀_lim.comp hφ₂.tendsto_atTop)) ε hε]
        with n hn _ _; rwa [dist_comm]
    have hexog_unif := tendstoUniformlyOn_scaled_along (monotone_exogArrivals net ω c)
      (fluidArrivalVec_nonneg net c) (hω.1 c) hN_top m
    have hrout_unif (kl : NetworkClass L) :
        TendstoUniformlyOn (fun n t ↦
          linearInterpolate (fun k ↦ (cumRouting net ω kl c k : ℝ))
            ((multiclassNorm (xn n) : ℝ) * scaledService net (xn n) ω t kl) /
            (multiclassNorm (xn n) : ℝ))
          (fun t ↦ routingMatrix net kl c * Tbar t kl) atTop (Icc 0 (m : ℝ)) := by
      refine uoc_convergence_comp m (fun n s hs t ht ↦ ?_)
        (fun n t ht ↦ scaledService_nonneg net (xn n) ω ht kl)
        (fun s hs t ht ↦ hTbar_lip s hs t ht kl)
        (fun s hs t ht hst ↦ hTbar_mono s hs t ht hst kl)
        (congrFun hTbar_zero kl)
        (tendstoUniformlyOn_scaled_along (monotone_cumRouting net ω kl c)
          (routingMatrix_nonneg net kl c) (hω.2 kl c) hN_top m) (hT_unif m kl)
      have hmax := max_eq_left (hN_ge1 n); simp only [div_eq_inv_mul]
      have hsc := norm_scale_lipschitz
        (g := linearInterpolate fun k ↦ (cumRouting net ω kl c k : ℝ))
        (fun a ha b hb ↦ by
          simpa only [one_mul] using abs_linearInterpolate_sub_le (C := 1) (fun k ↦ by
            rw [cumRouting_succ, Nat.cast_add, add_sub_cancel_left,
              abs_of_nonneg (Nat.cast_nonneg _)]
            exact_mod_cast routingVec_le_one net ω kl k c) ha hb)
        (multiclassNorm (xn n)) hs ht
      rwa [hmax] at hsc
    have hcomb := tendstoUniformlyOn_sub_real
      (tendstoUniformlyOn_add_real (tendstoUniformlyOn_add_real h0_unif hexog_unif)
        (tendstoUniformlyOn_sum_real Finset.univ fun kl _ ↦ hrout_unif kl)) (hT_unif m c)
    rw [show (fun t ↦ Qbar t c) = fun t ↦ q₀ c + fluidArrivalVec net c * t +
        (∑ kl : NetworkClass L, routingMatrix net kl c * Tbar t kl) - Tbar t c by
      ext t; simp only [Qbar, Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
        Matrix.sub_mulVec, Matrix.one_mulVec, Matrix.mulVec, dotProduct, Matrix.transpose_apply]
      ring]
    exact hcomb.congr
      (Eventually.of_forall fun n t ht ↦ (scaledQueue_eq_scaled net (hN_ge1 n) ω ht.1 c).symm)
  have hQ_pt {t : ℝ} (ht : 0 ≤ t) (c : NetworkClass L) :
      Tendsto (fun n ↦ scaledQueue net (xn n) ω t c) atTop (𝓝 (Qbar t c)) := by
    obtain ⟨m, hm⟩ := exists_nat_ge t; exact (hQ_unif m c).tendsto_at ⟨ht, hm⟩
  have hQbar_nonneg : ∀ t ≥ 0, ∀ c, 0 ≤ Qbar t c := fun t ht c ↦
    ge_of_tendsto (hQ_pt ht c) (Eventually.of_forall fun n ↦ scaledQueue_nonneg net (xn n) ω ht c)
  have hQbar_lip : ∀ s ≥ 0, ∀ t ≥ 0, ∀ c, |Qbar t c - Qbar s c| ≤ |t - s| := fun s hs t ht c ↦
    le_of_tendsto (((hQ_pt ht c).sub (hQ_pt hs c)).abs)
      (Eventually.of_forall fun n ↦ abs_scaledQueue_sub_le net (xn n) ω hs ht c)
  have hI_pt {u : ℝ} (hu : 0 ≤ u) (i : Fin L) :
      Tendsto (fun n ↦ fluidIdleTime (scaledService net (xn n) ω) u i) atTop
        (𝓝 (fluidIdleTime Tbar u i)) := by
    simp_rw [fluidIdleTime_eq_sub_sum]
    exact tendsto_const_nhds.sub (tendsto_sum_finset_real _ fun j _ ↦ hT_pt hu (i, j))
  have hIbar_mono : ∀ s ≥ 0, ∀ t ≥ 0, s ≤ t → ∀ i : Fin L,
      fluidIdleTime Tbar s i ≤ fluidIdleTime Tbar t i :=
    fun s hs t ht hst i ↦ le_of_tendsto_of_tendsto (hI_pt hs i) (hI_pt ht i)
      (Eventually.of_forall fun n ↦
        monotoneOn_fluidIdleTime_scaledService net (hN_ge1 n) ω i hs ht hst)
  have hQbar_succ : ∀ t ≥ 0, ∀ i j : Fin L, Qbar t (i, j.succ) = 0 := fun t ht i j ↦ by
    have hsq_le (n : ℕ) :
        scaledQueue net (xn n) ω t (i, j.succ) ≤ (multiclassNorm (xn n) : ℝ)⁻¹ := by
      rw [scaledQueue_def, contQueue_def, max_eq_left (hN_ge1 n)]
      refine mul_le_of_le_one_right (by positivity) ?_
      have hnn := linearInterpolate_nonneg
        (f := fun k ↦ 1 - (queueLength net (xn n) ω k (i, j.succ) : ℝ))
        (fun k ↦ sub_nonneg.mpr (by
          rw [queueLength_def]
          exact_mod_cast multiclassQueue_succ_le_one _ i j))
        (mul_nonneg (Nat.cast_nonneg (multiclassNorm (xn n))) ht)
      rw [linearInterpolate_sub, linearInterpolate_const] at hnn; linarith
    exact tendsto_nhds_unique (hQ_pt ht (i, j.succ))
      (squeeze_zero (fun n ↦ scaledQueue_nonneg net (xn n) ω ht (i, j.succ)) hsq_le
        (tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_iff.mpr hN_top)))
  have hsol : IsFluidModelSolution net Qbar Tbar :=
    { queue_eq := fun _ _ ↦ by rw [hQbar0]
      Qbar_nonneg := hQbar_nonneg, Qbar_lipschitz := hQbar_lip
      Tbar_mono := hTbar_mono, Tbar_lipschitz := hTbar_lip
      Tbar_zero := hTbar_zero, Ibar_mono := hIbar_mono
      work_conserving := fun i hmono_i hcont_i ↦ by
        have hg_mono : MonotoneOn (fun t ↦ fluidIdleTime Tbar t i) (Ici 0) :=
          fun s hs t ht hst ↦ hIbar_mono s hs t ht hst i
        have hg_lip :
            ∀ s ≥ 0, ∀ t ≥ 0, |fluidIdleTime Tbar t i - fluidIdleTime Tbar s i| ≤ |t - s| :=
          fun s hs t ht ↦ le_of_tendsto (((hI_pt ht i).sub (hI_pt hs i)).abs)
            (Eventually.of_forall fun n ↦
              abs_fluidIdleTime_scaledService_sub_le net (hN_ge1 n) ω hs ht i)
        refine lintegral_Ioi_eq_zero_of_forall_nat_setIntegral_eq_zero
          (fun t ht ↦ hQbar_nonneg t ht (i, 0)) (fun s hs t ht ↦ hQbar_lip s hs t ht (i, 0))
          hmono_i hcont_i fun m ↦ ?_
        have hI_unif :
            TendstoUniformlyOn (fun n t ↦ fluidIdleTime (scaledService net (xn n) ω) t i)
              (fun t ↦ fluidIdleTime Tbar t i) atTop (Icc 0 (m : ℝ)) := by
          simp_rw [fluidIdleTime_eq_sub_sum]
          exact tendstoUniformlyOn_sub_real (tendstoUniformlyOn_const_real id _)
            (tendstoUniformlyOn_sum_real Finset.univ fun j _ ↦ hT_unif m (i, j))
        have hint_conv := uoc_convergence_stieltjesIntegral m
          (fun n s hs t ht ↦ abs_scaledQueue_sub_le net (xn n) ω hs ht (i, 0))
          (fun s hs t ht ↦ hQbar_lip s hs t ht (i, 0))
          (fun n ↦ monotoneOn_fluidIdleTime_scaledService net (hN_ge1 n) ω i)
          (fun n s hs t ht ↦ abs_fluidIdleTime_scaledService_sub_le net (hN_ge1 n) ω hs ht i)
          hg_mono hg_lip (hQ_unif m (i, 0)) hI_unif
        have hmeas_eq :
            nonnegStieltjesMeasure (fun t ↦ fluidIdleTime Tbar t i) hg_mono hg_lip =
              (stieltjesOfMonotoneContinuous (fun u ↦ fluidIdleTime Tbar (max 0 u) i)
                hmono_i hcont_i).measure :=
          nonnegStieltjesMeasure_eq_measure _ hg_mono hg_lip hmono_i hcont_i
        rw [hmeas_eq] at hint_conv
        have hmN : Tendsto (fun n ↦ (m : ℝ) / (multiclassNorm (xn n) : ℝ)) atTop (𝓝 0) := by
          simpa only [Function.comp_def, mul_zero, ← div_eq_mul_inv] using
            (tendsto_const_nhds (x := (m : ℝ))).mul
              (tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_iff.mpr hN_top))
        exact tendsto_nhds_unique hint_conv
          (squeeze_zero (fun n ↦ (scaledQueue_stieltjesIntegral_le net (hN_ge1 n) ω i m).1)
            (fun n ↦ (scaledQueue_stieltjesIntegral_le net (hN_ge1 n) ω i m).2) hmN)
      Qbar_succ_eq_zero := hQbar_succ }
  exact ⟨φ, Qbar, Tbar, fun _ _ hab ↦ Nat.add_lt_add_right (hφ₁ (hφ₂ hab)) n₀,
    fun m ↦ tendsto_sSup_max_classL1Norm m (hQ_unif m) (hT_unif m), hsol, by rw [hQbar0, hq₀_norm]⟩

/-! ### 2. Section 5.3 & Appendix B: Positive Recurrence from Fluid Model Stability -/

private lemma multiclassNorm_queueStateProcess_le {L : ℕ} [NeZero L] (net : RingNetwork L)
    (x : MulticlassState L) (ω : QueueingSampleSpace L) (m : ℕ) :
    multiclassNorm (queueStateProcess net x ω m) ≤
      multiclassNorm x + Fintype.card (NetworkClass L) * m := by
  have hcomp (c : NetworkClass L) : queueLength net x ω m c ≤ multiclassQueue x c + m := by
    induction m with
    | zero => simp
    | succ m ih =>
      have h := (queueing_eq_two net x ω m c).2
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at h; omega
  rw [multiclassNorm_def, multiclassNorm_def]
  simp_rw [← queueLength_def]
  exact (Finset.sum_le_sum fun c _ ↦ hcomp c).trans_eq
    (by rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, smul_eq_mul])

private lemma integrable_and_integral_multiclassNorm_pow {L : ℕ} [NeZero L] (net : RingNetwork L)
    (x : MulticlassState L) (m : ℕ) :
    Integrable (fun y ↦ (multiclassNorm y : ℝ)) ((multiclassKernel net ^ m) x) ∧
      ∫ y, (multiclassNorm y : ℝ) ∂((multiclassKernel net ^ m) x) =
        ∫ ω, (multiclassNorm (queueStateProcess net x ω m) : ℝ) ∂queueingMeasure L := by
  let X : QueueingSampleSpace L → MulticlassState L := fun ω ↦ queueStateProcess net x ω m
  have hX_meas : Measurable X := measurable_queueStateProcess net x m
  have hmap_X : (queueingMeasure L).map X = (multiclassKernel net ^ m) x := by
    rw [show X = (fun path : ℕ → MulticlassState L ↦ path m) ∘
        (fun ω t ↦ queueStateProcess net x ω t) from rfl,
      ← AEMeasurable.map_map_of_aemeasurable (measurable_pi_apply m).aemeasurable
        (hasLaw_queueStateProcess net x).aemeasurable,
      (hasLaw_queueStateProcess net x).map_eq, Measure.markovChainLaw_map_eval,
      Measure.dirac_bind (multiclassKernel net ^ m).measurable]
  let g : MulticlassState L → ℝ := fun y ↦ (multiclassNorm y : ℝ)
  have hg_meas : Measurable g := measurable_of_countable g
  have hint_comp : Integrable (g ∘ X) (queueingMeasure L) := by
    refine (integrable_const
      ((multiclassNorm x + Fintype.card (NetworkClass L) * m : ℕ) : ℝ)).mono'
      (hg_meas.comp hX_meas).aestronglyMeasurable (Eventually.of_forall fun ω ↦ ?_)
    dsimp only [g, X, Function.comp_apply]; rw [Real.norm_eq_abs, abs_of_nonneg (Nat.cast_nonneg _)]
    exact_mod_cast multiclassNorm_queueStateProcess_le net x ω m
  refine ⟨by
    rw [← hmap_X]
    exact (integrable_map_measure hg_meas.aestronglyMeasurable hX_meas.aemeasurable).mpr hint_comp,
    ?_⟩
  rw [← hmap_X, integral_map hX_meas.aemeasurable hg_meas.aestronglyMeasurable]

private lemma classL1Norm_scaledQueue_nat {L : ℕ} [NeZero L] (net : RingNetwork L)
    (x : MulticlassState L) (ω : QueueingSampleSpace L) (t_int : ℕ) :
    classL1Norm (scaledQueue net x ω (t_int : ℝ)) =
      ((max (multiclassNorm x) 1 : ℕ) : ℝ)⁻¹ *
        (multiclassNorm (queueStateProcess net x ω (multiclassNorm x * t_int)) : ℝ) := by
  have heq : scaledQueue net x ω (t_int : ℝ) =
      ((max (multiclassNorm x) 1 : ℕ) : ℝ)⁻¹ • fun c ↦
        (multiclassQueue (queueStateProcess net x ω (multiclassNorm x * t_int)) c : ℝ) := by
    ext c
    rw [scaledQueue_def, contQueue_def, ← Nat.cast_mul, linearInterpolate_natCast,
      queueLength_def, Pi.smul_apply, smul_eq_mul]
  have hpos : (0 : ℝ) < ((max (multiclassNorm x) 1 : ℕ) : ℝ) := by positivity
  rw [heq, classL1Norm_smul, classL1Norm_multiclassQueue_cast, abs_of_pos (inv_pos.mpr hpos)]

private lemma exists_norm_threshold_drift {L : ℕ} [NeZero L] {net : RingNetwork L}
    (hstab : IsFluidStable net) :
    ∃ t_int K : ℕ, 1 ≤ t_int ∧ ∀ x : MulticlassState L, K < multiclassNorm x →
      ∫ y, (multiclassNorm y : ℝ) ∂((multiclassKernel net ^ (multiclassNorm x * t_int)) x) ≤
        (1 / 2 : ℝ) * (multiclassNorm x : ℝ) := by
  obtain ⟨δ, _, hδ⟩ := (isFluidStable_iff net).mp hstab
  obtain ⟨t_int, ht_int⟩ := exists_nat_gt (max δ 1)
  have ht1 : 1 ≤ t_int := by
    have : (1 : ℝ) < (t_int : ℝ) := (le_max_right δ 1).trans_lt ht_int
    exact_mod_cast this.le
  have hδ_le : δ ≤ (t_int : ℝ) := ((le_max_left δ 1).trans_lt ht_int).le
  suffices ∃ K : ℕ, ∀ x : MulticlassState L, K < multiclassNorm x →
      ∫ y, (multiclassNorm y : ℝ) ∂((multiclassKernel net ^ (multiclassNorm x * t_int)) x) ≤
        (1 / 2 : ℝ) * (multiclassNorm x : ℝ) by
    obtain ⟨K, hK⟩ := this; exact ⟨t_int, K, ht1, hK⟩
  by_contra! hcontra; choose x_seq hx_gt hx_bad using hcontra
  have hx_ge1 (n : ℕ) : 1 ≤ multiclassNorm (x_seq n) := by have := hx_gt n; omega
  have hx_top : Tendsto (fun n ↦ multiclassNorm (x_seq n)) atTop atTop :=
    tendsto_atTop_mono (fun n ↦ (hx_gt n).le) tendsto_id
  obtain ⟨Ω', hΩ'_meas, hΩ'_one, hfluid⟩ := convergence_to_fluid_limit net
  have hω_conv : ∀ ω ∈ Ω',
      Tendsto (fun n ↦ classL1Norm (scaledQueue net (x_seq n) ω (t_int : ℝ))) atTop (𝓝 0) := by
    intro ω hω; refine Filter.tendsto_of_subseq_tendsto fun ns hns ↦ ?_
    obtain ⟨φ, Qbar, Tbar, _, hsup, hsol, hnorm1⟩ :=
      hfluid (fun k ↦ x_seq (ns k)) (hx_top.comp hns) ω hω
    refine ⟨φ, squeeze_zero (fun _ ↦ classL1Norm_nonneg _) (fun k ↦ ?_) (hsup t_int)⟩
    have hQt0 : Qbar (t_int : ℝ) = 0 := hδ Qbar Tbar hsol hnorm1 (t_int : ℝ) hδ_le
    let xk := x_seq (ns (φ k))
    let D : ℝ → ℝ := fun t ↦
      max (classL1Norm (scaledQueue net xk ω t - Qbar t))
        (classL1Norm (scaledService net xk ω t - Tbar t))
    have hcont_vec {F : ℝ → NetworkClass L → ℝ}
        (hlip : ∀ s ≥ 0, ∀ t ≥ 0, ∀ c, |F t c - F s c| ≤ |t - s|) :
        ContinuousOn F (Icc 0 (t_int : ℝ)) :=
      continuousOn_pi.mpr fun c ↦
        (continuousOn_Ici_of_lipschitz zero_le_one fun s hs t ht ↦ by
          simpa only [one_mul] using hlip s hs t ht c).mono Icc_subset_Ici_self
    have hcont_D : ContinuousOn D (Icc 0 (t_int : ℝ)) :=
      ContinuousOn.sup
        ((continuous_classL1Norm L).comp_continuousOn
          ((hcont_vec fun _ hs _ ht c ↦ abs_scaledQueue_sub_le net xk ω hs ht c).sub
            (hcont_vec hsol.Qbar_lipschitz)))
        ((continuous_classL1Norm L).comp_continuousOn
          ((hcont_vec fun _ hs _ ht c ↦ abs_scaledService_sub_le net xk ω hs ht c).sub
            (hcont_vec hsol.Tbar_lipschitz)))
    have hle_D : classL1Norm (scaledQueue net xk ω (t_int : ℝ)) ≤ D (t_int : ℝ) := by
      dsimp [D]; rw [hQt0, sub_zero]; exact le_max_left _ _
    exact hle_D.trans (le_csSup (isCompact_Icc.image_of_continuousOn hcont_D).bddAbove
      ⟨(t_int : ℝ), ⟨Nat.cast_nonneg t_int, le_rfl⟩, rfl⟩)
  have hae_Ω' : ∀ᵐ ω ∂queueingMeasure L, ω ∈ Ω' :=
    ae_iff.mpr ((prob_compl_eq_zero_iff hΩ'_meas).mpr hΩ'_one)
  let B_dom : ℝ := 1 + (Fintype.card (NetworkClass L) : ℝ) * (t_int : ℝ)
  have hmeas_sq (n : ℕ) :
      AEStronglyMeasurable (fun ω ↦ classL1Norm (scaledQueue net (x_seq n) ω (t_int : ℝ)))
        (queueingMeasure L) := by
    simp_rw [classL1Norm_scaledQueue_nat]
    exact ((measurable_of_countable (fun y : MulticlassState L ↦
      ((max (multiclassNorm (x_seq n)) 1 : ℕ) : ℝ)⁻¹ * (multiclassNorm y : ℝ))).comp
      (measurable_queueStateProcess net (x_seq n) _)).aestronglyMeasurable
  have hbdd_sq (n : ℕ) :
      ∀ᵐ ω ∂queueingMeasure L, ‖classL1Norm (scaledQueue net (x_seq n) ω (t_int : ℝ))‖ ≤ B_dom :=
    Eventually.of_forall fun ω ↦ by
      rw [Real.norm_eq_abs, abs_of_nonneg (classL1Norm_nonneg _), classL1Norm_scaledQueue_nat,
        max_eq_left (hx_ge1 n)]
      have hN_pos : (0 : ℝ) < (multiclassNorm (x_seq n) : ℝ) :=
        Nat.cast_pos.mpr (by have := hx_ge1 n; omega)
      have hle :
          (multiclassNorm (queueStateProcess net (x_seq n) ω
            (multiclassNorm (x_seq n) * t_int)) : ℝ) ≤
            (multiclassNorm (x_seq n) : ℝ) +
              (Fintype.card (NetworkClass L) : ℝ) *
                ((multiclassNorm (x_seq n) : ℝ) * (t_int : ℝ)) := by
        exact_mod_cast multiclassNorm_queueStateProcess_le net (x_seq n) ω
          (multiclassNorm (x_seq n) * t_int)
      exact (mul_le_mul_of_nonneg_left hle (inv_nonneg.mpr hN_pos.le)).trans_eq
        (by dsimp [B_dom]; field_simp [hN_pos.ne'])
  have hint_lim := tendsto_integral_of_dominated_convergence (fun _ ↦ B_dom) hmeas_sq
    (integrable_const B_dom) hbdd_sq (hae_Ω'.mono hω_conv)
  rw [integral_zero] at hint_lim
  have hgt_half (n : ℕ) :
      (1 / 2 : ℝ) <
        ∫ ω, classL1Norm (scaledQueue net (x_seq n) ω (t_int : ℝ)) ∂queueingMeasure L := by
    simp_rw [classL1Norm_scaledQueue_nat, max_eq_left (hx_ge1 n)]
    rw [integral_const_mul, ← (integrable_and_integral_multiclassNorm_pow net (x_seq n) _).2]
    have hN_pos : (0 : ℝ) < (multiclassNorm (x_seq n) : ℝ) :=
      Nat.cast_pos.mpr (by have := hx_ge1 n; omega)
    rw [inv_mul_eq_div, lt_div_iff₀ hN_pos]; exact hx_bad n
  linarith [ge_of_tendsto hint_lim (Eventually.of_forall fun n ↦ (hgt_half n).le)]

private lemma roundaboutSubtype_isPositiveRecurrent {L : ℕ} [NeZero L] {net : RingNetwork L}
    (hstab : IsFluidStable net) (u₀ : reachableRoundaboutSet net) :
    ((roundaboutKernel net).subtype (measurableSet_reachableRoundaboutSet net)).IsPositiveRecurrent
      u₀ := by
  obtain ⟨t_int, K, ht1, hdrift_K⟩ := exists_norm_threshold_drift hstab
  have hR := measurableSet_reachableRoundaboutSet net
  let K₁ := (roundaboutKernel net).subtype hR
  have : K₁.IsIrreducible Measure.count := isIrreducible_roundaboutSubtype net
  let V : reachableRoundaboutSet net → ℝ := fun u ↦ (multiclassNorm (stateEquiv L u.1) : ℝ)
  let A : Set (reachableRoundaboutSet net) := {u | multiclassNorm (stateEquiv L u.1) ≤ K}
  have hAne : A.Nonempty :=
    ⟨⟨emptyRoundaboutState L, emptyRoundaboutState_mem_reachableRoundaboutSet net⟩, by simp [A]⟩
  have hA_fin : A.Finite := by
    have : Finite {y : MulticlassState L | multiclassNorm y ≤ K} :=
      (finite_multiclassState_norm_le L K).to_subtype
    have : Finite A := Finite.of_injective
      (fun u : A ↦ (⟨stateEquiv L u.1.1, u.2⟩ : {y : MulticlassState L | multiclassNorm y ≤ K}))
      fun _ _ h ↦ Subtype.ext (Subtype.ext ((stateEquiv L).injective (Subtype.ext_iff.mp h)))
    exact Set.toFinite A
  have hm_emb : Measurable (fun v : reachableRoundaboutSet net ↦ stateEquiv L v.1) :=
    (measurable_of_countable _).comp measurable_subtype_coe
  have hmap_pow (u : reachableRoundaboutSet net) (m : ℕ) :
      ((K₁ ^ m) u).map (fun v : reachableRoundaboutSet net ↦ stateEquiv L v.1) =
        (multiclassKernel net ^ m) (stateEquiv L u.1) := by
    have hsub := Kernel.markovChainLaw_map_subtype (roundaboutKernel net) hR (Measure.dirac u)
    rw [Measure.map_dirac' measurable_subtype_coe u] at hsub
    have hm_val : Measurable (fun (ω : ℕ → reachableRoundaboutSet net) k ↦ (ω k).1) :=
      measurable_pi_iff.mpr fun k ↦ measurable_subtype_coe.comp (measurable_pi_apply k)
    have hm_eqv : Measurable (fun (ω : ℕ → RoundaboutState L) k ↦ stateEquiv L (ω k)) :=
      measurable_pi_iff.mpr fun k ↦ (measurable_of_countable _).comp (measurable_pi_apply k)
    have hpath : (markovChainLaw (Measure.dirac u) K₁).map (fun ω k ↦ stateEquiv L (ω k).1) =
        markovChainLaw (Measure.dirac (stateEquiv L u.1)) (multiclassKernel net) :=
      (Measure.map_map hm_eqv hm_val).symm.trans
        (by rw [hsub, markovChainLaw_roundaboutKernel_map_stateEquiv])
    have hm_comp : Measurable (fun (ω : ℕ → reachableRoundaboutSet net) k ↦ stateEquiv L (ω k).1) :=
      hm_eqv.comp hm_val
    calc ((K₁ ^ m) u).map (fun v : reachableRoundaboutSet net ↦ stateEquiv L v.1)
        = (((markovChainLaw (Measure.dirac u) K₁).map (fun ω ↦ ω m))).map
            (fun v ↦ stateEquiv L v.1) := by
          rw [← Measure.dirac_bind (K₁ ^ m).measurable, Measure.markovChainLaw_map_eval]
      _ = ((markovChainLaw (Measure.dirac u) K₁).map (fun ω k ↦ stateEquiv L (ω k).1)).map
            (fun ω ↦ ω m) := by
          rw [Measure.map_map hm_emb (measurable_pi_apply m),
            Measure.map_map (measurable_pi_apply m) hm_comp]; rfl
      _ = (multiclassKernel net ^ m) (stateEquiv L u.1) := by
          rw [hpath, Measure.markovChainLaw_map_eval,
            Measure.dirac_bind (multiclassKernel net ^ m).measurable]
  have hV_int_eq (u : reachableRoundaboutSet net) (m : ℕ) :
      Integrable V ((K₁ ^ m) u) ∧ ∫ v, V v ∂((K₁ ^ m) u) =
        ∫ y, (multiclassNorm y : ℝ) ∂((multiclassKernel net ^ m) (stateEquiv L u.1)) := by
    have hg_meas : Measurable (fun y : MulticlassState L ↦ (multiclassNorm y : ℝ)) :=
      measurable_of_countable _
    obtain ⟨hint_y, _⟩ := integrable_and_integral_multiclassNorm_pow net (stateEquiv L u.1) m
    rw [← hmap_pow u m] at hint_y
    exact ⟨(integrable_map_measure hg_meas.aestronglyMeasurable hm_emb.aemeasurable).mp hint_y,
      by rw [← hmap_pow u m, integral_map hm_emb.aemeasurable hg_meas.aestronglyMeasurable]⟩
  let ε : ℝ := (2 * (t_int : ℝ))⁻¹; have ht_pos : (0 : ℝ) < t_int := Nat.cast_pos.mpr (by omega)
  let n_step : reachableRoundaboutSet net → ℕ := fun u ↦ multiclassNorm (stateEquiv L u.1) * t_int
  have hgt {u : reachableRoundaboutSet net} (hu : u ∉ A) :
      K < multiclassNorm (stateEquiv L u.1) := not_le.mp hu
  exact Kernel.isPositiveRecurrent_of_stateDependentFoster_integral K₁ A hA_fin hAne ε
    (by dsimp [ε]; positivity) n_step
    (fun u hu ↦ by have := hgt hu; exact Nat.mul_pos (by omega) (by omega)) V
    (fun _ ↦ Nat.cast_nonneg _)
    (fun u hu ↦ ⟨(hV_int_eq u (n_step u)).1, by
      rw [(hV_int_eq u (n_step u)).2]; have hdr := hdrift_K (stateEquiv L u.1) (hgt hu)
      have : ε * (n_step u : ℝ) = (1 / 2 : ℝ) * V u := by
        dsimp [ε, n_step, V]; rw [Nat.cast_mul]; field_simp [ht_pos.ne']
      linarith⟩)
    (fun a _ ↦ by simpa only [pow_one] using (hV_int_eq a 1).1) u₀

/-- **Stability criterion**: if the fluid model of `net` is stable, then `net.IsStable` holds. -/
theorem isStable_of_isFluidStable {L : ℕ} [NeZero L] {net : RingNetwork L}
    (hstab : IsFluidStable net) : net.IsStable :=
  (RingNetwork.isStable_iff net).mpr ((Kernel.isPositiveRecurrent_subtype_iff (roundaboutKernel net)
    (measurableSet_reachableRoundaboutSet net)
    ⟨emptyRoundaboutState L, emptyRoundaboutState_mem_reachableRoundaboutSet net⟩).mp
    (roundaboutSubtype_isPositiveRecurrent hstab _))

-- `Stability1_9_sec5.tex:244-248`
-- (`\label{Prop: original Markov chain pos rec if fluid limit model is stable}`),
-- proved in `Stability1_9_secB.tex:187-244`.
/-- **Positive recurrence from fluid model stability**: if the fluid model is stable, then `X²(·)`
is positive recurrent at the empty state. -/
theorem multiclass_isPositiveRecurrent_of_isFluidStable {L : ℕ} [NeZero L] {net : RingNetwork L}
    (hstab : IsFluidStable net) :
    (multiclassKernel net).IsPositiveRecurrent (emptyMulticlassState L) :=
  (isStable_iff_multiclassKernel_isPositiveRecurrent net).mp (isStable_of_isFluidStable hstab)

/-- Positive recurrence of `multiclassKernel net` at every state in the reachable closed class
`stateEquiv L '' reachableRoundaboutSet net` whenever the fluid model is stable. -/
theorem multiclass_isPositiveRecurrent_reachable_of_isFluidStable {L : ℕ} [NeZero L]
    {net : RingNetwork L} (hstab : IsFluidStable net) {x : MulticlassState L}
    (hx : x ∈ stateEquiv L '' reachableRoundaboutSet net) :
    (multiclassKernel net).IsPositiveRecurrent x := by
  obtain ⟨s, hs, rfl⟩ := hx
  have hs_pos : (roundaboutKernel net).IsPositiveRecurrent s :=
    (Kernel.isPositiveRecurrent_subtype_iff (roundaboutKernel net)
      (measurableSet_reachableRoundaboutSet net) ⟨s, hs⟩).mp
      (roundaboutSubtype_isPositiveRecurrent hstab ⟨s, hs⟩)
  rwa [Kernel.isPositiveRecurrent_iff, meanReturnTime_multiclassKernel_stateEquiv,
    ← Kernel.isPositiveRecurrent_iff]

end Papers.arxiv_2206_07006
