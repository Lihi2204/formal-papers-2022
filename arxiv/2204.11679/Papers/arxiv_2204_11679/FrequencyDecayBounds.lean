module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Silvia Pappalardi, Laura Foini, Jorge
   Kurchan, "Eigenstate Thermalization Hypothesis and Free Probability", arXiv:2204.11679 (v2),
   https://arxiv.org/abs/2204.11679, DOI: https://doi.org/10.1103/PhysRevLett.129.170603.
   Original paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2204_11679.GeneralizedKMS
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.SpecialFunctions.Sqrt
import TauCeti.MeasureTheory.Integral.Exp.Decay
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Cyclic Frequency Shift Symmetry, Maximal Orbit Weights, and Sharp Decay Bounds

Formalizes `ETH3` cyclic frequency shift symmetry, the maximal cyclic exponent $M_q$, sharp
$L^1$ and decay-scale bounds, and explicit smooth counterexamples to two over-strong claims in
"Free cumulants on-shell" (Eqs. (18)–(19)) and Supplementary Material Section 4 of
`arXiv:2204.11679v2` (standard Lean axioms `propext`, `Classical.choice`, `Quot.sound`).
-/

public section

namespace Papers.arxiv_2204_11679

open MeasureTheory
open scoped BigOperators

/-! ### 1. Cyclic Frequency Shift Symmetry (`ETH3`) -/

/-- The cyclic frequency shift linear map sending
$(\omega_0, \dots, \omega_{q-2}) \mapsto (\omega_1, \dots, \omega_{q-2}, -\sum_j \omega_j)$
on $\mathbb{R}^{q-1}$. -/
noncomputable def freqCyclicShift (q : ℕ) : (Fin (q - 1) → ℝ) →ₗ[ℝ] (Fin (q - 1) → ℝ) where
  toFun ω m :=
    if h : m.val + 1 < q - 1 then ω ⟨m.val + 1, h⟩ else -∑ j : Fin (q - 1), ω j
  map_add' ω₁ ω₂ := by
    ext m; dsimp only [Pi.add_apply]; split_ifs
    · rfl
    · simp only [Finset.sum_add_distrib]; ring
  map_smul' c ω := by
    ext m; dsimp only [Pi.smul_apply, RingHom.id_apply, smul_eq_mul]
    split_ifs <;> simp [← Finset.mul_sum, mul_neg]

theorem freqCyclicShift_def (q : ℕ) :
    (freqCyclicShift q : (Fin (q - 1) → ℝ) → (Fin (q - 1) → ℝ)) = fun ω m =>
      if h : m.val + 1 < q - 1 then ω ⟨m.val + 1, h⟩ else -∑ j : Fin (q - 1), ω j := by rfl

@[simp]
theorem freqCyclicShift_apply (q : ℕ) (ω : Fin (q - 1) → ℝ) (m : Fin (q - 1)) :
    freqCyclicShift q ω m =
      if h : m.val + 1 < q - 1 then ω ⟨m.val + 1, h⟩ else -∑ j : Fin (q - 1), ω j := by rfl

theorem freqCyclicShift_two (ω : Fin 1 → ℝ) : freqCyclicShift 2 ω = -ω := by
  ext m; fin_cases m
  rw [freqCyclicShift_apply, dite_eq_right (by decide), Fin.sum_univ_one]; rfl

/-- Closed $q$-loop embedding $(\omega_0, \dots, \omega_{q-2}) \mapsto
(\omega_0, \dots, \omega_{q-2}, -\sum_{j=0}^{q-2} \omega_j) \in \mathbb{R}^q$. -/
noncomputable def closeFreqLoop (q : ℕ) (ω : Fin (q - 1) → ℝ) : Fin q → ℝ :=
  fun r => if h : r.val < q - 1 then ω ⟨r.val, h⟩ else -∑ j : Fin (q - 1), ω j

theorem closeFreqLoop_def (q : ℕ) : closeFreqLoop q = fun ω r =>
    if h : r.val < q - 1 then ω ⟨r.val, h⟩ else -∑ j : Fin (q - 1), ω j := by rfl

@[simp]
theorem closeFreqLoop_apply (q : ℕ) (ω : Fin (q - 1) → ℝ) (r : Fin q) :
    closeFreqLoop q ω r =
      if h : r.val < q - 1 then ω ⟨r.val, h⟩ else -∑ j : Fin (q - 1), ω j := by rfl

theorem sum_closeFreqLoop (q : ℕ) [NeZero q] (ω : Fin (q - 1) → ℝ) :
    ∑ r : Fin q, closeFreqLoop q ω r = 0 := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (NeZero.ne q)
  rw [Fin.sum_univ_castSucc]
  have hv : ∀ m : Fin k, closeFreqLoop (k + 1) ω m.castSucc = ω m := fun m => by
    rw [closeFreqLoop_apply, dite_eq_left (show m.castSucc.val < k + 1 - 1 from m.isLt)]
    exact congrArg ω (Fin.ext rfl)
  simp_rw [hv, closeFreqLoop_apply,
    dite_eq_right (by simp : ¬ (Fin.last k).val < k + 1 - 1)]
  exact add_neg_cancel _

theorem closeFreqLoop_injective (q : ℕ) :
    Function.Injective (closeFreqLoop q) := fun _ _ h => by
  ext m; simpa [closeFreqLoop_apply, m.isLt] using congrFun h ⟨m.val, Nat.lt_of_lt_pred m.isLt⟩

theorem closeFreqLoop_freqCyclicShift (q : ℕ) [NeZero q] (ω : Fin (q - 1) → ℝ) (r : Fin q) :
    closeFreqLoop q (freqCyclicShift q ω) r = closeFreqLoop q ω (r + 1) := by
  rcases Nat.eq_or_lt_of_le (Nat.pos_of_ne_zero (NeZero.ne q)) with rfl | hq
  · simp [Subsingleton.elim r 0]
  · obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : q - 1 ≠ 0)
    obtain rfl : q = k + 2 := by omega
    by_cases hr : r = Fin.last (k + 1)
    · subst hr
      have h0 : (0 : Fin (k + 2)).val < k + 2 - 1 := by simp
      rw [show (Fin.last (k + 1) + 1 : Fin (k + 2)) = 0 from Fin.ext (by simp),
        closeFreqLoop_apply, dite_eq_right (by simp : ¬ (Fin.last (k + 1)).val < k + 2 - 1),
        closeFreqLoop_apply, dite_eq_left h0]
      change -(∑ j : Fin (k + 1), freqCyclicShift (k + 2) ω j) = _
      rw [Fin.sum_univ_castSucc]
      have hsm : ∀ m : Fin k, freqCyclicShift (k + 2) ω m.castSucc = ω m.succ := fun m => by
        rw [freqCyclicShift_apply,
          dite_eq_left (show m.castSucc.val + 1 < k + 2 - 1 from Nat.succ_lt_succ m.isLt)]
        exact congrArg ω (Fin.ext rfl)
      simp_rw [hsm, freqCyclicShift_apply,
        dite_eq_right (by simp : ¬ (Fin.last k).val + 1 < k + 2 - 1)]
      change -(∑ m : Fin k, ω m.succ + -∑ j : Fin (k + 1), ω j) = ω ⟨0, h0⟩
      rw [Fin.sum_univ_succ (f := ω)]
      exact Eq.trans (by ring) (congrArg ω (Fin.ext (Nat.zero_mod _)))
    · have hr_lt : r.val < k + 2 - 1 := by
        have : r.val < k + 1 := Fin.lt_last_iff_ne_last.mpr hr; omega
      have hr1_val : (r + 1).val = r.val + 1 := by rw [Fin.val_add_one, ite_eq_right hr]
      rw [closeFreqLoop_apply, dite_eq_left hr_lt, freqCyclicShift_apply]
      by_cases hr1 : r.val + 1 < k + 2 - 1
      · rw [dite_eq_left hr1, closeFreqLoop_apply, dite_eq_left (hr1_val ▸ hr1)]
        exact congrArg ω (Fin.ext hr1_val.symm)
      · rw [dite_eq_right hr1, closeFreqLoop_apply, dite_eq_right (hr1_val ▸ hr1)]

theorem closeFreqLoop_iterate_freqCyclicShift (q : ℕ) [NeZero q] (ω : Fin (q - 1) → ℝ) :
    ∀ (n : ℕ) (r : Fin q),
      closeFreqLoop q ((freqCyclicShift q)^[n] ω) r = closeFreqLoop q ω (r + Fin.ofNat q n)
  | 0, r => by simp
  | n + 1, r => by
    rw [Function.iterate_succ_apply', closeFreqLoop_freqCyclicShift,
      closeFreqLoop_iterate_freqCyclicShift q ω n (r + 1), add_assoc]
    congr 2; exact Fin.ext (by simp [Fin.val_add, Nat.add_comm])

theorem freqCyclicShift_iterate_self (q : ℕ) [NeZero q] : (freqCyclicShift q)^[q] = id := by
  ext ω m
  have hloop : closeFreqLoop q ((freqCyclicShift q)^[q] ω) = closeFreqLoop q ω := by
    ext r; rw [closeFreqLoop_iterate_freqCyclicShift, Fin.ofNat_self, add_zero]
  exact congrFun (closeFreqLoop_injective q hloop) m

/-- The $(q - 1)$-tuple of consecutive Bohr transition frequencies
$(\omega_{i_0 i_1}, \dots, \omega_{i_{q-2} i_{q-1}})$ along a $q$-loop `idx : Fin q → ι`. -/
noncomputable def loopBohrFreqs {ι : Type*} (q : ℕ) (E : ι → ℝ) (idx : Fin q → ι) :
    Fin (q - 1) → ℝ := fun m =>
  omega E (idx ⟨m.val, Nat.lt_of_lt_pred m.isLt⟩) (idx ⟨m.val + 1, Nat.add_lt_of_lt_sub m.isLt⟩)

theorem loopBohrFreqs_def {ι : Type*} (q : ℕ) (E : ι → ℝ) (idx : Fin q → ι) :
    loopBohrFreqs q E idx = fun m => omega E (idx ⟨m.val, Nat.lt_of_lt_pred m.isLt⟩)
      (idx ⟨m.val + 1, Nat.add_lt_of_lt_sub m.isLt⟩) := by rfl

@[simp]
theorem loopBohrFreqs_apply {ι : Type*} (q : ℕ) (E : ι → ℝ) (idx : Fin q → ι)
    (m : Fin (q - 1)) : loopBohrFreqs q E idx m = omega E (idx ⟨m.val, Nat.lt_of_lt_pred m.isLt⟩)
      (idx ⟨m.val + 1, Nat.add_lt_of_lt_sub m.isLt⟩) := by rfl

theorem closeFreqLoop_loopBohrFreqs {ι : Type*} {q : ℕ} [NeZero q]
    (E : ι → ℝ) (idx : Fin q → ι) (r : Fin q) :
    closeFreqLoop q (loopBohrFreqs q E idx) r = omega E (idx r) (idx (r + 1)) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (NeZero.ne q)
  by_cases hr : r = Fin.last k
  · subst hr
    have h0 := sum_omega_cycle E idx; rw [Fin.sum_univ_castSucc] at h0
    have hsum : (∑ m : Fin k, loopBohrFreqs (k + 1) E idx m) =
        ∑ m : Fin k, omega E (idx m.castSucc) (idx (m.castSucc + 1)) :=
      Finset.sum_congr rfl fun m _ => by
        have hm1 : m.castSucc + 1 = ⟨m.val + 1, by omega⟩ :=
          Fin.ext (by rw [Fin.val_add_one, ite_eq_right m.castSucc_lt_last.ne]; rfl)
        rw [loopBohrFreqs_apply, hm1]; congr 2
    rw [closeFreqLoop_apply, dite_eq_right (by simp : ¬ (Fin.last k).val < k + 1 - 1)]
    change -∑ m : Fin k, loopBohrFreqs (k + 1) E idx m = _; rw [hsum]; linarith
  · have hr_lt : r.val < k + 1 - 1 := by
      have : r.val < k := Fin.lt_last_iff_ne_last.mpr hr; omega
    have hr1 : r + 1 = ⟨r.val + 1, by omega⟩ :=
      Fin.ext (by rw [Fin.val_add_one, ite_eq_right hr])
    rw [closeFreqLoop_apply, dite_eq_left hr_lt, loopBohrFreqs_apply, hr1]

/-- Cyclic shift on frequency space coincides with cyclically shifting the closed loop of Bohr
frequencies `fun r => idx (r + 1)`. -/
theorem freqCyclicShift_loopBohrFreqs {ι : Type*} {q : ℕ} [NeZero q]
    (E : ι → ℝ) (idx : Fin q → ι) :
    freqCyclicShift q (loopBohrFreqs q E idx) = loopBohrFreqs q E (fun r => idx (r + 1)) := by
  apply closeFreqLoop_injective q; ext r
  rw [closeFreqLoop_freqCyclicShift, closeFreqLoop_loopBohrFreqs, closeFreqLoop_loopBohrFreqs]

theorem abs_det_freqCyclicShift (q : ℕ) [NeZero q] : |LinearMap.det (freqCyclicShift q)| = 1 := by
  have hpow : (freqCyclicShift q) ^ q = 1 := LinearMap.ext fun ω => by
    change ((freqCyclicShift q) ^ q) ω = ω
    rw [pow_apply_eq_iterate, freqCyclicShift_iterate_self, id_eq]
  have habs : |LinearMap.det (freqCyclicShift q)| ^ q = 1 := by
    rw [← abs_pow, ← map_pow, hpow, map_one, abs_one]
  exact (pow_eq_one_iff_of_nonneg (abs_nonneg _) (NeZero.ne q)).mp habs

theorem measurePreserving_freqCyclicShift (q : ℕ) [NeZero q] :
    MeasurePreserving (freqCyclicShift q) volume volume := by
  refine ⟨(freqCyclicShift q).continuous_of_finiteDimensional.measurable, ?_⟩
  have hdet_ne : LinearMap.det (freqCyclicShift q) ≠ 0 := fun h0 => by
    have := abs_det_freqCyclicShift q; rw [h0, abs_zero] at this; norm_num at this
  rw [Measure.map_linearMap_addHaar_eq_smul_addHaar volume hdet_ne, abs_inv,
    abs_det_freqCyclicShift, inv_one, ENNReal.ofReal_one, one_smul]

theorem measurePreserving_freqCyclicShift_iterate (q : ℕ) [NeZero q] (k : ℕ) :
    MeasurePreserving ((freqCyclicShift q)^[k]) volume volume := by
  induction k with
  | zero => simpa using MeasurePreserving.id volume
  | succ k ih => rw [Function.iterate_succ']; exact (measurePreserving_freqCyclicShift q).comp ih

/-- Cyclic frequency shift symmetry: invariance under `freqCyclicShift q`. -/
def IsCyclicSymmetric {α : Type*} (q : ℕ) (F : (Fin (q - 1) → ℝ) → α) : Prop :=
  ∀ ω : Fin (q - 1) → ℝ, F (freqCyclicShift q ω) = F ω

theorem isCyclicSymmetric_def {α : Type*} (q : ℕ) (F : (Fin (q - 1) → ℝ) → α) :
    IsCyclicSymmetric q F ↔ ∀ ω : Fin (q - 1) → ℝ, F (freqCyclicShift q ω) = F ω := by rfl

@[simp]
theorem isCyclicSymmetric_iff {α : Type*} (q : ℕ) (F : (Fin (q - 1) → ℝ) → α) :
    IsCyclicSymmetric q F ↔ ∀ ω : Fin (q - 1) → ℝ, F (freqCyclicShift q ω) = F ω := by rfl

theorem IsCyclicSymmetric.iterate {α : Type*} {q : ℕ} {F : (Fin (q - 1) → ℝ) → α}
    (hsym : IsCyclicSymmetric q F) (k : ℕ) (ω : Fin (q - 1) → ℝ) :
    F ((freqCyclicShift q)^[k] ω) = F ω := by
  induction k with
  | zero => rfl
  | succ k ih => rw [Function.iterate_succ_apply']; exact (hsym _).trans ih

/-! ### 2. Maximal Orbit Weight, Sharp $L^1$ Bound, and Decay-Scale Bound -/

/-- The $k$-th cyclic ladder-shift exponent $-\vec{\ell}_q \cdot \sigma^k(\vec{\omega})$. -/
noncomputable def cyclicExponent (q : ℕ) (ω : Fin (q - 1) → ℝ) (k : Fin q) : ℝ :=
  -∑ m : Fin (q - 1), ladderShift q m * (freqCyclicShift q)^[k.val] ω m

theorem cyclicExponent_def (q : ℕ) (ω : Fin (q - 1) → ℝ) : cyclicExponent q ω = fun k =>
    -∑ m : Fin (q - 1), ladderShift q m * (freqCyclicShift q)^[k.val] ω m := by rfl

@[simp]
theorem cyclicExponent_apply (q : ℕ) (ω : Fin (q - 1) → ℝ) (k : Fin q) :
    cyclicExponent q ω k =
      -∑ m : Fin (q - 1), ladderShift q m * (freqCyclicShift q)^[k.val] ω m := by rfl

theorem cyclicExponent_zero {q : ℕ} [NeZero q] (ω : Fin (q - 1) → ℝ) :
    cyclicExponent q ω 0 = -∑ m : Fin (q - 1), ω m * ladderShift q m := by
  simp [cyclicExponent_apply, mul_comm]

theorem cyclicExponent_freqCyclicShift {q : ℕ} [NeZero q] (ω : Fin (q - 1) → ℝ) (k : Fin q) :
    cyclicExponent q (freqCyclicShift q ω) k = cyclicExponent q ω (k + 1) := by
  simp only [cyclicExponent_apply]; congr 1
  refine Finset.sum_congr rfl fun m _ => congrArg _ ?_
  have hloop : closeFreqLoop q ((freqCyclicShift q)^[k.val + 1] ω) =
      closeFreqLoop q ((freqCyclicShift q)^[(k + 1).val] ω) := by
    ext r; rw [closeFreqLoop_iterate_freqCyclicShift, closeFreqLoop_iterate_freqCyclicShift]
    congr 2; exact Fin.ext (by simp [Fin.val_add, Nat.add_mod_mod])
  rw [← Function.iterate_succ_apply]
  exact congrFun (closeFreqLoop_injective q hloop) m

theorem sum_cyclicExponent_eq_zero {q : ℕ} [NeZero q] (ω : Fin (q - 1) → ℝ) :
    ∑ k : Fin q, cyclicExponent q ω k = 0 := by
  simp only [cyclicExponent_apply, Finset.sum_neg_distrib, neg_eq_zero]
  rw [Finset.sum_comm]; refine Finset.sum_eq_zero fun m _ => ?_; rw [← Finset.mul_sum]
  have hcoord : ∀ k : Fin q, (freqCyclicShift q)^[k.val] ω m =
      closeFreqLoop q ω (⟨m.val, Nat.lt_of_lt_pred m.isLt⟩ + k) := fun k => by
    have hcl := closeFreqLoop_iterate_freqCyclicShift q ω k.val ⟨m.val, Nat.lt_of_lt_pred m.isLt⟩
    rw [closeFreqLoop_apply, dite_eq_left m.isLt] at hcl; simpa [Fin.ofNat_val_eq_self] using hcl
  simp_rw [hcoord]
  have hsum : (∑ k : Fin q, closeFreqLoop q ω (⟨m.val, Nat.lt_of_lt_pred m.isLt⟩ + k)) =
      ∑ r : Fin q, closeFreqLoop q ω r :=
    Equiv.sum_comp (Equiv.addLeft (⟨m.val, Nat.lt_of_lt_pred m.isLt⟩ : Fin q)) (closeFreqLoop q ω)
  rw [hsum, sum_closeFreqLoop, mul_zero]

/-- The maximal cyclic exponent
$M_q(\vec{\omega}) = \max_{k \in \mathrm{Fin}\,q}
(-\vec{\ell}_q \cdot \sigma^k(\vec{\omega}))$. -/
noncomputable def maxCyclicExponent (q : ℕ) [NeZero q] (ω : Fin (q - 1) → ℝ) : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty (cyclicExponent q ω)

theorem maxCyclicExponent_def (q : ℕ) [NeZero q] : maxCyclicExponent q = fun ω =>
    Finset.univ.sup' Finset.univ_nonempty (cyclicExponent q ω) := by rfl

theorem maxCyclicExponent_apply (q : ℕ) [NeZero q] (ω : Fin (q - 1) → ℝ) :
    maxCyclicExponent q ω = Finset.univ.sup' Finset.univ_nonempty (cyclicExponent q ω) := by rfl

theorem le_maxCyclicExponent {q : ℕ} [NeZero q] (ω : Fin (q - 1) → ℝ) (k : Fin q) :
    cyclicExponent q ω k ≤ maxCyclicExponent q ω := Finset.le_sup' _ (Finset.mem_univ k)

theorem maxCyclicExponent_nonneg {q : ℕ} [NeZero q] (ω : Fin (q - 1) → ℝ) :
    0 ≤ maxCyclicExponent q ω := by
  have hsum := Finset.sum_le_sum fun k (_ : k ∈ Finset.univ) => le_maxCyclicExponent ω k
  rw [sum_cyclicExponent_eq_zero, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul] at hsum
  nlinarith [show (0 : ℝ) < q from Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne q))]

theorem maxCyclicExponent_freqCyclicShift {q : ℕ} [NeZero q] (ω : Fin (q - 1) → ℝ) :
    maxCyclicExponent q (freqCyclicShift q ω) = maxCyclicExponent q ω :=
  le_antisymm
    (Finset.sup'_le _ _ fun k _ =>
      (cyclicExponent_freqCyclicShift ω k).symm ▸ le_maxCyclicExponent ω (k + 1))
    (Finset.sup'_le _ _ fun k _ => by
      have h := le_maxCyclicExponent (freqCyclicShift q ω) (k - 1)
      rwa [cyclicExponent_freqCyclicShift, sub_add_cancel] at h)

private lemma continuous_cyclicExponent (q : ℕ) (k : Fin q) :
    Continuous (fun ω : Fin (q - 1) → ℝ => cyclicExponent q ω k) := by
  simp only [cyclicExponent_apply]
  have hiter : Continuous (fun ω : Fin (q - 1) → ℝ => (freqCyclicShift q)^[k.val] ω) := by
    rw [show (fun ω : Fin (q - 1) → ℝ => (freqCyclicShift q)^[k.val] ω) =
        ⇑(freqCyclicShift q ^ k.val) from funext fun ω => (pow_apply_eq_iterate _ _ ω).symm]
    exact (freqCyclicShift q ^ k.val).continuous_of_finiteDimensional
  exact Continuous.neg (continuous_finsetSum _ fun m _ =>
    continuous_const.mul ((continuous_apply m).comp hiter))

theorem continuous_maxCyclicExponent (q : ℕ) [NeZero q] : Continuous (maxCyclicExponent q) := by
  rw [show maxCyclicExponent q =
      Finset.univ.sup' Finset.univ_nonempty (fun k ω => cyclicExponent q ω k) from by
    ext ω; simp [maxCyclicExponent_apply, Finset.sup'_apply]]
  exact Continuous.finset_sup' Finset.univ_nonempty fun k _ => continuous_cyclicExponent q k

private noncomputable def lTilde (q : ℕ) (r : Fin q) : ℝ := ((q - 1 - r.val : ℕ) : ℝ) / (q : ℝ)

private lemma fin_sub_val_of_lt {q : ℕ} {a b : Fin q} (h : a.val < b.val) :
    (a - b).val = q - b.val + a.val := by rw [Fin.val_sub, Nat.mod_eq_of_lt (by omega)]

private lemma cyclicExponent_eq_sum_lTilde {q : ℕ} [NeZero q] (ω : Fin (q - 1) → ℝ)
    (k : Fin q) :
    cyclicExponent q ω k = -∑ s : Fin q, lTilde q (s - k) * closeFreqLoop q ω s := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (NeZero.ne q)
  rw [cyclicExponent_apply]
  have hsum : ∑ r : Fin (m + 1), lTilde (m + 1) r *
      closeFreqLoop (m + 1) ((freqCyclicShift (m + 1))^[k.val] ω) r =
      ∑ j : Fin m, ladderShift (m + 1) j * (freqCyclicShift (m + 1))^[k.val] ω j := by
    rw [Fin.sum_univ_castSucc, show lTilde (m + 1) (Fin.last m) = 0 by simp [lTilde],
      zero_mul, add_zero]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [closeFreqLoop_apply, dite_eq_left (show j.castSucc.val < m + 1 - 1 from j.isLt)]; rfl
  change -∑ j : Fin m, ladderShift (m + 1) j * (freqCyclicShift (m + 1))^[k.val] ω j = _
  rw [← hsum]; congr 1
  simp_rw [fun r => show closeFreqLoop (m + 1) ((freqCyclicShift (m + 1))^[k.val] ω) r =
      closeFreqLoop (m + 1) ω (r + k) from by
    simpa [Fin.ofNat_val_eq_self] using closeFreqLoop_iterate_freqCyclicShift (m + 1) ω k.val r]
  have h1 : (∑ r : Fin (m + 1), lTilde (m + 1) r * closeFreqLoop (m + 1) ω (r + k)) =
      ∑ r : Fin (m + 1), lTilde (m + 1) (Equiv.addRight k r - k) *
        closeFreqLoop (m + 1) ω (Equiv.addRight k r) :=
    Finset.sum_congr rfl fun r _ => by simp only [Equiv.coe_addRight, add_sub_cancel_right]
  exact h1.trans (Equiv.sum_comp (Equiv.addRight k)
    (fun s => lTilde (m + 1) (s - k) * closeFreqLoop (m + 1) ω s))

private lemma cyclicExponent_last {q : ℕ} [NeZero q] (ω : Fin (q - 1) → ℝ) :
    cyclicExponent q ω ⟨q - 1, Nat.sub_lt (Nat.pos_of_ne_zero (NeZero.ne q)) one_pos⟩ =
      ∑ m : Fin (q - 1), ((m.val + 1 : ℕ) : ℝ) / (q : ℝ) * ω m := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (NeZero.ne q)
  let kLast : Fin (n + 1) := Fin.last n
  change cyclicExponent (n + 1) ω kLast =
    ∑ m : Fin n, ((m.val + 1 : ℕ) : ℝ) / ((n + 1 : ℕ) : ℝ) * ω m
  rw [cyclicExponent_eq_sum_lTilde ω kLast, Fin.sum_univ_castSucc, sub_self,
    show closeFreqLoop (n + 1) ω kLast = -∑ j : Fin n, ω j by
      rw [closeFreqLoop_apply, dite_eq_right (by simp [kLast] : ¬ kLast.val < n + 1 - 1)]; rfl,
    show lTilde (n + 1) 0 = (n : ℝ) / ((n + 1 : ℕ) : ℝ) by simp [lTilde]]
  simp_rw [fun j : Fin n => show
      lTilde (n + 1) (j.castSucc - kLast) * closeFreqLoop (n + 1) ω j.castSucc =
        ((n - (j.val + 1) : ℕ) : ℝ) / ((n + 1 : ℕ) : ℝ) * ω j from by
    have hsub : (j.castSucc - kLast).val = j.val + 1 := by
      rw [fin_sub_val_of_lt (show j.castSucc.val < kLast.val from j.isLt)]
      change n + 1 - n + j.val = j.val + 1; omega
    rw [closeFreqLoop_apply, dite_eq_left (show j.castSucc.val < n + 1 - 1 from j.isLt)]
    simp only [lTilde, hsub]; rfl]
  rw [mul_neg, ← sub_eq_add_neg, neg_sub, Finset.mul_sum, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [div_mul_eq_mul_div, div_mul_eq_mul_div, ← sub_div, ← sub_mul,
    show (n : ℝ) - ((n - (j.val + 1) : ℕ) : ℝ) = ((j.val + 1 : ℕ) : ℝ) by
      rw [← Nat.cast_sub (Nat.sub_le _ _), Nat.sub_sub_self j.isLt]]
  exact mul_div_right_comm _ _ _

theorem maxCyclicExponent_single_coord {q : ℕ} [NeZero q] (hq : 2 ≤ q) (i : Fin (q - 1))
    (c : ℝ) :
    maxCyclicExponent q (fun j => if j = i then c else 0) =
      max (-(((q - (i.val + 1) : ℕ) : ℝ) / (q : ℝ)) * c)
        (((i.val + 1 : ℕ) : ℝ) / (q : ℝ) * c) := by
  let ω : Fin (q - 1) → ℝ := fun j => if j = i then c else 0
  let iCast : Fin q := ⟨i.val, by omega⟩
  let iLast : Fin q := ⟨q - 1, by omega⟩
  have hcast_i : iCast.val = i.val := rfl
  have hloop : ∀ s : Fin q,
      closeFreqLoop q ω s = (if s = iCast then c else 0) + (if s = iLast then -c else 0) := by
    intro s; by_cases hs : s.val < q - 1
    · have hs_eq : (⟨s.val, hs⟩ = i) ↔ s = iCast :=
        ⟨fun h => Fin.ext (by simpa [iCast] using congrArg Fin.val h),
         fun h => Fin.ext (by simpa [iCast] using congrArg Fin.val h)⟩
      rw [closeFreqLoop_apply, dite_eq_left hs]
      simp [ω, hs_eq, show s ≠ iLast from fun h => by rw [h] at hs; simp [iLast] at hs]
    · obtain rfl : s = iLast := Fin.ext (by simp [iLast]; omega)
      rw [closeFreqLoop_apply, dite_eq_right hs,
        ite_eq_right (Fin.ne_of_val_ne (by simp [iCast, iLast]; omega)).symm,
        ite_eq_left rfl, zero_add]; simp [ω]
  have hk_formula : ∀ k : Fin q, cyclicExponent q ω k =
      if k.val ≤ i.val then -(((q - (i.val + 1) : ℕ) : ℝ) / (q : ℝ)) * c
      else ((i.val + 1 : ℕ) : ℝ) / (q : ℝ) * c := fun k => by
    rw [cyclicExponent_eq_sum_lTilde ω k]
    simp only [hloop, mul_add, Finset.sum_add_distrib, mul_ite, mul_zero, Finset.sum_ite_eq',
      Finset.mem_univ, ite_true]
    have hl_last : lTilde q (iLast - k) = (k.val : ℝ) / (q : ℝ) := by
      have hsub : (iLast - k).val = q - 1 - k.val :=
        Fin.sub_val_of_le (show k ≤ iLast from by change k.val ≤ q - 1; omega)
      simp only [lTilde, hsub, show q - 1 - (q - 1 - k.val) = k.val by omega]
    by_cases hki : k.val ≤ i.val
    · rw [ite_eq_left hki, hl_last]
      have hl_cast :
          lTilde q (iCast - k) = ((k.val + (q - (i.val + 1)) : ℕ) : ℝ) / (q : ℝ) := by
        simp only [lTilde, Fin.sub_val_of_le (show k ≤ iCast from hki), hcast_i]
        congr 2; omega
      rw [hl_cast, Nat.cast_add]; ring
    · rw [ite_eq_right hki, hl_last]
      have hsub : ((q - 1 - (q - k.val + i.val) : ℕ) : ℝ) + ((i.val + 1 : ℕ) : ℝ) =
          (k.val : ℝ) := by
        exact_mod_cast (by omega : q - 1 - (q - k.val + i.val) + (i.val + 1) = k.val)
      have hl_cast :
          lTilde q (iCast - k) = ((k.val : ℝ) - ((i.val + 1 : ℕ) : ℝ)) / (q : ℝ) := by
        simp only [lTilde,
          fin_sub_val_of_lt (show iCast.val < k.val by change i.val < k.val; omega), hcast_i]
        rw [eq_sub_of_add_eq hsub]
      rw [hl_cast]; ring
  refine le_antisymm (Finset.sup'_le _ _ fun k _ => by rw [hk_formula k]; split_ifs <;> simp)
    (max_le ?_ ?_)
  · have h0 := le_maxCyclicExponent ω 0; rwa [hk_formula 0, ite_eq_left (by simp)] at h0
  · have hlast := le_maxCyclicExponent ω iLast
    rwa [hk_formula iLast, ite_eq_right (by simp [iLast]; omega)] at hlast

theorem maxCyclicExponent_single_coord_ge {q : ℕ} [NeZero q] (hq : 2 ≤ q) (i : Fin (q - 1))
    (c : ℝ) :
    ((min (i.val + 1) (q - (i.val + 1)) : ℕ) : ℝ) / (q : ℝ) * |c| ≤
      maxCyclicExponent q (fun j => if j = i then c else 0) := by
  rw [maxCyclicExponent_single_coord hq]
  rcases le_total 0 c with hc | hc
  · rw [abs_of_nonneg hc]; refine le_trans ?_ (le_max_right _ _)
    gcongr; exact Nat.min_le_left _ _
  · rw [abs_of_nonpos hc]; refine le_trans ?_ (le_max_left _ _)
    rw [neg_mul, ← mul_neg]; gcongr
    · exact neg_nonneg.mpr hc
    · exact Nat.min_le_right _ _

theorem maxCyclicExponent_zero_coord_neg {q : ℕ} [NeZero q] (hq : 2 ≤ q) {c : ℝ}
    (hc : c ≤ 0) :
    maxCyclicExponent q (fun j : Fin (q - 1) => if j = ⟨0, by omega⟩ then c else 0) =
      ((q - 1 : ℕ) : ℝ) / (q : ℝ) * |c| := by
  rw [maxCyclicExponent_single_coord hq ⟨0, by omega⟩ c]
  simp only [zero_add, abs_of_nonpos hc, neg_mul]; rw [← mul_neg]
  exact max_eq_left ((mul_nonpos_of_nonneg_of_nonpos (by positivity) hc).trans
    (mul_nonneg (by positivity) (neg_nonneg.mpr hc)))

theorem maxCyclicExponent_last_coord_pos {q : ℕ} [NeZero q] (hq : 2 ≤ q) {c : ℝ}
    (hc : 0 ≤ c) :
    maxCyclicExponent q (fun j : Fin (q - 1) => if j = ⟨q - 2, by omega⟩ then c else 0) =
      ((q - 1 : ℕ) : ℝ) / (q : ℝ) * |c| := by
  rw [maxCyclicExponent_single_coord hq ⟨q - 2, by omega⟩ c]
  simp only [show q - 2 + 1 = q - 1 by omega, abs_of_nonneg hc]
  exact max_eq_right ((mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (by positivity)) hc).trans
    (mul_nonneg (by positivity) hc))

/-- **Sharp $L^1$ decay theorem**: if $F \ge 0$ is cyclic-symmetric and
$F(\vec{\omega}) e^{-\beta \vec{\ell}_q \cdot \vec{\omega}}$ is integrable, then
$F(\vec{\omega}) e^{\beta M_q(\vec{\omega})}$ is integrable with integral at most
$q \int F(\vec{\omega}) e^{-\beta \vec{\ell}_q \cdot \vec{\omega}}\, d\vec{\omega}$. -/
theorem integrable_mul_exp_maxCyclicExponent {q : ℕ} [NeZero q]
    {F : (Fin (q - 1) → ℝ) → ℝ} {β : ℝ}
    (hnn : ∀ ω, 0 ≤ F ω) (hsym : IsCyclicSymmetric q F)
    (hwb : Integrable (fun ω : Fin (q - 1) → ℝ =>
      F ω * Real.exp (-β * ∑ m, ω m * ladderShift q m))) :
    Integrable (fun ω : Fin (q - 1) → ℝ => F ω * Real.exp (β * maxCyclicExponent q ω)) ∧
      ∫ ω : Fin (q - 1) → ℝ, F ω * Real.exp (β * maxCyclicExponent q ω) ≤
        (q : ℝ) * ∫ ω : Fin (q - 1) → ℝ,
          F ω * Real.exp (-β * ∑ m, ω m * ladderShift q m) := by
  let g : (Fin (q - 1) → ℝ) → ℝ := fun ω => F ω * Real.exp (-β * ∑ m, ω m * ladderShift q m)
  let h : Fin q → (Fin (q - 1) → ℝ) → ℝ := fun k ω => F ω * Real.exp (β * cyclicExponent q ω k)
  have h_eq_comp : ∀ k : Fin q, ∀ ω : Fin (q - 1) → ℝ,
      h k ω = g ((freqCyclicShift q)^[k.val] ω) := fun k ω => by
    dsimp only [h, g]; rw [hsym.iterate k.val ω, cyclicExponent_apply, mul_neg, neg_mul]
    simp_rw [mul_comm (ladderShift q _)]
  have h_int : ∀ k : Fin q, Integrable (h k) := fun k => by
    rw [show h k = fun ω => g ((freqCyclicShift q)^[k.val] ω) from funext (h_eq_comp k)]
    exact ((measurePreserving_freqCyclicShift_iterate q k.val).integrable_comp
      hwb.aestronglyMeasurable).mpr hwb
  have h_sum_int : Integrable (fun ω => ∑ k : Fin q, h k ω) :=
    integrable_finsetSum Finset.univ fun k _ => h_int k
  have h_aestrong : AEStronglyMeasurable
      (fun ω : Fin (q - 1) → ℝ => F ω * Real.exp (β * maxCyclicExponent q ω)) volume := by
    have hF_meas : AEStronglyMeasurable F volume := by
      refine (hwb.aestronglyMeasurable.mul
        (by fun_prop : Continuous fun ω : Fin (q - 1) → ℝ =>
          Real.exp (β * ∑ m, ω m * ladderShift q m)).aestronglyMeasurable).congr
        (.of_forall fun ω => ?_)
      change g ω * Real.exp (β * ∑ m, ω m * ladderShift q m) = F ω
      dsimp only [g]
      rw [mul_assoc, ← Real.exp_add, neg_mul, neg_add_cancel, Real.exp_zero, mul_one]
    exact hF_meas.mul (Real.continuous_exp.comp
      (continuous_const.mul (continuous_maxCyclicExponent q))).aestronglyMeasurable
  have h_dom : ∀ ω : Fin (q - 1) → ℝ,
      ‖F ω * Real.exp (β * maxCyclicExponent q ω)‖ ≤ ∑ k : Fin q, h k ω := fun ω => by
    rw [Real.norm_of_nonneg (mul_nonneg (hnn ω) (Real.exp_pos _).le)]
    obtain ⟨k₀, _, hk₀⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty (cyclicExponent q ω)
    rw [maxCyclicExponent_apply, hk₀]
    exact Finset.single_le_sum (f := fun k : Fin q => h k ω)
      (fun k _ => mul_nonneg (hnn ω) (Real.exp_pos _).le) (Finset.mem_univ k₀)
  have h_res_int : Integrable
      (fun ω : Fin (q - 1) → ℝ => F ω * Real.exp (β * maxCyclicExponent q ω)) :=
    h_sum_int.mono' h_aestrong (.of_forall h_dom)
  refine ⟨h_res_int, (integral_mono h_res_int h_sum_int fun ω => ?_).trans_eq ?_⟩
  · rw [← Real.norm_of_nonneg (mul_nonneg (hnn ω) (Real.exp_pos _).le)]; exact h_dom ω
  · rw [integral_finsetSum _ fun k _ => h_int k]
    have hk_val : ∀ k : Fin q, (∫ ω : Fin (q - 1) → ℝ, h k ω) =
        ∫ ω : Fin (q - 1) → ℝ, g ω := fun k => by
      have mp := measurePreserving_freqCyclicShift_iterate q k.val
      have hint := integral_map mp.measurable.aemeasurable (mp.map_eq ▸ hwb.aestronglyMeasurable)
      rw [mp.map_eq] at hint
      rw [show h k = fun ω => g ((freqCyclicShift q)^[k.val] ω) from funext (h_eq_comp k)]
      exact hint.symm
    simp_rw [hk_val, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; rfl

private lemma volume_slab_eq_top {q : ℕ} (hq : 2 ≤ q) :
    (volume : Measure (Fin (q - 1) → ℝ))
      {ω : Fin (q - 1) → ℝ | (∀ j : Fin (q - 1), j ≠ ⟨q - 2, by omega⟩ → |ω j| ≤ 1) ∧
          1 ≤ ω ⟨q - 2, by omega⟩} = ⊤ := by
  let last : Fin (q - 1) := ⟨q - 2, by omega⟩
  let s : Fin (q - 1) → Set ℝ := fun j => if j = last then Set.Ici 1 else Set.Icc (-1) 1
  have hset : {ω : Fin (q - 1) → ℝ | (∀ j, j ≠ last → |ω j| ≤ 1) ∧ 1 ≤ ω last} =
      Set.univ.pi s := by
    ext ω; change ((∀ j, j ≠ last → |ω j| ≤ 1) ∧ 1 ≤ ω last) ↔ ∀ j ∈ Set.univ, ω j ∈ s j
    simp only [Set.mem_univ, forall_true_left, s]
    refine ⟨fun ⟨h1, h2⟩ j => ?_, fun h => ⟨fun j hj => abs_le.mpr
      (by simpa [ite_eq_right hj] using h j), by simpa [ite_eq_left rfl] using h last⟩⟩
    split_ifs with hj
    · subst hj; exact h2
    · exact abs_le.mp (h1 j hj)
  rw [hset]
  change Measure.pi (fun _ : Fin (q - 1) => (volume : Measure ℝ)) (Set.univ.pi s) = ⊤
  rw [Measure.pi_pi, ← Finset.mul_prod_erase Finset.univ (fun j => (volume : Measure ℝ) (s j))
    (Finset.mem_univ last), show (volume : Measure ℝ) (s last) = ⊤ by simp [s]]
  exact ENNReal.top_mul ((Finset.prod_ne_zero_iff).mpr fun j hj => by
    simp [s, (Finset.mem_erase.mp hj).1])

private lemma exp_decay_scale_lt_on_slab {q : ℕ} (hq : 2 ≤ q)
    {F : (Fin (q - 1) → ℝ) → ℝ} {β c ω_max : ℝ}
    (hnn : ∀ ω, 0 ≤ F ω) (hsym : IsCyclicSymmetric q F)
    (hβ : 0 < β) (hc : 0 < c) (hω : 0 < ω_max)
    (hwb : Integrable (fun ω : Fin (q - 1) → ℝ =>
      F ω * Real.exp (-β * ∑ m, ω m * ladderShift q m)))
    (hlower : ∀ ω : Fin (q - 1) → ℝ,
      (∀ j : Fin (q - 1), j ≠ ⟨q - 2, by omega⟩ → |ω j| ≤ 1) →
      1 ≤ ω ⟨q - 2, by omega⟩ →
      c * Real.exp (-ω ⟨q - 2, by omega⟩ / ω_max) ≤ F ω) :
    ω_max < (q : ℝ) / (((q - 1 : ℕ) : ℝ) * β) := by
  by_contra hge; rw [not_lt] at hge
  have : NeZero q := ⟨by omega⟩
  have hint := (integrable_mul_exp_maxCyclicExponent hnn hsym hwb).1
  let last : Fin (q - 1) := ⟨q - 2, by omega⟩
  let S : Set (Fin (q - 1) → ℝ) :=
    {ω | (∀ j : Fin (q - 1), j ≠ last → |ω j| ≤ 1) ∧ 1 ≤ ω last}
  let ε : ℝ := c * Real.exp (-β * ((q - 1 : ℕ) : ℝ))
  have hS_sub : S ⊆ {ω : Fin (q - 1) → ℝ | ε ≤ F ω * Real.exp (β * maxCyclicExponent q ω)} := by
    rintro ω ⟨hrest, hlast⟩
    have hexp_last :
        ((q - 1 : ℕ) : ℝ) / (q : ℝ) * ω last - ((q - 1 : ℕ) : ℝ) ≤ maxCyclicExponent q ω := by
      refine le_trans ?_ (le_maxCyclicExponent ω ⟨q - 1, by omega⟩)
      rw [cyclicExponent_last ω, ← Finset.add_sum_erase _ _ (Finset.mem_univ last),
        show last.val + 1 = q - 1 from by simp [last]; omega]
      have hterm : ∀ m ∈ Finset.univ.erase last,
          -(1 : ℝ) ≤ ((m.val + 1 : ℕ) : ℝ) / (q : ℝ) * ω m := fun m hm => by
        rcases abs_le.mp (hrest m (Finset.mem_erase.mp hm).1) with ⟨hm_lo, _⟩
        have hc0 : 0 ≤ ((m.val + 1 : ℕ) : ℝ) / (q : ℝ) := by positivity
        have hc1 : ((m.val + 1 : ℕ) : ℝ) / (q : ℝ) ≤ 1 := by
          rw [div_le_one (by positivity)]; exact_mod_cast (by omega : m.val + 1 ≤ q)
        nlinarith
      have hsum_le := Finset.sum_le_sum hterm
      simp only [Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ last),
        Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_neg, mul_one] at hsum_le
      have hq2 : ((q - 1 - 1 : ℕ) : ℝ) ≤ ((q - 1 : ℕ) : ℝ) := by exact_mod_cast Nat.sub_le _ _
      linarith
    have hrate : 0 ≤ β * (((q - 1 : ℕ) : ℝ) / (q : ℝ)) - 1 / ω_max := by
      have hq1_pos : (0 : ℝ) < ((q - 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
      have hq_le : (q : ℝ) ≤ ω_max * (((q - 1 : ℕ) : ℝ) * β) :=
        (div_le_iff₀ (by positivity)).mp hge
      have hdiv : 1 / ω_max ≤ β * (((q - 1 : ℕ) : ℝ) / (q : ℝ)) := by
        rw [mul_div_assoc', div_le_div_iff₀ hω (by positivity)]; nlinarith
      linarith
    have h3 : -β * ((q - 1 : ℕ) : ℝ) ≤ -ω last / ω_max + β * maxCyclicExponent q ω := by
      rw [show -ω last / ω_max + β * maxCyclicExponent q ω =
        -(1 / ω_max) * ω last + β * maxCyclicExponent q ω by ring]
      nlinarith [mul_nonneg hrate (by linarith : 0 ≤ ω last)]
    have hexp_ge : ε ≤ c * Real.exp (-ω last / ω_max) * Real.exp (β * maxCyclicExponent q ω) := by
      rw [mul_assoc, ← Real.exp_add]; exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr h3) hc.le
    exact le_trans hexp_ge
      (mul_le_mul_of_nonneg_right (hlower ω hrest hlast) (Real.exp_pos _).le)
  have hlt := lt_of_le_of_lt (measure_mono hS_sub)
    (hint.measure_ge_lt_top (mul_pos hc (Real.exp_pos _)))
  rw [volume_slab_eq_top hq] at hlt; exact absurd hlt (lt_irrefl _)

/-- **Sharp exponential decay-scale bound**: if a cyclic-symmetric nonnegative $F$ makes
$F(\vec{\omega}) e^{-\beta \vec{\ell}_q \cdot \vec{\omega}}$ integrable ($\beta > 0$) and
admits a norm lower tail $F(\vec{\omega}) \ge c \exp(-\|\vec{\omega}\| / \omega_{\max})$
($c > 0$), then necessarily $\omega_{\max} < \frac{q}{(q - 1)\beta}$. -/
theorem exp_decay_scale_lt_sharp_bound {q : ℕ} (hq : 2 ≤ q)
    {F : (Fin (q - 1) → ℝ) → ℝ} {β c ω_max : ℝ}
    (hnn : ∀ ω, 0 ≤ F ω) (hsym : IsCyclicSymmetric q F)
    (hβ : 0 < β) (hc : 0 < c) (hω : 0 < ω_max)
    (hwb : Integrable (fun ω : Fin (q - 1) → ℝ =>
      F ω * Real.exp (-β * ∑ m, ω m * ladderShift q m)))
    (hlower : ∀ ω : Fin (q - 1) → ℝ, c * Real.exp (-‖ω‖ / ω_max) ≤ F ω) :
    ω_max < (q : ℝ) / (((q - 1 : ℕ) : ℝ) * β) := by
  refine exp_decay_scale_lt_on_slab hq hnn hsym hβ hc hω hwb fun ω hrest hlast => ?_
  have hnorm : ‖ω‖ = ω ⟨q - 2, by omega⟩ := by
    refine le_antisymm ?_ (le_trans (le_abs_self _) (norm_le_pi_norm ω ⟨q - 2, by omega⟩))
    rw [pi_norm_le_iff_of_nonneg (by linarith)]
    intro j; by_cases hj : j = ⟨q - 2, by omega⟩
    · subst hj; exact (abs_of_nonneg (by linarith)).le
    · exact (hrest j hj).trans hlast
  simpa only [hnorm] using hlower ω

theorem exp_decay_scale_le_sharp_bound {q : ℕ} (hq : 2 ≤ q)
    {F : (Fin (q - 1) → ℝ) → ℝ} {β c ω_max : ℝ}
    (hnn : ∀ ω, 0 ≤ F ω) (hsym : IsCyclicSymmetric q F)
    (hβ : 0 < β) (hc : 0 < c) (hω : 0 < ω_max)
    (hwb : Integrable (fun ω : Fin (q - 1) → ℝ =>
      F ω * Real.exp (-β * ∑ m, ω m * ladderShift q m)))
    (hlower : ∀ ω : Fin (q - 1) → ℝ, c * Real.exp (-‖ω‖ / ω_max) ≤ F ω) :
    ω_max ≤ (q : ℝ) / (((q - 1 : ℕ) : ℝ) * β) :=
  (exp_decay_scale_lt_sharp_bound hq hnn hsym hβ hc hω hwb hlower).le

theorem exp_decay_scale_lt_sharp_bound_euclidean {q : ℕ} (hq : 2 ≤ q)
    {F : (Fin (q - 1) → ℝ) → ℝ} {β c ω_max : ℝ}
    (hnn : ∀ ω, 0 ≤ F ω) (hsym : IsCyclicSymmetric q F)
    (hβ : 0 < β) (hc : 0 < c) (hω : 0 < ω_max)
    (hwb : Integrable (fun ω : Fin (q - 1) → ℝ =>
      F ω * Real.exp (-β * ∑ m, ω m * ladderShift q m)))
    (hlower : ∀ ω : Fin (q - 1) → ℝ, c * Real.exp (-‖WithLp.toLp 2 ω‖ / ω_max) ≤ F ω) :
    ω_max < (q : ℝ) / (((q - 1 : ℕ) : ℝ) * β) := by
  refine exp_decay_scale_lt_on_slab hq hnn hsym hβ
    (mul_pos hc (Real.exp_pos (-((q - 1 : ℕ) : ℝ) / ω_max))) hω hwb fun ω hrest hlast => ?_
  let last : Fin (q - 1) := ⟨q - 2, by omega⟩
  have heuc : ‖WithLp.toLp 2 ω‖ ≤ ((q - 1 : ℕ) : ℝ) + ω last := by
    rw [EuclideanSpace.norm_eq]
    have hsq : ∑ m : Fin (q - 1), ‖(WithLp.toLp 2 ω) m‖ ^ 2 ≤
        (((q - 1 : ℕ) : ℝ) + ω last) ^ 2 := by
      change ∑ m : Fin (q - 1), ‖ω m‖ ^ 2 ≤ _
      rw [← Finset.add_sum_erase Finset.univ (fun m => ‖ω m‖ ^ 2) (Finset.mem_univ last)]
      have hterm : ∀ m ∈ Finset.univ.erase last, ‖ω m‖ ^ 2 ≤ (1 : ℝ) := fun m hm => by
        rw [Real.norm_eq_abs, sq_abs]
        rcases abs_le.mp (hrest m (Finset.mem_erase.mp hm).1) with ⟨h1, h2⟩; nlinarith
      have hsum_erase : ∑ m ∈ Finset.univ.erase last, ‖ω m‖ ^ 2 ≤ ((q - 1 - 1 : ℕ) : ℝ) :=
        (Finset.sum_le_sum hterm).trans_eq
          (by simp [Finset.card_erase_of_mem (Finset.mem_univ last)])
      have hq1_le : ((q - 1 - 1 : ℕ) : ℝ) ≤ ((q - 1 : ℕ) : ℝ) ^ 2 := by
        have h1 : ((q - 1 - 1 : ℕ) : ℝ) ≤ ((q - 1 : ℕ) : ℝ) := by exact_mod_cast Nat.sub_le _ _
        have h2 : (1 : ℝ) ≤ ((q - 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 1 ≤ q - 1)
        nlinarith
      rw [show ‖ω last‖ ^ 2 = (ω last) ^ 2 by rw [Real.norm_eq_abs, sq_abs]]
      nlinarith [mul_nonneg (Nat.cast_nonneg (q - 1)) (by linarith : 0 ≤ ω last)]
    exact (Real.sqrt_le_sqrt hsq).trans_eq (Real.sqrt_sq (by positivity))
  have hexp : Real.exp (-((q - 1 : ℕ) : ℝ) / ω_max) * Real.exp (-ω last / ω_max) ≤
      Real.exp (-‖WithLp.toLp 2 ω‖ / ω_max) := by
    rw [← Real.exp_add]; refine Real.exp_le_exp.mpr ?_
    rw [neg_div, neg_div, neg_div, ← neg_add, neg_le_neg_iff, ← add_div]
    exact div_le_div_of_nonneg_right heuc hω.le
  exact le_trans (by rw [mul_assoc]; exact mul_le_mul_of_nonneg_left hexp hc.le) (hlower ω)

/-! ### 3. Explicit Frequency-Decay Counterexamples -/

/-- Smooth positive even function $F(\omega) = \exp(-\beta \sqrt{1 + \omega^2})$ integrable
against $e^{-\beta \omega / 2}$ with exponential decay scale $\omega_{\max} = 1 / \beta$. -/
noncomputable def counterexampleQ2Fn (β : ℝ) (ω : Fin 1 → ℝ) : ℝ :=
  Real.exp (-β * Real.sqrt (1 + (ω 0) ^ 2))

theorem counterexampleQ2Fn_def (β : ℝ) :
    counterexampleQ2Fn β = fun ω => Real.exp (-β * Real.sqrt (1 + (ω 0) ^ 2)) := by rfl

@[simp]
theorem counterexampleQ2Fn_apply (β : ℝ) (ω : Fin 1 → ℝ) :
    counterexampleQ2Fn β ω = Real.exp (-β * Real.sqrt (1 + (ω 0) ^ 2)) := by rfl

theorem counterexampleQ2Fn_pos (β : ℝ) (ω : Fin 1 → ℝ) : 0 < counterexampleQ2Fn β ω :=
  Real.exp_pos _

theorem counterexampleQ2Fn_continuous (β : ℝ) : Continuous (counterexampleQ2Fn β) := by
  change Continuous (fun ω : Fin 1 → ℝ => Real.exp (-β * Real.sqrt (1 + (ω 0) ^ 2))); fun_prop

theorem counterexampleQ2Fn_contDiff (β : ℝ) : ContDiff ℝ ⊤ (counterexampleQ2Fn β) := by
  rw [counterexampleQ2Fn_def]
  exact (contDiff_const.mul
    ((contDiff_const.add ((contDiff_apply ℝ _ (0 : Fin 1)).pow 2)).sqrt
      fun _ => by positivity)).exp

theorem counterexampleQ2Fn_cyclicSymmetric (β : ℝ) :
    IsCyclicSymmetric 2 (counterexampleQ2Fn β) := fun ω => by
  rw [freqCyclicShift_two, counterexampleQ2Fn_apply, counterexampleQ2Fn_apply,
    Pi.neg_apply, neg_sq]

theorem counterexampleQ2Fn_wellBehaviour {β : ℝ} (hβ : 0 < β) :
    Integrable (fun ω : Fin 1 → ℝ =>
      counterexampleQ2Fn β ω * Real.exp (-β * ∑ m, ω m * ladderShift 2 m)) := by
  refine (TauCeti.integrable_exp_neg_mul_norm volume (half_pos hβ)).mono'
    ((counterexampleQ2Fn_continuous β).mul (by fun_prop)).aestronglyMeasurable
    (.of_forall fun ω => ?_)
  rw [Real.norm_of_nonneg (mul_nonneg (counterexampleQ2Fn_pos β ω).le (Real.exp_pos _).le),
    counterexampleQ2Fn_apply, ← Real.exp_add, Fin.sum_univ_one, ladderShift_two]
  refine Real.exp_le_exp.mpr ?_
  have hnorm : ‖ω‖ = |ω 0| := by rw [Pi.norm_def]; simp
  have hsqrt : |ω 0| ≤ Real.sqrt (1 + (ω 0) ^ 2) := by
    rw [← Real.sqrt_sq_eq_abs]; exact Real.sqrt_le_sqrt (by linarith)
  rw [hnorm]; nlinarith [neg_le_abs (ω 0)]

theorem counterexampleQ2Fn_scale_bounds {β : ℝ} (hβ : 0 < β) (ω : Fin 1 → ℝ) :
    Real.exp (-β) * Real.exp (-‖ω‖ / (1 / β)) ≤ counterexampleQ2Fn β ω ∧
      counterexampleQ2Fn β ω ≤ Real.exp (-‖ω‖ / (1 / β)) := by
  have hnorm : ‖ω‖ = |ω 0| := by rw [Pi.norm_def]; simp
  have hsqrt_lo : |ω 0| ≤ Real.sqrt (1 + (ω 0) ^ 2) := by
    rw [← Real.sqrt_sq_eq_abs]; exact Real.sqrt_le_sqrt (by linarith)
  have hsqrt_hi : Real.sqrt (1 + (ω 0) ^ 2) ≤ 1 + |ω 0| := Real.sqrt_le_iff.mpr
    ⟨by positivity, by rw [add_pow_two, sq_abs]; nlinarith [abs_nonneg (ω 0)]⟩
  rw [counterexampleQ2Fn_apply, hnorm, one_div, div_inv_eq_mul, neg_mul]
  exact ⟨by rw [← Real.exp_add]; exact Real.exp_le_exp.mpr (by nlinarith),
    Real.exp_le_exp.mpr (by nlinarith)⟩

/-- Smooth counterexample disproving the inverted decay-scale bound
$\omega_{\max} \le \frac{q - 1}{q \beta}$ at $q = 2$. -/
theorem not_inverted_decay_scale_bound {β : ℝ} (hβ : 0 < β) :
    ∃ (F : (Fin 1 → ℝ) → ℝ) (ω_max : ℝ),
      0 < ω_max ∧ (∀ ω, 0 < F ω) ∧ ContDiff ℝ ⊤ F ∧ IsCyclicSymmetric 2 F ∧
        Integrable (fun ω : Fin 1 → ℝ => F ω * Real.exp (-β * ∑ m, ω m * ladderShift 2 m)) ∧
        (∀ ω, Real.exp (-β) * Real.exp (-‖ω‖ / ω_max) ≤ F ω ∧
          F ω ≤ Real.exp (-‖ω‖ / ω_max)) ∧
        ((2 - 1 : ℝ) / ((2 : ℝ) * β)) < ω_max := by
  refine ⟨counterexampleQ2Fn β, 1 / β, one_div_pos.mpr hβ, counterexampleQ2Fn_pos β,
    counterexampleQ2Fn_contDiff β, counterexampleQ2Fn_cyclicSymmetric β,
    counterexampleQ2Fn_wellBehaviour hβ, counterexampleQ2Fn_scale_bounds hβ, ?_⟩
  rw [show (2 - 1 : ℝ) / ((2 : ℝ) * β) = (1 / 2) * (1 / β) by ring]
  nlinarith [one_div_pos.mpr hβ]

/-- Positive smooth cyclic- and loop-reversal-symmetric function on $\mathbb{R}^3$ integrable
against $e^{-\beta \vec{\ell}_4 \cdot \vec{\omega}}$ that decays only as
$\exp(-\frac{5}{8}\beta R)$ along $(0, R, 0)$. -/
noncomputable def counterexampleQ4Fn (β : ℝ) (ω : Fin 3 → ℝ) : ℝ :=
  (∑ k : Fin 4, Real.exp (β * cyclicExponent 4 ω k))⁻¹ *
    Real.exp (-(β / 16) * (Real.sqrt (1 + (ω 0) ^ 2) + Real.sqrt (1 + (ω 1) ^ 2) +
      Real.sqrt (1 + (ω 2) ^ 2) + Real.sqrt (1 + (ω 0 + ω 1 + ω 2) ^ 2)))

theorem counterexampleQ4Fn_def (β : ℝ) : counterexampleQ4Fn β = fun ω =>
    (∑ k : Fin 4, Real.exp (β * cyclicExponent 4 ω k))⁻¹ *
      Real.exp (-(β / 16) * (Real.sqrt (1 + (ω 0) ^ 2) + Real.sqrt (1 + (ω 1) ^ 2) +
        Real.sqrt (1 + (ω 2) ^ 2) + Real.sqrt (1 + (ω 0 + ω 1 + ω 2) ^ 2))) := by rfl

@[simp]
theorem counterexampleQ4Fn_apply (β : ℝ) (ω : Fin 3 → ℝ) : counterexampleQ4Fn β ω =
    (∑ k : Fin 4, Real.exp (β * cyclicExponent 4 ω k))⁻¹ *
      Real.exp (-(β / 16) * (Real.sqrt (1 + (ω 0) ^ 2) + Real.sqrt (1 + (ω 1) ^ 2) +
        Real.sqrt (1 + (ω 2) ^ 2) + Real.sqrt (1 + (ω 0 + ω 1 + ω 2) ^ 2))) := by rfl

theorem counterexampleQ4Fn_pos (β : ℝ) (ω : Fin 3 → ℝ) : 0 < counterexampleQ4Fn β ω := by
  rw [counterexampleQ4Fn_apply]
  exact mul_pos (inv_pos.mpr (Finset.sum_pos (fun _ _ => Real.exp_pos _) Finset.univ_nonempty))
    (Real.exp_pos _)

theorem counterexampleQ4Fn_continuous (β : ℝ) : Continuous (counterexampleQ4Fn β) :=
  (Continuous.inv₀ (continuous_finsetSum _ fun k _ =>
    Real.continuous_exp.comp (continuous_const.mul (continuous_cyclicExponent 4 k)))
    (fun _ => ne_of_gt (Finset.sum_pos (fun _ _ => Real.exp_pos _) Finset.univ_nonempty))).mul
    (by fun_prop)

private lemma freqCyclicShift_four (ω : Fin 3 → ℝ) :
    freqCyclicShift 4 ω 0 = ω 1 ∧ freqCyclicShift 4 ω 1 = ω 2 ∧
      freqCyclicShift 4 ω 2 = -(ω 0 + ω 1 + ω 2) :=
  ⟨by rw [freqCyclicShift_apply, dite_eq_left (by decide)]; rfl,
   by rw [freqCyclicShift_apply, dite_eq_left (by decide)]; rfl,
   by rw [freqCyclicShift_apply, dite_eq_right (by decide), Fin.sum_univ_three]⟩

theorem counterexampleQ4Fn_cyclicSymmetric (β : ℝ) :
    IsCyclicSymmetric 4 (counterexampleQ4Fn β) := fun ω => by
  rw [counterexampleQ4Fn_apply, counterexampleQ4Fn_apply]
  have hsum_k : ∑ k : Fin 4, Real.exp (β * cyclicExponent 4 (freqCyclicShift 4 ω) k) =
      ∑ k : Fin 4, Real.exp (β * cyclicExponent 4 ω k) := by
    simp_rw [cyclicExponent_freqCyclicShift]
    exact Equiv.sum_comp (Equiv.addRight (1 : Fin 4))
      (fun k => Real.exp (β * cyclicExponent 4 ω k))
  rcases freqCyclicShift_four ω with ⟨h0, h1, h2⟩
  rw [hsum_k, h0, h1, h2, show ω 1 + ω 2 + -(ω 0 + ω 1 + ω 2) = -ω 0 by ring, neg_sq, neg_sq]
  congr 2; ring

private lemma cyclicExponent_four_vals (ω : Fin 3 → ℝ) :
    cyclicExponent 4 ω 0 = -(3 / 4 * ω 0 + 1 / 2 * ω 1 + 1 / 4 * ω 2) ∧
    cyclicExponent 4 ω 1 = 1 / 4 * ω 0 - 1 / 2 * ω 1 - 1 / 4 * ω 2 ∧
    cyclicExponent 4 ω 2 = 1 / 4 * ω 0 + 1 / 2 * ω 1 - 1 / 4 * ω 2 ∧
    cyclicExponent 4 ω 3 = 1 / 4 * ω 0 + 1 / 2 * ω 1 + 3 / 4 * ω 2 := by
  have hl0 : ladderShift 4 0 = 3 / 4 := by norm_num [ladderShift_apply]
  have hl1 : ladderShift 4 1 = 1 / 2 := by norm_num [ladderShift_apply]
  have hl2 : ladderShift 4 2 = 1 / 4 := by norm_num [ladderShift_apply]
  rcases freqCyclicShift_four ω with ⟨hs10, hs11, hs12⟩
  rcases freqCyclicShift_four (freqCyclicShift 4 ω) with ⟨hs20, hs21, hs22⟩
  rcases freqCyclicShift_four (freqCyclicShift 4 (freqCyclicShift 4 ω)) with ⟨hs30, hs31, hs32⟩
  refine ⟨?_, ?_, ?_, ?_⟩
  · change -∑ m : Fin 3, ladderShift 4 m * ω m = _
    rw [Fin.sum_univ_three, hl0, hl1, hl2]
  · change -∑ m : Fin 3, ladderShift 4 m * freqCyclicShift 4 ω m = _
    rw [Fin.sum_univ_three, hl0, hl1, hl2, hs10, hs11, hs12]; ring
  · change -∑ m : Fin 3, ladderShift 4 m * freqCyclicShift 4 (freqCyclicShift 4 ω) m = _
    rw [Fin.sum_univ_three, hl0, hl1, hl2, hs20, hs21, hs22, hs10, hs11, hs12]; ring
  · change -∑ m : Fin 3,
      ladderShift 4 m * freqCyclicShift 4 (freqCyclicShift 4 (freqCyclicShift 4 ω)) m = _
    rw [Fin.sum_univ_three, hl0, hl1, hl2, hs30, hs31, hs32, hs20, hs21, hs22, hs10, hs11,
      hs12]; ring

private lemma contDiff_cyclicExponent_four (k : Fin 4) :
    ContDiff ℝ ⊤ (fun ω : Fin 3 → ℝ => cyclicExponent 4 ω k) := by
  have h0 : ContDiff ℝ ⊤ (fun ω : Fin 3 → ℝ => ω 0) := contDiff_apply ℝ _ 0
  have h1 : ContDiff ℝ ⊤ (fun ω : Fin 3 → ℝ => ω 1) := contDiff_apply ℝ _ 1
  have h2 : ContDiff ℝ ⊤ (fun ω : Fin 3 → ℝ => ω 2) := contDiff_apply ℝ _ 2
  fin_cases k
  · change ContDiff ℝ ⊤ (fun ω : Fin 3 → ℝ => cyclicExponent 4 ω 0)
    rw [show (fun ω : Fin 3 → ℝ => cyclicExponent 4 ω 0) = _ from
      funext fun ω => (cyclicExponent_four_vals ω).1]
    exact (((contDiff_const.mul h0).add (contDiff_const.mul h1)).add
      (contDiff_const.mul h2)).neg
  · change ContDiff ℝ ⊤ (fun ω : Fin 3 → ℝ => cyclicExponent 4 ω 1)
    rw [show (fun ω : Fin 3 → ℝ => cyclicExponent 4 ω 1) = _ from
      funext fun ω => (cyclicExponent_four_vals ω).2.1]
    exact ((contDiff_const.mul h0).sub (contDiff_const.mul h1)).sub (contDiff_const.mul h2)
  · change ContDiff ℝ ⊤ (fun ω : Fin 3 → ℝ => cyclicExponent 4 ω 2)
    rw [show (fun ω : Fin 3 → ℝ => cyclicExponent 4 ω 2) = _ from
      funext fun ω => (cyclicExponent_four_vals ω).2.2.1]
    exact ((contDiff_const.mul h0).add (contDiff_const.mul h1)).sub (contDiff_const.mul h2)
  · change ContDiff ℝ ⊤ (fun ω : Fin 3 → ℝ => cyclicExponent 4 ω 3)
    rw [show (fun ω : Fin 3 → ℝ => cyclicExponent 4 ω 3) = _ from
      funext fun ω => (cyclicExponent_four_vals ω).2.2.2]
    exact ((contDiff_const.mul h0).add (contDiff_const.mul h1)).add (contDiff_const.mul h2)

theorem counterexampleQ4Fn_contDiff (β : ℝ) : ContDiff ℝ ⊤ (counterexampleQ4Fn β) := by
  rw [counterexampleQ4Fn_def]
  have h0 : ContDiff ℝ ⊤ (fun ω : Fin 3 → ℝ => ω 0) := contDiff_apply ℝ _ 0
  have h1 : ContDiff ℝ ⊤ (fun ω : Fin 3 → ℝ => ω 1) := contDiff_apply ℝ _ 1
  have h2 : ContDiff ℝ ⊤ (fun ω : Fin 3 → ℝ => ω 2) := contDiff_apply ℝ _ 2
  have hden : ContDiff ℝ ⊤ (fun ω : Fin 3 → ℝ =>
      ∑ k : Fin 4, Real.exp (β * cyclicExponent 4 ω k)) :=
    ContDiff.sum fun k _ => (contDiff_const.mul (contDiff_cyclicExponent_four k)).exp
  have hinv : ContDiff ℝ ⊤ (fun ω : Fin 3 → ℝ =>
      (∑ k : Fin 4, Real.exp (β * cyclicExponent 4 ω k))⁻¹) :=
    hden.fun_inv fun _ =>
      ne_of_gt (Finset.sum_pos (fun _ _ => Real.exp_pos _) Finset.univ_nonempty)
  have hs0 : ContDiff ℝ ⊤ (fun ω : Fin 3 → ℝ => Real.sqrt (1 + (ω 0) ^ 2)) :=
    (contDiff_const.add (h0.pow 2)).sqrt fun _ => by positivity
  have hs1 : ContDiff ℝ ⊤ (fun ω : Fin 3 → ℝ => Real.sqrt (1 + (ω 1) ^ 2)) :=
    (contDiff_const.add (h1.pow 2)).sqrt fun _ => by positivity
  have hs2 : ContDiff ℝ ⊤ (fun ω : Fin 3 → ℝ => Real.sqrt (1 + (ω 2) ^ 2)) :=
    (contDiff_const.add (h2.pow 2)).sqrt fun _ => by positivity
  have hs3 : ContDiff ℝ ⊤ (fun ω : Fin 3 → ℝ => Real.sqrt (1 + (ω 0 + ω 1 + ω 2) ^ 2)) :=
    (contDiff_const.add (((h0.add h1).add h2).pow 2)).sqrt fun _ => by positivity
  exact hinv.mul (contDiff_const.mul (((hs0.add hs1).add hs2).add hs3)).exp

theorem counterexampleQ4Fn_loopReversal (β : ℝ) (ω : Fin 3 → ℝ) :
    counterexampleQ4Fn β (fun j => -ω (Fin.rev j)) = counterexampleQ4Fn β ω := by
  let ω' : Fin 3 → ℝ := fun j => -ω (Fin.rev j)
  rcases cyclicExponent_four_vals ω with ⟨h0, h1, h2, h3⟩
  rcases cyclicExponent_four_vals ω' with ⟨h0', h1', h2', h3'⟩
  have hrev0 : ω' 0 = -ω 2 := rfl
  have hrev1 : ω' 1 = -ω 1 := rfl
  have hrev2 : ω' 2 = -ω 0 := rfl
  have hsum_k : ∑ k : Fin 4, Real.exp (β * cyclicExponent 4 ω' k) =
      ∑ k : Fin 4, Real.exp (β * cyclicExponent 4 ω k) := by
    simp only [Fin.sum_univ_four, h0', h1', h2', h3', h0, h1, h2, h3, hrev0, hrev1, hrev2]; ring_nf
  change counterexampleQ4Fn β ω' = counterexampleQ4Fn β ω
  rw [counterexampleQ4Fn_apply, counterexampleQ4Fn_apply, hsum_k, hrev0, hrev1, hrev2,
    show (-ω 2 + -ω 1 + -ω 0) ^ 2 = (ω 0 + ω 1 + ω 2) ^ 2 by ring, neg_sq, neg_sq, neg_sq]
  congr 2; ring

theorem counterexampleQ4Fn_wellBehaviour {β : ℝ} (hβ : 0 < β) :
    Integrable (fun ω : Fin 3 → ℝ =>
      counterexampleQ4Fn β ω * Real.exp (-β * ∑ m, ω m * ladderShift 4 m)) := by
  have hint_norm : Integrable (fun ω : Fin 3 → ℝ => Real.exp (-((β / 16) * ‖ω‖))) :=
    TauCeti.integrable_exp_neg_mul_norm volume (div_pos hβ (by norm_num))
  have hcont : Continuous (fun ω : Fin 3 → ℝ =>
      counterexampleQ4Fn β ω * Real.exp (-β * ∑ m, ω m * ladderShift 4 m)) :=
    (counterexampleQ4Fn_continuous β).mul (by fun_prop)
  refine hint_norm.mono' hcont.aestronglyMeasurable (.of_forall fun ω => ?_)
  rw [Real.norm_of_nonneg (mul_nonneg (counterexampleQ4Fn_pos β ω).le (Real.exp_pos _).le),
    counterexampleQ4Fn_apply]
  have hfrac : (∑ k : Fin 4, Real.exp (β * cyclicExponent 4 ω k))⁻¹ *
      Real.exp (-β * ∑ m, ω m * ladderShift 4 m) ≤ 1 := by
    rw [inv_mul_le_one₀ (Finset.sum_pos (fun _ _ => Real.exp_pos _) Finset.univ_nonempty),
      show -β * ∑ m, ω m * ladderShift 4 m = β * cyclicExponent 4 ω 0 by
        rw [cyclicExponent_zero]; ring]
    exact Finset.single_le_sum (f := fun k : Fin 4 => Real.exp (β * cyclicExponent 4 ω k))
      (fun _ _ => (Real.exp_pos _).le) (Finset.mem_univ (0 : Fin 4))
  have hsqrt_norm : ‖ω‖ ≤
      Real.sqrt (1 + (ω 0) ^ 2) + Real.sqrt (1 + (ω 1) ^ 2) +
        Real.sqrt (1 + (ω 2) ^ 2) + Real.sqrt (1 + (ω 0 + ω 1 + ω 2) ^ 2) := by
    rw [pi_norm_le_iff_of_nonneg (by positivity)]; intro j
    have hsq : ∀ x : ℝ, |x| ≤ Real.sqrt (1 + x ^ 2) := fun x => by
      rw [← Real.sqrt_sq_eq_abs]; exact Real.sqrt_le_sqrt (by linarith)
    fin_cases j <;> dsimp <;> linarith [hsq (ω 0), hsq (ω 1), hsq (ω 2), abs_nonneg (ω 0),
      abs_nonneg (ω 1), abs_nonneg (ω 2), Real.sqrt_nonneg (1 + (ω 0 + ω 1 + ω 2) ^ 2)]
  have hexp_le :
      Real.exp (-(β / 16) * (Real.sqrt (1 + (ω 0) ^ 2) + Real.sqrt (1 + (ω 1) ^ 2) +
        Real.sqrt (1 + (ω 2) ^ 2) + Real.sqrt (1 + (ω 0 + ω 1 + ω 2) ^ 2))) ≤
        Real.exp (-((β / 16) * ‖ω‖)) := Real.exp_le_exp.mpr (by nlinarith)
  rw [mul_assoc, mul_comm (Real.exp _), ← mul_assoc]
  simpa using mul_le_mul hfrac hexp_le (Real.exp_pos _).le (by positivity)

theorem counterexampleQ4Fn_axis1_lower_bound {β R : ℝ} (hβ : 0 < β) (hR : 0 ≤ R) :
    (1 / 4 : ℝ) * Real.exp (-β / 4) * Real.exp (-(5 * β / 8) * R) ≤
      counterexampleQ4Fn β (fun j => if j = 1 then R else 0) := by
  let ω : Fin 3 → ℝ := fun j => if j = 1 then R else 0
  have hmax : maxCyclicExponent 4 ω = R / 2 := by
    have h := maxCyclicExponent_single_coord (q := 4) (by omega) 1 R
    simp only [Fin.val_one] at h; norm_num at h
    exact h.trans ((max_eq_right (by linarith)).trans (by ring))
  have hsum_le : ∑ k : Fin 4, Real.exp (β * cyclicExponent 4 ω k) ≤
      4 * Real.exp (β * R / 2) := by
    have hterm : ∀ k : Fin 4, Real.exp (β * cyclicExponent 4 ω k) ≤ Real.exp (β * R / 2) :=
      fun k => Real.exp_le_exp.mpr (by
        have hk := le_maxCyclicExponent ω k; rw [hmax] at hk; nlinarith)
    exact (Finset.sum_le_sum fun k _ => hterm k).trans_eq
      (by simp [Finset.sum_const, nsmul_eq_mul])
  have hinv_ge : (1 / 4 : ℝ) * Real.exp (-β * R / 2) ≤
      (∑ k : Fin 4, Real.exp (β * cyclicExponent 4 ω k))⁻¹ := by
    have h1 := inv_anti₀ (Finset.sum_pos (fun _ _ => Real.exp_pos _) Finset.univ_nonempty) hsum_le
    rwa [mul_inv, ← Real.exp_neg, show -(β * R / 2) = -β * R / 2 by ring, ← one_div] at h1
  have hsqrt_le : Real.sqrt (1 + R ^ 2) ≤ 1 + R :=
    Real.sqrt_le_iff.mpr ⟨by linarith, by nlinarith⟩
  have hsqrt_sum :
      Real.sqrt (1 + (ω 0) ^ 2) + Real.sqrt (1 + (ω 1) ^ 2) +
        Real.sqrt (1 + (ω 2) ^ 2) + Real.sqrt (1 + (ω 0 + ω 1 + ω 2) ^ 2) ≤ 4 + 2 * R := by
    rw [show ω 0 = 0 by simp [ω], show ω 1 = R by simp [ω], show ω 2 = 0 by simp [ω]]
    norm_num; linarith
  have hexp2 : Real.exp (-β / 4 - (β / 8) * R) ≤
      Real.exp (-(β / 16) * (Real.sqrt (1 + (ω 0) ^ 2) + Real.sqrt (1 + (ω 1) ^ 2) +
        Real.sqrt (1 + (ω 2) ^ 2) + Real.sqrt (1 + (ω 0 + ω 1 + ω 2) ^ 2))) :=
    Real.exp_le_exp.mpr (by nlinarith)
  change _ ≤ counterexampleQ4Fn β ω
  rw [counterexampleQ4Fn_apply,
    show (1 / 4 : ℝ) * Real.exp (-β / 4) * Real.exp (-(5 * β / 8) * R) =
      ((1 / 4 : ℝ) * Real.exp (-β * R / 2)) * Real.exp (-β / 4 - (β / 8) * R) by
    rw [mul_assoc _ (Real.exp (-β / 4)), ← Real.exp_add, mul_assoc (1 / 4 : ℝ), ← Real.exp_add]
    congr 2; ring]
  exact mul_le_mul hinv_ge hexp2 (Real.exp_pos _).le (by positivity)

/-- Smooth counterexample disproving uniform $\exp(-\beta \frac{q-1}{q} |\omega_i|)$ decay
across all coordinate axes at $q = 4$. -/
theorem not_uniform_three_fourths_decay_of_cyclic_wellBehaviour {β : ℝ} (hβ : 0 < β) :
    ∃ F : (Fin 3 → ℝ) → ℝ,
      (∀ ω, 0 < F ω) ∧ ContDiff ℝ ⊤ F ∧ IsCyclicSymmetric 4 F ∧
        (∀ ω, F (fun j => -ω (Fin.rev j)) = F ω) ∧
        Integrable (fun ω : Fin 3 → ℝ => F ω * Real.exp (-β * ∑ m, ω m * ladderShift 4 m)) ∧
        ∃ i : Fin 3, ∀ C R₀ : ℝ, ∃ R : ℝ,
          R₀ ≤ R ∧ C * Real.exp (-((4 - 1 : ℝ) / 4) * β * R) <
            F (fun j => if j = i then R else 0) := by
  refine ⟨counterexampleQ4Fn β, counterexampleQ4Fn_pos β, counterexampleQ4Fn_contDiff β,
    counterexampleQ4Fn_cyclicSymmetric β, counterexampleQ4Fn_loopReversal β,
    counterexampleQ4Fn_wellBehaviour hβ, 1, fun C R₀ => ?_⟩
  let R : ℝ := max (max 0 R₀) (8 * (4 * Real.exp (β / 4) * |C|) / β)
  have hR0 : 0 ≤ R := (le_max_left _ _).trans (le_max_left _ _)
  refine ⟨R, (le_max_right _ _).trans (le_max_left _ _), ?_⟩
  have hβR : 4 * Real.exp (β / 4) * |C| ≤ (β / 8) * R := by
    have := mul_le_mul_of_nonneg_left
      (le_max_right (max 0 R₀) (8 * (4 * Real.exp (β / 4) * |C|) / β))
      (div_nonneg hβ.le (by norm_num : (0 : ℝ) ≤ 8))
    rwa [show (β / 8) * (8 * (4 * Real.exp (β / 4) * |C|) / β) =
      4 * Real.exp (β / 4) * |C| by field_simp [hβ.ne']] at this
  have hexp_gt : 4 * Real.exp (β / 4) * C < Real.exp ((β / 8) * R) := by
    nlinarith [Real.add_one_le_exp ((β / 8) * R), le_abs_self C, Real.exp_pos (β / 4)]
  have hmul := mul_lt_mul_of_pos_left hexp_gt
    (mul_pos (by norm_num : (0 : ℝ) < 1 / 4) (Real.exp_pos (-β / 4)))
  have hcoef : C < (1 / 4 : ℝ) * Real.exp (-β / 4) * Real.exp ((β / 8) * R) := by
    rwa [show (1 / 4 : ℝ) * Real.exp (-β / 4) * (4 * Real.exp (β / 4) * C) =
      (Real.exp (-β / 4) * Real.exp (β / 4)) * C by ring,
      show Real.exp (-β / 4) * Real.exp (β / 4) = 1 by
        rw [← Real.exp_add, show -β / 4 + β / 4 = 0 by ring, Real.exp_zero], one_mul] at hmul
  have hlt1 : C * Real.exp (-((4 - 1 : ℝ) / 4) * β * R) <
      (1 / 4 : ℝ) * Real.exp (-β / 4) * Real.exp (-(5 * β / 8) * R) := by
    rw [show Real.exp (-(5 * β / 8) * R) =
      Real.exp ((β / 8) * R) * Real.exp (-((4 - 1 : ℝ) / 4) * β * R) by
        rw [← Real.exp_add]; congr 1; ring]
    linarith [mul_lt_mul_of_pos_right hcoef (Real.exp_pos (-((4 - 1 : ℝ) / 4) * β * R))]
  exact lt_of_lt_of_le hlt1 (counterexampleQ4Fn_axis1_lower_bound hβ hR0)

end Papers.arxiv_2204_11679

end
