module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tan Wan, L. Jeff Hong, "Large-Scale
   Inventory Optimization: A Recurrent-Neural-Networks-Inspired Simulation Approach",
   arXiv:2201.05868v1, https://arxiv.org/abs/2201.05868. Original paper copyright (c) 2022 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2201_05868.GradientDefs
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Equivalence of Back-Propagation and IPA Sample-Path Gradients

This module proves that the sign-repaired reverse-mode Back-Propagation procedure (Algorithms 3
and 4, `bpGradient`) computes the exact same sample-path cumulative cost gradient vector as the
forward-mode Infinitesimal Perturbation Analysis procedure (Algorithm 2, `ipaGradient`) from
Tan Wang and L. Jeff Hong, *Large-Scale Inventory Optimization: A
Recurrent-Neural-Networks-Inspired Simulation Approach* (`arXiv:2201.05868v1`), under standard
Lean axioms.

## Main declarations

* `Papers.arxiv_2201_05868.bpGradient_eq_ipaGradient`: sample-path gradient identity between
  reverse-mode Back-Propagation (`bpGradient`) and forward-mode IPA (`ipaGradient`) for every
  non-negative BOM matrix and positive lead-time schedule.
* `Papers.arxiv_2201_05868.toLp_bpGradient_eq_toLp_ipaGradient`: `EuclideanSpace` corollary of
  `bpGradient_eq_ipaGradient`.

## Source correspondence

* Section 2.2 (`main.tex:154`) and Section 5.1.2 (`main.tex:517-619`), Algorithms 2–4
  (`alg:IPA`, `alg:bp-part1`, `alg:bp-part2`).
-/

public section

namespace Papers.arxiv_2201_05868

open Matrix BigOperators

section PrivateHelpers

private theorem ite_true_of {α : Type*} {p : Prop} [Decidable p] (hp : p) (a b : α) :
    (if p then a else b) = a := by split_ifs; rfl

private theorem ite_false_of {α : Type*} {p : Prop} [Decidable p] (hp : ¬ p) (a b : α) :
    (if p then a else b) = b := by split_ifs; rfl

private theorem vecMul_eq_sum {n : ℕ} (v : Fin n → ℝ) (M : Matrix (Fin n) (Fin n) ℝ)
    (m : Fin n) : (v ᵥ* M) m = ∑ i : Fin n, v i * M i m := by
  simp [Matrix.vecMul_apply, dotProduct]

private theorem sum_map_finRange {M : Type*} [AddCommMonoid M] (n : ℕ) (f : Fin n → M) :
    ((List.finRange n).map f).sum = ∑ i : Fin n, f i := by
  induction n with
  | zero => simp
  | succ _ ih =>
    rw [List.finRange_succ, List.map_cons, List.sum_cons, List.map_map,
      ih (f ∘ Fin.succ), Fin.sum_univ_succ]; rfl

private theorem foldl_filter_add_eq_sum {α M : Type*} [AddCommMonoid M]
    (l : List α) (p : α → Bool) (f : α → M) (hf : ∀ x, p x = false → f x = 0) (init : M) :
    (l.filter p).foldl (fun acc x ↦ acc + f x) init = init + (l.map f).sum := by
  induction l generalizing init with
  | nil => simp
  | cons x _ ih => cases hpx : p x <;> simp [List.filter, hpx, hf, ih, add_assoc]

private theorem foldl_update_arrival_apply {n : ℕ} (L : List (Fin n × ℕ))
    (t : ℕ) (v : Fin n → ℝ) (g₀ : ℕ → Fin n → ℝ) (w : ℕ) (j : Fin n) :
    (L.foldl (fun g pair ↦
      Function.update g (t - pair.2) (Function.update (g (t - pair.2)) pair.1 (v pair.1)))
      g₀) w j =
      (by classical exact if ∃ pair ∈ L, t - pair.2 = w ∧ pair.1 = j then v j else g₀ w j) := by
  induction L generalizing g₀ with
  | nil => simp
  | cons p ps ih =>
    simp only [List.foldl_cons, ih]; classical
    by_cases hex : ∃ pair ∈ ps, t - pair.2 = w ∧ pair.1 = j
    · rcases hex with ⟨q, hq, hw, hj⟩
      rw [ite_true_of ⟨q, hq, hw, hj⟩, ite_true_of ⟨q, List.mem_cons_of_mem p hq, hw, hj⟩]
    · by_cases hp : t - p.2 = w ∧ p.1 = j
      · rcases hp with ⟨hw, hj⟩
        rw [ite_false_of hex, ite_true_of ⟨p, List.mem_cons_self, hw, hj⟩]; subst hw hj; simp
      · have hex' : ¬ ∃ pair ∈ p :: ps, t - pair.2 = w ∧ pair.1 = j := by
          rintro ⟨q, hmem, hw, hj⟩
          exact (List.mem_cons.mp hmem).elim (fun h ↦ hp (h ▸ ⟨hw, hj⟩)) (hex ⟨q, ·, hw, hj⟩)
        rw [ite_false_of hex, ite_false_of hex']
        by_cases hw : w = t - p.2
        · subst hw; simp [Function.update_self, Function.update_of_ne (fun h ↦ hp ⟨rfl, h.symm⟩)]
        · simp [Function.update_of_ne hw]

private theorem isRawMaterial_of_not_nonempty {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    {i : Fin n} (hne : ¬ (upstreamItems A i).Nonempty) : IsRawMaterial A i := by
  rw [upstreamItems_nonempty_iff, isProductionItem_iff] at hne
  push Not at hne; exact (isRawMaterial_iff A i).mpr hne

private theorem mul_apply_of_offDiag_zero {n : ℕ} (D M : Matrix (Fin n) (Fin n) ℝ)
    (i m : Fin n) (hD : ∀ k : Fin n, i ≠ k → D i k = 0) :
    (D * M) i m = D i i * M i m := by
  rw [Matrix.mul_apply]
  exact Finset.sum_eq_single i (fun k _ hki ↦ by simp [hD k hki.symm])
    (fun hi ↦ (hi (Finset.mem_univ i)).elim)

variable {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (iInit : Fin n → ℝ)
  (dOut : ℕ → Fin n → ℝ) (leadTime : ℕ → Fin n → ℕ) (h p : Fin n → ℝ)
  (s : EuclideanSpace ℝ (Fin n))

local notation "simAt" => tensorizedSimRun A iInit dOut leadTime h p s
local notation "ipaAt" => ipaRun A iInit dOut leadTime h p s
local notation "tapeAt" => bpPart1 A iInit dOut leadTime h p s

private theorem simRun_succ_fields (t : ℕ) :
    (simAt (t + 1)).ord =
      iterOrderVec A (simAt (t + 1)).ip (dOut (t + 1)) s.ofLp (bomLayerCount A - 1) ∧
    (simAt (t + 1)).i0 = (fun i ↦ max 0 ((simAt (t + 1)).iTemp i)) ∧
    (simAt (t + 1)).iNeed = ((simAt (t + 1)).ord + (simAt t).ordBacklog) ᵥ* Aᵀ ∧
    (simAt (t + 1)).fill = fillRateVec (simAt (t + 1)).i0 (simAt (t + 1)).iNeed ∧
    (simAt (t + 1)).prod =
      prodQtyVec A (simAt (t + 1)).fill (simAt (t + 1)).ord (simAt t).ordBacklog ∧
    (simAt (t + 1)).ordBacklog =
      (simAt (t + 1)).ord + (simAt t).ordBacklog - (simAt (t + 1)).prod := by
  rw [tensorizedSimRun_succ, tensorizedSimStep_def]; exact ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

private theorem ipaRun_succ_fields (t : ℕ) :
    (ipaAt (t + 1)).dIP = (ipaAt t).dIP + (ipaAt t).dO - A * (ipaAt t).dO ∧
    (ipaAt (t + 1)).dO = iterOrderJacobian A (simAt (t + 1)).ip (dOut (t + 1)) s.ofLp
      (ipaAt (t + 1)).dIP (bomLayerCount A - 1) ∧
    (ipaAt (t + 1)).dBOut = diagNegIndLeZero (simAt (t + 1)).iTemp *
      ((ipaAt t).dI + (ipaAt t).dP (t + 1) - (ipaAt t).dBOut) ∧
    (ipaAt (t + 1)).dI = diagIndGtZero (simAt (t + 1)).iTemp *
      ((ipaAt t).dI + (ipaAt t).dP (t + 1) - (ipaAt t).dBOut) - A * (ipaAt (t + 1)).dM ∧
    (ipaAt (t + 1)).dOB = (ipaAt (t + 1)).dO + (ipaAt t).dOB - (ipaAt (t + 1)).dM ∧
    (ipaAt (t + 1)).dC = (h ᵥ* (ipaAt (t + 1)).dI) + (p ᵥ* (ipaAt (t + 1)).dBOut) ∧
    (ipaAt (t + 1)).dCSum = (ipaAt t).dCSum + (ipaAt (t + 1)).dC := by
  rw [ipaRun_succ, ipaStep_def]; exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

private theorem ipaRun_succ_dM_apply (t : ℕ) (i m : Fin n) :
    (ipaAt (t + 1)).dM i m = (by
      classical
      let dr := diagFillDerivI0 (simAt (t + 1)).i0 (simAt (t + 1)).iNeed *
          (diagIndGtZero (simAt (t + 1)).iTemp *
            ((ipaAt t).dI + (ipaAt t).dP (t + 1) - (ipaAt t).dBOut)) +
        diagFillDerivINeed (simAt (t + 1)).i0 (simAt (t + 1)).iNeed *
          (A * ((ipaAt (t + 1)).dO + (ipaAt t).dOB))
      exact if (upstreamItems A i).Nonempty then
        ((simAt (t + 1)).ord i + (simAt t).ordBacklog i) *
          (minFillIndicatorVec A (simAt (t + 1)).fill i ᵥ* dr) m +
        minUpstreamFillRate A (simAt (t + 1)).fill i *
          ((ipaAt (t + 1)).dO i m + (ipaAt t).dOB i m)
      else 0) := by
  rw [ipaRun_succ, ipaStep_def]; rfl

/-! ### Simulation Non-Negativity and Inactive Zero-Row Lemmas -/

private theorem simRun_ord_nonneg (t : ℕ) (i : Fin n) : 0 ≤ (simAt t).ord i := by
  cases t with
  | zero => simp
  | succ t' =>
    rw [(simRun_succ_fields A iInit dOut leadTime h p s t').1]
    cases bomLayerCount A - 1 with
    | zero =>
      rw [iterOrderVec_zero, initialOrderVec_apply]; exact neg_nonneg.mpr (min_le_left 0 _)
    | succ _ =>
      rw [iterOrderVec_succ, baseStockOrderMap_apply]; exact neg_nonneg.mpr (min_le_left 0 _)

private theorem simRun_ordBacklog_nonneg (t : ℕ) (i : Fin n) : 0 ≤ (simAt t).ordBacklog i := by
  induction t generalizing i with
  | zero => simp
  | succ t' ih =>
    obtain ⟨_, _, _, hfill, hprod, hob_eq⟩ := simRun_succ_fields A iInit dOut leadTime h p s t'
    have hord := simRun_ord_nonneg A iInit dOut leadTime h p s (t' + 1) i
    have hob := ih i
    rw [hob_eq, Pi.sub_apply, Pi.add_apply, hprod]; classical
    by_cases hne : (upstreamItems A i).Nonempty
    · rw [prodQtyVec_of_isProductionItem A _ _ _ ((upstreamItems_nonempty_iff A i).mp hne)]
      have hk : minUpstreamFillRate A (simAt (t' + 1)).fill i ≤ 1 := by
        rw [hfill, minUpstreamFillRate_of_nonempty A _ hne]
        rcases hne with ⟨j₀, hj₀⟩
        refine (Finset.inf'_le _ hj₀).trans ?_
        rw [fillRateVec_apply, fillRateScalar_def]
        split_ifs <;> [exact le_rfl; exact min_le_right _ 1]
      nlinarith
    · rw [prodQtyVec_of_isRawMaterial A _ _ _ (isRawMaterial_of_not_nonempty A hne)]; linarith

private theorem ipaRun_dO_eq_zero_of_ord_eq_zero (t : ℕ) {i : Fin n}
    (hord : (simAt t).ord i = 0) (m : Fin n) : (ipaAt t).dO i m = 0 := by
  cases t with
  | zero => simp
  | succ t' =>
    rw [(simRun_succ_fields A iInit dOut leadTime h p s t').1] at hord
    rw [(ipaRun_succ_fields A iInit dOut leadTime h p s t').2.1]
    rcases hk : bomLayerCount A - 1 with _ | k' <;> rw [hk] at hord
    · rw [iterOrderVec_zero, initialOrderVec_apply] at hord
      have hnl : ¬ ((simAt (t' + 1)).ip i - dOut (t' + 1) i - s.ofLp i < 0) :=
        fun hlt ↦ by linarith [min_eq_right hlt.le]
      rw [iterOrderJacobian_zero,
        mul_apply_of_offDiag_zero _ _ i m (fun _ ↦ diagNegIndLtZero_apply_of_ne _),
        diagNegIndLtZero_apply_same]
      simp only [Pi.sub_apply, hnl, ↓reduceIte, zero_mul]
    · rw [iterOrderVec_succ, baseStockOrderMap_apply] at hord
      have hnl : ¬ ((simAt (t' + 1)).ip i - dOut (t' + 1) i -
          (iterOrderVec A (simAt (t' + 1)).ip (dOut (t' + 1)) s.ofLp k' ᵥ* Aᵀ) i -
          s.ofLp i < 0) := fun hlt ↦ by linarith [min_eq_right hlt.le]
      rw [iterOrderJacobian_succ,
        mul_apply_of_offDiag_zero _ _ i m (fun _ ↦ diagNegIndLtZero_apply_of_ne _),
        diagNegIndLtZero_apply_same]
      simp only [Pi.sub_apply, hnl, ↓reduceIte, zero_mul]

private theorem ipaRun_dOB_and_dM_eq_zero (hA : ∀ i j, 0 ≤ A i j) (t : ℕ) :
    (∀ i, (simAt t).ordBacklog i = 0 → ∀ m, (ipaAt t).dOB i m = 0) ∧
    (∀ i, (simAt t).prod i = 0 → ∀ m, (ipaAt t).dM i m = 0) := by
  induction t with
  | zero => exact ⟨fun _ _ _ ↦ by simp, fun _ _ _ ↦ by simp⟩
  | succ t' ih =>
    rcases ih with ⟨ih_ob, _⟩
    obtain ⟨_, hi0_eq, hiNeed_eq, hfill_eq, hprod_vec, hob_vec⟩ :=
      simRun_succ_fields A iInit dOut leadTime h p s t'
    have hdOB_vec := (ipaRun_succ_fields A iInit dOut leadTime h p s t').2.2.2.2.1
    have hfill_j (j : Fin n) : (simAt (t' + 1)).fill j =
        fillRateScalar ((simAt (t' + 1)).i0 j) ((simAt (t' + 1)).iNeed j) := by
      rw [hfill_eq, fillRateVec_apply]
    have hprod_ne {i : Fin n} (hne : (upstreamItems A i).Nonempty) :
        (simAt (t' + 1)).prod i = minUpstreamFillRate A (simAt (t' + 1)).fill i *
          ((simAt (t' + 1)).ord i + (simAt t').ordBacklog i) := by
      rw [hprod_vec]
      exact prodQtyVec_of_isProductionItem A _ _ _ ((upstreamItems_nonempty_iff A i).mp hne)
    let drMat := diagFillDerivI0 (simAt (t' + 1)).i0 (simAt (t' + 1)).iNeed *
        (diagIndGtZero (simAt (t' + 1)).iTemp *
          ((ipaAt t').dI + (ipaAt t').dP (t' + 1) - (ipaAt t').dBOut)) +
      diagFillDerivINeed (simAt (t' + 1)).i0 (simAt (t' + 1)).iNeed *
        (A * ((ipaAt (t' + 1)).dO + (ipaAt t').dOB))
    have hdrMat (j m : Fin n) : drMat j m =
        diagFillDerivI0 (simAt (t' + 1)).i0 (simAt (t' + 1)).iNeed j j *
          (diagIndGtZero (simAt (t' + 1)).iTemp j j *
            ((ipaAt t').dI + (ipaAt t').dP (t' + 1) - (ipaAt t').dBOut) j m) +
        diagFillDerivINeed (simAt (t' + 1)).i0 (simAt (t' + 1)).iNeed j j *
          (A * ((ipaAt (t' + 1)).dO + (ipaAt t').dOB)) j m := by
      dsimp only [drMat]
      rw [Matrix.add_apply,
        mul_apply_of_offDiag_zero _ _ j m (fun _ ↦ diagFillDerivI0_apply_of_ne _ _),
        mul_apply_of_offDiag_zero _ _ j m (fun _ ↦ diagIndGtZero_apply_of_ne _),
        mul_apply_of_offDiag_zero _ _ j m (fun _ ↦ diagFillDerivINeed_apply_of_ne _ _)]
    have h_dM : ∀ i, (simAt (t' + 1)).prod i = 0 → ∀ m, (ipaAt (t' + 1)).dM i m = 0 := by
      intro i hprod m; classical
      by_cases hne : (upstreamItems A i).Nonempty
      · rw [hprod_ne hne] at hprod
        have hord_nn := simRun_ord_nonneg A iInit dOut leadTime h p s (t' + 1) i
        have hob_nn := simRun_ordBacklog_nonneg A iInit dOut leadTime h p s t' i
        by_cases hsum : (simAt (t' + 1)).ord i + (simAt t').ordBacklog i = 0
        · have hord0 : (simAt (t' + 1)).ord i = 0 := by linarith
          have hob0 : (simAt t').ordBacklog i = 0 := by linarith
          rw [ipaRun_succ_dM_apply, ite_true_of hne, hord0, hob0,
            ipaRun_dO_eq_zero_of_ord_eq_zero A iInit dOut leadTime h p s (t' + 1) hord0 m,
            ih_ob i hob0 m]; ring
        · have hk0 : minUpstreamFillRate A (simAt (t' + 1)).fill i = 0 :=
            (mul_eq_zero.mp hprod).resolve_right hsum
          have hsum_pos := lt_of_le_of_ne (add_nonneg hord_nn hob_nn) (Ne.symm hsum)
          rw [ipaRun_succ_dM_apply, ite_true_of hne, hk0, zero_mul, add_zero, vecMul_eq_sum,
            Finset.sum_eq_zero (fun j _ ↦ ?_), mul_zero]
          rw [minFillIndicatorVec_apply, hk0]
          split_ifs with hj
          · rcases hj with ⟨hrj0, hAji⟩
            have hiNeed_pos : 0 < (simAt (t' + 1)).iNeed j := by
              have h_eq : (simAt (t' + 1)).iNeed j =
                  ∑ l : Fin n, ((simAt (t' + 1)).ord l + (simAt t').ordBacklog l) * A j l := by
                rw [hiNeed_eq, vecMul_eq_sum]; rfl
              rw [h_eq]
              refine lt_of_lt_of_le (mul_pos hsum_pos (lt_of_le_of_ne (hA j i) (Ne.symm hAji)))
                (Finset.single_le_sum (fun l _ ↦ mul_nonneg (add_nonneg ?_ ?_) (hA j l))
                  (Finset.mem_univ i))
              · exact simRun_ord_nonneg A iInit dOut leadTime h p s (t' + 1) l
              · exact simRun_ordBacklog_nonneg A iInit dOut leadTime h p s t' l
            rw [hfill_j j, fillRateScalar_of_pos _ hiNeed_pos] at hrj0
            have hdiv0 : (simAt (t' + 1)).i0 j / (simAt (t' + 1)).iNeed j = 0 := by
              rcases min_cases ((simAt (t' + 1)).i0 j / (simAt (t' + 1)).iNeed j) 1 with
                ⟨hm, _⟩ | ⟨hm, _⟩ <;> linarith [hrj0, hm]
            have hi0_zero := (div_eq_zero_iff.mp hdiv0).resolve_right (ne_of_gt hiNeed_pos)
            have hiTemp_le : ¬ (0 < (simAt (t' + 1)).iTemp j) := by
              have hmax := congr_fun hi0_eq j
              rw [hi0_zero] at hmax; exact fun hgt ↦ by linarith [max_eq_right hgt.le]
            rw [one_mul]; change drMat j m = 0
            rw [hdrMat, diagIndGtZero_apply_same, ite_false_of hiTemp_le,
              diagFillDerivINeed_apply_same, hi0_zero]
            simp only [zero_div, mul_zero, zero_mul, ite_self, add_zero]
          · exact zero_mul _
      · rw [ipaRun_succ_dM_apply, ite_false_of hne]
    refine ⟨?_, h_dM⟩
    intro i hob m
    have hob_eq : (simAt (t' + 1)).ordBacklog i =
        (simAt (t' + 1)).ord i + (simAt t').ordBacklog i - (simAt (t' + 1)).prod i := by
      rw [hob_vec]; rfl
    have hdOB_eq : (ipaAt (t' + 1)).dOB i m =
        (ipaAt (t' + 1)).dO i m + (ipaAt t').dOB i m - (ipaAt (t' + 1)).dM i m := by
      rw [hdOB_vec]; rfl
    have hord_nn := simRun_ord_nonneg A iInit dOut leadTime h p s (t' + 1) i
    have hob_nn := simRun_ordBacklog_nonneg A iInit dOut leadTime h p s t' i
    by_cases hsum0 : (simAt (t' + 1)).ord i + (simAt t').ordBacklog i = 0
    · have hord0 : (simAt (t' + 1)).ord i = 0 := by linarith
      have hob0 : (simAt t').ordBacklog i = 0 := by linarith
      have hprod0 : (simAt (t' + 1)).prod i = 0 := by linarith [hob, hob_eq, hsum0]
      linarith [hdOB_eq,
        ipaRun_dO_eq_zero_of_ord_eq_zero A iInit dOut leadTime h p s (t' + 1) hord0 m,
        ih_ob i hob0 m, h_dM i hprod0 m]
    · have hne : (upstreamItems A i).Nonempty := by
        by_contra hne
        have hp0 : (simAt (t' + 1)).prod i = 0 := by
          rw [hprod_vec]
          exact prodQtyVec_of_isRawMaterial A _ _ _ (isRawMaterial_of_not_nonempty A hne)
        exact hsum0 (by linarith [hob, hob_eq, hp0])
      have h1k : 1 - minUpstreamFillRate A (simAt (t' + 1)).fill i = 0 :=
        (mul_eq_zero.mp (by linarith [hob, hob_eq, hprod_ne hne] :
          (1 - minUpstreamFillRate A (simAt (t' + 1)).fill i) *
            ((simAt (t' + 1)).ord i + (simAt t').ordBacklog i) = 0)).resolve_right hsum0
      have hk_one : minUpstreamFillRate A (simAt (t' + 1)).fill i = 1 := by linarith
      suffices hdM_eq : (ipaAt (t' + 1)).dM i m =
          (ipaAt (t' + 1)).dO i m + (ipaAt t').dOB i m by linarith [hdOB_eq, hdM_eq]
      classical
      rw [ipaRun_succ_dM_apply, ite_true_of hne, hk_one, one_mul, vecMul_eq_sum,
        Finset.sum_eq_zero (fun j _ ↦ ?_), mul_zero, zero_add]
      rw [minFillIndicatorVec_apply, hk_one]
      split_ifs with hj
      · rcases hj with ⟨hrj1, _⟩
        have hnot : ¬ (0 < (simAt (t' + 1)).iNeed j ∧
            (simAt (t' + 1)).i0 j / (simAt (t' + 1)).iNeed j < 1) := by
          rintro ⟨hpos, hlt⟩
          rw [hfill_j j, fillRateScalar_of_pos _ hpos, min_eq_left hlt.le] at hrj1; linarith
        rw [one_mul]; change drMat j m = 0
        rw [hdrMat, diagFillDerivI0_apply_same, ite_false_of hnot,
          diagFillDerivINeed_apply_same, ite_false_of hnot, zero_mul, zero_mul, add_zero]
      · exact zero_mul _

/-! ### Tape Recording (`bpPart1`) and Forward Arrival Jacobian (`ipaRun.dP`) Properties -/

private theorem ipaRun_dP_apply (t τ : ℕ) (i m : Fin n) :
    (ipaAt t).dP τ i m = ∑ u ∈ Finset.Icc 1 t,
      if τ = u + leadTime u i then
        (by classical exact if (upstreamItems A i).Nonempty then ((ipaAt u).dM i m)
          else ((ipaAt u).dO i m))
      else 0 := by
  induction t with
  | zero => simp
  | succ t' ih =>
    have hIcc : Finset.Icc 1 (t' + 1) = insert (t' + 1) (Finset.Icc 1 t') := by
      ext u; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    rw [hIcc, Finset.sum_insert (by simp), ← ih, ipaRun_succ, ipaStep_def]; dsimp only
    rw [Matrix.add_apply, Matrix.of_apply, add_comm ((ipaAt t').dP τ i m)]; classical
    split_ifs with _ hne <;> [simp only [Matrix.of_apply, hne, ↓reduceIte];
      simp only [Matrix.of_apply, hne, ↓reduceIte]; rfl]

private theorem bpPart1_period_fields {t T : ℕ} (ht1 : 1 ≤ t) (htT : t ≤ T) :
    (tapeAt T).dI0_dITemp t = diagIndGtZero (simAt t).iTemp ∧
    (tapeAt T).dBOut_dITemp t = diagNegIndLeZero (simAt t).iTemp ∧
    (tapeAt T).dr_dI0 t = diagFillDerivI0 (simAt t).i0 (simAt t).iNeed ∧
    (tapeAt T).dr_dINeed t = diagFillDerivINeed (simAt t).i0 (simAt t).iNeed ∧
    (tapeAt T).activeProdItems t = (by
      classical
      exact (List.finRange n).filter
        (fun i ↦ (upstreamItems A i).Nonempty ∧ (simAt t).prod i ≠ 0)) ∧
    (tapeAt T).kVal t = (by
      classical
      exact fun i ↦ if (upstreamItems A i).Nonempty ∧ (simAt t).prod i ≠ 0 then
        minUpstreamFillRate A (simAt t).fill i else 0) ∧
    (tapeAt T).dM_dr t = (by
      classical
      exact fun i ↦ if (upstreamItems A i).Nonempty ∧ (simAt t).prod i ≠ 0 then
        fun j ↦ ((simAt t).ord i + (simAt (t - 1)).ordBacklog i) *
          minFillIndicatorVec A (simAt t).fill i j
      else 0) := by
  induction T with
  | zero => omega
  | succ T' ih =>
    by_cases heq : t = T' + 1
    · subst heq; rw [bpPart1_succ, bpPart1StepAux_def]; simp
    · rw [bpPart1_succ, bpPart1StepAux_def]; simp [Function.update_of_ne heq, ih (by omega)]

private theorem bpPart1_arrivals_eq_of_le (hL : ∀ t i, 1 ≤ leadTime t i) {k T τ : ℕ}
    (hkT : k ≤ T) (hτ : τ ≤ k + 1) :
    (tapeAt T).procArrivals τ = (tapeAt k).procArrivals τ ∧
    (tapeAt T).prodArrivals τ = (tapeAt k).prodArrivals τ := by
  induction T with
  | zero =>
    obtain rfl : k = 0 := by omega
    exact ⟨rfl, rfl⟩
  | succ T' ih =>
    by_cases hk : k = T' + 1
    · subst hk; exact ⟨rfl, rfl⟩
    · have hne (i : Fin n) : T' + 1 + leadTime (T' + 1) i ≠ τ := by have := hL (T' + 1) i; omega
      obtain ⟨hproc, hprod⟩ := ih (by omega)
      rw [bpPart1_succ, bpPart1StepAux_def]; dsimp only
      have hnil (l : List (Fin n)) :
          l.filter (fun i ↦ decide (T' + 1 + leadTime (T' + 1) i = τ)) = [] :=
        List.filter_eq_nil_iff.mpr (fun i _ ↦ by simp [hne i])
      simp [hnil, hproc, hprod]

private theorem exists_mem_arrival_append_iff (q : Fin n → Bool) (prev : List (Fin n × ℕ))
    (t τ u : ℕ) (i : Fin n) :
    (∃ pair ∈ prev ++ (((List.finRange n).filter q).filter
        (fun j ↦ decide (t + leadTime t j = τ))).map (fun j ↦ (j, leadTime t j)),
      τ - pair.2 = u ∧ pair.1 = i) ↔
      (∃ pair ∈ prev, τ - pair.2 = u ∧ pair.1 = i) ∨
        (u = t ∧ q i = true ∧ t + leadTime t i = τ) := by
  constructor
  · rintro ⟨⟨j, l⟩, hmem, hsub, rfl⟩
    rcases List.mem_append.mp hmem with hold | hnew
    · exact Or.inl ⟨(j, l), hold, hsub, rfl⟩
    · simp only [List.mem_map, List.mem_filter, List.mem_finRange, true_and,
        decide_eq_true_eq, Prod.mk.injEq] at hnew
      rcases hnew with ⟨a, ⟨hqa, hτ⟩, rfl, rfl⟩
      exact Or.inr ⟨by omega, hqa, hτ⟩
  · rintro (⟨pair, hold, hsub, hfst⟩ | ⟨rfl, hqi, hτ⟩)
    · exact ⟨pair, List.mem_append_left _ hold, hsub, hfst⟩
    · refine ⟨(i, leadTime u i), List.mem_append_right _ ?_, by omega, rfl⟩
      simp only [List.mem_map, List.mem_filter, List.mem_finRange, true_and, decide_eq_true_eq]
      exact ⟨i, ⟨hqi, hτ⟩, rfl⟩

private theorem arrival_ind_step (P Q : ℕ → Prop) (u T' : ℕ) :
    ((1 ≤ u ∧ u ≤ T' ∧ P u ∧ Q u) ∨ (u = T' + 1 ∧ P (T' + 1) ∧ Q (T' + 1))) ↔
      (1 ≤ u ∧ u ≤ T' + 1 ∧ P u ∧ Q u) :=
  ⟨by rintro (⟨h1, _, hP⟩ | ⟨rfl, hP⟩); exacts [⟨h1, by omega, hP⟩, ⟨by omega, le_rfl, hP⟩],
   by rintro ⟨h1, h2, hP⟩; rcases Nat.lt_or_eq_of_le h2 with h | rfl
      exacts [Or.inl ⟨h1, by omega, hP⟩, Or.inr ⟨rfl, hP⟩]⟩

private theorem exists_mem_procArrivals_iff (T τ u : ℕ) (i : Fin n) :
    (∃ pair ∈ (tapeAt T).procArrivals τ, τ - pair.2 = u ∧ pair.1 = i) ↔
      1 ≤ u ∧ u ≤ T ∧ (¬ (upstreamItems A i).Nonempty ∧ (simAt u).ord i ≠ 0) ∧
        u + leadTime u i = τ := by
  induction T with
  | zero =>
    simp only [bpPart1_zero, initBPRecordedTape_procArrivals, List.not_mem_nil,
      false_and, exists_false, false_iff]; rintro ⟨_, _, _⟩; omega
  | succ T' ih =>
    rw [bpPart1_succ, bpPart1StepAux_def]; dsimp only
    rw [exists_mem_arrival_append_iff, ih]; simp only [decide_eq_true_eq]
    exact arrival_ind_step (fun v ↦ ¬ (upstreamItems A i).Nonempty ∧ (simAt v).ord i ≠ 0)
      (fun v ↦ v + leadTime v i = τ) u T'

private theorem exists_mem_prodArrivals_iff (T τ u : ℕ) (i : Fin n) :
    (∃ pair ∈ (tapeAt T).prodArrivals τ, τ - pair.2 = u ∧ pair.1 = i) ↔
      1 ≤ u ∧ u ≤ T ∧ ((upstreamItems A i).Nonempty ∧ (simAt u).prod i ≠ 0) ∧
        u + leadTime u i = τ := by
  induction T with
  | zero =>
    simp only [bpPart1_zero, initBPRecordedTape_prodArrivals, List.not_mem_nil,
      false_and, exists_false, false_iff]; rintro ⟨_, _, _⟩; omega
  | succ T' ih =>
    rw [bpPart1_succ, bpPart1StepAux_def]; dsimp only
    rw [exists_mem_arrival_append_iff, ih]; simp only [decide_eq_true_eq]
    exact arrival_ind_step (fun v ↦ (upstreamItems A i).Nonempty ∧ (simAt v).prod i ≠ 0)
      (fun v ↦ v + leadTime v i = τ) u T'

/-! ### Inner Replenishment Loop, Production, and Arrival Adjoint Lemmas -/

private theorem bpInnerOrderLoop_spec (ip dOutVec sVec : Fin n → ℝ)
    (dIP : Matrix (Fin n) (Fin n) ℝ) (k : ℕ)
    (rest : List (Matrix (Fin n) (Fin n) ℝ)) (gS gIP gOt : Fin n → ℝ) :
    let res := bpInnerOrderLoop A k (periodOrderStackPushes A ip dOutVec sVec k ++ rest)
      gS gIP gOt
    res.1.tail = rest ∧
    (res.2.1 - (res.2.2.2 ᵥ* res.1.headD 0)) +
        ((res.2.2.1 + (res.2.2.2 ᵥ* res.1.headD 0)) ᵥ* dIP) =
      gS + (gIP ᵥ* dIP) + (gOt ᵥ* iterOrderJacobian A ip dOutVec sVec dIP k) := by
  induction k generalizing gS gIP gOt with
  | zero =>
    dsimp only
    rw [periodOrderStackPushes_zero, List.singleton_append, bpInnerOrderLoop_zero,
      List.headD_cons, List.tail_cons, iterOrderJacobian_zero]
    exact ⟨rfl, by simp only [Matrix.add_vecMul, Matrix.vecMul_vecMul, Matrix.mul_sub,
      Matrix.mul_one, Matrix.vecMul_sub]; abel⟩
  | succ k' ih =>
    dsimp only
    rw [periodOrderStackPushes_succ, List.cons_append, bpInnerOrderLoop_succ,
      List.headD_cons, List.tail_cons]
    let gIPtemp := gOt ᵥ*
      diagNegIndLtZero (ip - dOutVec - (iterOrderVec A ip dOutVec sVec k' ᵥ* Aᵀ) - sVec)
    obtain ⟨htail, hsum⟩ := ih (gS - gIPtemp) (gIP + gIPtemp) (-(gIPtemp ᵥ* A))
    refine ⟨htail, ?_⟩
    rw [hsum, iterOrderJacobian_succ]; dsimp only [gIPtemp]
    simp only [Matrix.add_vecMul, Matrix.neg_vecMul, Matrix.vecMul_vecMul,
      Matrix.mul_sub, Matrix.mul_one, Matrix.vecMul_sub, Matrix.mul_assoc]; abel

private theorem vecMul_dM_eq (hA : ∀ i j, 0 ≤ A i j) {t' T : ℕ} (htT : t' + 1 ≤ T)
    (gM_t : Fin n → ℝ) :
    let t := t' + 1
    let dr_t := diagFillDerivI0 (simAt t).i0 (simAt t).iNeed *
        (diagIndGtZero (simAt t).iTemp * ((ipaAt t').dI + (ipaAt t').dP t - (ipaAt t').dBOut)) +
      diagFillDerivINeed (simAt t).i0 (simAt t).iNeed * (A * ((ipaAt t).dO + (ipaAt t').dOB))
    let gR_t := ((tapeAt T).activeProdItems t).foldl
      (fun acc i ↦ acc + gM_t i • (tapeAt T).dM_dr t i) (0 : Fin n → ℝ)
    gM_t ᵥ* (ipaAt t).dM = (gR_t ᵥ* dr_t) +
      ((gM_t ᵥ* Matrix.diagonal ((tapeAt T).kVal t)) ᵥ* ((ipaAt t).dO + (ipaAt t').dOB)) := by
  intro t dr_t gR_t
  obtain ⟨_, _, _, _, hact, hkVal, hdM_dr⟩ :=
    bpPart1_period_fields A iInit dOut leadTime h p s (by omega : 1 ≤ t) htT
  have hgR_sum : gR_t = ∑ i : Fin n, gM_t i • (tapeAt T).dM_dr t i := by
    change ((tapeAt T).activeProdItems t).foldl _ 0 = _
    rw [hact, foldl_filter_add_eq_sum _ _ _ (fun i hfalse ↦ by
      rw [hdM_dr]; dsimp only
      rw [ite_false_of (of_decide_eq_false hfalse), smul_zero]), zero_add]
    exact sum_map_finRange n _
  have hdM_zero := (ipaRun_dOB_and_dM_eq_zero A iInit dOut leadTime h p s hA t).2
  ext m
  rw [hgR_sum, Pi.add_apply, vecMul_eq_sum, vecMul_eq_sum, vecMul_eq_sum]
  simp_rw [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_mul, mul_assoc]
  rw [Finset.sum_comm, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl (fun i _ ↦ ?_)
  rw [← Finset.mul_sum, ← vecMul_eq_sum, Matrix.vecMul_diagonal, Matrix.add_apply]; classical
  by_cases hcond : (upstreamItems A i).Nonempty ∧ (simAt t).prod i ≠ 0
  · rcases hcond with ⟨hne, hprod_ne⟩
    have hdM_i : (ipaAt t).dM i m =
        ((simAt t).ord i + (simAt t').ordBacklog i) *
          (minFillIndicatorVec A (simAt t).fill i ᵥ* dr_t) m +
        minUpstreamFillRate A (simAt t).fill i * ((ipaAt t).dO i m + (ipaAt t').dOB i m) := by
      dsimp only [t]; rw [ipaRun_succ_dM_apply]; exact ite_true_of hne _ _
    have hdr_i : ((tapeAt T).dM_dr t i ᵥ* dr_t) m =
        ((simAt t).ord i + (simAt t').ordBacklog i) *
          (minFillIndicatorVec A (simAt t).fill i ᵥ* dr_t) m := by
      rw [hdM_dr]; dsimp only [t]
      rw [ite_true_of ⟨hne, hprod_ne⟩, Nat.add_sub_cancel,
        vecMul_eq_sum, vecMul_eq_sum, Finset.mul_sum]
      exact Finset.sum_congr rfl (fun _ _ ↦ by ring)
    have hk_i : (tapeAt T).kVal t i = minUpstreamFillRate A (simAt t).fill i := by
      rw [hkVal]; exact ite_true_of ⟨hne, hprod_ne⟩ _ _
    rw [hdM_i, hdr_i, hk_i]; ring
  · have hdM0 : (ipaAt t).dM i m = 0 := by
      by_cases hne : (upstreamItems A i).Nonempty
      · exact hdM_zero i (not_not.mp fun hp ↦ hcond ⟨hne, hp⟩) m
      · dsimp only [t]; rw [ipaRun_succ_dM_apply, ite_false_of hne]
    rw [hdM0, show (tapeAt T).kVal t i = 0 by rw [hkVal]; exact ite_false_of hcond _ _,
      show (tapeAt T).dM_dr t i = 0 by rw [hdM_dr]; exact ite_false_of hcond _ _]
    simp [vecMul_eq_sum]

private theorem arrival_sum_next_eq (hA : ∀ i j, 0 ≤ A i j) (hL : ∀ t i, 1 ≤ leadTime t i)
    {t' T : ℕ} (htT : t' + 1 ≤ T) (gO gM : ℕ → Fin n → ℝ) (gM_t gP_t : Fin n → ℝ)
    (hgO : ∀ u, 1 ≤ u → u ≤ t' + 1 → ∀ i, u + leadTime u i ≤ t' + 1 → gO u i = 0)
    (hgM : ∀ u, 1 ≤ u → u ≤ t' + 1 → ∀ i, u + leadTime u i ≤ t' + 1 → gM u i = 0) :
    let t := t' + 1
    let gO_next := ((tapeAt T).procArrivals t).foldl
      (fun g pair ↦ Function.update g (t - pair.2)
        (Function.update (g (t - pair.2)) pair.1 (gP_t pair.1))) gO
    let gM_next := ((tapeAt T).prodArrivals t).foldl
      (fun g pair ↦ Function.update g (t - pair.2)
        (Function.update (g (t - pair.2)) pair.1 (gP_t pair.1))) (Function.update gM t gM_t)
    (∑ u ∈ Finset.Icc 1 t', ((gO_next u ᵥ* (ipaAt u).dO) + (gM_next u ᵥ* (ipaAt u).dM))) =
      (∑ u ∈ Finset.Icc 1 t', ((gO u ᵥ* (ipaAt u).dO) + (gM u ᵥ* (ipaAt u).dM))) +
        (gP_t ᵥ* (ipaAt t').dP t) := by
  intro t gO_next gM_next
  rw [← sub_eq_iff_eq_add']
  obtain ⟨hproc_eq, hprod_eq⟩ :=
    bpPart1_arrivals_eq_of_le A iInit dOut leadTime h p s hL (by omega : t' ≤ T) le_rfl
  ext m
  rw [Pi.sub_apply, Finset.sum_apply, Finset.sum_apply, ← Finset.sum_sub_distrib, vecMul_eq_sum]
  have h_rhs : (∑ i : Fin n, gP_t i * (ipaAt t').dP t i m) =
      ∑ u ∈ Finset.Icc 1 t', ∑ i : Fin n,
        if t = u + leadTime u i then
          gP_t i * (by classical exact if (upstreamItems A i).Nonempty then
            ((ipaAt u).dM i m) else ((ipaAt u).dO i m))
        else 0 := by
    simp_rw [ipaRun_dP_apply, Finset.mul_sum, mul_ite, mul_zero]; exact Finset.sum_comm
  rw [h_rhs]
  refine Finset.sum_congr rfl (fun u hu ↦ ?_)
  rcases Finset.mem_Icc.mp hu with ⟨hu1, hut'⟩
  rw [Pi.add_apply, Pi.add_apply, vecMul_eq_sum, vecMul_eq_sum, vecMul_eq_sum, vecMul_eq_sum,
    add_sub_add_comm, ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib,
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl (fun i _ ↦ ?_)
  rw [← sub_mul, ← sub_mul]
  have hgO_next : gO_next u i = (by classical
      exact if (¬ (upstreamItems A i).Nonempty ∧ (simAt u).ord i ≠ 0) ∧ u + leadTime u i = t then
        gP_t i else gO u i) := by
    change (((tapeAt T).procArrivals t).foldl _ gO) u i = _
    rw [foldl_update_arrival_apply]; dsimp only [t]; rw [hproc_eq]; classical
    simp only [exists_mem_procArrivals_iff, hu1, hut', true_and]
  have hgM_next : gM_next u i = (by classical
      exact if ((upstreamItems A i).Nonempty ∧ (simAt u).prod i ≠ 0) ∧ u + leadTime u i = t then
        gP_t i else gM u i) := by
    change (((tapeAt T).prodArrivals t).foldl _ (Function.update gM t gM_t)) u i = _
    rw [foldl_update_arrival_apply, Function.update_of_ne (by omega : u ≠ t)]
    dsimp only [t]; rw [hprod_eq]; classical
    simp only [exists_mem_prodArrivals_iff, hu1, hut', true_and]
  rw [hgO_next, hgM_next]; classical
  by_cases harr : t = u + leadTime u i
  · rw [ite_true_of harr, hgO u hu1 (by omega) i (by omega), hgM u hu1 (by omega) i (by omega)]
    by_cases hne : (upstreamItems A i).Nonempty
    · rw [ite_true_of hne,
        ite_false_of (fun h : (¬ (upstreamItems A i).Nonempty ∧ _) ∧ _ ↦ h.1.1 hne)]
      by_cases hprod : (simAt u).prod i = 0
      · rw [ite_false_of (fun h : (_ ∧ _ ≠ 0) ∧ _ ↦ h.1.2 hprod),
          (ipaRun_dOB_and_dM_eq_zero A iInit dOut leadTime h p s hA u).2 i hprod m]; ring
      · rw [ite_true_of ⟨⟨hne, hprod⟩, harr.symm⟩]; ring
    · rw [ite_false_of hne,
        ite_false_of (fun h : ((upstreamItems A i).Nonempty ∧ _) ∧ _ ↦ hne h.1.1)]
      by_cases hord : (simAt u).ord i = 0
      · rw [ite_false_of (fun h : (_ ∧ _ ≠ 0) ∧ _ ↦ h.1.2 hord),
          ipaRun_dO_eq_zero_of_ord_eq_zero A iInit dOut leadTime h p s u hord m]; ring
      · rw [ite_true_of ⟨⟨hne, hord⟩, harr.symm⟩]; ring
  · rw [ite_false_of harr, ite_false_of (fun h : _ ∧ u + leadTime u i = t ↦ harr h.2.symm),
      ite_false_of (fun h : _ ∧ u + leadTime u i = t ↦ harr h.2.symm)]; ring

/-! ### Telescoping Potential Invariant -/

private noncomputable def bpPotential (t : ℕ) (adj : BPAdjointVariables n) : Fin n → ℝ :=
  adj.gS + (adj.gIP ᵥ* ((ipaAt t).dIP + (1 - A) * (ipaAt t).dO)) +
    (adj.gOB ᵥ* (ipaAt t).dOB) + (adj.gITempNext ᵥ* ((ipaAt t).dI - (ipaAt t).dBOut)) +
    ∑ u ∈ Finset.Icc 1 t, ((adj.gO u ᵥ* (ipaAt u).dO) + (adj.gM u ᵥ* (ipaAt u).dM))

private def bpAdjointInv (t : ℕ) (adj : BPAdjointVariables n) : Prop :=
  adj.stack1 = (tapeAt t).stack1 ∧
  (∀ u, 1 ≤ u → u ≤ t → ∀ i, u + leadTime u i ≤ t → adj.gO u i = 0) ∧
  (∀ u, 1 ≤ u → u ≤ t → ∀ i, u + leadTime u i ≤ t → adj.gM u i = 0)

private theorem bpPart2Step_inv_and_potential (hA : ∀ i j, 0 ≤ A i j)
    (hL : ∀ t i, 1 ≤ leadTime t i) {t' T : ℕ} (htT : t' + 1 ≤ T)
    (adj : BPAdjointVariables n)
    (hinv : bpAdjointInv A iInit dOut leadTime h p s (t' + 1) adj) :
    let adjNext := bpPart2Step A (bomLayerCount A - 1) h p (tapeAt T) (t' + 1) adj
    bpAdjointInv A iInit dOut leadTime h p s t' adjNext ∧
    bpPotential A iInit dOut leadTime h p s t' adjNext =
      bpPotential A iInit dOut leadTime h p s (t' + 1) adj + (ipaAt (t' + 1)).dC := by
  intro adjNext
  let t := t' + 1
  have step_eq : adjNext = _ := bpPart2Step_def A (bomLayerCount A - 1) h p (tapeAt T) t adj
  rcases hinv with ⟨hstk, hgO, hgM⟩
  have hstk_split : adj.stack1 =
      periodOrderStackPushes A (simAt t).ip (dOut t) s.ofLp (bomLayerCount A - 1) ++
        (tapeAt t').stack1 := by rw [hstk, bpPart1_succ, bpPart1StepAux_def]
  obtain ⟨hdI0, hdBOut, hdrI0, hdrINeed, _, _, _⟩ :=
    bpPart1_period_fields A iInit dOut leadTime h p s (by omega : 1 ≤ t) htT
  obtain ⟨hdIP_eq, hdO_eq, hdBOut_eq, hdI_eq, hdOB_eq, hdC_eq, _⟩ :=
    ipaRun_succ_fields A iInit dOut leadTime h p s t'
  let gI_t := h + adj.gITempNext
  let gM_t := adj.gM t - (gI_t ᵥ* A) - adj.gOB
  let gR_t := ((tapeAt T).activeProdItems t).foldl
    (fun acc i ↦ acc + gM_t i • (tapeAt T).dM_dr t i) (0 : Fin n → ℝ)
  let gOPrime_t := adj.gOB + (gM_t ᵥ* Matrix.diagonal ((tapeAt T).kVal t)) +
    ((gR_t ᵥ* (tapeAt T).dr_dINeed t) ᵥ* A)
  let gITemp_t := ((gI_t + (gR_t ᵥ* (tapeAt T).dr_dI0 t)) ᵥ* (tapeAt T).dI0_dITemp t) +
    ((p - adj.gITempNext) ᵥ* (tapeAt T).dBOut_dITemp t)
  let gOt_init := adj.gO t + gOPrime_t + (adj.gIP ᵥ* (1 - A))
  obtain ⟨htail, hinner⟩ := bpInnerOrderLoop_spec A (simAt t).ip (dOut t) s.ofLp (ipaAt t).dIP
    (bomLayerCount A - 1) (tapeAt t').stack1 adj.gS adj.gIP gOt_init
  refine ⟨⟨by rw [step_eq]; dsimp only; rw [hstk_split]; exact htail, ?_, ?_⟩, ?_⟩
  · intro u hu1 _ i _
    rw [step_eq]; dsimp only; rw [foldl_update_arrival_apply]
    have hnot : ¬ ∃ pair ∈ (tapeAt T).procArrivals t, t - pair.2 = u ∧ pair.1 = i := by
      rw [exists_mem_procArrivals_iff]; omega
    exact (ite_false_of hnot _ _).trans (hgO u hu1 (by omega) i (by omega))
  · intro u hu1 _ i _
    rw [step_eq]; dsimp only
    rw [foldl_update_arrival_apply, Function.update_of_ne (by omega : u ≠ t)]
    have hnot : ¬ ∃ pair ∈ (tapeAt T).prodArrivals t, t - pair.2 = u ∧ pair.1 = i := by
      rw [exists_mem_prodArrivals_iff]; omega
    exact (ite_false_of hnot _ _).trans (hgM u hu1 (by omega) i (by omega))
  · have hdIP_step : (ipaAt t).dIP = (ipaAt t').dIP + (1 - A) * (ipaAt t').dO := by
      dsimp only [t]; rw [hdIP_eq]; simp [Matrix.sub_mul, add_sub_assoc]
    rw [← hdO_eq] at hinner
    have hinner_step : adjNext.gS + (adjNext.gIP ᵥ* (ipaAt t).dIP) =
        adj.gS + (adj.gIP ᵥ* (ipaAt t).dIP) + (gOt_init ᵥ* (ipaAt t).dO) := by
      rw [step_eq]; dsimp only; rw [hstk_split]; exact hinner
    let dr_t := diagFillDerivI0 (simAt t).i0 (simAt t).iNeed *
        (diagIndGtZero (simAt t).iTemp * ((ipaAt t').dI + (ipaAt t').dP t - (ipaAt t').dBOut)) +
      diagFillDerivINeed (simAt t).i0 (simAt t).iNeed * (A * ((ipaAt t).dO + (ipaAt t').dOB))
    have hdM_vec : gM_t ᵥ* (ipaAt t).dM = (gR_t ᵥ* dr_t) +
        ((gM_t ᵥ* Matrix.diagonal ((tapeAt T).kVal t)) ᵥ* ((ipaAt t).dO + (ipaAt t').dOB)) :=
      vecMul_dM_eq A iInit dOut leadTime h p s hA htT gM_t
    have h_m : adj.gM t ᵥ* (ipaAt t).dM =
        (gI_t ᵥ* (A * (ipaAt t).dM)) + (adj.gOB ᵥ* (ipaAt t).dM) + (gR_t ᵥ* dr_t) +
          ((gM_t ᵥ* Matrix.diagonal ((tapeAt T).kVal t)) ᵥ* ((ipaAt t).dO + (ipaAt t').dOB)) := by
      have hm0 : gM_t ᵥ* (ipaAt t).dM = (adj.gM t ᵥ* (ipaAt t).dM) -
          (gI_t ᵥ* (A * (ipaAt t).dM)) - (adj.gOB ᵥ* (ipaAt t).dM) := by
        dsimp only [gM_t]; simp [Matrix.sub_vecMul, Matrix.vecMul_vecMul]
      linear_combination hdM_vec - hm0
    have harr_next := arrival_sum_next_eq A iInit dOut leadTime h p s hA hL htT
      adj.gO adj.gM gM_t gITemp_t hgO hgM
    dsimp only at harr_next
    have hIcc : Finset.Icc 1 (t' + 1) = insert (t' + 1) (Finset.Icc 1 t') := by
      ext u; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    dsimp only [bpPotential]
    rw [← hdIP_step, hinner_step, step_eq]; dsimp only
    dsimp only [gITemp_t] at harr_next
    rw [harr_next, hIcc, Finset.sum_insert (by simp), h_m]
    dsimp only [dr_t, gOt_init, gOPrime_t, gI_t, gM_t, gR_t, t] at hdI0 hdBOut hdrI0 hdrINeed ⊢
    rw [hdI0, hdBOut, hdrI0, hdrINeed, hdC_eq, hdOB_eq, hdI_eq, hdBOut_eq]
    simp only [Matrix.add_vecMul, Matrix.sub_vecMul, Matrix.vecMul_add, Matrix.vecMul_sub,
      Matrix.vecMul_vecMul, Matrix.sub_mul, Matrix.mul_add, Matrix.mul_sub, Matrix.mul_assoc]
    abel

private theorem bpPart2_gS_eq (hA : ∀ i j, 0 ≤ A i j) (hL : ∀ t i, 1 ≤ leadTime t i)
    {t T : ℕ} (htT : t ≤ T) (adj : BPAdjointVariables n)
    (hinv : bpAdjointInv A iInit dOut leadTime h p s t adj) :
    (bpPart2 A (bomLayerCount A - 1) h p (tapeAt T) t adj).gS =
      bpPotential A iInit dOut leadTime h p s t adj + (ipaAt t).dCSum := by
  induction t generalizing adj with
  | zero => simp [bpPotential]
  | succ t' ih =>
    obtain ⟨hinv', hpot⟩ :=
      bpPart2Step_inv_and_potential A iInit dOut leadTime h p s hA hL htT adj hinv
    rw [bpPart2_succ, ih (by omega) _ hinv', hpot,
      (ipaRun_succ_fields A iInit dOut leadTime h p s t').2.2.2.2.2.2]
    abel

end PrivateHelpers

/-! ### Main Sample-Path Gradient Equivalence Theorems -/

/-- The sign-repaired reverse-mode Back-Propagation algorithm (`bpGradient`, Algorithms 3 and 4)
produces the exact same sample-path cumulative cost gradient vector as the forward-mode
Infinitesimal Perturbation Analysis algorithm (`ipaGradient`, Algorithm 2) for any non-negative
Bill-of-Materials matrix and positive lead-time schedule. -/
theorem bpGradient_eq_ipaGradient {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (hA : ∀ i j, 0 ≤ A i j) (iInit : Fin n → ℝ) (dOut : ℕ → Fin n → ℝ)
    (leadTime : ℕ → Fin n → ℕ) (hL : ∀ t i, 1 ≤ leadTime t i)
    (h p : Fin n → ℝ) (T : ℕ) (s : EuclideanSpace ℝ (Fin n)) :
    bpGradient A iInit dOut leadTime h p T s =
      ipaGradient A iInit dOut leadTime h p T s := by
  rw [bpGradient_def, ipaGradient_def]
  let tape := bpPart1 A iInit dOut leadTime h p s T
  have hinv₀ : bpAdjointInv A iInit dOut leadTime h p s T
      (initBPAdjointVariables tape.stack1) :=
    ⟨by simp [tape], fun _ _ _ _ _ ↦ by simp, fun _ _ _ _ _ ↦ by simp⟩
  have hmain := bpPart2_gS_eq A iInit dOut leadTime h p s hA hL le_rfl
    (initBPAdjointVariables tape.stack1) hinv₀
  have hpot₀ : bpPotential A iInit dOut leadTime h p s T
      (initBPAdjointVariables tape.stack1) = 0 := by simp [bpPotential]
  simpa [tape, hpot₀] using hmain

/-- `EuclideanSpace` formulation of `bpGradient_eq_ipaGradient`: the `WithLp.toLp 2` embeddings
of `bpGradient` and `ipaGradient` coincide. -/
theorem toLp_bpGradient_eq_toLp_ipaGradient {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (hA : ∀ i j, 0 ≤ A i j) (iInit : Fin n → ℝ) (dOut : ℕ → Fin n → ℝ)
    (leadTime : ℕ → Fin n → ℕ) (hL : ∀ t i, 1 ≤ leadTime t i)
    (h p : Fin n → ℝ) (T : ℕ) (s : EuclideanSpace ℝ (Fin n)) :
    WithLp.toLp 2 (bpGradient A iInit dOut leadTime h p T s) =
      WithLp.toLp 2 (ipaGradient A iInit dOut leadTime h p T s) := by
  rw [bpGradient_eq_ipaGradient A hA iInit dOut leadTime hL h p T s]

end Papers.arxiv_2201_05868
