/-
Copyright (c) 2026 Formal Papers Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Victor Lecomte, Prasanna Ramakrishnan, and
   Li-Yang Tan, "The Composition Complexity of Majority", lipics-ccc-2022-19, DOI:
   https://doi.org/10.4230/LIPIcs.CCC.2022.19. Original paper copyright (c) the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.lipics_ccc_2022_19.Defs
public import Papers.lipics_ccc_2022_19.InfoTheory
import CslibFrontier.Probability.PMF.Map
import CslibFrontier.Probability.PMF.Uniform
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Key Information-Theoretic Lemmas for Hamming Weight and Majority

This module formalizes the core information-theoretic lower bounds from Sections 3, 4.1, and 5.2
of Lecomte, Ramakrishnan, and Tan (CCC 2022):

* `lemma_26_partial_key_lemma`: Section 5.2, Lemma 26 (the "partial functions" key lemma),
  bounding `H[X_i | g(X)] ≤ 1 + Pr[X^{⊕ i} ∉ D] - 2 ^ (-16 * q)` when `f` computes
  `hammingWeight` on `D` and `i` is queried at most `q` times.
* `lemma_22_total_key_lemma`: Section 3 / 4.1, Lemma 22, deduced from Lemma 26 on `D = {0, 1}^n`:
  `I[X_i : g(X)] ≥ 2 ^ (-16 * q)`.
* `corollary_23_hammingWeight_bounded_queryCount`: Section 3, Corollary 23, showing
  `m ≥ n · 2^(-16q)` when every coordinate is queried at most `q` times.
* `corollary_27_partial_bounded_queryCount` and `corollary_27_exists_const`: Section 4.1,
  Corollary 27, the partial-function analog with `C = 17`.

All proofs use standard Lean axioms via `Cslib.Probability.PMF` and Mathlib.
-/

public section

namespace Papers.lipics_ccc_2022_19

open Cslib.Probability.PMF
open scoped ENNReal

/-! ### Auxiliary PMF and fiber-entropy helpers -/

private theorem map_uniformOfFinset_apply_toReal {α β : Type*} [DecidableEq β]
    (D : Finset α) (hD : D.Nonempty) (f : α → β) (y : β) :
    (((uniformOfFinset D hD).map f) y).toReal =
      ((D.filter fun x => f x = y).card : ℝ) / (D.card : ℝ) := by
  rw [PMF.map_apply, tsum_eq_sum (s := D)]
  · refine (congrArg ENNReal.toReal
      (a₂ := ((D.filter fun x => f x = y).card : ℝ≥0∞) * (D.card : ℝ≥0∞)⁻¹) ?_).trans ?_
    · refine (Finset.sum_congr rfl (g := fun b => if f b = y then (D.card : ℝ≥0∞)⁻¹ else 0)
          fun b hb => ?_).trans ?_
      · by_cases hfb : f b = y
        · simp [hfb, uniformOfFinset_apply, hb]
        · simp [hfb, Ne.symm hfb]
      · rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
    · rw [ENNReal.toReal_mul, ENNReal.toReal_inv, ENNReal.toReal_natCast,
        ENNReal.toReal_natCast, div_eq_mul_inv]
  · intro x hx
    simp [uniformOfFinset_apply, hx]

private theorem uniformOfFintype_eq_uniformOfFinset {α : Type*} [Fintype α] [Nonempty α] :
    uniformOfFintype α = uniformOfFinset (Finset.univ : Finset α) Finset.univ_nonempty := by
  ext x
  simp [uniformOfFintype_apply, uniformOfFinset_apply]

private theorem card_filter_eq_sum_fiber {n m : ℕ} (S : Finset (Fin n → Bool))
    (g : Fin m → (Fin n → Bool) → Bool) (Jc : Finset (Fin m)) :
    (∑ v : ↥Jc → Bool, (S.filter fun x => ∀ j : ↥Jc, g j.1 x = v j).card) = S.card := by
  classical
  have h := Finset.card_eq_sum_card_fiberwise (f := fun x (j : ↥Jc) => g j.1 x)
    (s := S) (t := Finset.univ) (fun _ _ => Finset.mem_univ _)
  rw [h]
  refine Finset.sum_congr rfl fun v _ => congrArg Finset.card (Finset.ext fun x => ?_)
  simp [funext_iff]

/-- Fiber decomposition of `H[X_i | g_{Jc}(X), HW(X)]` over `v : Jc → Bool` and
`w : Fin (n + 1)`. -/
private theorem conditionalEntropy_obs_eq_sum {n m : ℕ} (D : Finset (Fin n → Bool))
    (hD : D.Nonempty) (g : Fin m → (Fin n → Bool) → Bool) (i : Fin n) (Jc : Finset (Fin m)) :
    let obs : (Fin n → Bool) → (↥Jc → Bool) × Fin (n + 1) :=
      fun x => (fun j => g j.1 x, ⟨hammingWeight x, Nat.lt_succ_of_le (hammingWeight_le x)⟩)
    let Dv : (↥Jc → Bool) → Finset (Fin n → Bool) :=
      fun v => D.filter fun x => ∀ j : ↥Jc, g j.1 x = v j
    let Dvw : (↥Jc → Bool) → Fin (n + 1) → Finset (Fin n → Bool) :=
      fun v w => (Dv v).filter fun x => hammingWeight x = w.1
    conditionalEntropy ((uniformOfFinset D hD).map fun x => (obs x, x i)) =
      ∑ v : ↥Jc → Bool, ((Dv v).card : ℝ) / (D.card : ℝ) *
        ∑ w : Fin (n + 1), ((Dvw v w).card : ℝ) / ((Dv v).card : ℝ) *
          binEntropy ((((Dvw v w).filter fun x => x i = true).card : ℝ) /
            ((Dvw v w).card : ℝ)) := by
  classical
  intro obs Dv Dvw
  set pD := uniformOfFinset D hD
  set joint := pD.map fun x => (obs x, x i)
  have hDpos : (0 : ℝ) < D.card := Nat.cast_pos.mpr hD.card_pos
  have hfst : joint.map Prod.fst = pD.map obs := by rw [PMF.map_comp]; rfl
  have hfilter_vw (v : ↥Jc → Bool) (w : Fin (n + 1)) :
      D.filter (fun x => obs x = (v, w)) = Dvw v w := by
    ext x; simp only [Finset.mem_filter, obs, Dvw, Dv, Prod.mk.injEq, funext_iff, Fin.ext_iff]
    tauto
  have hfilter_true (v : ↥Jc → Bool) (w : Fin (n + 1)) :
      D.filter (fun x => (obs x, x i) = ((v, w), true)) =
        (Dvw v w).filter (fun x => x i = true) := by
    ext x; simp only [Finset.mem_filter, obs, Dvw, Dv, Prod.mk.injEq, funext_iff, Fin.ext_iff]
    tauto
  rw [conditionalEntropy_eq_sum, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun v _ => ?_
  by_cases hv : (Dv v).Nonempty
  · have hvpos : (0 : ℝ) < (Dv v).card := Nat.cast_pos.mpr hv.card_pos
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun w _ => ?_
    have hmarg : ((joint.map Prod.fst) (v, w)).toReal = ((Dvw v w).card : ℝ) / (D.card : ℝ) := by
      rw [hfst, map_uniformOfFinset_apply_toReal, hfilter_vw]
    rw [hmarg, entropy_bool_eq_binEntropy]
    by_cases hvw : (Dvw v w).Nonempty
    · have hvwpos : (0 : ℝ) < (Dvw v w).card := Nat.cast_pos.mpr hvw.card_pos
      have hsupp : (v, w) ∈ (joint.map Prod.fst).support := by
        rw [PMF.mem_support_iff]
        intro hzero
        have hzero' : ((joint.map Prod.fst) (v, w)).toReal = 0 := by simp [hzero]
        rw [hmarg] at hzero'
        linarith [div_pos hvwpos hDpos]
      have hcond : (conditionalSnd joint (v, w) true).toReal =
          (((Dvw v w).filter fun x => x i = true).card : ℝ) / ((Dvw v w).card : ℝ) := by
        rw [conditionalSnd_apply _ _ hsupp, ENNReal.toReal_div, hmarg,
          show (joint ((v, w), true)).toReal =
            (((Dvw v w).filter fun x => x i = true).card : ℝ) / (D.card : ℝ) from by
            rw [map_uniformOfFinset_apply_toReal, hfilter_true],
          div_div_div_cancel_right₀ hDpos.ne']
      rw [hcond, ← mul_assoc]
      congr 1
      rw [mul_comm (((Dv v).card : ℝ) / (D.card : ℝ)), div_mul_div_cancel₀ hvpos.ne']
    · rw [Finset.not_nonempty_iff_eq_empty] at hvw
      simp [hvw]
  · rw [Finset.not_nonempty_iff_eq_empty] at hv
    have hDvw0 (w : Fin (n + 1)) : (Dvw v w).card = 0 := by simp [Dvw, hv]
    simp only [hv, Finset.card_empty, Nat.cast_zero, zero_div, zero_mul, hfst]
    refine Finset.sum_eq_zero fun w _ => ?_
    rw [map_uniformOfFinset_apply_toReal, hfilter_vw, hDvw0]
    simp

/-! ### Markov, pigeonhole, and pairing helpers for Lemma 26 -/

private theorem markov_good_fibers {n m : ℕ} (D : Finset (Fin n → Bool)) (hD : D.Nonempty)
    (g : Fin m → (Fin n → Bool) → Bool) (i : Fin n) (Jc : Finset (Fin m)) :
    let Dv : (↥Jc → Bool) → Finset (Fin n → Bool) :=
      fun v => D.filter fun x => ∀ j : ↥Jc, g j.1 x = v j
    let isGood : (↥Jc → Bool) → Prop :=
      fun v => (Dv v).Nonempty ∧
        (((Dv v).filter fun x => flipBit x i ∉ D).card : ℝ) / ((Dv v).card : ℝ) ≤
          2 * probFlipOut D i
    1 / 2 ≤ ∑ v : ↥Jc → Bool with isGood v, ((Dv v).card : ℝ) / (D.card : ℝ) := by
  classical
  intro Dv isGood
  have hDpos : (0 : ℝ) < D.card := Nat.cast_pos.mpr hD.card_pos
  have hpart := card_filter_eq_sum_fiber D g Jc
  have hbad_part : (∑ v : ↥Jc → Bool, ((Dv v).filter fun x => flipBit x i ∉ D).card) =
      (D.filter fun x => flipBit x i ∉ D).card := by
    have h := card_filter_eq_sum_fiber (D.filter fun x => flipBit x i ∉ D) g Jc
    rw [← h]
    refine Finset.sum_congr rfl fun v _ => congrArg Finset.card (Finset.ext fun x => ?_)
    simp only [Dv, Finset.mem_filter]; tauto
  have hsum_one : (∑ v : ↥Jc → Bool, ((Dv v).card : ℝ) / (D.card : ℝ)) = 1 := by
    rw [← Finset.sum_div]; norm_cast
    rw [hpart, div_self (Nat.cast_ne_zero.mpr hD.card_pos.ne')]
  by_cases hprob0 : probFlipOut D i = 0
  · have hfilter0 : (D.filter fun x => flipBit x i ∉ D).card = 0 := by
      have h := hprob0; rw [probFlipOut_eq, div_eq_zero_iff] at h
      exact_mod_cast h.resolve_right hDpos.ne'
    have hgood_of_ne : ∀ v, (Dv v).Nonempty → isGood v := fun v hv => by
      refine ⟨hv, ?_⟩
      have hsub : ((Dv v).filter fun x => flipBit x i ∉ D).card ≤
          (D.filter fun x => flipBit x i ∉ D).card :=
        Finset.card_le_card fun x hx =>
          Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp (Finset.mem_filter.mp hx).1).1,
            (Finset.mem_filter.mp hx).2⟩
      rw [hfilter0, Nat.le_zero] at hsub
      simp [hsub, hprob0]
    have hsum_eq : (∑ v : ↥Jc → Bool with isGood v, ((Dv v).card : ℝ) / (D.card : ℝ)) =
        ∑ v : ↥Jc → Bool, ((Dv v).card : ℝ) / (D.card : ℝ) := by
      refine Finset.sum_subset (Finset.filter_subset _ _) fun v _ hnv => ?_
      have hemp : ¬(Dv v).Nonempty := fun hv =>
        hnv (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hgood_of_ne v hv⟩)
      rw [Finset.not_nonempty_iff_eq_empty] at hemp
      simp [hemp]
    rw [hsum_eq, hsum_one]; norm_num
  · have hprob_pos : 0 < probFlipOut D i :=
      lt_of_le_of_ne (probFlipOut_nonneg D i) (Ne.symm hprob0)
    have hbad_bound : 2 * probFlipOut D i *
        (∑ v : ↥Jc → Bool with ¬isGood v, ((Dv v).card : ℝ)) ≤
        probFlipOut D i * (D.card : ℝ) := by
      rw [Finset.mul_sum]
      calc
        ∑ v ∈ Finset.univ.filter (fun v => ¬isGood v), 2 * probFlipOut D i * ((Dv v).card : ℝ)
          ≤ ∑ v ∈ Finset.univ.filter (fun v => ¬isGood v),
              (((Dv v).filter fun x => flipBit x i ∉ D).card : ℝ) := by
            refine Finset.sum_le_sum fun v hv => ?_
            have hng : ¬isGood v := (Finset.mem_filter.mp hv).2
            by_cases hne : (Dv v).Nonempty
            · have hvpos : (0 : ℝ) < (Dv v).card := Nat.cast_pos.mpr hne.card_pos
              have hlt : 2 * probFlipOut D i <
                  (((Dv v).filter fun x => flipBit x i ∉ D).card : ℝ) / ((Dv v).card : ℝ) := by
                by_contra hle; exact hng ⟨hne, not_lt.mp hle⟩
              exact ((lt_div_iff₀ hvpos).mp hlt).le
            · rw [Finset.not_nonempty_iff_eq_empty] at hne; simp [hne]
        _ ≤ ∑ v : ↥Jc → Bool, (((Dv v).filter fun x => flipBit x i ∉ D).card : ℝ) :=
            Finset.sum_le_univ_sum_of_nonneg fun _ => Nat.cast_nonneg _
        _ = probFlipOut D i * (D.card : ℝ) := by
            norm_cast; rw [hbad_part, probFlipOut_eq, div_mul_cancel₀ _ hDpos.ne']
    have hbad_half :
        (∑ v : ↥Jc → Bool with ¬isGood v, ((Dv v).card : ℝ) / (D.card : ℝ)) ≤ 1 / 2 := by
      rw [← Finset.sum_div, div_le_iff₀ hDpos]; nlinarith
    have hsplit := Finset.sum_filter_add_sum_filter_not Finset.univ isGood
      (fun v => ((Dv v).card : ℝ) / (D.card : ℝ))
    linarith

private theorem card_image_hammingWeight_le {n m q : ℕ}
    (D : Finset (Fin n → Bool)) (f : (Fin n → Bool) → ℕ)
    (hfD : ∀ x ∈ D, f x = hammingWeight x)
    (g : Fin m → (Fin n → Bool) → Bool) (h : (Fin m → Bool) → ℕ)
    (hcomp : ∀ x, f x = h (fun j => g j x))
    (Jc : Finset (Fin m)) (hJc_compl : (Finset.univ \ Jc).card ≤ q) (v : ↥Jc → Bool) :
    ((D.filter fun x => ∀ j : ↥Jc, g j.1 x = v j).image hammingWeight).card ≤ 2 ^ q := by
  classical
  let Ji := Finset.univ \ Jc
  let Dv := D.filter fun x => ∀ j : ↥Jc, g j.1 x = v j
  let reconstruct : (↥Ji → Bool) → ℕ := fun u =>
    h fun j => if hj : j ∈ Jc then v ⟨j, hj⟩ else u ⟨j, Finset.mem_sdiff.mpr ⟨Finset.mem_univ j,
      hj⟩⟩
  have hsub : Dv.image hammingWeight ⊆ Finset.univ.image reconstruct := by
    intro w hw
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hw
    have hxD : x ∈ D := (Finset.mem_filter.mp hx).1
    have hxv : ∀ j : ↥Jc, g j.1 x = v j := (Finset.mem_filter.mp hx).2
    refine Finset.mem_image.mpr ⟨fun j => g j.1 x, Finset.mem_univ _, ?_⟩
    rw [← hfD x hxD, hcomp x]
    dsimp [reconstruct]; congr 1; funext j
    by_cases hj : j ∈ Jc
    · simp [hj, hxv ⟨j, hj⟩]
    · simp [hj]
  calc
    (Dv.image hammingWeight).card ≤ (Finset.univ.image reconstruct).card :=
      Finset.card_le_card hsub
    _ ≤ (Finset.univ : Finset (↥Ji → Bool)).card := Finset.card_image_le
    _ = 2 ^ Ji.card := by simp
    _ ≤ 2 ^ q := Nat.pow_le_pow_right (by norm_num) hJc_compl

private theorem sum_range_sub_prev (p : ℕ → ℝ) (k : ℕ) :
    ∑ w ∈ Finset.range (k + 1), (p w - if w = 0 then 0 else p (w - 1)) = p k := by
  induction k with
  | zero => simp
  | succ k ih => rw [Finset.sum_range_succ, ih]; simp

private theorem exists_good_weight_jump {n q : ℕ} (Wv : Finset ℕ) (hWv : Wv.card ≤ 2 ^ q)
    (p : ℕ → ℝ) (hp_nonneg : ∀ w, 0 ≤ p w) (hp_mem : ∀ {w}, 0 < p w → w ∈ Wv)
    (hp_sum : 1 / 2 ≤ ∑ w ∈ Finset.range (n + 1), p w) :
    ∃ wstar < n + 1, 0 < p wstar ∧
      ((2 : ℝ) ^ (2 * q + 1))⁻¹ ≤ p wstar - (if wstar = 0 then 0 else p (wstar - 1)) := by
  classical
  let Ppos := (Finset.range (n + 1)).filter fun w => 0 < p w
  have hPpos_card : Ppos.card ≤ 2 ^ q :=
    (Finset.card_le_card fun _ hw => hp_mem (Finset.mem_filter.mp hw).2).trans hWv
  have hPpos_sum : ∑ w ∈ Ppos, p w = ∑ w ∈ Finset.range (n + 1), p w := by
    rw [← Finset.sum_filter_add_sum_filter_not (Finset.range (n + 1)) (fun w => 0 < p w) p]
    have hz : ∑ w ∈ (Finset.range (n + 1)).filter (fun w => ¬0 < p w), p w = 0 :=
      Finset.sum_eq_zero fun w hw =>
        le_antisymm (not_lt.mp (Finset.mem_filter.mp hw).2) (hp_nonneg w)
    linarith
  have hPpos_ne : Ppos.Nonempty := by
    by_contra hemp; rw [Finset.not_nonempty_iff_eq_empty] at hemp
    simp [hemp] at hPpos_sum; linarith
  have hwmax_ex : ∃ wmax ∈ Ppos, ((2 : ℝ) ^ (q + 1))⁻¹ ≤ p wmax := by
    by_contra hno; push Not at hno
    have hlt := Finset.sum_lt_sum_of_nonempty hPpos_ne hno
    have hle : ∑ _w ∈ Ppos, ((2 : ℝ) ^ (q + 1))⁻¹ ≤ (1 / 2 : ℝ) := by
      rw [Finset.sum_const, nsmul_eq_mul, pow_succ, mul_inv]
      have hcast : (Ppos.card : ℝ) ≤ (2 : ℝ) ^ q := by exact_mod_cast hPpos_card
      calc (Ppos.card : ℝ) * (((2 : ℝ) ^ q)⁻¹ * (2 : ℝ)⁻¹)
          ≤ (2 : ℝ) ^ q * (((2 : ℝ) ^ q)⁻¹ * (2 : ℝ)⁻¹) := by gcongr
        _ = 1 / 2 := by field_simp
    linarith
  obtain ⟨wmax, hwmax_mem, hwmax_lb⟩ := hwmax_ex
  have hwmax_lt : wmax < n + 1 := Finset.mem_range.mp (Finset.mem_filter.mp hwmax_mem).1
  let pPrev : ℕ → ℝ := fun w => if w = 0 then 0 else p (w - 1)
  have hpPrev_nonneg (w : ℕ) : 0 ≤ pPrev w := by
    dsimp [pPrev]; split_ifs <;> [norm_num; exact hp_nonneg _]
  let S := (Finset.range (wmax + 1)).filter fun w => 0 < p w
  have hS_card : S.card ≤ 2 ^ q := by
    refine (Finset.card_le_card fun w hw => ?_).trans hPpos_card
    simp only [S, Ppos, Finset.mem_filter, Finset.mem_range] at hw ⊢
    exact ⟨by omega, hw.2⟩
  have hS_ne : S.Nonempty :=
    ⟨wmax, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.lt_succ_self wmax),
      (Finset.mem_filter.mp hwmax_mem).2⟩⟩
  have hS_sum : ((2 : ℝ) ^ (q + 1))⁻¹ ≤ ∑ w ∈ S, (p w - pPrev w) := by
    have htel := sum_range_sub_prev p wmax
    have hsplit := Finset.sum_filter_add_sum_filter_not (Finset.range (wmax + 1))
      (fun w => 0 < p w) (fun w => p w - pPrev w)
    have hrest : ∑ w ∈ (Finset.range (wmax + 1)).filter (fun w => ¬0 < p w), (p w - pPrev w) ≤ 0 :=
      Finset.sum_nonpos fun w hw => by
        have hp0 : p w = 0 := le_antisymm (not_lt.mp (Finset.mem_filter.mp hw).2) (hp_nonneg w)
        linarith [hpPrev_nonneg w]
    linarith
  have hwstar_ex : ∃ wstar ∈ S, ((2 : ℝ) ^ (2 * q + 1))⁻¹ ≤ p wstar - pPrev wstar := by
    by_contra hno; push Not at hno
    have hlt := Finset.sum_lt_sum_of_nonempty hS_ne hno
    have hle : ∑ _w ∈ S, ((2 : ℝ) ^ (2 * q + 1))⁻¹ ≤ ((2 : ℝ) ^ (q + 1))⁻¹ := by
      rw [Finset.sum_const, nsmul_eq_mul]
      have hcast : (S.card : ℝ) ≤ (2 : ℝ) ^ q := by exact_mod_cast hS_card
      have hpow : (2 : ℝ) ^ (2 * q + 1) = (2 : ℝ) ^ q * (2 : ℝ) ^ (q + 1) := by
        rw [← pow_add]; congr 1; omega
      calc (S.card : ℝ) * ((2 : ℝ) ^ (2 * q + 1))⁻¹
          ≤ (2 : ℝ) ^ q * ((2 : ℝ) ^ (2 * q + 1))⁻¹ := by gcongr
        _ = ((2 : ℝ) ^ (q + 1))⁻¹ := by rw [hpow]; field_simp
    linarith
  obtain ⟨wstar, hwstar_mem, hgap⟩ := hwstar_ex
  have hwstar_lt : wstar < n + 1 := by
    have := Finset.mem_range.mp (Finset.mem_filter.mp hwstar_mem).1; omega
  exact ⟨wstar, hwstar_lt, (Finset.mem_filter.mp hwstar_mem).2, hgap⟩

private theorem real_ratio_bound {q : ℕ} {b c : ℝ} (hq1 : 1 ≤ q)
    (hb1 : b ≤ 1) (hc0 : 0 ≤ c) (hgap : ((2 : ℝ) ^ (2 * q + 1))⁻¹ ≤ b - c) :
    (2 * ((2 : ℝ) ^ (10 * q))⁻¹ + c / 2) / ((b + c) / 2) ≤
      1 / 2 - ((2 : ℝ) ^ (2 * q + 4))⁻¹ := by
  set a : ℝ := 4 * ((2 : ℝ) ^ (10 * q))⁻¹
  set δ : ℝ := ((2 : ℝ) ^ (2 * q + 1))⁻¹
  have hδ_pos : 0 < δ := by positivity
  have ha_le : a ≤ ((2 : ℝ) ^ (2 * q + 3))⁻¹ := by
    have hinv : ((2 : ℝ) ^ (10 * q))⁻¹ ≤ ((2 : ℝ) ^ (2 * q + 5))⁻¹ :=
      inv_anti₀ (by positivity) (pow_le_pow_right₀ (by norm_num) (by omega))
    have h4 : (2 : ℝ) ^ (2 * q + 5) = 4 * (2 : ℝ) ^ (2 * q + 3) := by
      rw [show 2 * q + 5 = 2 + (2 * q + 3) by omega, pow_add]; norm_num
    dsimp [a]; rw [h4, mul_inv] at hinv; linarith
  have hb_ge : δ ≤ b := by linarith
  have ha_lt_b : a < b := by
    have hlt : ((2 : ℝ) ^ (2 * q + 3))⁻¹ < ((2 : ℝ) ^ (2 * q + 1))⁻¹ :=
      inv_strictAnti₀ (by positivity) (pow_lt_pow_right₀ (by norm_num) (by omega))
    linarith
  have hden_pos : 0 < b + c := by linarith
  have h2b_pos : 0 < 2 * b - δ := by linarith
  have h2b_le : 2 * b - δ ≤ 2 := by linarith
  have hfrac : (2 * ((2 : ℝ) ^ (10 * q))⁻¹ + c / 2) / ((b + c) / 2) = (a + c) / (b + c) := by
    have hnum : 2 * ((2 : ℝ) ^ (10 * q))⁻¹ + c / 2 = (a + c) / 2 := by dsimp [a]; ring
    rw [hnum, div_div_div_cancel_right₀ two_ne_zero]
  have hmono : (a + c) / (b + c) ≤ (a + b - δ) / (2 * b - δ) := by
    rw [div_le_div_iff₀ hden_pos h2b_pos]
    have hfact : (a + b - δ) * (b + c) - (a + c) * (2 * b - δ) = (b - a) * (b - δ - c) := by ring
    have hnn : 0 ≤ (b - a) * (b - δ - c) := mul_nonneg (by linarith) (by linarith)
    linarith
  have hid : (a + b - δ) / (2 * b - δ) = 1 / 2 - (δ / 2 - a) / (2 * b - δ) := by
    rw [eq_sub_iff_add_eq, ← add_div, div_eq_iff h2b_pos.ne']
    ring
  have hnum_ge : ((2 : ℝ) ^ (2 * q + 3))⁻¹ ≤ δ / 2 - a := by
    have hδ2 : δ / 2 = 2 * ((2 : ℝ) ^ (2 * q + 3))⁻¹ := by
      dsimp [δ]; rw [show 2 * q + 3 = 2 + (2 * q + 1) by omega, pow_add, mul_inv]; ring
    linarith
  have hnum_nonneg : 0 ≤ δ / 2 - a := le_trans (by positivity) hnum_ge
  have htail_ge : ((2 : ℝ) ^ (2 * q + 4))⁻¹ ≤ (δ / 2 - a) / (2 * b - δ) := by
    have hpow : (2 : ℝ) ^ (2 * q + 4) = (2 : ℝ) ^ (2 * q + 3) * 2 := by rw [pow_succ]
    calc ((2 : ℝ) ^ (2 * q + 4))⁻¹
        = ((2 : ℝ) ^ (2 * q + 3))⁻¹ / 2 := by rw [hpow, mul_inv, div_eq_mul_inv]
      _ ≤ (δ / 2 - a) / 2 := by linarith
      _ ≤ (δ / 2 - a) / (2 * b - δ) :=
          div_le_div_of_nonneg_left hnum_nonneg h2b_pos h2b_le
  linarith

private theorem good_weight_prob_bounds {n q : ℕ}
    (D Dv : Finset (Fin n → Bool)) (hDv_sub : Dv ⊆ D) (hv : Dv.Nonempty)
    (i : Fin n) (hq1 : 1 ≤ q)
    (hflip_mem : ∀ x ∈ Dv, flipBit x i ∈ D → flipBit x i ∈ Dv)
    (hbad : (((Dv.filter fun x => flipBit x i ∉ D).card : ℝ) / (Dv.card : ℝ)) ≤
      2 * ((2 : ℝ) ^ (10 * q))⁻¹)
    (wstar : ℕ)
    (hgap : ((2 : ℝ) ^ (2 * q + 1))⁻¹ ≤
      ((Dv.filter fun x => flipBit x i ∈ D ∧
        hammingWeight (updateBit x i false) = wstar).card : ℝ) /
        (Dv.card : ℝ) -
      (if wstar = 0 then 0 else
        ((Dv.filter fun x => flipBit x i ∈ D ∧
          hammingWeight (updateBit x i false) = wstar - 1).card : ℝ) / (Dv.card : ℝ))) :
    let Dvw := Dv.filter fun x => hammingWeight x = wstar
    ((2 : ℝ) ^ (2 * q + 2))⁻¹ ≤ (Dvw.card : ℝ) / (Dv.card : ℝ) ∧
      ((Dvw.filter fun x => x i = true).card : ℝ) / (Dvw.card : ℝ) ≤
        1 / 2 - ((2 : ℝ) ^ (2 * q + 4))⁻¹ := by
  classical
  intro Dvw
  have hvpos : (0 : ℝ) < Dv.card := Nat.cast_pos.mpr hv.card_pos
  let p : ℕ → ℝ := fun w =>
    ((Dv.filter fun x => flipBit x i ∈ D ∧ hammingWeight (updateBit x i false) = w).card : ℝ) /
      (Dv.card : ℝ)
  let pPrev : ℝ := if wstar = 0 then 0 else p (wstar - 1)
  have hp_le_one : p wstar ≤ 1 := by
    rw [div_le_one hvpos]; exact_mod_cast Finset.card_filter_le Dv _
  have hpPrev_nonneg : 0 ≤ pPrev := by dsimp [pPrev]; split_ifs <;> positivity
  let A : ℕ → Finset (Fin n → Bool) := fun w =>
    Dv.filter fun x => flipBit x i ∈ D ∧ x i = false ∧ hammingWeight (updateBit x i false) = w
  let B : ℕ → Finset (Fin n → Bool) := fun w =>
    Dv.filter fun x => flipBit x i ∈ D ∧ x i = true ∧ hammingWeight (updateBit x i false) = w
  have hAB_card (w : ℕ) : (A w).card = (B w).card := by
    refine Finset.card_bij (fun x _ => flipBit x i) ?_ ?_ ?_
    · intro x hx
      obtain ⟨hxDv, hDflip, hxi, hwt⟩ := Finset.mem_filter.mp hx
      refine Finset.mem_filter.mpr ⟨hflip_mem x hxDv hDflip, ?_, ?_, ?_⟩
      · simpa [flipBit_flipBit] using hDv_sub hxDv
      · simp [hxi]
      · simpa using hwt
    · exact fun _ _ _ _ h => flipBit_injective i h
    · intro y hy
      obtain ⟨hyDv, hDflip, hyi, hwt⟩ := Finset.mem_filter.mp hy
      refine ⟨flipBit y i, Finset.mem_filter.mpr ⟨hflip_mem y hyDv hDflip, ?_, ?_, ?_⟩,
        flipBit_flipBit y i⟩
      · simpa [flipBit_flipBit] using hDv_sub hyDv
      · simp [hyi]
      · simpa using hwt
  have hA_prob (w : ℕ) : ((A w).card : ℝ) / (Dv.card : ℝ) = p w / 2 := by
    have hunion : A w ∪ B w =
        Dv.filter fun x => flipBit x i ∈ D ∧ hammingWeight (updateBit x i false) = w := by
      ext x; simp only [A, B, Finset.mem_union, Finset.mem_filter]
      cases hxi : x i <;> simp
    have hdisj : Disjoint (A w) (B w) := Finset.disjoint_left.mpr fun x hxA hxB => by
      have h1 := (Finset.mem_filter.mp hxA).2.2.1
      have h2 := (Finset.mem_filter.mp hxB).2.2.1
      simp [h1] at h2
    have hcard_eq : 2 * (A w).card =
        (Dv.filter fun x => flipBit x i ∈ D ∧ hammingWeight (updateBit x i false) = w).card := by
      rw [← hunion, Finset.card_union_of_disjoint hdisj, ← hAB_card w]; omega
    have hcast : (2 : ℝ) * ((A w).card : ℝ) =
        ((Dv.filter fun x => flipBit x i ∈ D ∧ hammingWeight (updateBit x i false) = w).card : ℝ) :=
      by exact_mod_cast hcard_eq
    dsimp [p]; rw [← hcast]; field_simp
  have hB_prob (w : ℕ) : ((B w).card : ℝ) / (Dv.card : ℝ) = p w / 2 := by
    rw [← hAB_card w, hA_prob]
  have hA_sub : A wstar ⊆ Dvw := fun x hx => by
    obtain ⟨hxDv, _, hxi, hwt⟩ := Finset.mem_filter.mp hx
    have hux : updateBit x i false = x := by ext j; by_cases hj : j = i <;> simp [hj, hxi]
    exact Finset.mem_filter.mpr ⟨hxDv, by rwa [hux] at hwt⟩
  have hB_sub : ∀ _ : 1 ≤ wstar, B (wstar - 1) ⊆ Dvw := fun h1 x hx => by
    obtain ⟨hxDv, _, hxi, hwt⟩ := Finset.mem_filter.mp hx
    have := hammingWeight_eq_updateBit_false_add x i
    simp only [hxi, ↓reduceIte] at this
    exact Finset.mem_filter.mpr ⟨hxDv, by omega⟩
  have hDvw_lb : (p wstar + pPrev) / 2 ≤ (Dvw.card : ℝ) / (Dv.card : ℝ) := by
    by_cases h1 : 1 ≤ wstar
    · have hdisj : Disjoint (A wstar) (B (wstar - 1)) :=
      Finset.disjoint_left.mpr fun x hxA hxB => by
        have hxa := (Finset.mem_filter.mp hxA).2.2.1
        have hxb := (Finset.mem_filter.mp hxB).2.2.1
        simp [hxa] at hxb
      have hcard_le : (A wstar).card + (B (wstar - 1)).card ≤ Dvw.card := by
        rw [← Finset.card_union_of_disjoint hdisj]
        exact Finset.card_le_card (Finset.union_subset hA_sub (hB_sub h1))
      have hpP : pPrev = p (wstar - 1) := by dsimp [pPrev]; simp [show wstar ≠ 0 by omega]
      rw [hpP]
      have hcast : ((A wstar).card : ℝ) / (Dv.card : ℝ) +
          ((B (wstar - 1)).card : ℝ) / (Dv.card : ℝ) ≤ (Dvw.card : ℝ) / (Dv.card : ℝ) := by
        rw [← add_div]; gcongr; exact_mod_cast hcard_le
      rw [hA_prob, hB_prob] at hcast; linarith
    · have hw0 : wstar = 0 := by omega
      have hpP : pPrev = 0 := by simp [pPrev, hw0]
      rw [hpP, add_zero, ← hA_prob]
      exact div_le_div_of_nonneg_right (Nat.cast_le.mpr (Finset.card_le_card hA_sub)) hvpos.le
  have hmass_lb : ((2 : ℝ) ^ (2 * q + 2))⁻¹ ≤ (Dvw.card : ℝ) / (Dv.card : ℝ) := by
    have hpow : (2 : ℝ) ^ (2 * q + 2) = (2 : ℝ) ^ (2 * q + 1) * 2 := by rw [pow_succ]
    calc ((2 : ℝ) ^ (2 * q + 2))⁻¹
        = ((2 : ℝ) ^ (2 * q + 1))⁻¹ / 2 := by rw [hpow, mul_inv, div_eq_mul_inv]
      _ ≤ (p wstar + pPrev) / 2 := by change ((2 : ℝ) ^ (2 * q + 1))⁻¹ ≤ p wstar - pPrev at hgap
                                      linarith
      _ ≤ (Dvw.card : ℝ) / (Dv.card : ℝ) := hDvw_lb
  refine ⟨hmass_lb, ?_⟩
  have hsub : Dvw.filter (fun x => x i = true) ⊆
      (Dv.filter fun x => flipBit x i ∉ D) ∪
        (if _ : 1 ≤ wstar then B (wstar - 1) else ∅) := by
    intro x hx
    obtain ⟨hxDvw, hxi⟩ := Finset.mem_filter.mp hx
    obtain ⟨hxDv, hwt⟩ := Finset.mem_filter.mp hxDvw
    by_cases hDflip : flipBit x i ∈ D
    · refine Finset.mem_union_right _ ?_
      have hpos_wt : 0 < hammingWeight x := by
        rw [hammingWeight_eq_card]; exact Finset.card_pos.mpr ⟨i, by simp [hxi]⟩
      have h1 : 1 ≤ wstar := by omega
      simp only [h1, ↓reduceDIte]
      refine Finset.mem_filter.mpr ⟨hxDv, hDflip, hxi, ?_⟩
      rw [hammingWeight_updateBit_false, hxi, hwt]; simp
    · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hxDv, hDflip⟩)
  have hcard_le : (Dvw.filter fun x => x i = true).card ≤
      (Dv.filter fun x => flipBit x i ∉ D).card +
        (if 1 ≤ wstar then (B (wstar - 1)).card else 0) := by
    calc (Dvw.filter fun x => x i = true).card
        ≤ ((Dv.filter fun x => flipBit x i ∉ D) ∪
            (if _ : 1 ≤ wstar then B (wstar - 1) else ∅)).card := Finset.card_le_card hsub
      _ ≤ (Dv.filter fun x => flipBit x i ∉ D).card +
            (if _ : 1 ≤ wstar then B (wstar - 1) else ∅).card := Finset.card_union_le _ _
      _ = _ := by split_ifs <;> simp
  have hr_num_ub : ((Dvw.filter fun x => x i = true).card : ℝ) / (Dv.card : ℝ) ≤
      2 * ((2 : ℝ) ^ (10 * q))⁻¹ + pPrev / 2 := by
    by_cases h1 : 1 ≤ wstar
    · have hcard_le' : (Dvw.filter fun x => x i = true).card ≤
          (Dv.filter fun x => flipBit x i ∉ D).card + (B (wstar - 1)).card := by
        simpa [h1] using hcard_le
      have hdiv_le : ((Dvw.filter fun x => x i = true).card : ℝ) / (Dv.card : ℝ) ≤
          ((Dv.filter fun x => flipBit x i ∉ D).card : ℝ) / (Dv.card : ℝ) +
            ((B (wstar - 1)).card : ℝ) / (Dv.card : ℝ) := by
        rw [← add_div, div_le_div_iff_of_pos_right hvpos]
        exact_mod_cast hcard_le'
      have hBp : ((B (wstar - 1)).card : ℝ) / (Dv.card : ℝ) = pPrev / 2 := by
        rw [hB_prob]; simp [pPrev, show wstar ≠ 0 by omega]
      linarith
    · have hw0 : wstar = 0 := by omega
      have hcard_le' : (Dvw.filter fun x => x i = true).card ≤
          (Dv.filter fun x => flipBit x i ∉ D).card := by
        simpa [h1] using hcard_le
      have hdiv_le : ((Dvw.filter fun x => x i = true).card : ℝ) / (Dv.card : ℝ) ≤
          ((Dv.filter fun x => flipBit x i ∉ D).card : ℝ) / (Dv.card : ℝ) := by
        rw [div_le_div_iff_of_pos_right hvpos]
        exact_mod_cast hcard_le'
      have hp0 : pPrev = 0 := by simp [pPrev, hw0]
      linarith
  have hr_eq : ((Dvw.filter fun x => x i = true).card : ℝ) / (Dvw.card : ℝ) =
      (((Dvw.filter fun x => x i = true).card : ℝ) / (Dv.card : ℝ)) /
        ((Dvw.card : ℝ) / (Dv.card : ℝ)) :=
    (div_div_div_cancel_right₀ hvpos.ne' _ _).symm
  have hden_pos : 0 < (p wstar + pPrev) / 2 := by
    have : (0 : ℝ) < ((2 : ℝ) ^ (2 * q + 1))⁻¹ := by positivity
    change ((2 : ℝ) ^ (2 * q + 1))⁻¹ ≤ p wstar - pPrev at hgap
    linarith
  calc ((Dvw.filter fun x => x i = true).card : ℝ) / (Dvw.card : ℝ)
      = (((Dvw.filter fun x => x i = true).card : ℝ) / (Dv.card : ℝ)) /
          ((Dvw.card : ℝ) / (Dv.card : ℝ)) := hr_eq
    _ ≤ (2 * ((2 : ℝ) ^ (10 * q))⁻¹ + pPrev / 2) / ((p wstar + pPrev) / 2) :=
        div_le_div₀ (by positivity) hr_num_ub hden_pos hDvw_lb
    _ ≤ 1 / 2 - ((2 : ℝ) ^ (2 * q + 4))⁻¹ :=
        real_ratio_bound hq1 hp_le_one hpPrev_nonneg hgap

private theorem good_fiber_entropy_bound {n m q : ℕ}
    (D : Finset (Fin n → Bool))
    (f : (Fin n → Bool) → ℕ) (hfD : ∀ x ∈ D, f x = hammingWeight x)
    (g : Fin m → (Fin n → Bool) → Bool) (h : (Fin m → Bool) → ℕ)
    (hcomp : ∀ x, f x = h (fun j => g j x))
    (i : Fin n) (hq1 : 1 ≤ q)
    (Jc : Finset (Fin m)) (hJc : ∀ j ∈ Jc, ¬DependsOn (g j) i)
    (hJc_compl : (Finset.univ \ Jc).card ≤ q)
    (hprob : probFlipOut D i ≤ ((2 : ℝ) ^ (10 * q))⁻¹)
    (v : ↥Jc → Bool)
    (hv : (D.filter fun x => ∀ j : ↥Jc, g j.1 x = v j).Nonempty)
    (hgood : (((D.filter fun x => ∀ j : ↥Jc, g j.1 x = v j).filter
      fun x => flipBit x i ∉ D).card : ℝ) /
      ((D.filter fun x => ∀ j : ↥Jc, g j.1 x = v j).card : ℝ) ≤ 2 * probFlipOut D i) :
    let Dv := D.filter fun x => ∀ j : ↥Jc, g j.1 x = v j
    let Dvw : Fin (n + 1) → Finset (Fin n → Bool) :=
      fun w => Dv.filter fun x => hammingWeight x = w.1
    ∑ w : Fin (n + 1), ((Dvw w).card : ℝ) / (Dv.card : ℝ) *
      binEntropy ((((Dvw w).filter fun x => x i = true).card : ℝ) / ((Dvw w).card : ℝ)) ≤
      1 - ((2 : ℝ) ^ (6 * q + 9))⁻¹ := by
  classical
  intro Dv Dvw
  have hvpos : (0 : ℝ) < Dv.card := Nat.cast_pos.mpr hv.card_pos
  have hflip_mem : ∀ x ∈ Dv, flipBit x i ∈ D → flipBit x i ∈ Dv := fun x hx hDflip => by
    refine Finset.mem_filter.mpr ⟨hDflip, fun j => ?_⟩
    rw [apply_flipBit_of_not_dependsOn (hJc j.1 j.2) x]
    exact (Finset.mem_filter.mp hx).2 j
  let Wv := Dv.image hammingWeight
  have hWv_card : Wv.card ≤ 2 ^ q :=
    card_image_hammingWeight_le D f hfD g h hcomp Jc hJc_compl v
  let p : ℕ → ℝ := fun w =>
    ((Dv.filter fun x => flipBit x i ∈ D ∧ hammingWeight (updateBit x i false) = w).card : ℝ) /
      (Dv.card : ℝ)
  have hp_mem {w : ℕ} (hw : 0 < p w) : w ∈ Wv := by
    have hne : (Dv.filter fun x =>
        flipBit x i ∈ D ∧ hammingWeight (updateBit x i false) = w).Nonempty := by
      rw [Finset.nonempty_iff_ne_empty]; intro hemp; simp [p, hemp] at hw
    obtain ⟨x, hx⟩ := hne
    obtain ⟨hxDv, hDflip, hwt⟩ := Finset.mem_filter.mp hx
    have hyDv : updateBit x i false ∈ Dv := by
      cases hxi : x i
      · have : updateBit x i false = x := by ext j; by_cases hj : j = i <;> simp [hj, hxi]
        rwa [this]
      · have : updateBit x i false = flipBit x i := by
          ext j; by_cases hj : j = i <;> simp [hj, hxi]
        rw [this]; exact hflip_mem x hxDv hDflip
    exact Finset.mem_image.mpr ⟨updateBit x i false, hyDv, hwt⟩
  have hp_sum : 1 / 2 ≤ ∑ w ∈ Finset.range (n + 1), p w := by
    have hpart : ∑ w ∈ Finset.range (n + 1),
        (Dv.filter fun x => flipBit x i ∈ D ∧ hammingWeight (updateBit x i false) = w).card =
        (Dv.filter fun x => flipBit x i ∈ D).card := by
      have h := Finset.card_eq_sum_card_fiberwise
        (f := fun x => hammingWeight (updateBit x i false))
        (s := Dv.filter fun x => flipBit x i ∈ D) (t := Finset.range (n + 1))
        (fun x _ => Finset.mem_range.mpr (Nat.lt_succ_of_le (hammingWeight_le _)))
      rw [h]
      refine Finset.sum_congr rfl fun w _ => congrArg Finset.card (Finset.ext fun x => ?_)
      simp only [Finset.mem_filter]; tauto
    have hcompl : (Dv.filter fun x => flipBit x i ∈ D).card +
        (Dv.filter fun x => flipBit x i ∉ D).card = Dv.card := by
      have hdisj : Disjoint (Dv.filter fun x => flipBit x i ∈ D)
          (Dv.filter fun x => flipBit x i ∉ D) :=
        Finset.disjoint_left.mpr fun x h1 h2 => by
          simp only [Finset.mem_filter] at h1 h2
          exact h2.2 h1.2
      rw [← Finset.card_union_of_disjoint hdisj]
      congr 1; ext x; simp only [Finset.mem_union, Finset.mem_filter]; tauto
    have hsum_eq : ∑ w ∈ Finset.range (n + 1), p w =
        1 - ((Dv.filter fun x => flipBit x i ∉ D).card : ℝ) / (Dv.card : ℝ) := by
      simp only [p, ← Finset.sum_div]; norm_cast; rw [hpart]
      have hcast : ((Dv.filter fun x => flipBit x i ∈ D).card : ℝ) +
          ((Dv.filter fun x => flipBit x i ∉ D).card : ℝ) = (Dv.card : ℝ) := by
        exact_mod_cast hcompl
      field_simp [hvpos.ne']; linarith
    have htwo : 2 * ((2 : ℝ) ^ (10 * q))⁻¹ ≤ 1 / 2 := by
      have hpow : (4 : ℝ) ≤ (2 : ℝ) ^ (10 * q) := by
        calc (4 : ℝ) = (2 : ℝ) ^ 2 := by norm_num
          _ ≤ (2 : ℝ) ^ (10 * q) := pow_le_pow_right₀ (by norm_num) (by omega)
      have hinv : ((2 : ℝ) ^ (10 * q))⁻¹ ≤ (4 : ℝ)⁻¹ := inv_anti₀ (by positivity) hpow
      linarith
    linarith
  obtain ⟨wstar, hwstar_lt, _, hgap⟩ :=
    exists_good_weight_jump Wv hWv_card p (fun _ => by positivity) hp_mem hp_sum
  have hbad : (((Dv.filter fun x => flipBit x i ∉ D).card : ℝ) / (Dv.card : ℝ)) ≤
      2 * ((2 : ℝ) ^ (10 * q))⁻¹ := by linarith
  obtain ⟨hmass_lb, hr_ub⟩ :=
    good_weight_prob_bounds D Dv (Finset.filter_subset _ _) hv i hq1 hflip_mem hbad wstar hgap
  let wfin : Fin (n + 1) := ⟨wstar, hwstar_lt⟩
  let r := (((Dvw wfin).filter fun x => x i = true).card : ℝ) / ((Dvw wfin).card : ℝ)
  have hr_nonneg : 0 ≤ r := by positivity
  have hr_le_one : r ≤ 1 := by
    dsimp [r]
    exact div_le_one_of_le₀ (by exact_mod_cast Finset.card_filter_le (Dvw wfin) _)
      (Nat.cast_nonneg _)
  have hbin_wstar : binEntropy r ≤ 1 - ((2 : ℝ) ^ (4 * q + 7))⁻¹ := by
    have hsq := binEntropy_le_one_sub_two_sq hr_nonneg hr_le_one
    have hdiff : ((2 : ℝ) ^ (2 * q + 4))⁻¹ ≤ 1 / 2 - r := by linarith
    have hpow2 : (((2 : ℝ) ^ (2 * q + 4))⁻¹) ^ 2 ≤ (1 / 2 - r) ^ 2 :=
      pow_le_pow_left₀ (by positivity) hdiff 2
    have hexp : 2 * (((2 : ℝ) ^ (2 * q + 4))⁻¹) ^ 2 = ((2 : ℝ) ^ (4 * q + 7))⁻¹ := by
      rw [inv_pow, ← pow_mul, show (2 * q + 4) * 2 = 1 + (4 * q + 7) by omega, pow_add]
      field_simp
    linarith
  have hsum_weights : (∑ w : Fin (n + 1), ((Dvw w).card : ℝ) / (Dv.card : ℝ)) = 1 := by
    have hpart : (∑ w : Fin (n + 1), (Dvw w).card) = Dv.card := by
      have h := Finset.card_eq_sum_card_fiberwise
        (f := fun x => (⟨hammingWeight x, Nat.lt_succ_of_le (hammingWeight_le x)⟩ : Fin (n + 1)))
        (s := Dv) (t := Finset.univ) (fun _ _ => Finset.mem_univ _)
      rw [h]
      refine Finset.sum_congr rfl fun w _ => congrArg Finset.card (Finset.ext fun x => ?_)
      simp [Dvw, Fin.ext_iff]
    rw [← Finset.sum_div]; norm_cast
    rw [hpart, div_self (Nat.cast_ne_zero.mpr hv.card_pos.ne')]
  have hwfin_pos : (0 : ℝ) ≤ ((Dvw wfin).card : ℝ) / (Dv.card : ℝ) := by positivity
  have hterm_le (w : Fin (n + 1)) :
      ((Dvw w).card : ℝ) / (Dv.card : ℝ) *
        binEntropy ((((Dvw w).filter fun x => x i = true).card : ℝ) / ((Dvw w).card : ℝ)) ≤
      if w = wfin then ((Dvw w).card : ℝ) / (Dv.card : ℝ) * (1 - ((2 : ℝ) ^ (4 * q + 7))⁻¹)
      else ((Dvw w).card : ℝ) / (Dv.card : ℝ) := by
    split_ifs with hw
    · subst hw; exact mul_le_mul_of_nonneg_left hbin_wstar hwfin_pos
    · refine mul_le_of_le_one_right (by positivity) (binEntropy_le_one (by positivity) ?_)
      exact div_le_one_of_le₀ (by exact_mod_cast Finset.card_filter_le (Dvw w) _)
        (Nat.cast_nonneg _)
  calc
    ∑ w : Fin (n + 1), ((Dvw w).card : ℝ) / (Dv.card : ℝ) *
        binEntropy ((((Dvw w).filter fun x => x i = true).card : ℝ) / ((Dvw w).card : ℝ))
      ≤ ∑ w : Fin (n + 1),
          (if w = wfin then ((Dvw w).card : ℝ) / (Dv.card : ℝ) * (1 - ((2 : ℝ) ^ (4 * q + 7))⁻¹)
          else ((Dvw w).card : ℝ) / (Dv.card : ℝ)) :=
        Finset.sum_le_sum fun w _ => hterm_le w
    _ = (∑ w : Fin (n + 1), ((Dvw w).card : ℝ) / (Dv.card : ℝ)) -
          ((Dvw wfin).card : ℝ) / (Dv.card : ℝ) * ((2 : ℝ) ^ (4 * q + 7))⁻¹ := by
        have hsplit1 := Finset.add_sum_erase Finset.univ
          (fun w : Fin (n + 1) =>
            if w = wfin then ((Dvw w).card : ℝ) / (Dv.card : ℝ) * (1 - ((2 : ℝ) ^ (4 * q + 7))⁻¹)
            else ((Dvw w).card : ℝ) / (Dv.card : ℝ))
          (Finset.mem_univ wfin)
        have hsplit2 := Finset.add_sum_erase Finset.univ
          (fun w : Fin (n + 1) => ((Dvw w).card : ℝ) / (Dv.card : ℝ))
          (Finset.mem_univ wfin)
        have hrest :
            ∑ w ∈ Finset.univ.erase wfin,
              (if w = wfin then
                ((Dvw w).card : ℝ) / (Dv.card : ℝ) * (1 - ((2 : ℝ) ^ (4 * q + 7))⁻¹)
              else ((Dvw w).card : ℝ) / (Dv.card : ℝ)) =
            ∑ w ∈ Finset.univ.erase wfin, ((Dvw w).card : ℝ) / (Dv.card : ℝ) :=
          Finset.sum_congr rfl fun w hw => by simp [(Finset.mem_erase.mp hw).1]
        rw [← hsplit1, ← hsplit2, hrest]
        simp only [↓reduceIte]
        ring
    _ = 1 - ((Dvw wfin).card : ℝ) / (Dv.card : ℝ) * ((2 : ℝ) ^ (4 * q + 7))⁻¹ := by
        rw [hsum_weights]
    _ ≤ 1 - ((2 : ℝ) ^ (2 * q + 2))⁻¹ * ((2 : ℝ) ^ (4 * q + 7))⁻¹ := by gcongr
    _ = 1 - ((2 : ℝ) ^ (6 * q + 9))⁻¹ := by
        rw [← mul_inv, ← pow_add, show 2 * q + 2 + (4 * q + 7) = 6 * q + 9 by omega]

/-! ### Main results: Lemma 26, Lemma 22, Corollary 23, and Corollary 27 -/

/-- **Lemma 26** (key lemma, partial-functions version): if `f` computes `hammingWeight` on a
nonempty set `D ⊆ {0, 1}^n` and `f(x) = h(g_1(x), ..., g_m(x))` where coordinate `i` is queried by
at most `q` of the `g_j`, then `H[X_i | g(X)] ≤ 1 + Pr[X^{⊕ i} ∉ D] - 2 ^ (-16 * q)` for `X ~ D`. -/
theorem lemma_26_partial_key_lemma {n m q : ℕ}
    (D : Finset (Fin n → Bool)) (hD : D.Nonempty)
    (f : (Fin n → Bool) → ℕ) (hfD : ∀ x ∈ D, f x = hammingWeight x)
    (g : Fin m → (Fin n → Bool) → Bool) (h : (Fin m → Bool) → ℕ)
    (hcomp : ∀ x, f x = h (fun j => g j x))
    (i : Fin n) (hq : queryCount g i ≤ q) :
    conditionalEntropy ((uniformOfFinset D hD).map fun x => (fun j => g j x, x i)) ≤
      1 + probFlipOut D i - ((2 : ℝ) ^ (16 * q))⁻¹ := by
  classical
  by_cases hq0 : q = 0
  · subst hq0
    have hq_zero : queryCount g i = 0 := Nat.le_zero.mp hq
    have hnotdep : ∀ j : Fin m, ¬DependsOn (g j) i := fun j hj => by
      have hpos : 0 < queryCount g i := by
        rw [queryCount_eq_card]
        exact Finset.card_pos.mpr
          ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ j, (mem_essentialVars_iff _ _).mpr hj⟩⟩
      omega
    have hflip_out : ∀ x ∈ D, flipBit x i ∉ D := fun x hx hflip => by
      have hg : (fun j => g j (flipBit x i)) = fun j => g j x :=
        funext fun j => apply_flipBit_of_not_dependsOn (hnotdep j) x
      have hf : f (flipBit x i) = f x := by rw [hcomp, hg, ← hcomp]
      rw [hfD (flipBit x i) hflip, hfD x hx] at hf
      exact hammingWeight_flipBit_ne x i hf
    have hprob1 : probFlipOut D i = 1 := by
      rw [probFlipOut_eq, Finset.filter_true_of_mem hflip_out,
        div_self (Nat.cast_ne_zero.mpr hD.card_pos.ne')]
    have hle := conditionalEntropy_bool_le_one
      ((uniformOfFinset D hD).map fun x => (fun j => g j x, x i))
    rw [hprob1]; norm_num; exact hle
  · have hq1 : 1 ≤ q := Nat.pos_of_ne_zero hq0
    by_cases hprob_gt : ((2 : ℝ) ^ (10 * q))⁻¹ < probFlipOut D i
    · have hinv : ((2 : ℝ) ^ (16 * q))⁻¹ ≤ ((2 : ℝ) ^ (10 * q))⁻¹ :=
        inv_anti₀ (by positivity) (pow_le_pow_right₀ (by norm_num) (by omega))
      have hle := conditionalEntropy_bool_le_one
        ((uniformOfFinset D hD).map fun x => (fun j => g j x, x i))
      linarith
    · have hprob : probFlipOut D i ≤ ((2 : ℝ) ^ (10 * q))⁻¹ := not_lt.mp hprob_gt
      let Ji := Finset.univ.filter fun j : Fin m => DependsOn (g j) i
      let Jc := Finset.univ \ Ji
      have hJc : ∀ j ∈ Jc, ¬DependsOn (g j) i := fun j hj => by
        simpa [Ji, Jc] using hj
      have hJc_compl : (Finset.univ \ Jc).card ≤ q := by
        have hsub : Finset.univ \ Jc ⊆ Ji := fun j hj => by
          simp only [Jc, Finset.mem_sdiff, Finset.mem_univ, true_and, not_not] at hj
          exact hj
        have hJi_eq : Ji.card = queryCount g i := by
          rw [queryCount_eq_card]
          exact congrArg Finset.card (Finset.ext fun j => by simp [Ji, mem_essentialVars_iff])
        exact (Finset.card_le_card hsub).trans (hJi_eq ▸ hq)
      let obs : (Fin n → Bool) → (↥Jc → Bool) × Fin (n + 1) :=
        fun x => (fun j => g j.1 x, ⟨hammingWeight x, Nat.lt_succ_of_le (hammingWeight_le x)⟩)
      let obsOfG : (Fin m → Bool) → (↥Jc → Bool) × Fin (n + 1) :=
        fun y => (fun j => y j.1, ⟨min (h y) n, Nat.lt_succ_of_le (min_le_right _ _)⟩)
      let pD := uniformOfFinset D hD
      have hdp :
          conditionalEntropy (pD.map fun x => (fun j => g j x, x i)) ≤
            conditionalEntropy (pD.map fun x => (obs x, x i)) := by
        have h1 := conditionalEntropy_le_of_comp
          (pD.map fun x => (fun j => g j x, x i)) obsOfG
        rw [PMF.map_comp] at h1
        have hcongr :
            pD.map ((fun pair : (Fin m → Bool) × Bool => (obsOfG pair.1, pair.2)) ∘
              fun x => (fun j => g j x, x i)) =
            pD.map fun x => (obs x, x i) := by
          refine map_congr_on_support pD _ _ fun x hx => ?_
          have hxD : x ∈ D := by
            rw [PMF.mem_support_iff, uniformOfFinset_apply] at hx
            by_contra hnx; simp [hnx] at hx
          have hw : h (fun j => g j x) = hammingWeight x := by rw [← hcomp x, hfD x hxD]
          simp only [Function.comp_def, obsOfG, obs, hw, min_eq_left (hammingWeight_le x)]
        rwa [hcongr] at h1
      let Dv : (↥Jc → Bool) → Finset (Fin n → Bool) :=
        fun v => D.filter fun x => ∀ j : ↥Jc, g j.1 x = v j
      let Dvw : (↥Jc → Bool) → Fin (n + 1) → Finset (Fin n → Bool) :=
        fun v w => (Dv v).filter fun x => hammingWeight x = w.1
      let isGood : (↥Jc → Bool) → Prop := fun v =>
        (Dv v).Nonempty ∧
          (((Dv v).filter fun x => flipBit x i ∉ D).card : ℝ) / ((Dv v).card : ℝ) ≤
            2 * probFlipOut D i
      have hpart := card_filter_eq_sum_fiber D g Jc
      have hsum_one : (∑ v : ↥Jc → Bool, ((Dv v).card : ℝ) / (D.card : ℝ)) = 1 := by
        rw [← Finset.sum_div]; norm_cast
        rw [hpart, div_self (Nat.cast_ne_zero.mpr hD.card_pos.ne')]
      have hmarkov := markov_good_fibers D hD g i Jc
      have hfiber_bound (v : ↥Jc → Bool) :
          ((Dv v).card : ℝ) / (D.card : ℝ) *
            ∑ w : Fin (n + 1), ((Dvw v w).card : ℝ) / ((Dv v).card : ℝ) *
              binEntropy ((((Dvw v w).filter fun x => x i = true).card : ℝ) /
                ((Dvw v w).card : ℝ)) ≤
            ((Dv v).card : ℝ) / (D.card : ℝ) *
              (if isGood v then 1 - ((2 : ℝ) ^ (6 * q + 9))⁻¹ else 1) := by
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        split_ifs with hg
        · exact good_fiber_entropy_bound D f hfD g h hcomp i hq1 Jc hJc hJc_compl hprob v hg.1 hg.2
        · by_cases hv : (Dv v).Nonempty
          · have hsum_w : (∑ w : Fin (n + 1), ((Dvw v w).card : ℝ) / ((Dv v).card : ℝ)) = 1 := by
              have hpart_w : (∑ w : Fin (n + 1), (Dvw v w).card) = (Dv v).card := by
                have hw := Finset.card_eq_sum_card_fiberwise
                  (f := fun x => (⟨hammingWeight x, Nat.lt_succ_of_le (hammingWeight_le x)⟩ :
                    Fin (n + 1)))
                  (s := Dv v) (t := Finset.univ) (fun _ _ => Finset.mem_univ _)
                rw [hw]
                refine Finset.sum_congr rfl fun w _ => congrArg Finset.card (Finset.ext fun x => ?_)
                simp [Dvw, Fin.ext_iff]
              rw [← Finset.sum_div]; norm_cast
              rw [hpart_w, div_self (Nat.cast_ne_zero.mpr hv.card_pos.ne')]
            calc
              ∑ w : Fin (n + 1), ((Dvw v w).card : ℝ) / ((Dv v).card : ℝ) *
                  binEntropy ((((Dvw v w).filter fun x => x i = true).card : ℝ) /
                    ((Dvw v w).card : ℝ))
                ≤ ∑ w : Fin (n + 1), ((Dvw v w).card : ℝ) / ((Dv v).card : ℝ) :=
                  Finset.sum_le_sum fun w _ => mul_le_of_le_one_right (by positivity)
                    (binEntropy_le_one (by positivity) (by
                      by_cases hc0 : (Dvw v w).card = 0
                      · simp [hc0]
                      · rw [div_le_one (Nat.cast_pos.mpr (Nat.pos_of_ne_zero hc0))]
                        exact_mod_cast Finset.card_filter_le (Dvw v w) _))
              _ = 1 := hsum_w
          · rw [Finset.not_nonempty_iff_eq_empty] at hv; simp [hv]
      have hdecomp := conditionalEntropy_obs_eq_sum D hD g i Jc
      have havg :
          conditionalEntropy (pD.map fun x => (obs x, x i)) ≤
            1 - (∑ v : ↥Jc → Bool with isGood v, ((Dv v).card : ℝ) / (D.card : ℝ)) *
              ((2 : ℝ) ^ (6 * q + 9))⁻¹ := by
        rw [hdecomp]
        calc
          ∑ v : ↥Jc → Bool, ((Dv v).card : ℝ) / (D.card : ℝ) *
              ∑ w : Fin (n + 1), ((Dvw v w).card : ℝ) / ((Dv v).card : ℝ) *
                binEntropy ((((Dvw v w).filter fun x => x i = true).card : ℝ) /
                  ((Dvw v w).card : ℝ))
            ≤ ∑ v : ↥Jc → Bool, ((Dv v).card : ℝ) / (D.card : ℝ) *
                (if isGood v then 1 - ((2 : ℝ) ^ (6 * q + 9))⁻¹ else 1) :=
              Finset.sum_le_sum fun v _ => hfiber_bound v
          _ = 1 - (∑ v : ↥Jc → Bool with isGood v, ((Dv v).card : ℝ) / (D.card : ℝ)) *
                ((2 : ℝ) ^ (6 * q + 9))⁻¹ := by
              rw [← Finset.sum_filter_add_sum_filter_not Finset.univ isGood]
              have h1 :
                  ∑ v ∈ Finset.univ.filter isGood, ((Dv v).card : ℝ) / (D.card : ℝ) *
                    (if isGood v then 1 - ((2 : ℝ) ^ (6 * q + 9))⁻¹ else 1) =
                  (∑ v ∈ Finset.univ.filter isGood, ((Dv v).card : ℝ) / (D.card : ℝ)) *
                    (1 - ((2 : ℝ) ^ (6 * q + 9))⁻¹) := by
                rw [Finset.sum_mul]
                exact Finset.sum_congr rfl fun v hv => by
                  simp only [(Finset.mem_filter.mp hv).2, ↓reduceIte]
              have h2 :
                  ∑ v ∈ Finset.univ.filter (fun v => ¬isGood v), ((Dv v).card : ℝ) / (D.card : ℝ) *
                    (if isGood v then 1 - ((2 : ℝ) ^ (6 * q + 9))⁻¹ else 1) =
                  ∑ v ∈ Finset.univ.filter (fun v => ¬isGood v),
                    ((Dv v).card : ℝ) / (D.card : ℝ) :=
                Finset.sum_congr rfl fun v hv => by
                  simp only [(Finset.mem_filter.mp hv).2, ↓reduceIte, mul_one]
              rw [h1, h2]
              have hsplit := Finset.sum_filter_add_sum_filter_not Finset.univ isGood
                (fun v => ((Dv v).card : ℝ) / (D.card : ℝ))
              rw [hsum_one] at hsplit; linarith
      have hhalf :
          1 - (∑ v : ↥Jc → Bool with isGood v, ((Dv v).card : ℝ) / (D.card : ℝ)) *
              ((2 : ℝ) ^ (6 * q + 9))⁻¹ ≤
            1 - ((2 : ℝ) ^ (6 * q + 10))⁻¹ := by
        have hpow : (2 : ℝ) ^ (6 * q + 10) = 2 * (2 : ℝ) ^ (6 * q + 9) := by
          rw [show 6 * q + 10 = 1 + (6 * q + 9) by omega, pow_add]; norm_num
        have h0 : (0 : ℝ) ≤ ((2 : ℝ) ^ (6 * q + 9))⁻¹ := by positivity
        have hmarkov' :
            1 / 2 ≤ ∑ v : ↥Jc → Bool with isGood v, ((Dv v).card : ℝ) / (D.card : ℝ) := by
          convert hmarkov
        have hmul : ((2 : ℝ) ^ (6 * q + 10))⁻¹ ≤
            (∑ v : ↥Jc → Bool with isGood v, ((Dv v).card : ℝ) / (D.card : ℝ)) *
              ((2 : ℝ) ^ (6 * q + 9))⁻¹ := by
          have hmul_raw := mul_le_mul_of_nonneg_right hmarkov' h0
          have hpow_inv :
              ((2 : ℝ) ^ (6 * q + 10))⁻¹ = (1 / 2 : ℝ) * ((2 : ℝ) ^ (6 * q + 9))⁻¹ := by
            rw [hpow, mul_inv, one_div]
          rwa [← hpow_inv] at hmul_raw
        linarith
      have h16 : ((2 : ℝ) ^ (16 * q))⁻¹ ≤ ((2 : ℝ) ^ (6 * q + 10))⁻¹ :=
        inv_anti₀ (by positivity) (pow_le_pow_right₀ (by norm_num) (by omega))
      linarith [probFlipOut_nonneg D i]

/-- **Lemma 22** (total-function key lemma): if `hammingWeight x = h (g_1(x), ..., g_m(x))` and
coordinate `i` is queried by at most `q` of the `g_j`, then
`I[X_i : g(X)] ≥ 2 ^ (-16 * q)` for uniform `X ~ {0, 1}^n`. -/
theorem lemma_22_total_key_lemma {n m q : ℕ}
    (g : Fin m → (Fin n → Bool) → Bool) (h : (Fin m → Bool) → ℕ)
    (hcomp : ∀ x : Fin n → Bool, hammingWeight x = h (fun j => g j x))
    (i : Fin n) (hq : queryCount g i ≤ q) :
    ((2 : ℝ) ^ (16 * q))⁻¹ ≤
      mutualInfo ((uniformOfFintype (Fin n → Bool)).map fun x => (x i, fun j => g j x)) := by
  rw [mutualInfo_uniform_coord_eq_one_sub, uniformOfFintype_eq_uniformOfFinset]
  have h26 := lemma_26_partial_key_lemma (Finset.univ : Finset (Fin n → Bool))
    Finset.univ_nonempty hammingWeight (fun _ _ => rfl) g h hcomp i hq
  rw [probFlipOut_univ] at h26
  linarith

/-- **Corollary 23**: if `hammingWeight x = h (g_1(x), ..., g_m(x))` and every coordinate is
queried by at most `q` of the `g_j`, then `m ≥ n · 2 ^ (-16 * q)`. -/
theorem corollary_23_hammingWeight_bounded_queryCount {n m q : ℕ}
    (g : Fin m → (Fin n → Bool) → Bool) (h : (Fin m → Bool) → ℕ)
    (hcomp : ∀ x : Fin n → Bool, hammingWeight x = h (fun j => g j x))
    (hq : ∀ i : Fin n, queryCount g i ≤ q) :
    (n : ℝ) * ((2 : ℝ) ^ (16 * q))⁻¹ ≤ (m : ℝ) := by
  let pU := uniformOfFintype (Fin n → Bool)
  have hub := mutualInfo_map_bits_le pU (fun x j => g j x)
  have hlb := mutualInfo_map_ge_entropy_sub_sum pU (fun x j => g j x)
  have hent : entropy pU = (n : ℝ) := by
    rw [entropy_uniform, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin, Nat.cast_pow,
      Nat.cast_ofNat, Real.logb_pow, Real.logb_self_eq_one (by norm_num : (1 : ℝ) < 2), mul_one]
  have hcond (i : Fin n) :
      conditionalEntropy (pU.map fun x => (fun j => g j x, x i)) ≤ 1 - ((2 : ℝ) ^ (16 * q))⁻¹ := by
    have h22 := lemma_22_total_key_lemma g h hcomp i (hq i)
    rw [mutualInfo_uniform_coord_eq_one_sub] at h22
    linarith
  have hsum : ∑ i : Fin n, conditionalEntropy (pU.map fun x => (fun j => g j x, x i)) ≤
      (n : ℝ) - (n : ℝ) * ((2 : ℝ) ^ (16 * q))⁻¹ := by
    calc
      ∑ i : Fin n, conditionalEntropy (pU.map fun x => (fun j => g j x, x i))
        ≤ ∑ _i : Fin n, (1 - ((2 : ℝ) ^ (16 * q))⁻¹) := Finset.sum_le_sum fun i _ => hcond i
      _ = (n : ℝ) * (1 - ((2 : ℝ) ^ (16 * q))⁻¹) := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      _ = (n : ℝ) - (n : ℝ) * ((2 : ℝ) ^ (16 * q))⁻¹ := by ring
  linarith

/-- **Corollary 27** (explicit constant `C = 17`): if `f` computes `hammingWeight` on `D`,
every coordinate is queried at most `q ≥ 1` times, and `Pr_{X ~ D}[X^{⊕ i} ∉ D] ≤ 2 ^ (-17 * q)`
for all `i`, then `m + (n - log₂ |D|) ≥ n · 2 ^ (-17 * q)`. -/
theorem corollary_27_partial_bounded_queryCount {n m q : ℕ}
    (D : Finset (Fin n → Bool)) (hD : D.Nonempty)
    (f : (Fin n → Bool) → ℕ) (hfD : ∀ x ∈ D, f x = hammingWeight x)
    (g : Fin m → (Fin n → Bool) → Bool) (h : (Fin m → Bool) → ℕ)
    (hcomp : ∀ x, f x = h (fun j => g j x))
    (hqpos : 1 ≤ q) (hq : ∀ i : Fin n, queryCount g i ≤ q)
    (hbdry : ∀ i : Fin n, probFlipOut D i ≤ ((2 : ℝ) ^ (17 * q))⁻¹) :
    (n : ℝ) * ((2 : ℝ) ^ (17 * q))⁻¹ ≤ (m : ℝ) + ((n : ℝ) - Real.logb 2 (D.card : ℝ)) := by
  let pD := uniformOfFinset D hD
  have hub := mutualInfo_map_bits_le pD (fun x j => g j x)
  have hlb := mutualInfo_map_ge_entropy_sub_sum pD (fun x j => g j x)
  have hent : entropy pD = Real.logb 2 (D.card : ℝ) := entropy_uniformOfFinset D hD
  have hpow_diff : 2 * ((2 : ℝ) ^ (17 * q))⁻¹ ≤ ((2 : ℝ) ^ (16 * q))⁻¹ := by
    have hpow : 2 * (2 : ℝ) ^ (16 * q) ≤ (2 : ℝ) ^ (17 * q) := by
      have h2q : (2 : ℝ) ≤ (2 : ℝ) ^ q := by
        calc (2 : ℝ) = (2 : ℝ) ^ 1 := by norm_num
          _ ≤ (2 : ℝ) ^ q := pow_le_pow_right₀ (by norm_num) hqpos
      calc 2 * (2 : ℝ) ^ (16 * q) ≤ (2 : ℝ) ^ q * (2 : ℝ) ^ (16 * q) := by gcongr
        _ = (2 : ℝ) ^ (17 * q) := by rw [← pow_add]; congr 1; omega
    have hinv : ((2 : ℝ) ^ (17 * q))⁻¹ ≤ (2 * (2 : ℝ) ^ (16 * q))⁻¹ :=
      inv_anti₀ (by positivity) hpow
    rw [mul_inv] at hinv
    linarith
  have hcond (i : Fin n) :
      conditionalEntropy (pD.map fun x => (fun j => g j x, x i)) ≤ 1 - ((2 : ℝ) ^ (17 * q))⁻¹ := by
    have h26 := lemma_26_partial_key_lemma D hD f hfD g h hcomp i (hq i)
    linarith [hbdry i]
  have hsum : ∑ i : Fin n, conditionalEntropy (pD.map fun x => (fun j => g j x, x i)) ≤
      (n : ℝ) - (n : ℝ) * ((2 : ℝ) ^ (17 * q))⁻¹ := by
    calc
      ∑ i : Fin n, conditionalEntropy (pD.map fun x => (fun j => g j x, x i))
        ≤ ∑ _i : Fin n, (1 - ((2 : ℝ) ^ (17 * q))⁻¹) := Finset.sum_le_sum fun i _ => hcond i
      _ = (n : ℝ) * (1 - ((2 : ℝ) ^ (17 * q))⁻¹) := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      _ = (n : ℝ) - (n : ℝ) * ((2 : ℝ) ^ (17 * q))⁻¹ := by ring
  linarith

/-- **Corollary 27** (existential constant form): there exists an integer constant `C > 0`
satisfying the partial-function query-count lower bound. -/
theorem corollary_27_exists_const :
    ∃ C : ℕ, 0 < C ∧ ∀ {n m q : ℕ}
      (D : Finset (Fin n → Bool)), D.Nonempty →
      ∀ (f : (Fin n → Bool) → ℕ), (∀ x ∈ D, f x = hammingWeight x) →
      ∀ (g : Fin m → (Fin n → Bool) → Bool) (h : (Fin m → Bool) → ℕ),
      (∀ x, f x = h (fun j => g j x)) →
      1 ≤ q → (∀ i : Fin n, queryCount g i ≤ q) →
      (∀ i : Fin n, probFlipOut D i ≤ ((2 : ℝ) ^ (C * q))⁻¹) →
      (n : ℝ) * ((2 : ℝ) ^ (C * q))⁻¹ ≤ (m : ℝ) + ((n : ℝ) - Real.logb 2 (D.card : ℝ)) :=
  ⟨17, by norm_num, fun D hD f hfD g h hcomp hqpos hq hbdry =>
    corollary_27_partial_bounded_queryCount D hD f hfD g h hcomp hqpos hq hbdry⟩

end Papers.lipics_ccc_2022_19
