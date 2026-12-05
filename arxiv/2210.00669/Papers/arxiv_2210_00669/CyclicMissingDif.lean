module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ruben Ascoli, Justin Cheigh, Guilherme Zeus
   Dantas e Moura, Ryan Jeong, Andrew Keisling, Astrid Lilly, Steven J. Miller, Prakod
   Ngamlamai, Matthew Phang, "Sum and Difference Sets in Generalized Dihedral Groups",
   arXiv:2210.00669, https://arxiv.org/abs/2210.00669. Original paper copyright (c) 2022 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2210_00669.Defs
public import Papers.arxiv_2210_00669.ExpectationReduction

import Mathlib.Tactic.Ring

/-!
# Cyclic Missing-Difference Formula (`lem:cyclic_missing_dif`)

Formalization of the cyclic non-adjacency counter `g(q, t)` and Lemma `lem:cyclic_missing_dif`
(Section 4 of `arXiv:2210.00669`) on canonical `Mathlib` and `TauCeti` carriers under standard Lean
axioms.

## Main declarations

* `cyclicNonAdjCount`: the paper's `g(q, t)`, with `cyclicNonAdjCount_def`,
  `cyclicNonAdjCount_zero`, `cyclicNonAdjCount_of_pos`, `dvd_mul_choose_cyclicNonAdjCount`,
  `cyclicNonAdjCount_eq_add`, and `cyclicNonAdjCount_cast_real`.
* `card_powersetCard_one_not_mem_sub_self`: exact count of `t`-element subsets of `ZMod q`
  (`q ≥ 2`) avoiding `1 ∈ S - S`.
* `card_powersetCard_not_mem_sub_self_zmod`: coset-partition count for arbitrary nonzero
  `i : ZMod n`.
* `prob_not_mem_sub_self_cyclic` (`lem:cyclic_missing_dif`) and its prime specialization
  `prob_not_mem_sub_self_cyclic_prime`.
-/

public section

namespace Papers.arxiv_2210_00669

open MeasureTheory ProbabilityTheory
open scoped Finset Pointwise

/-! ### 1. Cyclic Non-Adjacency Count `g(q, t)` -/

section CyclicNonAdj

/-- Number of `t`-element subsets of a `q`-cycle avoiding adjacent elements
(`1 ∉ S - S`), denoted `g(q, t)` in the paper. -/
def cyclicNonAdjCount (q t : ℕ) : ℕ :=
  if t = 0 then 1 else q * (q - 1 - t).choose (t - 1) / t

/-- Definitional unfolding of `cyclicNonAdjCount`. -/
theorem cyclicNonAdjCount_def (q t : ℕ) :
    cyclicNonAdjCount q t = if t = 0 then 1 else q * (q - 1 - t).choose (t - 1) / t := by
  rfl

/-- Evaluation of `cyclicNonAdjCount` at `t = 0`. -/
@[simp, grind =]
theorem cyclicNonAdjCount_zero (q : ℕ) : cyclicNonAdjCount q 0 = 1 := by
  rw [cyclicNonAdjCount_def]
  simp

/-- Evaluation of `cyclicNonAdjCount` for positive `t`. -/
theorem cyclicNonAdjCount_of_pos (q : ℕ) {t : ℕ} (ht : 0 < t) :
    cyclicNonAdjCount q t = q * (q - 1 - t).choose (t - 1) / t := by
  rw [cyclicNonAdjCount_def, ite_eq_right_iff.mpr fun h ↦ absurd h ht.ne']

private lemma mul_cyclicNonAdj_identity {q t : ℕ} (hq : 2 ≤ q) (ht : 1 ≤ t) :
    t * ((q - t).choose t + (q - 1 - t).choose (t - 1)) = q * (q - 1 - t).choose (t - 1) := by
  by_cases hqt : 1 + t ≤ q
  · rcases Nat.exists_eq_add_of_le' ht with ⟨r, rfl⟩
    have hqt' : q - (r + 1) = (q - 1 - (r + 1)) + 1 := by omega
    have hmul : (r + 1) * (q - (r + 1)).choose (r + 1) =
        (q - (r + 1)) * (q - 1 - (r + 1)).choose r := by
      rw [hqt', mul_comm (r + 1), ← Nat.add_one_mul_choose_eq (q - 1 - (r + 1)) r, mul_comm]
    calc (r + 1) * ((q - (r + 1)).choose (r + 1) + (q - 1 - (r + 1)).choose r)
        = (r + 1) * (q - (r + 1)).choose (r + 1) + (r + 1) * (q - 1 - (r + 1)).choose r := by
          ring
      _ = (q - (r + 1)) * (q - 1 - (r + 1)).choose r +
            (r + 1) * (q - 1 - (r + 1)).choose r := by rw [hmul]
      _ = (q - (r + 1) + (r + 1)) * (q - 1 - (r + 1)).choose r := by ring
      _ = q * (q - 1 - (r + 1)).choose r := by rw [show q - (r + 1) + (r + 1) = q by omega]
  · have hq_lt : q - t < t := by omega
    have hr_lt : q - 1 - t < t - 1 := by omega
    rw [Nat.choose_eq_zero_of_lt hq_lt, Nat.choose_eq_zero_of_lt hr_lt]
    simp

/-- Divisibility `t ∣ q * (q - 1 - t).choose (t - 1)` for `q ≥ 2` and `t ≥ 1`. -/
theorem dvd_mul_choose_cyclicNonAdjCount {q t : ℕ} (hq : 2 ≤ q) (ht : 1 ≤ t) :
    t ∣ q * (q - 1 - t).choose (t - 1) :=
  ⟨(q - t).choose t + (q - 1 - t).choose (t - 1), (mul_cyclicNonAdj_identity hq ht).symm⟩

/-- For `q ≥ 2` and `t ≥ 1`, `cyclicNonAdjCount q t` equals the sum of two binomial
coefficients `(q - t).choose t + (q - 1 - t).choose (t - 1)`. -/
theorem cyclicNonAdjCount_eq_add {q t : ℕ} (hq : 2 ≤ q) (ht : 1 ≤ t) :
    cyclicNonAdjCount q t = (q - t).choose t + (q - 1 - t).choose (t - 1) := by
  rw [cyclicNonAdjCount_of_pos q ht, ← mul_cyclicNonAdj_identity hq ht,
    Nat.mul_div_cancel_left _ ht]

/-- Exact real-number formula for `cyclicNonAdjCount q t` when `q ≥ 2` and `t ≥ 1`. -/
theorem cyclicNonAdjCount_cast_real {q t : ℕ} (hq : 2 ≤ q) (ht : 1 ≤ t) :
    (cyclicNonAdjCount q t : ℝ) = (q : ℝ) * ((q - 1 - t).choose (t - 1) : ℝ) / (t : ℝ) := by
  have hdvd := dvd_mul_choose_cyclicNonAdjCount hq ht
  have ht0 : (t : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  rw [cyclicNonAdjCount_of_pos q ht, Nat.cast_div hdvd ht0]
  push_cast
  rfl

end CyclicNonAdj

/-! ### 2. Cyclic Missing Difference (`lem:cyclic_missing_dif`) -/

section CyclicMissingDif

private def linearNonAdj (m k : ℕ) : Finset (Finset ℕ) :=
  (Finset.range m).powersetCard k |>.filter fun S ↦ ∀ a ∈ S, a + 1 ∉ S

private lemma card_linearNonAdj (m k : ℕ) :
    #(linearNonAdj m k) = (m + 1 - k).choose k := by
  induction m using Nat.strong_induction_on generalizing k with
  | ind m ih =>
    by_cases hk0 : k = 0
    · subst hk0
      have hset : linearNonAdj m 0 = {∅} := by
        ext S
        simp only [linearNonAdj, Finset.mem_filter, Finset.mem_powersetCard, Finset.card_eq_zero,
          Finset.mem_singleton]
        exact ⟨fun h ↦ h.1.2, fun h ↦ ⟨⟨h ▸ Finset.empty_subset _, h⟩,
          fun a ha ↦ by simp [h] at ha⟩⟩
      rw [hset, Finset.card_singleton, Nat.sub_zero, Nat.choose_zero_right]
    · obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk0
      match m with
      | 0 =>
          have hset : linearNonAdj 0 (k + 1) = ∅ := by
            ext S
            simp only [linearNonAdj, Finset.mem_filter, Finset.mem_powersetCard,
              Finset.range_zero, Finset.subset_empty, Finset.notMem_empty, iff_false, not_and]
            rintro ⟨rfl, hcard⟩ _
            simp at hcard
          rw [hset, Finset.card_empty, Nat.zero_add, Nat.choose_eq_zero_of_lt (by omega)]
      | 1 =>
          by_cases hk0' : k = 0
          · subst hk0'
            have hset : linearNonAdj 1 1 = {{0}} := by
              ext S
              simp only [linearNonAdj, Finset.mem_filter, Finset.mem_powersetCard,
                Finset.range_one, Finset.mem_singleton]
              constructor
              · rintro ⟨⟨hsub, hcard⟩, _⟩
                obtain ⟨a, rfl⟩ := Finset.card_eq_one.mp hcard
                have ha : a ∈ ({0} : Finset ℕ) := hsub (Finset.mem_singleton_self a)
                rw [Finset.mem_singleton] at ha
                rw [ha]
              · rintro rfl
                exact ⟨⟨Finset.Subset.rfl, Finset.card_singleton 0⟩, by simp⟩
            rw [hset, Finset.card_singleton]
            decide
          · have hset : linearNonAdj 1 (k + 1) = ∅ := by
              ext S
              simp only [linearNonAdj, Finset.mem_filter, Finset.mem_powersetCard,
                Finset.notMem_empty, iff_false, not_and]
              intro ⟨hsub, hcard⟩ _
              have hle := Finset.card_le_card hsub
              rw [Finset.card_range, hcard] at hle
              omega
            rw [hset, Finset.card_empty, Nat.choose_eq_zero_of_lt (by omega)]
      | m' + 2 =>
          have hsplit := Finset.card_filter_add_card_filter_not
            (fun S : Finset ℕ ↦ m' + 1 ∈ S) (s := linearNonAdj (m' + 2) (k + 1))
          have hno :
              #((linearNonAdj (m' + 2) (k + 1)).filter fun S ↦ m' + 1 ∉ S) =
                #(linearNonAdj (m' + 1) (k + 1)) := by
            congr 1
            ext S
            simp only [linearNonAdj, Finset.mem_filter, Finset.mem_powersetCard,
              Finset.subset_iff, Finset.mem_range]
            constructor
            · rintro ⟨⟨⟨hsub, hcard⟩, hadj⟩, hm⟩
              refine ⟨⟨fun a ha ↦ ?_, hcard⟩, hadj⟩
              have hlt := hsub ha
              have hne : a ≠ m' + 1 := fun heq ↦ hm (heq ▸ ha)
              omega
            · rintro ⟨⟨hsub, hcard⟩, hadj⟩
              refine ⟨⟨⟨fun a ha ↦ Nat.lt_succ_of_lt (hsub ha), hcard⟩, hadj⟩, fun hm ↦ ?_⟩
              have := hsub hm
              omega
          have hyes :
              #((linearNonAdj (m' + 2) (k + 1)).filter fun S ↦ m' + 1 ∈ S) =
                #(linearNonAdj m' k) := by
            refine Finset.card_bij (fun S _ ↦ S.erase (m' + 1)) ?_ ?_ ?_
            · intro S hS
              simp only [linearNonAdj, Finset.mem_filter, Finset.mem_powersetCard,
                Finset.subset_iff, Finset.mem_range] at hS ⊢
              rcases hS with ⟨⟨⟨hsub, hcard⟩, hadj⟩, hm⟩
              refine ⟨⟨fun a ha ↦ ?_, Finset.card_erase_of_mem hm |>.trans (by omega)⟩, ?_⟩
              · obtain ⟨hne, haS⟩ := Finset.mem_erase.mp ha
                have hlt := hsub haS
                have hne' : a ≠ m' := fun heq ↦ hadj a haS (by simpa [heq] using hm)
                omega
              · intro a ha ha1
                exact hadj a (Finset.mem_of_mem_erase ha) (Finset.mem_of_mem_erase ha1)
            · intro S₁ h₁ S₂ h₂ heq
              rw [Finset.mem_filter] at h₁ h₂
              rw [← Finset.insert_erase h₁.2, ← Finset.insert_erase h₂.2, heq]
            · intro T hT
              simp only [linearNonAdj, Finset.mem_filter, Finset.mem_powersetCard,
                Finset.subset_iff, Finset.mem_range] at hT
              rcases hT with ⟨⟨hsub, hcard⟩, hadj⟩
              have hmT : m' + 1 ∉ T := fun hm ↦ by have := hsub hm; omega
              refine ⟨insert (m' + 1) T, ?_, Finset.erase_insert hmT⟩
              simp only [linearNonAdj, Finset.mem_filter, Finset.mem_powersetCard,
                Finset.subset_iff, Finset.mem_range, Finset.mem_insert]
              refine ⟨⟨⟨?_, ?_⟩, ?_⟩, Or.inl trivial⟩
              · rintro a (rfl | ha)
                · omega
                · exact Nat.lt_trans (hsub ha) (by omega)
              · rw [Finset.card_insert_of_notMem hmT, hcard]
              · rintro a (rfl | ha) (h1 | h2)
                · omega
                · have := hsub h2; omega
                · have := hsub ha; omega
                · exact hadj a ha h2
          rw [← hsplit, hyes, hno, ih m' (by omega) k, ih (m' + 1) (by omega) (k + 1)]
          have hchoose :
              (m' + 1 - k).choose k + (m' + 1 - k).choose (k + 1) =
                ((m' + 1 - k) + 1).choose (k + 1) := by
            rw [Nat.choose_succ_succ']
          rw [show (m' + 1 + 1 - (k + 1)) = m' + 1 - k by omega, hchoose]
          by_cases hkm : k ≤ m' + 1
          · rw [show m' + 2 + 1 - (k + 1) = (m' + 1 - k) + 1 by omega]
          · have hk1 : m' + 1 - k = 0 := Nat.sub_eq_zero_of_le (by omega)
            have hk2 : m' + 2 + 1 - (k + 1) = 0 := Nat.sub_eq_zero_of_le (by omega)
            rw [hk1, hk2, Nat.choose_eq_zero_of_lt (by omega), Nat.choose_eq_zero_of_lt (by omega)]

private lemma elem_not_mem_sub_self_iff {α : Type*} [AddCommGroup α] [DecidableEq α]
    (i : α) (S : Finset α) :
    i ∉ S - S ↔ ∀ x ∈ S, x + i ∉ S := by
  simp only [Finset.mem_sub, not_exists, not_and]
  constructor
  · intro h x hx hxi
    exact h (x + i) hxi x hx (by abel)
  · intro h a ha b hb hab
    have ha_eq : a = b + i := by
      calc a = a - b + b := (sub_add_cancel a b).symm
        _ = i + b := by rw [hab]
        _ = b + i := add_comm i b
    exact h b hb (ha_eq ▸ ha)

/-- The number of `t`-element subsets `S ⊆ ZMod q` (`q ≥ 2`) with `1 ∉ S - S` equals
`cyclicNonAdjCount q t`. -/
theorem card_powersetCard_one_not_mem_sub_self (q t : ℕ) [NeZero q] (hq : 2 ≤ q) :
    #((Finset.univ : Finset (ZMod q)).powersetCard t |>.filter fun S ↦ (1 : ZMod q) ∉ S - S) =
      cyclicNonAdjCount q t := by
  by_cases ht0 : t = 0
  · subst ht0
    have hset :
        ((Finset.univ : Finset (ZMod q)).powersetCard 0 |>.filter
            fun S ↦ (1 : ZMod q) ∉ S - S) = {∅} := by
      ext S
      simp only [Finset.mem_filter, Finset.mem_powersetCard, Finset.card_eq_zero,
        Finset.mem_singleton]
      exact ⟨fun h ↦ h.1.2, fun h ↦ ⟨⟨Finset.subset_univ _, h⟩, by simp [h]⟩⟩
    rw [hset, Finset.card_singleton, cyclicNonAdjCount_zero]
  · have ht : 1 ≤ t := Nat.one_le_iff_ne_zero.mpr ht0
    have h1v : (1 : ZMod q).val = 1 := by
      rw [← Nat.cast_one, ZMod.val_natCast_of_lt (by omega)]
    rw [cyclicNonAdjCount_eq_add hq ht]
    let good := (Finset.univ : Finset (ZMod q)).powersetCard t |>.filter
      fun S ↦ (1 : ZMod q) ∉ S - S
    have hsplit := Finset.card_filter_add_card_filter_not
      (fun S : Finset (ZMod q) ↦ (0 : ZMod q) ∉ S) (s := good)
    have hno0 : #(good.filter fun S ↦ (0 : ZMod q) ∉ S) = (q - t).choose t := by
      rw [← show #(linearNonAdj (q - 1) t) = (q - t).choose t by
        rw [card_linearNonAdj]; congr 1; omega]
      refine Finset.card_bij (fun S _ ↦ S.image fun x : ZMod q ↦ x.val - 1) ?_ ?_ ?_
      · intro S hS
        simp only [good, Finset.mem_filter, Finset.mem_powersetCard,
          elem_not_mem_sub_self_iff] at hS
        rcases hS with ⟨⟨⟨_, hcard⟩, hadj⟩, h0⟩
        have hnz : ∀ x ∈ S, x ≠ 0 := fun x hx hxe ↦ h0 (hxe ▸ hx)
        have hx_pos : ∀ x ∈ S, 1 ≤ x.val := fun x hx ↦ Nat.one_le_iff_ne_zero.mpr
          fun h ↦ hnz x hx (ZMod.val_injective q (by simpa using h))
        have hinj : ∀ x ∈ S, ∀ y ∈ S, x.val - 1 = y.val - 1 → x = y := fun x hx y hy heq ↦ by
          have := hx_pos x hx; have := hx_pos y hy; exact ZMod.val_injective q (by omega)
        simp only [linearNonAdj, Finset.mem_filter, Finset.mem_powersetCard, Finset.subset_iff,
          Finset.mem_range, Finset.mem_image]
        refine ⟨⟨?_, ?_⟩, ?_⟩
        · rintro a ⟨x, hx, rfl⟩
          have := hx_pos x hx; have := x.val_lt; omega
        · rw [Finset.card_image_of_injOn hinj, hcard]
        · rintro a ⟨x, hx, rfl⟩ ⟨y, hy, hy_eq⟩
          have := hx_pos x hx; have := hx_pos y hy; have hlt := y.val_lt
          have hxy_val : y.val = x.val + 1 := by omega
          have hyx : y = x + 1 := ZMod.val_injective q (by
            rw [ZMod.val_add, h1v, Nat.mod_eq_of_lt (by omega), hxy_val])
          exact hadj x hx (hyx ▸ hy)
      · intro S₁ h₁ S₂ h₂ heq
        rw [Finset.mem_filter] at h₁ h₂
        ext x
        by_cases hx : x = 0
        · subst hx; simp [h₁.2, h₂.2]
        · have hx1 : 1 ≤ x.val := Nat.one_le_iff_ne_zero.mpr
            (fun h ↦ hx (ZMod.val_injective q (by simpa using h)))
          have hmem : x.val - 1 ∈ S₁.image (fun y : ZMod q ↦ y.val - 1) ↔
              x.val - 1 ∈ S₂.image (fun y : ZMod q ↦ y.val - 1) := by rw [heq]
          simp only [Finset.mem_image] at hmem
          constructor
          · intro hS₁
            obtain ⟨y, hy, hyx⟩ := hmem.mp ⟨x, hS₁, rfl⟩
            have hy0 : y ≠ 0 := fun h ↦ h₂.2 (h ▸ hy)
            have hy1 : 1 ≤ y.val := Nat.one_le_iff_ne_zero.mpr
              (fun h ↦ hy0 (ZMod.val_injective q (by simpa using h)))
            rwa [show x = y from ZMod.val_injective q (by omega)]
          · intro hS₂
            obtain ⟨y, hy, hyx⟩ := hmem.mpr ⟨x, hS₂, rfl⟩
            have hy0 : y ≠ 0 := fun h ↦ h₁.2 (h ▸ hy)
            have hy1 : 1 ≤ y.val := Nat.one_le_iff_ne_zero.mpr
              (fun h ↦ hy0 (ZMod.val_injective q (by simpa using h)))
            rwa [show x = y from ZMod.val_injective q (by omega)]
      · intro A hA
        simp only [linearNonAdj, Finset.mem_filter, Finset.mem_powersetCard, Finset.subset_iff,
          Finset.mem_range] at hA
        rcases hA with ⟨⟨hsub, hcard⟩, hadj⟩
        let S : Finset (ZMod q) := A.image fun a ↦ ((a + 1 : ℕ) : ZMod q)
        have hval : ∀ a ∈ A, (((a + 1 : ℕ) : ZMod q)).val = a + 1 := fun a ha ↦ by
          have := hsub ha; rw [ZMod.val_natCast, Nat.mod_eq_of_lt (by omega)]
        have hinj : ∀ a ∈ A, ∀ b ∈ A, ((a + 1 : ℕ) : ZMod q) = ((b + 1 : ℕ) : ZMod q) →
            a = b := fun a ha b hb heq ↦ by
          have hv := congrArg ZMod.val heq; rw [hval a ha, hval b hb] at hv; omega
        refine ⟨S, ?_, ?_⟩
        · simp only [good, Finset.mem_filter, Finset.mem_powersetCard, elem_not_mem_sub_self_iff]
          refine ⟨⟨⟨Finset.subset_univ _, ?_⟩, ?_⟩, ?_⟩
          · rw [Finset.card_image_of_injOn hinj, hcard]
          · rintro x hx hxi
            obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hx
            obtain ⟨b, hb, hb_eq⟩ := Finset.mem_image.mp hxi
            have ha_lt := hsub ha; have hb_lt := hsub hb
            have hmod : (a + 2) % q = b + 1 := by
              have hv := congrArg ZMod.val hb_eq
              rw [hval b hb, show ((a + 1 : ℕ) : ZMod q) + 1 = ((a + 2 : ℕ) : ZMod q) by
                push_cast; ring, ZMod.val_natCast] at hv
              exact hv.symm
            have ha2 : a + 2 < q := by
              by_contra hge
              rw [show a + 2 = q by omega, Nat.mod_self] at hmod
              omega
            rw [Nat.mod_eq_of_lt ha2] at hmod
            exact hadj a ha (by rw [show a + 1 = b by omega]; exact hb)
          · intro h0
            obtain ⟨a, ha, ha0⟩ := Finset.mem_image.mp h0
            have hv := congrArg ZMod.val ha0
            rw [hval a ha, ZMod.val_zero] at hv
            omega
        · ext a
          simp only [S, Finset.mem_image]
          constructor
          · rintro ⟨x, ⟨b, hb, rfl⟩, rfl⟩
            rw [hval b hb]; simpa using hb
          · intro ha
            exact ⟨((a + 1 : ℕ) : ZMod q), ⟨a, ha, rfl⟩, by rw [hval a ha]; omega⟩
    have hyes0 : #(good.filter fun S ↦ ¬ (0 : ZMod q) ∉ S) = (q - 1 - t).choose (t - 1) := by
      rw [← show #(linearNonAdj (q - 3) (t - 1)) = (q - 1 - t).choose (t - 1) by
        rw [card_linearNonAdj]
        by_cases hq3 : 3 ≤ q
        · congr 1; omega
        · have hq2' : q = 2 := by omega
          subst hq2'
          by_cases ht1 : t = 1
          · subst ht1; decide
          · rw [show 2 - 3 + 1 - (t - 1) = 0 by omega, show 2 - 1 - t = 0 by omega]]
      refine Finset.card_bij (fun S _ ↦ (S.erase 0).image fun x : ZMod q ↦ x.val - 2) ?_ ?_ ?_
      · intro S hS
        simp only [good, Finset.mem_filter, Finset.mem_powersetCard, elem_not_mem_sub_self_iff,
          not_not] at hS
        rcases hS with ⟨⟨⟨_, hcard⟩, hadj⟩, h0⟩
        have hx_bounds : ∀ x ∈ S.erase 0, 2 ≤ x.val ∧ x.val + 1 < q := by
          intro x hx
          obtain ⟨hne0, hxS⟩ := Finset.mem_erase.mp hx
          have hx_nz : x.val ≠ 0 := fun h ↦ hne0 (ZMod.val_injective q (by simpa using h))
          have hx_ne1 : x ≠ 1 := fun h1 ↦ hadj 0 h0 (by simpa [h1] using hxS)
          have hx_vne1 : x.val ≠ 1 := fun h ↦ hx_ne1 (ZMod.val_injective q (by rw [h, h1v]))
          have hx_vlt : x.val + 1 ≠ q := fun h ↦ by
            have hx1 : x + 1 = 0 := by
              rw [← ZMod.natCast_zmod_val x, ← Nat.cast_one, ← Nat.cast_add, h, ZMod.natCast_self]
            exact hadj x hxS (hx1 ▸ h0)
          have hlt := x.val_lt
          omega
        have hinj : ∀ x ∈ S.erase 0, ∀ y ∈ S.erase 0, x.val - 2 = y.val - 2 → x = y :=
          fun x hx y hy heq ↦ by
            have := (hx_bounds x hx).1; have := (hx_bounds y hy).1
            exact ZMod.val_injective q (by omega)
        simp only [linearNonAdj, Finset.mem_filter, Finset.mem_powersetCard, Finset.subset_iff,
          Finset.mem_range, Finset.mem_image]
        refine ⟨⟨?_, ?_⟩, ?_⟩
        · rintro a ⟨x, hx, rfl⟩
          have hb := hx_bounds x hx; omega
        · rw [Finset.card_image_of_injOn hinj, Finset.card_erase_of_mem h0, hcard]
        · rintro a ⟨x, hx, rfl⟩ ⟨y, hy, hy_eq⟩
          have hx2 := (hx_bounds x hx).1; have hxlt := (hx_bounds x hx).2
          have hy2 := (hx_bounds y hy).1; have hlt := y.val_lt
          have hxy_val : y.val = x.val + 1 := by omega
          have hyx : y = x + 1 := ZMod.val_injective q (by
            rw [ZMod.val_add, h1v, Nat.mod_eq_of_lt (by omega), hxy_val])
          exact hadj x (Finset.mem_of_mem_erase hx) (hyx ▸ Finset.mem_of_mem_erase hy)
      · intro S₁ h₁ S₂ h₂ heq
        simp only [good, Finset.mem_filter, Finset.mem_powersetCard, elem_not_mem_sub_self_iff,
          not_not] at h₁ h₂
        have hb₁ : ∀ x ∈ S₁.erase 0, 2 ≤ x.val := fun x hx ↦ by
          obtain ⟨hne0, hxS⟩ := Finset.mem_erase.mp hx
          have hx_nz : x.val ≠ 0 := fun h ↦ hne0 (ZMod.val_injective q (by simpa using h))
          have hx_ne1 : x ≠ 1 := fun h1 ↦ h₁.1.2 0 h₁.2 (by simpa [h1] using hxS)
          have hx_vne1 : x.val ≠ 1 := fun h ↦ hx_ne1 (ZMod.val_injective q (by rw [h, h1v]))
          omega
        have hb₂ : ∀ x ∈ S₂.erase 0, 2 ≤ x.val := fun x hx ↦ by
          obtain ⟨hne0, hxS⟩ := Finset.mem_erase.mp hx
          have hx_nz : x.val ≠ 0 := fun h ↦ hne0 (ZMod.val_injective q (by simpa using h))
          have hx_ne1 : x ≠ 1 := fun h1 ↦ h₂.1.2 0 h₂.2 (by simpa [h1] using hxS)
          have hx_vne1 : x.val ≠ 1 := fun h ↦ hx_ne1 (ZMod.val_injective q (by rw [h, h1v]))
          omega
        have her : S₁.erase 0 = S₂.erase 0 := by
          ext x
          by_cases hx2 : 2 ≤ x.val
          · have hmem : x.val - 2 ∈ (S₁.erase 0).image (fun y : ZMod q ↦ y.val - 2) ↔
                x.val - 2 ∈ (S₂.erase 0).image (fun y : ZMod q ↦ y.val - 2) := by rw [heq]
            simp only [Finset.mem_image] at hmem
            constructor
            · intro hS₁
              obtain ⟨y, hy, hyx⟩ := hmem.mp ⟨x, hS₁, rfl⟩
              have := hb₂ y hy
              rwa [show x = y from ZMod.val_injective q (by omega)]
            · intro hS₂
              obtain ⟨y, hy, hyx⟩ := hmem.mpr ⟨x, hS₂, rfl⟩
              have := hb₁ y hy
              rwa [show x = y from ZMod.val_injective q (by omega)]
          · constructor
            · intro hx; exact absurd (hb₁ x hx) hx2
            · intro hx; exact absurd (hb₂ x hx) hx2
        rw [← Finset.insert_erase h₁.2, ← Finset.insert_erase h₂.2, her]
      · intro A hA
        simp only [linearNonAdj, Finset.mem_filter, Finset.mem_powersetCard, Finset.subset_iff,
          Finset.mem_range] at hA
        rcases hA with ⟨⟨hsub, hcard⟩, hadj⟩
        let S : Finset (ZMod q) := insert 0 (A.image fun a ↦ ((a + 2 : ℕ) : ZMod q))
        have hval : ∀ a ∈ A, (((a + 2 : ℕ) : ZMod q)).val = a + 2 := fun a ha ↦ by
          have := hsub ha; rw [ZMod.val_natCast, Nat.mod_eq_of_lt (by omega)]
        have h0n : (0 : ZMod q) ∉ A.image (fun a ↦ ((a + 2 : ℕ) : ZMod q)) := by
          rintro hmem
          obtain ⟨a, ha, ha0⟩ := Finset.mem_image.mp hmem
          have hv := congrArg ZMod.val ha0
          rw [hval a ha, ZMod.val_zero] at hv
          omega
        have hinj : ∀ a ∈ A, ∀ b ∈ A, ((a + 2 : ℕ) : ZMod q) = ((b + 2 : ℕ) : ZMod q) →
            a = b := fun a ha b hb heq ↦ by
          have hv := congrArg ZMod.val heq; rw [hval a ha, hval b hb] at hv; omega
        refine ⟨S, ?_, ?_⟩
        · simp only [good, Finset.mem_filter, Finset.mem_powersetCard, elem_not_mem_sub_self_iff,
            not_not]
          refine ⟨⟨⟨Finset.subset_univ _, ?_⟩, ?_⟩, Finset.mem_insert_self _ _⟩
          · rw [Finset.card_insert_of_notMem h0n, Finset.card_image_of_injOn hinj, hcard]
            omega
          · rintro x hx hxi
            rcases Finset.mem_insert.mp hx with rfl | hxIm
            · rw [zero_add] at hxi
              rcases Finset.mem_insert.mp hxi with h10 | h1Im
              · have hv := congrArg ZMod.val h10
                rw [h1v, ZMod.val_zero] at hv
                omega
              · obtain ⟨a, ha, ha1⟩ := Finset.mem_image.mp h1Im
                have hv := congrArg ZMod.val ha1
                rw [hval a ha, h1v] at hv
                omega
            · obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hxIm
              have ha_lt := hsub ha
              rcases Finset.mem_insert.mp hxi with h0' | hIm'
              · have hv := congrArg ZMod.val h0'
                rw [show ((a + 2 : ℕ) : ZMod q) + 1 = ((a + 3 : ℕ) : ZMod q) by
                  push_cast; ring, ZMod.val_natCast, Nat.mod_eq_of_lt (by omega),
                  ZMod.val_zero] at hv
                omega
              · obtain ⟨b, hb, hb_eq⟩ := Finset.mem_image.mp hIm'
                have hv := congrArg ZMod.val hb_eq
                rw [hval b hb, show ((a + 2 : ℕ) : ZMod q) + 1 = ((a + 3 : ℕ) : ZMod q) by
                  push_cast; ring, ZMod.val_natCast, Nat.mod_eq_of_lt (by omega)] at hv
                exact hadj a ha (by rw [show a + 1 = b by omega]; exact hb)
        · rw [show S.erase 0 = A.image (fun a ↦ ((a + 2 : ℕ) : ZMod q)) from
            Finset.erase_insert h0n]
          ext a
          simp only [Finset.mem_image]
          constructor
          · rintro ⟨x, ⟨b, hb, rfl⟩, rfl⟩
            rw [hval b hb]; simpa using hb
          · intro ha
            exact ⟨((a + 2 : ℕ) : ZMod q), ⟨a, ha, rfl⟩, by rw [hval a ha]; omega⟩
    rw [← hsplit, hno0, hyes0]

private lemma sum_comp_of_eq_one {d k : ℕ} (hd : d = 1) (f : ℕ → ℝ) :
    (∑ κ ∈ (Fintype.piFinset fun _ : Fin d ↦ Finset.range (k + 1)).filter
        (fun κ ↦ ∑ t : Fin d, κ t = k), ∏ t : Fin d, f (κ t)) = f k := by
  subst hd
  have hsing :
      ((Fintype.piFinset fun _ : Fin 1 ↦ Finset.range (k + 1)).filter
          (fun κ ↦ ∑ t : Fin 1, κ t = k)) = {fun _ ↦ k} := by
    ext κ
    simp only [Finset.mem_filter, Fintype.mem_piFinset, Finset.mem_range, Finset.mem_singleton,
      Fin.sum_univ_one]
    constructor
    · rintro ⟨_, hsum⟩; ext t; fin_cases t; exact hsum
    · rintro rfl; exact ⟨fun _ ↦ Nat.lt_succ_self k, rfl⟩
  rw [hsing, Finset.sum_singleton, Fin.prod_univ_one]

/-- Number of `k`-element subsets `S ⊆ ZMod n` with `i ∉ S - S` (for `i ≠ 0`), partitioned over
cosets of `AddSubgroup.zmultiples i`. -/
theorem card_powersetCard_not_mem_sub_self_zmod (n k : ℕ) [NeZero n] {i : ZMod n} (hi : i ≠ 0) :
    let d := n / addOrderOf i
    #((Finset.univ : Finset (ZMod n)).powersetCard k |>.filter fun S ↦ i ∉ S - S) =
      ∑ κ ∈ (Fintype.piFinset fun _ : Fin d ↦ Finset.range (k + 1)).filter
          (fun κ ↦ ∑ t : Fin d, κ t = k),
        ∏ t : Fin d, cyclicNonAdjCount (n / d) (κ t) := by
  classical
  let q := addOrderOf i
  let H := AddSubgroup.zmultiples i
  have hq_pos : 0 < q := (isOfFinAddOrder_of_finite i).addOrderOf_pos
  have : NeZero q := ⟨hq_pos.ne'⟩
  have hq2 : 2 ≤ q := by
    by_contra hlt
    have hq1 : q = 1 := by omega
    have hi0 : i = 0 := by simpa [q, hq1] using addOrderOf_nsmul_eq_zero i
    exact hi hi0
  have hmul_idx : q * H.index = n := by
    have h := AddSubgroup.card_mul_index H
    rwa [Nat.card_zmultiples, Nat.card_eq_fintype_card, ZMod.card] at h
  have hd_eq : n / q = H.index := Nat.div_eq_of_eq_mul_right hq_pos hmul_idx.symm
  have hd_pos : 0 < n / q := by
    have hn0 : 0 < n := NeZero.pos n
    rw [← hmul_idx] at hn0
    rw [hd_eq]
    exact Nat.pos_of_mul_pos_left hn0
  have hqd : n / (n / q) = q := by
    have hmul' : n / q * q = n := by rw [hd_eq, mul_comm, hmul_idx]
    exact Nat.div_eq_of_eq_mul_right hd_pos hmul'.symm
  let d := n / q
  have hQcard : Fintype.card (ZMod n ⧸ H) = d := by
    rw [← Nat.card_eq_fintype_card, ← AddSubgroup.index_eq_card, ← hd_eq]
  let eQ : Fin d ≃ ZMod n ⧸ H := (Fintype.equivFinOfCardEq hQcard).symm
  let rep : Fin d → ZMod n := fun t ↦ Quotient.out (eQ t)
  have hrep : ∀ t, (rep t : ZMod n ⧸ H) = eQ t := fun t ↦ Quotient.out_eq (eQ t)
  let f : Fin d × ZMod q → ZMod n := fun p ↦ rep p.1 + p.2.val • i
  have hf_inj : Function.Injective f := by
    rintro ⟨t₁, y₁⟩ ⟨t₂, y₂⟩ heq
    dsimp only [f] at heq
    have hcos : ∀ t (y : ZMod q), ((rep t + y.val • i : ZMod n) : ZMod n ⧸ H) = eQ t := by
      intro t y
      have hyH : y.val • i ∈ H := AddSubgroup.mem_zmultiples_iff.mpr ⟨(y.val : ℤ), by simp⟩
      have h0 : ((y.val • i : ZMod n) : ZMod n ⧸ H) = 0 :=
        (QuotientAddGroup.eq_zero_iff (y.val • i)).mpr hyH
      rw [QuotientAddGroup.mk_add, h0, add_zero, hrep]
    have ht : t₁ = t₂ := eQ.injective (by rw [← hcos t₁ y₁, ← hcos t₂ y₂, heq])
    subst ht
    have hsmul : y₁.val • i = y₂.val • i := add_left_cancel heq
    have hyval : y₁.val = y₂.val := by
      rcases le_total y₁.val y₂.val with hle | hle
      · have hzero : (y₂.val - y₁.val) • i = 0 := by
          apply add_right_cancel (b := y₁.val • i)
          rw [← add_nsmul, Nat.sub_add_cancel hle, zero_add, hsmul]
        have hdvd : q ∣ y₂.val - y₁.val := addOrderOf_dvd_of_nsmul_eq_zero hzero
        have hz := Nat.eq_zero_of_dvd_of_lt hdvd (by have := y₂.val_lt; omega)
        omega
      · have hzero : (y₁.val - y₂.val) • i = 0 := by
          apply add_right_cancel (b := y₂.val • i)
          rw [← add_nsmul, Nat.sub_add_cancel hle, zero_add, hsmul]
        have hdvd : q ∣ y₁.val - y₂.val := addOrderOf_dvd_of_nsmul_eq_zero hzero
        have hz := Nat.eq_zero_of_dvd_of_lt hdvd (by have := y₁.val_lt; omega)
        omega
    exact Prod.ext rfl (ZMod.val_injective q hyval)
  have hf_card : Fintype.card (Fin d × ZMod q) = Fintype.card (ZMod n) := by
    have hmul_dq : d * q = n := by dsimp [d]; rw [hd_eq, mul_comm, hmul_idx]
    rw [Fintype.card_prod, Fintype.card_fin, ZMod.card, ZMod.card, hmul_dq]
  let e : Fin d × ZMod q ≃ ZMod n :=
    Equiv.ofBijective f ((Fintype.bijective_iff_injective_and_card f).mpr ⟨hf_inj, hf_card⟩)
  have he_shift : ∀ t (y : ZMod q), e (t, y) + i = e (t, y + 1) := fun t y ↦ by
    change rep t + y.val • i + i = rep t + (y + 1).val • i
    have hval1 : (y + 1).val = (y.val + 1) % q := by
      have h1v : (1 : ZMod q).val = 1 := by
        rw [← Nat.cast_one, ZMod.val_natCast_of_lt (by omega)]
      rw [ZMod.val_add, h1v]
    have hmul0 : (y.val + 1) • i = ((y.val + 1) % q) • i := by
      conv_lhs => rw [← Nat.div_add_mod (y.val + 1) q]
      rw [add_nsmul, mul_comm q, mul_nsmul',
        show q • i = 0 from addOrderOf_nsmul_eq_zero i, smul_zero, zero_add]
    rw [hval1, ← hmul0, add_assoc, ← succ_nsmul]
  let good : ℕ → Finset (Finset (ZMod q)) := fun r ↦
    (Finset.univ : Finset (ZMod q)).powersetCard r |>.filter fun U ↦ (1 : ZMod q) ∉ U - U
  let comps := (Fintype.piFinset fun _ : Fin d ↦ Finset.range (k + 1)).filter
    fun κ ↦ ∑ t : Fin d, κ t = k
  let sig := comps.sigma fun κ ↦ Fintype.piFinset fun t : Fin d ↦ good (κ t)
  have hsig_card :
      #sig = ∑ κ ∈ comps, ∏ t : Fin d, cyclicNonAdjCount (n / d) (κ t) := by
    rw [Finset.card_sigma]
    refine Finset.sum_congr rfl fun κ _ ↦ ?_
    rw [Fintype.card_piFinset]
    refine Finset.prod_congr rfl fun t _ ↦ ?_
    rw [hqd]
    exact card_powersetCard_one_not_mem_sub_self q (κ t) hq2
  change #((Finset.univ : Finset (ZMod n)).powersetCard k |>.filter fun S ↦ i ∉ S - S) =
    ∑ κ ∈ comps, ∏ t : Fin d, cyclicNonAdjCount (n / d) (κ t)
  rw [← hsig_card]
  refine (Finset.card_bij
    (fun p _ ↦ Finset.univ.filter fun x : ZMod n ↦ (e.symm x).2 ∈ p.2 (e.symm x).1) ?_ ?_ ?_).symm
  · rintro ⟨κ, F⟩ hp
    simp only [sig, comps, Finset.mem_sigma, Finset.mem_filter, Fintype.mem_piFinset,
      Finset.mem_range, good, Finset.mem_powersetCard] at hp
    rcases hp with ⟨⟨_, hsum⟩, hF⟩
    dsimp only
    let S := Finset.univ.filter fun x : ZMod n ↦ (e.symm x).2 ∈ F (e.symm x).1
    have hS_card : #S = k := by
      have hbij : #S = #((Finset.univ : Finset (Fin d)).sigma F) := by
        refine (Finset.card_bij (fun p _ ↦ e (p.1, p.2)) ?_ ?_ ?_).symm
        · rintro ⟨t, y⟩ hp
          simp only [Finset.mem_sigma, Finset.mem_univ, true_and] at hp
          simpa [S] using hp
        · rintro ⟨t₁, y₁⟩ _ ⟨t₂, y₂⟩ _ heq
          have hp := Prod.ext_iff.mp (e.injective heq)
          exact Sigma.ext hp.1 (heq_of_eq hp.2)
        · intro x hx
          simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at hx
          refine ⟨⟨(e.symm x).1, (e.symm x).2⟩, ?_, by simp⟩
          simpa using hx
      rw [hbij, Finset.card_sigma]
      simpa only [fun t ↦ (hF t).1.2] using hsum
    refine Finset.mem_filter.mpr
      ⟨Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, hS_card⟩, ?_⟩
    rw [elem_not_mem_sub_self_iff]
    intro x hx hxi
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx hxi
    have hmem : (e.symm x).2 ∈ F (e.symm x).1 := hx
    have hmem' : (e.symm x).2 + 1 ∈ F (e.symm x).1 := by
      have hx_eq : x + i = e ((e.symm x).1, (e.symm x).2 + 1) := by
        rw [← he_shift, Prod.mk.eta, e.apply_symm_apply]
      rw [hx_eq, e.symm_apply_apply] at hxi
      exact hxi
    exact (elem_not_mem_sub_self_iff (1 : ZMod q) (F (e.symm x).1)).mp (hF (e.symm x).1).2
      (e.symm x).2 hmem hmem'
  · rintro ⟨κ₁, F₁⟩ hp₁ ⟨κ₂, F₂⟩ hp₂ heq
    simp only [sig, comps, Finset.mem_sigma, Finset.mem_filter, Fintype.mem_piFinset,
      Finset.mem_range, good, Finset.mem_powersetCard] at hp₁ hp₂
    dsimp only at heq
    have hF : F₁ = F₂ := by
      funext t
      ext y
      have hmem : e (t, y) ∈ Finset.univ.filter (fun x : ZMod n ↦ (e.symm x).2 ∈ F₁ (e.symm x).1) ↔
          e (t, y) ∈ Finset.univ.filter (fun x : ZMod n ↦ (e.symm x).2 ∈ F₂ (e.symm x).1) := by
        rw [heq]
      simpa using hmem
    have hκ : κ₁ = κ₂ := by
      funext t
      rw [← (hp₁.2 t).1.2, ← (hp₂.2 t).1.2, hF]
    exact Sigma.ext hκ (heq_of_eq hF)
  · intro S hS
    simp only [Finset.mem_filter, Finset.mem_powersetCard, elem_not_mem_sub_self_iff] at hS
    rcases hS with ⟨⟨_, hScard⟩, hadj⟩
    let F : Fin d → Finset (ZMod q) := fun t ↦ Finset.univ.filter fun y : ZMod q ↦ e (t, y) ∈ S
    let κ : Fin d → ℕ := fun t ↦ #(F t)
    have hS_bij : #S = #((Finset.univ : Finset (Fin d)).sigma F) := by
      refine (Finset.card_bij (fun p _ ↦ e (p.1, p.2)) ?_ ?_ ?_).symm
      · rintro ⟨t, y⟩ hp
        simp only [Finset.mem_sigma, Finset.mem_univ, true_and, F, Finset.mem_filter] at hp
        exact hp
      · rintro ⟨t₁, y₁⟩ _ ⟨t₂, y₂⟩ _ heq
        have hp := Prod.ext_iff.mp (e.injective heq)
        exact Sigma.ext hp.1 (heq_of_eq hp.2)
      · intro x hx
        refine ⟨⟨(e.symm x).1, (e.symm x).2⟩, ?_, by simp⟩
        simp only [Finset.mem_sigma, Finset.mem_univ, true_and, F, Finset.mem_filter,
          Prod.mk.eta, e.apply_symm_apply]
        exact hx
    have hsum : ∑ t : Fin d, κ t = k := by
      calc ∑ t : Fin d, κ t = #((Finset.univ : Finset (Fin d)).sigma F) :=
            (Finset.card_sigma _ _).symm
        _ = #S := hS_bij.symm
        _ = k := hScard
    refine ⟨⟨κ, F⟩, ?_, ?_⟩
    · simp only [sig, comps, Finset.mem_sigma, Finset.mem_filter, Fintype.mem_piFinset,
        Finset.mem_range, good, Finset.mem_powersetCard, elem_not_mem_sub_self_iff]
      refine ⟨⟨fun t ↦ Nat.lt_succ_of_le ?_, hsum⟩, fun t ↦ ⟨⟨Finset.subset_univ _, rfl⟩, ?_⟩⟩
      · calc κ t ≤ ∑ s : Fin d, κ s :=
              Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ t)
          _ = k := hsum
      · intro y hy hy1
        simp only [F, Finset.mem_filter, Finset.mem_univ, true_and] at hy hy1
        exact hadj (e (t, y)) hy (by rwa [he_shift])
    · ext x
      simp only [F, Finset.mem_filter, Finset.mem_univ, true_and, Prod.mk.eta, e.apply_symm_apply]

/-- **Lemma `lem:cyclic_missing_dif`** (Eq. 740): probability that `i ∉ S - S` for a uniformly
random `k`-element subset `S ⊆ ZMod n` (`i ≠ 0`). -/
theorem prob_not_mem_sub_self_cyclic (n k : ℕ) [NeZero n] {i : ZMod n} (hi : i ≠ 0) :
    let d := n / addOrderOf i
    (uniformOn (((Finset.univ : Finset (ZMod n)).powersetCard k :
        Finset (Finset (ZMod n))) : Set (Finset (ZMod n)))).real {S | i ∉ S - S} =
      (∑ κ ∈ (Fintype.piFinset fun _ : Fin d ↦ Finset.range (k + 1)).filter
            (fun κ ↦ ∑ t : Fin d, κ t = k),
          ∏ t : Fin d, (cyclicNonAdjCount (n / d) (κ t) : ℝ)) / (n.choose k : ℝ) := by
  classical
  dsimp only
  rw [uniformOn_finset_real_eq, Finset.card_powersetCard, Finset.card_univ, ZMod.card]
  have hfilt :
      (@Finset.filter (Finset (ZMod n)) (fun S ↦ i ∉ S - S) (Classical.decPred _)
          ((Finset.univ : Finset (ZMod n)).powersetCard k)) =
        ((Finset.univ : Finset (ZMod n)).powersetCard k |>.filter fun S ↦ i ∉ S - S) := by
    ext S; simp
  rw [hfilt, card_powersetCard_not_mem_sub_self_zmod n k hi]
  push_cast
  rfl

/-- Prime specialization of `prob_not_mem_sub_self_cyclic` (L747–753): when `n` is prime and
`i ≠ 0`, `d = 1` and `P[i ∉ S - S] = g(n, k) / n.choose k`. -/
theorem prob_not_mem_sub_self_cyclic_prime {n : ℕ} (k : ℕ) [NeZero n] (hn : Nat.Prime n)
    {i : ZMod n} (hi : i ≠ 0) :
    (uniformOn (((Finset.univ : Finset (ZMod n)).powersetCard k :
        Finset (Finset (ZMod n))) : Set (Finset (ZMod n)))).real {S | i ∉ S - S} =
      (cyclicNonAdjCount n k : ℝ) / (n.choose k : ℝ) := by
  have hord : addOrderOf i = n := by
    have hdvd : addOrderOf i ∣ n := by
      have h := AddSubgroup.card_mul_index (AddSubgroup.zmultiples i)
      rw [Nat.card_zmultiples, Nat.card_eq_fintype_card, ZMod.card] at h
      exact ⟨_, h.symm⟩
    rcases hn.eq_one_or_self_of_dvd _ hdvd with h1 | hn'
    · exact absurd (by simpa [h1] using addOrderOf_nsmul_eq_zero i) hi
    · exact hn'
  have hd1 : n / addOrderOf i = 1 := by rw [hord, Nat.div_self hn.pos]
  have hprob := prob_not_mem_sub_self_cyclic n k hi
  dsimp only at hprob
  rw [hprob, sum_comp_of_eq_one hd1 (fun r ↦ (cyclicNonAdjCount (n / (n / addOrderOf i)) r : ℝ)),
    hd1, Nat.div_one]

end CyclicMissingDif

end Papers.arxiv_2210_00669

end
