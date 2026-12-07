module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Melvyn B. Nathanson, "Gauss's proof of
   Descartes's rule of signs", arXiv:2205.04249 (v2), https://arxiv.org/abs/2205.04249. Original
   paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Algebra.Polynomial.BudanFourier
public import Papers.arxiv_2205_04249.SignVariation

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import TauCeti.Data.List.SignVariations

/-!
# Gauss's Sign-Variation Lemmas for Multiplication by `(x - λ)`

This module formalizes Lemmas 3 and 4 of Section 3 (*Gauss's proof of Descartes's theorem*) of
Melvyn B. Nathanson, *Gauss's proof of Descartes's rule of signs* (`arXiv:2205.04249v2`,
`main.tex`, lines 522–676).

The proof follows Gauss's and Nathanson's argument faithfully:
1. Constructing the inductive sign-change index sequence `0 = j_0 < j_1 < ⋯ < j_v ≤ m` for a real
   polynomial `h` with `h(0) ≠ 0`, showing that each coefficient `b_{j_i}` of `ℓ(x) = (x - λ) h(x)`
   has the opposite sign to `c_{j_i}`, and applying Lemma 1 and Lemma 2 to obtain
   `V_ℓ^{(n)}(0) = V_h^{(n)}(0) + 1 + ν` for a nonnegative even integer `ν`
   (`lemma_descartes_gauss`, ).
2. Iterating by induction on `k` for `f(x) = h(x) ∏_{i=1}^k (x - λ_i)`
   (`lemma_descartes_iterated`, ).

## Main declarations

* `Papers.arxiv_2205_04249.lemma_descartes_gauss`: Gauss's sign-variation jump for
  `ℓ(x) = (x - λ) h(x)`.
* `Papers.arxiv_2205_04249.lemma_descartes_iterated`: iterated sign-variation jump for
  `f(x) = h(x) ∏_{i=1}^k (x - λ_i)`.

## Source correspondence

* `main.tex` (`arXiv:2205.04249v2`, Section 3):
  - Lemma 3 (, lines 528–655): `lemma_descartes_gauss`.
  - Lemma 4 (, lines 659–676): `lemma_descartes_iterated`.

## Formalization Notes

None in this module (see `README.md#formalization-notes`).
-/

public section

namespace Papers.arxiv_2205_04249

open Polynomial

/-! ### 1. Coefficient Slices and Gauss's Index Sequence (Lemma 3) -/

private def coeffSlice (c : ℕ → ℝ) (p q : ℕ) : List ℝ :=
  (List.range (q - p + 1)).map fun t ↦ c (p + t)

private lemma coeffSlice_eq_ofFn (c : ℕ → ℝ) (p q : ℕ) :
    coeffSlice c p q = List.ofFn fun t : Fin (q - p + 1) ↦ c (p + t.val) := by
  refine List.ext_getElem (by simp [coeffSlice]) fun i hi₁ hi₂ ↦ ?_
  simp only [coeffSlice, List.getElem_map, List.getElem_range, List.getElem_ofFn]

private lemma coeffSlice_zero (c : ℕ → ℝ) (m : ℕ) :
    coeffSlice c 0 m = (List.range (m + 1)).map c := by
  simp [coeffSlice]

private lemma coeffSlice_self (c : ℕ → ℝ) (p : ℕ) :
    coeffSlice c p p = [c p] := by
  simp [coeffSlice]

private lemma coeffSlice_split_of_ne_zero (c : ℕ → ℝ) {p r q : ℕ} (hpr : p ≤ r) (hrq : r ≤ q)
    (hr : c r ≠ 0) :
    (coeffSlice c p q).signVariations =
      (coeffSlice c p r).signVariations + (coeffSlice c r q).signVariations := by
  let a : Fin (q - p + 1) → ℝ := fun t ↦ c (p + t.val)
  have hℓ : r - p ≤ q - p := Nat.sub_le_sub_right hrq p
  have ha : a ⟨r - p, Nat.lt_succ_of_le hℓ⟩ ≠ 0 := by
    simpa [a, Nat.add_sub_of_le hpr] using hr
  have hadd := additionFormula_of_ne_zero a hℓ ha
  have h1 : (List.ofFn a).take (r - p + 1) = coeffSlice c p r := by
    refine List.ext_getElem (by simp [coeffSlice]; omega) fun i hi₁ hi₂ ↦ ?_
    simp only [List.getElem_take, List.getElem_ofFn, coeffSlice, List.getElem_map,
      List.getElem_range, a]
  have h2 : (List.ofFn a).drop (r - p) = coeffSlice c r q := by
    refine List.ext_getElem (by simp [coeffSlice]; omega) fun i hi₁ hi₂ ↦ ?_
    simp only [List.getElem_drop, List.getElem_ofFn, coeffSlice, List.getElem_map,
      List.getElem_range, a]
    congr 1
    omega
  rw [coeffSlice_eq_ofFn, hadd, h1, h2]

private lemma signVariations_coeffSlice_eq_zero_of_same_sign (c : ℕ → ℝ) {p q : ℕ} (hpq : p ≤ q)
    {s : SignType} (hs : s ≠ 0)
    (h : ∀ r, p ≤ r → r ≤ q → c r = 0 ∨ SignType.sign (c r) = s) :
    (coeffSlice c p q).signVariations = 0 := by
  have haux : ∀ n : ℕ, ∀ p : ℕ,
      (∀ r, p ≤ r → r ≤ p + n → c r = 0 ∨ SignType.sign (c r) = s) →
      ((List.range (n + 1)).map fun t ↦ c (p + t)).signVariations = 0 ∧
        (List.firstSign ((List.range (n + 1)).map fun t ↦ c (p + t)) = 0 ∨
          List.firstSign ((List.range (n + 1)).map fun t ↦ c (p + t)) = s) := by
    intro n
    induction n with
    | zero =>
      intro p hp
      simp only [Nat.zero_add, List.range_one, List.map_singleton, Nat.add_zero,
        List.signVariations_singleton, List.firstSign_singleton, true_and]
      rcases hp p le_rfl le_rfl with h0 | h1
      · exact Or.inl (by simp [h0])
      · exact Or.inr h1
    | succ n ih =>
      intro p hp
      have hcons :
          ((List.range (n + 1 + 1)).map fun t ↦ c (p + t)) =
            c p :: ((List.range (n + 1)).map fun t ↦ c (p + 1 + t)) := by
        rw [List.range_succ_eq_map, List.map_cons, List.map_map]
        simp only [Nat.add_zero]
        congr 1
        refine List.map_congr_left fun t _ ↦ ?_
        simp only [Function.comp_apply]
        rw [show p + (t + 1) = p + 1 + t by omega]
      obtain ⟨hv, hf⟩ := ih (p + 1) fun r hr1 hr2 ↦ hp r (by omega) (by omega)
      rw [hcons, List.signVariations_cons, hv, add_zero]
      rcases hp p le_rfl (by omega) with h0 | h1
      · rw [h0, sign_zero, zero_mul, ite_eq_right (by decide), List.firstSign_zero_cons]
        exact ⟨rfl, hf⟩
      · have hne : c p ≠ 0 := sign_ne_zero.mp (h1 ▸ hs)
        rw [h1, List.firstSign_cons_of_ne_zero _ hne, h1]
        rcases hf with hf0 | hfs
        · rw [hf0, mul_zero, ite_eq_right (by decide)]
          exact ⟨rfl, Or.inr rfl⟩
        · rw [hfs]
          have hss : s * s ≠ -1 := by
            revert hs
            cases s <;> decide
          rw [ite_eq_right hss]
          exact ⟨rfl, Or.inr rfl⟩
  have hsub := haux (q - p) p (fun r hr1 hr2 ↦ h r hr1 (by omega))
  exact hsub.1

private lemma signVariations_coeffSlice_eq_one_of_step (c : ℕ → ℝ) {p q : ℕ} (hpq : p < q)
    (hp : c p ≠ 0) (hq : SignType.sign (c q) = -SignType.sign (c p))
    (hmid : ∀ r, p ≤ r → r < q → c r = 0 ∨ SignType.sign (c r) = SignType.sign (c p)) :
    (coeffSlice c p q).signVariations = 1 := by
  have hsnoc : coeffSlice c p q = coeffSlice c p (q - 1) ++ [c q] := by
    refine List.ext_getElem (by simp [coeffSlice]; omega) fun i hi₁ hi₂ ↦ ?_
    simp only [coeffSlice, List.getElem_map, List.getElem_range]
    by_cases hi : i < q - 1 - p + 1
    · rw [List.getElem_append_left (by simpa [coeffSlice] using hi)]
      simp
    · rw [List.getElem_append_right (by simpa [coeffSlice] using Nat.le_of_not_lt hi)]
      have heq : p + i = q := by
        simp only [coeffSlice, List.length_map, List.length_range] at hi₁
        omega
      simp [heq]
  have hpre0 : (coeffSlice c p (q - 1)).signVariations = 0 :=
    signVariations_coeffSlice_eq_zero_of_same_sign c (by omega) (sign_ne_zero.mpr hp)
      fun r hr1 hr2 ↦ hmid r hr1 (by omega)
  have hlast : List.lastSign (coeffSlice c p (q - 1)) = SignType.sign (c p) := by
    have haux : ∀ (l : List ℝ) (s : SignType), s ≠ 0 →
        (∃ x ∈ l, x ≠ 0) → (∀ x ∈ l, x = 0 ∨ SignType.sign x = s) →
        List.lastSign l = s := by
      intro l s hs hex hall
      induction l with
      | nil => rcases hex with ⟨_, hmem, _⟩; simp at hmem
      | cons x l ih =>
        rw [List.lastSign_cons]
        by_cases hl : List.lastSign l = 0
        · rw [ite_eq_left hl]
          have hl0 : ∀ y ∈ l, y = 0 := List.lastSign_eq_zero_iff.mp hl
          rcases hex with ⟨y, hy, hy_ne⟩
          rcases List.mem_cons.mp hy with rfl | hyl
          · rcases hall y (List.mem_cons_self ..) with h0 | h1
            · exact absurd h0 hy_ne
            · exact h1
          · exact absurd (hl0 y hyl) hy_ne
        · rw [ite_eq_right hl]
          have hex' : ∃ y ∈ l, y ≠ 0 := by
            by_contra hnone
            push Not at hnone
            exact hl (List.lastSign_eq_zero_iff.mpr hnone)
          exact ih hex' fun y hy ↦ hall y (List.mem_cons_of_mem x hy)
    refine haux _ (SignType.sign (c p)) (sign_ne_zero.mpr hp) ?_ ?_
    · refine ⟨c p, ?_, hp⟩
      rw [coeffSlice]
      exact List.mem_map.mpr ⟨0, List.mem_range.mpr (Nat.succ_pos _), by simp⟩
    · intro x hx
      rw [coeffSlice, List.mem_map] at hx
      rcases hx with ⟨t, ht, rfl⟩
      have ht' : t < q - 1 - p + 1 := List.mem_range.mp ht
      exact hmid (p + t) (by omega) (by omega)
  rw [hsnoc, List.signVariations_append, hpre0, hlast, List.firstSign_singleton,
    List.signVariations_singleton, hq]
  have hmul : SignType.sign (c p) * (-SignType.sign (c p)) = -1 := by
    have hs := sign_ne_zero.mpr hp
    revert hs
    cases SignType.sign (c p) <;> decide
  simp [hmul]

private lemma exists_gauss_index_sequence (c : ℕ → ℝ) (m : ℕ) (hc0 : c 0 ≠ 0) (hcm : c m ≠ 0) :
    let v := (coeffSlice c 0 m).signVariations
    ∃ j : Fin (v + 1) → ℕ,
      j 0 = 0 ∧
      StrictMono j ∧
      (∀ i, j i ≤ m) ∧
      (∀ i, c (j i) ≠ 0) ∧
      (∀ i : Fin v, SignType.sign (c (j i.succ)) = -SignType.sign (c (j i.castSucc))) ∧
      (∀ i : Fin v, ∀ r, j i.castSucc ≤ r → r < j i.succ →
        c r = 0 ∨ SignType.sign (c r) = SignType.sign (c (j i.castSucc))) ∧
      SignType.sign (c (j (Fin.last v))) = SignType.sign (c m) := by
  classical
  intro v
  have hbuild :
      ∀ t ≤ v, ∃ j : Fin (t + 1) → ℕ,
        j 0 = 0 ∧
        StrictMono j ∧
        (∀ i, j i ≤ m) ∧
        (∀ i, c (j i) ≠ 0) ∧
        (coeffSlice c 0 (j (Fin.last t))).signVariations = t ∧
        (∀ i : Fin t, SignType.sign (c (j i.succ)) = -SignType.sign (c (j i.castSucc))) ∧
        (∀ i : Fin t, ∀ r, j i.castSucc ≤ r → r < j i.succ →
          c r = 0 ∨ SignType.sign (c r) = SignType.sign (c (j i.castSucc))) := by
    intro t
    induction t with
    | zero =>
      intro _
      refine ⟨fun _ ↦ 0, rfl, fun a b hab ↦ ?_, fun _ ↦ Nat.zero_le m, fun _ ↦ hc0, ?_,
        fun i ↦ Fin.elim0 i, fun i ↦ Fin.elim0 i⟩
      · omega
      · simp [coeffSlice_self]
    | succ t ih =>
      intro ht
      obtain ⟨j, hj0, hjmono, hjle, hjne, hjV, hjopp, hjmid⟩ := ih (Nat.le_of_succ_le ht)
      set p := j (Fin.last t)
      have hp_le : p ≤ m := hjle (Fin.last t)
      have hp_ne : c p ≠ 0 := hjne (Fin.last t)
      have hrem_pos : 0 < (coeffSlice c p m).signVariations := by
        have hsplit := coeffSlice_split_of_ne_zero c (Nat.zero_le p) hp_le hp_ne
        have : (coeffSlice c 0 m).signVariations = v := rfl
        omega
      have hex : ∃ r, p < r ∧ r ≤ m ∧ SignType.sign (c r) = -SignType.sign (c p) := by
        by_contra hnone
        push Not at hnone
        have hzero : (coeffSlice c p m).signVariations = 0 := by
          refine signVariations_coeffSlice_eq_zero_of_same_sign c hp_le
            (sign_ne_zero.mpr hp_ne) fun r hr1 hr2 ↦ ?_
          rcases hr1.eq_or_lt with rfl | hlt
          · exact Or.inr rfl
          · by_cases hcr : c r = 0
            · exact Or.inl hcr
            · refine Or.inr ?_
              have hne_opp := hnone r hlt hr2
              have hsr : SignType.sign (c r) ≠ 0 := sign_ne_zero.mpr hcr
              have hsp : SignType.sign (c p) ≠ 0 := sign_ne_zero.mpr hp_ne
              revert hsr hsp hne_opp
              cases SignType.sign (c r) <;> cases SignType.sign (c p) <;> decide
        omega
      let q := Nat.find hex
      have hq_spec : p < q ∧ q ≤ m ∧ SignType.sign (c q) = -SignType.sign (c p) :=
        Nat.find_spec hex
      have hq_min : ∀ r < q, ¬ (p < r ∧ r ≤ m ∧ SignType.sign (c r) = -SignType.sign (c p)) :=
        fun r hr ↦ Nat.find_min hex hr
      have hq_ne : c q ≠ 0 := by
        intro h0
        have := hq_spec.2.2
        rw [h0, sign_zero] at this
        have hsp := sign_ne_zero.mpr hp_ne
        revert hsp this
        cases SignType.sign (c p) <;> decide
      have hmid_new :
          ∀ r, p ≤ r → r < q → c r = 0 ∨ SignType.sign (c r) = SignType.sign (c p) := by
        intro r hr1 hr2
        rcases hr1.eq_or_lt with rfl | hlt
        · exact Or.inr rfl
        · by_cases hcr : c r = 0
          · exact Or.inl hcr
          · refine Or.inr ?_
            have hnot := hq_min r hr2
            have hne_opp : SignType.sign (c r) ≠ -SignType.sign (c p) :=
              fun heq ↦ hnot ⟨hlt, by omega, heq⟩
            have hsr := sign_ne_zero.mpr hcr
            have hsp := sign_ne_zero.mpr hp_ne
            revert hsr hsp hne_opp
            cases SignType.sign (c r) <;> cases SignType.sign (c p) <;> decide
      let j' : Fin (t + 2) → ℕ := Fin.snoc j q
      have hj'0 : j' 0 = 0 := by
        have : (0 : Fin (t + 2)) = (0 : Fin (t + 1)).castSucc := rfl
        rw [this]
        simp [j', hj0]
      have hj'mono : StrictMono j' := by
        intro a b
        revert a
        refine Fin.lastCases ?_ (fun b' ↦ ?_) b
        · intro a
          refine Fin.lastCases ?_ (fun a' ↦ ?_) a
          · intro hab
            exact absurd hab (lt_irrefl _)
          · intro _
            simp only [j', Fin.snoc_castSucc, Fin.snoc_last]
            exact lt_of_le_of_lt (hjmono.monotone (Fin.le_last a')) hq_spec.1
        · intro a
          refine Fin.lastCases ?_ (fun a' ↦ ?_) a
          · intro hab
            exact absurd hab (not_lt_of_ge (Fin.le_last _))
          · intro hab
            simp only [j', Fin.snoc_castSucc]
            exact hjmono (Fin.castSucc_lt_castSucc_iff.mp hab)
      have hj'le : ∀ i, j' i ≤ m := by
        intro i
        refine Fin.lastCases ?_ (fun i' ↦ ?_) i
        · simp [j', hq_spec.2.1]
        · simp [j', hjle i']
      have hj'ne : ∀ i, c (j' i) ≠ 0 := by
        intro i
        refine Fin.lastCases ?_ (fun i' ↦ ?_) i
        · simp [j', hq_ne]
        · simp [j', hjne i']
      have hj'V : (coeffSlice c 0 (j' (Fin.last (t + 1)))).signVariations = t + 1 := by
        simp only [j', Fin.snoc_last]
        rw [coeffSlice_split_of_ne_zero c (Nat.zero_le p) hq_spec.1.le hp_ne, hjV,
          signVariations_coeffSlice_eq_one_of_step c hq_spec.1 hp_ne hq_spec.2.2 hmid_new]
      refine ⟨j', hj'0, hj'mono, hj'le, hj'ne, hj'V, ?_, ?_⟩
      · intro i
        refine Fin.lastCases ?_ (fun i' ↦ ?_) i
        · have h1 : (Fin.last t).succ = Fin.last (t + 1) := rfl
          rw [h1]
          simp only [j', Fin.snoc_last, Fin.snoc_castSucc]
          exact hq_spec.2.2
        · have h1 : i'.castSucc.succ = i'.succ.castSucc := rfl
          rw [h1]
          simp only [j', Fin.snoc_castSucc]
          exact hjopp i'
      · intro i r
        refine Fin.lastCases ?_ (fun i' ↦ ?_) i
        · intro hr1 hr2
          have h1 : (Fin.last t).succ = Fin.last (t + 1) := rfl
          rw [h1] at hr2
          simp only [j', Fin.snoc_last, Fin.snoc_castSucc] at hr1 hr2 ⊢
          exact hmid_new r hr1 hr2
        · intro hr1 hr2
          have h1 : i'.castSucc.succ = i'.succ.castSucc := rfl
          rw [h1] at hr2
          simp only [j', Fin.snoc_castSucc] at hr1 hr2 ⊢
          exact hjmid i' r hr1 hr2
  obtain ⟨j, hj0, hjmono, hjle, hjne, hjV, hjopp, hjmid⟩ := hbuild v le_rfl
  refine ⟨j, hj0, hjmono, hjle, hjne, hjopp, hjmid, ?_⟩
  have htail0 : (coeffSlice c (j (Fin.last v)) m).signVariations = 0 := by
    have hsplit := coeffSlice_split_of_ne_zero c (Nat.zero_le _) (hjle (Fin.last v))
      (hjne (Fin.last v))
    have hv_eq : (coeffSlice c 0 m).signVariations = v := rfl
    omega
  by_contra hne
  have hsp : SignType.sign (c (j (Fin.last v))) ≠ 0 := sign_ne_zero.mpr (hjne (Fin.last v))
  have hsm : SignType.sign (c m) ≠ 0 := sign_ne_zero.mpr hcm
  have hopp : SignType.sign (c (j (Fin.last v))) = -SignType.sign (c m) := by
    revert hsp hsm hne
    cases SignType.sign (c (j (Fin.last v))) <;> cases SignType.sign (c m) <;> decide
  have hodd : Odd (coeffSlice c (j (Fin.last v)) m).signVariations := by
    rw [coeffSlice_eq_ofFn]
    refine signVariations_odd_of_opp_endpoint_sign _ ?_ ?_ ?_
    · simpa using hjne (Fin.last v)
    · simpa [Nat.add_sub_of_le (hjle (Fin.last v))] using hcm
    · simpa [Nat.add_sub_of_le (hjle (Fin.last v))] using hopp
  rw [htail0] at hodd
  exact (Nat.not_odd_iff_even.mpr Even.zero) hodd

private lemma sign_sub_mul_of_same_opp_sign {x y lam : ℝ} (hlam : 0 < lam) (hy : y ≠ 0)
    (hx : x = 0 ∨ SignType.sign x = -SignType.sign y) :
    SignType.sign (x - lam * y) = -SignType.sign y := by
  rcases hy.lt_or_gt with hy_neg | hy_pos
  · rw [sign_neg hy_neg] at hx ⊢
    have hpos : 0 < x - lam * y := by
      rcases hx with rfl | hx_pos
      · nlinarith
      · have hx0 : 0 < x := sign_eq_one_iff.mp (by simpa using hx_pos)
        nlinarith
    rw [sign_pos hpos]
    rfl
  · rw [sign_pos hy_pos] at hx ⊢
    have hneg : x - lam * y < 0 := by
      rcases hx with rfl | hx_neg
      · nlinarith
      · have hx0 : x < 0 := sign_eq_neg_one_iff.mp hx_neg
        nlinarith
    rw [sign_neg hneg]

private lemma coeffSlice_sum_split (b : ℕ → ℝ) :
    ∀ {v : ℕ} (j : Fin (v + 1) → ℕ) (M : ℕ),
      j 0 = 0 → StrictMono j → j (Fin.last v) ≤ M → (∀ i, b (j i) ≠ 0) →
      (coeffSlice b 0 M).signVariations =
        (∑ i : Fin v, (coeffSlice b (j i.castSucc) (j i.succ)).signVariations) +
          (coeffSlice b (j (Fin.last v)) M).signVariations := by
  intro v
  induction v with
  | zero =>
    intro j M hj0 _ _ _
    simp [hj0]
  | succ v ih =>
    intro j M hj0 hjmono hjM hbne
    let j' : Fin (v + 1) → ℕ := fun i ↦ j i.castSucc
    have hj'0 : j' 0 = 0 := hj0
    have hj'mono : StrictMono j' := fun a b hab ↦ hjmono (Fin.castSucc_lt_castSucc_iff.mpr hab)
    have hsplit :
        (coeffSlice b 0 M).signVariations =
          (coeffSlice b 0 (j (Fin.last (v + 1)))).signVariations +
            (coeffSlice b (j (Fin.last (v + 1))) M).signVariations :=
      coeffSlice_split_of_ne_zero b (Nat.zero_le _) hjM (hbne (Fin.last (v + 1)))
    have hrec := ih j' (j (Fin.last (v + 1))) hj'0 hj'mono
      (hjmono.monotone (Fin.le_last _)) (fun i ↦ hbne i.castSucc)
    have hsum_eq :
        (∑ i : Fin v, (coeffSlice b (j' i.castSucc) (j' i.succ)).signVariations) =
          ∑ i : Fin v, (coeffSlice b (j i.castSucc.castSucc) (j i.castSucc.succ)).signVariations :=
      Finset.sum_congr rfl fun _ _ ↦ rfl
    have hlast : j' (Fin.last v) = j (Fin.last v).castSucc := rfl
    have hsucc : (Fin.last v).succ = Fin.last (v + 1) := rfl
    rw [hsplit, hrec, Fin.sum_univ_castSucc, hsum_eq, hlast, ← hsucc]

/-- **Gauss's sign-variation jump lemma**: if `h : ℝ[X]` satisfies `h(0) ≠ 0`, `λ > 0`, and
`n ≥ h.natDegree + 1`, then setting `ℓ(x) = (x - λ) h(x)` gives
`V_ℓ^{(n)}(0) = V_h^{(n)}(0) + 1 + ν` for some nonnegative even integer `ν`. -/
theorem lemma_descartes_gauss {h : ℝ[X]} (h0 : h.eval 0 ≠ 0) {lam : ℝ} (hlam : 0 < lam)
    {n : ℕ} (hn : h.natDegree + 1 ≤ n) :
    ∃ ν : ℕ, Even ν ∧
      ((X - C lam) * h).derivSignVariations n 0 = h.derivSignVariations n 0 + 1 + ν := by
  have hh_ne : h ≠ 0 := fun hzero ↦ h0 (by simp [hzero])
  set m := h.natDegree
  set ℓ : ℝ[X] := (X - C lam) * h
  have hℓ_deg : ℓ.natDegree = m + 1 := by
    rw [natDegree_mul (X_sub_C_ne_zero lam) hh_ne, natDegree_X_sub_C, add_comm]
  have hc0 : h.coeff 0 ≠ 0 := by simpa [coeff_zero_eq_eval_zero] using h0
  have hcm : h.coeff m ≠ 0 := by
    simpa [m, coeff_natDegree] using leadingCoeff_ne_zero.mpr hh_ne
  set c : ℕ → ℝ := fun k ↦ h.coeff k
  set b : ℕ → ℝ := fun k ↦ ℓ.coeff k
  set v := (coeffSlice c 0 m).signVariations
  obtain ⟨j, hj0, hjmono, hjle, hjne, hjopp, hjmid, hjlast⟩ :=
    exists_gauss_index_sequence c m hc0 hcm
  have hb0 : b 0 = -(lam * c 0) := by
    simp [b, ℓ, c]
  have hb_mid : ∀ k, 1 ≤ k → b k = c (k - 1) - lam * c k := by
    intro k hk
    cases k with
    | zero => omega
    | succ r =>
      simp [b, ℓ, c, coeff_X_sub_C_mul]
  have hbm1 : b (m + 1) = c m := by
    rw [hb_mid (m + 1) (Nat.succ_pos m), Nat.add_sub_cancel]
    have hzero : c (m + 1) = 0 := coeff_eq_zero_of_natDegree_lt (Nat.lt_succ_self m)
    simp [hzero]
  have hb_sign : ∀ i : Fin (v + 1), SignType.sign (b (j i)) = -SignType.sign (c (j i)) := by
    intro i
    refine Fin.cases ?_ (fun i' ↦ ?_) i
    · rw [hj0, hb0, Left.sign_neg, sign_mul, sign_pos hlam, one_mul]
    · have hj_pos : 1 ≤ j i'.succ := by
        have hlt : j 0 < j i'.succ := hjmono (Fin.succ_pos i')
        rw [hj0] at hlt
        exact hlt
      rw [hb_mid (j i'.succ) hj_pos]
      have hprev : j i'.castSucc ≤ j i'.succ - 1 := by
        have hlt : j i'.castSucc < j i'.succ := hjmono Fin.castSucc_lt_succ
        omega
      have hmid := hjmid i' (j i'.succ - 1) hprev (by omega)
      have hx :
          c (j i'.succ - 1) = 0 ∨
            SignType.sign (c (j i'.succ - 1)) = -SignType.sign (c (j i'.succ)) := by
        rcases hmid with hzero | hsame
        · exact Or.inl hzero
        · refine Or.inr ?_
          rw [hsame, hjopp i', neg_neg]
      exact sign_sub_mul_of_same_opp_sign hlam (hjne i'.succ) hx
  have hb_ne : ∀ i : Fin (v + 1), b (j i) ≠ 0 := by
    intro i
    apply sign_ne_zero.mp
    rw [hb_sign i]
    have hs : SignType.sign (c (j i)) ≠ 0 := sign_ne_zero.mpr (hjne i)
    revert hs
    cases SignType.sign (c (j i)) <;> decide
  have hblock_odd : ∀ i : Fin v,
      Odd (coeffSlice b (j i.castSucc) (j i.succ)).signVariations := by
    intro i
    have hle : j i.castSucc ≤ j i.succ := (hjmono Fin.castSucc_lt_succ).le
    rw [coeffSlice_eq_ofFn]
    refine signVariations_odd_of_opp_endpoint_sign _ ?_ ?_ ?_
    · simpa using hb_ne i.castSucc
    · simpa [Nat.add_sub_of_le hle] using hb_ne i.succ
    · simp only [Fin.val_zero, Nat.add_zero, Fin.val_last, Nat.add_sub_of_le hle]
      rw [hb_sign i.castSucc, hb_sign i.succ, hjopp i, neg_neg]
  have htail_odd : Odd (coeffSlice b (j (Fin.last v)) (m + 1)).signVariations := by
    have hle : j (Fin.last v) ≤ m + 1 := Nat.le_succ_of_le (hjle (Fin.last v))
    rw [coeffSlice_eq_ofFn]
    refine signVariations_odd_of_opp_endpoint_sign _ ?_ ?_ ?_
    · simpa using hb_ne (Fin.last v)
    · simpa [Nat.add_sub_of_le hle, hbm1] using hcm
    · simp only [Fin.val_zero, Nat.add_zero, Fin.val_last, Nat.add_sub_of_le hle, hbm1]
      rw [hb_sign (Fin.last v), hjlast]
  choose t ht using hblock_odd
  obtain ⟨tv, htv⟩ := htail_odd
  have hsplit := coeffSlice_sum_split b j (m + 1) hj0 hjmono
    (Nat.le_succ_of_le (hjle (Fin.last v))) hb_ne
  have hsum :
      (coeffSlice b 0 (m + 1)).signVariations =
        v + 1 + (2 * (∑ i : Fin v, t i) + 2 * tv) := by
    rw [hsplit, htv]
    have h1 :
        ∑ i : Fin v, (coeffSlice b (j i.castSucc) (j i.succ)).signVariations =
          ∑ i : Fin v, (2 * t i + 1) :=
      Finset.sum_congr rfl fun i _ ↦ ht i
    rw [h1, Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, smul_eq_mul, mul_one]
    omega
  have hVh : h.derivSignVariations n 0 = v := by
    rw [Polynomial.derivSignVariations_eq_of_natDegree_le le_rfl (by omega) 0,
      derivSignVariations_eq_taylor_coeff_list, Polynomial.taylor_zero, ← coeffSlice_zero]
  have hVℓ : ℓ.derivSignVariations n 0 = (coeffSlice b 0 (m + 1)).signVariations := by
    rw [Polynomial.derivSignVariations_eq_of_natDegree_le (by rw [hℓ_deg]) (by omega) 0,
      derivSignVariations_eq_taylor_coeff_list, Polynomial.taylor_zero, ← coeffSlice_zero]
  refine ⟨2 * (∑ i : Fin v, t i) + 2 * tv, ⟨(∑ i : Fin v, t i) + tv, by omega⟩, ?_⟩
  rw [hVℓ, hVh, hsum]

/-! ### 2. Iterated Gauss Sign-Variation Lemma (Lemma 4) -/

/-- **Iterated Gauss sign-variation lemma**: if `h : ℝ[X]` satisfies `h(0) ≠ 0`,
`lam : Fin k → ℝ` is a sequence of positive real numbers, and `n ≥ h.natDegree + k`, then
`f(x) = h(x) ∏_{i=1}^k (x - λ_i)` satisfies `V_f^{(n)}(0) = k + V_h^{(n)}(0) + ν` for some
nonnegative even integer `ν`. -/
theorem lemma_descartes_iterated {h : ℝ[X]} (h0 : h.eval 0 ≠ 0) {k : ℕ} (lam : Fin k → ℝ)
    (hlam : ∀ i, 0 < lam i) {n : ℕ} (hn : h.natDegree + k ≤ n) :
    ∃ ν : ℕ, Even ν ∧
      (h * ∏ i : Fin k, (X - C (lam i))).derivSignVariations n 0 =
        k + h.derivSignVariations n 0 + ν := by
  induction k generalizing n with
  | zero =>
    refine ⟨0, Even.zero, ?_⟩
    simp
  | succ k ih =>
    let lam' : Fin k → ℝ := fun i ↦ lam i.castSucc
    let h' : ℝ[X] := h * ∏ i : Fin k, (X - C (lam' i))
    have hh_ne : h ≠ 0 := fun hzero ↦ h0 (by simp [hzero])
    have hprod_monic : (∏ i : Fin k, (X - C (lam' i))).Monic :=
      monic_prod_of_monic _ _ fun i _ ↦ monic_X_sub_C (lam' i)
    have hprod_deg : (∏ i : Fin k, (X - C (lam' i))).natDegree = k := by
      rw [natDegree_prod_of_monic _ _ fun i _ ↦ monic_X_sub_C (lam' i)]
      simp
    have hh'_deg : h'.natDegree = h.natDegree + k := by
      rw [natDegree_mul hh_ne hprod_monic.ne_zero, hprod_deg]
    have hh'0 : h'.eval 0 ≠ 0 := by
      simp only [h', eval_mul, eval_prod, eval_sub, eval_X, eval_C, zero_sub]
      refine mul_ne_zero h0 (Finset.prod_ne_zero_iff.mpr fun i _ ↦ ?_)
      exact neg_ne_zero.mpr (hlam i.castSucc).ne'
    obtain ⟨ν₁, hν₁, hstep₁⟩ := ih (n := n) lam' (fun i ↦ hlam i.castSucc) (by omega)
    obtain ⟨ν₂, hν₂, hstep₂⟩ := lemma_descartes_gauss hh'0 (hlam (Fin.last k)) (n := n) (by omega)
    have hmul :
        h * ∏ i : Fin (k + 1), (X - C (lam i)) = (X - C (lam (Fin.last k))) * h' := by
      rw [Fin.prod_univ_castSucc]
      simp only [h', lam']
      ring
    refine ⟨ν₁ + ν₂, hν₁.add hν₂, ?_⟩
    rw [hmul, hstep₂, hstep₁]
    omega

end Papers.arxiv_2205_04249
