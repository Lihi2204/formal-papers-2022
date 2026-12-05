module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nayana Shibu Deepthi, "Super edge-magic
   total strength of some unicyclic graphs", arXiv:2212.05329, https://arxiv.org/abs/2212.05329v1.
   Public domain dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/),
   provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Papers.arxiv_2212_05329.Basic
public import Papers.arxiv_2212_05329.SwaminathanJeyanthi
public import Papers.arxiv_2212_05329.PairPlusOneDefs
public import Papers.arxiv_2212_05329.PairPlusOnePos

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Complementary `k = 0` Labeling, Theorem `\label{thm:3}`, and Examples 5–6 (`G(n; k, r)`)

This module formalizes the complementary `k = 0` super edge-magic total construction, the
combined Theorem `\label{thm:3}`, and Examples 5–6 (`G(5; 2, 1)` and `G(5; 2, 3)`) from
Section 4 of Nayana Shibu Deepthi, *Super edge-magic total strength of some
unicyclic graphs*, `arXiv:2212.05329` (`main.tex`, lines
951–1141). All results are proved under standard Lean axioms.

## Main declarations

All declarations live in `namespace Papers.arxiv_2212_05329`:

* `Papers.arxiv_2212_05329.pairBaseB`,
  `Papers.arxiv_2212_05329.pairBaseB_def`,
  `Papers.arxiv_2212_05329.pairUIdx`,
  `Papers.arxiv_2212_05329.pairUIdx_def`,
  `Papers.arxiv_2212_05329.pairVIdx`,
  `Papers.arxiv_2212_05329.pairVIdx_def`,
  `Papers.arxiv_2212_05329.pairCyc0`,
  `Papers.arxiv_2212_05329.pairCyc0_def`,
  `Papers.arxiv_2212_05329.pairShift`,
  `Papers.arxiv_2212_05329.pairShift_def`:
  auxiliary index and piecewise-shift parameters for the `k = 0` labeling.
* `Papers.arxiv_2212_05329.pairVertexLabelingZero`,
  `Papers.arxiv_2212_05329.pairVertexLabelingZero_def`,
  `Papers.arxiv_2212_05329.pairVertexLabelingZero_inl`,
  `Papers.arxiv_2212_05329.pairVertexLabelingZero_inr`,
  `Papers.arxiv_2212_05329.pairLabelingZero`,
  `Papers.arxiv_2212_05329.pairLabelingZero_def`,
  `Papers.arxiv_2212_05329.pairLabelingZero_inl`,
  `Papers.arxiv_2212_05329.isSuperEdgeMagicTotalWith_pairLabelingZero`:
  the complementary `k = 0` super edge-magic total labeling of `unicyclicPairGraph n 0 r` with
  magic constant `2 * n + 4 + (n + 3) / 2`.
* `Papers.arxiv_2212_05329.unicyclicPairGraph_isSuperEdgeMagicTotal`,
  `Papers.arxiv_2212_05329.superEdgeMagicTotalStrength_unicyclicPairGraph`:
  existence and exact super edge-magic total strength `2 * n * (k + 1) + 4 + (n + 3) / 2` of
  `G(n; k, r)` for all `k : ℕ`.
* `Papers.arxiv_2212_05329.superEdgeMagicTotalStrength_unicyclicPairGraph_five_two_one`,
  `Papers.arxiv_2212_05329.superEdgeMagicTotalStrength_unicyclicPairGraph_five_two_three`:
  Examples 5 and 6 (`sm(G(5; 2, 1)) = 38` and `sm(G(5; 2, 3)) = 38`).

## Source correspondence

Corresponds to `main.tex`, Section 4:

* Theorem `\label{thm:3}` (lines 951–1126):
  `Papers.arxiv_2212_05329.isSuperEdgeMagicTotalWith_pairLabelingZero`,
  `Papers.arxiv_2212_05329.unicyclicPairGraph_isSuperEdgeMagicTotal`,
  `Papers.arxiv_2212_05329.superEdgeMagicTotalStrength_unicyclicPairGraph`.
* Examples 5–6 (lines 1134–1141):
  `Papers.arxiv_2212_05329.superEdgeMagicTotalStrength_unicyclicPairGraph_five_two_one`,
  `Papers.arxiv_2212_05329.superEdgeMagicTotalStrength_unicyclicPairGraph_five_two_three`.
-/

public section

namespace Papers.arxiv_2212_05329

open SimpleGraph

/-! ### 4. Complementary `k = 0` Labeling and Theorem `\label{thm:3}` -/

section PairZeroAndTheorem

private lemma bijOn_of_mapsTo_of_surjOn_pair_zero {α : Type*} [Fintype α] {f : α → ℕ}
    {S : Finset ℕ} (hcard : Fintype.card α = S.card)
    (hmaps : ∀ x : α, f x ∈ S)
    (hsurj : ∀ m ∈ S, ∃ x : α, f x = m) :
    Set.BijOn f Set.univ (S : Set ℕ) := by
  have himg : Finset.univ.image f = S := by
    refine Finset.Subset.antisymm ?_ ?_
    · intro m hm; obtain ⟨x, _, rfl⟩ := Finset.mem_image.mp hm; exact hmaps x
    · intro m hm
      obtain ⟨x, hx⟩ := hsurj m hm
      exact Finset.mem_image.mpr ⟨x, Finset.mem_univ x, hx⟩
  have hinj : Set.InjOn f (Finset.univ : Finset α) :=
    Finset.card_image_iff.mp (by rw [himg, Finset.card_univ, hcard])
  exact ⟨fun x _ ↦ hmaps x, fun x₁ _ x₂ _ h ↦ hinj (Finset.mem_univ x₁) (Finset.mem_univ x₂) h,
    fun m hm ↦ let ⟨x, hx⟩ := hsurj m hm; ⟨x, Set.mem_univ x, hx⟩⟩

/-- Balanced base distance `b = min(r, n - r)` in the `k = 0` labeling. -/
def pairBaseB (n r : ℕ) : ℕ := if r ≤ (n - 1) / 2 then r else n - r

lemma pairBaseB_def (n r : ℕ) :
    pairBaseB n r = if r ≤ (n - 1) / 2 then r else n - r := by
  simp only [pairBaseB]

/-- Start index of the rotated cycle in the `k = 0` labeling. -/
def pairUIdx (n r : ℕ) : ℕ := if r ≤ (n - 1) / 2 then n - r - 1 else r - 1

lemma pairUIdx_def (n r : ℕ) :
    pairUIdx n r = if r ≤ (n - 1) / 2 then n - r - 1 else r - 1 := by
  simp only [pairUIdx]

/-- Second pendant index in the `k = 0` labeling. -/
def pairVIdx (n r : ℕ) : ℕ := if r ≤ (n - 1) / 2 then r - 1 else n - r - 1

lemma pairVIdx_def (n r : ℕ) :
    pairVIdx n r = if r ≤ (n - 1) / 2 then r - 1 else n - r - 1 := by
  simp only [pairVIdx]

/-- Base odd-cycle vertex labeling in the `k = 0` labeling. -/
def pairCyc0 (n j : ℕ) : ℕ :=
  if Even j then j / 2 + 1 else (n - 1) / 2 + 2 + j / 2

lemma pairCyc0_def (n j : ℕ) :
    pairCyc0 n j = if Even j then j / 2 + 1 else (n - 1) / 2 + 2 + j / 2 := by
  simp only [pairCyc0]

/-- Piecewise shift opening gaps at `s + 2` and `s + 3 + b`. -/
def pairShift (s b x : ℕ) : ℕ :=
  if x ≤ s + 1 then x else if x ≤ s + 1 + b then x + 1 else x + 2

lemma pairShift_def (s b x : ℕ) :
    pairShift s b x = if x ≤ s + 1 then x else if x ≤ s + 1 + b then x + 1 else x + 2 := by
  simp only [pairShift]

private lemma pairCyc0_even {n j : ℕ} (h : Even j) : pairCyc0 n j = j / 2 + 1 :=
  ite_eq_left h

private lemma pairCyc0_odd {n j : ℕ} (h : ¬Even j) :
    pairCyc0 n j = (n - 1) / 2 + 2 + j / 2 :=
  ite_eq_right h

private lemma pairCyc0_range {s j : ℕ} (hj : j < 2 * s + 1) :
    1 ≤ pairCyc0 (2 * s + 1) j ∧ pairCyc0 (2 * s + 1) j ≤ 2 * s + 1 := by
  by_cases he : Even j
  · rw [pairCyc0_even he]; omega
  · obtain ⟨a, ha⟩ := Nat.not_even_iff_odd.mp he
    rw [pairCyc0_odd he]; omega

private lemma pairShift_le {s b x : ℕ} (hx : x ≤ s + 1) : pairShift s b x = x :=
  ite_eq_left hx

private lemma pairShift_mid {s b x : ℕ} (hx1 : s + 1 < x) (hx2 : x ≤ s + 1 + b) :
    pairShift s b x = x + 1 := by
  unfold pairShift
  rw [ite_eq_right (by omega), ite_eq_left hx2]

private lemma pairShift_hi {s b x : ℕ} (hx : s + 1 + b < x) : pairShift s b x = x + 2 := by
  unfold pairShift
  rw [ite_eq_right (by omega), ite_eq_right (by omega)]

private lemma pairShift_range {s b x : ℕ} (hx1 : 1 ≤ x) (hx2 : x ≤ 2 * s + 1) :
    1 ≤ pairShift s b x ∧ pairShift s b x ≤ 2 * s + 3 := by
  by_cases h1 : x ≤ s + 1
  · rw [pairShift_le h1]; omega
  · by_cases h2 : x ≤ s + 1 + b
    · rw [pairShift_mid (by omega) h2]; omega
    · rw [pairShift_hi (by omega)]; omega

/-- Vertex labeling of `G(n; 0, r)` obtained by shifting an odd-cycle super edge-magic vertex
labeling at the two gaps `s + 2` and `s + 3 + b`. -/
def pairVertexLabelingZero (n r : ℕ) :
    (Fin n ⊕ Σ i : Fin n, Fin (kPair n 0 r i)) → ℕ
  | Sum.inl i => pairShift ((n - 1) / 2) (pairBaseB n r)
      (pairCyc0 n ((i.1 + n - pairUIdx n r) % n))
  | Sum.inr ⟨i, _⟩ =>
    if i.1 = pairUIdx n r then (n - 1) / 2 + 2 else (n - 1) / 2 + 3 + pairBaseB n r

lemma pairVertexLabelingZero_def (n r : ℕ) :
    pairVertexLabelingZero n r = fun
      | Sum.inl i => pairShift ((n - 1) / 2) (pairBaseB n r)
          (pairCyc0 n ((i.1 + n - pairUIdx n r) % n))
      | Sum.inr ⟨i, _⟩ =>
        if i.1 = pairUIdx n r then (n - 1) / 2 + 2 else (n - 1) / 2 + 3 + pairBaseB n r := by
  funext x; rcases x with i | ⟨i, j⟩ <;> simp only [pairVertexLabelingZero]

@[simp]
lemma pairVertexLabelingZero_inl (n r : ℕ) (i : Fin n) :
    pairVertexLabelingZero n r (Sum.inl i) =
      pairShift ((n - 1) / 2) (pairBaseB n r) (pairCyc0 n ((i.1 + n - pairUIdx n r) % n)) := by
  simp only [pairVertexLabelingZero]

@[simp]
lemma pairVertexLabelingZero_inr (n r : ℕ) (p : Σ i : Fin n, Fin (kPair n 0 r i)) :
    pairVertexLabelingZero n r (Sum.inr p) =
      if p.1.1 = pairUIdx n r then (n - 1) / 2 + 2 else (n - 1) / 2 + 3 + pairBaseB n r := by
  rcases p with ⟨i, j⟩
  simp only [pairVertexLabelingZero]

private lemma pairBaseB_bounds {s r : ℕ} (hs : 1 ≤ s) (hr1 : 1 ≤ r) (hrn : r < 2 * s + 1) :
    1 ≤ pairBaseB (2 * s + 1) r ∧ pairBaseB (2 * s + 1) r ≤ s := by
  unfold pairBaseB
  have hdiv : (2 * s + 1 - 1) / 2 = s := by omega
  rw [hdiv]
  split_ifs <;> omega

private lemma pairUIdx_VIdx_props {s r : ℕ} (hs : 1 ≤ s) (hodd : Odd r) (hr1 : 1 ≤ r)
    (hrn : r < 2 * s + 1) :
    pairUIdx (2 * s + 1) r < 2 * s + 1 ∧
      pairVIdx (2 * s + 1) r < 2 * s + 1 ∧
      pairUIdx (2 * s + 1) r ≠ pairVIdx (2 * s + 1) r ∧
      (pairVIdx (2 * s + 1) r + (2 * s + 1) - pairUIdx (2 * s + 1) r) % (2 * s + 1) =
        2 * pairBaseB (2 * s + 1) r ∧
      ∀ i : Fin (2 * s + 1),
        (i.1 + 1 = r ∨ i.1 + 1 = 2 * s + 1 - r) ↔
          (i.1 = pairUIdx (2 * s + 1) r ∨ i.1 = pairVIdx (2 * s + 1) r) := by
  have hne : r - 1 ≠ 2 * s + 1 - r - 1 :=
    Fin.val_ne_of_ne (pair_indices_ne ⟨s, rfl⟩ hodd hr1 hrn)
  unfold pairUIdx pairVIdx pairBaseB
  have hdiv : (2 * s + 1 - 1) / 2 = s := by omega
  rw [hdiv]
  by_cases hle : r ≤ s
  · rw [ite_eq_left hle, ite_eq_left hle, ite_eq_left hle]
    refine ⟨by omega, by omega, hne.symm, ?_, fun i ↦ ?_⟩
    · rw [show r - 1 + (2 * s + 1) - (2 * s + 1 - r - 1) = 2 * r by omega,
        Nat.mod_eq_of_lt (by omega)]
    · omega
  · rw [ite_eq_right hle, ite_eq_right hle, ite_eq_right hle]
    refine ⟨by omega, by omega, hne, ?_, fun i ↦ ?_⟩
    · rw [show 2 * s + 1 - r - 1 + (2 * s + 1) - (r - 1) = 2 * (2 * s + 1 - r) by omega,
        Nat.mod_eq_of_lt (by omega)]
    · omega

private lemma pairRot_offset {n u j : ℕ} (hu : u < n) (hj : j < n) :
    ((u + j) % n + n - u) % n = j := by
  by_cases hsum : u + j < n
  · rw [Nat.mod_eq_of_lt hsum, show u + j + n - u = j + n by omega, Nat.add_mod_right,
      Nat.mod_eq_of_lt hj]
  · have hu_lt : u + j - n < u := by omega
    rw [show u + j = (u + j - n) + n by omega, Nat.add_mod_right,
      Nat.mod_eq_of_lt (a := u + j - n) (hu_lt.trans hu),
      show u + j - n + n - u = j by omega, Nat.mod_eq_of_lt hj]

private lemma bijOn_pairVertexLabelingZero
    {n : ℕ} (hn : 3 ≤ n) (hodd : Odd n) {r : ℕ} (hr_odd : Odd r) (hr1 : 1 ≤ r) (hrn : r < n) :
    Set.BijOn (pairVertexLabelingZero n r) Set.univ (Set.Icc 1 (n + 2)) := by
  obtain ⟨s, rfl⟩ := hodd
  have hs : 1 ≤ s := by omega
  have hdiv : (2 * s + 1 - 1) / 2 = s := by omega
  obtain ⟨hu_lt, hv_lt, huv_ne, hv_rot, huv_iff⟩ := pairUIdx_VIdx_props hs hr_odd hr1 hrn
  obtain ⟨hb1, hbs⟩ := pairBaseB_bounds hs hr1 hrn
  let b := pairBaseB (2 * s + 1) r
  let u : Fin (2 * s + 1) := ⟨pairUIdx (2 * s + 1) r, hu_lt⟩
  let v : Fin (2 * s + 1) := ⟨pairVIdx (2 * s + 1) r, hv_lt⟩
  rw [← Finset.coe_Icc]
  refine bijOn_of_mapsTo_of_surjOn_pair_zero ?_ ?_ ?_
  · rw [← Nat.card_eq_fintype_card,
      card_vertex_unicyclicPairGraph ⟨s, rfl⟩ hr_odd hr1 hrn 0, Nat.card_Icc]
    omega
  · rintro (i | ⟨i, _⟩)
    · rw [Finset.mem_Icc, pairVertexLabelingZero_inl, hdiv]
      have hmod : (i.1 + (2 * s + 1) - pairUIdx (2 * s + 1) r) % (2 * s + 1) < 2 * s + 1 :=
        Nat.mod_lt _ (by omega)
      have hcyc := pairCyc0_range hmod
      have hsh := pairShift_range (b := pairBaseB (2 * s + 1) r) hcyc.1 hcyc.2
      omega
    · rw [Finset.mem_Icc, pairVertexLabelingZero_inr, hdiv]
      dsimp only; split_ifs <;> omega
  · intro x hx; rw [Finset.mem_Icc] at hx
    by_cases hx1 : x ≤ s + 1
    · let j := 2 * (x - 1)
      have hj_lt : j < 2 * s + 1 := by omega
      refine ⟨Sum.inl ⟨(u.1 + j) % (2 * s + 1), Nat.mod_lt _ (by omega)⟩, ?_⟩
      rw [pairVertexLabelingZero_inl, hdiv, pairRot_offset hu_lt hj_lt,
        pairCyc0_even ⟨x - 1, by dsimp [j]; ring⟩, pairShift_le (by dsimp [j]; omega)]
      dsimp [j]; omega
    · by_cases hx2 : x = s + 2
      · have hj : 0 < kPair (2 * s + 1) 0 r u := by
          rw [kPair_apply_mem ((huv_iff u).mpr (Or.inl rfl))]; omega
        refine ⟨Sum.inr ⟨u, ⟨0, hj⟩⟩, ?_⟩
        rw [pairVertexLabelingZero_inr, hdiv, ite_eq_left rfl, hx2]
      · by_cases hx3 : x ≤ s + 2 + b
        · let j := 2 * (x - (s + 3)) + 1
          have hj_lt : j < 2 * s + 1 := by omega
          refine ⟨Sum.inl ⟨(u.1 + j) % (2 * s + 1), Nat.mod_lt _ (by omega)⟩, ?_⟩
          rw [pairVertexLabelingZero_inl, hdiv, pairRot_offset hu_lt hj_lt,
            pairCyc0_odd (Nat.not_even_iff_odd.mpr ⟨x - (s + 3), rfl⟩), hdiv,
            pairShift_mid (by omega) (by omega)]
          omega
        · by_cases hx4 : x = s + 3 + b
          · have hj : 0 < kPair (2 * s + 1) 0 r v := by
              rw [kPair_apply_mem ((huv_iff v).mpr (Or.inr rfl))]; omega
            refine ⟨Sum.inr ⟨v, ⟨0, hj⟩⟩, ?_⟩
            rw [pairVertexLabelingZero_inr, hdiv, ite_eq_right (fun h ↦ huv_ne h.symm), hx4]
          · let j := 2 * (x - (s + 4)) + 1
            have hj_lt : j < 2 * s + 1 := by omega
            refine ⟨Sum.inl ⟨(u.1 + j) % (2 * s + 1), Nat.mod_lt _ (by omega)⟩, ?_⟩
            rw [pairVertexLabelingZero_inl, hdiv, pairRot_offset hu_lt hj_lt,
              pairCyc0_odd (Nat.not_even_iff_odd.mpr ⟨x - (s + 4), rfl⟩), hdiv,
              pairShift_hi (by omega)]
            omega

private lemma pairZero_edge_inl_rot {s r : ℕ} (hs : 1 ≤ s) (hr_odd : Odd r) (hr1 : 1 ≤ r)
    (hrn : r < 2 * s + 1) (j : Fin (2 * s + 1)) :
    let u : Fin (2 * s + 1) :=
      ⟨pairUIdx (2 * s + 1) r, (pairUIdx_VIdx_props hs hr_odd hr1 hrn).1⟩
    edgeVertexSum (pairVertexLabelingZero (2 * s + 1) r)
        (unicyclicEdgeEquiv (by omega : 3 ≤ 2 * s + 1) (kPair (2 * s + 1) 0 r)
          (Sum.inl (u + j))).1 =
      if j.1 = 2 * s then s + 2
      else s + 4 + j.1 + (if j.1 / 2 < pairBaseB (2 * s + 1) r then 0 else 1) := by
  intro u
  have hu_lt : u.1 < 2 * s + 1 := u.isLt
  have hdiv : (2 * s + 1 - 1) / 2 = s := by omega
  have hrot_step : ((u + j + 1).1 + (2 * s + 1) - u.1) % (2 * s + 1) = (j + 1).1 := by
    have hadd : u + j + 1 = u + (j + 1) := add_assoc u j 1
    rw [hadd]
    have hj_add : (u + (j + 1)).1 = (u.1 + (j + 1).1) % (2 * s + 1) := by simp [Fin.val_add]
    rw [hj_add]
    exact pairRot_offset hu_lt (j + 1).isLt
  have h0' : (u + j).1 = (u.1 + j.1) % (2 * s + 1) := by simp [Fin.val_add]
  rw [edgeVertexSum_unicyclicEdgeEquiv_inl, pairVertexLabelingZero_inl,
    pairVertexLabelingZero_inl, hdiv, hrot_step, h0', pairRot_offset hu_lt j.isLt]
  by_cases hj : j.1 = 2 * s
  · have hj1 : (j + 1).1 = 0 := by simp [Fin.val_add, hj]
    rw [ite_eq_left hj, hj, hj1, pairCyc0_even (even_two_mul s), pairCyc0_even ⟨0, rfl⟩,
      pairShift_le (by omega), pairShift_le (by omega)]
    omega
  · rw [ite_eq_right hj]
    have hj_lt : j.1 < 2 * s := by have := j.isLt; omega
    have hj1 : (j + 1).1 = j.1 + 1 := by
      rw [Fin.val_add, Fin.val_one', Nat.mod_eq_of_lt (by omega : 1 < 2 * s + 1),
        Nat.mod_eq_of_lt (by omega)]
    rw [hj1]
    by_cases he : Even j.1
    · obtain ⟨a, ha⟩ := he
      have ha_lt : a < s := by omega
      have ho : ¬Even (j.1 + 1) := Nat.not_even_iff_odd.mpr ⟨a, by omega⟩
      rw [pairCyc0_even ⟨a, ha⟩, pairCyc0_odd ho, hdiv,
        show j.1 / 2 = a by omega, show (j.1 + 1) / 2 = a by omega,
        pairShift_le (by omega)]
      by_cases hlt : a < pairBaseB (2 * s + 1) r
      · rw [pairShift_mid (by omega) (by omega), ite_eq_left (by omega)]; omega
      · rw [pairShift_hi (by omega), ite_eq_right (by omega)]; omega
    · obtain ⟨a, ha⟩ := Nat.not_even_iff_odd.mp he
      have ha_lt : a < s := by omega
      have he1 : Even (j.1 + 1) := ⟨a + 1, by omega⟩
      rw [pairCyc0_odd he, pairCyc0_even he1, hdiv,
        show j.1 / 2 = a by omega, show (j.1 + 1) / 2 = a + 1 by omega,
        pairShift_le (x := a + 1 + 1) (by omega)]
      by_cases hlt : a < pairBaseB (2 * s + 1) r
      · rw [pairShift_mid (by omega) (by omega), ite_eq_left (by omega)]; omega
      · rw [pairShift_hi (by omega), ite_eq_right (by omega)]; omega

private lemma bijOn_edgeVertexSum_pairVertexLabelingZero
    {n : ℕ} (hn : 3 ≤ n) (hodd : Odd n) {r : ℕ} (hr_odd : Odd r) (hr1 : 1 ≤ r) (hrn : r < n) :
    Set.BijOn
      (fun e : (unicyclicPairGraph n 0 r).edgeSet ↦
        edgeVertexSum (pairVertexLabelingZero n r) e.1)
      Set.univ
      (Set.Ico ((n + 3) / 2) ((n + 3) / 2 + (n + 2))) := by
  obtain ⟨s, rfl⟩ := hodd
  have hs : 1 ≤ s := by omega
  have hdiv : (2 * s + 1 - 1) / 2 = s := by omega
  obtain ⟨hu_lt, hv_lt, huv_ne, hv_rot, huv_iff⟩ := pairUIdx_VIdx_props hs hr_odd hr1 hrn
  obtain ⟨hb1, hbs⟩ := pairBaseB_bounds hs hr1 hrn
  let b := pairBaseB (2 * s + 1) r
  let u : Fin (2 * s + 1) := ⟨pairUIdx (2 * s + 1) r, hu_lt⟩
  let v : Fin (2 * s + 1) := ⟨pairVIdx (2 * s + 1) r, hv_lt⟩
  let eEquiv := unicyclicEdgeEquiv hn (kPair (2 * s + 1) 0 r)
  let S₀ := s + 2
  have hS₀ : (2 * s + 1 + 3) / 2 = S₀ := by omega
  rw [hS₀]
  let g : (Fin (2 * s + 1) ⊕ Σ i : Fin (2 * s + 1), Fin (kPair (2 * s + 1) 0 r i)) → ℕ :=
    fun x ↦ edgeVertexSum (pairVertexLabelingZero (2 * s + 1) r) (eEquiv x).1
  have hg_bij : Set.BijOn g Set.univ (Set.Ico S₀ (S₀ + (2 * s + 3))) := by
    rw [← Finset.coe_Ico]
    refine bijOn_of_mapsTo_of_surjOn_pair_zero ?_ ?_ ?_
    · rw [← Nat.card_eq_fintype_card,
        card_vertex_unicyclicPairGraph ⟨s, rfl⟩ hr_odd hr1 hrn 0, Nat.card_Ico]
      omega
    · rintro (i | ⟨i, j⟩)
      · rw [Finset.mem_Ico]; dsimp only [g, eEquiv]
        let j := i - u
        have hij : u + j = i := add_sub_cancel u i
        rw [← hij, pairZero_edge_inl_rot hs hr_odd hr1 hrn j]
        dsimp only [S₀]
        have hj_lt := j.isLt
        split_ifs <;> omega
      · rw [Finset.mem_Ico]; dsimp only [g, eEquiv]
        rw [edgeVertexSum_unicyclicEdgeEquiv_inr, pairVertexLabelingZero_inl,
          pairVertexLabelingZero_inr, hdiv]
        have hmem : i.1 + 1 = r ∨ i.1 + 1 = 2 * s + 1 - r := by
          by_contra hnot
          have h0 := Nat.lt_of_lt_of_eq j.isLt (kPair_apply_not_mem hnot)
          omega
        rcases (huv_iff i).mp hmem with hiu | hiv
        · rw [hiu, ite_eq_left rfl,
            show (pairUIdx (2 * s + 1) r + (2 * s + 1) - pairUIdx (2 * s + 1) r) % (2 * s + 1) =
              0 by rw [Nat.add_sub_cancel_left, Nat.mod_self],
            pairCyc0_even ⟨0, rfl⟩, pairShift_le (by omega)]
          dsimp only [S₀]; omega
        · have hne : i.1 ≠ pairUIdx (2 * s + 1) r := fun h ↦ huv_ne (h.symm.trans hiv)
          have hrot_v :
              (i.1 + (2 * s + 1) - pairUIdx (2 * s + 1) r) % (2 * s + 1) = 2 * b := by
            rw [hiv]; exact hv_rot
          rw [ite_eq_right hne, hrot_v, pairCyc0_even (even_two_mul b),
            show 2 * b / 2 = b by omega, pairShift_le (by omega)]
          dsimp only [S₀, b]; omega
    · intro m hm; rw [Finset.mem_Ico] at hm
      by_cases hm0 : m = S₀
      · refine ⟨Sum.inl (u + ⟨2 * s, by omega⟩), ?_⟩
        dsimp only [g, eEquiv]
        rw [pairZero_edge_inl_rot hs hr_odd hr1 hrn ⟨2 * s, by omega⟩, ite_eq_left rfl, hm0]
      · by_cases hm1 : m = S₀ + 1
        · have hj : 0 < kPair (2 * s + 1) 0 r u := by
            rw [kPair_apply_mem ((huv_iff u).mpr (Or.inl rfl))]; omega
          refine ⟨Sum.inr ⟨u, ⟨0, hj⟩⟩, ?_⟩
          dsimp only [g, eEquiv]
          rw [edgeVertexSum_unicyclicEdgeEquiv_inr, pairVertexLabelingZero_inl,
            pairVertexLabelingZero_inr, hdiv, ite_eq_left rfl]
          have hrot0 : (u.1 + (2 * s + 1) - pairUIdx (2 * s + 1) r) % (2 * s + 1) = 0 := by
            dsimp [u]; rw [Nat.add_sub_cancel_left, Nat.mod_self]
          rw [hrot0, pairCyc0_even ⟨0, rfl⟩, pairShift_le (by omega)]
          dsimp only [S₀] at hm1; omega
        · by_cases hm2 : m ≤ s + 2 * b + 3
          · let j : Fin (2 * s + 1) := ⟨m - (s + 4), by dsimp only [S₀] at hm0 hm1; omega⟩
            refine ⟨Sum.inl (u + j), ?_⟩
            dsimp only [g, eEquiv]
            rw [pairZero_edge_inl_rot hs hr_odd hr1 hrn j,
              ite_eq_right (by dsimp [j, S₀] at hm0 hm1 ⊢; omega),
              ite_eq_left (by dsimp [j, S₀, b] at hm0 hm1 ⊢; omega)]
            dsimp only [j, S₀] at hm0 hm1 ⊢; omega
          · by_cases hm3 : m = s + 2 * b + 4
            · have hj : 0 < kPair (2 * s + 1) 0 r v := by
                rw [kPair_apply_mem ((huv_iff v).mpr (Or.inr rfl))]; omega
              refine ⟨Sum.inr ⟨v, ⟨0, hj⟩⟩, ?_⟩
              dsimp only [g, eEquiv]
              rw [edgeVertexSum_unicyclicEdgeEquiv_inr, pairVertexLabelingZero_inl,
                pairVertexLabelingZero_inr, hdiv, ite_eq_right (fun h ↦ huv_ne h.symm)]
              have hv_rot' :
                  (v.1 + (2 * s + 1) - pairUIdx (2 * s + 1) r) % (2 * s + 1) = 2 * b := hv_rot
              rw [hv_rot', pairCyc0_even (even_two_mul b), show 2 * b / 2 = b by omega,
                pairShift_le (by omega)]
              dsimp only [b] at hm3 ⊢; omega
            · let j : Fin (2 * s + 1) := ⟨m - (s + 5), by dsimp only [S₀] at hm; omega⟩
              refine ⟨Sum.inl (u + j), ?_⟩
              dsimp only [g, eEquiv]
              rw [pairZero_edge_inl_rot hs hr_odd hr1 hrn j,
                ite_eq_right (by dsimp [j, S₀] at hm ⊢; omega),
                ite_eq_right (by dsimp [j, b] at hm2 hm3 ⊢; omega)]
              dsimp only [j, b] at hm2 hm3 ⊢; omega
  have hcomp : (fun e : (unicyclicPairGraph (2 * s + 1) 0 r).edgeSet ↦
      edgeVertexSum (pairVertexLabelingZero (2 * s + 1) r) e.1) = g ∘ eEquiv.symm := by
    ext e; simp [g]
  rw [hcomp]
  exact hg_bij.comp eEquiv.symm.bijective.bijOn_univ

/-- The complementary `k = 0` super edge-magic total labeling of `unicyclicPairGraph n 0 r`. -/
noncomputable def pairLabelingZero (n r : ℕ) :
    (Fin n ⊕ Σ i : Fin n, Fin (kPair n 0 r i)) ⊕ (unicyclicPairGraph n 0 r).edgeSet → ℕ :=
  (unicyclicPairGraph n 0 r).superEdgeMagicExtend
    (pairVertexLabelingZero n r) ((n + 3) / 2)

lemma pairLabelingZero_def (n r : ℕ) :
    pairLabelingZero n r =
      (unicyclicPairGraph n 0 r).superEdgeMagicExtend
        (pairVertexLabelingZero n r) ((n + 3) / 2) := by
  simp only [pairLabelingZero]

@[simp]
lemma pairLabelingZero_inl (n r : ℕ) (v : Fin n ⊕ Σ i : Fin n, Fin (kPair n 0 r i)) :
    pairLabelingZero n r (Sum.inl v) = pairVertexLabelingZero n r v := by
  simp only [pairLabelingZero, superEdgeMagicExtend_inl]

/-- For odd `n ≥ 3` and odd `1 ≤ r < n`, `pairLabelingZero n r` is a super edge-magic total
labeling of `unicyclicPairGraph n 0 r` with magic constant `2 * n + 4 + (n + 3) / 2`. -/
theorem isSuperEdgeMagicTotalWith_pairLabelingZero
    {n : ℕ} (hn : 3 ≤ n) (hodd : Odd n) {r : ℕ} (hr_odd : Odd r) (hr1 : 1 ≤ r) (hrn : r < n) :
    (unicyclicPairGraph n 0 r).IsSuperEdgeMagicTotalWith
      (pairLabelingZero n r) (2 * n + 4 + (n + 3) / 2) := by
  have hfV := bijOn_pairVertexLabelingZero hn hodd hr_odd hr1 hrn
  rw [show n + 2 = n * (0 + 1) + 2 by ring,
    ← card_vertex_unicyclicPairGraph hodd hr_odd hr1 hrn 0] at hfV
  have hbijE := bijOn_edgeVertexSum_pairVertexLabelingZero hn hodd hr_odd hr1 hrn
  rw [show n + 2 = n * (0 + 1) + 2 by ring,
    ← edgeSet_ncard_unicyclicPairGraph hn hodd hr_odd hr1 hrn 0] at hbijE
  have hext := isSuperEdgeMagicTotalWith_superEdgeMagicExtend hfV hbijE
  have hc_eq :
      Nat.card (Fin n ⊕ Σ i : Fin n, Fin (kPair n 0 r i)) +
          (unicyclicPairGraph n 0 r).edgeSet.ncard + (n + 3) / 2 =
        2 * n + 4 + (n + 3) / 2 := by
    rw [card_vertex_unicyclicPairGraph hodd hr_odd hr1 hrn 0,
      edgeSet_ncard_unicyclicPairGraph hn hodd hr_odd hr1 hrn 0]
    ring
  rwa [hc_eq] at hext

/-- Every unicyclic graph `unicyclicPairGraph n k r` on an odd cycle `n ≥ 3` is super edge-magic
total. -/
theorem unicyclicPairGraph_isSuperEdgeMagicTotal
    {n : ℕ} (hn : 3 ≤ n) (hodd : Odd n) (k r : ℕ) :
    (unicyclicPairGraph n k r).IsSuperEdgeMagicTotal :=
  unicyclicPendantGraph_isSuperEdgeMagicTotal hn hodd (kPair n k r)

/-- Exact super edge-magic total strength of `G(n; k, r)`: for odd `n ≥ 3`, odd `1 ≤ r < n`, and
all `k : ℕ`, `sm(G(n; k, r)) = 2 * n * (k + 1) + 4 + (n + 3) / 2`. -/
theorem superEdgeMagicTotalStrength_unicyclicPairGraph
    {n : ℕ} (hn : 3 ≤ n) (hodd : Odd n) (k : ℕ) {r : ℕ} (hr_odd : Odd r)
    (hr1 : 1 ≤ r) (hrn : r < n) :
    (unicyclicPairGraph n k r).superEdgeMagicTotalStrength =
      ((2 * n * (k + 1) + 4 + (n + 3) / 2 : ℕ) : ℕ∞) := by
  have hne := edgeSet_nonempty_unicyclicPendantGraph hn (kPair n k r)
  have hub :
      (unicyclicPairGraph n k r).superEdgeMagicTotalStrength ≤
        ((2 * n * (k + 1) + 4 + (n + 3) / 2 : ℕ) : ℕ∞) := by
    rcases Nat.eq_zero_or_pos k with rfl | hk1
    · simpa using superEdgeMagicTotalStrength_le_of_isSuperEdgeMagicTotalWith hne
        (isSuperEdgeMagicTotalWith_pairLabelingZero hn hodd hr_odd hr1 hrn)
    · exact superEdgeMagicTotalStrength_le_of_isSuperEdgeMagicTotalWith hne
        (isSuperEdgeMagicTotalWith_pairLabelingPos hn hodd hk1 hr_odd hr1 hrn)
  refine le_antisymm hub ?_
  rw [le_superEdgeMagicTotalStrength_iff]
  intro _ g c' hg
  exact Nat.cast_le.mpr
    (le_magicConstant_of_isSuperEdgeMagicTotalWith_unicyclicPairGraph hn hodd hr_odd hr1 hrn k hg)

end PairZeroAndTheorem

/-! ### 5. Concrete Examples (`G(5; 2, 1)` and `G(5; 2, 3)`) -/

section PairExamples

/-- Concrete strength evaluation `sm(G(5; 2, 1)) = 38`. -/
theorem superEdgeMagicTotalStrength_unicyclicPairGraph_five_two_one :
    (unicyclicPairGraph 5 2 1).superEdgeMagicTotalStrength = 38 := by
  have h := superEdgeMagicTotalStrength_unicyclicPairGraph (n := 5) (k := 2) (r := 1)
    (by decide) ⟨2, rfl⟩ ⟨0, rfl⟩ (by decide) (by decide)
  norm_num at h
  exact h

/-- Concrete strength evaluation `sm(G(5; 2, 3)) = 38`. -/
theorem superEdgeMagicTotalStrength_unicyclicPairGraph_five_two_three :
    (unicyclicPairGraph 5 2 3).superEdgeMagicTotalStrength = 38 := by
  have h := superEdgeMagicTotalStrength_unicyclicPairGraph (n := 5) (k := 2) (r := 3)
    (by decide) ⟨2, rfl⟩ ⟨1, rfl⟩ (by decide) (by decide)
  norm_num at h
  exact h

end PairExamples

end Papers.arxiv_2212_05329
