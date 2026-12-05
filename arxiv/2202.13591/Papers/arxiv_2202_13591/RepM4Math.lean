module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tooru Akagi, Kouta Okabe, Takuya Mieno,
   Yuto Nakashima, Shunsuke Inenaga, "Minimal Absent Words on Run-Length Encoded Strings",
   arXiv:2202.13591, https://arxiv.org/abs/2202.13591. Original paper copyright (c) 2022 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2202_13591.RepM4Graph
public import Papers.arxiv_2202_13591.WordRAMUtil

import Mathlib.Data.Finset.Sort

/-!
# Section 5.4: Sorted Graph Tables, Quadruple Enumeration, and `O(m)` Bounds for `ℳ₄`

This module builds the canonical sorted non-sentinel tables (`m4ActiveBridges`, `m4VLReal`,
`m4VRReal`, `m4RowAdj`, `m4RightRunPos`), the Algorithm 1 quadruple list `d4Quads`, and the
`O(𝒳) ⊆ O(m)` size bounds needed for **Lemma 17** (`RepM4.lean`).

## Main definitions

- `m4ActiveBridges`, `m4VLReal`, `m4VRReal`, `m4RowAdj`, `m4RightRunPos`: sorted tables for
  each active bridge `w₀` (in non-decreasing exponent order, matching `main.tex:878`).
- `m4RowQuads`, `d4GraphQuads`, `d4Quads`: canonical quadruple list matching Algorithm 1.

## Main results

- `m4RightRunPos_spec`: `r = rleSize w₀ + 1` quadruple decoding to `extendBridge4`.
- `d4Quads_represents`: `RepresentsMawSet S (M4 S) (d4Quads S)`.
- `XVal_le_six_mul`, `length_m4ActiveBridges_le`, `sum_m4VLReal_le`, `sum_m4VRReal_le`,
  `sum_m4RowAdj_le`: `O(m)` bounds for `𝒟₄`.
-/

public section

namespace Papers.arxiv_2202_13591

/-! ### Canonical sorted tables and quadruple encoding for Lemma 17 -/

/-- Decidable total order on `Fin σ × ℕ` sorting in non-decreasing exponent (`Prod.snd`) order,
breaking ties by character value (`main.tex:878`). -/
def m4VLLe {σ : ℕ} (p q : Fin σ × ℕ) : Prop :=
  p.2 < q.2 ∨ (p.2 = q.2 ∧ p.1.val ≤ q.1.val)

instance {σ : ℕ} : DecidableRel (@m4VLLe σ) := fun p q =>
  inferInstanceAs (Decidable (p.2 < q.2 ∨ (p.2 = q.2 ∧ p.1.val ≤ q.1.val)))

instance {σ : ℕ} : IsTrans (Fin σ × ℕ) m4VLLe :=
  ⟨fun _ _ _ h1 h2 => by
    rcases h1 with h1 | ⟨h1a, h1b⟩ <;> rcases h2 with h2 | ⟨h2a, h2b⟩
    · exact Or.inl (by omega)
    · exact Or.inl (by omega)
    · exact Or.inl (by omega)
    · exact Or.inr ⟨by omega, by omega⟩⟩

instance {σ : ℕ} : Std.Antisymm (@m4VLLe σ) :=
  ⟨fun p q h1 h2 => by
    rcases h1 with h1 | ⟨h1a, h1b⟩ <;> rcases h2 with h2 | ⟨h2a, h2b⟩
    · omega
    · omega
    · omega
    · exact Prod.ext (Fin.ext (by omega)) h1a⟩

instance {σ : ℕ} : Std.Total (@m4VLLe σ) :=
  ⟨fun p q => by
    by_cases h : p.2 < q.2
    · exact Or.inl (Or.inl h)
    · by_cases h' : q.2 < p.2
      · exact Or.inr (Or.inl h')
      · by_cases hc : p.1.val ≤ q.1.val
        · exact Or.inl (Or.inr ⟨by omega, hc⟩)
        · exact Or.inr (Or.inr ⟨by omega, by omega⟩)⟩

/-- Decidable total order on `ℕ × Fin σ` sorting in non-decreasing exponent (`Prod.fst`) order,
breaking ties by character value (`main.tex:878`). -/
def m4VRLe {σ : ℕ} (p q : ℕ × Fin σ) : Prop :=
  p.1 < q.1 ∨ (p.1 = q.1 ∧ p.2.val ≤ q.2.val)

instance {σ : ℕ} : DecidableRel (@m4VRLe σ) := fun p q =>
  inferInstanceAs (Decidable (p.1 < q.1 ∨ (p.1 = q.1 ∧ p.2.val ≤ q.2.val)))

instance {σ : ℕ} : IsTrans (ℕ × Fin σ) m4VRLe :=
  ⟨fun _ _ _ h1 h2 => by
    rcases h1 with h1 | ⟨h1a, h1b⟩ <;> rcases h2 with h2 | ⟨h2a, h2b⟩
    · exact Or.inl (by omega)
    · exact Or.inl (by omega)
    · exact Or.inl (by omega)
    · exact Or.inr ⟨by omega, by omega⟩⟩

instance {σ : ℕ} : Std.Antisymm (@m4VRLe σ) :=
  ⟨fun p q h1 h2 => by
    rcases h1 with h1 | ⟨h1a, h1b⟩ <;> rcases h2 with h2 | ⟨h2a, h2b⟩
    · omega
    · omega
    · omega
    · exact Prod.ext h1a (Fin.ext (by omega))⟩

instance {σ : ℕ} : Std.Total (@m4VRLe σ) :=
  ⟨fun p q => by
    by_cases h : p.1 < q.1
    · exact Or.inl (Or.inl h)
    · by_cases h' : q.1 < p.1
      · exact Or.inr (Or.inl h')
      · by_cases hc : p.2.val ≤ q.2.val
        · exact Or.inl (Or.inr ⟨by omega, hc⟩)
        · exact Or.inr (Or.inr ⟨by omega, by omega⟩)⟩

/-- Unwraps `List (Option α)` to `Option (List α)` (`some w₀` iff no `none` occurs). -/
def unwrapOptList {α : Type*} : List (Option α) → Option (List α)
  | [] => some []
  | none :: _ => none
  | some a :: rest => (unwrapOptList rest).map (a :: ·)

private theorem unwrapOptList_eq_some_iff {α : Type*} {w : List (Option α)} {w₀ : List α} :
    unwrapOptList w = some w₀ ↔ w = w₀.map some := by
  induction w generalizing w₀ with
  | nil => cases w₀ <;> simp [unwrapOptList]
  | cons x xs ih =>
    cases x with
    | none => cases w₀ <;> simp [unwrapOptList]
    | some a =>
      cases w₀ with
      | nil => simp [unwrapOptList]
      | cons b bs =>
        simp only [unwrapOptList, Option.map_eq_some_iff, List.map_cons, List.cons.injEq,
          Option.some.injEq]
        constructor
        · rintro ⟨ys, hys, rfl, rfl⟩; exact ⟨rfl, ih.mp hys⟩
        · rintro ⟨rfl, hrest⟩; exact ⟨bs, ih.mpr hrest, rfl, rfl⟩

/-- Finset of sentinel-free bridges `w₀` with `w₀.map some ∈ WSet S` and `|K(w₀.map some)| ≥ 2`. -/
noncomputable def m4ActiveBridgeFinset {σ : ℕ} (S : List (Fin σ)) : Finset (List (Fin σ)) :=
  (((WSet S).filter fun w => 2 ≤ (K1 S w).card).toList.filterMap unwrapOptList).toFinset

/-- Nodup list of active sentinel-free bridges `w₀` for `𝒟₄`. -/
noncomputable def m4ActiveBridges {σ : ℕ} (S : List (Fin σ)) : List (List (Fin σ)) :=
  (m4ActiveBridgeFinset S).toList

/-- Finset of non-sentinel left vertices `(a, e_L)` of `G_{w₀}`. -/
noncomputable def m4VLRealFinset {σ : ℕ} (S : List (Fin σ)) (w₀ : List (Fin σ)) :
    Finset (Fin σ × ℕ) :=
  ((m4VL S (w₀.map some)).toList.filterMap fun v => v.1.map fun a => (a, v.2)).toFinset

/-- Finset of non-sentinel right vertices `(e_R, b)` of `G_{w₀}`. -/
noncomputable def m4VRRealFinset {σ : ℕ} (S : List (Fin σ)) (w₀ : List (Fin σ)) :
    Finset (ℕ × Fin σ) :=
  ((m4VR S (w₀.map some)).toList.filterMap fun v => v.2.map fun b => (v.1, b)).toFinset

/-- Non-sentinel left vertices of `G_{w₀}`, sorted in non-decreasing `e_L` order. -/
noncomputable def m4VLReal {σ : ℕ} (S : List (Fin σ)) (w₀ : List (Fin σ)) : List (Fin σ × ℕ) :=
  (m4VLRealFinset S w₀).sort m4VLLe

/-- Non-sentinel right vertices of `G_{w₀}`, sorted in non-decreasing `e_R` order. -/
noncomputable def m4VRReal {σ : ℕ} (S : List (Fin σ)) (w₀ : List (Fin σ)) : List (ℕ × Fin σ) :=
  (m4VRRealFinset S w₀).sort m4VRLe

/-- Sorted adjacency indices `j < |V_R'(w₀)|` of edges incident to `v_L = (a, e_L)` in `G_{w₀}`. -/
noncomputable def m4RowAdj {σ : ℕ} (S : List (Fin σ)) (w₀ : List (Fin σ)) (vL : Fin σ × ℕ) :
    List ℕ :=
  (List.range (m4VRReal S w₀).length).filter fun j =>
    match (m4VRReal S w₀)[j]? with
    | none => false
    | some vR => decide (((some vL.1, vL.2), (vR.1, some vR.2)) ∈ m4Edges S (w₀.map some))

/-- 1-based starting run index `p` in `rle S` matching the right suffix
`[(α, _)] ++ mid(w₀) ++ [(β, e_R), (b, _)]` of length `rleSize w₀ + 1` (or `0` if absent). -/
def m4RightRunPos {σ : ℕ} (S : List (Fin σ)) (w₀ : List (Fin σ)) (eR : ℕ) (b : Fin σ) : ℕ :=
  let rs := rle w₀
  let L := rs.length
  if h2 : 2 ≤ L then
    let α := (rs[0]'(by omega)).1
    let β := (rs[L - 1]'(by omega)).1
    let mid := listSlice rs 1 (L - 1)
    match (List.range ((rle S).length + 1 - (L + 1))).find? fun t =>
        if ht : t + (L + 1) ≤ (rle S).length then
          ((rle S)[t]'(by omega)).1 = α ∧
          listSlice (rle S) (t + 1) (t + L - 1) = mid ∧
          (rle S)[t + L - 1]'(by omega) = (β, eR) ∧
          ((rle S)[t + L]'(by omega)).1 = b
        else false with
    | some t => t + 1
    | none => 0
  else 0

/-- Quadruples emitted for a fixed `v_L ∈ V_L'(w₀)` in increasing `V_R'(w₀)` order (matching
Algorithm 1). -/
noncomputable def m4RowQuads {σ : ℕ} (S : List (Fin σ)) (w₀ : List (Fin σ)) (vL : Fin σ × ℕ) :
    List MawQuad :=
  ((m4VRReal S w₀).filter fun vR =>
    decide (((some vL.1, vL.2), (vR.1, some vR.2)) ∉ m4Edges S (w₀.map some) ∧
      vR.1 ≤ m4MaxER S (w₀.map some) (some vL.1, vL.2) ∧
      vL.2 ≤ m4MaxEL S (w₀.map some) (vR.1, some vR.2))).map fun vR =>
    ⟨vL.1.val, vL.2, m4RightRunPos S w₀ vR.1 vR.2, rleSize w₀ + 1⟩

/-- Quadruples emitted for bipartite graph `G_{w₀}` in Algorithm 1 order. -/
noncomputable def d4GraphQuads {σ : ℕ} (S : List (Fin σ)) (w₀ : List (Fin σ)) : List MawQuad :=
  (m4VLReal S w₀).flatMap (m4RowQuads S w₀)

/-- Canonical quadruple list for `ℳ₄(S)`, ordered by active bridges `w₀`, `v_L ∈ V_L'(w₀)`, and
`v_R ∈ V_R'(w₀)` (exact emission order of Algorithm 1). -/
noncomputable def d4Quads {σ : ℕ} (S : List (Fin σ)) : List MawQuad :=
  (m4ActiveBridges S).flatMap (d4GraphQuads S)

/-! ### Membership, sorting, and `m4RightRunPos` specifications -/

theorem mem_m4ActiveBridges_iff {σ : ℕ} {S : List (Fin σ)} {w₀ : List (Fin σ)} :
    w₀ ∈ m4ActiveBridges S ↔ w₀.map some ∈ WSet S ∧ 2 ≤ (K1 S (w₀.map some)).card := by
  simp only [m4ActiveBridges, Finset.mem_toList, m4ActiveBridgeFinset, List.mem_toFinset,
    List.mem_filterMap, Finset.mem_filter, unwrapOptList_eq_some_iff]
  constructor
  · rintro ⟨w, ⟨hwW, hwK⟩, rfl⟩; exact ⟨hwW, hwK⟩
  · rintro ⟨hwW, hwK⟩; exact ⟨w₀.map some, ⟨hwW, hwK⟩, rfl⟩

theorem m4ActiveBridges_nodup {σ : ℕ} (S : List (Fin σ)) : (m4ActiveBridges S).Nodup :=
  Finset.nodup_toList _

theorem mem_m4VLReal_iff {σ : ℕ} {S : List (Fin σ)} {w₀ : List (Fin σ)} {vL : Fin σ × ℕ} :
    vL ∈ m4VLReal S w₀ ↔ (some vL.1, vL.2) ∈ m4VL S (w₀.map some) := by
  simp only [m4VLReal, Finset.mem_sort, m4VLRealFinset, List.mem_toFinset, List.mem_filterMap,
    Finset.mem_toList]
  constructor
  · rintro ⟨⟨c, e⟩, hv, hmap⟩
    cases c with
    | none => simp at hmap
    | some a =>
      simp only [Option.map_some, Option.some.injEq] at hmap
      rw [← hmap]; exact hv
  · intro hv
    exact ⟨(some vL.1, vL.2), hv, rfl⟩

theorem mem_m4VRReal_iff {σ : ℕ} {S : List (Fin σ)} {w₀ : List (Fin σ)} {vR : ℕ × Fin σ} :
    vR ∈ m4VRReal S w₀ ↔ (vR.1, some vR.2) ∈ m4VR S (w₀.map some) := by
  simp only [m4VRReal, Finset.mem_sort, m4VRRealFinset, List.mem_toFinset, List.mem_filterMap,
    Finset.mem_toList]
  constructor
  · rintro ⟨⟨e, c⟩, hv, hmap⟩
    cases c with
    | none => simp at hmap
    | some b =>
      simp only [Option.map_some, Option.some.injEq] at hmap
      rw [← hmap]; exact hv
  · intro hv
    exact ⟨(vR.1, some vR.2), hv, rfl⟩

theorem m4VLReal_nodup {σ : ℕ} (S : List (Fin σ)) (w₀ : List (Fin σ)) :
    (m4VLReal S w₀).Nodup :=
  Finset.sort_nodup (m4VLRealFinset S w₀) m4VLLe

theorem m4VRReal_nodup {σ : ℕ} (S : List (Fin σ)) (w₀ : List (Fin σ)) :
    (m4VRReal S w₀).Nodup :=
  Finset.sort_nodup (m4VRRealFinset S w₀) m4VRLe

/-- `m4VLReal S w₀` is sorted in non-decreasing `e_L` order. -/
theorem m4VLReal_sorted_exp {σ : ℕ} (S : List (Fin σ)) (w₀ : List (Fin σ)) :
    ((m4VLReal S w₀).map Prod.snd).Pairwise (· ≤ ·) := by
  have hp := Finset.pairwise_sort (m4VLRealFinset S w₀) m4VLLe
  rw [List.pairwise_map]
  refine hp.imp fun h => ?_
  rcases h with h | ⟨h, _⟩ <;> omega

/-- `m4VRReal S w₀` is sorted in non-decreasing `e_R` order. -/
theorem m4VRReal_sorted_exp {σ : ℕ} (S : List (Fin σ)) (w₀ : List (Fin σ)) :
    ((m4VRReal S w₀).map Prod.fst).Pairwise (· ≤ ·) := by
  have hp := Finset.pairwise_sort (m4VRRealFinset S w₀) m4VRLe
  rw [List.pairwise_map]
  refine hp.imp fun h => ?_
  rcases h with h | ⟨h, _⟩ <;> omega

/-- `m4RowAdj S w₀ vL` is strictly increasing and exactly indexes the neighbors of `vL` in
`m4VRReal S w₀`. -/
theorem m4RowAdj_spec {σ : ℕ} (S : List (Fin σ)) (w₀ : List (Fin σ)) (vL : Fin σ × ℕ) :
    (m4RowAdj S w₀ vL).Pairwise (· < ·) ∧
    (∀ j ∈ m4RowAdj S w₀ vL, ∃ hj : j < (m4VRReal S w₀).length,
      ((some vL.1, vL.2), (((m4VRReal S w₀)[j]'hj).1, some ((m4VRReal S w₀)[j]'hj).2)) ∈
        m4Edges S (w₀.map some)) ∧
    (∀ j (hj : j < (m4VRReal S w₀).length),
      j ∈ m4RowAdj S w₀ vL ↔
        ((some vL.1, vL.2), (((m4VRReal S w₀)[j]'hj).1, some ((m4VRReal S w₀)[j]'hj).2)) ∈
          m4Edges S (w₀.map some)) := by
  refine ⟨List.pairwise_lt_range.filter _, ?_, ?_⟩
  · intro j hj
    simp only [m4RowAdj, List.mem_filter, List.mem_range] at hj
    refine ⟨hj.1, ?_⟩
    simpa [List.getElem?_eq_getElem hj.1] using hj.2
  · intro j hj
    simp [m4RowAdj, hj]

private theorem getElem_eq_of_eq4 {γ : Type*} {l₁ l₂ : List γ} (h : l₁ = l₂)
    {i j : ℕ} (hij : i = j) (hi : i < l₁.length) (hj : j < l₂.length) :
    l₁[i]'hi = l₂[j]'hj := by
  subst h; subst hij; rfl

/-- When `(e_R, some b) ∈ m4VR S (w₀.map some)`, `m4RightRunPos S w₀ e_R b` gives a valid
`r = rleSize w₀ + 1` quadruple decoding to `rleNat (extendBridge4 w₀ a e_L e_R b)` for every
`a ≠ (rle w₀)[0].1` and `1 ≤ e_L`. -/
theorem m4RightRunPos_spec {σ : ℕ} {S : List (Fin σ)} {w₀ : List (Fin σ)}
    (hw : w₀.map some ∈ bridgeSubstrings S) {eR : ℕ} {b : Fin σ}
    (hvR : (eR, some b) ∈ m4VR S (w₀.map some)) :
    let p := m4RightRunPos S w₀ eR b
    1 ≤ p ∧ p - 1 + (rleSize w₀ + 1) ≤ rleSize S ∧
    ∀ {a : Fin σ} {eL : ℕ},
      a ≠ ((rle w₀)[0]'(by
        have := (isBridge_iff_rle.mp (isBridge_map_some_iff.mp
          (mem_bridgeSubstrings_iff.mp hw).2)).1; omega)).1 →
      1 ≤ eL →
      decodeQuad (rleNat S) ⟨a.val, eL, p, rleSize w₀ + 1⟩ =
        rleNat (extendBridge4 w₀ a eL eR b) := by
  set w := w₀.map some
  have hbr_w : IsBridge w := (mem_bridgeSubstrings_iff.mp hw).2
  have hbr_w0 : IsBridge w₀ := isBridge_map_some_iff.mp hbr_w
  have h2_0 : 2 ≤ (rle w₀).length := (isBridge_iff_rle.mp hbr_w0).1
  have h2 : 2 ≤ (rle w).length := by simp [w, rle_map_some, h2_0]
  set rs0 := rle w₀
  set L := rs0.length
  set α := (rs0[0]'(by omega)).1
  set β := (rs0[L - 1]'(by omega)).1
  set mid0 := listSlice rs0 1 (L - 1)
  have hmid0_len : mid0.length = L - 2 := by rw [length_listSlice _ (by omega)]; omega
  have hlen_l : ([(α, 1)] ++ mid0).length = L - 1 := by simp [hmid0_len]; omega
  obtain ⟨vL₀, he₀⟩ := mem_m4VR_iff.mp hvR
  obtain ⟨w', hw'K, ht'⟩ := mem_m4Edges_iff.mp he₀
  have hsp' := K1_bridge4Tuple_spec hw hw'K; rw [ht'] at hsp'
  have heR1 : 1 ≤ eR := hsp'.2.2.2.1
  have hb_ne : b ≠ β := fun h => hsp'.2.1 (by simp [w, rle_map_some, β, rs0, L, h])
  have hw'_inf : w' <:+: sentinelize S := (mem_bridgeSubstrings_iff.mp (mem_K1_iff.mp hw'K).1).1
  have hrw' : rle w' = [(vL₀.1, 1), (some α, vL₀.2)] ++
      listSlice (rle w) 1 ((rle w).length - 1) ++ [(some β, eR), (some b, 1)] := by
    rw [← hsp'.2.2.2.2, rle_extendBridge4 h2 hsp'.1 hsp'.2.1 hsp'.2.2.1 heR1]
    simp [w, rle_map_some, α, β, rs0, L]
  set suf0 := [(α, vL₀.2)] ++ mid0 ++ [(β, eR), (b, 1)]
  have hlen_sl : ([(α, vL₀.2)] ++ mid0).length = L - 1 := by simp [hmid0_len]; omega
  have hval_suf0 : IsValidRLE suf0 := by
    have hval_w' := isValidRLE_rle w'
    have hval_s : IsValidRLE (suf0.map fun p => (some p.1, p.2)) := by
      have heq : (suf0.map fun p => (some p.1, p.2)) =
          [(some α, vL₀.2)] ++ listSlice (rle w) 1 ((rle w).length - 1) ++
          [(some β, eR), (some b, 1)] := by
        simp [suf0, mid0, w, rle_map_some, listSlice_map, rs0, L]
      rw [heq]
      exact hval_w'.infix ⟨[(vL₀.1, 1)], [], by rw [hrw']; simp [List.cons_append]⟩
    rw [isValidRLE_iff_getElem] at hval_s ⊢
    refine ⟨fun i hi => by have := hval_s.1 i (by simpa using hi); simpa using this, fun i hi => ?_⟩
    have hne := hval_s.2 i (by simpa using hi)
    simp only [List.getElem_map] at hne
    exact fun h => hne (congrArg some h)
  have hsuf_inf : expandRLE suf0 <:+: S := by
    rw [← map_some_isInfix_sentinelize_iff]
    have hmap : (expandRLE suf0).map some =
        expandRLE ([(some α, vL₀.2)] ++ listSlice (rle w) 1 ((rle w).length - 1) ++
          [(some β, eR), (some b, 1)]) := by
      have hexp_m : ∀ l : List (Fin σ × ℕ),
          (expandRLE l).map some = expandRLE (l.map fun p => (some p.1, p.2)) := by
        intro l; induction l with
        | nil => rfl
        | cons p rest ih => simp [expandRLE_cons, List.map_append, List.map_replicate, ih]
      rw [hexp_m]
      congr 1
      simp [suf0, mid0, w, rle_map_some, listSlice_map, rs0, L]
    rw [hmap]
    have hsub : expandRLE ([(some α, vL₀.2)] ++ listSlice (rle w) 1 ((rle w).length - 1) ++
        [(some β, eR), (some b, 1)]) <:+: w' := by
      rw [← expandRLE_rle w', hrw']
      refine ⟨[vL₀.1], [], ?_⟩
      simp [expandRLE_append, expandRLE_cons]
    exact hsub.trans hw'_inf
  have hsuf_len : suf0.length = L + 1 := by simp [suf0, hmid0_len]; omega
  obtain ⟨t₀, ht₀_len, -, ht₀_fch, ht₀_mid, ht₀_lch, -⟩ :=
    (isInfix_expandRLE_ge_two_iff hval_suf0 (isValidRLE_rle S) (by omega)).mp
      (by simpa [expandRLE_rle] using hsuf_inf)
  let pred : ℕ → Bool := fun t =>
    if ht : t + (L + 1) ≤ (rle S).length then
      ((rle S)[t]'(by omega)).1 = α ∧
      listSlice (rle S) (t + 1) (t + L - 1) = mid0 ∧
      (rle S)[t + L - 1]'(by omega) = (β, eR) ∧
      ((rle S)[t + L]'(by omega)).1 = b
    else false
  have hpred_t0 : pred t₀ = true := by
    simp only [pred, show t₀ + (L + 1) ≤ (rle S).length by omega, ↓reduceDIte,
      decide_eq_true_eq]
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [ht₀_fch]; simp [suf0]
    · refine List.ext_getElem
        (by rw [length_listSlice _ (by omega), hmid0_len]; omega)
        fun j hj₁ hj₂ => ?_
      have hj_lt : j < L - 2 := by rwa [hmid0_len] at hj₂
      rw [getElem_listSlice _ _ _ _ hj₁,
        getElem_eq_of_eq4 (l₁ := rle S) rfl (by omega : t₀ + 1 + j = t₀ + (1 + j)) _ (by omega),
        ht₀_mid (1 + j) (by omega) (by omega)]
      have hidx : ([(α, vL₀.2)] ++ mid0 ++ [(β, eR), (b, 1)])[1 + j]'(by
          rw [List.length_append, hlen_sl]; simp; omega) = mid0[j]'hj₂ := by
        rw [List.getElem_append_left (by rw [hlen_sl]; omega), List.getElem_append_right (by simp)]
        simp
      exact hidx
    · have hm := ht₀_mid (L - 1) (by omega) (by omega)
      rw [getElem_eq_of_eq4 (l₁ := rle S) rfl (by omega : t₀ + L - 1 = t₀ + (L - 1)) _ (by omega),
        hm]
      have hidx : ([(α, vL₀.2)] ++ mid0 ++ [(β, eR), (b, 1)])[L - 1]'(by
          rw [List.length_append, hlen_sl]; simp) = (β, eR) := by
        rw [List.getElem_append_right (by rw [hlen_sl])]
        exact (getElem_eq_of_eq4 rfl (j := 0) (by rw [hlen_sl]; omega) _ (by simp)).trans rfl
      exact hidx
    · have hidx : ([(α, vL₀.2)] ++ mid0 ++ [(β, eR), (b, 1)])[L]'(by
          rw [List.length_append, hlen_sl]; simp; omega) = (b, 1) := by
        rw [List.getElem_append_right (by rw [hlen_sl]; omega)]
        exact (getElem_eq_of_eq4 rfl (j := 1) (by rw [hlen_sl]; omega) _ (by simp)).trans rfl
      have hT_eq := congrArg Prod.fst (getElem_eq_of_eq4 (l₁ := rle S) rfl
        (by omega : t₀ + L = t₀ + (suf0.length - 1)) (by omega) (by omega))
      have hs_eq := congrArg Prod.fst (getElem_eq_of_eq4 (l₁ := suf0) rfl
        (by omega : suf0.length - 1 = L) (by omega) (by omega))
      rw [hT_eq, ht₀_lch, hs_eq, hidx]
  have hfind_some : ∃ t, (List.range ((rle S).length + 1 - (L + 1))).find? pred = some t := by
    cases hf : (List.range ((rle S).length + 1 - (L + 1))).find? pred with
    | some t => exact ⟨t, rfl⟩
    | none =>
      exfalso
      have hnone := List.find?_eq_none.mp hf t₀ (List.mem_range.mpr (by omega))
      exact hnone hpred_t0
  obtain ⟨t, ht_find⟩ := hfind_some
  have ht_mem := List.mem_range.mp (List.mem_of_find?_eq_some ht_find)
  have ht_pred := List.find?_some ht_find
  simp only [pred, show t + (L + 1) ≤ (rle S).length by omega, ↓reduceDIte,
    decide_eq_true_eq] at ht_pred
  obtain ⟨ht_f, ht_mid, ht_pen, ht_l⟩ := ht_pred
  have hp_eq : m4RightRunPos S w₀ eR b = t + 1 := by
    unfold m4RightRunPos
    simp only [show 2 ≤ (rle w₀).length from h2_0, ↓reduceDIte]
    change (match (List.range ((rle S).length + 1 - (L + 1))).find? pred with
      | some t => t + 1 | none => 0) = t + 1
    rw [ht_find]
  have hL_eq : rleSize w₀ = L := rfl
  dsimp only
  rw [hp_eq]
  refine ⟨by omega, by rw [hL_eq, rleSize_eq_length_rle]; omega, ?_⟩
  intro a eL ha_ne heL1
  have hfirst_nat : ((rleNat S).getD (t + 1 - 1) (0, 0)).1 = α.val := by
    rw [show t + 1 - 1 = t by omega, getD_rleNat S (by omega)]
    exact congrArg Fin.val ht_f
  have hne_val : a.val ≠ ((rleNat S).getD (t + 1 - 1) (0, 0)).1 := by
    rw [hfirst_nat]; exact fun h => ha_ne (Fin.ext h)
  rw [decodeQuad_r_ge_two_ne (rleNat S) (by rw [hL_eq]; omega) hne_val, hfirst_nat]
  have hlast_nat : ((rleNat S).getD (t + 1 - 1 + (rleSize w₀ + 1) - 1) (0, 0)).1 = b.val := by
    rw [show t + 1 - 1 + (rleSize w₀ + 1) - 1 = t + L by rw [hL_eq]; omega,
      getD_rleNat S (by omega)]
    exact congrArg Fin.val ht_l
  rw [hlast_nat]
  have hr_ext := rle_extendBridge4 h2_0 ha_ne hb_ne heL1 heR1
  simp only [rleNat_eq_map, hr_ext, List.map_append, List.map_cons, List.map_nil]
  have hslice_nat : listSlice ((rle S).map fun p => (p.1.val, p.2))
      (t + 1 - 1 + 1) (t + 1 - 1 + (rleSize w₀ + 1) - 1) =
      mid0.map (fun p => (p.1.val, p.2)) ++ [(β.val, eR)] := by
    have heq_idx1 : t + 1 - 1 + 1 = t + 1 := by omega
    have heq_idx2 : t + 1 - 1 + (rleSize w₀ + 1) - 1 = t + L := by rw [hL_eq]; omega
    rw [heq_idx1, heq_idx2]
    refine List.ext_getElem
      (by rw [length_listSlice _ (by simp; omega)]; simp [hmid0_len]; omega)
      fun j hj₁ hj₂ => ?_
    have hj_lt : j < L - 1 := by rw [length_listSlice _ (by simp; omega)] at hj₁; omega
    rw [getElem_listSlice _ _ _ _ hj₁, List.getElem_map]
    by_cases hjl : j = L - 2
    · subst hjl
      rw [List.getElem_append_right (by simp [hmid0_len])]
      simp only [List.length_map, hmid0_len, Nat.sub_self, List.getElem_singleton]
      rw [getElem_eq_of_eq4 (l₁ := rle S) rfl (by omega : t + 1 + (L - 2) = t + L - 1) _ (by omega),
        ht_pen]
    · rw [List.getElem_append_left (by simp [hmid0_len]; omega), List.getElem_map]
      have hm := congrArg (fun l => l[j]?) ht_mid
      have hj_s : j < (listSlice (rle S) (t + 1) (t + L - 1)).length := by
        rw [length_listSlice _ (by omega)]; omega
      rw [List.getElem?_eq_getElem hj_s,
        List.getElem?_eq_getElem (by rw [hmid0_len]; omega), Option.some.injEq,
        getElem_listSlice _ _ _ _ hj_s] at hm
      rw [hm]
  rw [hslice_nat]
  simp [α, β, mid0, rs0, L, List.cons_append, List.append_assoc]

/-- `d4Quads S` faithfully represents `M4 S`. -/
theorem d4Quads_represents {σ : ℕ} (S : List (Fin σ)) :
    RepresentsMawSet S (M4 S) (d4Quads S) := by
  have hact_nod : (m4ActiveBridges S).Nodup := m4ActiveBridges_nodup S
  have hrow_dec : ∀ {w₀} (hw₀ : w₀ ∈ m4ActiveBridges S) {vL} (hvL : vL ∈ m4VLReal S w₀)
      {q} (hq : q ∈ m4RowQuads S w₀ vL),
      ∃ vR ∈ m4VRReal S w₀,
        let w := w₀.map some
        let z := extendBridge4 w₀ vL.1 vL.2 vR.1 vR.2
        ((some vL.1, vL.2), (vR.1, some vR.2)) ∉ m4Edges S w ∧
        vR.1 ≤ m4MaxER S w (some vL.1, vL.2) ∧
        vL.2 ≤ m4MaxEL S w (vR.1, some vR.2) ∧
        q = ⟨vL.1.val, vL.2, m4RightRunPos S w₀ vR.1 vR.2, rleSize w₀ + 1⟩ ∧
        decodeQuad (rleNat S) q = rleNat z ∧
        z ∈ M4 S ∧
        shrinkBridgeOnce (z.map some) = w ∧
        bridge4Tuple (z.map some) = (some vL.1, vL.2, vR.1, some vR.2) := by
    intro w₀ hw₀ vL hvL q hq
    have hwB : w₀.map some ∈ bridgeSubstrings S :=
      (mem_WSet_iff.mp (mem_m4ActiveBridges_iff.mp hw₀).1).1
    have hvL' : (some vL.1, vL.2) ∈ m4VL S (w₀.map some) := mem_m4VLReal_iff.mp hvL
    simp only [m4RowQuads, List.mem_map, List.mem_filter, decide_eq_true_eq] at hq
    obtain ⟨vR, ⟨hvR, hnotE, hleR, hleL⟩, rfl⟩ := hq
    have hvR' : (vR.1, some vR.2) ∈ m4VR S (w₀.map some) := mem_m4VRReal_iff.mp hvR
    have hbr_w := (mem_bridgeSubstrings_iff.mp hwB).2
    have hbr_w0 := isBridge_map_some_iff.mp hbr_w
    have h2_0 : 2 ≤ (rle w₀).length := (isBridge_iff_rle.mp hbr_w0).1
    have h2 : 2 ≤ (rle (w₀.map some)).length := by simp [rle_map_some, h2_0]
    obtain ⟨vR₀, he₀⟩ := mem_m4VL_iff.mp hvL'
    obtain ⟨w₁, hw₁K, ht₁⟩ := mem_m4Edges_iff.mp he₀
    have hsp₁ := K1_bridge4Tuple_spec hwB hw₁K; rw [ht₁] at hsp₁
    obtain ⟨vL₀, he₁⟩ := mem_m4VR_iff.mp hvR'
    obtain ⟨w₂, hw₂K, ht₂⟩ := mem_m4Edges_iff.mp he₁
    have hsp₂ := K1_bridge4Tuple_spec hwB hw₂K; rw [ht₂] at hsp₂
    have ha_ne : vL.1 ≠ ((rle w₀)[0]'(by omega)).1 := fun h =>
      hsp₁.1 (by simp [rle_map_some, h])
    have hb_ne : vR.2 ≠ ((rle w₀)[(rle w₀).length - 1]'(by omega)).1 := fun h =>
      hsp₂.2.1 (by simp [rle_map_some, h])
    have hpos := m4RightRunPos_spec hwB hvR'
    have hdec := hpos.2.2 ha_ne hsp₁.2.2.1
    have hmaw : extendBridge4 w₀ vL.1 vL.2 vR.1 vR.2 ∈ M4 S :=
      (m4_mawequal hwB hvL' hvR').mpr ⟨hnotE, hleR, hleL⟩
    have hprops := extendBridge4_props hbr_w0 ha_ne hb_ne hsp₁.2.2.1 hsp₂.2.2.2.1
    have hsh :
        shrinkBridgeOnce ((extendBridge4 w₀ vL.1 vL.2 vR.1 vR.2).map some) = w₀.map some := by
      rw [shrinkBridgeOnce_map_some (by simp only [rleSize_eq_length_rle] at hprops ⊢; omega),
        hprops.2.2]
    have hbt : bridge4Tuple ((extendBridge4 w₀ vL.1 vL.2 vR.1 vR.2).map some) =
        (some vL.1, vL.2, vR.1, some vR.2) := by
      rw [extendBridge4_map_some]
      exact bridge4Tuple_extendBridge4 h2 hsp₁.1 hsp₂.2.1 hsp₁.2.2.1 hsp₂.2.2.2.1
    exact ⟨vR, hvR, hnotE, hleR, hleL, rfl, hdec, hmaw, hsh, hbt⟩
  have hmap_nod : ((d4Quads S).map (decodeQuad (rleNat S))).Nodup := by
    rw [d4Quads, List.map_flatMap, List.nodup_flatMap]
    refine ⟨fun w₀ hw₀ => ?_, ?_⟩
    · rw [d4GraphQuads, List.map_flatMap, List.nodup_flatMap]
      refine ⟨fun vL hvL => ?_, ?_⟩
      · have hwB : w₀.map some ∈ bridgeSubstrings S :=
          (mem_WSet_iff.mp (mem_m4ActiveBridges_iff.mp hw₀).1).1
        unfold m4RowQuads
        rw [List.map_map]
        refine List.Nodup.map_on ?_ ((m4VRReal_nodup S w₀).filter _)
        intro vR₁ hvR₁ vR₂ hvR₂ heq
        have hvL' := mem_m4VLReal_iff.mp hvL
        have hvR₁' := mem_m4VRReal_iff.mp (List.mem_filter.mp hvR₁).1
        have hvR₂' := mem_m4VRReal_iff.mp (List.mem_filter.mp hvR₂).1
        obtain ⟨vR₀, he₀⟩ := mem_m4VL_iff.mp hvL'
        obtain ⟨w₁, hw₁K, ht₁⟩ := mem_m4Edges_iff.mp he₀
        have hsp₁ := K1_bridge4Tuple_spec hwB hw₁K; rw [ht₁] at hsp₁
        have h2_0 : 2 ≤ (rle w₀).length :=
          (isBridge_iff_rle.mp (isBridge_map_some_iff.mp (mem_bridgeSubstrings_iff.mp hwB).2)).1
        have h2 : 2 ≤ (rle (w₀.map some)).length := by simp [rle_map_some, h2_0]
        have ha_ne : vL.1 ≠ ((rle w₀)[0]'(by omega)).1 := fun h =>
          hsp₁.1 (by simp [rle_map_some, h])
        have hd₁ := (m4RightRunPos_spec hwB hvR₁').2.2 ha_ne hsp₁.2.2.1
        have hd₂ := (m4RightRunPos_spec hwB hvR₂').2.2 ha_ne hsp₁.2.2.1
        simp only [Function.comp_apply] at heq
        rw [hd₁, hd₂] at heq
        have hz_eq := rleNat_injective heq
        obtain ⟨vL₁, he₁⟩ := mem_m4VR_iff.mp hvR₁'
        obtain ⟨w₂, hw₂K, ht₂⟩ := mem_m4Edges_iff.mp he₁
        have hsp₂ := K1_bridge4Tuple_spec hwB hw₂K; rw [ht₂] at hsp₂
        obtain ⟨vL₂, he₂⟩ := mem_m4VR_iff.mp hvR₂'
        obtain ⟨w₃, hw₃K, ht₃⟩ := mem_m4Edges_iff.mp he₂
        have hsp₃ := K1_bridge4Tuple_spec hwB hw₃K; rw [ht₃] at hsp₃
        have hbt₁ : bridge4Tuple ((extendBridge4 w₀ vL.1 vL.2 vR₁.1 vR₁.2).map some) =
            (some vL.1, vL.2, vR₁.1, some vR₁.2) := by
          rw [extendBridge4_map_some]
          exact bridge4Tuple_extendBridge4 h2 hsp₁.1 hsp₂.2.1 hsp₁.2.2.1 hsp₂.2.2.2.1
        have hbt₂ : bridge4Tuple ((extendBridge4 w₀ vL.1 vL.2 vR₂.1 vR₂.2).map some) =
            (some vL.1, vL.2, vR₂.1, some vR₂.2) := by
          rw [extendBridge4_map_some]
          exact bridge4Tuple_extendBridge4 h2 hsp₁.1 hsp₃.2.1 hsp₁.2.2.1 hsp₃.2.2.2.1
        have hbt_eq : (some vL.1, vL.2, vR₁.1, some vR₁.2) =
            (some vL.1, vL.2, vR₂.1, some vR₂.2) := by
          rw [← hbt₁, ← hbt₂, hz_eq]
        simp only [Prod.mk.injEq, Option.some.injEq] at hbt_eq
        exact Prod.ext hbt_eq.2.2.1 hbt_eq.2.2.2
      · refine (m4VLReal_nodup S w₀).imp_of_mem fun {vL₁ vL₂} hv₁ hv₂ hne => ?_
        intro rs hrs₁ hrs₂
        dsimp only at hrs₁ hrs₂
        rw [List.mem_map] at hrs₁ hrs₂
        obtain ⟨q₁, hq₁, rfl⟩ := hrs₁
        obtain ⟨q₂, hq₂, hdeq⟩ := hrs₂
        obtain ⟨vR₁, -, -, -, -, -, hd₁, -, -, hbt₁⟩ := hrow_dec hw₀ hv₁ hq₁
        obtain ⟨vR₂, -, -, -, -, -, hd₂, -, -, hbt₂⟩ := hrow_dec hw₀ hv₂ hq₂
        rw [hd₁, hd₂] at hdeq
        have hz_eq := rleNat_injective hdeq.symm
        have hbt_eq : (some vL₁.1, vL₁.2, vR₁.1, some vR₁.2) =
            (some vL₂.1, vL₂.2, vR₂.1, some vR₂.2) := by
          rw [← hbt₁, ← hbt₂, hz_eq]
        simp only [Prod.mk.injEq, Option.some.injEq] at hbt_eq
        exact hne (Prod.ext hbt_eq.1 hbt_eq.2.1)
    · refine hact_nod.imp_of_mem fun {w₁ w₂} hw₁ hw₂ hne => ?_
      intro rs hrs₁ hrs₂
      dsimp only [d4GraphQuads] at hrs₁ hrs₂
      rw [List.map_flatMap, List.mem_flatMap] at hrs₁ hrs₂
      obtain ⟨vL₁, hv₁, h1⟩ := hrs₁
      obtain ⟨vL₂, hv₂, h2⟩ := hrs₂
      rw [List.mem_map] at h1 h2
      obtain ⟨q₁, hq₁, rfl⟩ := h1
      obtain ⟨q₂, hq₂, hdeq⟩ := h2
      obtain ⟨vR₁, -, -, -, -, -, hd₁, -, hsh₁, -⟩ := hrow_dec hw₁ hv₁ hq₁
      obtain ⟨vR₂, -, -, -, -, -, hd₂, -, hsh₂, -⟩ := hrow_dec hw₂ hv₂ hq₂
      rw [hd₁, hd₂] at hdeq
      have hz_eq := rleNat_injective hdeq.symm
      have hmap_eq : w₁.map some = w₂.map some := by rw [← hsh₁, ← hsh₂, hz_eq]
      exact hne (List.map_injective_iff.mpr (Option.some_injective _) hmap_eq)
  refine ⟨List.Nodup.of_map _ hmap_nod, hmap_nod, ?_, ?_, ?_⟩
  · intro q hq
    rw [d4Quads, List.mem_flatMap] at hq
    obtain ⟨w₀, hw₀, hq⟩ := hq
    rw [d4GraphQuads, List.mem_flatMap] at hq
    obtain ⟨vL, hvL, hq⟩ := hq
    obtain ⟨vR, hvR, -, -, -, rfl, -, -, -, -⟩ := hrow_dec hw₀ hvL hq
    have hwB : w₀.map some ∈ bridgeSubstrings S :=
      (mem_WSet_iff.mp (mem_m4ActiveBridges_iff.mp hw₀).1).1
    have hpos := m4RightRunPos_spec hwB (mem_m4VRReal_iff.mp hvR)
    have h2_0 : 2 ≤ (rle w₀).length :=
      (isBridge_iff_rle.mp (isBridge_map_some_iff.mp (mem_bridgeSubstrings_iff.mp hwB).2)).1
    have heL_le : vL.2 ≤ S.length := by
      obtain ⟨vR₀, he₀⟩ := mem_m4VL_iff.mp (mem_m4VLReal_iff.mp hvL)
      obtain ⟨w₁, hw₁K, ht₁⟩ := mem_m4Edges_iff.mp he₀
      have hsp₁ := K1_bridge4Tuple_spec hwB hw₁K; rw [ht₁] at hsp₁
      have hinf_w1 : w₁ <:+: sentinelize S :=
        (mem_bridgeSubstrings_iff.mp (mem_K1_iff.mp hw₁K).1).1
      have hrw1 := rle_extendBridge4 (by simp [rle_map_some, h2_0]) hsp₁.1 hsp₁.2.1
        hsp₁.2.2.1 hsp₁.2.2.2.1
      rw [hsp₁.2.2.2.2] at hrw1
      have hrep : (List.replicate vL.2 ((rle w₀)[0]'(by omega)).1).map
          some <:+: sentinelize S := by
        have h1 : List.replicate vL.2 (some ((rle w₀)[0]'(by omega)).1)
            <:+: w₁ := by
          rw [← expandRLE_rle w₁, hrw1]
          simp only [List.append_assoc]
          refine ⟨[some vL.1],
            expandRLE (listSlice (rle (w₀.map some)) 1 ((rle (w₀.map some)).length - 1) ++
              [(((rle (w₀.map some))[(rle (w₀.map some)).length - 1]'(by
                simp [rle_map_some]; omega)).1, vR₀.1), (vR₀.2, 1)]), ?_⟩
          simp [rle_map_some]
        simpa [List.map_replicate] using h1.trans hinf_w1
      rw [map_some_isInfix_sentinelize_iff] at hrep
      simpa using hrep.length_le
    refine ⟨vL.1.isLt, Nat.le_succ_of_le heL_le, by dsimp; omega, by dsimp; omega,
      fun _ => ⟨by dsimp; omega, by dsimp; omega⟩⟩
  · intro z
    constructor
    · intro hz
      obtain ⟨w₁, w₂, hw₁, hw₂, hne, -, -, -⟩ := obs_M4_count hz
      have h4 : 4 ≤ rleSize z := (isType4_iff.mp (mem_M4_iff.mp hz).2).1
      have hbr_z : IsBridge z := (isType4_iff.mp (mem_M4_iff.mp hz).2).2
      set w₀ := shrinkBridgeOnce z
      have hw_eq : shrinkBridgeOnce (z.map some) = w₀.map some := shrinkBridgeOnce_map_some h4
      have hbr_w0 : IsBridge w₀ := (shrinkBridgeOnce_props h4).1
      have hbr_w : IsBridge (w₀.map some) := isBridge_map_some_iff.mpr hbr_w0
      have hw_inf : w₀.map some <:+: sentinelize S := by
        obtain ⟨hw₁B, hw₁_sh⟩ := mem_K1_iff.mp hw₁
        have h4₁ : 4 ≤ rleSize w₁ :=
          four_le_rleSize_of_isBridge_shrinkBridgeOnce (by rw [hw₁_sh, hw_eq]; exact hbr_w)
        have := (shrinkBridgeOnce_props h4₁).2.2.trans (mem_bridgeSubstrings_iff.mp hw₁B).1
        rwa [hw₁_sh, hw_eq] at this
      have hwB : w₀.map some ∈ bridgeSubstrings S :=
        mem_bridgeSubstrings_iff.mpr ⟨hw_inf, hbr_w⟩
      have hcard2 : 2 ≤ (K1 S (w₀.map some)).card := by
        have hpair : ({w₁, w₂} : Finset (List (Option (Fin σ)))) ⊆ K1 S (w₀.map some) := by
          intro x hx
          simp only [Finset.mem_insert, Finset.mem_singleton] at hx
          rcases hx with rfl | rfl <;> rwa [← hw_eq]
        have := Finset.card_le_card hpair
        rwa [Finset.card_pair hne] at this
      have hw₀_act : w₀ ∈ m4ActiveBridges S :=
        mem_m4ActiveBridges_iff.mpr ⟨mem_WSet_iff.mpr ⟨hwB, Or.inl hcard2⟩, hcard2⟩
      set rz := rle z
      have hrz4 : 4 ≤ rz.length := h4
      have hvalz : IsValidRLE rz := isValidRLE_rle z
      set a := (rz[0]'(by omega)).1
      set eL := (rz[1]'(by omega)).2
      set eR := (rz[rz.length - 2]'(by omega)).2
      set b := (rz[rz.length - 1]'(by omega)).1
      have h2_0 : 2 ≤ (rle w₀).length := (isBridge_iff_rle.mp hbr_w0).1
      have hrw0 : rle w₀ = ((rz[1]'(by omega)).1, 1) :: listSlice rz 2 (rz.length - 2) ++
          [((rz[rz.length - 2]'(by omega)).1, 1)] := rle_shrinkBridgeOnce h4
      have hmid_l : (listSlice rz 2 (rz.length - 2)).length = rz.length - 4 := by
        rw [length_listSlice _ (by omega)]; omega
      have hlen_w0 : (rle w₀).length = rz.length - 2 := by simp [hrw0, hmid_l]; omega
      have hw0_first : ((rle w₀)[0]'(by omega)).1 = (rz[1]'(by omega)).1 := by
        have heq := getElem_eq_of_eq4 hrw0 (rfl : 0 = 0) (by omega) (by simp)
        rw [heq]; simp
      have hrw0' : rle w₀ = (((rz[1]'(by omega)).1, 1) :: listSlice rz 2 (rz.length - 2)) ++
          [((rz[rz.length - 2]'(by omega)).1, 1)] := by simpa [List.cons_append] using hrw0
      have hw0_last : ((rle w₀)[(rle w₀).length - 1]'(by omega)).1 =
          (rz[rz.length - 2]'(by omega)).1 := by
        have hidx : ((((rz[1]'(by omega)).1, 1) :: listSlice rz 2 (rz.length - 2)) ++
            [((rz[rz.length - 2]'(by omega)).1, 1)])[rz.length - 3]'(by
              simp [hmid_l]; omega) = ((rz[rz.length - 2]'(by omega)).1, 1) := by
          rw [List.getElem_append_right (by simp [hmid_l]; omega), List.getElem_singleton]
        have hget := (getElem_eq_of_eq4 hrw0'
          (by omega : (rle w₀).length - 1 = rz.length - 3) (by omega) _).trans hidx
        rw [hget]
      have ha_ne : a ≠ ((rle w₀)[0]'(by omega)).1 := by
        rw [hw0_first]; exact (isValidRLE_iff_getElem.mp hvalz).2 0 (by omega)
      have hb_ne : b ≠ ((rle w₀)[(rle w₀).length - 1]'(by omega)).1 := by
        rw [hw0_last]
        have := (isValidRLE_iff_getElem.mp hvalz).2 (rz.length - 2) (by omega)
        simpa [show rz.length - 2 + 1 = rz.length - 1 by omega] using this.symm
      have heL1 : 1 ≤ eL := (isValidRLE_iff_getElem.mp hvalz).1 1 (by omega)
      have heR1 : 1 ≤ eR := (isValidRLE_iff_getElem.mp hvalz).1 (rz.length - 2) (by omega)
      have hz_ext : extendBridge4 w₀ a eL eR b = z := by
        conv_lhs => rw [← expandRLE_rle (extendBridge4 _ _ _ _ _)]
        conv_rhs => rw [← expandRLE_rle z]
        congr 1
        change rle _ = rz
        rw [rle_extendBridge4 h2_0 ha_ne hb_ne heL1 heR1, hw0_first, hw0_last]
        obtain ⟨_, hzf, hzl⟩ := isBridge_iff_rle.mp hbr_z
        have hzf' : (rz[0]'(by omega)).2 = 1 := hzf
        have hzl' : (rz[rz.length - 1]'(by omega)).2 = 1 := hzl
        have hmid_eq : listSlice (rle w₀) 1 ((rle w₀).length - 1) =
            listSlice rz 2 (rz.length - 2) := by
          refine List.ext_getElem
            (by rw [length_listSlice _ (by omega), hmid_l, hlen_w0]; omega)
            fun j hj₁ hj₂ => ?_
          have hj_lt : j < rz.length - 4 := by rwa [hmid_l] at hj₂
          rw [getElem_listSlice _ _ _ _ hj₁, getElem_listSlice _ _ _ _ hj₂]
          have hleft : ((((rz[1]'(by omega)).1, 1) :: listSlice rz 2 (rz.length - 2)) ++
              [((rz[rz.length - 2]'(by omega)).1, 1)])[1 + j]'(by
                simp [hmid_l]; omega) =
              (((rz[1]'(by omega)).1, 1) :: listSlice rz 2 (rz.length - 2))[1 + j]'(by
                simp [hmid_l]; omega) :=
            List.getElem_append_left (by simp [hmid_l]; omega)
          have hstep := (getElem_eq_of_eq4 hrw0' (rfl : 1 + j = 1 + j) (by omega) _).trans hleft
          rw [hstep, getElem_eq_of_eq4 rfl (by omega : 1 + j = j + 1) _ (by simp [hmid_l]; omega),
            List.getElem_cons_succ, getElem_listSlice]
        rw [hmid_eq]
        refine List.ext_getElem (by simp [hmid_l]; omega) fun j hj₁ hj₂ => ?_
        by_cases hj0 : j = 0
        · subst hj0; simp only [List.append_assoc, List.cons_append, List.getElem_cons_zero]
          exact Prod.ext rfl hzf'.symm
        · by_cases hj1 : j = 1
          · subst hj1; simp [eL]
          · by_cases hjm : j < rz.length - 2
            · rw [List.getElem_append_left (by simp [hmid_l]; omega),
                List.getElem_append_right (by simp; omega),
                getElem_listSlice _ _ _ _ (by simp [hmid_l]; omega)]
              exact getElem_eq_of_eq4 rfl (by simp; omega) _ _
            · by_cases hjl2 : j = rz.length - 2
              · subst hjl2
                rw [List.getElem_append_right (by simp [hmid_l]; omega)]
                exact (getElem_eq_of_eq4 rfl (j := 0) (by simp [hmid_l]; omega) _ (by simp)).trans
                  (Prod.ext rfl rfl)
              · have hjl1 : j = rz.length - 1 := by omega
                subst hjl1
                rw [List.getElem_append_right (by simp [hmid_l]; omega),
                  getElem_eq_of_eq4 rfl (j := 1) (by simp [hmid_l]; omega) _ (by simp)]
                simp only [List.getElem_cons_succ, List.getElem_cons_zero]
                exact Prod.ext rfl hzl'.symm
      obtain ⟨hmaw, -⟩ := mem_M4_iff.mp hz
      have hdl_inf : (extendBridge4 w₀ a eL eR b).dropLast <:+: S := by
        rw [hz_ext]; exact (isMAW_iff_dropLast_tail.mp hmaw).2.2.1
      have htl_inf : (extendBridge4 w₀ a eL eR b).tail <:+: S := by
        rw [hz_ext]; exact (isMAW_iff_dropLast_tail.mp hmaw).2.2.2
      obtain ⟨vR₀, heL_e, -⟩ := exists_m4Edge_of_dropLast_infix hwB ha_ne hb_ne heL1 heR1 hdl_inf
      obtain ⟨vL₀, heR_e, -⟩ := exists_m4Edge_of_tail_infix hwB ha_ne hb_ne heL1 heR1 htl_inf
      have hvL_mem : (some a, eL) ∈ m4VL S (w₀.map some) := mem_m4VL_iff.mpr ⟨vR₀, heL_e⟩
      have hvR_mem : (eR, some b) ∈ m4VR S (w₀.map some) := mem_m4VR_iff.mpr ⟨vL₀, heR_e⟩
      have hconds := (m4_mawequal hwB hvL_mem hvR_mem).mp (hz_ext.symm ▸ hz)
      rw [d4Quads, List.map_flatMap, List.mem_flatMap]
      refine ⟨w₀, hw₀_act, ?_⟩
      rw [d4GraphQuads, List.map_flatMap, List.mem_flatMap]
      refine ⟨(a, eL), mem_m4VLReal_iff.mpr hvL_mem, ?_⟩
      rw [List.mem_map]
      refine ⟨⟨a.val, eL, m4RightRunPos S w₀ eR b, rleSize w₀ + 1⟩, ?_, ?_⟩
      · simp only [m4RowQuads, List.mem_map, List.mem_filter, decide_eq_true_eq]
        exact ⟨(eR, b), ⟨mem_m4VRReal_iff.mpr hvR_mem, hconds⟩, rfl⟩
      · rw [(m4RightRunPos_spec hwB hvR_mem).2.2 ha_ne heL1, hz_ext]
    · intro hmem
      rw [d4Quads, List.map_flatMap, List.mem_flatMap] at hmem
      obtain ⟨w₀, hw₀, hmem⟩ := hmem
      rw [d4GraphQuads, List.map_flatMap, List.mem_flatMap] at hmem
      obtain ⟨vL, hvL, hmem⟩ := hmem
      rw [List.mem_map] at hmem
      obtain ⟨q, hq, hdec⟩ := hmem
      obtain ⟨vR, -, -, -, -, -, hd, hmaw, -, -⟩ := hrow_dec hw₀ hvL hq
      have hz_eq : z = extendBridge4 w₀ vL.1 vL.2 vR.1 vR.2 := rleNat_injective (hdec.symm.trans hd)
      rwa [hz_eq]
  · intro rs hrs
    rw [d4Quads, List.map_flatMap, List.mem_flatMap] at hrs
    obtain ⟨w₀, hw₀, hrs⟩ := hrs
    rw [d4GraphQuads, List.map_flatMap, List.mem_flatMap] at hrs
    obtain ⟨vL, hvL, hrs⟩ := hrs
    rw [List.mem_map] at hrs
    obtain ⟨q, hq, rfl⟩ := hrs
    obtain ⟨vR, -, -, -, -, -, hd, hmaw, -, -⟩ := hrow_dec hw₀ hvL hq
    exact ⟨extendBridge4 w₀ vL.1 vL.2 vR.1 vR.2, hmaw, hd.symm⟩

/-! ### `O(𝒳) ⊆ O(m)` size bounds for `𝒟₄` (Lemma 17) -/

/-- `XVal S ≤ 6 * rleSize S` for every string `S` (including `S = []`). -/
theorem XVal_le_six_mul {α : Type*} [DecidableEq α] (S : List α) :
    XVal S ≤ 6 * rleSize S := by
  by_cases hS : S = []
  · subst hS
    have h0 : XVal ([] : List α) = 0 := by
      have h := XVal_le_sentinelize ([] : List α)
      rw [rleSize_sentinelize_nil] at h; omega
    simp [h0]
  · have hm1 : 1 ≤ rleSize S := by
      have : rleSize S ≠ 0 := by rwa [ne_eq, rleSize_eq_zero_iff]
      omega
    have := XVal_le S
    omega

/-- Sum of `|K(w₀.map some)|` over active bridges `w₀ ∈ m4ActiveBridges S` is at most `XVal S`. -/
theorem sum_activeBridges_K1_le {σ : ℕ} (S : List (Fin σ)) :
    ((m4ActiveBridges S).map fun w₀ => (K1 S (w₀.map some)).card).sum ≤ XVal S := by
  have hnod : ((m4ActiveBridges S).map (List.map some)).Nodup :=
    (m4ActiveBridges_nodup S).map (List.map_injective_iff.mpr (Option.some_injective _))
  have hsub : ((m4ActiveBridges S).map (List.map some)).toFinset ⊆ WSet S := by
    intro w hw
    rw [List.mem_toFinset, List.mem_map] at hw
    obtain ⟨w₀, hw₀, rfl⟩ := hw
    exact (mem_m4ActiveBridges_iff.mp hw₀).1
  calc ((m4ActiveBridges S).map fun w₀ => (K1 S (w₀.map some)).card).sum
      = (((m4ActiveBridges S).map (List.map some)).map fun w => (K1 S w).card).sum := by
        simp [List.map_map, Function.comp_def]
    _ = ∑ w ∈ ((m4ActiveBridges S).map (List.map some)).toFinset, (K1 S w).card := by
        rw [List.sum_toFinset _ hnod]
    _ ≤ ∑ w ∈ WSet S, (K1 S w).card :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => Nat.zero_le _
    _ = XVal S := (XVal_eq_sum_WSet S).symm

/-- `|m4ActiveBridges S| ≤ XVal S`. -/
theorem length_m4ActiveBridges_le {σ : ℕ} (S : List (Fin σ)) :
    (m4ActiveBridges S).length ≤ XVal S := by
  have h1 : ∀ l : List (List (Fin σ)),
      (∀ w₀ ∈ l, 1 ≤ (K1 S (w₀.map some)).card) →
      l.length ≤ (l.map fun w₀ => (K1 S (w₀.map some)).card).sum := by
    intro l hl; induction l with
    | nil => simp
    | cons x xs ih =>
      simp only [List.length_cons, List.map_cons, List.sum_cons]
      have hx := hl x List.mem_cons_self
      have hxs := ih fun y hy => hl y (List.mem_cons_of_mem _ hy)
      omega
  have hge := h1 (m4ActiveBridges S) fun w₀ hw₀ => by
    have := (mem_m4ActiveBridges_iff.mp hw₀).2; omega
  exact hge.trans (sum_activeBridges_K1_le S)

/-- `|m4VLReal S w₀| ≤ |K(w₀.map some)|`. -/
theorem length_m4VLReal_le {σ : ℕ} (S : List (Fin σ)) (w₀ : List (Fin σ)) :
    (m4VLReal S w₀).length ≤ (K1 S (w₀.map some)).card := by
  have hsub : (m4VLRealFinset S w₀).image (fun v => (some v.1, v.2)) ⊆ m4VL S (w₀.map some) := by
    intro v hv
    rw [Finset.mem_image] at hv
    obtain ⟨vL, hvL, rfl⟩ := hv
    exact mem_m4VLReal_iff.mp (by simpa [m4VLReal] using hvL)
  have hinj : Set.InjOn (fun v : Fin σ × ℕ => (some v.1, v.2)) (m4VLRealFinset S w₀ : Set _) := by
    intro a _ b _ h; simp only [Prod.mk.injEq, Option.some.injEq] at h; exact Prod.ext h.1 h.2
  calc (m4VLReal S w₀).length
      = (m4VLRealFinset S w₀).card := Finset.length_sort m4VLLe
    _ = ((m4VLRealFinset S w₀).image (fun v => (some v.1, v.2))).card :=
        (Finset.card_image_of_injOn hinj).symm
    _ ≤ (m4VL S (w₀.map some)).card := Finset.card_le_card hsub
    _ ≤ (K1 S (w₀.map some)).card := card_m4VL_le S _

/-- `|m4VRReal S w₀| ≤ |K(w₀.map some)|`. -/
theorem length_m4VRReal_le {σ : ℕ} (S : List (Fin σ)) (w₀ : List (Fin σ)) :
    (m4VRReal S w₀).length ≤ (K1 S (w₀.map some)).card := by
  have hsub : (m4VRRealFinset S w₀).image (fun v => (v.1, some v.2)) ⊆ m4VR S (w₀.map some) := by
    intro v hv
    rw [Finset.mem_image] at hv
    obtain ⟨vR, hvR, rfl⟩ := hv
    exact mem_m4VRReal_iff.mp (by simpa [m4VRReal] using hvR)
  have hinj : Set.InjOn (fun v : ℕ × Fin σ => (v.1, some v.2)) (m4VRRealFinset S w₀ : Set _) := by
    intro a _ b _ h; simp only [Prod.mk.injEq, Option.some.injEq] at h; exact Prod.ext h.1 h.2
  calc (m4VRReal S w₀).length
      = (m4VRRealFinset S w₀).card := Finset.length_sort m4VRLe
    _ = ((m4VRRealFinset S w₀).image (fun v => (v.1, some v.2))).card :=
        (Finset.card_image_of_injOn hinj).symm
    _ ≤ (m4VR S (w₀.map some)).card := Finset.card_le_card hsub
    _ ≤ (K1 S (w₀.map some)).card := card_m4VR_le S _

/-- Total adjacency list size in `G_{w₀}` is at most `|K(w₀.map some)|`. -/
theorem sum_m4RowAdj_graph_le {σ : ℕ} {S : List (Fin σ)} {w₀ : List (Fin σ)}
    (hw : w₀.map some ∈ bridgeSubstrings S) :
    ((m4VLReal S w₀).map fun vL => (m4RowAdj S w₀ vL).length).sum ≤
      (K1 S (w₀.map some)).card := by
  set R := m4VRReal S w₀
  let edges := (m4VLReal S w₀).flatMap fun vL =>
    (m4RowAdj S w₀ vL).filterMap fun j =>
      (R[j]?).map fun vR => ((some vL.1, vL.2), (vR.1, some vR.2))
  have hlen_row : ∀ vL,
      ((m4RowAdj S w₀ vL).filterMap fun j =>
        (R[j]?).map fun vR => ((some vL.1, vL.2), (vR.1, some vR.2))).length =
      (m4RowAdj S w₀ vL).length := by
    intro vL
    have hgen : ∀ l : List ℕ, (∀ j ∈ l, j < R.length) →
        (l.filterMap fun j =>
          (R[j]?).map fun vR => ((some vL.1, vL.2), (vR.1, some vR.2))).length = l.length := by
      intro l hl; induction l with
      | nil => simp
      | cons j js ih =>
        have hj := hl j List.mem_cons_self
        simp [List.getElem?_eq_getElem hj, ih fun k hk => hl k (List.mem_cons_of_mem _ hk)]
    exact hgen _ fun j hj => ((m4RowAdj_spec S w₀ vL).2.1 j hj).1
  have hlen : ((m4VLReal S w₀).map fun vL => (m4RowAdj S w₀ vL).length).sum = edges.length := by
    simp only [edges, List.length_flatMap]
    congr 1; exact List.map_congr_left fun vL _ => (hlen_row vL).symm
  have hnod : edges.Nodup := by
    rw [List.nodup_flatMap]
    refine ⟨fun vL _ => ?_, ?_⟩
    · have hnod_adj : (m4RowAdj S w₀ vL).Nodup := (m4RowAdj_spec S w₀ vL).1.nodup
      have hgen : ∀ l : List ℕ, l.Nodup → (∀ j ∈ l, j < R.length) →
          (l.filterMap fun j =>
            (R[j]?).map fun vR => ((some vL.1, vL.2), (vR.1, some vR.2))).Nodup := by
        intro l hnl hl; induction l with
        | nil => simp
        | cons j js ih =>
          rw [List.nodup_cons] at hnl
          have hj := hl j List.mem_cons_self
          simp only [List.filterMap_cons, List.getElem?_eq_getElem hj, Option.map_some,
            List.nodup_cons]
          refine ⟨?_, ih hnl.2 fun k hk => hl k (List.mem_cons_of_mem _ hk)⟩
          intro hmem
          rw [List.mem_filterMap] at hmem
          obtain ⟨j', hj', hmap⟩ := hmem
          have hj'_lt := hl j' (List.mem_cons_of_mem _ hj')
          simp only [List.getElem?_eq_getElem hj'_lt, Option.map_some, Option.some.injEq,
            Prod.mk.injEq, Option.some.injEq] at hmap
          have hvR_eq : R[j']'hj'_lt = R[j]'hj := Prod.ext hmap.2.1 hmap.2.2
          have hjeq := (List.Nodup.getElem_inj_iff (m4VRReal_nodup S w₀)).mp hvR_eq
          exact hnl.1 (hjeq ▸ hj')
      exact hgen _ hnod_adj fun j hj => ((m4RowAdj_spec S w₀ vL).2.1 j hj).1
    · refine (m4VLReal_nodup S w₀).imp fun {vL₁ vL₂} hne => ?_
      intro e he₁ he₂
      rw [List.mem_filterMap] at he₁ he₂
      obtain ⟨j₁, -, h1⟩ := he₁
      obtain ⟨j₂, -, h2⟩ := he₂
      cases hget₁ : R[j₁]? with
      | none => simp [hget₁] at h1
      | some vR₁ =>
        cases hget₂ : R[j₂]? with
        | none => simp [hget₂] at h2
        | some vR₂ =>
          simp only [hget₁, hget₂, Option.map_some, Option.some.injEq] at h1 h2
          have := h1.trans h2.symm
          simp only [Prod.mk.injEq, Option.some.injEq] at this
          exact hne (Prod.ext this.1.1 this.1.2)
  have hsub : edges.toFinset ⊆ m4Edges S (w₀.map some) := by
    intro e he
    rw [List.mem_toFinset, List.mem_flatMap] at he
    obtain ⟨vL, -, he⟩ := he
    rw [List.mem_filterMap] at he
    obtain ⟨j, hj, hmap⟩ := he
    obtain ⟨hj_lt, hmemE⟩ := (m4RowAdj_spec S w₀ vL).2.1 j hj
    have hj_lt' : j < R.length := hj_lt
    simp only [List.getElem?_eq_getElem hj_lt', Option.map_some, Option.some.injEq] at hmap
    rwa [← hmap]
  rw [hlen, ← List.toFinset_card_of_nodup hnod, ← card_m4Edges_eq hw]
  exact Finset.card_le_card hsub

private theorem list_map_sum_le {γ : Type*} (l : List γ) (f g : γ → ℕ)
    (h : ∀ x ∈ l, f x ≤ g x) : (l.map f).sum ≤ (l.map g).sum := by
  induction l with
  | nil => simp
  | cons x xs ih =>
    simp only [List.map_cons, List.sum_cons]
    have := h x List.mem_cons_self
    have := ih fun y hy => h y (List.mem_cons_of_mem _ hy)
    omega

/-- `∑_{w₀ ∈ m4ActiveBridges S} |V_L'(w₀)| ≤ XVal S`. -/
theorem sum_m4VLReal_le {σ : ℕ} (S : List (Fin σ)) :
    ((m4ActiveBridges S).map fun w₀ => (m4VLReal S w₀).length).sum ≤ XVal S :=
  (list_map_sum_le _ _ _ fun w₀ _ => length_m4VLReal_le S w₀).trans (sum_activeBridges_K1_le S)

/-- `∑_{w₀ ∈ m4ActiveBridges S} |V_R'(w₀)| ≤ XVal S`. -/
theorem sum_m4VRReal_le {σ : ℕ} (S : List (Fin σ)) :
    ((m4ActiveBridges S).map fun w₀ => (m4VRReal S w₀).length).sum ≤ XVal S :=
  (list_map_sum_le _ _ _ fun w₀ _ => length_m4VRReal_le S w₀).trans (sum_activeBridges_K1_le S)

/-- `∑_{w₀ ∈ m4ActiveBridges S} ∑_{vL ∈ V_L'(w₀)} |adj(vL)| ≤ XVal S`. -/
theorem sum_m4RowAdj_le {σ : ℕ} (S : List (Fin σ)) :
    ((m4ActiveBridges S).map fun w₀ =>
      ((m4VLReal S w₀).map fun vL => (m4RowAdj S w₀ vL).length).sum).sum ≤ XVal S :=
  (list_map_sum_le _ _ _ fun _ hw₀ => sum_m4RowAdj_graph_le
    (mem_WSet_iff.mp (mem_m4ActiveBridges_iff.mp hw₀).1).1).trans (sum_activeBridges_K1_le S)

/-- Expansion of `d4Quads S` for downstream Word-RAM verification. -/
theorem d4Quads_eq_flatMap {σ : ℕ} (S : List (Fin σ)) :
    d4Quads S = (m4ActiveBridges S).flatMap (d4GraphQuads S) := by rfl

/-- Expansion of `d4GraphQuads S w₀` for downstream Word-RAM verification. -/
theorem d4GraphQuads_eq_flatMap {σ : ℕ} (S : List (Fin σ)) (w₀ : List (Fin σ)) :
    d4GraphQuads S w₀ = (m4VLReal S w₀).flatMap (m4RowQuads S w₀) := by rfl

/-- Expansion of `m4RowQuads S w₀ vL` for downstream Word-RAM verification. -/
theorem m4RowQuads_eq_filter {σ : ℕ} (S : List (Fin σ)) (w₀ : List (Fin σ)) (vL : Fin σ × ℕ) :
    m4RowQuads S w₀ vL =
      ((m4VRReal S w₀).filter fun vR =>
        decide (((some vL.1, vL.2), (vR.1, some vR.2)) ∉ m4Edges S (w₀.map some) ∧
          vR.1 ≤ m4MaxER S (w₀.map some) (some vL.1, vL.2) ∧
          vL.2 ≤ m4MaxEL S (w₀.map some) (vR.1, some vR.2))).map fun vR =>
        ⟨vL.1.val, vL.2, m4RightRunPos S w₀ vR.1 vR.2, rleSize w₀ + 1⟩ := by rfl

/-! ### Compact Mode-1 payload `d4Payload`, scratch bound `d4ScrWords`, and `O(m)` bounds -/

/-- Flattened right-vertex table for `G_{w₀}`: 3 words `[e_R, maxEL, pos]` per
`v_R ∈ m4VRReal S w₀`. -/
noncomputable def d4RightFlat {σ : ℕ} (S : List (Fin σ)) (w₀ : List (Fin σ)) : List ℕ :=
  (m4VRReal S w₀).flatMap fun vR =>
    [vR.1, m4MaxEL S (w₀.map some) (vR.1, some vR.2), m4RightRunPos S w₀ vR.1 vR.2]

/-- Expansion of `d4RightFlat S w₀`. -/
theorem d4RightFlat_eq {σ : ℕ} (S : List (Fin σ)) (w₀ : List (Fin σ)) :
    d4RightFlat S w₀ =
      (m4VRReal S w₀).flatMap fun vR =>
        [vR.1, m4MaxEL S (w₀.map some) (vR.1, some vR.2), m4RightRunPos S w₀ vR.1 vR.2] := by rfl

/-- Flattened left-vertex record `[a.val, e_L, maxER, deg] ++ m4RowAdj S w₀ v_L`. -/
noncomputable def d4LeftEntryFlat {σ : ℕ} (S : List (Fin σ)) (w₀ : List (Fin σ))
    (vL : Fin σ × ℕ) : List ℕ :=
  [vL.1.val, vL.2, m4MaxER S (w₀.map some) (some vL.1, vL.2), (m4RowAdj S w₀ vL).length] ++
    m4RowAdj S w₀ vL

/-- Expansion of `d4LeftEntryFlat S w₀ vL`. -/
theorem d4LeftEntryFlat_eq {σ : ℕ} (S : List (Fin σ)) (w₀ : List (Fin σ)) (vL : Fin σ × ℕ) :
    d4LeftEntryFlat S w₀ vL =
      [vL.1.val, vL.2, m4MaxER S (w₀.map some) (some vL.1, vL.2), (m4RowAdj S w₀ vL).length] ++
        m4RowAdj S w₀ vL := by rfl

/-- Flattened bipartite graph block for `w₀`:
`[rleSize w₀ + 1, |V_L'|, |V_R'|] ++ d4RightFlat S w₀ ++ (V_L').flatMap (d4LeftEntryFlat S w₀)`. -/
noncomputable def d4GraphBlock {σ : ℕ} (S : List (Fin σ)) (w₀ : List (Fin σ)) : List ℕ :=
  [rleSize w₀ + 1, (m4VLReal S w₀).length, (m4VRReal S w₀).length] ++
    d4RightFlat S w₀ ++
    (m4VLReal S w₀).flatMap (d4LeftEntryFlat S w₀)

/-- Expansion of `d4GraphBlock S w₀`. -/
theorem d4GraphBlock_eq {σ : ℕ} (S : List (Fin σ)) (w₀ : List (Fin σ)) :
    d4GraphBlock S w₀ =
      [rleSize w₀ + 1, (m4VLReal S w₀).length, (m4VRReal S w₀).length] ++
        d4RightFlat S w₀ ++
        (m4VLReal S w₀).flatMap (d4LeftEntryFlat S w₀) := by rfl

/-- Compact `O(m)`-word payload for `𝒟₄` (Lemma 17):
- Mode `0` (`|ℳ₄(S)| ≤ m`): `0 :: encodeExplicitPayload (d4Quads S)`.
- Mode `1` (`m < |ℳ₄(S)|`): `[1, |active|] ++ active.flatMap (d4GraphBlock S)`. -/
noncomputable def d4Payload {σ : ℕ} (S : List (Fin σ)) : List ℕ :=
  if (M4 S).card ≤ rleSize S then
    0 :: encodeExplicitPayload (d4Quads S)
  else
    [1, (m4ActiveBridges S).length] ++ (m4ActiveBridges S).flatMap (d4GraphBlock S)

/-- Expansion of `d4Payload S`. -/
theorem d4Payload_eq {σ : ℕ} (S : List (Fin σ)) :
    d4Payload S =
      if (M4 S).card ≤ rleSize S then
        0 :: encodeExplicitPayload (d4Quads S)
      else
        [1, (m4ActiveBridges S).length] ++ (m4ActiveBridges S).flatMap (d4GraphBlock S) := by rfl

/-- Scratch memory requirement (in words) for Algorithm 1's linked list `C_R`: `0` in Mode `0`,
and `XVal S + 1` (`≤ 6 m + 1`) in Mode `1`. -/
def d4ScrWords {σ : ℕ} (S : List (Fin σ)) : ℕ :=
  if (M4 S).card ≤ rleSize S then 0 else XVal S + 1

/-- Expansion of `d4ScrWords S`. -/
theorem d4ScrWords_eq {σ : ℕ} (S : List (Fin σ)) :
    d4ScrWords S = if (M4 S).card ≤ rleSize S then 0 else XVal S + 1 := by rfl

private theorem list_sum_add4 {α : Type*} (l : List α) (f g : α → ℕ) :
    (l.map fun x => f x + g x).sum = (l.map f).sum + (l.map g).sum := by
  induction l with
  | nil => simp
  | cons x xs ih => simp [ih]; omega

private theorem list_sum_mul4 {α : Type*} (l : List α) (k : ℕ) (f : α → ℕ) :
    (l.map fun x => k * f x).sum = k * (l.map f).sum := by
  induction l with
  | nil => simp
  | cons x xs ih => simp [ih, Nat.mul_add]

private theorem list_sum_const4 {α : Type*} (l : List α) (k : ℕ) :
    (l.map fun _ => k).sum = k * l.length := by
  induction l with
  | nil => simp
  | cons x xs ih =>
    simp only [List.map_cons, List.sum_cons, List.length_cons, ih, Nat.mul_succ]; omega

/-- Length of `d4RightFlat S w₀` is `3 * (m4VRReal S w₀).length`. -/
theorem length_d4RightFlat {σ : ℕ} (S : List (Fin σ)) (w₀ : List (Fin σ)) :
    (d4RightFlat S w₀).length = 3 * (m4VRReal S w₀).length := by
  simp only [d4RightFlat, List.length_flatMap, List.length_cons, List.length_nil]
  rw [list_sum_const4]

/-- Exact word length of `d4GraphBlock S w₀`. -/
theorem length_d4GraphBlock {σ : ℕ} (S : List (Fin σ)) (w₀ : List (Fin σ)) :
    (d4GraphBlock S w₀).length =
      3 + 3 * (m4VRReal S w₀).length + 4 * (m4VLReal S w₀).length +
        ((m4VLReal S w₀).map fun vL => (m4RowAdj S w₀ vL).length).sum := by
  simp only [d4GraphBlock, List.length_append, List.length_cons, List.length_nil,
    length_d4RightFlat, List.length_flatMap]
  have hmap : ((m4VLReal S w₀).map fun vL => (d4LeftEntryFlat S w₀ vL).length) =
      (m4VLReal S w₀).map fun vL => 4 + (m4RowAdj S w₀ vL).length :=
    List.map_congr_left fun vL _ => by simp [d4LeftEntryFlat]; omega
  rw [hmap, list_sum_add4, list_sum_const4]
  omega

/-- Space bound for `𝒟₄` (Lemma 17): `d4Payload S` occupies at most `66 * m + 2` words. -/
theorem length_d4Payload_le {σ : ℕ} (S : List (Fin σ)) :
    (d4Payload S).length ≤ 66 * rleSize S + 2 := by
  unfold d4Payload
  split_ifs with hle
  · rw [List.length_cons, length_encodeExplicitPayload, (d4Quads_represents S).length_eq_card]
    omega
  · simp only [List.length_append, List.length_cons, List.length_nil, List.length_flatMap]
    have hmap : ((m4ActiveBridges S).map fun w₀ => (d4GraphBlock S w₀).length) =
        (m4ActiveBridges S).map fun w₀ =>
          ((3 + 3 * (m4VRReal S w₀).length) + 4 * (m4VLReal S w₀).length) +
          ((m4VLReal S w₀).map fun vL => (m4RowAdj S w₀ vL).length).sum :=
      List.map_congr_left fun w₀ _ => length_d4GraphBlock S w₀
    rw [hmap, list_sum_add4, list_sum_add4, list_sum_add4,
      list_sum_const4, list_sum_mul4, list_sum_mul4]
    have hact := length_m4ActiveBridges_le S
    have hL := sum_m4VLReal_le S
    have hR := sum_m4VRReal_le S
    have hA := sum_m4RowAdj_le S
    have hX := XVal_le_six_mul S
    omega

/-- Scratch-space bound for Algorithm 1: `d4ScrWords S ≤ 6 * m + 1` words. -/
theorem d4ScrWords_le {σ : ℕ} (S : List (Fin σ)) :
    d4ScrWords S ≤ 6 * rleSize S + 1 := by
  unfold d4ScrWords
  split_ifs
  · omega
  · have := XVal_le_six_mul S; omega

end Papers.arxiv_2202_13591
