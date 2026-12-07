/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Papers contributors
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jakob Führer, "Filling space with
   hypercubes of two sizes -- The pythagorean tiling in higher dimensions", arXiv:2204.11529v2,
   https://arxiv.org/abs/2204.11529v2, DOI: https://doi.org/10.1112/mtk.12152. Original paper
   copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Geometry.HypercubeTiling.Basic
public import Papers.arxiv_2204_11529.Defs

import Papers.arxiv_2204_11529.UniquenessLocal
import Mathlib.Topology.Order.IntermediateValue

/-!
# Section 4 (Part 2): Complementarity, Lemma 6, and the Neighbour Relation

Continuation of Section 4 of Jakob Führer, *Filling space with hypercubes of two sizes -- The
pythagorean tiling in higher dimensions* (`arXiv:2204.11529v2`), building on
`Papers.arxiv_2204_11529.UniquenessLocal`:

- **Complementarity relation (`touching_small_coords_normalized`,
  `complementarity_of_bigCubes_touching_small`)**: `{I_i^{(j)}, I_j^{(i)}} = {[0, q], [p - q, p]}`.
- **Lemma 6 (`lemma6_unique_neighbour`, `IsNuNeighbour`, `isNuNeighbour_def`, `isNuNeighbour_iff`,
  invariance lemmas, `existsUnique_nu_neighbour`)**: uniqueness of the neighbour `T_i` and the
  coordinate-free relation `IsNuNeighbour` preparing the map `ν`.

All results in this module require only `IsLatticeHypercubeTiling` with side lengths in `{p, q}`
and both sizes occurring, and are proved under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2204_11529.touching_small_coords_normalized`,
  `Papers.arxiv_2204_11529.complementarity_of_bigCubes_touching_small`
- `Papers.arxiv_2204_11529.lemma6_unique_neighbour`
- `Papers.arxiv_2204_11529.IsNuNeighbour`,
  `Papers.arxiv_2204_11529.IsNuNeighbour.properlyTouch_right`,
  `Papers.arxiv_2204_11529.existsUnique_nu_neighbour`

## Source correspondence

- `paper.tex`: Section 4 (complementarity relation, Lemma 6,
  and neighbour relation preparing `ν`).

## Formalization Notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2204_11529

open EuclideanGeometry Set
open scoped Matrix Pointwise

variable {n : ℕ}

private lemma disjoint_open_of_mem {𝒯 : Set ((Fin n → ℝ) × ℝ)} (h𝒯 : IsHypercubeTiling 𝒯)
    {t₁ t₂ : (Fin n → ℝ) × ℝ} (h₁ : t₁ ∈ 𝒯) (h₂ : t₂ ∈ 𝒯) (hne : t₁ ≠ t₂) (x : Fin n → ℝ)
    (hx₁ : x ∈ openHypercube t₁.1 t₁.2) (hx₂ : x ∈ openHypercube t₂.1 t₂.2) : False :=
  Set.disjoint_left.mp (h𝒯.disjoint_openHypercube h₁ h₂ hne) hx₁ hx₂

/-! ### Complementarity relation for big cubes touching `S` -/

/-- In the normalized setup `T = [0, q]^n` and `S = [0, p]^{n-1} × [q, q + p]`, any big cube
`(c, q) ∈ 𝒯` properly touching `S` on `x_i = p` (`i < n - 1`) has last-coordinate interval
`[q, 2q]` and every other coordinate interval in `{[0, q], [p - q, p]}`. -/
theorem touching_small_coords_normalized {𝒯 : Set ((Fin n → ℝ) × ℝ)} {p q : ℝ}
    (hn : 2 ≤ n) (hlat : IsLatticeHypercubeTiling 𝒯) (hsides : ∀ t ∈ 𝒯, t.2 = p ∨ t.2 = q)
    (hp : 0 < p) (hpq : p < q)
    (hT : (pythagoreanBigCenter n q, q) ∈ 𝒯) (hS : (pythagoreanSmallCenter n p q, p) ∈ 𝒯)
    {i : Fin n} (hi : i.val + 1 < n) {c : Fin n → ℝ}
    (hc : (c, q) ∈ 𝒯) (htouch : HypercubesProperlyTouch (pythagoreanSmallCenter n p q) p c q)
    (hci : c i = p + q / 2) :
    c ⟨n - 1, by omega⟩ = q + q / 2 ∧
      ∀ j : Fin n, j ≠ i → j.val + 1 < n → c j = q / 2 ∨ c j = p - q / 2 := by
  let last : Fin n := ⟨n - 1, by omega⟩
  have hilast : i ≠ last := fun h ↦ by have := congr_arg Fin.val h; dsimp [last] at this; omega
  obtain ⟨k, _, hother⟩ := coords_of_small_big_properlyTouch hlat hsides hp hpq hS hc htouch
  have hki : k = i := by
    by_contra hne; have := hother i (Ne.symm hne)
    rw [hci, pythagoreanSmallCenter_apply, ite_eq_right (by omega : i.val + 1 ≠ n),
      show p + q / 2 - (0 + p / 2) = (p + q) / 2 by ring, abs_of_pos (by linarith)] at this
    linarith
  rcases hki.symm with rfl
  have hcoord : ∀ j ≠ i, c j = pythagoreanSmallCenter n p q j + (q - p) / 2 ∨
      c j = pythagoreanSmallCenter n p q j - (q - p) / 2 := fun j hji ↦
    ((abs_eq (by linarith : 0 ≤ (q - p) / 2)).mp (hother j hji)).imp (by intro h; linarith)
      (by intro h; linarith)
  have hlast : c last = q + q / 2 := by
    rcases hcoord last (Ne.symm hilast) with hpos | hneg
    · rw [pythagoreanSmallCenter_apply, ite_eq_left (by dsimp [last]; omega)] at hpos; linarith
    · exfalso; rw [pythagoreanSmallCenter_apply, ite_eq_left (by dsimp [last]; omega)] at hneg
      have hne : (c, q) ≠ (pythagoreanBigCenter n q, q) := fun h ↦ by
        have := congr_fun (congr_arg Prod.fst h) i
        dsimp only at this; rw [hci, pythagoreanBigCenter_apply] at this; linarith
      refine disjoint_open_of_mem hlat.1 hc hT hne
        (fun j ↦ if j = i then (p + q) / 2 else if j = last then (p + q) / 2 else p / 2)
        (mem_openHypercube_iff.mpr fun j ↦ ?_) (mem_openHypercube_iff.mpr fun j ↦ ?_)
      · dsimp only; by_cases hji : j = i
        · subst hji; rw [ite_eq_left rfl, hci]; exact ⟨by linarith, by linarith⟩
        · rw [ite_eq_right hji]; by_cases hjl : j = last
          · subst hjl; rw [ite_eq_left rfl]; exact ⟨by linarith, by linarith⟩
          · rw [ite_eq_right hjl]
            have hjn : j.val + 1 ≠ n := fun h ↦ hjl (Fin.ext (by dsimp [last]; omega))
            rcases hcoord j hji with h | h <;>
              rw [pythagoreanSmallCenter_apply, ite_eq_right hjn] at h <;>
              exact ⟨by linarith, by linarith⟩
      · dsimp only; rw [pythagoreanBigCenter_apply]
        split_ifs <;> exact ⟨by linarith, by linarith⟩
  refine ⟨hlast, fun j hji hjlt ↦ ?_⟩
  rcases hcoord j hji with h | h <;>
    rw [pythagoreanSmallCenter_apply, ite_eq_right (by omega : j.val + 1 ≠ n)] at h
  · exact Or.inl (by linarith)
  · exact Or.inr (by linarith)

/-- In dimension `n ≥ 2` with `0 < p < q`, when `𝒯` is a `{p, q}`-lattice hypercube tiling
containing the normalized cubes `T = [0, q]^n` and `S = [0, p]^{n-1} × [q, q + p]`, if `(ci, q)`
properly touches `S` on `x_i = p` and `(cj, q)` properly touches `S` on `x_j = p` for distinct
`i, j < n - 1`, then `ci j = q / 2 ↔ cj i = p - q / 2` and `ci j + cj i = p`. -/
theorem complementarity_of_bigCubes_touching_small {𝒯 : Set ((Fin n → ℝ) × ℝ)} {p q : ℝ}
    (hn : 2 ≤ n) (hlat : IsLatticeHypercubeTiling 𝒯) (hsides : ∀ t ∈ 𝒯, t.2 = p ∨ t.2 = q)
    (hp : 0 < p) (hpq : p < q)
    (hT : (pythagoreanBigCenter n q, q) ∈ 𝒯) (hS : (pythagoreanSmallCenter n p q, p) ∈ 𝒯)
    {i j : Fin n} (hi : i.val + 1 < n) (hj : j.val + 1 < n) (hij : i ≠ j) {ci cj : Fin n → ℝ}
    (hci_mem : (ci, q) ∈ 𝒯)
    (htouch_i : HypercubesProperlyTouch (pythagoreanSmallCenter n p q) p ci q)
    (hci_i : ci i = p + q / 2) (hcj_mem : (cj, q) ∈ 𝒯)
    (htouch_j : HypercubesProperlyTouch (pythagoreanSmallCenter n p q) p cj q)
    (hcj_j : cj j = p + q / 2) :
    (ci j = q / 2 ↔ cj i = p - q / 2) ∧ ci j + cj i = p := by
  let last : Fin n := ⟨n - 1, by omega⟩
  obtain ⟨hci_last, hci_other⟩ :=
    touching_small_coords_normalized hn hlat hsides hp hpq hT hS hi hci_mem htouch_i hci_i
  obtain ⟨hcj_last, hcj_other⟩ :=
    touching_small_coords_normalized hn hlat hsides hp hpq hT hS hj hcj_mem htouch_j hcj_j
  have hmem_open : ∀ (c : Fin n → ℝ) (wi wj wl : ℝ),
      (c i - q / 2 < wi ∧ wi < c i + q / 2) → (c j - q / 2 < wj ∧ wj < c j + q / 2) →
      (c last - q / 2 < wl ∧ wl < c last + q / 2) →
      (∀ m, m ≠ i → m ≠ j → m ≠ last → c m = q / 2 ∨ c m = p - q / 2) →
      (fun m ↦ if m = i then wi else if m = j then wj else if m = last then wl else p / 2) ∈
        openHypercube c q := fun c wi wj wl h1 h2 h3 hall ↦
    mem_openHypercube_iff.mpr fun m ↦ by
      by_cases hmi : m = i
      · subst hmi; rwa [ite_eq_left rfl]
      · rw [ite_eq_right hmi]; by_cases hmj : m = j
        · subst hmj; rwa [ite_eq_left rfl]
        · rw [ite_eq_right hmj]; by_cases hml : m = last
          · subst hml; rwa [ite_eq_left rfl]
          · rw [ite_eq_right hml]
            rcases hall m hmi hmj hml with hm | hm <;> exact ⟨by linarith, by linarith⟩
  have hci_all : ∀ m, m ≠ i → m ≠ j → m ≠ last → ci m = q / 2 ∨ ci m = p - q / 2 :=
    fun m hmi _ hml ↦ hci_other m hmi (by have : m.val ≠ n - 1 := fun h ↦ hml (Fin.ext h); omega)
  have hcj_all : ∀ m, m ≠ i → m ≠ j → m ≠ last → cj m = q / 2 ∨ cj m = p - q / 2 :=
    fun m _ hmj hml ↦ hcj_other m hmj (by have : m.val ≠ n - 1 := fun h ↦ hml (Fin.ext h); omega)
  rcases hci_other j (Ne.symm hij) hj with h1 | h1 <;> rcases hcj_other i hij hi with h2 | h2
  · exfalso
    have hne : (ci, q) ≠ (cj, q) := fun h ↦ by have := congr_fun (congr_arg Prod.fst h) i; linarith
    exact disjoint_open_of_mem hlat.1 hci_mem hcj_mem hne _
      (hmem_open ci ((p + q) / 2) ((p + q) / 2) (q + q / 2)
        ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩ hci_all)
      (hmem_open cj ((p + q) / 2) ((p + q) / 2) (q + q / 2)
        ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩ hcj_all)
  · exact ⟨⟨fun _ ↦ h2, fun _ ↦ h1⟩, by linarith⟩
  · exact ⟨⟨fun h ↦ by linarith, fun h ↦ by linarith⟩, by linarith⟩
  · exfalso
    let ci' : Fin n → ℝ := 2 • pythagoreanSmallCenter n p q - ci
    have hci'_mem : (ci', q) ∈ 𝒯 :=
      pointReflection_mem_tiling hlat hsides hp hpq ⟨pythagoreanBigCenter n q, hT⟩ hS hci_mem
    have hci'_at : ∀ m, ci' m = 2 * pythagoreanSmallCenter n p q m - ci m := fun m ↦ by
      dsimp only [ci']; rw [two_nsmul]; simp only [Pi.sub_apply, Pi.add_apply]; ring
    have hci'_i : ci' i = -(q / 2) := by
      rw [hci'_at i, pythagoreanSmallCenter_apply, ite_eq_right (by omega : i.val + 1 ≠ n)]
      linarith
    have hci'_j : ci' j = q / 2 := by
      rw [hci'_at j, pythagoreanSmallCenter_apply, ite_eq_right (by omega : j.val + 1 ≠ n)]
      linarith
    have hci'_l : ci' last = p + q / 2 := by
      rw [hci'_at last, pythagoreanSmallCenter_apply, ite_eq_left (by dsimp [last]; omega)]
      linarith
    have hci'_all : ∀ m, m ≠ i → m ≠ j → m ≠ last → ci' m = q / 2 ∨ ci' m = p - q / 2 :=
      fun m hmi hmj hml ↦ by
        rw [hci'_at m, pythagoreanSmallCenter_apply,
          ite_eq_right (by have : m.val ≠ n - 1 := fun h ↦ hml (Fin.ext h); omega)]
        exact (hci_all m hmi hmj hml).elim
          (fun hm ↦ Or.inr (by linarith)) (fun hm ↦ Or.inl (by linarith))
    have hne' : (ci', q) ≠ (cj, q) := fun h ↦ by
      have := congr_fun (congr_arg Prod.fst h) i; linarith
    exact disjoint_open_of_mem hlat.1 hci'_mem hcj_mem hne' _
      (hmem_open ci' ((p - q) / 2) ((p + q) / 2) (q + p / 2)
        ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩ hci'_all)
      (hmem_open cj ((p - q) / 2) ((p + q) / 2) (q + p / 2)
        ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩ hcj_all)

/-! ### Lemma 6: Unique neighbour `T_i` and coordinate-free relation `IsNuNeighbour` -/

private lemma unique_small_cube_on_top_facet {𝒯 : Set ((Fin n → ℝ) × ℝ)} {p q : ℝ}
    (hn : 2 ≤ n) (hlat : IsLatticeHypercubeTiling 𝒯) (hsides : ∀ t ∈ 𝒯, t.2 = p ∨ t.2 = q)
    (hp : 0 < p) (hpq : p < q)
    (hT : (pythagoreanBigCenter n q, q) ∈ 𝒯) (hS : (pythagoreanSmallCenter n p q, p) ∈ 𝒯)
    {s' : Fin n → ℝ} (hs' : (s', p) ∈ 𝒯)
    (htouch : HypercubesProperlyTouch s' p (pythagoreanBigCenter n q) q)
    (hlast : s' ⟨n - 1, by omega⟩ = q + p / 2) : s' = pythagoreanSmallCenter n p q := by
  let last : Fin n := ⟨n - 1, by omega⟩
  obtain ⟨k, _, hother⟩ := coords_of_small_big_properlyTouch hlat hsides hp hpq hs' hT htouch
  have hklast : k = last := by
    by_contra hne; have := hother last (Ne.symm hne)
    rw [pythagoreanBigCenter_apply, hlast, show q / 2 - (q + p / 2) = -((p + q) / 2) by ring,
      abs_neg, abs_of_pos (by linarith)] at this; linarith
  rcases hklast.symm with rfl
  by_contra hne
  have hT2 := lattice_translate_mem hlat hS hs' hT
  have hTne : (pythagoreanBigCenter n q, q) ≠
      (pythagoreanBigCenter n q + (s' - pythagoreanSmallCenter n p q), q) := fun h ↦
    hne (sub_eq_zero.mp (by
      simpa using (congr_arg (· - pythagoreanBigCenter n q) (congr_arg Prod.fst h)).symm))
  obtain ⟨j, hj⟩ := (disjoint_openHypercube_iff (by linarith) (by linarith)).mp
    (hlat.1.disjoint_openHypercube hT hT2 hTne)
  rw [show pythagoreanBigCenter n q j -
      (pythagoreanBigCenter n q + (s' - pythagoreanSmallCenter n p q)) j =
      pythagoreanSmallCenter n p q j - s' j by simp] at hj
  by_cases hjl : j = last
  · subst hjl
    rw [pythagoreanSmallCenter_apply, ite_eq_left (by dsimp [last]; omega), hlast, sub_self,
      abs_zero] at hj; linarith
  · rw [pythagoreanSmallCenter_apply,
      ite_eq_right (fun h ↦ hjl (Fin.ext (by dsimp [last]; omega)))] at hj
    have h1 := (abs_eq (by linarith : 0 ≤ (q - p) / 2)).mp (hother j hjl)
    rw [pythagoreanBigCenter_apply] at h1
    rcases h1 with h | h
    · rw [show 0 + p / 2 - s' j = 0 by linarith, abs_zero] at hj; linarith
    · rw [show 0 + p / 2 - s' j = -(q - p) by linarith, abs_neg, abs_of_pos (by linarith)] at hj
      linarith

private lemma lower_last_ge_two_q_above_F {𝒯 : Set ((Fin n → ℝ) × ℝ)} {p q : ℝ}
    (hn : 2 ≤ n) (hlat : IsLatticeHypercubeTiling 𝒯) (hsides : ∀ t ∈ 𝒯, t.2 = p ∨ t.2 = q)
    (hp : 0 < p) (hpq : p < q)
    (hT : (pythagoreanBigCenter n q, q) ∈ 𝒯) (hS : (pythagoreanSmallCenter n p q, p) ∈ 𝒯)
    {t : (Fin n → ℝ) × ℝ} (ht : t ∈ 𝒯) {w : Fin n → ℝ} (hw : w ∈ openHypercube t.1 t.2)
    (hw_box : ∀ j : Fin n, j.val + 1 < n → 0 < w j ∧ w j < q)
    (hw_out : ∃ j₀ : Fin n, j₀.val + 1 < n ∧ p < w j₀)
    (hw_hi : 2 * q < w ⟨n - 1, by omega⟩) : 2 * q ≤ t.1 ⟨n - 1, by omega⟩ - t.2 / 2 := by
  let last : Fin n := ⟨n - 1, by omega⟩
  by_contra hlt; push Not at hlt
  let zlast : ℝ := (max q (t.1 last - t.2 / 2) + 2 * q) / 2
  have hmax_lt : max q (t.1 last - t.2 / 2) < 2 * q := max_lt (by linarith) hlt
  have hml := le_max_left q (t.1 last - t.2 / 2); have hmr := le_max_right q (t.1 last - t.2 / 2)
  have htu : zlast < t.1 last + t.2 / 2 := by
    dsimp only [zlast]; linarith [(mem_openHypercube_iff.mp hw last).2]
  obtain ⟨δ₀, hδ₀_pos, hδ₀_lt⟩ := exists_pos_forall_lt
    (fun j : Fin n ↦ min (2 * q - zlast) (min ((t.1 last + t.2 / 2) - zlast)
      (if h : j.val + 1 < n then min (q - w j) ((t.1 j + t.2 / 2) - w j) else 1))) fun j ↦ by
      refine lt_min (by dsimp only [zlast]; linarith) (lt_min (by linarith) ?_)
      split_ifs with h
      · exact lt_min (sub_pos.mpr (hw_box j h).2) (sub_pos.mpr (mem_openHypercube_iff.mp hw j).2)
      · exact zero_lt_one
  have hδ₀_last := hδ₀_lt last; simp only [lt_min_iff] at hδ₀_last
  have hδ₀_j : ∀ j : Fin n, j.val + 1 < n → w j + δ₀ < q ∧ w j + δ₀ < t.1 j + t.2 / 2 :=
    fun j hj ↦ by
      have h := hδ₀_lt j; simp only [lt_min_iff, dite_eq_left hj] at h
      exact ⟨by linarith, by linarith⟩
  let y : Fin n → ℝ := Function.update w last q
  obtain ⟨B, hB, δ, hδ_pos, hδ_le, hoct⟩ := exists_tile_covering_octant hlat.1 hp
    (min_side_ge_p hsides hpq) y (fun _ ↦ 1) (fun _ ↦ Or.inl rfl) hδ₀_pos
  have hB_face : B ≠ (pythagoreanBigCenter n q, q) ∧ B.1 last - B.2 / 2 = q := by
    simpa [y] using octant_lower_face_eq hlat.1 hB hT (fun _ ↦ Or.inl rfl) hδ_pos hoct last rfl
      (by dsimp only [y]; rw [Function.update_self, pythagoreanBigCenter_apply]; ring)
      fun j hjl ↦ octantInTile_pos rfl (by
        have hjlt : j.val + 1 < n := by have : j.val ≠ n - 1 := fun h ↦ hjl (Fin.ext h); omega
        dsimp only [y]; rw [Function.update_of_ne hjl, pythagoreanBigCenter_apply]
        exact ⟨by linarith [(hw_box j hjlt).1], by linarith [(hw_box j hjlt).2]⟩)
  have hB_touch : HypercubesProperlyTouch B.1 B.2 (pythagoreanBigCenter n q) q :=
    hypercubesProperlyTouch_iff.mpr ⟨last, by
      rw [pythagoreanBigCenter_apply, show B.1 last - q / 2 = (B.2 + q) / 2 by linarith [hB_face.2],
        abs_of_pos (by linarith [hlat.1.pos hB])],
      fun j hjl ↦ by
        have hjlt : j.val + 1 < n := by have : j.val ≠ n - 1 := fun h ↦ hjl (Fin.ext h); omega
        have hj := hoct j; rw [ite_eq_left rfl] at hj
        simp only [y, Function.update_of_ne hjl] at hj; rw [pythagoreanBigCenter_apply]
        exact abs_lt.mpr ⟨by linarith [(hw_box j hjlt).1], by linarith [(hδ₀_j j hjlt).1]⟩⟩
  have hB_big : B.2 = q := (hsides B hB).resolve_left fun hpB ↦ by
    have hB' : (B.1, p) ∈ 𝒯 := by rwa [show (B.1, p) = B from Prod.ext rfl hpB.symm]
    have hBeq := unique_small_cube_on_top_facet hn hlat hsides hp hpq hT hS hB'
      (hpB ▸ hB_touch) (by linarith [hB_face.2])
    rcases hw_out with ⟨j₀, hj₀lt, hwj₀⟩
    have hj₀l : j₀ ≠ last := fun h ↦ by have := congr_arg Fin.val h; dsimp [last] at this; omega
    have hj₀ := hoct j₀; rw [ite_eq_left rfl] at hj₀
    simp only [y, Function.update_of_ne hj₀l, hBeq, hpB, pythagoreanSmallCenter_apply,
      ite_eq_right (by omega : j₀.val + 1 ≠ n)] at hj₀; linarith
  have hBt : B = t := by
    by_contra hne
    refine disjoint_open_of_mem hlat.1 hB ht hne
      (fun j ↦ if j = last then zlast + δ / 2 else w j + δ / 2)
      (mem_openHypercube_iff.mpr fun j ↦ ?_) (mem_openHypercube_iff.mpr fun j ↦ ?_)
    · by_cases hjl : j = last
      · subst hjl; rw [ite_eq_left rfl]
        exact ⟨by dsimp only [zlast]; linarith [hB_face.2], by linarith [hB_face.2]⟩
      · rw [ite_eq_right hjl]; have hj := hoct j; rw [ite_eq_left rfl] at hj
        simp only [y, Function.update_of_ne hjl] at hj; exact ⟨by linarith, by linarith⟩
    · by_cases hjl : j = last
      · subst hjl; rw [ite_eq_left rfl]; exact ⟨by dsimp only [zlast]; linarith, by linarith⟩
      · rw [ite_eq_right hjl]
        have hjlt : j.val + 1 < n := by have : j.val ≠ n - 1 := fun h ↦ hjl (Fin.ext h); omega
        have := mem_openHypercube_iff.mp hw j; exact ⟨by linarith, by linarith [(hδ₀_j j hjlt).2]⟩
  subst hBt; linarith [(mem_openHypercube_iff.mp hw last).2, hB_face.2]

private lemma same_small_cube_on_segment {𝒯 : Set ((Fin n → ℝ) × ℝ)} {p q : ℝ}
    (hlat : IsLatticeHypercubeTiling 𝒯) (hsides : ∀ t ∈ 𝒯, t.2 = p ∨ t.2 = q)
    (hp : 0 < p) (hpq : p < q) (hbig : ∃ c, (c, q) ∈ 𝒯) {u v : Fin n → ℝ}
    (hseg_small : ∀ s ∈ Set.Icc (0 : ℝ) 1, ∀ t ∈ 𝒯,
      ((1 - s) • u + s • v) ∈ closedHypercube t.1 t.2 → t.2 = p) :
    ∃ c : Fin n → ℝ, (c, p) ∈ 𝒯 ∧ u ∈ closedHypercube c p ∧ v ∈ closedHypercube c p := by
  let γ : ℝ → (Fin n → ℝ) := fun s ↦ (1 - s) • u + s • v
  have hγ_cont : Continuous γ :=
    (continuous_const.sub continuous_id).smul continuous_const |>.add
      (continuous_id.smul continuous_const)
  have hbdd : Bornology.IsBounded (γ '' Set.Icc (0 : ℝ) 1) :=
    (isCompact_Icc.image hγ_cont).isBounded
  have hfin := hlat.1.finite_inter_bounded hp (min_side_ge_p hsides hpq) hbdd
  let F : Finset ((Fin n → ℝ) × ℝ) := hfin.toFinset
  obtain ⟨t₀, ht₀, hu₀⟩ := hlat.1.covers u
  have hu_eq : γ 0 = u := by simp [γ]
  have hv_eq : γ 1 = v := by simp [γ]
  have ht₀_small : t₀.2 = p :=
    hseg_small 0 ⟨le_rfl, zero_le_one⟩ t₀ ht₀ (by simpa [γ] using hu₀)
  have ht₀_mem : (t₀.1, p) ∈ 𝒯 := by rwa [show (t₀.1, p) = t₀ from Prod.ext rfl ht₀_small.symm]
  let A : Set ℝ := γ ⁻¹' closedHypercube t₀.1 t₀.2
  let B : Set ℝ := ⋃ t ∈ F.erase t₀, γ ⁻¹' closedHypercube t.1 t.2
  have hA_closed : IsClosed A := (isClosed_closedHypercube t₀.1 t₀.2).preimage hγ_cont
  have hB_closed : IsClosed B := (F.erase t₀).finite_toSet.isClosed_biUnion fun t _ ↦
    (isClosed_closedHypercube t.1 t.2).preimage hγ_cont
  have hcov : Set.Icc (0 : ℝ) 1 ⊆ A ∪ B := fun s hs ↦ by
    obtain ⟨t, ht, hst⟩ := hlat.1.covers (γ s)
    by_cases heq : t = t₀
    · exact Or.inl (by dsimp only [A]; rw [Set.mem_preimage, ← heq]; exact hst)
    · exact Or.inr (Set.mem_biUnion (Finset.mem_erase.mpr
        ⟨heq, hfin.mem_toFinset.mpr ⟨ht, γ s, hst, s, hs, rfl⟩⟩) hst)
  have hdisj : ∀ s ∈ Set.Icc (0 : ℝ) 1, s ∈ A → s ∈ B → False := fun s hs hA hB ↦ by
    obtain ⟨t, ht_er, hst⟩ := Set.mem_iUnion₂.mp hB
    have hne : t ≠ t₀ := (Finset.mem_erase.mp ht_er).1
    have ht : t ∈ 𝒯 := (hfin.mem_toFinset.mp (Finset.mem_erase.mp ht_er).2).1
    have ht_small : t.2 = p := hseg_small s hs t ht hst
    have ht_mem : (t.1, p) ∈ 𝒯 := by rwa [show (t.1, p) = t from Prod.ext rfl ht_small.symm]
    exact Set.disjoint_left.mp
      (lemma3_small_cubes_disjoint hlat hp hpq hbig ht_mem ht₀_mem
        (fun h ↦ hne (Prod.ext h (ht_small.trans ht₀_small.symm))))
      (ht_small ▸ hst) (ht₀_small ▸ hA)
  have h0A : (0 : ℝ) ∈ A := by simp [A, hu_eq, hu₀]
  have hsubA : Set.Icc (0 : ℝ) 1 ⊆ A := fun s hs ↦
    (hcov hs).resolve_right fun hB ↦ by
      have h0I : (0 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
      have hcov_c : Set.Icc (0 : ℝ) 1 ⊆ Aᶜ ∪ Bᶜ := fun x hx ↦
        (em (x ∈ A)).elim (fun hA ↦ Or.inr (hdisj x hx hA)) Or.inl
      obtain ⟨x, hx, hxA, hxB⟩ := (isConnected_Icc (zero_le_one : (0 : ℝ) ≤ 1)).isPreconnected
        Aᶜ Bᶜ hA_closed.isOpen_compl hB_closed.isOpen_compl hcov_c
        ⟨s, hs, fun hA ↦ hdisj s hs hA hB⟩ ⟨0, h0I, hdisj 0 h0I h0A⟩
      exact (hcov hx).elim hxA hxB
  have hv₀ : v ∈ closedHypercube t₀.1 t₀.2 := by
    have := hsubA ⟨zero_le_one, le_rfl⟩; rwa [Set.mem_preimage, hv_eq] at this
  exact ⟨t₀.1, ht₀_mem, ht₀_small ▸ hu₀, ht₀_small ▸ hv₀⟩

/-- In dimension `n ≥ 2` with `0 < p < q`, in any `{p, q}`-lattice hypercube tiling `𝒯`
containing the normalized cubes `T = [0, q]^n` and `S = [0, p]^{n-1} × [q, q + p]`, there exists
a unique coordinate `i` with `i.val + 1 < n` such that the cube of side `q` with lower corner `p`
in coordinate `i`, `q` in coordinate `n - 1`, and `0` elsewhere belongs to `𝒯`. -/
theorem lemma6_unique_neighbour {𝒯 : Set ((Fin n → ℝ) × ℝ)} {p q : ℝ}
    (hn : 2 ≤ n) (hlat : IsLatticeHypercubeTiling 𝒯) (hsides : ∀ t ∈ 𝒯, t.2 = p ∨ t.2 = q)
    (hp : 0 < p) (hpq : p < q)
    (hT : (pythagoreanBigCenter n q, q) ∈ 𝒯)
    (hS : (pythagoreanSmallCenter n p q, p) ∈ 𝒯) :
    ∃! i : Fin n, i.val + 1 < n ∧
      (fun j ↦ (if j = i then p else if j.val + 1 = n then q else 0) + q / 2, q) ∈ 𝒯 := by
  let last : Fin n := ⟨n - 1, by omega⟩
  have hbig : ∃ c, (c, q) ∈ 𝒯 := ⟨pythagoreanBigCenter n q, hT⟩
  have hlt_iff : ∀ j : Fin n, j ≠ last ↔ j.val + 1 < n := fun j ↦
    ⟨fun h ↦ by have : j.val ≠ n - 1 := fun h' ↦ h (Fin.ext h'); omega,
     fun h h' ↦ by have := congr_arg Fin.val h'; dsimp [last] at this; omega⟩
  let cTn : Fin n → ℝ := fun j ↦ (if j = last then q + p else p - q) + q / 2
  have hTn : (cTn, q) ∈ 𝒯 := by
    have hrefl := pointReflection_mem_tiling hlat hsides hp hpq hbig hS hT
    have heq : 2 • pythagoreanSmallCenter n p q - pythagoreanBigCenter n q = cTn := by
      ext j; rw [two_nsmul]; simp only [Pi.sub_apply, Pi.add_apply, pythagoreanSmallCenter_apply,
        pythagoreanBigCenter_apply, cTn]
      by_cases hjl : j = last
      · subst hjl; rw [ite_eq_left rfl, ite_eq_left (by dsimp [last]; omega)]; ring
      · rw [ite_eq_right hjl, ite_eq_right (by have := (hlt_iff j).mp hjl; omega)]; ring
    rwa [heq] at hrefl
  let y₀ : Fin n → ℝ := fun _ ↦ q
  let σ₀ : Fin n → ℝ := fun j ↦ if j = last then 1 else -1
  have hσ₀ : ∀ j, σ₀ j = 1 ∨ σ₀ j = -1 := fun j ↦ by dsimp only [σ₀]; split_ifs <;> simp
  have hσ₀_ne : ∀ j ≠ last, σ₀ j ≠ 1 := fun j hjl ↦ by
    dsimp only [σ₀]; rw [ite_eq_right hjl]; norm_num
  obtain ⟨T', hT', δ, hδ_pos, hδ_le, hoct'⟩ := exists_tile_covering_octant hlat.1 hp
    (min_side_ge_p hsides hpq) y₀ σ₀ hσ₀ (lt_min hp (by linarith : 0 < q - p))
  simp only [le_min_iff] at hδ_le
  have hT'_last := octant_lower_face_eq hlat.1 hT' hT hσ₀ hδ_pos hoct' last (by simp [σ₀])
    (by dsimp only [y₀]; rw [pythagoreanBigCenter_apply]; ring) fun j hjl ↦
      octantInTile_neg (by simp [σ₀, hjl])
        (by dsimp only [y₀]; rw [pythagoreanBigCenter_apply]; exact ⟨by linarith, by linarith⟩)
  have hT'_touch : HypercubesProperlyTouch T'.1 T'.2 (pythagoreanBigCenter n q) q :=
    hypercubesProperlyTouch_iff.mpr ⟨last, by
      rw [pythagoreanBigCenter_apply,
        show T'.1 last - q / 2 = (T'.2 + q) / 2 by linarith [hT'_last.2],
        abs_of_pos (by linarith [hlat.1.pos hT'])],
      fun j hjl ↦ by
        have hj := hoct' j; rw [ite_eq_right (hσ₀_ne j hjl)] at hj
        rw [pythagoreanBigCenter_apply]; exact abs_lt.mpr ⟨by linarith, by linarith⟩⟩
  have hT'_big : T'.2 = q := (hsides T' hT').resolve_left fun hp' ↦ by
    have hT'p : (T'.1, p) ∈ 𝒯 := by rwa [show (T'.1, p) = T' from Prod.ext rfl hp'.symm]
    have hEq := unique_small_cube_on_top_facet hn hlat hsides hp hpq hT hS hT'p
      (hp' ▸ hT'_touch) (by linarith [hT'_last.2])
    have hi0 : (⟨0, by omega⟩ : Fin n) ≠ last := (hlt_iff _).mpr (by dsimp only; omega)
    have h0 := hoct' ⟨0, by omega⟩; rw [ite_eq_right (hσ₀_ne _ hi0)] at h0
    rw [hEq, hp', pythagoreanSmallCenter_apply, ite_eq_right (by dsimp only; omega)] at h0; linarith
  have hT'_mem : (T'.1, q) ∈ 𝒯 := by rwa [show (T'.1, q) = T' from Prod.ext rfl hT'_big.symm]
  let x : Fin n → ℝ := fun j ↦ T'.1 j - q / 2
  have hx_last : x last = q := by dsimp only [x]; linarith [hT'_last.2]
  have hx_bounds : ∀ j ≠ last, 0 ≤ x j ∧ x j < q := fun j hjl ↦ by
    have hj := hoct' j; rw [ite_eq_right (hσ₀_ne j hjl)] at hj
    dsimp only [x, y₀] at hj ⊢; rw [hT'_big] at hj; exact ⟨by linarith, by linarith⟩
  have hex_i₁ : ∃ i₁ : Fin n, i₁ ≠ last ∧ p ≤ x i₁ := by
    by_contra hall; push Not at hall
    refine disjoint_open_of_mem hlat.1 hT'_mem hS
      (fun h ↦ by have := congr_arg Prod.snd h; linarith)
      (fun j ↦ if j = last then q + p / 2 else (max 0 (x j) + p) / 2)
      (mem_openHypercube_iff.mpr fun j ↦ ?_) (mem_openHypercube_iff.mpr fun j ↦ ?_)
    · by_cases hjl : j = last
      · subst hjl; rw [ite_eq_left rfl]; dsimp only [x] at hx_last; exact ⟨by linarith, by linarith⟩
      · rw [ite_eq_right hjl]; have hjb := hx_bounds j hjl
        have hmax := max_lt hp (hall j hjl)
        dsimp only [x] at hjb ⊢; exact ⟨by linarith [le_max_right (0 : ℝ) (x j)], by linarith⟩
    · dsimp only; rw [pythagoreanSmallCenter_apply]; by_cases hjl : j = last
      · subst hjl; rw [ite_eq_left rfl, ite_eq_left (by dsimp [last]; omega)]
        exact ⟨by linarith, by linarith⟩
      · rw [ite_eq_right hjl, ite_eq_right (by have := (hlt_iff j).mp hjl; omega)]
        have hmax := max_lt hp (hall j hjl)
        exact ⟨by linarith [le_max_left (0 : ℝ) (x j)], by linarith⟩
  obtain ⟨i₁, hi₁_ne, hxi₁_ge⟩ := hex_i₁
  let cT'' : Fin n → ℝ := cTn + (T'.1 - pythagoreanBigCenter n q)
  have hT'' : (cT'', q) ∈ 𝒯 := lattice_translate_mem hlat hT hT'_mem hTn
  have hcT''_last : cT'' last = 2 * q + p + q / 2 := by
    dsimp only [cT'', cTn]; simp only [Pi.add_apply, Pi.sub_apply, ↓reduceIte,
      pythagoreanBigCenter_apply]; dsimp only [x] at hx_last; linarith
  have hcT''_other : ∀ j ≠ last, cT'' j = p - q + x j + q / 2 := fun j hjl ↦ by
    dsimp only [cT'', cTn, x]
    simp only [Pi.add_apply, Pi.sub_apply, ite_eq_right hjl, pythagoreanBigCenter_apply]; ring
  have hopenE_small : ∀ z : Fin n → ℝ,
      (∀ j ≠ last, max 0 (p - q + x j) < z j ∧ z j < min q (p + x j)) →
      (∃ j₀ ≠ last, p < z j₀) → 2 * q < z last → z last < 2 * q + p →
      ∀ t ∈ 𝒯, z ∈ closedHypercube t.1 t.2 → t.2 = p := by
    intro z hz_box ⟨j₀, hj₀_ne, hzj₀⟩ hz_lo hz_hi t ht hzt
    let U : Set (Fin n → ℝ) :=
      (⋂ j : {j : Fin n // j ≠ last},
        {w : Fin n → ℝ | max 0 (p - q + x j.1) < w j.1 ∧ w j.1 < min q (p + x j.1)}) ∩
      ({w : Fin n → ℝ | p < w j₀} ∩
        ({w : Fin n → ℝ | 2 * q < w last} ∩ {w : Fin n → ℝ | w last < 2 * q + p}))
    have hU_open : IsOpen U :=
      (isOpen_iInter_of_finite fun j : {j : Fin n // j ≠ last} ↦
        (isOpen_lt continuous_const (continuous_apply j.1)).inter
          (isOpen_lt (continuous_apply j.1) continuous_const)).inter
        ((isOpen_lt continuous_const (continuous_apply j₀)).inter
          ((isOpen_lt continuous_const (continuous_apply last)).inter
            (isOpen_lt (continuous_apply last) continuous_const)))
    have hz_cl : z ∈ closure (openHypercube t.1 t.2) := by
      rwa [closure_openHypercube t.1 (hlat.1.pos ht)]
    obtain ⟨w, ⟨hw_iInter, hwj₀, hw_lo, hw_hi⟩, hwt⟩ := mem_closure_iff.mp hz_cl U hU_open
      ⟨Set.mem_iInter.mpr fun j ↦ hz_box j.1 j.2, hzj₀, hz_lo, hz_hi⟩
    have hw_box : ∀ j ≠ last, max 0 (p - q + x j) < w j ∧ w j < min q (p + x j) :=
      fun j hjl ↦ Set.mem_iInter.mp hw_iInter ⟨j, hjl⟩
    have hlb : 2 * q ≤ t.1 last - t.2 / 2 :=
      lower_last_ge_two_q_above_F hn hlat hsides hp hpq hT hS ht hwt
        (fun j hjlt ↦ let hjl := (hlt_iff j).mpr hjlt;
          ⟨lt_of_le_of_lt (le_max_left _ _) (hw_box j hjl).1,
           lt_of_lt_of_le (hw_box j hjl).2 (min_le_left _ _)⟩)
        ⟨j₀, (hlt_iff j₀).mp hj₀_ne, hwj₀⟩ hw_lo
    have hw_hi' : w last < 2 * q + p := hw_hi
    have hub := (upper_bound_of_adjacent_tile hlat.1 ht hT'' hwt last
      (by dsimp only; rw [hcT''_last]; linarith) fun j hjl ↦ by
        dsimp only; rw [hcT''_other j hjl]; have := hw_box j hjl
        exact ⟨by linarith [le_max_right (0 : ℝ) (p - q + x j)],
          by linarith [min_le_right q (p + x j)]⟩).2
    exact (hsides t ht).resolve_right (by dsimp only at hub; linarith)
  have hclaim1 : ∀ i₂ : Fin n, i₂ ≠ last → i₂ ≠ i₁ → x i₂ = 0 := by
    intro i₂ hi₂_last hi₂_i₁; by_contra hne0
    have hxi₂_pos : 0 < x i₂ := lt_of_le_of_ne (hx_bounds i₂ hi₂_last).1 (Ne.symm hne0)
    obtain ⟨ε, hε_pos, hε_lt⟩ := exists_pos_forall_lt
      (fun j : Fin n ↦ min (p / 3) (min (q - p) (min (x i₂)
        (if j = last then 1 else (q - x j) / 3)))) fun j ↦ by
        refine lt_min (by linarith) (lt_min (by linarith) (lt_min hxi₂_pos ?_))
        split_ifs with h
        · exact zero_lt_one
        · exact div_pos (sub_pos.mpr (hx_bounds j h).2) (by norm_num)
    have hε_last := hε_lt last; simp only [lt_min_iff] at hε_last
    have hε_all : ∀ j ≠ last, 3 * ε < q - x j := fun j hjl ↦ by
      have h := hε_lt j; simp only [lt_min_iff, ite_eq_right hjl] at h; linarith
    let pt : ℝ → ℝ → (Fin n → ℝ) := fun a b j ↦
      if j = last then 2 * q + ε else if j = i₁ then a else if j = i₂ then b else p - ε
    have hseg : ∀ (a₁ b₁ a₂ b₂ : ℝ),
        (p - 3 * ε ≤ a₁ ∧ a₁ ≤ p + ε) → (p - 3 * ε ≤ a₂ ∧ a₂ ≤ p + ε) →
        (p - 3 * ε ≤ b₁ ∧ b₁ ≤ p + ε) → (p - 3 * ε ≤ b₂ ∧ b₂ ≤ p + ε) →
        ((a₁ = p + ε ∧ a₂ = p + ε) ∨ (b₁ = p + ε ∧ b₂ = p + ε)) →
        ∃ c : Fin n → ℝ, (c, p) ∈ 𝒯 ∧ pt a₁ b₁ ∈ closedHypercube c p ∧
          pt a₂ b₂ ∈ closedHypercube c p := fun a₁ b₁ a₂ b₂ ha₁ ha₂ hb₁ hb₂ hfix ↦
      same_small_cube_on_segment hlat hsides hp hpq hbig fun s hs t ht hmem ↦
        hopenE_small ((1 - s) • pt a₁ b₁ + s • pt a₂ b₂) (fun j hjl ↦ by
          simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, pt, ite_eq_right hjl]
          have hjb := hx_bounds j hjl; have hjε := hε_all j hjl
          by_cases hj1 : j = i₁
          · subst hj1; simp only [↓reduceIte]
            have : p - 3 * ε ≤ (1 - s) * a₁ + s * a₂ := by nlinarith [hs.1, hs.2]
            have : (1 - s) * a₁ + s * a₂ ≤ p + ε := by nlinarith [hs.1, hs.2]
            exact ⟨max_lt (by linarith) (by linarith), lt_min (by linarith) (by linarith)⟩
          · simp only [hj1, ↓reduceIte]; by_cases hj2 : j = i₂
            · subst hj2; simp only [↓reduceIte]
              have : p - 3 * ε ≤ (1 - s) * b₁ + s * b₂ := by nlinarith [hs.1, hs.2]
              have : (1 - s) * b₁ + s * b₂ ≤ p + ε := by nlinarith [hs.1, hs.2]
              exact ⟨max_lt (by linarith) (by linarith), lt_min (by linarith) (by linarith)⟩
            · simp only [hj2, ↓reduceIte]
              rw [show (1 - s) * (p - ε) + s * (p - ε) = p - ε by ring]
              exact ⟨max_lt (by linarith) (by linarith), lt_min (by linarith) (by linarith)⟩)
          (hfix.elim
            (fun ⟨h1, h2⟩ ↦ ⟨i₁, hi₁_ne, by
              simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, pt, ite_eq_right hi₁_ne,
                ↓reduceIte, h1, h2]; linarith⟩)
            (fun ⟨h1, h2⟩ ↦ ⟨i₂, hi₂_last, by
              simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, pt, ite_eq_right hi₂_last,
                ite_eq_right hi₂_i₁, ↓reduceIte, h1, h2]; linarith⟩))
          (by simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, pt, ↓reduceIte]; linarith)
          (by simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, pt, ↓reduceIte]; linarith)
          t ht hmem
    obtain ⟨c₁, hc₁, hx₁_c₁, hxc_c₁⟩ := hseg (p - 3 * ε) (p + ε) (p + ε) (p + ε)
      ⟨le_rfl, by linarith⟩ ⟨by linarith, le_rfl⟩ ⟨by linarith, le_rfl⟩ ⟨by linarith, le_rfl⟩
      (Or.inr ⟨rfl, rfl⟩)
    obtain ⟨c₂, hc₂, hxc_c₂, hx₂_c₂⟩ := hseg (p + ε) (p + ε) (p + ε) (p - 3 * ε)
      ⟨by linarith, le_rfl⟩ ⟨by linarith, le_rfl⟩ ⟨by linarith, le_rfl⟩ ⟨le_rfl, by linarith⟩
      (Or.inl ⟨rfl, rfl⟩)
    have hc_eq : c₁ = c₂ := by
      by_contra hne
      exact Set.disjoint_left.mp (lemma3_small_cubes_disjoint hlat hp hpq hbig hc₁ hc₂ hne)
        hxc_c₁ hxc_c₂
    subst hc_eq
    let xm : Fin n → ℝ := fun j ↦ (pt (p - 3 * ε) (p + ε) j + pt (p + ε) (p - 3 * ε) j) / 2
    have hxm_c₁ : xm ∈ closedHypercube c₁ p := mem_closedHypercube_iff.mpr fun j ↦ by
      have := mem_closedHypercube_iff.mp hx₁_c₁ j; have := mem_closedHypercube_iff.mp hx₂_c₂ j
      dsimp only [xm]; exact ⟨by linarith, by linarith⟩
    have hxm_Tn : xm ∈ openHypercube cTn q := mem_openHypercube_iff.mpr fun j ↦ by
      dsimp only [xm, pt, cTn]; split_ifs <;> exact ⟨by linarith, by linarith⟩
    have hxm_cl : xm ∈ closure (openHypercube c₁ p) := by rwa [closure_openHypercube c₁ hp]
    obtain ⟨z, hzTn, hzc₁⟩ :=
      mem_closure_iff.mp hxm_cl (openHypercube cTn q) (isOpen_openHypercube cTn q) hxm_Tn
    exact disjoint_open_of_mem hlat.1 hc₁ hTn
      (fun h ↦ by have := congr_arg Prod.snd h; linarith) z hzc₁ hzTn
  have hclaim2 : x i₁ = p := by
    refine le_antisymm ?_ hxi₁_ge; by_contra hgt; push Not at hgt
    let y : Fin n → ℝ := fun j ↦ if j = i₁ then p else if j = last then q else 0
    have hi₁n : i₁.val + 1 ≠ n := by have := (hlt_iff i₁).mp hi₁_ne; omega
    refine no_narrow_gap_pos hlat hsides hp hpq hbig hS i₁ i₁ hS hT'_mem
      (by dsimp only; rw [pythagoreanSmallCenter_apply, ite_eq_right hi₁n]
          dsimp only [x] at *; linarith [(hx_bounds i₁ hi₁_ne).2]) (y := y)
      (mem_closedHypercube_iff.mpr fun j ↦ by
        dsimp only [y]; rw [pythagoreanSmallCenter_apply]; by_cases hji₁ : j = i₁
        · subst hji₁; rw [ite_eq_left rfl, ite_eq_right hi₁n]; exact ⟨by linarith, by linarith⟩
        · rw [ite_eq_right hji₁]; by_cases hjl : j = last
          · subst hjl; rw [ite_eq_left rfl, ite_eq_left (by dsimp [last]; omega)]
            exact ⟨by linarith, by linarith⟩
          · rw [ite_eq_right hjl, ite_eq_right (by have := (hlt_iff j).mp hjl; omega)]
            exact ⟨by linarith, by linarith⟩)
      (by dsimp only [y]; rw [ite_eq_left rfl, pythagoreanSmallCenter_apply, ite_eq_right hi₁n]
          ring)
      (by dsimp only [y]; rw [ite_eq_left rfl, pythagoreanSmallCenter_apply, ite_eq_right hi₁n]
          linarith)
      (by dsimp only [y]; rw [ite_eq_left rfl]; dsimp only [x] at hgt; linarith)
      (fun j hji₁ ↦ by
        dsimp only [y]; rw [ite_eq_right hji₁, pythagoreanSmallCenter_apply]
        by_cases hjl : j = last
        · subst hjl; rw [ite_eq_left rfl, ite_eq_left (by dsimp [last]; omega)]
          exact ⟨by linarith, by linarith⟩
        · rw [ite_eq_right hjl, ite_eq_right (by have := (hlt_iff j).mp hjl; omega)]
          exact ⟨by linarith, by linarith⟩)
      (fun j hji₁ ↦ by
        dsimp only [y]; rw [ite_eq_right hji₁]; by_cases hjl : j = last
        · subst hjl; rw [ite_eq_left rfl]; dsimp only [x] at hx_last
          exact ⟨by linarith, by linarith⟩
        · rw [ite_eq_right hjl]; have hj0 := hclaim1 j hjl hji₁; dsimp only [x] at hj0
          exact ⟨by linarith, by linarith⟩)
  have hi₁_lt : i₁.val + 1 < n := (hlt_iff i₁).mp hi₁_ne
  have hT'_eq : T'.1 = fun j ↦ (if j = i₁ then p else if j.val + 1 = n then q else 0) + q / 2 := by
    ext j; by_cases hji₁ : j = i₁
    · subst hji₁; rw [ite_eq_left rfl]; dsimp only [x] at hclaim2; linarith
    · rw [ite_eq_right hji₁]; by_cases hjl : j = last
      · subst hjl; rw [ite_eq_left (by dsimp [last]; omega)]; dsimp only [x] at hx_last; linarith
      · rw [ite_eq_right (by have := (hlt_iff j).mp hjl; omega)]
        have hj0 := hclaim1 j hjl hji₁; dsimp only [x] at hj0; linarith
  refine ⟨i₁, ⟨hi₁_lt, hT'_eq ▸ hT'_mem⟩, fun i₂ ⟨hi₂_lt, hT₂⟩ ↦ ?_⟩
  by_contra hne
  let c₁ : Fin n → ℝ := fun j ↦ (if j = i₁ then p else if j.val + 1 = n then q else 0) + q / 2
  let c₂ : Fin n → ℝ := fun j ↦ (if j = i₂ then p else if j.val + 1 = n then q else 0) + q / 2
  have hT₁ : (c₁, q) ∈ 𝒯 := by dsimp only [c₁]; rwa [← hT'_eq]
  have hne_c : (c₁, q) ≠ (c₂, q) := fun h ↦ by
    have := congr_fun (congr_arg Prod.fst h) i₁; dsimp only [c₁, c₂] at this
    rw [ite_eq_left rfl, ite_eq_right (Ne.symm hne),
      ite_eq_right (by omega : i₁.val + 1 ≠ n)] at this; linarith
  let w : Fin n → ℝ := fun j ↦ if j.val + 1 = n then q + q / 2 else (p + q) / 2
  have hw_in : ∀ idx : Fin n, idx.val + 1 < n →
      w ∈ openHypercube
        (fun j ↦ (if j = idx then p else if j.val + 1 = n then q else 0) + q / 2) q :=
    fun idx hidx ↦ mem_openHypercube_iff.mpr fun j ↦ by
      dsimp only [w]; by_cases hji : j = idx
      · subst hji; rw [ite_eq_left rfl, ite_eq_right (by omega : j.val + 1 ≠ n)]
        exact ⟨by linarith, by linarith⟩
      · rw [ite_eq_right hji]; split_ifs <;> exact ⟨by linarith, by linarith⟩
  exact disjoint_open_of_mem hlat.1 hT₁ hT₂ hne_c w (hw_in i₁ hi₁_lt) (hw_in i₂ hi₂_lt)

/-- Coordinate-free neighbour relation on centers `(s, b, b')`: the cube `(b, q)` properly touches
`(s, p)` along axis `k` with sign `σk` and shares a corner with `(s, p)`, and `b'` is obtained by
shifting `b` by `(-σk * q) • e_k + (σj * p) • e_j` along an axis `j ≠ k` with
`b j - s j = σj * (q - p) / 2`. -/
@[expose] def IsNuNeighbour (p q : ℝ) (s b b' : Fin n → ℝ) : Prop :=
  ∃ (k j : Fin n) (σk σj : ℝ),
    k ≠ j ∧ (σk = 1 ∨ σk = -1) ∧ (σj = 1 ∨ σj = -1) ∧
    b k - s k = σk * (p + q) / 2 ∧ b j - s j = σj * (q - p) / 2 ∧
    (∀ m, m ≠ k → |b m - s m| = (q - p) / 2) ∧
    b' = b + (-σk * q) • Pi.single k (1 : ℝ) + (σj * p) • Pi.single j (1 : ℝ)

theorem isNuNeighbour_def (p q : ℝ) (s b b' : Fin n → ℝ) :
    IsNuNeighbour p q s b b' =
      (∃ (k j : Fin n) (σk σj : ℝ),
        k ≠ j ∧ (σk = 1 ∨ σk = -1) ∧ (σj = 1 ∨ σj = -1) ∧
        b k - s k = σk * (p + q) / 2 ∧ b j - s j = σj * (q - p) / 2 ∧
        (∀ m, m ≠ k → |b m - s m| = (q - p) / 2) ∧
        b' = b + (-σk * q) • Pi.single k (1 : ℝ) + (σj * p) • Pi.single j (1 : ℝ)) := rfl

@[simp, grind =]
theorem isNuNeighbour_iff {p q : ℝ} {s b b' : Fin n → ℝ} :
    IsNuNeighbour p q s b b' ↔
      ∃ (k j : Fin n) (σk σj : ℝ),
        k ≠ j ∧ (σk = 1 ∨ σk = -1) ∧ (σj = 1 ∨ σj = -1) ∧
        b k - s k = σk * (p + q) / 2 ∧ b j - s j = σj * (q - p) / 2 ∧
        (∀ m, m ≠ k → |b m - s m| = (q - p) / 2) ∧
        b' = b + (-σk * q) • Pi.single k (1 : ℝ) + (σj * p) • Pi.single j (1 : ℝ) := Iff.rfl

/-- If `IsNuNeighbour p q s b b'`, then `b'` also properly touches `s` (along axis `j`). -/
theorem IsNuNeighbour.properlyTouch_right {p q : ℝ} (hp : 0 < p) (hpq : p < q)
    {s b b' : Fin n → ℝ} (h : IsNuNeighbour p q s b b') :
    HypercubesProperlyTouch s p b' q := by
  rcases h with ⟨k, j, σk, σj, hkj, hσk, hσj, hbk, hbj, hbm, rfl⟩
  refine hypercubesProperlyTouch_iff.mpr ⟨j, ?_, fun m hmj ↦ ?_⟩
  · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.single_eq_same,
      Pi.single_eq_of_ne (Ne.symm hkj), mul_zero, mul_one, add_zero]
    rw [abs_sub_comm, show b j + σj * p - s j = σj * ((p + q) / 2) by linarith]
    rcases hσj with h1 | h1 <;> rw [h1]
    · rw [one_mul, abs_of_pos (by linarith)]
    · rw [neg_one_mul, abs_neg, abs_of_pos (by linarith)]
  · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.single_eq_of_ne hmj, mul_zero, add_zero]
    by_cases hmk : m = k
    · subst hmk; simp only [Pi.single_eq_same, mul_one]
      rw [abs_sub_comm, show b m + -σk * q - s m = -σk * ((q - p) / 2) by linarith]
      rcases hσk with h1 | h1 <;> rw [h1]
      · rw [neg_one_mul, abs_neg, abs_of_pos (by linarith)]; linarith
      · rw [neg_neg, one_mul, abs_of_pos (by linarith)]; linarith
    · simp only [Pi.single_eq_of_ne hmk, mul_zero, add_zero]; rw [abs_sub_comm, hbm m hmk]; linarith

/-- Translation invariance of `IsNuNeighbour`. -/
theorem isNuNeighbour_vadd_iff (p q : ℝ) (v s b b' : Fin n → ℝ) :
    IsNuNeighbour p q (s + v) (b + v) (b' + v) ↔ IsNuNeighbour p q s b b' := by
  simp only [isNuNeighbour_iff, Pi.add_apply, add_sub_add_right_eq_sub]
  constructor <;> rintro ⟨k, j, σk, σj, hkj, hσk, hσj, hbk, hbj, hbm, hb'⟩ <;>
    exact ⟨k, j, σk, σj, hkj, hσk, hσj, hbk, hbj, hbm,
      funext fun m ↦ by have := congr_fun hb' m; simp only [Pi.add_apply] at this ⊢; linarith⟩

/-- Point-reflection invariance of `IsNuNeighbour` around `s`. -/
theorem isNuNeighbour_pointReflection_iff (p q : ℝ) (s b b' : Fin n → ℝ) :
    IsNuNeighbour p q s (2 • s - b) (2 • s - b') ↔ IsNuNeighbour p q s b b' := by
  have hfwd : ∀ {x y : Fin n → ℝ},
      IsNuNeighbour p q s x y → IsNuNeighbour p q s (2 • s - x) (2 • s - y) := by
    rintro x y ⟨k, j, σk, σj, hkj, hσk, hσj, hbk, hbj, hbm, rfl⟩
    refine ⟨k, j, -σk, -σj, hkj, by rcases hσk with h | h <;> simp [h],
      by rcases hσj with h | h <;> simp [h], ?_, ?_, fun m hmk ↦ ?_, ?_⟩
    · rw [two_nsmul]; simp only [Pi.sub_apply, Pi.add_apply]; linarith
    · rw [two_nsmul]; simp only [Pi.sub_apply, Pi.add_apply]; linarith
    · rw [two_nsmul]; simp only [Pi.sub_apply, Pi.add_apply]
      rw [show s m + s m - x m - s m = -(x m - s m) by ring, abs_neg, hbm m hmk]
    · ext m; rw [two_nsmul]; simp only [Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      ring
  refine ⟨fun h ↦ ?_, hfwd⟩
  have hinv : ∀ x : Fin n → ℝ, 2 • s - (2 • s - x) = x := fun x ↦ by abel
  simpa only [hinv] using hfwd h

/-- Signed-permutation invariance of `IsNuNeighbour`. -/
theorem isSignedPermMatrix_isNuNeighbour_iff {S : Matrix (Fin n) (Fin n) ℝ}
    (hS : IsSignedPermMatrix S) (p q : ℝ) (s b b' : Fin n → ℝ) :
    IsNuNeighbour p q (S *ᵥ s) (S *ᵥ b) (S *ᵥ b') ↔ IsNuNeighbour p q s b b' := by
  have hfwd : ∀ {M : Matrix (Fin n) (Fin n) ℝ} (_ : IsSignedPermMatrix M) {s₀ b₀ b₀' : Fin n → ℝ},
      IsNuNeighbour p q s₀ b₀ b₀' → IsNuNeighbour p q (M *ᵥ s₀) (M *ᵥ b₀) (M *ᵥ b₀') := by
    rintro M ⟨τ, ε, hM⟩ s₀ b₀ b₀' ⟨k, j, σk, σj, hkj, hσk, hσj, hbk, hbj, hbm, rfl⟩
    let sk : ℝ := if ε k then -1 else 1; let sj : ℝ := if ε j then -1 else 1
    have hsk : sk = 1 ∨ sk = -1 := by dsimp only [sk]; cases ε k <;> simp
    have hsj : sj = 1 ∨ sj = -1 := by dsimp only [sj]; cases ε j <;> simp
    refine ⟨τ k, τ j, sk * σk, sj * σj, fun h ↦ hkj (τ.injective h),
      by rcases hsk with h1 | h1 <;> rcases hσk with h2 | h2 <;> simp [h1, h2],
      by rcases hsj with h1 | h1 <;> rcases hσj with h2 | h2 <;> simp [h1, h2], ?_, ?_,
      fun m hmk ↦ ?_, ?_⟩
    · rw [IsSignedPermMatrix.mulVec_apply_of_spec hM b₀ (τ k),
        IsSignedPermMatrix.mulVec_apply_of_spec hM s₀ (τ k), Equiv.symm_apply_apply]
      change sk * b₀ k - sk * s₀ k = sk * σk * (p + q) / 2; rw [← mul_sub, hbk]; ring
    · rw [IsSignedPermMatrix.mulVec_apply_of_spec hM b₀ (τ j),
        IsSignedPermMatrix.mulVec_apply_of_spec hM s₀ (τ j), Equiv.symm_apply_apply]
      change sj * b₀ j - sj * s₀ j = sj * σj * (q - p) / 2; rw [← mul_sub, hbj]; ring
    · rw [IsSignedPermMatrix.mulVec_apply_of_spec hM b₀ m,
        IsSignedPermMatrix.mulVec_apply_of_spec hM s₀ m, ← mul_sub, abs_mul]
      rw [hbm (τ.symm m) (fun h ↦ hmk (by rw [← h, Equiv.apply_symm_apply]))]
      cases ε (τ.symm m) <;> simp
    · ext m; rw [IsSignedPermMatrix.mulVec_apply_of_spec hM _ m]
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      rw [IsSignedPermMatrix.mulVec_apply_of_spec hM b₀ m]
      by_cases hmk : m = τ k
      · subst hmk; simp only [Equiv.symm_apply_apply, Pi.single_eq_same, Pi.single_eq_of_ne hkj,
          Pi.single_eq_of_ne (fun h ↦ hkj (τ.injective h)), mul_zero, mul_one, add_zero]
        dsimp only [sk]; ring
      · by_cases hmj : m = τ j
        · subst hmj; simp only [Equiv.symm_apply_apply, Pi.single_eq_same,
            Pi.single_eq_of_ne (Ne.symm hkj), Pi.single_eq_of_ne (fun h ↦ hkj (τ.injective h).symm),
            mul_zero, mul_one, add_zero]; dsimp only [sj]; ring
        · have hne1 : τ.symm m ≠ k := fun h ↦ hmk (by rw [← h, Equiv.apply_symm_apply])
          have hne2 : τ.symm m ≠ j := fun h ↦ hmj (by rw [← h, Equiv.apply_symm_apply])
          simp only [Pi.single_eq_of_ne hne1, Pi.single_eq_of_ne hne2,
            Pi.single_eq_of_ne hmk, Pi.single_eq_of_ne hmj, mul_zero, add_zero]
  refine ⟨fun h ↦ ?_, hfwd hS⟩
  have h' := hfwd (isSignedPermMatrix_transpose hS) h
  rwa [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec,
    hS.transpose_mul_eq_one, Matrix.one_mulVec, Matrix.one_mulVec, Matrix.one_mulVec] at h'

/-- In dimension `n ≥ 2` with `0 < p < q`, for any `{p, q}`-lattice hypercube tiling `𝒯`, any
cube `(s, p) ∈ 𝒯`, and any cube `(b, q) ∈ 𝒯` properly touching `(s, p)`, there exists a unique
`(b', q) ∈ 𝒯` satisfying `IsNuNeighbour p q s b b'`. -/
theorem existsUnique_nu_neighbour {𝒯 : Set ((Fin n → ℝ) × ℝ)} {p q : ℝ}
    (hn : 2 ≤ n) (hlat : IsLatticeHypercubeTiling 𝒯) (hsides : ∀ t ∈ 𝒯, t.2 = p ∨ t.2 = q)
    (hp : 0 < p) (hpq : p < q) {s b : Fin n → ℝ}
    (hs : (s, p) ∈ 𝒯) (hb : (b, q) ∈ 𝒯) (htouch : HypercubesProperlyTouch s p b q) :
    ∃! b' : Fin n → ℝ, (b', q) ∈ 𝒯 ∧ IsNuNeighbour p q s b b' := by
  let last : Fin n := ⟨n - 1, by omega⟩
  obtain ⟨k, hk, hother⟩ := coords_of_small_big_properlyTouch hlat hsides hp hpq hs hb htouch
  let τ : Equiv.Perm (Fin n) := Equiv.swap k last
  let ε : Fin n → Bool := fun j ↦
    if j = k then decide (0 < b j - s j) else decide (b j - s j < 0)
  let M : Matrix (Fin n) (Fin n) ℝ := mkSignedPerm τ ε
  have hM : IsSignedPermMatrix M := isSignedPermMatrix_mkSignedPerm τ ε
  let v : Fin n → ℝ := pythagoreanBigCenter n q - M *ᵥ b
  let 𝒯' := hypercubeTilingSymmetry M v 𝒯
  have hlat' := isLatticeHypercubeTiling_symmetry hlat hM v
  have hsides' := sides_mem_hypercubeTilingSymmetry hsides M v
  have hT' : (pythagoreanBigCenter n q, q) ∈ 𝒯' :=
    ⟨(b, q), hb, Prod.ext (by dsimp only [v]; abel) rfl⟩
  have hs_map : M *ᵥ s + v = pythagoreanSmallCenter n p q := by
    ext m
    have hdiff : (M *ᵥ s + v) m = pythagoreanBigCenter n q m - (M *ᵥ (b - s)) m := by
      dsimp only [v]; rw [Matrix.mulVec_sub]; simp only [Pi.add_apply, Pi.sub_apply]; ring
    rw [hdiff, pythagoreanBigCenter_apply, pythagoreanSmallCenter_apply]
    dsimp only [M]; rw [mkSignedPerm_mulVec_apply]
    by_cases hml : m = last
    · subst hml; have hln : last.val + 1 = n := by dsimp [last]; omega
      rw [show τ.symm last = k by simp [τ], ite_eq_left hln]; simp only [Pi.sub_apply]
      rw [show ε k = decide (0 < b k - s k) by dsimp only [ε]; rw [ite_eq_left rfl],
        sign_mul_decide_gt_zero, hk]; ring
    · have hmn : m.val + 1 ≠ n := fun h ↦ hml (Fin.ext (by dsimp [last]; omega))
      have hsymm_ne : τ.symm m ≠ k := fun h ↦
        hml (by rw [← Equiv.apply_symm_apply τ m, h]; simp [τ])
      rw [ite_eq_right hmn]; simp only [Pi.sub_apply]
      rw [show ε (τ.symm m) = decide (b (τ.symm m) - s (τ.symm m) < 0) by
        dsimp only [ε]; rw [ite_eq_right hsymm_ne],
        sign_mul_decide_lt_zero, hother (τ.symm m) hsymm_ne]; ring
  have hS' : (pythagoreanSmallCenter n p q, p) ∈ 𝒯' := ⟨(s, p), hs, Prod.ext hs_map rfl⟩
  obtain ⟨i, ⟨hi_lt, hTi⟩, huniq⟩ := lemma6_unique_neighbour hn hlat' hsides' hp hpq hT' hS'
  have hcoord_eq : ∀ i' : Fin n, last ≠ i' →
      pythagoreanBigCenter n q + (-(-1 : ℝ) * q) • Pi.single last (1 : ℝ) +
        ((1 : ℝ) * p) • Pi.single i' (1 : ℝ) =
      fun m ↦ (if m = i' then p else if m.val + 1 = n then q else 0) + q / 2 := fun i' hli' ↦ by
    ext m; simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, pythagoreanBigCenter_apply]
    by_cases hmi' : m = i'
    · subst hmi'; rw [Pi.single_eq_same, Pi.single_eq_of_ne (Ne.symm hli'), ite_eq_left rfl]; ring
    · rw [Pi.single_eq_of_ne hmi', ite_eq_right hmi']; by_cases hml : m = last
      · subst hml; rw [Pi.single_eq_same, ite_eq_left (by dsimp [last]; omega)]; ring
      · rw [Pi.single_eq_of_ne hml,
          ite_eq_right (fun h ↦ hml (Fin.ext (by dsimp [last]; omega)))]; ring
  have hdiff_last : pythagoreanBigCenter n q last - pythagoreanSmallCenter n p q last =
      -(p + q) / 2 := by
    rw [pythagoreanBigCenter_apply, pythagoreanSmallCenter_apply,
      ite_eq_left (by dsimp [last]; omega)]; ring
  have hdiff_other : ∀ m ≠ last, pythagoreanBigCenter n q m - pythagoreanSmallCenter n p q m =
      (q - p) / 2 := fun m hml ↦ by
    rw [pythagoreanBigCenter_apply, pythagoreanSmallCenter_apply,
      ite_eq_right (fun h ↦ hml (Fin.ext (by dsimp [last]; omega)))]; ring
  have hnu_iff : ∀ c' : Fin n → ℝ,
      IsNuNeighbour p q (pythagoreanSmallCenter n p q) (pythagoreanBigCenter n q) c' ↔
      ∃ i' : Fin n, i'.val + 1 < n ∧
        c' = fun j ↦ (if j = i' then p else if j.val + 1 = n then q else 0) + q / 2 := by
    intro c'; constructor
    · rintro ⟨k', j', σk, σj, hkj, hσk, hσj, hbk, hbj, _, rfl⟩
      have hk'_eq : k' = last := by
        by_contra hne; rw [hdiff_other k' hne] at hbk
        rcases hσk with h | h <;> rw [h] at hbk <;> linarith
      rcases hk'_eq.symm with rfl
      have hσk_eq : σk = -1 := by
        rw [hdiff_last] at hbk; rcases hσk with h | h <;> rw [h] at hbk <;> linarith
      have hj'_lt : j'.val + 1 < n := by
        have : j'.val ≠ n - 1 := fun h ↦ hkj (Fin.ext h).symm; omega
      have hσj_eq : σj = 1 := by
        rw [hdiff_other j' (Ne.symm hkj)] at hbj
        rcases hσj with h | h <;> rw [h] at hbj <;> linarith
      rw [hσk_eq, hσj_eq]; exact ⟨j', hj'_lt, hcoord_eq j' hkj⟩
    · rintro ⟨i', hi'_lt, rfl⟩
      have hilast : last ≠ i' := fun h ↦ by
        have := congr_arg Fin.val h; dsimp [last] at this; omega
      exact ⟨last, i', -1, 1, hilast, Or.inr rfl, Or.inl rfl, by linarith [hdiff_last],
        by linarith [hdiff_other i' (Ne.symm hilast)],
        fun m hml ↦ by rw [hdiff_other m hml, abs_of_pos (by linarith)], (hcoord_eq i' hilast).symm⟩
  let c0 : Fin n → ℝ := fun j ↦ (if j = i then p else if j.val + 1 = n then q else 0) + q / 2
  let b' : Fin n → ℝ := Mᵀ *ᵥ (c0 - v)
  have hMb' : M *ᵥ b' + v = c0 := by
    dsimp only [b']; rw [Matrix.mulVec_mulVec, hM.mul_transpose_eq_one, Matrix.one_mulVec]; abel
  have hmem_iff : ∀ u : Fin n → ℝ, (u, q) ∈ 𝒯 ↔ (M *ᵥ u + v, q) ∈ 𝒯' := fun u ↦
    ⟨fun hu ↦ ⟨(u, q), hu, rfl⟩, fun ⟨⟨w, r⟩, hw, hEq⟩ ↦ by
      rcases Prod.mk.inj hEq with ⟨h1, rfl⟩
      have hwu : w = u := by
        simpa [Matrix.mulVec_mulVec, hM.transpose_mul_eq_one] using
          congr_arg (Mᵀ *ᵥ ·) (add_right_cancel h1)
      rwa [← hwu]⟩
  have hnu_transfer : ∀ u : Fin n → ℝ,
      IsNuNeighbour p q s b u ↔
      IsNuNeighbour p q (pythagoreanSmallCenter n p q) (pythagoreanBigCenter n q) (M *ᵥ u + v) := by
    intro u; rw [← hs_map, show pythagoreanBigCenter n q = M *ᵥ b + v by dsimp only [v]; abel,
      isNuNeighbour_vadd_iff, isSignedPermMatrix_isNuNeighbour_iff hM]
  refine ⟨b', ⟨(hmem_iff b').mpr (hMb'.symm ▸ hTi),
    (hnu_transfer b').mpr (hMb'.symm ▸ (hnu_iff c0).mpr ⟨i, hi_lt, rfl⟩)⟩,
    fun u ⟨hu_mem, hu_nu⟩ ↦ ?_⟩
  obtain ⟨i', hi'_lt, hu'_eq⟩ := (hnu_iff (M *ᵥ u + v)).mp ((hnu_transfer u).mp hu_nu)
  have hi'_eq : i' = i := huniq i' ⟨hi'_lt, hu'_eq ▸ (hmem_iff u).mp hu_mem⟩
  subst hi'_eq
  simpa [Matrix.mulVec_mulVec, hM.transpose_mul_eq_one] using
    congr_arg (Mᵀ *ᵥ ·) (add_right_cancel (hu'_eq.trans hMb'.symm))

end Papers.arxiv_2204_11529
