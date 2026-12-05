module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Maria Axenovich, Michael Zheng, "Interval
   colorings of graphs—Coordinated and unstable no‐wait schedules", arXiv:2205.05947,
   https://arxiv.org/abs/2205.05947v1, DOI: https://doi.org/10.1002/jgt.23003. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2205_05947.SevastianovColoring

import Mathlib.Data.Int.Interval

/-!
# Rigidity, Spectrum, and Odd-`D` Non-Colorability of `F(b, T)`

Formalizes the rigidity of `ℤ`-interval edge colorings of the Sevastianov gadget `F(b, T)`
(`T = D + 25`) from Section 3.1 of `arXiv:2205.05947v1`, its singleton interval spectrum
`{D + 26}` for even `D`, the `{3, ..., 40}` pendant-color example, and non-interval-colorability
when `D` is odd.

## Main declarations

- `Papers.arxiv_2205_05947.sevastianov_extreme_neighbors_claim`: under a `ℤ`-interval coloring
  of `sevastianovF b D`, edges at `.v` of colors `1` and `D + 26` connect `.v` to opposite outer
  blocks `V_l` and `V_r`.
- `Papers.arxiv_2205_05947.sevastianovF_rigidity`, `sevastianov_lemma_s`: global palette
  rigidity `Set.Icc c₁ (c₁ + (D + 25))`, dichotomy of `C(w_l v_l) ∈ {c₁ + 8, c₁ + D + 17}`, and
  forced pendant-color interval on `sevastianovF b D` (`1 ≤ b ≤ D`), packaged with planarity,
  bipartiteness, and interval colorability when `Even D`.
- `Papers.arxiv_2205_05947.sevastianovF_single_pendant_range_dichotomy`,
  `ncard_range_of_isIntIntervalEdgeColoring_sevastianovF`, `intervalColorableSet_sevastianovF`,
  `pendantColorSet_sevastianovF_example_three_to_forty`,
  `exists_sevastianovF_example_three_to_forty_both_cases`: single-pendant palette dichotomy,
  unique palette size `D + 26`, singleton spectrum `{D + 26}`, and the `T = 37, b = 2` example on
  `{3, ..., 40}` realizing both `{15, 16}` and `{27, 28}`.
- `Papers.arxiv_2205_05947.not_isIntIntervalEdgeColoring_sevastianovF_of_odd`,
  `not_isIntervalColorable_sevastianovF_of_odd`: parity obstruction showing `sevastianovF b D`
  admits no interval edge coloring when `1 ≤ b ≤ D` and `Odd D`.

## Source correspondence

Formalizes Section 3.1 of `arXiv:2205.05947v1`
(`Interval-thickness-2022-5-12.tex`, lines 277–345), including
Lemma `\label{s}` (lines 277–286), the Remark with the `{3, ..., 40}` example (lines 288–290),
the single-pendant (`b = 1`) specialization used in Section 3.2 (lines 382–387), the
extreme-neighbor `\begin{claim*}` and path-rigidity proof (lines 314–345), and the odd-`D`
parity obstruction noted on line 304.

## Formalization Notes

None in this module.
-/

public section

namespace Papers.arxiv_2205_05947

open SimpleGraph

/-! ### 1. Local Interval, Properness, and Walk-Step Helpers -/

section Helpers

private lemma get_symm {V α : Type*} {G : SimpleGraph V} (C : G.EdgeLabeling α)
    (a c : V) (h : G.Adj a c) : C.get a c h = C.get c a h.symm :=
  EdgeLabeling.get_comm c a h

private lemma get_inj {V : Type*} {G : SimpleGraph V} {C : G.EdgeLabeling ℤ}
    (hC : IsIntIntervalEdgeColoring G C) {z w₁ w₂ : V}
    (h₁ : G.Adj z w₁) (h₂ : G.Adj z w₂) (heq : C.get z w₁ h₁ = C.get z w₂ h₂) :
    w₁ = w₂ :=
  isProperEdgeColoring_iff_forall_adj.mp hC.isProperEdgeColoring z w₁ w₂ h₁ h₂ heq

private lemma get_ne_of_ne {V : Type*} {G : SimpleGraph V} {C : G.EdgeLabeling ℤ}
    (hC : IsIntIntervalEdgeColoring G C) {z w₁ w₂ : V}
    (h₁ : G.Adj z w₁) (h₂ : G.Adj z w₂) (hne : w₁ ≠ w₂) :
    C.get z w₁ h₁ ≠ C.get z w₂ h₂ :=
  fun heq ↦ hne (get_inj hC h₁ h₂ heq)

private lemma get_compRight {V α β : Type*} {G : SimpleGraph V} (C : G.EdgeLabeling α)
    (f : α → β) {z w : V} (h : G.Adj z w) :
    (C.compRight f).get z w h = f (C.get z w h) := by
  rw [EdgeLabeling.get_eq, EdgeLabeling.compRight_apply, ← EdgeLabeling.get_eq C z w h]

private lemma get_congr_right {V α : Type*} {G : SimpleGraph V} (C : G.EdgeLabeling α)
    {z w₁ w₂ : V} (h₁ : G.Adj z w₁) (h₂ : G.Adj z w₂) (hw : w₁ = w₂) :
    C.get z w₁ h₁ = C.get z w₂ h₂ := by
  subst hw; rfl

private lemma range_compRight {V α β : Type*} {G : SimpleGraph V} (C : G.EdgeLabeling α)
    (f : α → β) : Set.range (C.compRight f) = f '' Set.range C := by
  ext y; constructor
  · rintro ⟨e, rfl⟩; exact ⟨C e, ⟨e, rfl⟩, by simp⟩
  · rintro ⟨_, ⟨e, rfl⟩, rfl⟩; exact ⟨e, by simp⟩

private lemma pendantColorSet_compRight {α β : Type*} {b D : ℕ}
    (C : (sevastianovF b D).EdgeLabeling α) (f : α → β) :
    pendantColorSet (C.compRight f) = f '' pendantColorSet C := by
  ext y; simp only [mem_pendantColorSet_iff, Set.mem_image]; constructor
  · rintro ⟨j, rfl⟩; exact ⟨C (pendantEdge b D j), ⟨j, rfl⟩, by simp⟩
  · rintro ⟨_, ⟨j, rfl⟩, rfl⟩; exact ⟨j, by simp⟩

private lemma image_add_Icc (a c p : ℤ) :
    (· + p) '' Set.Icc a c = Set.Icc (a + p) (c + p) := by
  ext z; simp only [Set.mem_image, Set.mem_Icc]
  exact ⟨fun ⟨_, _, _⟩ ↦ ⟨by omega, by omega⟩,
    fun ⟨_, _⟩ ↦ ⟨z - p, ⟨by omega, by omega⟩, by omega⟩⟩

private lemma image_sub_left_Icc (a c m : ℤ) :
    (fun z ↦ m - z) '' Set.Icc a c = Set.Icc (m - c) (m - a) := by
  ext z; simp only [Set.mem_image, Set.mem_Icc]
  exact ⟨fun ⟨_, _, _⟩ ↦ ⟨by omega, by omega⟩,
    fun ⟨_, _⟩ ↦ ⟨m - z, ⟨by omega, by omega⟩, by omega⟩⟩

private lemma eq_Icc_of_image_add_eq {S : Set ℤ} {p a c : ℤ}
    (h : (· + p) '' S = Set.Icc a c) : S = Set.Icc (a - p) (c - p) := by
  ext z
  have hz : z + p ∈ (· + p) '' S ↔ z ∈ S :=
    ⟨by rintro ⟨x, hx, heq⟩; dsimp only at heq; exact (show x = z by omega) ▸ hx,
      fun hz ↦ ⟨z, hz, rfl⟩⟩
  rw [← hz, h, Set.mem_Icc, Set.mem_Icc]; omega

private lemma eq_Icc_of_image_sub_left_eq {S : Set ℤ} {m a c : ℤ}
    (h : (fun z ↦ m - z) '' S = Set.Icc a c) : S = Set.Icc (m - c) (m - a) := by
  ext z
  have hz : m - z ∈ (fun w ↦ m - w) '' S ↔ z ∈ S :=
    ⟨by rintro ⟨x, hx, heq⟩; dsimp only at heq; exact (show x = z by omega) ▸ hx,
      fun hz ↦ ⟨z, hz, rfl⟩⟩
  rw [← hz, h, Set.mem_Icc, Set.mem_Icc]; omega

private lemma step_sub_le {V : Type*} {G : SimpleGraph V} [G.LocallyFinite]
    {C : G.EdgeLabeling ℤ} (hC : IsIntIntervalEdgeColoring G C) {w₁ z w₂ : V}
    (h₁ : G.Adj w₁ z) (h₂ : G.Adj z w₂) :
    C.get z w₂ h₂ - C.get w₁ z h₁ ≤ (G.degree z : ℤ) - 1 := by
  rw [get_symm C w₁ z]
  exact hC.sub_get_le_degree_sub_one h₂ h₁.symm

private lemma step_bounds {V : Type*} {G : SimpleGraph V} [G.LocallyFinite]
    {C : G.EdgeLabeling ℤ} (hC : IsIntIntervalEdgeColoring G C) {w₁ z w₂ : V}
    (h₁ : G.Adj w₁ z) (h₂ : G.Adj z w₂) :
    -((G.degree z : ℤ) - 1) ≤ C.get z w₂ h₂ - C.get w₁ z h₁ ∧
      C.get z w₂ h₂ - C.get w₁ z h₁ ≤ (G.degree z : ℤ) - 1 := by
  rw [get_symm C w₁ z]
  exact abs_le.mp (hC.abs_sub_le_degree_sub_one
    (C.mem_incidentColorSet_of_adj h₂) (C.mem_incidentColorSet_of_adj h₁.symm))

private lemma exists_incidentColorSet_eq_Icc {V : Type*} {G : SimpleGraph V} [G.LocallyFinite]
    {C : G.EdgeLabeling ℤ} (hC : IsIntIntervalEdgeColoring G C) {z w : V} (hadj : G.Adj z w) :
    ∃ a : ℤ, C.incidentColorSet z = Set.Icc a (a + (G.degree z : ℤ) - 1) := by
  have ⟨hfin, hncard⟩ := hC.finite_and_ncard_incidentColorSet z
  let S : Finset ℤ := hfin.toFinset
  have hS_ne : S.Nonempty :=
    hfin.toFinset_nonempty.mpr ⟨C.get z w hadj, C.mem_incidentColorSet_of_adj hadj⟩
  have ha : S.min' hS_ne ∈ C.incidentColorSet z := hfin.mem_toFinset.mp (S.min'_mem hS_ne)
  have hc : S.max' hS_ne ∈ C.incidentColorSet z := hfin.mem_toFinset.mp (S.max'_mem hS_ne)
  have hle : S.min' hS_ne ≤ S.max' hS_ne := S.min'_le _ (S.max'_mem hS_ne)
  have hIcc : C.incidentColorSet z = Set.Icc (S.min' hS_ne) (S.max' hS_ne) :=
    Set.Subset.antisymm (fun x hx ↦
      ⟨S.min'_le x (hfin.mem_toFinset.mpr hx), S.le_max' x (hfin.mem_toFinset.mpr hx)⟩)
      ((hC.ordConnected_incidentColorSet z).out ha hc)
  rw [hIcc, ← Finset.coe_Icc, Set.ncard_coe_finset, Int.card_Icc] at hncard
  exact ⟨S.min' hS_ne, by rw [hIcc]; congr 1; omega⟩

private lemma incidentColorSet_eq_Icc_of_mem {V : Type*} {G : SimpleGraph V} [G.LocallyFinite]
    {C : G.EdgeLabeling ℤ} (hC : IsIntIntervalEdgeColoring G C) {z : V} {a c : ℤ}
    (ha : a ∈ C.incidentColorSet z) (hc : c ∈ C.incidentColorSet z)
    (hlen : c - a = (G.degree z : ℤ) - 1) :
    C.incidentColorSet z = Set.Icc a c := by
  have ⟨hfin, hncard⟩ := hC.finite_and_ncard_incidentColorSet z
  have hpos : 0 < (C.incidentColorSet z).ncard := (Set.ncard_pos hfin).mpr ⟨a, ha⟩
  have hsub := (hC.ordConnected_incidentColorSet z).out ha hc
  have hIcc : (Set.Icc a c).ncard = (c + 1 - a).toNat := by
    rw [← Finset.coe_Icc, Set.ncard_coe_finset, Int.card_Icc]
  exact (Set.eq_of_subset_of_ncard_le hsub (by omega) hfin).symm

private lemma incidentColorSet_eq_Icc_of_max {V : Type*} {G : SimpleGraph V} [G.LocallyFinite]
    {C : G.EdgeLabeling ℤ} (hC : IsIntIntervalEdgeColoring G C) {z : V} {c : ℤ}
    (hc : c ∈ C.incidentColorSet z) (hmax : ∀ x ∈ C.incidentColorSet z, x ≤ c) :
    C.incidentColorSet z = Set.Icc (c - ((G.degree z : ℤ) - 1)) c := by
  obtain ⟨w, hw, _⟩ := EdgeLabeling.mem_incidentColorSet_iff.mp hc
  obtain ⟨a, hset⟩ := exists_incidentColorSet_eq_Icc hC hw
  have hc_le : c ≤ a + (G.degree z : ℤ) - 1 := (hset ▸ hc).2
  have hdeg_pos : 1 ≤ G.degree z := by
    have ⟨hfin, hncard⟩ := hC.finite_and_ncard_incidentColorSet z
    have hpos : 0 < (C.incidentColorSet z).ncard := (Set.ncard_pos hfin).mpr ⟨c, hc⟩
    omega
  have hle_c : a + (G.degree z : ℤ) - 1 ≤ c := hmax _ (by rw [hset, Set.mem_Icc]; omega)
  rw [hset]; congr 1 <;> omega

private lemma get_eq_sub_one_or_add_one_of_degree_two {V : Type*} {G : SimpleGraph V}
    [G.LocallyFinite] {C : G.EdgeLabeling ℤ} (hC : IsIntIntervalEdgeColoring G C)
    {z w₁ w₂ : V} (h₁ : G.Adj z w₁) (h₂ : G.Adj z w₂) (hne : w₂ ≠ w₁)
    (hdeg : G.degree z = 2) :
    C.get z w₂ h₂ = C.get z w₁ h₁ - 1 ∨ C.get z w₂ h₂ = C.get z w₁ h₁ + 1 := by
  have habs := hC.abs_sub_le_degree_sub_one
    (C.mem_incidentColorSet_of_adj h₂) (C.mem_incidentColorSet_of_adj h₁)
  rw [hdeg] at habs
  have hbounds := abs_le.mp habs
  have hcol_ne := get_ne_of_ne hC h₂ h₁ hne
  omega

private lemma middle_get_of_Icc {V : Type*} {G : SimpleGraph V} {C : G.EdgeLabeling ℤ}
    (hC : IsIntIntervalEdgeColoring G C) {z w₁ w₂ w₃ : V} {m : ℤ}
    (h₁ : G.Adj z w₁) (h₂ : G.Adj z w₂) (h₃ : G.Adj z w₃)
    (hne₁ : w₂ ≠ w₁) (hne₃ : w₂ ≠ w₃)
    (hset : C.incidentColorSet z = Set.Icc (m - 1) (m + 1))
    (hc₁ : C.get z w₁ h₁ = m - 1) (hc₃ : C.get z w₃ h₃ = m + 1) :
    C.get z w₂ h₂ = m := by
  have hmem : C.get z w₂ h₂ ∈ Set.Icc (m - 1) (m + 1) := hset ▸ C.mem_incidentColorSet_of_adj h₂
  rw [Set.mem_Icc] at hmem
  have hne_lo : C.get z w₂ h₂ ≠ m - 1 := hc₁ ▸ get_ne_of_ne hC h₂ h₁ hne₁
  have hne_hi : C.get z w₂ h₂ ≠ m + 1 := hc₃ ▸ get_ne_of_ne hC h₂ h₃ hne₃
  omega

end Helpers

/-! ### 2. Extreme-Neighbor Claim at `v` -/

section ExtremeNeighbors

private lemma false_of_same_partner {b D : ℕ} {C : (sevastianovF b D).EdgeLabeling ℤ}
    (hC : IsIntIntervalEdgeColoring (sevastianovF b D) C)
    {z₁ z₂ r : SevastianovVertex b D}
    (hv₁ : (sevastianovF b D).Adj .v z₁) (hr₁ : (sevastianovF b D).Adj z₁ r)
    (hr₂ : (sevastianovF b D).Adj r z₂) (hv₂ : (sevastianovF b D).Adj .v z₂)
    (hd₁ : (sevastianovF b D).degree z₁ = 2) (hdr : (sevastianovF b D).degree r ≤ D + 14)
    (hd₂ : (sevastianovF b D).degree z₂ = 2)
    (hc₁ : C.get .v z₁ hv₁ = 1) (hc₂ : C.get .v z₂ hv₂ = (D : ℤ) + 26) :
    False := by
  have s₁ := step_sub_le hC hv₁ hr₁
  have s₂ := step_sub_le hC hr₁ hr₂
  have s₃ := step_sub_le hC hr₂ hv₂.symm
  rw [get_symm C z₂ .v] at s₃; rw [hd₁, hc₁] at s₁; rw [hd₂, hc₂] at s₃; omega

private lemma sub_v_V0_bridge_bounds {b D : ℕ} {C : (sevastianovF b D).EdgeLabeling ℤ}
    (hC : IsIntIntervalEdgeColoring (sevastianovF b D) C)
    (i : Fin (D + 12)) {w vp zp : SevastianovVertex b D}
    (hv'w : (sevastianovF b D).Adj .v' w) (hwvp : (sevastianovF b D).Adj w vp)
    (hvpzp : (sevastianovF b D).Adj vp zp) (hvzp : (sevastianovF b D).Adj .v zp)
    (hdw : (sevastianovF b D).degree w = 3) (hdvp : (sevastianovF b D).degree vp = 8)
    (hdzp : (sevastianovF b D).degree zp = 2) :
    -((D : ℤ) + 24) ≤ C.get .v zp hvzp - C.get .v (.V0 i) (adj_v_V0 i) ∧
      C.get .v zp hvzp - C.get .v (.V0 i) (adj_v_V0 i) ≤ (D : ℤ) + 24 := by
  have s₁ := step_bounds hC (adj_v_V0 i) (adj_v'_V0 i).symm
  have s₂ := step_bounds hC (adj_v'_V0 i).symm hv'w
  have s₃ := step_bounds hC hv'w hwvp
  have s₄ := step_bounds hC hwvp hvpzp
  have s₅ := step_bounds hC hvpzp hvzp.symm
  rw [degree_V0] at s₁; rw [degree_v'] at s₂; rw [hdw] at s₃
  rw [hdvp] at s₄; rw [hdzp, get_symm C zp .v] at s₅; omega

/-- Under any `ℤ`-interval edge coloring of `sevastianovF b D`, if two edges incident to `.v`
receive colors `1` and `D + 26`, then one connects `.v` to `V_l` and the other connects `.v` to
`V_r`. -/
theorem sevastianov_extreme_neighbors_claim {b D : ℕ}
    {C : (sevastianovF b D).EdgeLabeling ℤ}
    (hC : IsIntIntervalEdgeColoring (sevastianovF b D) C)
    {ze ze' : SevastianovVertex b D}
    (he : (sevastianovF b D).Adj .v ze) (he' : (sevastianovF b D).Adj .v ze')
    (hc_e : C.get .v ze he = 1) (hc_e' : C.get .v ze' he' = (D : ℤ) + 26) :
    ((∃ i, ze = .Vl i) ∧ ∃ j, ze' = .Vr j) ∨
      ((∃ i, ze' = .Vl i) ∧ ∃ j, ze = .Vr j) := by
  rcases sevastianovF_adj_v.mp he with ⟨i, rfl⟩ | ⟨i, rfl⟩ | ⟨i, rfl⟩ <;>
    rcases sevastianovF_adj_v.mp he' with ⟨j, rfl⟩ | ⟨j, rfl⟩ | ⟨j, rfl⟩
  · exact False.elim (false_of_same_partner hC he (adj_v'_V0 i).symm (adj_v'_V0 j) he'
      (degree_V0 b D i) (by rw [degree_v']) (degree_V0 b D j) hc_e hc_e')
  · have := sub_v_V0_bridge_bounds hC i adj_wl_v'.symm adj_wl_vl (adj_vl_Vl j) he'
      (degree_wl b D) (degree_vl b D) (degree_Vl b D j); omega
  · have := sub_v_V0_bridge_bounds hC i adj_wr_v'.symm adj_wr_vr (adj_vr_Vr j) he'
      (degree_wr b D) (degree_vr b D) (degree_Vr b D j); omega
  · have := sub_v_V0_bridge_bounds hC j adj_wl_v'.symm adj_wl_vl (adj_vl_Vl i) he
      (degree_wl b D) (degree_vl b D) (degree_Vl b D i); omega
  · exact False.elim (false_of_same_partner hC he (adj_vl_Vl i).symm (adj_vl_Vl j) he'
      (degree_Vl b D i) (by rw [degree_vl]; omega) (degree_Vl b D j) hc_e hc_e')
  · exact .inl ⟨⟨i, rfl⟩, ⟨j, rfl⟩⟩
  · have := sub_v_V0_bridge_bounds hC j adj_wr_v'.symm adj_wr_vr (adj_vr_Vr i) he
      (degree_wr b D) (degree_vr b D) (degree_Vr b D i); omega
  · exact .inr ⟨⟨j, rfl⟩, ⟨i, rfl⟩⟩
  · exact False.elim (false_of_same_partner hC he (adj_vr_Vr i).symm (adj_vr_Vr j) he'
      (degree_Vr b D i) (by rw [degree_vr]; omega) (degree_Vr b D j) hc_e hc_e')

end ExtremeNeighbors

/-! ### 3. Normalized Case-1 Analysis, General Rigidity, and Full Gadget Lemma -/

section Rigidity

private def isCoreHub {b D : ℕ} : SevastianovVertex b D → Bool
  | .v | .v' | .vl | .vr | .wl | .wr | .u | .ur => true
  | _ => false

private lemma isCoreHub_of_adj {b D : ℕ} {a c : SevastianovVertex b D}
    (hadj : (sevastianovF b D).Adj a c) : isCoreHub a = true ∨ isCoreHub c = true := by
  cases a with
  | x => rcases sevastianovF_adj_x.mp hadj with rfl | rfl <;> exact .inr rfl
  | V0 i => rcases (sevastianovF_adj_V0 i).mp hadj with rfl | rfl <;> exact .inr rfl
  | Vl i => rcases (sevastianovF_adj_Vl i).mp hadj with rfl | rfl <;> exact .inr rfl
  | Vr i => rcases (sevastianovF_adj_Vr i).mp hadj with rfl | rfl <;> exact .inr rfl
  | Ur i => rcases (sevastianovF_adj_Ur i).mp hadj with rfl | rfl | ⟨rfl, _⟩ <;> exact .inr rfl
  | Ud j => obtain rfl := (sevastianovF_adj_Ud j).mp hadj; exact .inr rfl
  | _ => exact .inl rfl

private def isCase1Profile {b D : ℕ} (C : (sevastianovF b D).EdgeLabeling ℤ) : Prop :=
  Set.range C = Set.Icc 1 ((D : ℤ) + 26) ∧
  C.get .wl .vl adj_wl_vl = 9 ∧
  pendantColorSet C = Set.Icc 13 (12 + (b : ℤ)) ∧
  C.incidentColorSet .vl = Set.Icc 2 9 ∧
  C.incidentColorSet .vr = Set.Icc ((D : ℤ) + 18) ((D : ℤ) + 25) ∧
  C.get .wl .v' adj_wl_v' = 10 ∧
  C.get .wr .v' adj_wr_v' = (D : ℤ) + 17

private lemma sevastianovF_case1_ur_pendant {b D : ℕ} (hbD : b ≤ D)
    {C : (sevastianovF b D).EdgeLabeling ℤ}
    (hC : IsIntIntervalEdgeColoring (sevastianovF b D) C)
    (hu_x : C.get .u .x adj_x_u.symm = 12)
    (hc₅ : C.get .u (sevastianovY b D) adj_u_y = (D : ℤ) + 14)
    (hy_ur : C.get .ur (sevastianovY b D) adj_ur_y = (D : ℤ) + 15)
    (hu_set : C.incidentColorSet .u = Set.Icc 12 ((D : ℤ) + 14)) :
    C.incidentColorSet .ur = Set.Icc (14 + (b : ℤ)) ((D : ℤ) + 15) ∧
      pendantColorSet C = Set.Icc 13 (12 + (b : ℤ)) := by
  have hy_eq : sevastianovY b D = .Ur ⟨0, Nat.succ_pos _⟩ := sevastianovY_def b D
  have hur_max : ∀ z ∈ C.incidentColorSet .ur, z ≤ (D : ℤ) + 15 := by
    intro z hz
    obtain ⟨w, hw, rfl⟩ := EdgeLabeling.mem_incidentColorSet_iff.mp hz
    obtain ⟨k, rfl⟩ := sevastianovF_adj_ur.mp hw
    by_cases hk0 : k.val = 0
    · rw [(get_congr_right C hw adj_ur_y
        ((congrArg SevastianovVertex.Ur (Fin.ext hk0)).trans hy_eq.symm)).trans hy_ur]
    · have hk_ne_y : (SevastianovVertex.Ur k : SevastianovVertex b D) ≠ sevastianovY b D := by
        rw [hy_eq]; intro h; exact hk0 (congrArg Fin.val (SevastianovVertex.Ur.inj h))
      have hu_mem : C.get .u (.Ur k) (adj_u_Ur k) ∈ Set.Icc 12 ((D : ℤ) + 14) :=
        hu_set ▸ C.mem_incidentColorSet_of_adj (adj_u_Ur k)
      rw [Set.mem_Icc] at hu_mem
      have hu_ne : C.get .u (.Ur k) (adj_u_Ur k) ≠ (D : ℤ) + 14 :=
        hc₅ ▸ get_ne_of_ne hC (adj_u_Ur k) adj_u_y hk_ne_y
      have hstep := step_sub_le hC (adj_u_Ur k) (adj_ur_Ur k).symm
      rw [degree_Ur_of_ne hk0, get_symm C (.Ur k) .ur] at hstep; omega
  have hur_set : C.incidentColorSet .ur = Set.Icc (14 + (b : ℤ)) ((D : ℤ) + 15) := by
    have hraw := incidentColorSet_eq_Icc_of_max hC
      (hy_ur ▸ C.mem_incidentColorSet_of_adj adj_ur_y) hur_max
    rw [degree_ur] at hraw; convert hraw using 2; omega
  have hur_u : ∀ m : ℕ, m ≤ D - b + 1 → ∀ k : Fin (D - b + 2),
      C.get .ur (.Ur k) (adj_ur_Ur k) = (D : ℤ) + 15 - (m : ℤ) →
      C.get .u (.Ur k) (adj_u_Ur k) = (D : ℤ) + 14 - (m : ℤ) := by
    intro m
    induction m using Nat.strong_induction_on with
    | ind m ih =>
      intro hm k hkur
      rcases m with _ | m'
      · have hky : (SevastianovVertex.Ur k : SevastianovVertex b D) = sevastianovY b D :=
          get_inj hC (adj_ur_Ur k) adj_ur_y (by rw [hkur, hy_ur]; simp)
        rw [(get_congr_right C (adj_u_Ur k) adj_u_y hky).trans hc₅]; simp
      · have hk0 : k.val ≠ 0 := fun h0 ↦ by
          have hcol := (get_congr_right C (adj_ur_Ur k) adj_ur_y
            ((congrArg SevastianovVertex.Ur (Fin.ext h0)).trans hy_eq.symm)).trans hy_ur
          rw [hcol] at hkur; omega
        have hpair := get_eq_sub_one_or_add_one_of_degree_two hC
          (adj_ur_Ur k).symm (adj_u_Ur k).symm (by simp) (degree_Ur_of_ne hk0)
        rw [get_symm C (.Ur k) .ur, get_symm C (.Ur k) .u, hkur] at hpair
        rcases hpair with hgood | hbad
        · rw [hgood]; omega
        · exfalso
          rcases m' with _ | r
          · have hu_mem : C.get .u (.Ur k) (adj_u_Ur k) ∈ Set.Icc 12 ((D : ℤ) + 14) :=
              hu_set ▸ C.mem_incidentColorSet_of_adj (adj_u_Ur k)
            rw [Set.mem_Icc, hbad] at hu_mem; omega
          · have hr_mem : (D : ℤ) + 15 - (r : ℤ) ∈ C.incidentColorSet .ur := by
              rw [hur_set, Set.mem_Icc]; omega
            obtain ⟨w, hw, hwr_col⟩ := EdgeLabeling.mem_incidentColorSet_iff.mp hr_mem
            obtain ⟨k', rfl⟩ := sevastianovF_adj_ur.mp hw
            have hu_k' := ih r (by omega) (by omega) k' hwr_col
            have hkk' : k = k' := SevastianovVertex.Ur.inj
              (get_inj hC (adj_u_Ur k) (adj_u_Ur k') (by rw [hbad, hu_k']; omega))
            subst hkk'; rw [hwr_col] at hkur; omega
  refine ⟨hur_set, ?_⟩
  ext z; simp only [mem_pendantColorSet_iff, Set.mem_Icc]; constructor
  · rintro ⟨j, rfl⟩; rw [apply_pendantEdge C j]
    have hz_mem : C.get .u (.Ud j) (adj_u_Ud j) ∈ Set.Icc 12 ((D : ℤ) + 14) :=
      hu_set ▸ C.mem_incidentColorSet_of_adj (adj_u_Ud j)
    rw [Set.mem_Icc] at hz_mem
    have hne12 : C.get .u (.Ud j) (adj_u_Ud j) ≠ 12 :=
      hu_x ▸ get_ne_of_ne hC (adj_u_Ud j) adj_x_u.symm (by simp)
    refine ⟨by omega, ?_⟩
    by_contra! hgt
    let m : ℕ := ((D : ℤ) + 14 - C.get .u (.Ud j) (adj_u_Ud j)).toNat
    have hm_ur : (D : ℤ) + 15 - (m : ℤ) ∈ C.incidentColorSet .ur := by
      rw [hur_set, Set.mem_Icc]; dsimp [m]; omega
    obtain ⟨w, hw, hwm⟩ := EdgeLabeling.mem_incidentColorSet_iff.mp hm_ur
    obtain ⟨k, rfl⟩ := sevastianovF_adj_ur.mp hw
    have hu_k := hur_u m (by dsimp [m]; omega) k hwm
    cases get_inj hC (adj_u_Ur k) (adj_u_Ud j) (by rw [hu_k]; dsimp [m]; omega)
  · rintro ⟨hlo, hhi⟩
    have hz_u : z ∈ C.incidentColorSet .u := by rw [hu_set, Set.mem_Icc]; omega
    obtain ⟨w, hw, rfl⟩ := EdgeLabeling.mem_incidentColorSet_iff.mp hz_u
    rcases sevastianovF_adj_u.mp hw with rfl | ⟨k, rfl⟩ | ⟨j, rfl⟩
    · rw [hu_x] at hlo; omega
    · exfalso
      have hk_ur : C.get .ur (.Ur k) (adj_ur_Ur k) ∈ Set.Icc (14 + (b : ℤ)) ((D : ℤ) + 15) :=
        hur_set ▸ C.mem_incidentColorSet_of_adj (adj_ur_Ur k)
      rw [Set.mem_Icc] at hk_ur
      let m : ℕ := ((D : ℤ) + 15 - C.get .ur (.Ur k) (adj_ur_Ur k)).toNat
      have hu_k := hur_u m (by dsimp [m]; omega) k (by dsimp [m]; omega)
      rw [hu_k] at hhi; dsimp [m] at hhi; omega
    · exact ⟨j, apply_pendantEdge C j⟩

private lemma sevastianovF_case1_profile {b D : ℕ} (hb : 1 ≤ b) (hbD : b ≤ D)
    {C : (sevastianovF b D).EdgeLabeling ℤ}
    (hC : IsIntIntervalEdgeColoring (sevastianovF b D) C)
    (hv_set : C.incidentColorSet .v = Set.Icc 1 ((D : ℤ) + 26))
    {i₀ j₀ : Fin 7}
    (hVl : C.get .v (.Vl i₀) (adj_v_Vl i₀) = 1)
    (hVr : C.get .v (.Vr j₀) (adj_v_Vr j₀) = (D : ℤ) + 26) :
    isCase1Profile C := by
  have hy_eq : sevastianovY b D = .Ur ⟨0, Nat.succ_pos _⟩ := sevastianovY_def b D
  have s₁ := step_sub_le hC (adj_v_Vl i₀) (adj_vl_Vl i₀).symm
  have s₂ := step_sub_le hC (adj_vl_Vl i₀).symm adj_wl_vl.symm
  have s₃ := step_sub_le hC adj_wl_vl.symm adj_wl_x
  have s₄ := step_sub_le hC adj_wl_x adj_x_u
  have s₅ := step_sub_le hC adj_x_u adj_u_y
  have s₆ := step_sub_le hC adj_u_y adj_wr_y.symm
  have s₇ := step_sub_le hC adj_wr_y.symm adj_wr_vr
  have s₈ := step_sub_le hC adj_wr_vr (adj_vr_Vr j₀)
  have s₉ := step_sub_le hC (adj_vr_Vr j₀) (adj_v_Vr j₀).symm
  rw [degree_Vl, hVl] at s₁; rw [degree_vl] at s₂; rw [degree_wl] at s₃
  rw [degree_x] at s₄; rw [degree_u hbD] at s₅; rw [degree_sevastianovY] at s₆
  rw [degree_wr] at s₇; rw [degree_vr] at s₈
  rw [degree_Vr, get_symm C (.Vr j₀) .v, hVr] at s₉
  have hc₁ : C.get (.Vl i₀) .vl (adj_vl_Vl i₀).symm = 2 := by omega
  have hc₂ : C.get .vl .wl adj_wl_vl.symm = 9 := by omega
  have hc₃ : C.get .wl .x adj_wl_x = 11 := by omega
  have hc₄ : C.get .x .u adj_x_u = 12 := by omega
  have hc₅ : C.get .u (sevastianovY b D) adj_u_y = (D : ℤ) + 14 := by omega
  have hc₆ : C.get (sevastianovY b D) .wr adj_wr_y.symm = (D : ℤ) + 16 := by omega
  have hc₇ : C.get .wr .vr adj_wr_vr = (D : ℤ) + 18 := by omega
  have hc₈ : C.get .vr (.Vr j₀) (adj_vr_Vr j₀) = (D : ℤ) + 25 := by omega
  have hwl_vl : C.get .wl .vl adj_wl_vl = 9 := (get_symm C .wl .vl _).trans hc₂
  have hy_u : C.get (sevastianovY b D) .u adj_u_y.symm = (D : ℤ) + 14 :=
    (get_symm C (sevastianovY b D) .u _).trans hc₅
  have hy_set : C.incidentColorSet (sevastianovY b D) = Set.Icc ((D : ℤ) + 14) ((D : ℤ) + 16) :=
    incidentColorSet_eq_Icc_of_mem hC (hy_u ▸ C.mem_incidentColorSet_of_adj adj_u_y.symm)
      (hc₆ ▸ C.mem_incidentColorSet_of_adj adj_wr_y.symm) (by rw [degree_sevastianovY]; omega)
  have hy_ur : C.get .ur (sevastianovY b D) adj_ur_y = (D : ℤ) + 15 := by
    rw [get_symm C .ur (sevastianovY b D)]
    exact middle_get_of_Icc hC adj_u_y.symm adj_ur_y.symm adj_wr_y.symm
      (by simp) (by simp) (by convert hy_set using 2 <;> omega)
      (by rw [hy_u]; omega) (by rw [hc₆]; omega)
  have hwl_set : C.incidentColorSet .wl = Set.Icc 9 11 :=
    incidentColorSet_eq_Icc_of_mem hC (hwl_vl ▸ C.mem_incidentColorSet_of_adj adj_wl_vl)
      (hc₃ ▸ C.mem_incidentColorSet_of_adj adj_wl_x) (by rw [degree_wl]; omega)
  have hwl_v' : C.get .wl .v' adj_wl_v' = 10 :=
    middle_get_of_Icc hC adj_wl_vl adj_wl_v' adj_wl_x (by simp) (by simp) hwl_set hwl_vl hc₃
  have hwr_y : C.get .wr (sevastianovY b D) adj_wr_y = (D : ℤ) + 16 :=
    (get_symm C .wr (sevastianovY b D) _).trans hc₆
  have hwr_set : C.incidentColorSet .wr = Set.Icc ((D : ℤ) + 16) ((D : ℤ) + 18) :=
    incidentColorSet_eq_Icc_of_mem hC (hwr_y ▸ C.mem_incidentColorSet_of_adj adj_wr_y)
      (hc₇ ▸ C.mem_incidentColorSet_of_adj adj_wr_vr) (by rw [degree_wr]; omega)
  have hwr_v' : C.get .wr .v' adj_wr_v' = (D : ℤ) + 17 :=
    middle_get_of_Icc hC adj_wr_y adj_wr_v' adj_wr_vr (by rw [hy_eq]; simp) (by simp)
      (by convert hwr_set using 2 <;> omega) (by rw [hwr_y]; omega) (by rw [hc₇]; omega)
  have hvl_Vl : C.get .vl (.Vl i₀) (adj_vl_Vl i₀) = 2 := (get_symm C .vl _ _).trans hc₁
  have hvl_set : C.incidentColorSet .vl = Set.Icc 2 9 :=
    incidentColorSet_eq_Icc_of_mem hC (hvl_Vl ▸ C.mem_incidentColorSet_of_adj (adj_vl_Vl i₀))
      (hc₂ ▸ C.mem_incidentColorSet_of_adj adj_wl_vl.symm) (by rw [degree_vl]; omega)
  have hvr_wr : C.get .vr .wr adj_wr_vr.symm = (D : ℤ) + 18 := (get_symm C .vr .wr _).trans hc₇
  have hvr_set : C.incidentColorSet .vr = Set.Icc ((D : ℤ) + 18) ((D : ℤ) + 25) :=
    incidentColorSet_eq_Icc_of_mem hC (hvr_wr ▸ C.mem_incidentColorSet_of_adj adj_wr_vr.symm)
      (hc₈ ▸ C.mem_incidentColorSet_of_adj (adj_vr_Vr j₀)) (by rw [degree_vr]; omega)
  have hu_x : C.get .u .x adj_x_u.symm = 12 := (get_symm C .u .x _).trans hc₄
  have hu_set : C.incidentColorSet .u = Set.Icc 12 ((D : ℤ) + 14) :=
    incidentColorSet_eq_Icc_of_mem hC (hu_x ▸ C.mem_incidentColorSet_of_adj adj_x_u.symm)
      (hc₅ ▸ C.mem_incidentColorSet_of_adj adj_u_y) (by rw [degree_u hbD]; omega)
  obtain ⟨hur_set, hpendant⟩ := sevastianovF_case1_ur_pendant hbD hC hu_x hc₅ hy_ur hu_set
  have hv'_sub : C.incidentColorSet .v' ⊆ Set.Icc 1 ((D : ℤ) + 26) := by
    intro z hz
    have h10 : (10 : ℤ) ∈ C.incidentColorSet .v' :=
      ((get_symm C .v' .wl _).trans hwl_v') ▸ C.mem_incidentColorSet_of_adj adj_wl_v'.symm
    have h17 : (D : ℤ) + 17 ∈ C.incidentColorSet .v' :=
      ((get_symm C .v' .wr _).trans hwr_v') ▸ C.mem_incidentColorSet_of_adj adj_wr_v'.symm
    have b₁ := abs_le.mp (hC.abs_sub_le_degree_sub_one hz h10)
    have b₂ := abs_le.mp (hC.abs_sub_le_degree_sub_one hz h17)
    rw [degree_v'] at b₁ b₂; rw [Set.mem_Icc]; omega
  have hub_sub : ∀ a : SevastianovVertex b D, isCoreHub a = true →
      C.incidentColorSet a ⊆ Set.Icc 1 ((D : ℤ) + 26) := by
    intro a ha; cases a <;> simp [isCoreHub] at ha
    · rw [hv_set]
    · exact hv'_sub
    · rw [hvl_set]; intro z hz; rw [Set.mem_Icc] at hz ⊢; omega
    · rw [hvr_set]; intro z hz; rw [Set.mem_Icc] at hz ⊢; omega
    · rw [hwl_set]; intro z hz; rw [Set.mem_Icc] at hz ⊢; omega
    · rw [hwr_set]; intro z hz; rw [Set.mem_Icc] at hz ⊢; omega
    · rw [hu_set]; intro z hz; rw [Set.mem_Icc] at hz ⊢; omega
    · rw [hur_set]; intro z hz; rw [Set.mem_Icc] at hz ⊢
      have : (15 : ℤ) ≤ 14 + (b : ℤ) := by omega
      omega
  have hrange : Set.range C = Set.Icc 1 ((D : ℤ) + 26) := by
    refine Set.Subset.antisymm ?_ ?_
    · rintro _ ⟨⟨e, he⟩, rfl⟩
      induction e using Sym2.ind with | _ a c =>
      have hadj : (sevastianovF b D).Adj a c := he
      rw [← EdgeLabeling.get_eq C a c hadj]
      rcases isCoreHub_of_adj hadj with ha | hc
      · exact hub_sub a ha (C.mem_incidentColorSet_of_adj hadj)
      · rw [get_symm C a c]; exact hub_sub c hc (C.mem_incidentColorSet_of_adj hadj.symm)
    · intro z hz
      obtain ⟨w, hw, rfl⟩ := EdgeLabeling.mem_incidentColorSet_iff.mp (hv_set ▸ hz)
      rw [EdgeLabeling.get_eq]; exact ⟨⟨s(.v, w), hw⟩, rfl⟩
  exact ⟨hrange, hwl_vl, hpendant, hvl_set, hvr_set, hwl_v', hwr_v'⟩

private lemma shift_v_cases {b D : ℕ} (hb : 1 ≤ b) (hbD : b ≤ D)
    {C : (sevastianovF b D).EdgeLabeling ℤ}
    (hC : IsIntIntervalEdgeColoring (sevastianovF b D) C) :
    ∃ c₁ : ℤ,
      let C₁ := C.compRight (· + (1 - c₁))
      IsIntIntervalEdgeColoring (sevastianovF b D) C₁ ∧
      C₁.incidentColorSet .v = Set.Icc 1 ((D : ℤ) + 26) ∧
      (isCase1Profile C₁ ∨
        (IsIntIntervalEdgeColoring (sevastianovF b D)
            (C₁.compRight (fun z ↦ ((D : ℤ) + 27) - z)) ∧
          (C₁.compRight (fun z ↦ ((D : ℤ) + 27) - z)).incidentColorSet .v =
            Set.Icc 1 ((D : ℤ) + 26) ∧
          isCase1Profile (C₁.compRight (fun z ↦ ((D : ℤ) + 27) - z)))) := by
  obtain ⟨c₁, hv_raw⟩ := exists_incidentColorSet_eq_Icc hC (adj_v_Vl (0 : Fin 7))
  rw [degree_v] at hv_raw
  let C₁ := C.compRight (· + (1 - c₁))
  have hC₁ : IsIntIntervalEdgeColoring (sevastianovF b D) C₁ := hC.compRight_add (1 - c₁)
  have hv₁ : C₁.incidentColorSet .v = Set.Icc 1 ((D : ℤ) + 26) := by
    rw [EdgeLabeling.incidentColorSet_compRight, hv_raw, image_add_Icc]; congr 1 <;> omega
  obtain ⟨ze, he, hc_e⟩ := EdgeLabeling.mem_incidentColorSet_iff.mp
    (show (1 : ℤ) ∈ C₁.incidentColorSet .v by rw [hv₁, Set.mem_Icc]; omega)
  obtain ⟨ze', he', hc_e'⟩ := EdgeLabeling.mem_incidentColorSet_iff.mp
    (show (D : ℤ) + 26 ∈ C₁.incidentColorSet .v by rw [hv₁, Set.mem_Icc]; omega)
  refine ⟨c₁, hC₁, hv₁, ?_⟩
  rcases sevastianov_extreme_neighbors_claim hC₁ he he' hc_e hc_e' with
    ⟨⟨i₀, rfl⟩, ⟨j₀, rfl⟩⟩ | ⟨⟨i₀, rfl⟩, ⟨j₀, rfl⟩⟩
  · exact .inl (sevastianovF_case1_profile hb hbD hC₁ hv₁ hc_e hc_e')
  · let C₂ := C₁.compRight (fun z ↦ ((D : ℤ) + 27) - z)
    have hC₂ := hC₁.compRight_sub_left ((D : ℤ) + 27)
    have hv₂ : C₂.incidentColorSet .v = Set.Icc 1 ((D : ℤ) + 26) := by
      rw [EdgeLabeling.incidentColorSet_compRight, hv₁, image_sub_left_Icc]; congr 1 <;> omega
    have hc₂_Vl : C₂.get .v (.Vl i₀) (adj_v_Vl i₀) = 1 := by
      rw [get_compRight]; change ((D : ℤ) + 27) - C₁.get .v (.Vl i₀) he' = 1; omega
    have hc₂_Vr : C₂.get .v (.Vr j₀) (adj_v_Vr j₀) = (D : ℤ) + 26 := by
      rw [get_compRight]; change ((D : ℤ) + 27) - C₁.get .v (.Vr j₀) he = (D : ℤ) + 26; omega
    exact .inr ⟨hC₂, hv₂, sevastianovF_case1_profile hb hbD hC₂ hv₂ hc₂_Vl hc₂_Vr⟩

/-- Rigidity of `ℤ`-interval edge colorings on `sevastianovF b D` (`1 ≤ b ≤ D`): the global color
range is `Set.Icc c₁ (c₁ + (D + 25))` for some `c₁ : ℤ`, the bridge edge `w_l - v_l` receives
either `c₁ + 8` or `c₁ + (D + 25) - 8`, and the pendant color set is forced accordingly to
`Set.Icc (c₁ + 12) (c₁ + 11 + b)` or `Set.Icc (c₁ + (D + 25) - 11 - b) (c₁ + (D + 25) - 12)`. -/
theorem sevastianovF_rigidity {b D : ℕ} (hb : 1 ≤ b) (hbD : b ≤ D)
    {C : (sevastianovF b D).EdgeLabeling ℤ}
    (hC : IsIntIntervalEdgeColoring (sevastianovF b D) C) :
    ∃ c₁ : ℤ,
      Set.range C = Set.Icc c₁ (c₁ + ((D : ℤ) + 25)) ∧
      (C.get .wl .vl adj_wl_vl = c₁ + 8 ∨
        C.get .wl .vl adj_wl_vl = c₁ + ((D : ℤ) + 25) - 8) ∧
      (C.get .wl .vl adj_wl_vl = c₁ + 8 →
        pendantColorSet C = Set.Icc (c₁ + 12) (c₁ + 11 + (b : ℤ))) ∧
      (C.get .wl .vl adj_wl_vl = c₁ + ((D : ℤ) + 25) - 8 →
        pendantColorSet C =
          Set.Icc (c₁ + ((D : ℤ) + 25) - 11 - (b : ℤ)) (c₁ + ((D : ℤ) + 25) - 12)) := by
  obtain ⟨c₁, _, _, hcases⟩ := shift_v_cases hb hbD hC
  refine ⟨c₁, ?_⟩
  rcases hcases with ⟨hrg0, hwl, hpd0, _⟩ | ⟨_, _, hrg0, hwl, hpd0, _⟩
  · have hrg := eq_Icc_of_image_add_eq ((range_compRight C _).symm.trans hrg0)
    have hpd := eq_Icc_of_image_add_eq ((pendantColorSet_compRight C _).symm.trans hpd0)
    rw [get_compRight] at hwl
    refine ⟨by convert hrg using 2 <;> omega, .inl (by omega), fun _ ↦ ?_,
      fun h ↦ absurd h (by omega)⟩
    convert hpd using 2 <;> omega
  · have hrg1 := eq_Icc_of_image_sub_left_eq ((range_compRight _ _).symm.trans hrg0)
    have hrg := eq_Icc_of_image_add_eq ((range_compRight C _).symm.trans hrg1)
    have hpd1 := eq_Icc_of_image_sub_left_eq ((pendantColorSet_compRight _ _).symm.trans hpd0)
    have hpd := eq_Icc_of_image_add_eq ((pendantColorSet_compRight C _).symm.trans hpd1)
    rw [get_compRight, get_compRight] at hwl
    refine ⟨by convert hrg using 2 <;> omega, .inr (by omega),
      fun h ↦ absurd h (by omega), fun _ ↦ ?_⟩
    convert hpd using 2 <;> omega

/-- Full structural and interval-coloring theorem for the Sevastianov gadget `F(b, T)`
(`T = D + 25`) when `1 ≤ b ≤ D` and `Even D`: `sevastianovF b D` is topologically planar,
bipartite, and interval colorable, and every `ℤ`-interval coloring satisfies the palette and
pendant-color rigidity dichotomy. -/
theorem sevastianov_lemma_s {b D : ℕ} (hb : 1 ≤ b) (hbD : b ≤ D) (hEven : Even D) :
    (sevastianovF b D).IsTopologicallyPlanar ∧
    (sevastianovF b D).IsBipartite ∧
    (sevastianovF b D).IsIntervalColorable ∧
    ∀ C : (sevastianovF b D).EdgeLabeling ℤ,
      IsIntIntervalEdgeColoring (sevastianovF b D) C →
      ∃ c₁ : ℤ,
        Set.range C = Set.Icc c₁ (c₁ + ((D : ℤ) + 25)) ∧
        (C.get .wl .vl adj_wl_vl = c₁ + 8 ∨
          C.get .wl .vl adj_wl_vl = c₁ + ((D : ℤ) + 25) - 8) ∧
        (C.get .wl .vl adj_wl_vl = c₁ + 8 →
          pendantColorSet C = Set.Icc (c₁ + 12) (c₁ + 11 + (b : ℤ))) ∧
        (C.get .wl .vl adj_wl_vl = c₁ + ((D : ℤ) + 25) - 8 →
          pendantColorSet C =
            Set.Icc (c₁ + ((D : ℤ) + 25) - 11 - (b : ℤ)) (c₁ + ((D : ℤ) + 25) - 12)) :=
  ⟨isTopologicallyPlanar_sevastianovF b D, isBipartite_sevastianovF b D,
    isIntervalColorable_sevastianovF hb hbD hEven, fun _ hC ↦ sevastianovF_rigidity hb hbD hC⟩

end Rigidity

/-! ### 4. Single-Pendant Dichotomy, Singleton Spectrum, and the `{3, ..., 40}` Example -/

section ConsequencesAndExamples

/-- For `b = 1` and `1 ≤ D`, if the unique pendant edge of `sevastianovF 1 D` receives color `q`
under a `ℤ`-interval coloring `C`, then `Set.range C` is either `[q - 12, q + D + 13]` or
`[q - D - 13, q + 12]`. -/
theorem sevastianovF_single_pendant_range_dichotomy {D : ℕ} (hD : 1 ≤ D)
    {C : (sevastianovF 1 D).EdgeLabeling ℤ}
    (hC : IsIntIntervalEdgeColoring (sevastianovF 1 D) C) :
    let q := C (pendantEdge 1 D ⟨0, Nat.one_pos⟩)
    Set.range C = Set.Icc (q - 12) (q + (D : ℤ) + 13) ∨
      Set.range C = Set.Icc (q - (D : ℤ) - 13) (q + 12) := by
  intro q
  obtain ⟨c₁, hrange, hor, h1, h2⟩ := sevastianovF_rigidity le_rfl hD hC
  have hq_mem : q ∈ pendantColorSet C := mem_pendantColorSet_iff.mpr ⟨⟨0, Nat.one_pos⟩, rfl⟩
  rcases hor with hleft | hright
  · have hq_Icc := h1 hleft ▸ hq_mem; rw [Set.mem_Icc] at hq_Icc
    exact .inl (by rw [hrange]; congr 1 <;> omega)
  · have hq_Icc := h2 hright ▸ hq_mem; rw [Set.mem_Icc] at hq_Icc
    exact .inr (by rw [hrange]; congr 1 <;> omega)

/-- Every `ℤ`-interval edge coloring of `sevastianovF b D` (`1 ≤ b ≤ D`) uses exactly `D + 26`
distinct colors. -/
theorem ncard_range_of_isIntIntervalEdgeColoring_sevastianovF {b D : ℕ} (hb : 1 ≤ b)
    (hbD : b ≤ D) {C : (sevastianovF b D).EdgeLabeling ℤ}
    (hC : IsIntIntervalEdgeColoring (sevastianovF b D) C) :
    (Set.range C).ncard = D + 26 := by
  obtain ⟨c₁, hrange, _⟩ := sevastianovF_rigidity hb hbD hC
  rw [hrange, ← Finset.coe_Icc, Set.ncard_coe_finset, Int.card_Icc]; omega

/-- For `1 ≤ b ≤ D` with `Even D`, the interval spectrum `(sevastianovF b D).intervalColorableSet`
equals `{D + 26}`. -/
theorem intervalColorableSet_sevastianovF {b D : ℕ} (hb : 1 ≤ b) (hbD : b ≤ D) (hEven : Even D) :
    (sevastianovF b D).intervalColorableSet = {D + 26} := by
  ext t; simp only [Set.mem_singleton_iff]; constructor
  · intro ht
    rw [mem_intervalColorableSet_iff_exists_int (connected_sevastianovF b D)] at ht
    obtain ⟨_, C, hC, hcard⟩ := ht
    rw [ncard_range_of_isIntIntervalEdgeColoring_sevastianovF hb hbD hC] at hcard
    exact hcard.symm
  · rintro rfl; exact mem_intervalColorableSet_sevastianovF hb hbD hEven

/-- For `b = 2` and `D = 12` (`T = 37`), any `ℤ`-interval coloring of `sevastianovF 2 12` with
global palette `Set.Icc 3 40` assigns pendant color set `{15, 16}` or `{27, 28}`. -/
theorem pendantColorSet_sevastianovF_example_three_to_forty
    {C : (sevastianovF 2 12).EdgeLabeling ℤ}
    (hC : IsIntIntervalEdgeColoring (sevastianovF 2 12) C)
    (hrange : Set.range C = Set.Icc 3 40) :
    pendantColorSet C = ({15, 16} : Set ℤ) ∨ pendantColorSet C = ({27, 28} : Set ℤ) := by
  obtain ⟨c₁, hrg, hor, h1, h2⟩ := sevastianovF_rigidity (by omega) (by omega) hC
  have h3 : (3 : ℤ) ∈ Set.Icc c₁ (c₁ + ((12 : ℕ) + 25)) := by
    rw [← hrg, hrange, Set.mem_Icc]; omega
  have hc₁_mem : c₁ ∈ Set.Icc (3 : ℤ) 40 := by rw [← hrange, hrg, Set.mem_Icc]; omega
  rw [Set.mem_Icc] at h3 hc₁_mem
  obtain rfl : c₁ = 3 := by omega
  rcases hor with hleft | hright
  · left; rw [h1 hleft]
    ext z; simp only [Set.mem_Icc, Set.mem_insert_iff, Set.mem_singleton_iff]; omega
  · right; rw [h2 hright]
    ext z; simp only [Set.mem_Icc, Set.mem_insert_iff, Set.mem_singleton_iff]; omega

/-- Non-vacuity and sharpness of the `T = 37, b = 2` example on `Set.Icc 3 40`: both pendant
color sets `{15, 16}` and `{27, 28}` are realized by `ℤ`-interval colorings of
`sevastianovF 2 12`. -/
theorem exists_sevastianovF_example_three_to_forty_both_cases :
    (∃ C : (sevastianovF 2 12).EdgeLabeling ℤ,
      IsIntIntervalEdgeColoring (sevastianovF 2 12) C ∧
      Set.range C = Set.Icc 3 40 ∧
      pendantColorSet C = ({15, 16} : Set ℤ)) ∧
    (∃ C : (sevastianovF 2 12).EdgeLabeling ℤ,
      IsIntIntervalEdgeColoring (sevastianovF 2 12) C ∧
      Set.range C = Set.Icc 3 40 ∧
      pendantColorSet C = ({27, 28} : Set ℤ)) := by
  have hb : 1 ≤ 2 := by omega
  have hbD : 2 ≤ 12 := by omega
  have hEven : Even 12 := ⟨6, rfl⟩
  have hC₀ := isIntIntervalEdgeColoring_sevastianovStdColoring hb hbD hEven
  have hrg₀ := range_sevastianovStdColoring hb hbD hEven
  constructor
  · refine ⟨(sevastianovStdColoring hb hbD hEven).compRight (· + 2),
      hC₀.compRight_add 2, ?_, ?_⟩
    · rw [range_compRight, hrg₀, image_add_Icc]; congr 1
    · ext z
      simp only [mem_pendantColorSet_iff, EdgeLabeling.compRight_apply,
        pendant_apply_sevastianovStdColoring, Set.mem_insert_iff, Set.mem_singleton_iff]
      exact ⟨by rintro ⟨j, rfl⟩; have := j.isLt; omega,
        by rintro (rfl | rfl); exacts [⟨⟨0, by omega⟩, by norm_num⟩, ⟨⟨1, by omega⟩, by norm_num⟩]⟩
  · refine ⟨(sevastianovStdColoring hb hbD hEven).compRight (fun c ↦ 41 - c),
      hC₀.compRight_sub_left 41, ?_, ?_⟩
    · rw [range_compRight, hrg₀, image_sub_left_Icc]; congr 1
    · ext z
      simp only [mem_pendantColorSet_iff, EdgeLabeling.compRight_apply,
        pendant_apply_sevastianovStdColoring, Set.mem_insert_iff, Set.mem_singleton_iff]
      exact ⟨by rintro ⟨j, rfl⟩; have := j.isLt; omega,
        by rintro (rfl | rfl); exacts [⟨⟨1, by omega⟩, by norm_num⟩, ⟨⟨0, by omega⟩, by norm_num⟩]⟩

end ConsequencesAndExamples

/-! ### 5. Odd-`D` Non-Colorability -/

section OddNonColorability

/-- When `1 ≤ b ≤ D` and `Odd D`, `sevastianovF b D` admits no `ℤ`-interval edge coloring. -/
theorem not_isIntIntervalEdgeColoring_sevastianovF_of_odd {b D : ℕ}
    (hb : 1 ≤ b) (hbD : b ≤ D) (hOdd : Odd D)
    (C : (sevastianovF b D).EdgeLabeling ℤ) :
    ¬ IsIntIntervalEdgeColoring (sevastianovF b D) C := by
  intro hC
  obtain ⟨C', hC', hv, hrg', hwl', hpend', hvl, hvr, hwl_v', hwr_v'⟩ :
      ∃ C' : (sevastianovF b D).EdgeLabeling ℤ,
        IsIntIntervalEdgeColoring (sevastianovF b D) C' ∧
        C'.incidentColorSet .v = Set.Icc 1 ((D : ℤ) + 26) ∧ isCase1Profile C' := by
    obtain ⟨c₁, hC₁, hv₁, hcases⟩ := shift_v_cases hb hbD hC
    rcases hcases with hp | ⟨hC₂, hv₂, hp⟩
    · exact ⟨_, hC₁, hv₁, hp⟩
    · exact ⟨_, hC₂, hv₂, hp⟩
  obtain ⟨q, rfl⟩ := hOdd
  have hex_v0 : ∀ m : Fin (q + 4),
      ∃ i : Fin ((2 * q + 1) + 12),
        C'.get .v (.V0 i) (adj_v_V0 i) = 11 + 2 * (m.val : ℤ) := by
    intro m
    have hm_lt := m.isLt
    have hk_mem : 11 + 2 * (m.val : ℤ) ∈ C'.incidentColorSet .v := by
      rw [hv, Set.mem_Icc]; omega
    obtain ⟨w, hw, hcol⟩ := EdgeLabeling.mem_incidentColorSet_iff.mp hk_mem
    rcases sevastianovF_adj_v.mp hw with ⟨i, rfl⟩ | ⟨i, rfl⟩ | ⟨i, rfl⟩
    · exact ⟨i, hcol⟩
    · exfalso
      have hstep := step_sub_le hC' (adj_vl_Vl i) (adj_v_Vl i).symm
      rw [degree_Vl, get_symm C' (.Vl i) .v] at hstep
      have hmem_vl : C'.get .vl (.Vl i) (adj_vl_Vl i) ∈ Set.Icc 2 9 :=
        hvl ▸ C'.mem_incidentColorSet_of_adj (adj_vl_Vl i)
      rw [Set.mem_Icc] at hmem_vl; omega
    · exfalso
      have hstep := step_sub_le hC' (adj_v_Vr i) (adj_vr_Vr i).symm
      rw [degree_Vr, get_symm C' (.Vr i) .vr] at hstep
      have hmem_vr : C'.get .vr (.Vr i) (adj_vr_Vr i) ∈
          Set.Icc (((2 * q + 1 : ℕ) : ℤ) + 18) (((2 * q + 1 : ℕ) : ℤ) + 25) :=
        hvr ▸ C'.mem_incidentColorSet_of_adj (adj_vr_Vr i)
      rw [Set.mem_Icc] at hmem_vr; omega
  choose idx hidx using hex_v0
  have hidx_inj : Function.Injective idx := fun m₁ m₂ heq ↦ by
    have h1 := hidx m₁; have h2 := hidx m₂; rw [heq] at h1
    exact Fin.ext (by omega)
  let p : Fin (q + 4) → ℤ := fun m ↦ C'.get .v' (.V0 (idx m)) (adj_v'_V0 (idx m))
  have hp_even : ∀ m : Fin (q + 4),
      (p m = 10 + 2 * (m.val : ℤ) ∨ p m = 12 + 2 * (m.val : ℤ)) ∧
        p m ≠ 10 ∧ p m ≠ 2 * (q : ℤ) + 18 := by
    intro m
    have hpair := get_eq_sub_one_or_add_one_of_degree_two hC'
      (adj_v_V0 (idx m)).symm (adj_v'_V0 (idx m)).symm (by simp) (degree_V0 b _ (idx m))
    rw [get_symm C' (.V0 (idx m)) .v, get_symm C' (.V0 (idx m)) .v', hidx m] at hpair
    have hwl_symm : C'.get .v' .wl adj_wl_v'.symm = 10 :=
      (get_symm C' .v' .wl _).trans hwl_v'
    have hwr_symm : C'.get .v' .wr adj_wr_v'.symm = 2 * (q : ℤ) + 18 := by
      rw [get_symm C' .v' .wr, hwr_v']; push_cast; ring
    have hne10 : p m ≠ 10 :=
      hwl_symm ▸ get_ne_of_ne hC' (adj_v'_V0 (idx m)) adj_wl_v'.symm (by simp)
    have hne18 : p m ≠ 2 * (q : ℤ) + 18 :=
      hwr_symm ▸ get_ne_of_ne hC' (adj_v'_V0 (idx m)) adj_wr_v'.symm (by simp)
    exact ⟨by dsimp [p]; omega, hne10, hne18⟩
  let r : Fin (q + 4) → Fin (q + 3) := fun m ↦
    ⟨((p m - 12) / 2).toNat, by
      have := m.isLt; obtain ⟨_, _, _⟩ := hp_even m; omega⟩
  have hr_eq : ∀ m : Fin (q + 4), p m = 12 + 2 * ((r m).val : ℤ) := fun m ↦ by
    have := m.isLt; obtain ⟨_, _, _⟩ := hp_even m; dsimp [r]; omega
  have hr_inj : Function.Injective r := fun m₁ m₂ heq ↦ by
    have hp_eq : p m₁ = p m₂ := by rw [hr_eq m₁, hr_eq m₂, heq]
    exact hidx_inj (SevastianovVertex.V0.inj
      (get_inj hC' (adj_v'_V0 (idx m₁)) (adj_v'_V0 (idx m₂)) hp_eq))
  have hcard := Fintype.card_le_of_injective r hr_inj
  simp only [Fintype.card_fin] at hcard; omega

/-- When `1 ≤ b ≤ D` and `Odd D`, `sevastianovF b D` is not interval colorable. -/
theorem not_isIntervalColorable_sevastianovF_of_odd {b D : ℕ}
    (hb : 1 ≤ b) (hbD : b ≤ D) (hOdd : Odd D) :
    ¬ (sevastianovF b D).IsIntervalColorable := by
  rw [← isIntIntervalColorable_iff_isIntervalColorable
    (connected_sevastianovF b D) (sevastianovF_ne_bot b D)]
  rintro ⟨C, hC⟩
  exact not_isIntIntervalEdgeColoring_sevastianovF_of_odd hb hbD hOdd C hC

end OddNonColorability

end Papers.arxiv_2205_05947
