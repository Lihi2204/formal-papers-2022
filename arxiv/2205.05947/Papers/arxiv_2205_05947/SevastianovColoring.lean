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


public import Papers.arxiv_2205_05947.SevastianovGadget

import Mathlib.Data.Int.Interval

/-!
# Explicit Interval Coloring and Pendant-Color Builders for `F(b, T)`

Formalizes the explicit `ℤ`-interval edge coloring of the Sevastianov gadget `F(b, T)`
(`T = D + 25`) for `1 ≤ b ≤ D` and `Even D` from Section 3.1 of `arXiv:2205.05947v1`, together
with pendant automorphisms and shifted/reflected `ℤ`-interval colorings realizing arbitrary pendant
color permutations and prescribed single-pendant colors.

## Main declarations

- `Papers.arxiv_2205_05947.sevastianovStdColoring`,
  `isIntIntervalEdgeColoring_sevastianovStdColoring`, `range_sevastianovStdColoring`,
  `pendant_apply_sevastianovStdColoring`, `isIntervalColorable_sevastianovF`,
  `mem_intervalColorableSet_sevastianovF`: explicit `ℤ`-interval edge coloring on `[1, D + 26]` for
  `1 ≤ b ≤ D` and `Even D`, together with interval colorability and membership `D + 26 ∈ S(F)`.
- `Papers.arxiv_2205_05947.sevastianovPermAuto`, `range_pullback_iso_eq`,
  `exists_type1_coloring_sevastianovF`, `exists_single_pendant_type1_coloring`,
  `exists_single_pendant_type2_coloring`: pendant automorphisms and shifted/reflected `ℤ`-interval
  colorings realizing arbitrary pendant color permutations and prescribed single-pendant colors.

## Source correspondence

Formalizes the interval-colorability part of `\label{s}` (line 278) and the explicit `ℤ`-interval
coloring in Section 3.1 of `arXiv:2205.05947v1`
(`Interval-thickness-2022-5-12.tex`, lines 294–304), plus the
single-pendant shift/reflection builders used in Section 3.2 (lines 370–392).

## Formalization Notes

None in this module.
-/

public section

namespace Papers.arxiv_2205_05947

open SimpleGraph

/-! ### 3. Explicit Interval Coloring and Pendant-Color Builders -/

section ExplicitColoring

private def v0ColorV' (D : ℕ) (i : Fin (D + 12)) : ℤ :=
  if i.val < 3 then 7 + (i.val : ℤ)
  else if i.val < D + 9 then
    if (i.val - 3) % 2 = 0 then 12 + ((i.val - 3 : ℕ) : ℤ) else 10 + ((i.val - 3 : ℕ) : ℤ)
  else (D : ℤ) + 18 + ((i.val - (D + 9) : ℕ) : ℤ)

private def stdDirColor (b D : ℕ) : SevastianovVertex b D → SevastianovVertex b D → Option ℤ
  | .v, .V0 i => some (8 + (i.val : ℤ))
  | .v', .V0 i => some (v0ColorV' D i)
  | .v, .Vl i => some (1 + (i.val : ℤ))
  | .vl, .Vl i => some (2 + (i.val : ℤ))
  | .v, .Vr i => some ((D : ℤ) + 20 + (i.val : ℤ))
  | .vr, .Vr i => some ((D : ℤ) + 19 + (i.val : ℤ))
  | .u, .Ur i => some ((D : ℤ) + 14 - (i.val : ℤ))
  | .ur, .Ur i => some ((D : ℤ) + 15 - (i.val : ℤ))
  | .u, .Ud j => some (13 + (j.val : ℤ))
  | .wl, .vl => some 9 | .wl, .v' => some 10 | .wl, .x => some 11 | .x, .u => some 12
  | .wr, .Ur _ => some ((D : ℤ) + 16)
  | .wr, .v' => some ((D : ℤ) + 17)
  | .wr, .vr => some ((D : ℤ) + 18)
  | _, _ => none

private def stdSymColor (b D : ℕ) (a c : SevastianovVertex b D) : ℤ :=
  match stdDirColor b D a c with
  | some k => k
  | none => (stdDirColor b D c a).getD 0

private lemma stdSymColor_comm {b D : ℕ} (a c : SevastianovVertex b D) :
    stdSymColor b D c a = stdSymColor b D a c := by
  have hnot_both : stdDirColor b D a c = none ∨ stdDirColor b D c a = none := by
    cases a <;> cases c <;> simp [stdDirColor]
  unfold stdSymColor
  rcases hnot_both with ha | hc
  · rw [ha]; cases stdDirColor b D c a <;> rfl
  · rw [hc]; cases stdDirColor b D a c <;> rfl

/-- Explicit `ℤ`-interval edge coloring of `sevastianovF b D` on `[1, D + 26]` when `1 ≤ b`,
`b ≤ D`, and `Even D`, matching Section 3.1 of `arXiv:2205.05947`. -/
def sevastianovStdColoring {b D : ℕ} (_hb : 1 ≤ b) (_hbD : b ≤ D) (_hEven : Even D) :
    (sevastianovF b D).EdgeLabeling ℤ :=
  EdgeLabeling.mk (fun a c _ ↦ stdSymColor b D a c) (fun a c _ ↦ stdSymColor_comm a c)

private lemma std_get {b D : ℕ} (hb : 1 ≤ b) (hbD : b ≤ D) (hEven : Even D)
    (a c : SevastianovVertex b D) (h : (sevastianovF b D).Adj a c) :
    (sevastianovStdColoring hb hbD hEven).get a c h = stdSymColor b D a c := by rfl

/-- Under `sevastianovStdColoring`, the `j`-th pendant edge receives color `13 + j`. -/
@[simp] theorem pendant_apply_sevastianovStdColoring {b D : ℕ} (hb : 1 ≤ b) (hbD : b ≤ D)
    (hEven : Even D) (j : Fin b) :
    sevastianovStdColoring hb hbD hEven (pendantEdge b D j) = 13 + (j.val : ℤ) :=
  (apply_pendantEdge _ j).trans rfl

/-- Under `sevastianovStdColoring`, the edge `wl - vl` receives color `9`. -/
@[simp] theorem get_wl_vl_sevastianovStdColoring {b D : ℕ} (hb : 1 ≤ b) (hbD : b ≤ D)
    (hEven : Even D) :
    (sevastianovStdColoring hb hbD hEven).get .wl .vl adj_wl_vl = 9 := by rfl

private lemma incident_pair_Icc {b D : ℕ} {C : (sevastianovF b D).EdgeLabeling ℤ}
    {z w₁ w₂ : SevastianovVertex b D} (lo hi : ℤ)
    (h₁ : (sevastianovF b D).Adj z w₁) (h₂ : (sevastianovF b D).Adj z w₂)
    (hadj : ∀ w, (sevastianovF b D).Adj z w → w = w₁ ∨ w = w₂)
    (hdeg : (sevastianovF b D).degree z = 2) (hlen : hi = lo + 1)
    (hlo : 1 ≤ lo) (hhi : hi ≤ (D : ℤ) + 26)
    (hc : (C.get z w₁ h₁ = lo ∧ C.get z w₂ h₂ = hi) ∨
      (C.get z w₁ h₁ = hi ∧ C.get z w₂ h₂ = lo)) :
    ∃ a c : ℤ, C.incidentColorSet z = Set.Icc a c ∧
      (c + 1 - a).toNat = (sevastianovF b D).degree z ∧ 1 ≤ a ∧ c ≤ (D : ℤ) + 26 := by
  refine ⟨lo, hi, ?_, by omega, hlo, hhi⟩
  ext k; simp only [EdgeLabeling.mem_incidentColorSet_iff, Set.mem_Icc]
  constructor
  · rintro ⟨w, hw, rfl⟩
    rcases hadj w hw with rfl | rfl <;> rcases hc with ⟨e₁, e₂⟩ | ⟨e₁, e₂⟩ <;> omega
  · rintro ⟨hk1, hk2⟩
    have hk : k = lo ∨ k = hi := by omega
    rcases hc with ⟨e₁, e₂⟩ | ⟨e₁, e₂⟩ <;> rcases hk with rfl | rfl
    · exact ⟨w₁, h₁, e₁⟩
    · exact ⟨w₂, h₂, e₂⟩
    · exact ⟨w₂, h₂, e₂⟩
    · exact ⟨w₁, h₁, e₁⟩

private lemma incident_triple_Icc {b D : ℕ} {C : (sevastianovF b D).EdgeLabeling ℤ}
    {z w₁ w₂ w₃ : SevastianovVertex b D} (lo : ℤ)
    (h₁ : (sevastianovF b D).Adj z w₁) (h₂ : (sevastianovF b D).Adj z w₂)
    (h₃ : (sevastianovF b D).Adj z w₃)
    (hadj : ∀ w, (sevastianovF b D).Adj z w → w = w₁ ∨ w = w₂ ∨ w = w₃)
    (hdeg : (sevastianovF b D).degree z = 3)
    (hlo : 1 ≤ lo) (hhi : lo + 2 ≤ (D : ℤ) + 26)
    (hc₁ : C.get z w₁ h₁ = lo) (hc₂ : C.get z w₂ h₂ = lo + 1) (hc₃ : C.get z w₃ h₃ = lo + 2) :
    ∃ a c : ℤ, C.incidentColorSet z = Set.Icc a c ∧
      (c + 1 - a).toNat = (sevastianovF b D).degree z ∧ 1 ≤ a ∧ c ≤ (D : ℤ) + 26 := by
  refine ⟨lo, lo + 2, ?_, by omega, hlo, hhi⟩
  ext k; simp only [EdgeLabeling.mem_incidentColorSet_iff, Set.mem_Icc]
  constructor
  · rintro ⟨w, hw, rfl⟩; rcases hadj w hw with rfl | rfl | rfl <;> omega
  · rintro ⟨hk1, hk2⟩
    have hk : k = lo ∨ k = lo + 1 ∨ k = lo + 2 := by omega
    rcases hk with rfl | rfl | rfl
    · exact ⟨w₁, h₁, hc₁⟩
    · exact ⟨w₂, h₂, hc₂⟩
    · exact ⟨w₃, h₃, hc₃⟩

private lemma incidentColorSet_std_eq {b D : ℕ} (hb : 1 ≤ b) (hbD : b ≤ D) (hEven : Even D)
    (z : SevastianovVertex b D) :
    ∃ lo hi : ℤ,
      (sevastianovStdColoring hb hbD hEven).incidentColorSet z = Set.Icc lo hi ∧
      (hi + 1 - lo).toNat = (sevastianovF b D).degree z ∧ 1 ≤ lo ∧ hi ≤ (D : ℤ) + 26 := by
  obtain ⟨m, rfl⟩ := even_iff_two_dvd.mp hEven
  cases z with
  | v =>
    refine ⟨1, (2 * m : ℤ) + 26, ?_, by rw [degree_v]; omega, by omega, by omega⟩
    ext k; simp only [EdgeLabeling.mem_incidentColorSet_iff, Set.mem_Icc]
    constructor
    · rintro ⟨w, hw, rfl⟩; rw [std_get]
      rcases sevastianovF_adj_v.mp hw with ⟨i, rfl⟩ | ⟨i, rfl⟩ | ⟨i, rfl⟩ <;>
        (dsimp [stdSymColor, stdDirColor]; have := i.isLt; omega)
    · rintro ⟨hlo, hhi⟩
      by_cases hk7 : k ≤ 7
      · refine ⟨.Vl ⟨(k - 1).toNat, by omega⟩, adj_v_Vl _, ?_⟩
        rw [std_get]; dsimp [stdSymColor, stdDirColor]; omega
      · by_cases hk19 : k ≤ (2 * m : ℤ) + 19
        · refine ⟨.V0 ⟨(k - 8).toNat, by omega⟩, adj_v_V0 _, ?_⟩
          rw [std_get]; dsimp [stdSymColor, stdDirColor]; omega
        · refine ⟨.Vr ⟨(k - ((2 * m : ℤ) + 20)).toNat, by omega⟩, adj_v_Vr _, ?_⟩
          rw [std_get]; dsimp [stdSymColor, stdDirColor]; omega
  | v' =>
    refine ⟨7, (2 * m : ℤ) + 20, ?_, by rw [degree_v']; omega, by omega, by omega⟩
    ext k; simp only [EdgeLabeling.mem_incidentColorSet_iff, Set.mem_Icc]
    constructor
    · rintro ⟨w, hw, rfl⟩; rw [std_get]
      rcases sevastianovF_adj_v'.mp hw with rfl | rfl | ⟨i, rfl⟩
      · dsimp [stdSymColor, stdDirColor]; omega
      · dsimp [stdSymColor, stdDirColor]; omega
      · dsimp [stdSymColor, stdDirColor, v0ColorV']; have := i.isLt; split_ifs <;> omega
    · rintro ⟨hlo, hhi⟩
      by_cases hk9 : k ≤ 9
      · refine ⟨.V0 ⟨(k - 7).toNat, by omega⟩, adj_v'_V0 _, ?_⟩
        rw [std_get]; dsimp [stdSymColor, stdDirColor, v0ColorV']; split_ifs <;> omega
      · by_cases hk10 : k = 10
        · subst hk10; exact ⟨.wl, adj_wl_v'.symm, rfl⟩
        · by_cases hk16 : k ≤ (2 * m : ℤ) + 16
          · let r : ℕ := (k - 11).toNat
            let idx : ℕ := if r % 2 = 0 then r + 4 else r + 2
            have hlt : idx < 2 * m + 12 := by dsimp [idx, r]; split_ifs <;> omega
            refine ⟨.V0 ⟨idx, hlt⟩, adj_v'_V0 _, ?_⟩
            rw [std_get]; dsimp [stdSymColor, stdDirColor, v0ColorV', idx, r]; split_ifs <;> omega
          · by_cases hk17 : k = (2 * m : ℤ) + 17
            · subst hk17; exact ⟨.wr, adj_wr_v'.symm, rfl⟩
            · refine ⟨.V0 ⟨2 * m + 9 + (k - ((2 * m : ℤ) + 18)).toNat, by omega⟩, adj_v'_V0 _, ?_⟩
              rw [std_get]; dsimp [stdSymColor, stdDirColor, v0ColorV']; split_ifs <;> omega
  | vl =>
    refine ⟨2, 9, ?_, by rw [degree_vl]; omega, by omega, by omega⟩
    ext k; simp only [EdgeLabeling.mem_incidentColorSet_iff, Set.mem_Icc]
    constructor
    · rintro ⟨w, hw, rfl⟩; rw [std_get]
      rcases sevastianovF_adj_vl.mp hw with rfl | ⟨i, rfl⟩
      · dsimp [stdSymColor, stdDirColor]; omega
      · dsimp [stdSymColor, stdDirColor]; have := i.isLt; omega
    · rintro ⟨hlo, hhi⟩
      by_cases hk9 : k = 9
      · subst hk9; exact ⟨.wl, adj_wl_vl.symm, rfl⟩
      · refine ⟨.Vl ⟨(k - 2).toNat, by omega⟩, adj_vl_Vl _, ?_⟩
        rw [std_get]; dsimp [stdSymColor, stdDirColor]; omega
  | vr =>
    refine ⟨(2 * m : ℤ) + 18, (2 * m : ℤ) + 25, ?_, by rw [degree_vr]; omega, by omega, by omega⟩
    ext k; simp only [EdgeLabeling.mem_incidentColorSet_iff, Set.mem_Icc]
    constructor
    · rintro ⟨w, hw, rfl⟩; rw [std_get]
      rcases sevastianovF_adj_vr.mp hw with rfl | ⟨i, rfl⟩
      · dsimp [stdSymColor, stdDirColor]; omega
      · dsimp [stdSymColor, stdDirColor]; have := i.isLt; omega
    · rintro ⟨hlo, hhi⟩
      by_cases hk18 : k = (2 * m : ℤ) + 18
      · subst hk18; exact ⟨.wr, adj_wr_vr.symm, rfl⟩
      · refine ⟨.Vr ⟨(k - ((2 * m : ℤ) + 19)).toNat, by omega⟩, adj_vr_Vr _, ?_⟩
        rw [std_get]; dsimp [stdSymColor, stdDirColor]; omega
  | wl =>
    exact incident_triple_Icc 9 adj_wl_vl adj_wl_v' adj_wl_x (fun _ ↦ sevastianovF_adj_wl.mp)
      (degree_wl b _) (by omega) (by omega) rfl rfl rfl
  | wr =>
    exact incident_triple_Icc ((2 * m : ℤ) + 16) adj_wr_y adj_wr_v' adj_wr_vr
      (fun _ hw ↦ by rcases sevastianovF_adj_wr.mp hw with h | h | h <;> simp [h])
      (degree_wr b _) (by omega) (by omega) rfl
      (by rw [std_get]; dsimp [stdSymColor, stdDirColor]; omega)
      (by rw [std_get]; dsimp [stdSymColor, stdDirColor]; omega)
  | x =>
    exact incident_pair_Icc 11 12 adj_wl_x.symm adj_x_u (fun _ ↦ sevastianovF_adj_x.mp)
      (degree_x b _) (by omega) (by omega) (by omega) (.inl ⟨rfl, rfl⟩)
  | u =>
    refine ⟨12, (2 * m : ℤ) + 14, ?_, by rw [degree_u hbD]; omega, by omega, by omega⟩
    ext k; simp only [EdgeLabeling.mem_incidentColorSet_iff, Set.mem_Icc]
    constructor
    · rintro ⟨w, hw, rfl⟩; rw [std_get]
      rcases sevastianovF_adj_u.mp hw with rfl | ⟨i, rfl⟩ | ⟨j, rfl⟩
      · dsimp [stdSymColor, stdDirColor]; omega
      · dsimp [stdSymColor, stdDirColor]; have := i.isLt; omega
      · dsimp [stdSymColor, stdDirColor]; have := j.isLt; omega
    · rintro ⟨hlo, hhi⟩
      by_cases hk12 : k = 12
      · subst hk12; exact ⟨.x, adj_x_u.symm, rfl⟩
      · by_cases hkb : k ≤ 12 + (b : ℤ)
        · refine ⟨.Ud ⟨(k - 13).toNat, by omega⟩, adj_u_Ud _, ?_⟩
          rw [std_get]; dsimp [stdSymColor, stdDirColor]; omega
        · refine ⟨.Ur ⟨((2 * m : ℤ) + 14 - k).toNat, by omega⟩, adj_u_Ur _, ?_⟩
          rw [std_get]; dsimp [stdSymColor, stdDirColor]; omega
  | ur =>
    refine ⟨14 + (b : ℤ), (2 * m : ℤ) + 15, ?_, by rw [degree_ur]; omega, by omega, by omega⟩
    ext k; simp only [EdgeLabeling.mem_incidentColorSet_iff, Set.mem_Icc]
    constructor
    · rintro ⟨w, hw, rfl⟩; rw [std_get]
      obtain ⟨i, rfl⟩ := sevastianovF_adj_ur.mp hw
      dsimp [stdSymColor, stdDirColor]; have := i.isLt; omega
    · rintro ⟨hlo, hhi⟩
      refine ⟨.Ur ⟨((2 * m : ℤ) + 15 - k).toNat, by omega⟩, adj_ur_Ur _, ?_⟩
      rw [std_get]; dsimp [stdSymColor, stdDirColor]; omega
  | V0 i =>
    have hi := i.isLt
    let a := 8 + (i.val : ℤ)
    let c := v0ColorV' (2 * m) i
    exact incident_pair_Icc (min a c) (max a c) (adj_v_V0 i).symm (adj_v'_V0 i).symm
      (fun _ ↦ (sevastianovF_adj_V0 i).mp) (degree_V0 b _ i)
      (by dsimp [a, c, v0ColorV']; split_ifs <;> omega)
      (by dsimp [a, c, v0ColorV']; split_ifs <;> omega)
      (by dsimp [a, c, v0ColorV']; split_ifs <;> omega)
      (by
        rw [std_get, std_get]
        dsimp [stdSymColor, stdDirColor, a, c, v0ColorV']
        split_ifs
        · exact .inr ⟨by omega, by omega⟩
        · exact .inl ⟨by omega, by omega⟩
        · exact .inr ⟨by omega, by omega⟩
        · exact .inl ⟨by omega, by omega⟩)
  | Vl i =>
    have hi := i.isLt
    exact incident_pair_Icc (1 + (i.val : ℤ)) (2 + (i.val : ℤ)) (adj_v_Vl i).symm (adj_vl_Vl i).symm
      (fun _ ↦ (sevastianovF_adj_Vl i).mp) (degree_Vl b _ i) (by omega) (by omega) (by omega)
      (.inl ⟨rfl, rfl⟩)
  | Vr i =>
    have hi := i.isLt
    exact incident_pair_Icc ((2 * m : ℤ) + 19 + (i.val : ℤ)) ((2 * m : ℤ) + 20 + (i.val : ℤ))
      (adj_v_Vr i).symm (adj_vr_Vr i).symm
      (fun _ ↦ (sevastianovF_adj_Vr i).mp) (degree_Vr b _ i) (by omega) (by omega) (by omega)
      (.inr ⟨rfl, rfl⟩)
  | Ur i =>
    have hi := i.isLt
    by_cases hi0 : i.val = 0
    · rw [show (SevastianovVertex.Ur i : SevastianovVertex b (2 * m)) = sevastianovY b (2 * m) from
        congrArg SevastianovVertex.Ur (Fin.ext hi0)]
      exact incident_triple_Icc ((2 * m : ℤ) + 14) adj_u_y.symm adj_ur_y.symm adj_wr_y.symm
        (fun _ hw ↦ by rw [sevastianovY_def, sevastianovF_adj_Ur] at hw; simpa using hw)
        (degree_sevastianovY b _) (by omega) (by omega)
        (by rw [std_get, sevastianovY_def]; dsimp [stdSymColor, stdDirColor]; omega)
        (by rw [std_get, sevastianovY_def]; dsimp [stdSymColor, stdDirColor]; omega)
        (by rw [std_get, sevastianovY_def]; dsimp [stdSymColor, stdDirColor]; omega)
    · exact incident_pair_Icc ((2 * m : ℤ) + 14 - (i.val : ℤ)) ((2 * m : ℤ) + 15 - (i.val : ℤ))
        (adj_u_Ur i).symm (adj_ur_Ur i).symm
        (fun _ hw ↦ by simpa [hi0] using (sevastianovF_adj_Ur i).mp hw)
        (degree_Ur_of_ne hi0) (by omega) (by omega) (by omega) (.inl ⟨rfl, rfl⟩)
  | Ud j =>
    have hj := j.isLt
    refine ⟨13 + (j.val : ℤ), 13 + (j.val : ℤ), ?_, by rw [degree_Ud]; omega, by omega, by omega⟩
    ext k; simp only [EdgeLabeling.mem_incidentColorSet_iff, Set.mem_Icc]
    constructor
    · rintro ⟨w, hw, rfl⟩
      obtain rfl := (sevastianovF_adj_Ud j).mp hw
      rw [std_get]; dsimp [stdSymColor, stdDirColor]; omega
    · rintro ⟨hlo, hhi⟩
      have hk : k = 13 + (j.val : ℤ) := by omega
      subst hk; exact ⟨.u, (adj_u_Ud j).symm, rfl⟩

/-- `sevastianovStdColoring` is a valid `ℤ`-interval edge coloring of `sevastianovF b D`. -/
theorem isIntIntervalEdgeColoring_sevastianovStdColoring {b D : ℕ} (hb : 1 ≤ b) (hbD : b ≤ D)
    (hEven : Even D) :
    IsIntIntervalEdgeColoring (sevastianovF b D) (sevastianovStdColoring hb hbD hEven) := by
  let C := sevastianovStdColoring hb hbD hEven
  refine ⟨isProperEdgeColoring_iff_forall_adj.mpr fun z w₁ w₂ h₁ h₂ hcol ↦ ?_, fun z ↦ ?_⟩
  · obtain ⟨lo, hi, hset, hdeg, _, _⟩ := incidentColorSet_std_eq hb hbD hEven z
    let f : (sevastianovF b D).neighborFinset z → Finset.Icc lo hi := fun w ↦
      ⟨C.get z w.1 ((mem_neighborFinset _ _ _).mp w.2), by
        rw [Finset.mem_Icc, ← Set.mem_Icc, ← hset]
        exact C.mem_incidentColorSet_of_adj ((mem_neighborFinset _ _ _).mp w.2)⟩
    have hsurj : Function.Surjective f := by
      rintro ⟨k, hk⟩
      have hk' : k ∈ C.incidentColorSet z := by rwa [hset, Set.mem_Icc, ← Finset.mem_Icc]
      obtain ⟨w, hw, hkw⟩ := EdgeLabeling.mem_incidentColorSet_iff.mp hk'
      exact ⟨⟨w, (mem_neighborFinset _ _ _).mpr hw⟩, Subtype.ext hkw⟩
    have hcard : Fintype.card ((sevastianovF b D).neighborFinset z) =
        Fintype.card (Finset.Icc lo hi) := by
      rw [Fintype.card_coe, Fintype.card_coe, card_neighborFinset_eq_degree, Int.card_Icc, hdeg]
    have hinj : Function.Injective f :=
      (Finite.injective_iff_surjective_of_equiv (Fintype.equivOfCardEq hcard)).mpr hsurj
    have hfeq : f ⟨w₁, (mem_neighborFinset _ _ _).mpr h₁⟩ =
        f ⟨w₂, (mem_neighborFinset _ _ _).mpr h₂⟩ :=
      Subtype.ext (by simpa only [f, EdgeLabeling.get_eq] using hcol)
    exact congrArg Subtype.val (hinj hfeq)
  · obtain ⟨lo, hi, hset, _, _, _⟩ := incidentColorSet_std_eq hb hbD hEven z
    rw [hset]; exact Set.ordConnected_Icc

/-- The global palette of `sevastianovStdColoring` is `Set.Icc 1 (D + 26)`. -/
theorem range_sevastianovStdColoring {b D : ℕ} (hb : 1 ≤ b) (hbD : b ≤ D) (hEven : Even D) :
    Set.range (sevastianovStdColoring hb hbD hEven) = Set.Icc 1 ((D : ℤ) + 26) := by
  let C := sevastianovStdColoring hb hbD hEven
  refine Set.Subset.antisymm ?_ ?_
  · rintro _ ⟨⟨e, he⟩, rfl⟩
    induction e using Sym2.ind with | _ a c =>
    have hadj : (sevastianovF b D).Adj a c := he
    obtain ⟨lo, hi, hset, _, hlo, hhi⟩ := incidentColorSet_std_eq hb hbD hEven a
    have hmem : C ⟨s(a, c), he⟩ ∈ Set.Icc lo hi := by
      rw [← EdgeLabeling.get_eq C a c hadj, ← hset]
      exact C.mem_incidentColorSet_of_adj hadj
    exact ⟨hlo.trans hmem.1, hmem.2.trans hhi⟩
  · intro k hk
    obtain ⟨lo, hi, hset, hdeg, hlo, hhi⟩ := incidentColorSet_std_eq hb hbD hEven .v
    rw [degree_v] at hdeg
    have hk_inc : k ∈ C.incidentColorSet .v := by
      rwa [hset, show lo = 1 by omega, show hi = (D : ℤ) + 26 by omega]
    obtain ⟨w, hw, rfl⟩ := EdgeLabeling.mem_incidentColorSet_iff.mp hk_inc
    exact ⟨⟨s(.v, w), hw⟩, rfl⟩

/-- For `1 ≤ b ≤ D` with `Even D`, `D + 26` belongs to `(sevastianovF b D).intervalColorableSet`. -/
theorem mem_intervalColorableSet_sevastianovF {b D : ℕ} (hb : 1 ≤ b) (hbD : b ≤ D)
    (hEven : Even D) :
    D + 26 ∈ (sevastianovF b D).intervalColorableSet := by
  rw [mem_intervalColorableSet_iff_exists_int (connected_sevastianovF b D)]
  refine ⟨by omega, sevastianovStdColoring hb hbD hEven,
    isIntIntervalEdgeColoring_sevastianovStdColoring hb hbD hEven, ?_⟩
  rw [range_sevastianovStdColoring hb hbD hEven, ← Finset.coe_Icc, Set.ncard_coe_finset,
    Int.card_Icc]
  omega

/-- For `1 ≤ b ≤ D` with `Even D`, `sevastianovF b D` is interval colorable. -/
theorem isIntervalColorable_sevastianovF {b D : ℕ} (hb : 1 ≤ b) (hbD : b ≤ D) (hEven : Even D) :
    (sevastianovF b D).IsIntervalColorable :=
  isIntervalColorable_iff_nonempty_intervalColorableSet.mpr
    ⟨D + 26, mem_intervalColorableSet_sevastianovF hb hbD hEven⟩

private def permVertex (b D : ℕ) (σ : Equiv.Perm (Fin b)) :
    SevastianovVertex b D → SevastianovVertex b D
  | .Ud j => .Ud (σ j)
  | z => z

private lemma adj_permVertex_iff {b D : ℕ} (σ : Equiv.Perm (Fin b))
    (a c : SevastianovVertex b D) :
    (sevastianovF b D).Adj (permVertex b D σ a) (permVertex b D σ c) ↔
      (sevastianovF b D).Adj a c := by
  cases a <;> cases c <;> simp [permVertex, sevastianovY_def]

/-- Graph automorphism of `sevastianovF b D` permuting the pendant vertices `Ud` by `σ` and fixing
all other vertices. -/
def sevastianovPermAuto (b D : ℕ) (σ : Equiv.Perm (Fin b)) :
    sevastianovF b D ≃g sevastianovF b D where
  toFun := permVertex b D σ
  invFun := permVertex b D σ.symm
  left_inv z := by cases z <;> simp [permVertex]
  right_inv z := by cases z <;> simp [permVertex]
  map_rel_iff' := adj_permVertex_iff σ _ _

/-- Action of `sevastianovPermAuto` on pendant vertices `Ud j`. -/
@[simp] theorem sevastianovPermAuto_apply_Ud (b D : ℕ) (σ : Equiv.Perm (Fin b)) (j : Fin b) :
    sevastianovPermAuto b D σ (.Ud j) = .Ud (σ j) := by rfl

/-- Action of `sevastianovPermAuto` on the hub vertex `u`. -/
@[simp] theorem sevastianovPermAuto_apply_u (b D : ℕ) (σ : Equiv.Perm (Fin b)) :
    sevastianovPermAuto b D σ .u = .u := by rfl

/-- Pulling back an edge labeling along a graph isomorphism preserves its global color range. -/
theorem range_pullback_iso_eq {V V' α : Type*} {G : SimpleGraph V} {G' : SimpleGraph V'}
    (C : G.EdgeLabeling α) (e : G' ≃g G) :
    Set.range (C.pullback e.toHom) = Set.range C := by
  ext c
  constructor
  · rintro ⟨s, rfl⟩; exact ⟨e.toHom.mapEdgeSet s, rfl⟩
  · rintro ⟨⟨s, hs⟩, rfl⟩
    induction s using Sym2.ind with | _ p q =>
    have hadj : G'.Adj (e.symm p) (e.symm q) := by rw [← e.map_adj_iff]; simpa using hs
    refine ⟨⟨s(e.symm p, e.symm q), hadj⟩, ?_⟩
    rw [EdgeLabeling.pullback_apply]; congr 1; ext1
    change Sym2.map e.toHom s(e.symm p, e.symm q) = s(p, q); simp

/-- Type-1 coloring constructor with arbitrary pendant permutation: for `1 ≤ b ≤ D`, `Even D`, and
any `σ : Equiv.Perm (Fin b)`, there exists a `ℤ`-interval coloring of `sevastianovF b D` with
palette `Set.Icc 1 (D + 26)` assigning `13 + (σ j).val` to `pendantEdge b D j`. -/
theorem exists_type1_coloring_sevastianovF {b D : ℕ} (hb : 1 ≤ b) (hbD : b ≤ D) (hEven : Even D)
    (σ : Equiv.Perm (Fin b)) :
    ∃ C : (sevastianovF b D).EdgeLabeling ℤ,
      IsIntIntervalEdgeColoring (sevastianovF b D) C ∧
      Set.range C = Set.Icc 1 ((D : ℤ) + 26) ∧
      ∀ j : Fin b, C (pendantEdge b D j) = 13 + ((σ j).val : ℤ) := by
  let e := sevastianovPermAuto b D σ
  refine ⟨(sevastianovStdColoring hb hbD hEven).pullback e.toHom,
    (isIntIntervalEdgeColoring_sevastianovStdColoring hb hbD hEven).pullback_iso e,
    by rw [range_pullback_iso_eq, range_sevastianovStdColoring hb hbD hEven], fun j ↦ ?_⟩
  have hmap : e.toHom.mapEdgeSet (pendantEdge b D j) = pendantEdge b D (σ j) := by
    ext1; simp [e]
  rw [EdgeLabeling.pullback_apply, hmap, pendant_apply_sevastianovStdColoring]

/-- Single-pendant Type-1 coloring constructor: for `1 ≤ D`, `Even D`, and any `q : ℤ`, there
exists a `ℤ`-interval coloring of `sevastianovF 1 D` with palette `[q - 12, q + D + 13]` assigning
color `q` to the unique pendant edge. -/
theorem exists_single_pendant_type1_coloring {D : ℕ} (hD : 1 ≤ D) (hEven : Even D) (q : ℤ) :
    ∃ C : (sevastianovF 1 D).EdgeLabeling ℤ,
      IsIntIntervalEdgeColoring (sevastianovF 1 D) C ∧
      Set.range C = Set.Icc (q - 12) (q + (D : ℤ) + 13) ∧
      C (pendantEdge 1 D ⟨0, Nat.one_pos⟩) = q := by
  refine ⟨(sevastianovStdColoring le_rfl hD hEven).compRight (· + (q - 13)),
    (isIntIntervalEdgeColoring_sevastianovStdColoring le_rfl hD hEven).compRight_add (q - 13),
    ?_, ?_⟩
  · ext k; simp only [Set.mem_Icc]
    constructor
    · rintro ⟨e, rfl⟩
      rw [EdgeLabeling.compRight_apply]
      have he : sevastianovStdColoring le_rfl hD hEven e ∈ Set.Icc 1 ((D : ℤ) + 26) :=
        range_sevastianovStdColoring le_rfl hD hEven ▸ Set.mem_range_self e
      rw [Set.mem_Icc] at he; omega
    · rintro ⟨hlo, hhi⟩
      have hmem : k - (q - 13) ∈ Set.range (sevastianovStdColoring le_rfl hD hEven) := by
        rw [range_sevastianovStdColoring le_rfl hD hEven, Set.mem_Icc]; omega
      obtain ⟨e, he⟩ := hmem
      refine ⟨e, ?_⟩
      rw [EdgeLabeling.compRight_apply, he]; omega
  · rw [EdgeLabeling.compRight_apply, pendant_apply_sevastianovStdColoring]; omega

/-- Single-pendant Type-2 coloring constructor: for `1 ≤ D`, `Even D`, and any `q : ℤ`, there
exists a `ℤ`-interval coloring of `sevastianovF 1 D` with palette `[q - D - 13, q + 12]` assigning
color `q` to the unique pendant edge. -/
theorem exists_single_pendant_type2_coloring {D : ℕ} (hD : 1 ≤ D) (hEven : Even D) (q : ℤ) :
    ∃ C : (sevastianovF 1 D).EdgeLabeling ℤ,
      IsIntIntervalEdgeColoring (sevastianovF 1 D) C ∧
      Set.range C = Set.Icc (q - (D : ℤ) - 13) (q + 12) ∧
      C (pendantEdge 1 D ⟨0, Nat.one_pos⟩) = q := by
  refine ⟨(sevastianovStdColoring le_rfl hD hEven).compRight (fun c ↦ (q + 13) - c),
    (isIntIntervalEdgeColoring_sevastianovStdColoring le_rfl hD hEven).compRight_sub_left (q + 13),
    ?_, ?_⟩
  · ext k; simp only [Set.mem_Icc]
    constructor
    · rintro ⟨e, rfl⟩
      rw [EdgeLabeling.compRight_apply]
      have he : sevastianovStdColoring le_rfl hD hEven e ∈ Set.Icc 1 ((D : ℤ) + 26) :=
        range_sevastianovStdColoring le_rfl hD hEven ▸ Set.mem_range_self e
      rw [Set.mem_Icc] at he; omega
    · rintro ⟨hlo, hhi⟩
      have hmem : (q + 13) - k ∈ Set.range (sevastianovStdColoring le_rfl hD hEven) := by
        rw [range_sevastianovStdColoring le_rfl hD hEven, Set.mem_Icc]; omega
      obtain ⟨e, he⟩ := hmem
      refine ⟨e, ?_⟩
      rw [EdgeLabeling.compRight_apply, he]; omega
  · rw [EdgeLabeling.compRight_apply, pendant_apply_sevastianovStdColoring]; omega

end ExplicitColoring

end Papers.arxiv_2205_05947
