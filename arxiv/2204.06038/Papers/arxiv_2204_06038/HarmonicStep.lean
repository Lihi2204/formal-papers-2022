module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Rory McClenagan, "Perfectly packing a cube
   by cubes of nearly harmonic sidelength", arXiv:2204.06038, https://arxiv.org/abs/2204.06038v1,
   DOI: https://doi.org/10.4153/s0008439523000140. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2204_06038.AlgorithmPlacement
public import Papers.arxiv_2204_06038.BrickPackingTheorem
public import Papers.arxiv_2204_06038.PreliminaryLemmas

import Mathlib.Data.Finset.Sort

/-!
# Corollary `\label{r-pack_cor}`: Harmonic Cube Packing Step

This module proves Corollary `\label{r-pack_cor}` of Rory McClenagan's paper *Perfectly packing a
cube by cubes of nearly harmonic sidelength* (`arXiv:2204.06038`) under standard Lean axioms
(`propext`, `Classical.choice`, `Quot.sound`).

## Main declarations

* `exists_uniformCell_cube_packing`: uniform-cell efficient cube packing for any tuple
  `M : Fin d → ℕ` (`1 ≤ M_0 ≤ ⋯ ≤ M_{d-1}`) with explicit `M`-independent error term `2^d * ε^δ`,
  obtained from the box-grid construction used in `BrickPackingTheorem.lean`.
* `exists_efficient_harmonic_cube_step` (Corollary `\label{r-pack_cor}`): given `1 < d`,
  `1 / d < t < 1 / (d - 1)`, `0 < δ < 1` with `(d - 1) * t + δ * t < 1`, and `0 ≤ K_S`, any
  sufficiently large scale `M` admits `N₀` and `η₀ > 0` such that any brick `S` of width in
  `[M * n₀ ^ (-t), (M + K_S) * n₀ ^ (-t)]` (`n₀ ≥ N₀`) and eccentricity `≤ η₀ * n₀` can be
  packed by `n₀' - n₀` cubes of sidelength `(n₀ + k) ^ (-t)` with
  `(1 / 2) * S.ecc * M ^ d ≤ n₀' - n₀ ≤ 2 * S.ecc * M ^ d` and remainder `δ`-weighted surface
  area at most `C_cor * (1 / M) * ∑ k < n₀' - n₀, (n₀ + k) ^ (-((d - 1) * t + δ * t))`.

## Source correspondence

* `main.tex` Section 3: Corollary
  `\label{r-pack_cor}` (lines 187–200).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2204_06038

open MeasureTheory Set Filter Topology

section UniformCellPacking

private def cutCell {d : ℕ} (n : Fin d → ℕ) (cut : ∀ _k : Fin d, ℕ → ℝ)
    (hcut : ∀ k (r : ℕ), r < n k → cut k r < cut k (r + 1)) (g : ∀ k : Fin d, Fin (n k)) :
    Brick d :=
  ⟨fun k ↦ cut k (g k).1, fun k ↦ cut k ((g k).1 + 1), fun k ↦ hcut k (g k).1 (g k).2⟩

private theorem cut_le_of_le {n : ℕ} {f : ℕ → ℝ} (hf : ∀ r : ℕ, r < n → f r < f (r + 1))
    {a b : ℕ} (hab : a ≤ b) (hb : b ≤ n) : f a ≤ f b := by
  induction hab with
  | refl => exact le_rfl
  | @step m _ ih => exact (ih (by omega)).trans (hf m (by omega)).le

private theorem exists_twoCut_subBrick {d : ℕ} (R : Brick d) (mid : Fin d → ℝ)
    (hlo : ∀ k, R.lower k < mid k) (hhi : ∀ k, mid k ≤ R.upper k) :
    ∃ (m : ℕ) (B : Fin m → Brick d),
      m ≤ 2 ^ d ∧
      IsBrickRemainderPartition R.toSet (fun _ : Unit ↦ ⟨R.lower, mid, hlo⟩) B ∧
      ∀ j : Fin m,
        (∃ k₀ : Fin d, (B j).sideLen k₀ = R.upper k₀ - mid k₀) ∧
        (∀ k : Fin d, (B j).sideLen k ≤ R.sideLen k) := by
  classical
  let R₀ : Brick d := ⟨R.lower, mid, hlo⟩
  let n : Fin d → ℕ := fun k ↦ if mid k < R.upper k then 2 else 1
  have hn1 (k : Fin d) : 1 ≤ n k := by dsimp [n]; split_ifs <;> omega
  have hn2 (k : Fin d) : n k ≤ 2 := by dsimp [n]; split_ifs <;> omega
  let cut : ∀ _k : Fin d, ℕ → ℝ := fun k r ↦
    if r = 0 then R.lower k else if r = 1 then mid k else R.upper k + ((r - 2 : ℕ) : ℝ)
  have hcut0 (k : Fin d) : cut k 0 = R.lower k := by simp [cut]
  have hcutn (k : Fin d) : cut k (n k) = R.upper k := by
    by_cases hlt : mid k < R.upper k
    · simp [n, cut, hlt]
    · simp [n, cut, le_antisymm (hhi k) (le_of_not_gt hlt)]
  have hcut_strict (k : Fin d) (r : ℕ) (hr : r < n k) : cut k r < cut k (r + 1) := by
    by_cases hlt : mid k < R.upper k
    · have hr' : r < 2 := by simpa [n, hlt] using hr
      interval_cases r <;> simp [cut, hlo k, hlt]
    · have hr' : r < 1 := by simpa [n, hlt] using hr
      interval_cases r
      simpa [cut, le_antisymm (hhi k) (le_of_not_gt hlt)] using R.lower_lt_upper k
  let GridIdx := ∀ k : Fin d, Fin (n k)
  let g₀ : GridIdx := fun k ↦ ⟨0, hn1 k⟩
  have hg₀_eq : cutCell n cut hcut_strict g₀ = R₀ := by ext k <;> simp [cutCell, g₀, cut, R₀]
  let RemIdx := {g : GridIdx // g ≠ g₀}
  let m := Fintype.card RemIdx
  let e : Fin m ≃ RemIdx := (Fintype.equivFin RemIdx).symm
  let B : Fin m → Brick d := fun j ↦ cutCell n cut hcut_strict (e j).1
  have hdisj : Pairwise fun g₁ g₂ : GridIdx ↦
      Disjoint (interior (cutCell n cut hcut_strict g₁).toSet)
        (interior (cutCell n cut hcut_strict g₂).toSet) := by
    intro g₁ g₂ hne
    rw [Brick.disjoint_interior_iff_exists_coord_sep]
    obtain ⟨k, hk⟩ := Function.ne_iff.mp hne
    refine ⟨k, ?_⟩
    rcases Nat.lt_trichotomy (g₁ k).1 (g₂ k).1 with hlt | heq | hgt
    · exact Or.inl (cut_le_of_le (hcut_strict k) (Nat.succ_le_of_lt hlt) (g₂ k).2.le)
    · exact absurd (Fin.ext heq) hk
    · exact Or.inr (cut_le_of_le (hcut_strict k) (Nat.succ_le_of_lt hgt) (g₁ k).2.le)
  have hsub (g : GridIdx) : (cutCell n cut hcut_strict g).toSet ⊆ R.toSet := by
    intro x hx k
    exact ⟨(hcut0 k) ▸ (cut_le_of_le (hcut_strict k) (Nat.zero_le _) (g k).2.le).trans (hx k).1,
      (hcutn k) ▸ (hx k).2.trans (cut_le_of_le (hcut_strict k) (Nat.succ_le_of_lt (g k).2) le_rfl)⟩
  have hcov : R.toSet = ⋃ g : GridIdx, (cutCell n cut hcut_strict g).toSet := by
    refine le_antisymm (fun x hx ↦ ?_) (Set.iUnion_subset hsub)
    have hex_k (k : Fin d) : ∃ r : Fin (n k), cut k r.1 ≤ x k ∧ x k ≤ cut k (r.1 + 1) := by
      by_cases hlt : mid k < R.upper k
      · by_cases hxm : x k ≤ mid k
        · exact ⟨⟨0, by dsimp [n]; simp [hlt]⟩, (hx k).1, by simp [cut, hxm]⟩
        · exact ⟨⟨1, by dsimp [n]; simp [hlt]⟩, by simp [cut, le_of_not_ge hxm],
            by simp [cut, (hx k).2]⟩
      · exact ⟨⟨0, by dsimp [n]; simp [hlt]⟩, (hx k).1,
          by simp [cut, le_antisymm (hhi k) (le_of_not_gt hlt), (hx k).2]⟩
    choose g hg using hex_k
    exact Set.mem_iUnion.mpr ⟨g, fun k ↦ hg k⟩
  have hm_le : m ≤ 2 ^ d := by
    calc
      m ≤ Fintype.card GridIdx := Fintype.card_subtype_le _
      _ = ∏ k : Fin d, n k := by simp [GridIdx, Fintype.card_pi]
      _ ≤ ∏ _ : Fin d, 2 := Finset.prod_le_prod fun k _ ↦ hn2 k
      _ = 2 ^ d := by simp
  refine ⟨m, B, hm_le, ?_, ?_⟩
  · change IsBrickRemainderPartition R.toSet (fun _ : Unit ↦ R₀) B
    refine ⟨⟨?_, ?_⟩, ?_⟩
    · rintro (u₁ | j₁) (u₂ | j₂) hne
      · exact absurd (Subsingleton.elim u₁ u₂ ▸ rfl) hne
      · simp only [Sum.elim_inl, Sum.elim_inr]; rw [← hg₀_eq]; exact hdisj (e j₂).2.symm
      · simp only [Sum.elim_inr, Sum.elim_inl]; rw [← hg₀_eq]; exact hdisj (e j₁).2
      · exact hdisj (fun h ↦ hne (congrArg Sum.inr (e.injective (Subtype.ext h))))
    · rintro (u | j)
      · rw [← hg₀_eq]; exact hsub g₀
      · exact hsub (e j).1
    · refine le_antisymm ?_
        (Set.union_subset (Set.iUnion_subset fun _ ↦ hg₀_eq ▸ hsub g₀)
          (Set.iUnion_subset fun j ↦ hsub (e j).1))
      rw [hcov]
      refine Set.iUnion_subset fun g ↦ ?_
      by_cases hg : g = g₀
      · subst hg; rw [hg₀_eq]
        exact Set.subset_union_of_subset_left (Set.subset_iUnion (fun _ : Unit ↦ R₀.toSet) ()) _
      · have heq : (cutCell n cut hcut_strict g).toSet = (B (e.symm ⟨g, hg⟩)).toSet := by simp [B]
        rw [heq]
        exact Set.subset_union_of_subset_right
          (Set.subset_iUnion (fun j ↦ (B j).toSet) (e.symm ⟨g, hg⟩)) _
  · intro j
    let g := (e j).1
    have hex_k₀ : ∃ k₀ : Fin d, (g k₀).1 = 1 := by
      by_contra hnot; push Not at hnot
      apply (e j).2; funext k; ext
      have hlt2 : (g k).1 < 2 := (g k).2.trans_le (hn2 k)
      have hne1 : (g k).1 ≠ 1 := hnot k
      change (g k).1 = (g₀ k).1
      have h0 : (g₀ k).1 = 0 := rfl
      omega
    refine ⟨?_, fun k ↦ ?_⟩
    · obtain ⟨k₀, hk₀⟩ := hex_k₀
      have hlt2 : 1 < n k₀ := hk₀ ▸ (g k₀).2
      have hmid_lt : mid k₀ < R.upper k₀ := by
        dsimp [n] at hlt2; split_ifs at hlt2 with h <;> first | exact h | omega
      refine ⟨k₀, ?_⟩
      have hk₀_fin : (e j).1 k₀ = ⟨1, by omega⟩ := Fin.ext hk₀
      simp [B, cutCell, Brick.sideLen_def, hk₀_fin, cut]
    · have hlo_mem : WithLp.toLp 2 (B j).lower ∈ (cutCell n cut hcut_strict g).toSet :=
        fun l ↦ ⟨le_rfl, (B j).lower_le_upper l⟩
      have hhi_mem : WithLp.toLp 2 (B j).upper ∈ (cutCell n cut hcut_strict g).toSet :=
        fun l ↦ ⟨(B j).lower_le_upper l, le_rfl⟩
      have hlo_m := hsub g hlo_mem
      have hhi_m := hsub g hhi_mem
      simp only [Brick.sideLen_def]; linarith [(hlo_m k).1, (hhi_m k).2]

private theorem isBrickRemainderPartition_reindex {d : ℕ} {ι ι' κ κ' : Type*}
    {Ω : Set (EuclideanSpace ℝ (Fin d))} {P : ι → Brick d} {B : κ → Brick d}
    (h : IsBrickRemainderPartition Ω P B) (eP : ι' ≃ ι) (eB : κ' ≃ κ) :
    IsBrickRemainderPartition Ω (P ∘ eP) (B ∘ eB) := by
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · rintro (i₁ | j₁) (i₂ | j₂) hne
    · exact h.1.1 (fun eq ↦ hne (congrArg Sum.inl (eP.injective (Sum.inl.inj eq))))
    · exact h.1.1 (show (Sum.inl (eP i₁) : ι ⊕ κ) ≠ Sum.inr (eB j₂) by simp)
    · exact h.1.1 (show (Sum.inr (eB j₁) : ι ⊕ κ) ≠ Sum.inl (eP i₂) by simp)
    · exact h.1.1 (fun eq ↦ hne (congrArg Sum.inr (eB.injective (Sum.inr.inj eq))))
  · rintro (i | j)
    · exact h.1.2 (Sum.inl (eP i))
    · exact h.1.2 (Sum.inr (eB j))
  · rw [h.2]; congr 1
    · ext x; simp only [Set.mem_iUnion, Function.comp_apply]
      exact ⟨fun ⟨i, hi⟩ ↦ ⟨eP.symm i, by simpa using hi⟩, fun ⟨i', hi'⟩ ↦ ⟨eP i', hi'⟩⟩
    · ext x; simp only [Set.mem_iUnion, Function.comp_apply]
      exact ⟨fun ⟨j, hj⟩ ↦ ⟨eB.symm j, by simpa using hj⟩, fun ⟨j', hj'⟩ ↦ ⟨eB j', hj'⟩⟩

private theorem isBrickRemainderPartition_sigma {d : ℕ} {I : Type*} {m : I → ℕ}
    {S : Brick d} {G P : I → Brick d} {R : ∀ i : I, Fin (m i) → Brick d}
    (hG_pack : IsBrickPackingIn G S.toSet) (hG_cov : S.toSet = ⋃ i, (G i).toSet)
    (hcell : ∀ i : I, IsBrickRemainderPartition (G i).toSet (fun _ : Unit ↦ P i) (R i)) :
    IsBrickRemainderPartition S.toSet P (fun p : Σ i : I, Fin (m i) ↦ R p.1 p.2) := by
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · rintro (i₁ | ⟨i₁, j₁⟩) (i₂ | ⟨i₂, j₂⟩) hne
    · exact (hG_pack.1 (fun h ↦ hne (congrArg Sum.inl h))).mono
        (interior_mono ((hcell i₁).1.2 (Sum.inl ()))) (interior_mono ((hcell i₂).1.2 (Sum.inl ())))
    · by_cases hi : i₁ = i₂
      · subst hi; exact (hcell i₁).1.1 (show (Sum.inl () : Unit ⊕ Fin (m i₁)) ≠ Sum.inr j₂ by simp)
      · exact (hG_pack.1 hi).mono (interior_mono ((hcell i₁).1.2 (Sum.inl ())))
          (interior_mono ((hcell i₂).1.2 (Sum.inr j₂)))
    · by_cases hi : i₁ = i₂
      · subst hi; exact (hcell i₁).1.1 (show (Sum.inr j₁ : Unit ⊕ Fin (m i₁)) ≠ Sum.inl () by simp)
      · exact (hG_pack.1 hi).mono (interior_mono ((hcell i₁).1.2 (Sum.inr j₁)))
          (interior_mono ((hcell i₂).1.2 (Sum.inl ())))
    · by_cases hi : i₁ = i₂
      · subst hi; have hj : j₁ ≠ j₂ := fun h ↦ hne (by subst h; rfl)
        exact (hcell i₁).1.1 (show (Sum.inr j₁ : Unit ⊕ Fin (m i₁)) ≠ Sum.inr j₂ by simp [hj])
      · exact (hG_pack.1 hi).mono (interior_mono ((hcell i₁).1.2 (Sum.inr j₁)))
          (interior_mono ((hcell i₂).1.2 (Sum.inr j₂)))
  · rintro (i | ⟨i, j⟩)
    · exact ((hcell i).1.2 (Sum.inl ())).trans (hG_pack.subset i)
    · exact ((hcell i).1.2 (Sum.inr j)).trans (hG_pack.subset i)
  · rw [hG_cov]; ext x; simp only [Set.mem_iUnion, Set.mem_union, Sigma.exists]
    refine ⟨fun ⟨i, hxi⟩ ↦ ?_, ?_⟩
    · have hmem := (hcell i).2 ▸ hxi
      simp only [Set.mem_union, Set.mem_iUnion, Unique.exists_iff] at hmem
      rcases hmem with hP | ⟨j, hR⟩
      · exact Or.inl ⟨i, hP⟩
      · exact Or.inr ⟨i, j, hR⟩
    · rintro (⟨i, hP⟩ | ⟨i, j, hR⟩)
      · exact ⟨i, (hcell i).1.2 (Sum.inl ()) hP⟩
      · exact ⟨i, (hcell i).1.2 (Sum.inr j) hR⟩

/-- Uniform-cell efficient packing of `∏ k, M k` cubes (`1 ≤ M_0 ≤ ⋯ ≤ M_{d-1}`) with size
discrepancy `≤ ε` into a brick `S` with `M_k w ≤ S.sideLen k ≤ (M_k + K_S) w`, yielding a
remainder surface bound whose error coefficient `(2 ^ d) * ε ^ δ` is uniform in `M`. -/
theorem exists_uniformCell_cube_packing {d : ℕ} (hd : 1 < d) {δ : ℝ} (hδ0 : 0 < δ)
    (hδ1 : δ < 1) {K_S : ℝ} (hKS : 1 ≤ K_S) (M : Fin d → ℕ)
    (hM_pos : 1 ≤ M ⟨0, by omega⟩) (hM_mono : Monotone M)
    (C : Fin (∏ k : Fin d, M k) → Brick d) (hcube : ∀ n, (C n).IsCube)
    {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε ≤ 1)
    (hsd : have : Nonempty (Fin (∏ k : Fin d, M k)) :=
      ⟨⟨0, Finset.prod_pos fun k _ ↦
        lt_of_lt_of_le Nat.zero_lt_one
          (hM_pos.trans (hM_mono (Fin.mk_le_mk.mpr (Nat.zero_le _))))⟩⟩;
      brickSizeDiscrepancy C ≤ ε)
    (S : Brick d)
    (hS : have : Nonempty (Fin (∏ k : Fin d, M k)) :=
      ⟨⟨0, Finset.prod_pos fun k _ ↦
        lt_of_lt_of_le Nat.zero_lt_one
          (hM_pos.trans (hM_mono (Fin.mk_le_mk.mpr (Nat.zero_le _))))⟩⟩;
      ∀ k : Fin d, (M k : ℝ) * brickMaxWidth C ≤ S.sideLen k ∧
        S.sideLen k ≤ ((M k : ℝ) + K_S) * brickMaxWidth C) :
    have : Nonempty (Fin (∏ k : Fin d, M k)) :=
      ⟨⟨0, Finset.prod_pos fun k _ ↦
        lt_of_lt_of_le Nat.zero_lt_one
          (hM_pos.trans (hM_mono (Fin.mk_le_mk.mpr (Nat.zero_le _))))⟩⟩
    ∃ (P : Fin (∏ k : Fin d, M k) → Brick d) (m : ℕ) (B : Fin m → Brick d),
      IsConfigurationOf C P ∧
      IsBrickRemainderPartition S.toSet P B ∧
      brickFamilyWeightedSurf δ B ≤
        (((2 ^ d : ℕ) : ℝ) * (K_S ^ δ * (1 + K_S) ^ (d - 1))) *
          (((∏ k : Fin d, M k : ℕ) : ℝ) / ((M ⟨0, by omega⟩ : ℕ) : ℝ)) *
          (brickMaxWidth C) ^ ((d : ℝ) - 1 + δ) +
        ((2 ^ d : ℕ) : ℝ) * ((∏ k : Fin d, M k : ℕ) : ℝ) * (ε ^ δ) *
          (brickMaxWidth C) ^ ((d : ℝ) - 1 + δ) := by
  classical
  have hd0 : 0 < d := by omega
  have hd1 : 1 ≤ d := by omega
  have hM (k : Fin d) : 1 ≤ M k := hM_pos.trans (hM_mono (Fin.mk_le_mk.mpr (Nat.zero_le _)))
  let M_star : ℕ := ∏ k : Fin d, M k
  have _ : Nonempty (Fin M_star) := ⟨⟨0, MProd_pos hM⟩⟩
  generalize hw_eq : brickMaxWidth C = w
  have hw_pos : 0 < w := hw_eq ▸ brickMaxWidth_pos C hd0
  have hsd' : brickSizeDiscrepancy C ≤ ε := hsd
  have hS' (k : Fin d) : (M k : ℝ) * w ≤ S.sideLen k ∧ S.sideLen k ≤ ((M k : ℝ) + K_S) * w := by
    simpa only [hw_eq] using hS k
  have hCn_bounds (n : Fin M_star) : w - ε * w ≤ (C n).width ∧ (C n).width ≤ w := by
    refine ⟨?_, hw_eq ▸ width_le_brickMaxWidth C n⟩
    have hwmin_pos : 0 < brickMinWidth C := brickMinWidth_pos C hd0
    have hdiv : w / brickMinWidth C ≤ 1 + ε := by
      have h := hsd'; rw [brickSizeDiscrepancy_def, hw_eq] at h; linarith
    have hw_le : w ≤ (1 + ε) * brickMinWidth C := (div_le_iff₀ hwmin_pos).mp hdiv
    have h1ε_pos : 0 < 1 + ε := by linarith
    have hw_div_le : w / (1 + ε) ≤ brickMinWidth C := (div_le_iff₀ h1ε_pos).mpr (by linarith)
    have hsub_le : w - ε * w ≤ w / (1 + ε) := by
      refine (le_div_iff₀ h1ε_pos).mpr ?_
      have hε2w : 0 ≤ ε * (ε * w) := mul_nonneg hε0.le (mul_nonneg hε0.le hw_pos.le)
      linarith [show (w - ε * w) * (1 + ε) = w - ε * (ε * w) by ring]
    exact hsub_le.trans (hw_div_le.trans (brickMinWidth_le_width C n))
  let mid₁ : Fin d → ℝ := fun k ↦ S.lower k + (M k : ℝ) * w
  have hlo₁ (k : Fin d) : S.lower k < mid₁ k :=
    lt_add_of_pos_right _ (mul_pos (Nat.cast_pos.mpr (hM k)) hw_pos)
  have hhi₁ (k : Fin d) : mid₁ k ≤ S.upper k := by
    have := (hS' k).1; simp only [Brick.sideLen_def] at this; dsimp [mid₁]; linarith
  obtain ⟨m₁, B₁, hm₁_le, hpart₁, hB₁_props⟩ := exists_twoCut_subBrick S mid₁ hlo₁ hhi₁
  let S_box : Brick d := ⟨S.lower, mid₁, hlo₁⟩
  let CellIdx := ∀ k : Fin d, Fin (M k)
  let G : CellIdx → Brick d := fun i ↦
    ⟨fun k ↦ S.lower k + (i k : ℝ) * w,
     fun k ↦ S.lower k + ((i k : ℕ) + 1 : ℝ) * w, fun k ↦ by linarith⟩
  have hG_pack : IsBrickPackingIn G S_box.toSet := by
    refine ⟨?_, fun i x hx k ↦ ?_⟩
    · intro i j hij
      rw [Brick.disjoint_interior_iff_exists_coord_sep]
      obtain ⟨k, hk⟩ := Function.ne_iff.mp hij
      refine ⟨k, ?_⟩
      rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hk) with hlt | hgt
      · left; have : ((i k : ℕ) + 1 : ℝ) ≤ (j k : ℝ) := by exact_mod_cast Nat.succ_le_of_lt hlt
        dsimp [G]; nlinarith
      · right; have : ((j k : ℕ) + 1 : ℝ) ≤ (i k : ℝ) := by exact_mod_cast Nat.succ_le_of_lt hgt
        dsimp [G]; nlinarith
    · refine ⟨?_, ?_⟩
      · dsimp [S_box, G] at hx ⊢
        have : (0 : ℝ) ≤ (i k : ℝ) := Nat.cast_nonneg _; nlinarith [(hx k).1]
      · dsimp [S_box, mid₁, G] at hx ⊢
        have : ((i k : ℕ) + 1 : ℝ) ≤ (M k : ℝ) := by exact_mod_cast Nat.succ_le_of_lt (i k).2
        nlinarith [(hx k).2]
  have hG_cov : S_box.toSet = ⋃ i : CellIdx, (G i).toSet := by
    refine le_antisymm (fun x hx ↦ ?_) (Set.iUnion_subset hG_pack.2)
    have hex_k (k : Fin d) : ∃ r : Fin (M k), S.lower k + (r : ℝ) * w ≤ x k ∧
        x k ≤ S.lower k + ((r : ℕ) + 1 : ℝ) * w := by
      have hxk_lo : 0 ≤ (x k - S.lower k) / w := div_nonneg (sub_nonneg.mpr (hx k).1) hw_pos.le
      have hxk_hi : (x k - S.lower k) / w ≤ (M k : ℝ) := by
        rw [div_le_iff₀ hw_pos]; dsimp [S_box, mid₁] at hx; linarith [(hx k).2]
      let r : ℕ := min (Nat.floor ((x k - S.lower k) / w)) (M k - 1)
      have hr_lt : r < M k := by
        have := Nat.min_le_right (Nat.floor ((x k - S.lower k) / w)) (M k - 1)
        have := hM k; omega
      refine ⟨⟨r, hr_lt⟩, ?_, ?_⟩
      · have hmul : (r : ℝ) * w ≤ x k - S.lower k := (le_div_iff₀ hw_pos).mp
          ((Nat.cast_le.mpr (Nat.min_le_left _ _)).trans (Nat.floor_le hxk_lo))
        linarith
      · have hle_succ : (x k - S.lower k) / w ≤ ((r : ℕ) + 1 : ℝ) := by
          by_cases hcase : Nat.floor ((x k - S.lower k) / w) ≤ M k - 1
          · have hr_eq : r = Nat.floor ((x k - S.lower k) / w) := Nat.min_eq_left hcase
            rw [hr_eq]; exact (Nat.lt_floor_add_one _).le
          · have hr_eq : r = M k - 1 := Nat.min_eq_right (by omega)
            have hcast : ((r : ℕ) + 1 : ℝ) = (M k : ℝ) := by
              rw [hr_eq]; have := hM k; exact_mod_cast (show M k - 1 + 1 = M k by omega)
            rw [hcast]; exact hxk_hi
        have hmul : x k - S.lower k ≤ ((r : ℕ) + 1 : ℝ) * w := (div_le_iff₀ hw_pos).mp hle_succ
        linarith
    choose i hi using hex_k
    exact Set.mem_iUnion.mpr ⟨i, fun k ↦ hi k⟩
  let e_idx : CellIdx ≃ Fin M_star := mixedRadixEquiv M hM
  let P_cell : CellIdx → Brick d := fun i ↦
    Brick.cube d (G i).lower (C (e_idx i)).width ((C (e_idx i)).width_pos hd0)
  have hcell_ex (i : CellIdx) :
      ∃ (mc : ℕ) (Bc : Fin mc → Brick d),
        mc ≤ 2 ^ d ∧
        IsBrickRemainderPartition (G i).toSet (fun _ : Unit ↦ P_cell i) Bc ∧
        ∀ j : Fin mc, (Bc j).weightedSurf δ ≤ ε ^ δ * w ^ ((d : ℝ) - 1 + δ) := by
    let midc : Fin d → ℝ := fun k ↦ (G i).lower k + (C (e_idx i)).width
    have hloc (k : Fin d) : (G i).lower k < midc k :=
      lt_add_of_pos_right _ ((C (e_idx i)).width_pos hd0)
    have hhic (k : Fin d) : midc k ≤ (G i).upper k := by
      dsimp [midc, G]; linarith [(hCn_bounds (e_idx i)).2]
    obtain ⟨mc, Bc, hmc_le, hpartc, hBc_props⟩ := exists_twoCut_subBrick (G i) midc hloc hhic
    have heq_p : (⟨(G i).lower, midc, hloc⟩ : Brick d) = P_cell i := by ext k <;> rfl
    rw [heq_p] at hpartc
    refine ⟨mc, Bc, hmc_le, hpartc, fun j ↦ ?_⟩
    obtain ⟨⟨k₀, hk₀_eq⟩, hside_le⟩ := hBc_props j
    have hthick : (Bc j).sideLen k₀ ≤ ε * w := by
      rw [hk₀_eq]; dsimp [midc, G]; linarith [(hCn_bounds (e_idx i)).1]
    have hall_w (k : Fin d) : (Bc j).sideLen k ≤ w := by
      refine (hside_le k).trans ?_; dsimp [G, Brick.sideLen_def]; linarith
    have hws := weightedSurf_le_rpow_mul_prod_erase hd1 hδ0.le (Bc j) k₀
      (mul_nonneg hε0.le hw_pos.le) hthick (fun _ ↦ w)
      (fun _ ↦ (mul_le_mul_of_nonneg_right hε1 hw_pos.le).trans_eq (one_mul w)) hall_w
    have hcard : (Finset.univ.erase k₀).card = d - 1 := by
      rw [Finset.card_erase_of_mem (Finset.mem_univ k₀), Finset.card_fin]
    have hcast : ((d - 1 : ℕ) : ℝ) = (d : ℝ) - 1 := by simp [Nat.cast_sub hd1]
    rw [Finset.prod_const, hcard] at hws
    calc
      (Bc j).weightedSurf δ ≤ (ε * w) ^ δ * w ^ (d - 1) := hws
      _ = ε ^ δ * w ^ δ * w ^ (((d - 1 : ℕ) : ℝ)) := by
            rw [Real.mul_rpow hε0.le hw_pos.le, Real.rpow_natCast]
      _ = ε ^ δ * w ^ ((d : ℝ) - 1 + δ) := by
            rw [mul_assoc, ← Real.rpow_add hw_pos, hcast]; ring_nf
  choose mc Bc hmc_le hpartc hBc_bound using hcell_ex
  let CellRem := Σ i : CellIdx, Fin (mc i)
  let B₂ : CellRem → Brick d := fun p ↦ Bc p.1 p.2
  have hpart₂ : IsBrickRemainderPartition S_box.toSet P_cell B₂ :=
    isBrickRemainderPartition_sigma hG_pack hG_cov hpartc
  let P : Fin M_star → Brick d := fun n ↦ P_cell (e_idx.symm n)
  have hP_conf : IsConfigurationOf C P := by
    rw [isConfigurationOf_iff_forall_isCube_and_width_eq hd0 hcube]
    intro n; dsimp [P, P_cell]
    exact ⟨Brick.isCube_cube _ _ _, by rw [Brick.width_cube hd0]; simp⟩
  let RemAll := Fin m₁ ⊕ CellRem
  let B_all : RemAll → Brick d := Sum.elim B₁ B₂
  let m_tot := Fintype.card RemAll
  let e_rem : Fin m_tot ≃ RemAll := (Fintype.equivFin RemAll).symm
  let B_fin : Fin m_tot → Brick d := B_all ∘ e_rem
  have hpart_fin : IsBrickRemainderPartition S.toSet P B_fin :=
    isBrickRemainderPartition_reindex
      (isBrickRemainderPartition_trans (S' := S_box) hpart₁
        (isBrickRemainderPartition_reindex hpart₂ e_idx.symm (Equiv.refl _)))
      (Equiv.refl _) e_rem
  have hM0_pos : (0 : ℝ) < ((M ⟨0, hd0⟩ : ℕ) : ℝ) := Nat.cast_pos.mpr (hM ⟨0, hd0⟩)
  have hprod_div (k₀ : Fin d) :
      ∏ k ∈ Finset.univ.erase k₀, (M k : ℝ) ≤ (M_star : ℝ) / ((M ⟨0, hd0⟩ : ℕ) : ℝ) := by
    have hprod_eq : (M k₀ : ℝ) * ∏ k ∈ Finset.univ.erase k₀, (M k : ℝ) = (M_star : ℝ) := by
      rw [Finset.mul_prod_erase Finset.univ (fun k : Fin d ↦ (M k : ℝ)) (Finset.mem_univ k₀)]
      simp [M_star]
    have hMk₀_ge : ((M ⟨0, hd0⟩ : ℕ) : ℝ) ≤ (M k₀ : ℝ) :=
      Nat.cast_le.mpr (hM_mono (Fin.mk_le_mk.mpr (Nat.zero_le _)))
    rw [le_div_iff₀ hM0_pos]
    nlinarith [Finset.prod_nonneg (s := Finset.univ.erase k₀)
      (f := fun k : Fin d ↦ (M k : ℝ)) fun k _ ↦ Nat.cast_nonneg _]
  have hw_comb : w ^ δ * w ^ (((d - 1 : ℕ) : ℝ)) = w ^ ((d : ℝ) - 1 + δ) := by
    rw [← Real.rpow_add hw_pos, Nat.cast_sub hd1]; push_cast; ring_nf
  have hsurf₁ : brickFamilyWeightedSurf δ B₁ ≤
      (((2 ^ d : ℕ) : ℝ) * (K_S ^ δ * (1 + K_S) ^ (d - 1))) *
        ((M_star : ℝ) / ((M ⟨0, hd0⟩ : ℕ) : ℝ)) * w ^ ((d : ℝ) - 1 + δ) := by
    have hterm (j : Fin m₁) : (B₁ j).weightedSurf δ ≤
        (K_S ^ δ * (1 + K_S) ^ (d - 1)) *
          ((M_star : ℝ) / ((M ⟨0, hd0⟩ : ℕ) : ℝ)) * w ^ ((d : ℝ) - 1 + δ) := by
      obtain ⟨⟨k₀, hk₀_eq⟩, hside_le⟩ := hB₁_props j
      have ha_le : (B₁ j).sideLen k₀ ≤ K_S * w := by
        rw [hk₀_eq]; have := (hS' k₀).2
        simp only [Brick.sideLen_def] at this; dsimp [mid₁]; linarith
      let b : Fin d → ℝ := fun k ↦ (1 + K_S) * (M k : ℝ) * w
      have hKM (k : Fin d) : K_S ≤ K_S * (M k : ℝ) :=
        (mul_one K_S).symm.trans_le
          (mul_le_mul_of_nonneg_left (Nat.one_le_cast.mpr (hM k)) (by linarith))
      have hab (k : Fin d) : K_S * w ≤ b k := by
        dsimp [b]; exact mul_le_mul_of_nonneg_right (by linarith [hKM k]) hw_pos.le
      have hb (k : Fin d) : (B₁ j).sideLen k ≤ b k := by
        refine (hside_le k).trans ((hS' k).2.trans ?_)
        dsimp [b]; exact mul_le_mul_of_nonneg_right (by linarith [hKM k]) hw_pos.le
      have hws := weightedSurf_le_rpow_mul_prod_erase hd1 hδ0.le (B₁ j) k₀
        (mul_nonneg (by linarith) hw_pos.le) ha_le b hab hb
      have hcard : (Finset.univ.erase k₀).card = d - 1 := by
        rw [Finset.card_erase_of_mem (Finset.mem_univ k₀), Finset.card_fin]
      have hprod_b : ∏ k ∈ Finset.univ.erase k₀, b k =
          (1 + K_S) ^ (d - 1) * (∏ k ∈ Finset.univ.erase k₀, (M k : ℝ)) * w ^ (d - 1) := by
        dsimp [b]; rw [Finset.prod_mul_distrib, Finset.prod_mul_distrib, Finset.prod_const,
          Finset.prod_const, hcard]
      calc
        (B₁ j).weightedSurf δ ≤ (K_S * w) ^ δ * ∏ k ∈ Finset.univ.erase k₀, b k := hws
        _ = (K_S ^ δ * (1 + K_S) ^ (d - 1)) *
              (∏ k ∈ Finset.univ.erase k₀, (M k : ℝ)) * w ^ ((d : ℝ) - 1 + δ) := by
            rw [Real.mul_rpow (by linarith) hw_pos.le, hprod_b, ← Real.rpow_natCast w (d - 1),
              ← hw_comb]; ring
        _ ≤ (K_S ^ δ * (1 + K_S) ^ (d - 1)) *
              ((M_star : ℝ) / ((M ⟨0, hd0⟩ : ℕ) : ℝ)) * w ^ ((d : ℝ) - 1 + δ) := by
            gcongr; exact hprod_div k₀
    have hsum1 : brickFamilyWeightedSurf δ B₁ ≤
        (m₁ : ℝ) * ((K_S ^ δ * (1 + K_S) ^ (d - 1)) *
          ((M_star : ℝ) / ((M ⟨0, hd0⟩ : ℕ) : ℝ)) * w ^ ((d : ℝ) - 1 + δ)) :=
      (Finset.sum_le_sum fun j _ ↦ hterm j).trans_eq (by simp)
    refine hsum1.trans
      ((mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hm₁_le) (by positivity)).trans_eq ?_)
    ring
  have hsurf₂ : brickFamilyWeightedSurf δ B₂ ≤
      ((2 ^ d : ℕ) : ℝ) * (M_star : ℝ) * (ε ^ δ) * w ^ ((d : ℝ) - 1 + δ) := by
    have hcell_sum : brickFamilyWeightedSurf δ B₂ =
        ∑ i : CellIdx, brickFamilyWeightedSurf δ (Bc i) := by
      simp only [brickFamilyWeightedSurf_def, B₂]
      exact Fintype.sum_sigma fun p : CellRem ↦ (Bc p.1 p.2).weightedSurf δ
    have hcell_le (i : CellIdx) :
        brickFamilyWeightedSurf δ (Bc i) ≤ ((2 ^ d : ℕ) : ℝ) * (ε ^ δ) * w ^ ((d : ℝ) - 1 + δ) := by
      have h1 : brickFamilyWeightedSurf δ (Bc i) ≤ (mc i : ℝ) * (ε ^ δ * w ^ ((d : ℝ) - 1 + δ)) :=
        (Finset.sum_le_sum fun j _ ↦ hBc_bound i j).trans_eq (by simp)
      refine h1.trans
        ((mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (hmc_le i)) (by positivity)).trans_eq ?_)
      ring
    have hcard_idx : Fintype.card CellIdx = M_star := by simp [CellIdx, Fintype.card_pi, M_star]
    rw [hcell_sum]
    refine (Finset.sum_le_sum fun i _ ↦ hcell_le i).trans_eq ?_
    simp [hcard_idx]; ring
  refine ⟨P, m_tot, B_fin, hP_conf, hpart_fin, ?_⟩
  rw [hw_eq]
  rw [brickFamilyWeightedSurf_comp_equiv, brickFamilyWeightedSurf_sumElim]
  linarith

private theorem one_add_div_pow_le_two {d : ℕ} (hd : 0 < d) {x M : ℝ} (hx : 0 ≤ x) (hM : 0 < M)
    (hle : x / M ≤ (2 : ℝ) ^ ((1 : ℝ) / (d : ℝ)) - 1) : (1 + x / M) ^ d ≤ 2 := by
  calc
    (1 + x / M) ^ d ≤ ((2 : ℝ) ^ ((1 : ℝ) / (d : ℝ))) ^ d :=
      pow_le_pow_left₀ (by positivity) (by linarith) d
    _ = ((2 : ℝ) ^ ((1 : ℝ) / (d : ℝ))) ^ ((d : ℝ)) := (Real.rpow_natCast _ d).symm
    _ = 2 := by
      rw [← Real.rpow_mul zero_le_two, one_div_mul_cancel (Nat.cast_ne_zero.mpr hd.ne'),
        Real.rpow_one]

/-- **Corollary**: Given `1 < d`, `1 / d < t < 1 / (d - 1)`, `0 < δ < 1`
with `(d - 1) * t + δ * t < 1`, and `0 ≤ K_S`, there exists `C_cor > 0` such that for any
sufficiently large scale `M`, there exist `N₀ ≥ 1` and `η₀ > 0` such that any brick `S` with
width in `[M * n₀ ^ (-t), (M + K_S) * n₀ ^ (-t)]` (`n₀ ≥ N₀`) and eccentricity `≤ η₀ * n₀`
admits an efficient packing of cubes of sidelength `(n₀ + k) ^ (-t)` (`0 ≤ k < n₀' - n₀`) with
`(1 / 2) * S.ecc * M ^ d ≤ n₀' - n₀ ≤ 2 * S.ecc * M ^ d` and remainder `δ`-weighted surface
area at most
`C_cor * (1 / M) * ∑ k ∈ Finset.range (n₀' - n₀), (n₀ + k) ^ (-((d - 1) * t + δ * t))`. -/
theorem exists_efficient_harmonic_cube_step {d : ℕ} (hd : 1 < d) {t : ℝ}
    (ht_lo : (1 : ℝ) / (d : ℝ) < t) (ht_hi : t < (1 : ℝ) / ((d - 1 : ℕ) : ℝ))
    {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1) (htδ : ((d - 1 : ℕ) : ℝ) * t + δ * t < 1)
    {K_S : ℝ} (hKS : 0 ≤ K_S) :
    ∃ (C_cor : ℝ) (M_min : ℕ), 0 < C_cor ∧ 1 ≤ M_min ∧ ∀ M : ℕ, M_min ≤ M →
      ∃ (N₀ : ℕ) (η₀ : ℝ) (hN₀ : 1 ≤ N₀), 0 < η₀ ∧
        ∀ (n₀ : ℕ) (hn₀ : N₀ ≤ n₀) (S : Brick d),
          ((M : ℝ) * (n₀ : ℝ) ^ (-t) ≤ S.width ∧
            S.width ≤ ((M : ℝ) + K_S) * (n₀ : ℝ) ^ (-t)) →
          S.ecc ≤ η₀ * (n₀ : ℝ) →
          ∃ (n₀' : ℕ) (P : Fin (n₀' - n₀) → Brick d) (m : ℕ) (B : Fin m → Brick d),
            n₀ < n₀' ∧
            (1 / 2 : ℝ) * S.ecc * (M : ℝ) ^ d ≤ ((n₀' - n₀ : ℕ) : ℝ) ∧
            ((n₀' - n₀ : ℕ) : ℝ) ≤ (2 : ℝ) * S.ecc * (M : ℝ) ^ d ∧
            IsConfigurationOf
              (fun k : Fin (n₀' - n₀) ↦ Brick.originCube d (((n₀ + k : ℕ) : ℝ) ^ (-t))
                (Real.rpow_pos_of_pos
                  (Nat.cast_pos.mpr (Nat.add_pos_left (lt_of_lt_of_le Nat.zero_lt_one
                    (hN₀.trans hn₀)) k.1)) _)) P ∧
            IsBrickRemainderPartition S.toSet P B ∧
            brickFamilyWeightedSurf δ B ≤
              C_cor * ((1 : ℝ) / (M : ℝ)) *
                ∑ k ∈ Finset.range (n₀' - n₀),
                  (((n₀ + k : ℕ) : ℝ) ^ (-(((d - 1 : ℕ) : ℝ) * t + δ * t))) := by
  have hd0 : 0 < d := by omega
  have ht0 : 0 < t := lt_trans (by positivity) ht_lo
  have ht_lt_one : t < 1 :=
    ht_hi.trans_le (div_le_self zero_le_one (Nat.one_le_cast.mpr (by omega : 1 ≤ d - 1)))
  let K₁ : ℝ := max 1 K_S
  have hK₁ : 1 ≤ K₁ := le_max_left 1 K_S
  let C₀ : ℝ := ((2 ^ d : ℕ) : ℝ) * (K₁ ^ δ * (1 + K₁) ^ (d - 1))
  have hC₀_pos : 0 < C₀ := by positivity
  let α : ℝ := ((d - 1 : ℕ) : ℝ) * t + δ * t
  have hα_pos : 0 < α := by
    have : (0 : ℝ) < ((d - 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega); positivity
  let C_cor : ℝ := (C₀ + 1) * 2
  have hC_cor_pos : 0 < C_cor := by positivity
  let r_half : ℝ := (2 : ℝ) ^ ((1 : ℝ) / (d : ℝ)) - 1
  have hr_half_pos : 0 < r_half := by
    have := Real.one_lt_rpow one_lt_two (by positivity : (0 : ℝ) < (1 : ℝ) / (d : ℝ)); linarith
  let M_min : ℕ := max 1 (Nat.ceil (K₁ / r_half))
  refine ⟨C_cor, M_min, hC_cor_pos, le_max_left 1 _, fun M hM_ge ↦ ?_⟩
  have hM1 : 1 ≤ M := (le_max_left 1 _).trans hM_ge
  have hM_pos_r : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr (by omega)
  have hK₁_div_le : K₁ / (M : ℝ) ≤ r_half := by
    have hceil : K₁ / r_half ≤ (M : ℝ) := Nat.ceil_le.mp ((le_max_right 1 _).trans hM_ge)
    exact (div_le_iff₀ hM_pos_r).mpr (((div_le_iff₀ hr_half_pos).mp hceil).trans_eq (mul_comm _ _))
  have hpow_KS : (1 + K_S / (M : ℝ)) ^ d ≤ 2 :=
    one_add_div_pow_le_two hd0 hKS hM_pos_r
      ((div_le_div_of_nonneg_right (le_max_right 1 K_S) hM_pos_r.le).trans hK₁_div_le)
  have hpow_one : (1 + 1 / (M : ℝ)) ^ d ≤ 2 :=
    one_add_div_pow_le_two hd0 zero_le_one hM_pos_r
      ((div_le_div_of_nonneg_right hK₁ hM_pos_r.le).trans hK₁_div_le)
  let ε_max : ℝ := min 1 ((1 / (((2 ^ d : ℕ) : ℝ) * (M : ℝ))) ^ ((1 : ℝ) / δ))
  have hε_pos : 0 < ε_max := lt_min zero_lt_one (Real.rpow_pos_of_pos (by positivity) _)
  have hε_rpow : ((2 ^ d : ℕ) : ℝ) * (M : ℝ) * ε_max ^ δ ≤ 1 := by
    have hle := Real.rpow_le_rpow hε_pos.le (min_le_right _ _) hδ0.le
    rw [← Real.rpow_mul (by positivity), one_div_mul_cancel hδ0.ne', Real.rpow_one] at hle
    have hprod_pos : (0 : ℝ) < ((2 ^ d : ℕ) : ℝ) * (M : ℝ) := by positivity
    exact (mul_le_mul_of_nonneg_left hle hprod_pos.le).trans_eq (mul_one_div_cancel hprod_pos.ne')
  let r_t : ℝ := (1 + ε_max) ^ ((1 : ℝ) / t) - 1
  have hr_t_pos : 0 < r_t := by
    have := Real.one_lt_rpow (by linarith : (1 : ℝ) < 1 + ε_max)
      (lt_trans zero_lt_one (one_lt_one_div ht0 ht_lt_one)); linarith
  let η₀ : ℝ := min (1 / (2 * (M : ℝ) ^ d)) (r_t / (2 * (M : ℝ) ^ d))
  refine ⟨1, η₀, le_rfl, lt_min (by positivity) (by positivity), fun n₀ hn₀ S hS_width hS_ecc ↦ ?_⟩
  have hn₀_pos : (0 : ℝ) < (n₀ : ℝ) := Nat.cast_pos.mpr (by omega)
  let w : ℝ := (n₀ : ℝ) ^ (-t)
  have hw_pos : 0 < w := Real.rpow_pos_of_pos hn₀_pos _
  let σ : Equiv.Perm (Fin d) := Tuple.sort S.sideLen
  let S' : Brick d := S.permuteAxes σ
  let M_vec : Fin d → ℕ := fun k ↦ Nat.floor (S'.sideLen k / w)
  have hM_vec_mono : Monotone M_vec := fun i j hij ↦
    Nat.floor_mono (div_le_div_of_nonneg_right (S.monotone_sortedSide hij) hw_pos.le)
  have hM_le_vec0 : M ≤ M_vec ⟨0, hd0⟩ := by
    rw [Nat.le_floor_iff (div_nonneg (S'.sideLen_nonneg _) hw_pos.le), le_div_iff₀ hw_pos]
    change (M : ℝ) * w ≤ S.sortedSide ⟨0, hd0⟩
    rw [← S.width_eq_sortedSide_zero hd0]; exact hS_width.1
  have hM_vec (k : Fin d) : 1 ≤ M_vec k :=
    (hM1.trans hM_le_vec0).trans (hM_vec_mono (Fin.mk_le_mk.mpr (Nat.zero_le _)))
  have hS'_box (k : Fin d) :
      (M_vec k : ℝ) * w ≤ S'.sideLen k ∧ S'.sideLen k ≤ ((M_vec k : ℝ) + K₁) * w := by
    refine ⟨(le_div_iff₀ hw_pos).mp (Nat.floor_le (div_nonneg (S'.sideLen_nonneg k) hw_pos.le)), ?_⟩
    have hmul : S'.sideLen k ≤ ((M_vec k : ℝ) + 1) * w :=
      ((div_lt_iff₀ hw_pos).mp (Nat.lt_floor_add_one _)).le
    exact hmul.trans (mul_le_mul_of_nonneg_right (by linarith) hw_pos.le)
  let M_star : ℕ := ∏ k : Fin d, M_vec k
  have hM_star_ge : M ^ d ≤ M_star := by
    calc
      M ^ d = ∏ _k : Fin d, M := by simp
      _ ≤ ∏ k : Fin d, M_vec k := Finset.prod_le_prod fun k _ ↦ hM_le_vec0.trans
          (hM_vec_mono (Fin.mk_le_mk.mpr (Nat.zero_le _)))
  have hM_star_pos : 1 ≤ M_star := (Nat.one_le_pow d M (by omega)).trans hM_star_ge
  let n₀' : ℕ := n₀ + M_star
  have hdiff_eq : n₀' - n₀ = M_star := Nat.add_sub_cancel_left n₀ M_star
  have hvol_eq : S'.vol = S.ecc * S.width ^ d := by
    rw [Brick.vol_permuteAxes, Brick.ecc_def, div_mul_cancel₀ _ (pow_pos (S.width_pos hd0) d).ne']
  have hecc_nn : 0 ≤ S.ecc := zero_le_one.trans (S.one_le_ecc hd0)
  have hM_star_upper : (M_star : ℝ) ≤ 2 * S.ecc * (M : ℝ) ^ d := by
    have hprod_le : (M_star : ℝ) * w ^ d ≤ S'.vol := by
      rw [S'.vol_eq_prod_sideLen, show (M_star : ℝ) * w ^ d = ∏ k : Fin d, ((M_vec k : ℝ) * w) by
        simp [M_star, Finset.prod_mul_distrib]]
      exact Finset.prod_le_prod₀ (fun _ _ ↦ by positivity) fun k _ ↦ (hS'_box k).1
    have hvol_le : S'.vol ≤ S.ecc * ((M : ℝ) + K_S) ^ d * w ^ d := by
      rw [hvol_eq, mul_assoc]
      exact mul_le_mul_of_nonneg_left
        ((pow_le_pow_left₀ S.width_nonneg hS_width.2 d).trans_eq (mul_pow _ _ d)) hecc_nn
    have hdiv_w := le_of_mul_le_mul_right (hprod_le.trans hvol_le) (pow_pos hw_pos d)
    rw [show ((M : ℝ) + K_S) ^ d = (M : ℝ) ^ d * (1 + K_S / (M : ℝ)) ^ d by
      rw [← mul_pow]; congr 1; field_simp [hM_pos_r.ne']] at hdiv_w
    calc
      (M_star : ℝ) ≤ S.ecc * ((M : ℝ) ^ d * (1 + K_S / (M : ℝ)) ^ d) := hdiv_w
      _ ≤ S.ecc * ((M : ℝ) ^ d * 2) :=
            mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_left hpow_KS (pow_nonneg hM_pos_r.le d)) hecc_nn
      _ = 2 * S.ecc * (M : ℝ) ^ d := by ring
  have hM_star_lower : (1 / 2 : ℝ) * S.ecc * (M : ℝ) ^ d ≤ (M_star : ℝ) := by
    have hvol_ge : S.ecc * (M : ℝ) ^ d * w ^ d ≤ S'.vol := by
      rw [hvol_eq, mul_assoc]
      exact mul_le_mul_of_nonneg_left
        ((mul_pow _ _ d).symm.trans_le (pow_le_pow_left₀ (by positivity) hS_width.1 d)) hecc_nn
    have hvol_le_prod : S'.vol ≤ ((1 + 1 / (M : ℝ)) ^ d * (M_star : ℝ)) * w ^ d := by
      rw [S'.vol_eq_prod_sideLen]
      have hterm_le (k : Fin d) : S'.sideLen k ≤ ((1 + 1 / (M : ℝ)) * (M_vec k : ℝ)) * w := by
        have h1 : S'.sideLen k ≤ ((M_vec k : ℝ) + 1) * w :=
          ((div_lt_iff₀ hw_pos).mp (Nat.lt_floor_add_one _)).le
        have h2 : (M_vec k : ℝ) + 1 ≤ (1 + 1 / (M : ℝ)) * (M_vec k : ℝ) := by
          have hk_ge : M ≤ M_vec k :=
            hM_le_vec0.trans (hM_vec_mono (Fin.mk_le_mk.mpr (Nat.zero_le _)))
          have : 1 ≤ (1 / (M : ℝ)) * (M_vec k : ℝ) := by
            rw [one_div_mul_eq_div]; exact (one_le_div hM_pos_r).mpr (Nat.cast_le.mpr hk_ge)
          linarith
        exact h1.trans (mul_le_mul_of_nonneg_right h2 hw_pos.le)
      calc
        ∏ k : Fin d, S'.sideLen k
            ≤ ∏ k : Fin d, (((1 + 1 / (M : ℝ)) * (M_vec k : ℝ)) * w) :=
              Finset.prod_le_prod₀ (fun k _ ↦ S'.sideLen_nonneg k) fun k _ ↦ hterm_le k
        _ = ((1 + 1 / (M : ℝ)) ^ d * (M_star : ℝ)) * w ^ d := by
              simp [M_star, Finset.prod_mul_distrib]
    have hdiv_w := le_of_mul_le_mul_right (hvol_ge.trans hvol_le_prod) (pow_pos hw_pos d)
    have h2_le := mul_le_mul_of_nonneg_right hpow_one (Nat.cast_nonneg M_star)
    linarith
  have hM_star_le_n₀ : (M_star : ℝ) ≤ (n₀ : ℝ) := by
    have h1 : 2 * (M : ℝ) ^ d * η₀ ≤ 1 :=
      (mul_le_mul_of_nonneg_left (min_le_left _ _) (by positivity)).trans_eq
        (mul_one_div_cancel (by positivity))
    calc
      (M_star : ℝ) ≤ 2 * S.ecc * (M : ℝ) ^ d := hM_star_upper
      _ ≤ 2 * (η₀ * (n₀ : ℝ)) * (M : ℝ) ^ d := by gcongr
      _ = (2 * (M : ℝ) ^ d * η₀) * (n₀ : ℝ) := by ring
      _ ≤ 1 * (n₀ : ℝ) := mul_le_mul_of_nonneg_right h1 hn₀_pos.le
      _ = (n₀ : ℝ) := one_mul _
  have _ : Nonempty (Fin M_star) := ⟨⟨0, hM_star_pos⟩⟩
  let C_cubes : Fin M_star → Brick d := fun k ↦
    Brick.originCube d (((n₀ + k : ℕ) : ℝ) ^ (-t))
      (Real.rpow_pos_of_pos (Nat.cast_pos.mpr (by omega : 0 < n₀ + k.1)) _)
  have hC_max : brickMaxWidth C_cubes = w := by
    refine le_antisymm (Finset.sup'_le _ _ fun k _ ↦ ?_) ?_
    · rw [Brick.width_originCube hd0]
      exact Real.rpow_le_rpow_of_nonpos hn₀_pos (by exact_mod_cast Nat.le_add_right n₀ k)
        (neg_nonpos.mpr ht0.le)
    · simpa [C_cubes, Brick.width_originCube hd0, w] using
        width_le_brickMaxWidth C_cubes ⟨0, hM_star_pos⟩
  have hC_min : ((n₀' : ℝ) ^ (-t)) ≤ brickMinWidth C_cubes := by
    rw [brickMinWidth_def, Finset.le_inf'_iff]; intro k _; rw [Brick.width_originCube hd0]
    exact Real.rpow_le_rpow_of_nonpos (Nat.cast_pos.mpr (by omega))
      (by exact_mod_cast (show n₀ + k ≤ n₀' by dsimp [n₀']; omega)) (neg_nonpos.mpr ht0.le)
  have hC_sd : have : Nonempty (Fin M_star) := ⟨⟨0, hM_star_pos⟩⟩;
      brickSizeDiscrepancy C_cubes ≤ ε_max := by
    dsimp only; rw [brickSizeDiscrepancy_def, hC_max]
    have hdiv_le : w / brickMinWidth C_cubes ≤ ((n₀' : ℝ) / (n₀ : ℝ)) ^ t := by
      refine (div_le_div_of_nonneg_left hw_pos.le
        (Real.rpow_pos_of_pos (Nat.cast_pos.mpr (by omega)) _) hC_min).trans_eq ?_
      dsimp [w]; rw [Real.rpow_neg hn₀_pos.le, Real.rpow_neg (Nat.cast_nonneg _),
        inv_div_inv, Real.div_rpow (Nat.cast_nonneg _) hn₀_pos.le]
    have hratio : (n₀' : ℝ) / (n₀ : ℝ) ≤ 1 + r_t := by
      rw [show (n₀' : ℝ) = (n₀ : ℝ) + (M_star : ℝ) by simp [n₀'], add_div, div_self hn₀_pos.ne']
      refine add_le_add le_rfl ((div_le_iff₀ hn₀_pos).mpr ?_)
      have h2 : 2 * (M : ℝ) ^ d * η₀ ≤ r_t :=
        (mul_le_mul_of_nonneg_left (min_le_right _ _) (by positivity)).trans_eq
          (mul_div_cancel₀ r_t (by positivity))
      calc
        (M_star : ℝ) ≤ 2 * S.ecc * (M : ℝ) ^ d := hM_star_upper
        _ ≤ 2 * (η₀ * (n₀ : ℝ)) * (M : ℝ) ^ d := by gcongr
        _ = (2 * (M : ℝ) ^ d * η₀) * (n₀ : ℝ) := by ring
        _ ≤ r_t * (n₀ : ℝ) := mul_le_mul_of_nonneg_right h2 hn₀_pos.le
    have hpow_le : ((n₀' : ℝ) / (n₀ : ℝ)) ^ t ≤ 1 + ε_max := by
      refine (Real.rpow_le_rpow (by positivity) hratio ht0.le).trans_eq ?_
      dsimp [r_t]; rw [add_sub_cancel, ← Real.rpow_mul (by linarith),
        one_div_mul_cancel ht0.ne', Real.rpow_one]
    linarith
  obtain ⟨P', m, B', hP'_conf, hpart', hsurf'⟩ :=
    exists_uniformCell_cube_packing hd hδ0 hδ1 hK₁ M_vec (hM1.trans hM_le_vec0) hM_vec_mono
      C_cubes (fun _ ↦ Brick.isCube_originCube _ _) hε_pos (min_le_left _ _) hC_sd S'
      (fun k ↦ by rw [hC_max]; exact hS'_box k)
  rw [hC_max] at hsurf'
  have hsurf'_M : brickFamilyWeightedSurf δ B' ≤
      (C₀ + 1) * ((M_star : ℝ) / (M : ℝ)) * w ^ ((d : ℝ) - 1 + δ) := by
    have hM0_ge : (M : ℝ) ≤ (M_vec ⟨0, hd0⟩ : ℝ) := Nat.cast_le.mpr hM_le_vec0
    have hterm1 : C₀ * ((M_star : ℝ) / ((M_vec ⟨0, hd0⟩ : ℕ) : ℝ)) * w ^ ((d : ℝ) - 1 + δ) ≤
        C₀ * ((M_star : ℝ) / (M : ℝ)) * w ^ ((d : ℝ) - 1 + δ) := by gcongr
    have h1 : ((2 ^ d : ℕ) : ℝ) * (M_star : ℝ) * ε_max ^ δ ≤ (M_star : ℝ) / (M : ℝ) := by
      rw [le_div_iff₀ hM_pos_r]
      calc
        ((2 ^ d : ℕ) : ℝ) * (M_star : ℝ) * ε_max ^ δ * (M : ℝ)
            = (M_star : ℝ) * (((2 ^ d : ℕ) : ℝ) * (M : ℝ) * ε_max ^ δ) := by ring
        _ ≤ (M_star : ℝ) * 1 := mul_le_mul_of_nonneg_left hε_rpow (Nat.cast_nonneg _)
        _ = (M_star : ℝ) := mul_one _
    have hterm2 := mul_le_mul_of_nonneg_right h1 (Real.rpow_nonneg hw_pos.le ((d : ℝ) - 1 + δ))
    dsimp [C₀] at hterm1; linarith
  have hsum_cmp : (M_star : ℝ) * w ^ ((d : ℝ) - 1 + δ) ≤
      (2 : ℝ) ^ α * ∑ k ∈ Finset.range M_star, (((n₀ + k : ℕ) : ℝ) ^ (-α)) := by
    have hd1 : 1 ≤ d := by omega
    have hw_rpow : w ^ ((d : ℝ) - 1 + δ) = (n₀ : ℝ) ^ (-α) := by
      dsimp [w, α]; rw [← Real.rpow_mul hn₀_pos.le]
      congr 1; rw [Nat.cast_sub hd1]; push_cast; ring
    rw [hw_rpow]
    have hterm (k : ℕ) (hk : k ∈ Finset.range M_star) :
        ((2 : ℝ) ^ (-α)) * (n₀ : ℝ) ^ (-α) ≤ (((n₀ + k : ℕ) : ℝ) ^ (-α)) := by
      have hk_lt : k < M_star := Finset.mem_range.mp hk
      have hle_2n₀ : ((n₀ + k : ℕ) : ℝ) ≤ 2 * (n₀ : ℝ) := by
        have : ((n₀ + k : ℕ) : ℝ) ≤ (n₀ : ℝ) + (M_star : ℝ) := by
          exact_mod_cast (by omega : n₀ + k ≤ n₀ + M_star)
        linarith
      rw [← Real.mul_rpow zero_le_two hn₀_pos.le]
      exact Real.rpow_le_rpow_of_nonpos (Nat.cast_pos.mpr (by omega)) hle_2n₀
        (neg_nonpos.mpr hα_pos.le)
    have hsum_ge : (M_star : ℝ) * (((2 : ℝ) ^ (-α)) * (n₀ : ℝ) ^ (-α)) ≤
        ∑ k ∈ Finset.range M_star, (((n₀ + k : ℕ) : ℝ) ^ (-α)) :=
      (Finset.sum_le_sum hterm).trans_eq' (by simp)
    have hmul2 := mul_le_mul_of_nonneg_left hsum_ge (Real.rpow_nonneg zero_le_two α)
    rw [show (2 : ℝ) ^ α * ((M_star : ℝ) * ((2 : ℝ) ^ (-α) * (n₀ : ℝ) ^ (-α))) =
          (M_star : ℝ) * ((2 : ℝ) ^ α * (2 : ℝ) ^ (-α)) * (n₀ : ℝ) ^ (-α) by ring,
      ← Real.rpow_add zero_lt_two, add_neg_cancel, Real.rpow_zero, mul_one] at hmul2
    exact hmul2
  let e_diff : Fin (n₀' - n₀) ≃ Fin M_star := finCongr hdiff_eq
  let P : Fin (n₀' - n₀) → Brick d := fun k ↦ (P' (e_diff k)).permuteAxes σ.symm
  let B : Fin m → Brick d := fun j ↦ (B' j).permuteAxes σ.symm
  have hS_eq : S'.permuteAxes σ.symm = S := by ext k <;> simp [S', Brick.permuteAxes_def]
  have hP_conf : IsConfigurationOf
      (fun k : Fin (n₀' - n₀) ↦ Brick.originCube d (((n₀ + k : ℕ) : ℝ) ^ (-t))
        (Real.rpow_pos_of_pos (Nat.cast_pos.mpr (by omega : 0 < n₀ + k.1)) _)) P := by
    intro k; have hc := hP'_conf (e_diff k)
    simp only [P, Brick.sortedSide_permuteAxes]; exact hc.trans (by simp [C_cubes, e_diff])
  have hpart : IsBrickRemainderPartition S.toSet P B := by
    have himg : S.toSet = permuteSpace σ '' S'.toSet := by
      rw [S'.permuteSpace_image_toSet σ, hS_eq]
    have hpack_all : IsBrickPackingIn (Sum.elim P B) S.toSet := by
      have h1 := hpart'.1.permuteAxes σ.symm
      rw [Equiv.symm_symm, ← himg] at h1
      refine ⟨fun x₁ x₂ hne ↦ ?_, fun x ↦ ?_⟩
      · rcases x₁ with k₁ | j₁ <;> rcases x₂ with k₂ | j₂
        · exact h1.1 (fun h ↦ hne (congrArg Sum.inl (e_diff.injective (Sum.inl.inj h))))
        · exact h1.1 (show (Sum.inl (e_diff k₁) : Fin M_star ⊕ Fin m) ≠ Sum.inr j₂ by simp)
        · exact h1.1 (show (Sum.inr j₁ : Fin M_star ⊕ Fin m) ≠ Sum.inl (e_diff k₂) by simp)
        · exact h1.1 (fun h ↦ hne (congrArg Sum.inr (Sum.inr.inj h)))
      · rcases x with k | j
        · exact h1.2 (Sum.inl (e_diff k))
        · exact h1.2 (Sum.inr j)
    refine ⟨hpack_all, ?_⟩
    rw [himg, hpart'.2, Set.image_union, Set.image_iUnion, Set.image_iUnion]
    congr 1
    · ext x; simp only [Set.mem_iUnion, P]
      refine ⟨fun ⟨k, hk⟩ ↦ ⟨e_diff.symm k, ?_⟩, fun ⟨k, hk⟩ ↦ ⟨e_diff k, ?_⟩⟩
      · have hp := (P' k).permuteSpace_image_toSet σ
        rw [Equiv.apply_symm_apply]; rw [hp] at hk; exact hk
      · have hp := (P' (e_diff k)).permuteSpace_image_toSet σ
        rw [hp]; exact hk
    · exact Set.iUnion_congr fun j ↦ Brick.permuteSpace_image_toSet σ (B' j)
  have hsurf_B : brickFamilyWeightedSurf δ B ≤
      C_cor * ((1 : ℝ) / (M : ℝ)) *
        ∑ k ∈ Finset.range (n₀' - n₀), (((n₀ + k : ℕ) : ℝ) ^ (-α)) := by
    have hB_eq : brickFamilyWeightedSurf δ B = brickFamilyWeightedSurf δ B' := by
      simp [brickFamilyWeightedSurf_def, B]
    have h2α_le : (2 : ℝ) ^ α ≤ 2 :=
      (Real.rpow_le_rpow_of_exponent_le one_le_two htδ.le).trans_eq (Real.rpow_one 2)
    have hsum_nn : 0 ≤ ∑ k ∈ Finset.range M_star, (((n₀ + k : ℕ) : ℝ) ^ (-α)) :=
      Finset.sum_nonneg fun k _ ↦ Real.rpow_nonneg (Nat.cast_nonneg _) _
    rw [hB_eq, hdiff_eq]
    calc
      brickFamilyWeightedSurf δ B'
          ≤ (C₀ + 1) * ((M_star : ℝ) / (M : ℝ)) * w ^ ((d : ℝ) - 1 + δ) := hsurf'_M
      _ = (C₀ + 1) * ((1 : ℝ) / (M : ℝ)) * ((M_star : ℝ) * w ^ ((d : ℝ) - 1 + δ)) := by ring
      _ ≤ (C₀ + 1) * ((1 : ℝ) / (M : ℝ)) *
            ((2 : ℝ) ^ α * ∑ k ∈ Finset.range M_star, (((n₀ + k : ℕ) : ℝ) ^ (-α))) := by gcongr
      _ ≤ (C₀ + 1) * ((1 : ℝ) / (M : ℝ)) *
            (2 * ∑ k ∈ Finset.range M_star, (((n₀ + k : ℕ) : ℝ) ^ (-α))) := by gcongr
      _ = C_cor * ((1 : ℝ) / (M : ℝ)) *
            ∑ k ∈ Finset.range M_star, (((n₀ + k : ℕ) : ℝ) ^ (-α)) := by
          dsimp [C_cor]; ring
  exact ⟨n₀', P, m, B, (Nat.lt_add_of_pos_right (by omega) : n₀ < n₀'),
    by rw [hdiff_eq]; exact hM_star_lower,
    by rw [hdiff_eq]; exact hM_star_upper,
    hP_conf, hpart, hsurf_B⟩

end UniformCellPacking

end Papers.arxiv_2204_06038
