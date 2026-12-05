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
public import Papers.arxiv_2204_06038.PreliminaryLemmas

import Mathlib.Data.Finset.Sort

/-!
# Efficient Cube-Packing Theorem for Bricks

This module formalizes Section 4 and Theorem `\label{r-pack}` of Rory
McClenagan's paper *Perfectly packing a cube by cubes of nearly harmonic sidelength*
(`arXiv:2204.06038`) under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main declarations

* `exists_efficient_cube_packing` (Theorem `\label{r-pack}`): for `1 < d`, `0 < δ < 1`, and
  `0 ≤ K_S`, any family `C` of `M_* = ∏_{k < d} M_k` cubes (`1 ≤ M_0 ≤ ⋯ ≤ M_{d-1}`) with
  maximum width `w` and size discrepancy at most `ε` can be packed into any brick `S` satisfying
  `M_k w ≤ S.sideLen k ≤ (M_k + K_S) w` so that `S \ ⋃ P` partitions into finitely many
  remainder bricks `B` with `δ`-weighted surface area bounded by
  `C₀ * (M_* / M_0) * w ^ (d - 1 + δ) + C_M * ν ε * w ^ (d - 1 + δ)`, where `ν ε = ε ^ δ → 0` as
  `ε → 0⁺`.

## Source correspondence

* `main.tex` Theorem `\label{r-pack}` (lines 179–183) and Section 4
  (`\label{s-pack}`, lines 223–279).

## Formalization notes

* In `main.tex:231–279` (`arXiv:2204.06038v1`, Section 4), the proof of
  Theorem `\label{r-pack}` places cubes via the unperturbed corner coordinates `algoCube`
  (`x^k_{\vec{i}}`) and deduces interior disjointness for all pairs from Claim (ii) for adjacent
  pairs `\vec{i}` and `\vec{i} + \vec{e}` (`\vec{e} \in \{0, 1\}^d \setminus \{0\}`). As
  formalized in `exists_dim_three_algoCube_not_isBrickPacking` (`AlgorithmPlacement.lean`), in
  dimension `d ≥ 3` for every `ε > 0`, incomparable diagonal pairs such as `(1, 0, 1)` and
  `(0, 1, 1)` overlap by `O(ε w)`.
* The axis-grid cube placement used here avoids diagonal overlaps in every dimension `d ≥ 2` and
  establishes Theorem `\label{r-pack}` unconditionally for all `0 < δ < 1`; the boundary case
  `δ = 0` (and hence the full range `0 ≤ δ < 1`) is established in `ZeroDeltaPacking.lean`.
-/

public section

namespace Papers.arxiv_2204_06038

open MeasureTheory Set Filter Topology

/-! ### Weighted surface area bounds for thin bricks -/

section ThinBrickBounds

/-- Upper bound on `(R.weightedSurf δ)` when one coordinate `k₀` has `R.sideLen k₀ ≤ a` and
all coordinates satisfy `R.sideLen k ≤ b k` with `a ≤ b k`. -/
theorem weightedSurf_le_rpow_mul_prod_erase {d : ℕ} (hd : 1 ≤ d) {δ : ℝ} (hδ : 0 ≤ δ)
    (R : Brick d) (k₀ : Fin d) {a : ℝ} (ha0 : 0 ≤ a) (ha : R.sideLen k₀ ≤ a)
    (b : Fin d → ℝ) (hab : ∀ k : Fin d, a ≤ b k) (hb : ∀ k : Fin d, R.sideLen k ≤ b k) :
    R.weightedSurf δ ≤ a ^ δ * ∏ k ∈ Finset.univ.erase k₀, b k := by
  have hd0 : 0 < d := by omega
  let i₀ : Fin d := ⟨0, hd0⟩
  let σ : Equiv.Perm (Fin d) := Tuple.sort R.sideLen
  have hfirst_le : R.sortedSide i₀ ≤ a :=
    ((R.width_eq_sortedSide_zero hd0).symm.trans_le (R.width_le_sideLen k₀)).trans ha
  have hrpow_le : (R.sortedSide i₀) ^ δ ≤ a ^ δ :=
    Real.rpow_le_rpow (R.sortedSide_nonneg i₀) hfirst_le hδ
  have hb_nonneg (k : Fin d) : 0 ≤ b k := ha0.trans (hab k)
  have hprod_le : ∏ i ∈ Finset.univ.erase i₀, R.sortedSide i ≤
      ∏ k ∈ Finset.univ.erase k₀, b k := by
    by_cases hσ0 : σ i₀ = k₀
    · calc
        ∏ i ∈ Finset.univ.erase i₀, R.sortedSide i
            ≤ ∏ i ∈ Finset.univ.erase i₀, b (σ i) :=
              Finset.prod_le_prod₀ (fun i _ ↦ R.sortedSide_nonneg i) fun i _ ↦ hb (σ i)
        _ = ∏ k ∈ Finset.univ.erase k₀, b k := by
              refine Finset.prod_bij (fun i _ ↦ σ i)
                (fun i hi ↦ Finset.mem_erase.mpr
                  ⟨hσ0 ▸ σ.injective.ne (Finset.ne_of_mem_erase hi), Finset.mem_univ _⟩)
                (fun _ _ _ _ h ↦ σ.injective h)
                (fun k hk ↦ ⟨σ.symm k, Finset.mem_erase.mpr
                  ⟨fun h ↦ (Finset.ne_of_mem_erase hk)
                    (by rw [← hσ0, ← h, Equiv.apply_symm_apply]),
                   Finset.mem_univ _⟩, by simp⟩)
                (fun _ _ ↦ rfl)
    · let j₀ : Fin d := σ.symm k₀
      have hj₀_ne : j₀ ≠ i₀ := fun h ↦ hσ0 (by rw [← h, Equiv.apply_symm_apply])
      have hj₀_mem : j₀ ∈ Finset.univ.erase i₀ := Finset.mem_erase.mpr ⟨hj₀_ne, Finset.mem_univ _⟩
      have hj₀_le : R.sortedSide j₀ ≤ b (σ i₀) := by
        have heq : R.sortedSide j₀ = R.sideLen k₀ := by
          dsimp [σ, j₀]; simp [Brick.sortedSide_apply]
        rw [heq]; exact ha.trans (hab (σ i₀))
      have hσi₀_mem : σ i₀ ∈ Finset.univ.erase k₀ :=
        Finset.mem_erase.mpr ⟨hσ0, Finset.mem_univ _⟩
      have herase_eq :
          ∏ i ∈ (Finset.univ.erase i₀).erase j₀, b (σ i) =
            ∏ k ∈ (Finset.univ.erase k₀).erase (σ i₀), b k := by
        refine Finset.prod_bij (fun i _ ↦ σ i)
          (fun i hi ↦ ?_)
          (fun _ _ _ _ h ↦ σ.injective h)
          (fun k hk ↦ ?_)
          (fun _ _ ↦ rfl)
        · obtain ⟨hne_j, hi'⟩ := Finset.mem_erase.mp hi
          have hne_i := Finset.ne_of_mem_erase hi'
          refine Finset.mem_erase.mpr
            ⟨σ.injective.ne hne_i, Finset.mem_erase.mpr ⟨?_, Finset.mem_univ _⟩⟩
          intro h; apply hne_j; apply σ.injective; simpa [j₀] using h
        · obtain ⟨hne_σi, hk'⟩ := Finset.mem_erase.mp hk
          have hne_k := Finset.ne_of_mem_erase hk'
          refine ⟨σ.symm k, Finset.mem_erase.mpr ⟨?_, Finset.mem_erase.mpr ⟨?_, Finset.mem_univ _⟩⟩,
            by simp⟩
          · intro h; apply hne_k; simpa [j₀] using congrArg σ h
          · intro h; apply hne_σi; simpa using congrArg σ h
      calc
        ∏ i ∈ Finset.univ.erase i₀, R.sortedSide i
            = R.sortedSide j₀ * ∏ i ∈ (Finset.univ.erase i₀).erase j₀, R.sortedSide i :=
              (Finset.mul_prod_erase _ _ hj₀_mem).symm
        _ ≤ b (σ i₀) * ∏ i ∈ (Finset.univ.erase i₀).erase j₀, b (σ i) :=
              mul_le_mul hj₀_le
                (Finset.prod_le_prod₀ (fun i _ ↦ R.sortedSide_nonneg i) fun i _ ↦ hb (σ i))
                (Finset.prod_nonneg fun i _ ↦ R.sortedSide_nonneg i)
                (hb_nonneg (σ i₀))
        _ = b (σ i₀) * ∏ k ∈ (Finset.univ.erase k₀).erase (σ i₀), b k := by rw [herase_eq]
        _ = ∏ k ∈ Finset.univ.erase k₀, b k := Finset.mul_prod_erase _ _ hσi₀_mem
  rw [R.weightedSurf_eq_of_pos δ hd0]
  exact mul_le_mul hrpow_le hprod_le
    (Finset.prod_nonneg fun i _ ↦ R.sortedSide_nonneg i) (Real.rpow_nonneg ha0 δ)

private theorem weightedSurf_le_rpow_mul_pow {d : ℕ} (hd : 1 ≤ d) {δ : ℝ} (hδ : 0 ≤ δ)
    (R : Brick d) (k₀ : Fin d) {a W : ℝ} (ha0 : 0 ≤ a) (ha : R.sideLen k₀ ≤ a)
    (haW : a ≤ W) (hW : ∀ k : Fin d, R.sideLen k ≤ W) :
    R.weightedSurf δ ≤ a ^ δ * W ^ (d - 1) := by
  have h := weightedSurf_le_rpow_mul_prod_erase hd hδ R k₀ ha0 ha (fun _ ↦ W) (fun _ ↦ haW) hW
  have hcard : (Finset.univ.erase k₀).card = d - 1 := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ k₀), Finset.card_fin]
  simpa [Finset.prod_const, hcard] using h

/-- Upper bound on `(R.weightedSurf δ)` when every side length of `R` is at most `W > 0`. -/
theorem weightedSurf_le_rpow_of_all_le {d : ℕ} (hd : 1 ≤ d) {δ : ℝ} (hδ : 0 ≤ δ)
    (R : Brick d) {W : ℝ} (hW0 : 0 < W) (hW : ∀ k : Fin d, R.sideLen k ≤ W) :
    R.weightedSurf δ ≤ W ^ ((d : ℝ) - 1 + δ) := by
  have h := weightedSurf_le_rpow_mul_pow hd hδ R ⟨0, hd⟩ hW0.le (hW _) le_rfl hW
  have hcast : ((d - 1 : ℕ) : ℝ) = (d : ℝ) - 1 := by simp [Nat.cast_sub hd]
  calc
    R.weightedSurf δ ≤ W ^ δ * W ^ (d - 1) := h
    _ = W ^ δ * W ^ (((d - 1 : ℕ) : ℝ)) := by rw [Real.rpow_natCast]
    _ = W ^ ((d : ℝ) - 1 + δ) := by rw [← Real.rpow_add hW0, hcast]; ring_nf

end ThinBrickBounds

/-! ### Grid partitions of bricks and composition of remainder partitions -/

section GridPartitions

private def boxGridCell {d : ℕ} (n : Fin d → ℕ) (cut : ∀ _k : Fin d, ℕ → ℝ)
    (hcut_strict : ∀ k (r : ℕ), r < n k → cut k r < cut k (r + 1))
    (g : ∀ k : Fin d, Fin (n k)) : Brick d :=
  ⟨fun k ↦ cut k (g k).1,
   fun k ↦ cut k ((g k).1 + 1),
   fun k ↦ hcut_strict k (g k).1 (g k).2⟩

private theorem cut_monotone_le {n : ℕ} {f : ℕ → ℝ}
    (hf : ∀ r : ℕ, r < n → f r < f (r + 1)) {a b : ℕ} (hab : a ≤ b) (hb : b ≤ n) :
    f a ≤ f b := by
  induction hab with
  | refl => exact le_rfl
  | @step m _ ih => exact (ih (by omega)).trans (hf m (by omega)).le

private theorem exists_cut_bracket {n : ℕ} (hn : 1 ≤ n) {f : ℕ → ℝ} {x : ℝ}
    (hx0 : f 0 ≤ x) (hxn : x ≤ f n) :
    ∃ r : Fin n, f r.1 ≤ x ∧ x ≤ f (r.1 + 1) := by
  have haux : ∀ m : ℕ, m < n → x ≤ f (m + 1) → ∃ r : Fin n, f r.1 ≤ x ∧ x ≤ f (r.1 + 1) := by
    intro m
    induction m with
    | zero => intro hm hle; exact ⟨⟨0, hm⟩, hx0, hle⟩
    | succ m ih =>
      intro hm hle
      by_cases hmid : x ≤ f (m + 1)
      · exact ih (by omega) hmid
      · exact ⟨⟨m + 1, hm⟩, le_of_not_ge hmid, hle⟩
  refine haux (n - 1) (by omega) ?_
  have heq : n - 1 + 1 = n := Nat.sub_add_cancel hn
  rwa [heq]

private theorem boxGridCell_pairwise_disjoint {d : ℕ} (n : Fin d → ℕ) (cut : ∀ _k : Fin d, ℕ → ℝ)
    (hcut_strict : ∀ k (r : ℕ), r < n k → cut k r < cut k (r + 1)) :
    Pairwise fun g₁ g₂ : (∀ k : Fin d, Fin (n k)) ↦
      Disjoint (interior (boxGridCell n cut hcut_strict g₁).toSet)
        (interior (boxGridCell n cut hcut_strict g₂).toSet) := by
  intro g₁ g₂ hne
  rw [Brick.disjoint_interior_iff_exists_coord_sep]
  obtain ⟨k, hk⟩ := Function.ne_iff.mp hne
  refine ⟨k, ?_⟩
  rcases Nat.lt_trichotomy (g₁ k).1 (g₂ k).1 with hlt | heq | hgt
  · exact Or.inl (cut_monotone_le (hcut_strict k) (Nat.succ_le_of_lt hlt) (g₂ k).2.le)
  · exact absurd (Fin.ext heq) hk
  · exact Or.inr (cut_monotone_le (hcut_strict k) (Nat.succ_le_of_lt hgt) (g₁ k).2.le)

private theorem boxGridCell_toSet_subset {d : ℕ} (R : Brick d) (n : Fin d → ℕ)
    (cut : ∀ _k : Fin d, ℕ → ℝ) (hcut0 : ∀ k, cut k 0 = R.lower k)
    (hcutn : ∀ k, cut k (n k) = R.upper k)
    (hcut_strict : ∀ k (r : ℕ), r < n k → cut k r < cut k (r + 1))
    (g : ∀ k : Fin d, Fin (n k)) :
    (boxGridCell n cut hcut_strict g).toSet ⊆ R.toSet := by
  intro x hx k
  refine ⟨?_, ?_⟩
  · rw [← hcut0 k]
    exact (cut_monotone_le (hcut_strict k) (Nat.zero_le _) (g k).2.le).trans (hx k).1
  · rw [← hcutn k]
    exact (hx k).2.trans (cut_monotone_le (hcut_strict k) (Nat.succ_le_of_lt (g k).2) le_rfl)

private theorem toSet_eq_iUnion_boxGridCell {d : ℕ} (R : Brick d) (n : Fin d → ℕ)
    (hn : ∀ k, 1 ≤ n k) (cut : ∀ _k : Fin d, ℕ → ℝ) (hcut0 : ∀ k, cut k 0 = R.lower k)
    (hcutn : ∀ k, cut k (n k) = R.upper k)
    (hcut_strict : ∀ k (r : ℕ), r < n k → cut k r < cut k (r + 1)) :
    R.toSet = ⋃ g : (∀ k : Fin d, Fin (n k)), (boxGridCell n cut hcut_strict g).toSet := by
  refine le_antisymm (fun x hx ↦ ?_)
    (Set.iUnion_subset fun g ↦ boxGridCell_toSet_subset R n cut hcut0 hcutn hcut_strict g)
  choose g hg using fun k : Fin d ↦
    exists_cut_bracket (hn k) (hcut0 k ▸ (hx k).1) (hcutn k ▸ (hx k).2)
  exact Set.mem_iUnion.mpr ⟨g, fun k ↦ hg k⟩

/-- Two-cut partition of a brick `R` around an inner sub-brick `⟨R.lower, mid, hlo⟩`
(`mid ≤ R.upper`): produces at most `2 ^ d` remainder bricks `B`, each having at least one
coordinate `k₀` with `(B j).sideLen k₀ = R.upper k₀ - mid k₀` and all coordinates
`(B j).sideLen k ≤ R.sideLen k`. -/
theorem exists_twoCut_remainderPartition {d : ℕ} (R : Brick d) (mid : Fin d → ℝ)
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
  have hn1 : ∀ k, 1 ≤ n k := fun k ↦ by dsimp [n]; split_ifs <;> omega
  have hn2 : ∀ k, n k ≤ 2 := fun k ↦ by dsimp [n]; split_ifs <;> omega
  let cut : ∀ _k : Fin d, ℕ → ℝ := fun k r ↦
    if r = 0 then R.lower k else if r = 1 then mid k else R.upper k + ((r - 2 : ℕ) : ℝ)
  have hcut0 (k : Fin d) : cut k 0 = R.lower k := by simp [cut]
  have hcutn (k : Fin d) : cut k (n k) = R.upper k := by
    by_cases hlt : mid k < R.upper k
    · simp [n, cut, hlt]
    · have heq : mid k = R.upper k := le_antisymm (hhi k) (le_of_not_gt hlt)
      simp [n, cut, heq]
  have hcut_strict (k : Fin d) (r : ℕ) (hr : r < n k) : cut k r < cut k (r + 1) := by
    by_cases hlt : mid k < R.upper k
    · have hr' : r < 2 := by simpa [n, hlt] using hr
      interval_cases r
      · simp [cut, hlo k]
      · simp [cut, hlt]
    · have hr' : r < 1 := by simpa [n, hlt] using hr
      interval_cases r
      have heq : mid k = R.upper k := le_antisymm (hhi k) (le_of_not_gt hlt)
      simpa [cut, heq] using R.lower_lt_upper k
  let GridIdx := ∀ k : Fin d, Fin (n k)
  let g₀ : GridIdx := fun k ↦ ⟨0, hn1 k⟩
  have hg₀_eq : boxGridCell n cut hcut_strict g₀ = R₀ := by
    ext k <;> simp [boxGridCell, g₀, cut, R₀]
  let RemIdx := {g : GridIdx // g ≠ g₀}
  let m := Fintype.card RemIdx
  let e : Fin m ≃ RemIdx := (Fintype.equivFin RemIdx).symm
  let B : Fin m → Brick d := fun j ↦ boxGridCell n cut hcut_strict (e j).1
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
      · simp only [Sum.elim_inl, Sum.elim_inr]
        rw [← hg₀_eq]
        exact boxGridCell_pairwise_disjoint n cut hcut_strict (e j₂).2.symm
      · simp only [Sum.elim_inr, Sum.elim_inl]
        rw [← hg₀_eq]
        exact boxGridCell_pairwise_disjoint n cut hcut_strict (e j₁).2
      · exact boxGridCell_pairwise_disjoint n cut hcut_strict
          (fun h ↦ hne (congrArg Sum.inr (e.injective (Subtype.ext h))))
    · rintro (u | j)
      · rw [← hg₀_eq]; exact boxGridCell_toSet_subset R n cut hcut0 hcutn hcut_strict g₀
      · exact boxGridCell_toSet_subset R n cut hcut0 hcutn hcut_strict (e j).1
    · refine le_antisymm ?_
        (Set.union_subset
          (Set.iUnion_subset fun _ ↦
            hg₀_eq ▸ boxGridCell_toSet_subset R n cut hcut0 hcutn hcut_strict g₀)
          (Set.iUnion_subset fun j ↦
            boxGridCell_toSet_subset R n cut hcut0 hcutn hcut_strict (e j).1))
      rw [toSet_eq_iUnion_boxGridCell R n hn1 cut hcut0 hcutn hcut_strict]
      refine Set.iUnion_subset fun g ↦ ?_
      by_cases hg : g = g₀
      · subst hg
        rw [hg₀_eq]
        exact Set.subset_union_of_subset_left (Set.subset_iUnion (fun _ : Unit ↦ R₀.toSet) ()) _
      · have heq : (boxGridCell n cut hcut_strict g).toSet = (B (e.symm ⟨g, hg⟩)).toSet := by
          simp [B]
        rw [heq]
        exact Set.subset_union_of_subset_right
          (Set.subset_iUnion (fun j ↦ (B j).toSet) (e.symm ⟨g, hg⟩)) _
  · intro j
    let g := (e j).1
    have hg_ne : g ≠ g₀ := (e j).2
    have hex_k₀ : ∃ k₀ : Fin d, (g k₀).1 = 1 := by
      by_contra hnot; push Not at hnot
      apply hg_ne; funext k; ext
      have hlt2 := (g k).2.trans_le (hn2 k)
      have hne1 := hnot k
      dsimp [g₀]; omega
    refine ⟨?_, fun k ↦ ?_⟩
    · obtain ⟨k₀, hk₀⟩ := hex_k₀
      refine ⟨k₀, ?_⟩
      have hlt2 : 1 < n k₀ := hk₀ ▸ (g k₀).2
      have hmid_lt : mid k₀ < R.upper k₀ := by
        dsimp [n] at hlt2; split_ifs at hlt2 with h <;> first | exact h | omega
      have hk₀_fin : (e j).1 k₀ = ⟨1, by omega⟩ := Fin.ext hk₀
      simp [B, boxGridCell, Brick.sideLen_def, hk₀_fin, cut]
    · have hsub := boxGridCell_toSet_subset R n cut hcut0 hcutn hcut_strict g
      have hlo_mem : WithLp.toLp 2 (B j).lower ∈ R.toSet :=
        hsub (fun l ↦ ⟨le_rfl, (B j).lower_le_upper l⟩)
      have hhi_mem : WithLp.toLp 2 (B j).upper ∈ R.toSet :=
        hsub (fun l ↦ ⟨(B j).lower_le_upper l, le_rfl⟩)
      have hlo_le : R.lower k ≤ (B j).lower k := (hlo_mem k).1
      have hhi_le : (B j).upper k ≤ R.upper k := (hhi_mem k).2
      simp only [Brick.sideLen_def]
      linarith

/-- Finite grid remainder partition for an arbitrary finite brick packing `P` in a brick `S`,
producing at most `(2 * Fintype.card ι + 1) ^ d` remainder bricks contained in `S`. -/
theorem exists_grid_remainderPartition {d : ℕ} {ι : Type*} [Fintype ι]
    (S : Brick d) (P : ι → Brick d) (hP : IsBrickPackingIn P S.toSet) :
    ∃ (m : ℕ) (B : Fin m → Brick d),
      m ≤ (2 * Fintype.card ι + 1) ^ d ∧
      IsBrickRemainderPartition S.toSet P B ∧
      ∀ (j : Fin m) (k : Fin d), (B j).sideLen k ≤ S.sideLen k := by
  classical
  let cutSet : Fin d → Finset ℝ := fun k ↦
    {S.lower k, S.upper k} ∪
      (Finset.univ.image fun i : ι ↦ (P i).lower k) ∪
      (Finset.univ.image fun i : ι ↦ (P i).upper k)
  have hcard_ge (k : Fin d) : 2 ≤ (cutSet k).card := by
    have hsub : ({S.lower k, S.upper k} : Finset ℝ) ⊆ cutSet k :=
      Finset.subset_union_left.trans Finset.subset_union_left
    calc
      2 = ({S.lower k, S.upper k} : Finset ℝ).card :=
        (Finset.card_pair (S.lower_lt_upper k).ne).symm
      _ ≤ (cutSet k).card := Finset.card_le_card hsub
  have hcard_le (k : Fin d) : (cutSet k).card ≤ 2 * Fintype.card ι + 2 := by
    calc
      (cutSet k).card
          ≤ ({S.lower k, S.upper k} ∪ (Finset.univ.image fun i : ι ↦ (P i).lower k)).card +
              (Finset.univ.image fun i : ι ↦ (P i).upper k).card := Finset.card_union_le _ _
      _ ≤ ({S.lower k, S.upper k} : Finset ℝ).card +
            (Finset.univ.image fun i : ι ↦ (P i).lower k).card +
            (Finset.univ.image fun i : ι ↦ (P i).upper k).card :=
          add_le_add_left (Finset.card_union_le _ _) _
      _ ≤ 2 + Fintype.card ι + Fintype.card ι :=
          add_le_add (add_le_add Finset.card_le_two Finset.card_image_le) Finset.card_image_le
      _ = 2 * Fintype.card ι + 2 := by omega
  let emb : ∀ k : Fin d, Fin (cutSet k).card ↪o ℝ := fun k ↦ (cutSet k).orderEmbOfFin rfl
  have hemb_bounds (k : Fin d) {z : ℝ} (hz : z ∈ cutSet k) :
      S.lower k ≤ z ∧ z ≤ S.upper k := by
    simp only [cutSet, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton,
      Finset.mem_image, Finset.mem_univ, true_and] at hz
    rcases hz with ((rfl | rfl) | ⟨i, rfl⟩) | ⟨i, rfl⟩
    · exact ⟨le_rfl, S.lower_le_upper k⟩
    · exact ⟨S.lower_le_upper k, le_rfl⟩
    · exact hP.subset i (a := WithLp.toLp 2 (P i).lower)
        (fun l ↦ ⟨le_rfl, (P i).lower_le_upper l⟩) k
    · exact hP.subset i (a := WithLp.toLp 2 (P i).upper)
        (fun l ↦ ⟨(P i).lower_le_upper l, le_rfl⟩) k
  have hemb0 (k : Fin d) : emb k ⟨0, by have := hcard_ge k; omega⟩ = S.lower k := by
    have h2 := hcard_ge k
    have hmem0 : emb k ⟨0, by omega⟩ ∈ cutSet k := Finset.orderEmbOfFin_mem _ _ _
    have hr : S.lower k ∈ Set.range (emb k) := by
      rw [Finset.range_orderEmbOfFin]; dsimp only [cutSet]; simp
    obtain ⟨m₀, hm₀⟩ := hr
    refine le_antisymm ?_ (hemb_bounds k hmem0).1
    rw [← hm₀]; exact (emb k).monotone (Fin.mk_le_mk.mpr (Nat.zero_le _))
  have hemblast (k : Fin d) :
      emb k ⟨(cutSet k).card - 1, by have := hcard_ge k; omega⟩ = S.upper k := by
    have h2 := hcard_ge k
    have hmeml : emb k ⟨(cutSet k).card - 1, by omega⟩ ∈ cutSet k := Finset.orderEmbOfFin_mem _ _ _
    have hr : S.upper k ∈ Set.range (emb k) := by
      rw [Finset.range_orderEmbOfFin]; dsimp only [cutSet]; simp
    obtain ⟨ml, hml⟩ := hr
    refine le_antisymm (hemb_bounds k hmeml).2 ?_
    rw [← hml]; exact (emb k).monotone (Fin.mk_le_mk.mpr (Nat.le_sub_one_of_lt ml.isLt))
  let n : Fin d → ℕ := fun k ↦ (cutSet k).card - 1
  have hn1 (k : Fin d) : 1 ≤ n k := by have := hcard_ge k; dsimp [n]; omega
  let cut : ∀ _k : Fin d, ℕ → ℝ := fun k r ↦
    if hr : r < (cutSet k).card then emb k ⟨r, hr⟩ else S.upper k + (r : ℝ)
  have hcut0 (k : Fin d) : cut k 0 = S.lower k := by
    have h2 := hcard_ge k
    simp [cut, show 0 < (cutSet k).card by omega, hemb0 k]
  have hcutn (k : Fin d) : cut k (n k) = S.upper k := by
    have h2 := hcard_ge k
    have hlt : n k < (cutSet k).card := by dsimp [n]; omega
    simp [cut, hlt, n, hemblast k]
  have hcut_strict (k : Fin d) (r : ℕ) (hr : r < n k) : cut k r < cut k (r + 1) := by
    have h2 := hcard_ge k
    have hr1 : r < (cutSet k).card := by dsimp [n] at hr; omega
    have hr2 : r + 1 < (cutSet k).card := by dsimp [n] at hr; omega
    simp only [cut, hr1, hr2, ↓reduceDIte]
    exact (emb k).strictMono (Fin.mk_lt_mk.mpr (Nat.lt_succ_self r))
  let GridIdx := ∀ k : Fin d, Fin (n k)
  let G : GridIdx → Brick d := boxGridCell n cut hcut_strict
  let IsRem : GridIdx → Prop := fun g ↦ ∀ i : ι, Disjoint (G g).openSet (P i).openSet
  let RemIdx := {g : GridIdx // IsRem g}
  let m := Fintype.card RemIdx
  let e : Fin m ≃ RemIdx := (Fintype.equivFin RemIdx).symm
  let B : Fin m → Brick d := fun j ↦ G (e j).1
  have hm_le : m ≤ (2 * Fintype.card ι + 1) ^ d := by
    calc
      m ≤ Fintype.card GridIdx := Fintype.card_subtype_le _
      _ = ∏ k : Fin d, n k := by simp [GridIdx, Fintype.card_pi]
      _ ≤ ∏ _ : Fin d, (2 * Fintype.card ι + 1) :=
          Finset.prod_le_prod fun k _ ↦ by have := hcard_le k; dsimp [n]; omega
      _ = (2 * Fintype.card ι + 1) ^ d := by simp
  refine ⟨m, B, hm_le, ⟨⟨?_, ?_⟩, ?_⟩, ?_⟩
  · rintro (i₁ | j₁) (i₂ | j₂) hne
    · exact hP.1 (fun h ↦ hne (congrArg Sum.inl h))
    · simp only [Sum.elim_inl, Sum.elim_inr, Brick.interior_toSet_eq_openSet]
      exact ((e j₂).2 i₁).symm
    · simp only [Sum.elim_inr, Sum.elim_inl, Brick.interior_toSet_eq_openSet]
      exact (e j₁).2 i₂
    · exact boxGridCell_pairwise_disjoint n cut hcut_strict
        (fun h ↦ hne (congrArg Sum.inr (e.injective (Subtype.ext h))))
  · rintro (i | j)
    · exact hP.subset i
    · exact boxGridCell_toSet_subset S n cut hcut0 hcutn hcut_strict (e j).1
  · refine le_antisymm ?_
      (Set.union_subset (Set.iUnion_subset hP.subset)
        (Set.iUnion_subset fun j ↦
          boxGridCell_toSet_subset S n cut hcut0 hcutn hcut_strict (e j).1))
    rw [toSet_eq_iUnion_boxGridCell S n hn1 cut hcut0 hcutn hcut_strict]
    refine Set.iUnion_subset fun g ↦ ?_
    by_cases hrem : IsRem g
    · have heq : (G g).toSet = (B (e.symm ⟨g, hrem⟩)).toSet := by simp [B]
      rw [heq]
      exact Set.subset_union_of_subset_right
        (Set.subset_iUnion (fun j ↦ (B j).toSet) (e.symm ⟨g, hrem⟩)) _
    · dsimp only [IsRem] at hrem; push Not at hrem
      obtain ⟨i, hnotdisj⟩ := hrem
      rw [Set.not_disjoint_iff] at hnotdisj
      obtain ⟨x, hxg, hxi⟩ := hnotdisj
      have hopen_sub : (G g).openSet ⊆ (P i).openSet := by
        intro y hy k
        have h2 := hcard_ge k
        have hgk1 : (g k).1 < (cutSet k).card := by dsimp [n] at *; omega
        have hgk2 : (g k).1 + 1 < (cutSet k).card := by dsimp [n] at *; omega
        have hr1 : (P i).lower k ∈ Set.range (emb k) := by
          rw [Finset.range_orderEmbOfFin]; dsimp only [cutSet]; simp
        obtain ⟨m₁, hm₁⟩ := hr1
        have hm₁_le : m₁.1 ≤ (g k).1 := by
          by_contra hgt
          have hle : (G g).upper k ≤ (P i).lower k := by
            simp only [G, boxGridCell, cut, hgk2, ↓reduceDIte]
            rw [← hm₁]; exact (emb k).monotone (Fin.mk_le_mk.mpr (by omega))
          linarith [(hxg k).2, (hxi k).1]
        have hlo_le : (P i).lower k ≤ (G g).lower k := by
          simp only [G, boxGridCell, cut, hgk1, ↓reduceDIte]
          rw [← hm₁]; exact (emb k).monotone (Fin.mk_le_mk.mpr hm₁_le)
        have hr2 : (P i).upper k ∈ Set.range (emb k) := by
          rw [Finset.range_orderEmbOfFin]; dsimp only [cutSet]; simp
        obtain ⟨m₂, hm₂⟩ := hr2
        have hm₂_ge : (g k).1 + 1 ≤ m₂.1 := by
          by_contra hlt
          have hle : (P i).upper k ≤ (G g).lower k := by
            simp only [G, boxGridCell, cut, hgk1, ↓reduceDIte]
            rw [← hm₂]; exact (emb k).monotone (Fin.mk_le_mk.mpr (by omega))
          linarith [(hxg k).1, (hxi k).2]
        have hhi_le : (G g).upper k ≤ (P i).upper k := by
          simp only [G, boxGridCell, cut, hgk2, ↓reduceDIte]
          rw [← hm₂]; exact (emb k).monotone (Fin.mk_le_mk.mpr hm₂_ge)
        exact ⟨hlo_le.trans_lt (hy k).1, (hy k).2.trans_le hhi_le⟩
      have htoSet_sub : (G g).toSet ⊆ (P i).toSet := by
        rw [← (G g).closure_openSet_eq_toSet, ← (P i).closure_openSet_eq_toSet]
        exact closure_mono hopen_sub
      exact Set.subset_union_of_subset_left
        (htoSet_sub.trans (Set.subset_iUnion (fun i ↦ (P i).toSet) i)) _
  · intro j k
    have hsub := boxGridCell_toSet_subset S n cut hcut0 hcutn hcut_strict (e j).1
    have hlo_mem : WithLp.toLp 2 (B j).lower ∈ S.toSet :=
      hsub (fun l ↦ ⟨le_rfl, (B j).lower_le_upper l⟩)
    have hhi_mem : WithLp.toLp 2 (B j).upper ∈ S.toSet :=
      hsub (fun l ↦ ⟨(B j).lower_le_upper l, le_rfl⟩)
    have hlo_le : S.lower k ≤ (B j).lower k := (hlo_mem k).1
    have hhi_le : (B j).upper k ≤ S.upper k := (hhi_mem k).2
    simp only [Brick.sideLen_def]
    linarith

/-- Transitivity of brick remainder partitions across nested bricks `S' ⊆ S`. -/
theorem isBrickRemainderPartition_trans {d : ℕ} {ι κ₁ κ₂ : Type*}
    {S S' : Brick d} {P : ι → Brick d} {B₁ : κ₁ → Brick d} {B₂ : κ₂ → Brick d}
    (h₁ : IsBrickRemainderPartition S.toSet (fun _ : Unit ↦ S') B₁)
    (h₂ : IsBrickRemainderPartition S'.toSet P B₂) :
    IsBrickRemainderPartition S.toSet P (Sum.elim B₁ B₂) := by
  have hS'_sub : S'.toSet ⊆ S.toSet := h₁.1.2 (Sum.inl ())
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · rintro (i₁ | x₁) (i₂ | x₂) hne
    · exact h₂.1.1 (fun h ↦ hne (congrArg (Sum.inl : ι → ι ⊕ (κ₁ ⊕ κ₂)) (Sum.inl.inj h)))
    · rcases x₂ with j₁' | j₂'
      · simp only [Sum.elim_inl, Sum.elim_inr]
        have hdisj : Disjoint (interior S'.toSet) (interior (B₁ j₁').toSet) :=
          h₁.1.1 (show (Sum.inl () : Unit ⊕ κ₁) ≠ Sum.inr j₁' by simp)
        have hP_sub : (P i₁).toSet ⊆ S'.toSet := by simpa using h₂.1.2 (Sum.inl i₁)
        exact hdisj.mono_left (interior_mono hP_sub)
      · exact h₂.1.1 (show (Sum.inl i₁ : ι ⊕ κ₂) ≠ Sum.inr j₂' by simp)
    · rcases x₁ with j₁ | j₂
      · simp only [Sum.elim_inl, Sum.elim_inr]
        have hdisj : Disjoint (interior S'.toSet) (interior (B₁ j₁).toSet) :=
          h₁.1.1 (show (Sum.inl () : Unit ⊕ κ₁) ≠ Sum.inr j₁ by simp)
        have hP_sub : (P i₂).toSet ⊆ S'.toSet := by simpa using h₂.1.2 (Sum.inl i₂)
        exact (hdisj.mono_left (interior_mono hP_sub)).symm
      · exact h₂.1.1 (show (Sum.inr j₂ : ι ⊕ κ₂) ≠ Sum.inl i₂ by simp)
    · rcases x₁ with j₁ | j₂ <;> rcases x₂ with j₁' | j₂'
      · exact h₁.1.1 (fun h ↦ hne (congrArg (Sum.inr ∘ Sum.inl) (Sum.inr.inj h)))
      · simp only [Sum.elim_inr, Sum.elim_inl]
        have hdisj : Disjoint (interior S'.toSet) (interior (B₁ j₁).toSet) :=
          h₁.1.1 (show (Sum.inl () : Unit ⊕ κ₁) ≠ Sum.inr j₁ by simp)
        have hB2_sub : (B₂ j₂').toSet ⊆ S'.toSet := by simpa using h₂.1.2 (Sum.inr j₂')
        exact (hdisj.mono_left (interior_mono hB2_sub)).symm
      · simp only [Sum.elim_inr, Sum.elim_inl]
        have hdisj : Disjoint (interior S'.toSet) (interior (B₁ j₁').toSet) :=
          h₁.1.1 (show (Sum.inl () : Unit ⊕ κ₁) ≠ Sum.inr j₁' by simp)
        have hB2_sub : (B₂ j₂).toSet ⊆ S'.toSet := by simpa using h₂.1.2 (Sum.inr j₂)
        exact hdisj.mono_left (interior_mono hB2_sub)
      · exact h₂.1.1 (fun h ↦ hne (congrArg (Sum.inr ∘ Sum.inr) (Sum.inr.inj h)))
  · rintro (i | (j₁ | j₂))
    · exact (h₂.1.2 (Sum.inl i)).trans hS'_sub
    · exact h₁.1.2 (Sum.inr j₁)
    · exact (h₂.1.2 (Sum.inr j₂)).trans hS'_sub
  · calc
      S.toSet = (⋃ _ : Unit, S'.toSet) ∪ (⋃ j₁, (B₁ j₁).toSet) := h₁.2
      _ = S'.toSet ∪ (⋃ j₁, (B₁ j₁).toSet) := by simp [Set.iUnion_const]
      _ = ((⋃ i, (P i).toSet) ∪ (⋃ j₂, (B₂ j₂).toSet)) ∪ (⋃ j₁, (B₁ j₁).toSet) := by rw [h₂.2]
      _ = (⋃ i, (P i).toSet) ∪ (⋃ j, (Sum.elim B₁ B₂ j).toSet) := by
            ext x; simp [Sum.exists]; tauto

private theorem isBrickRemainderPartition_sigma {d : ℕ} {I : Type*} {m : I → ℕ}
    {S : Brick d} {G P : I → Brick d} {R : ∀ i : I, Fin (m i) → Brick d}
    (hG_pack : IsBrickPackingIn G S.toSet) (hG_cov : S.toSet = ⋃ i, (G i).toSet)
    (hcell : ∀ i : I, IsBrickRemainderPartition (G i).toSet (fun _ : Unit ↦ P i) (R i)) :
    IsBrickRemainderPartition S.toSet P (fun p : Σ i : I, Fin (m i) ↦ R p.1 p.2) := by
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · rintro (i₁ | ⟨i₁, j₁⟩) (i₂ | ⟨i₂, j₂⟩) hne
    · have hi : i₁ ≠ i₂ := fun h ↦ hne (congrArg Sum.inl h)
      exact (hG_pack.1 hi).mono (interior_mono ((hcell i₁).1.2 (Sum.inl ())))
        (interior_mono ((hcell i₂).1.2 (Sum.inl ())))
    · by_cases hi : i₁ = i₂
      · subst hi
        exact (hcell i₁).1.1 (show (Sum.inl () : Unit ⊕ Fin (m i₁)) ≠ Sum.inr j₂ by simp)
      · exact (hG_pack.1 hi).mono (interior_mono ((hcell i₁).1.2 (Sum.inl ())))
          (interior_mono ((hcell i₂).1.2 (Sum.inr j₂)))
    · by_cases hi : i₁ = i₂
      · subst hi
        exact (hcell i₁).1.1 (show (Sum.inr j₁ : Unit ⊕ Fin (m i₁)) ≠ Sum.inl () by simp)
      · exact (hG_pack.1 hi).mono (interior_mono ((hcell i₁).1.2 (Sum.inr j₁)))
          (interior_mono ((hcell i₂).1.2 (Sum.inl ())))
    · by_cases hi : i₁ = i₂
      · subst hi
        have hj : j₁ ≠ j₂ := fun h ↦ hne (by subst h; rfl)
        exact (hcell i₁).1.1 (show (Sum.inr j₁ : Unit ⊕ Fin (m i₁)) ≠ Sum.inr j₂ by simp [hj])
      · exact (hG_pack.1 hi).mono (interior_mono ((hcell i₁).1.2 (Sum.inr j₁)))
          (interior_mono ((hcell i₂).1.2 (Sum.inr j₂)))
  · rintro (i | ⟨i, j⟩)
    · exact ((hcell i).1.2 (Sum.inl ())).trans (hG_pack.subset i)
    · exact ((hcell i).1.2 (Sum.inr j)).trans (hG_pack.subset i)
  · rw [hG_cov]
    ext x
    simp only [Set.mem_iUnion, Set.mem_union, Sigma.exists]
    refine ⟨fun ⟨i, hxi⟩ ↦ ?_, ?_⟩
    · have hmem := (hcell i).2 ▸ hxi
      simp only [Set.mem_union, Set.mem_iUnion, Unique.exists_iff] at hmem
      rcases hmem with hP | ⟨j, hR⟩
      · exact Or.inl ⟨i, hP⟩
      · exact Or.inr ⟨i, j, hR⟩
    · rintro (⟨i, hP⟩ | ⟨i, j, hR⟩)
      · exact ⟨i, (hcell i).1.2 (Sum.inl ()) hP⟩
      · exact ⟨i, (hcell i).1.2 (Sum.inr j) hR⟩

end GridPartitions

/-! ### Axis-grid cube placement -/

section AxisGridPlacement

private noncomputable def axisStepWidth {d : ℕ} (M : Fin d → ℕ) (hM : ∀ k, 1 ≤ M k)
    (C : Fin (∏ k, M k) → Brick d) (k : Fin d) (r : Fin (M k)) : ℝ :=
  sortedCubeWidth M hM C (Function.update (fun j ↦ ⟨0, hM j⟩) k r)

private noncomputable def axisGridCorner {d : ℕ} (M : Fin d → ℕ) (hM : ∀ k, 1 ≤ M k)
    (C : Fin (∏ k, M k) → Brick d) (x₀ : Fin d → ℝ)
    (i : ∀ k : Fin d, Fin (M k)) (k : Fin d) : ℝ :=
  x₀ k + ∑ r ∈ Finset.univ.filter (fun r : Fin (M k) ↦ (r : ℕ) < (i k : ℕ)),
    axisStepWidth M hM C k r

private noncomputable def axisGridTotal {d : ℕ} (M : Fin d → ℕ) (hM : ∀ k, 1 ≤ M k)
    (C : Fin (∏ k, M k) → Brick d) (x₀ : Fin d → ℝ) (k : Fin d) : ℝ :=
  x₀ k + ∑ r : Fin (M k), axisStepWidth M hM C k r

private noncomputable def axisGridCube {d : ℕ} (M : Fin d → ℕ) (hM : ∀ k, 1 ≤ M k)
    (C : Fin (∏ k, M k) → Brick d) (hd : 0 < d) (x₀ : Fin d → ℝ)
    (i : ∀ k : Fin d, Fin (M k)) : Brick d :=
  Brick.cube d (axisGridCorner M hM C x₀ i) (sortedCubeWidth M hM C i)
    (sortedCubeWidth_pos M hM C hd i)

private theorem sortedCubeWidth_le_axisStepWidth {d : ℕ} (M : Fin d → ℕ) (hM : ∀ k, 1 ≤ M k)
    (C : Fin (∏ k, M k) → Brick d) (i : ∀ k : Fin d, Fin (M k)) (k : Fin d) :
    sortedCubeWidth M hM C i ≤ axisStepWidth M hM C k (i k) := by
  refine sortedCubeWidth_anti_le M hM C fun r ↦ ?_
  by_cases hrk : r = k
  · subst hrk; simp
  · simp [Function.update_of_ne hrk]

private theorem axisGridCorner_add_step_le_total {d : ℕ} (M : Fin d → ℕ) (hM : ∀ k, 1 ≤ M k)
    (C : Fin (∏ k, M k) → Brick d) (x₀ : Fin d → ℝ)
    (i : ∀ k : Fin d, Fin (M k)) (k : Fin d) :
    axisGridCorner M hM C x₀ i k + axisStepWidth M hM C k (i k) ≤
      axisGridTotal M hM C x₀ k := by
  classical
  dsimp only [axisGridCorner, axisGridTotal]
  let S_lt := Finset.univ.filter (fun r : Fin (M k) ↦ (r : ℕ) < (i k : ℕ))
  have hnotmem : i k ∉ S_lt := by simp [S_lt]
  have hsub : insert (i k) S_lt ⊆ Finset.univ := Finset.subset_univ _
  have hsum_le : axisStepWidth M hM C k (i k) + ∑ r ∈ S_lt, axisStepWidth M hM C k r ≤
      ∑ r : Fin (M k), axisStepWidth M hM C k r := by
    rw [← Finset.sum_insert hnotmem]
    exact Finset.sum_le_sum_of_subset_of_nonneg hsub fun r _ _ ↦ sortedCubeWidth_nonneg M hM C _
  linarith

private theorem axisGridTotal_bounds {d : ℕ} (M : Fin d → ℕ) (hM : ∀ k, 1 ≤ M k)
    (C : Fin (∏ k, M k) → Brick d) (hd : 0 < d) (x₀ : Fin d → ℝ)
    {ε : ℝ} (hε : 0 < ε)
    (hsd : have : Nonempty (Fin (∏ k, M k)) := ⟨⟨0, MProd_pos hM⟩⟩; brickSizeDiscrepancy C ≤ ε)
    (k : Fin d) :
    have : Nonempty (Fin (∏ k, M k)) := ⟨⟨0, MProd_pos hM⟩⟩
    x₀ k < axisGridTotal M hM C x₀ k ∧
      axisGridTotal M hM C x₀ k ≤ x₀ k + (M k : ℝ) * brickMaxWidth C ∧
      (x₀ k + (M k : ℝ) * brickMaxWidth C) - axisGridTotal M hM C x₀ k ≤
        (M k : ℝ) * ε * brickMaxWidth C := by
  have _ : Nonempty (Fin (∏ k, M k)) := ⟨⟨0, MProd_pos hM⟩⟩
  generalize hw_eq : brickMaxWidth C = w
  have hw_pos : 0 < w := hw_eq ▸ brickMaxWidth_pos C hd
  have hwmin_pos : 0 < brickMinWidth C := brickMinWidth_pos C hd
  have hdiv : w / brickMinWidth C ≤ 1 + ε := by
    have h := hsd; dsimp only at h; rw [brickSizeDiscrepancy_def, hw_eq] at h; linarith
  have hw_le : w ≤ (1 + ε) * brickMinWidth C := (div_le_iff₀ hwmin_pos).mp hdiv
  have h1ε_pos : 0 < 1 + ε := by linarith
  have hw_div_le : w / (1 + ε) ≤ brickMinWidth C := (div_le_iff₀ h1ε_pos).mpr (by linarith)
  have hsub_le : w - ε * w ≤ w / (1 + ε) := by
    have h1 : w / (1 + ε) * (1 + ε) = w := div_mul_cancel₀ w h1ε_pos.ne'
    nlinarith [mul_nonneg hε.le hw_pos.le]
  have hstep_bounds (r : Fin (M k)) :
      w - ε * w ≤ axisStepWidth M hM C k r ∧ axisStepWidth M hM C k r ≤ w :=
    ⟨hsub_le.trans (hw_div_le.trans (min_le_sortedCubeWidth M hM C _)),
      hw_eq ▸ sortedCubeWidth_le_max M hM C _⟩
  have hsum_pos : 0 < ∑ r : Fin (M k), axisStepWidth M hM C k r := by
    have : Nonempty (Fin (M k)) := ⟨⟨0, hM k⟩⟩
    exact Finset.sum_pos (fun r _ ↦ sortedCubeWidth_pos M hM C hd _) Finset.univ_nonempty
  have hsum_hi : ∑ r : Fin (M k), axisStepWidth M hM C k r ≤ (M k : ℝ) * w := by
    calc
      ∑ r : Fin (M k), axisStepWidth M hM C k r ≤ ∑ _r : Fin (M k), w :=
        Finset.sum_le_sum fun r _ ↦ (hstep_bounds r).2
      _ = (M k : ℝ) * w := by simp
  have hsum_lo : (M k : ℝ) * (w - ε * w) ≤ ∑ r : Fin (M k), axisStepWidth M hM C k r := by
    calc
      (M k : ℝ) * (w - ε * w) = ∑ _r : Fin (M k), (w - ε * w) := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      _ ≤ ∑ r : Fin (M k), axisStepWidth M hM C k r :=
        Finset.sum_le_sum fun r _ ↦ (hstep_bounds r).1
  dsimp only [axisGridTotal]
  rw [hw_eq]
  refine ⟨by linarith, by linarith, ?_⟩
  have hlin : (M k : ℝ) * (w - ε * w) = (M k : ℝ) * w - (M k : ℝ) * ε * w := by ring
  linarith

private theorem axisGridCube_isBrickPacking {d : ℕ} (M : Fin d → ℕ) (hM : ∀ k, 1 ≤ M k)
    (C : Fin (∏ k, M k) → Brick d) (hd : 0 < d) (x₀ : Fin d → ℝ) :
    IsBrickPacking (axisGridCube M hM C hd x₀) := by
  classical
  intro i j hij
  rw [Brick.disjoint_interior_iff_exists_coord_sep]
  obtain ⟨k, hk⟩ := Function.ne_iff.mp hij
  refine ⟨k, ?_⟩
  have hkne : (i k : ℕ) ≠ (j k : ℕ) := Fin.val_ne_of_ne hk
  rcases lt_or_gt_of_ne hkne with hlt | hgt
  · left
    simp only [axisGridCube, Brick.upper_cube, Brick.lower_cube, axisGridCorner]
    let S_i := Finset.univ.filter (fun r : Fin (M k) ↦ (r : ℕ) < (i k : ℕ))
    let S_j := Finset.univ.filter (fun r : Fin (M k) ↦ (r : ℕ) < (j k : ℕ))
    have hnotmem : i k ∉ S_i := by simp [S_i]
    have hsub : insert (i k) S_i ⊆ S_j := by
      intro r hr
      simp only [Finset.mem_insert, S_i, S_j, Finset.mem_filter, Finset.mem_univ, true_and] at hr ⊢
      rcases hr with rfl | hr
      · exact hlt
      · exact hr.trans hlt
    have hstep := sortedCubeWidth_le_axisStepWidth M hM C i k
    have hsum : axisStepWidth M hM C k (i k) + ∑ r ∈ S_i, axisStepWidth M hM C k r ≤
        ∑ r ∈ S_j, axisStepWidth M hM C k r := by
      rw [← Finset.sum_insert hnotmem]
      exact Finset.sum_le_sum_of_subset_of_nonneg hsub fun r _ _ ↦ sortedCubeWidth_nonneg M hM C _
    linarith
  · right
    simp only [axisGridCube, Brick.upper_cube, Brick.lower_cube, axisGridCorner]
    let S_j := Finset.univ.filter (fun r : Fin (M k) ↦ (r : ℕ) < (j k : ℕ))
    let S_i := Finset.univ.filter (fun r : Fin (M k) ↦ (r : ℕ) < (i k : ℕ))
    have hnotmem : j k ∉ S_j := by simp [S_j]
    have hsub : insert (j k) S_j ⊆ S_i := by
      intro r hr
      simp only [Finset.mem_insert, S_j, S_i, Finset.mem_filter, Finset.mem_univ, true_and] at hr ⊢
      rcases hr with rfl | hr
      · exact hgt
      · exact hr.trans hgt
    have hstep := sortedCubeWidth_le_axisStepWidth M hM C j k
    have hsum : axisStepWidth M hM C k (j k) + ∑ r ∈ S_j, axisStepWidth M hM C k r ≤
        ∑ r ∈ S_i, axisStepWidth M hM C k r := by
      rw [← Finset.sum_insert hnotmem]
      exact Finset.sum_le_sum_of_subset_of_nonneg hsub fun r _ _ ↦ sortedCubeWidth_nonneg M hM C _
    linarith

private theorem axisGridCube_isConfigurationOf {d : ℕ} (M : Fin d → ℕ) (hM : ∀ k, 1 ≤ M k)
    (C : Fin (∏ k, M k) → Brick d) (hd : 0 < d) (hcube : ∀ n, (C n).IsCube) (x₀ : Fin d → ℝ) :
    IsConfigurationOf C
      (fun n ↦ axisGridCube M hM C hd x₀
        (((mixedRadixEquiv M hM).trans (sortDescPerm M C)).symm n)) := by
  rw [isConfigurationOf_iff_forall_isCube_and_width_eq hd hcube]
  intro n
  dsimp only [axisGridCube]
  refine ⟨Brick.isCube_cube _ _ _, ?_⟩
  rw [Brick.width_cube hd]
  simp [sortedCubeWidth_def]

end AxisGridPlacement

/-! ### Main efficient brick-packing theorem -/

/-- **Theorem**: Efficient packing of `M_* = M_0 ⋯ M_{d-1}` cubes of maximum
width `w` and size discrepancy at most `ε` into a brick `S` with
`M_k w ≤ S.sideLen k ≤ (M_k + K_S) w`. The remainder `S \ P` partitions into finitely many bricks
`B` with `δ`-weighted surface area bounded by
`C₀ * (M_* / M_0) * w ^ (d - 1 + δ) + C_M * ν ε * w ^ (d - 1 + δ)`, where `C₀` depends only on
`d`, `δ`, `K_S`, `C_M` depends only on `d`, `δ`, `K_S`, `M`, and `ν ε → 0` as `ε → 0⁺`. -/
theorem exists_efficient_cube_packing {d : ℕ} (hd : 1 < d) {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1)
    {K_S : ℝ} (hKS : 0 ≤ K_S) :
    ∃ (C₀ : ℝ) (ν : ℝ → ℝ),
      0 < C₀ ∧ Tendsto ν (𝓝[>] 0) (𝓝 0) ∧
      ∀ (M : Fin d → ℕ) (hM_pos : 1 ≤ M ⟨0, by omega⟩) (hM_mono : Monotone M),
        ∃ C_M : ℝ, 0 < C_M ∧
          ∀ (C : Fin (∏ k : Fin d, M k) → Brick d),
            (∀ n, (C n).IsCube) →
            ∀ {ε : ℝ}, 0 < ε →
              (have : Nonempty (Fin (∏ k : Fin d, M k)) :=
                ⟨⟨0, Finset.prod_pos fun k _ ↦
                  lt_of_lt_of_le Nat.zero_lt_one
                    (hM_pos.trans (hM_mono (Fin.mk_le_mk.mpr (Nat.zero_le _))))⟩⟩;
                brickSizeDiscrepancy C ≤ ε) →
              ∀ (S : Brick d),
                (have : Nonempty (Fin (∏ k : Fin d, M k)) :=
                  ⟨⟨0, Finset.prod_pos fun k _ ↦
                    lt_of_lt_of_le Nat.zero_lt_one
                      (hM_pos.trans (hM_mono (Fin.mk_le_mk.mpr (Nat.zero_le _))))⟩⟩;
                  ∀ k : Fin d, (M k : ℝ) * brickMaxWidth C ≤ S.sideLen k ∧
                    S.sideLen k ≤ ((M k : ℝ) + K_S) * brickMaxWidth C) →
                have : Nonempty (Fin (∏ k : Fin d, M k)) :=
              ⟨⟨0, Finset.prod_pos fun k _ ↦
                lt_of_lt_of_le Nat.zero_lt_one
                  (hM_pos.trans (hM_mono (Fin.mk_le_mk.mpr (Nat.zero_le _))))⟩⟩
            ∃ (P : Fin (∏ k : Fin d, M k) → Brick d) (m : ℕ) (B : Fin m → Brick d),
              IsConfigurationOf C P ∧
              IsBrickRemainderPartition S.toSet P B ∧
              brickFamilyWeightedSurf δ B ≤
                C₀ * (((∏ k : Fin d, M k : ℕ) : ℝ) / ((M ⟨0, by omega⟩ : ℕ) : ℝ)) *
                  (brickMaxWidth C) ^ ((d : ℝ) - 1 + δ) +
                C_M * ν ε * (brickMaxWidth C) ^ ((d : ℝ) - 1 + δ) := by
  have hd0 : 0 < d := by omega
  have hd1 : 1 ≤ d := by omega
  let A_S : ℝ := (max 1 K_S) ^ δ * (1 + K_S) ^ (d - 1)
  have hAS_pos : 0 < A_S :=
    mul_pos (Real.rpow_pos_of_pos (lt_of_lt_of_le zero_lt_one (le_max_left 1 K_S)) δ)
      (pow_pos (by linarith) (d - 1))
  let C₀ : ℝ := ((2 ^ d : ℕ) : ℝ) * A_S + ((2 ^ d : ℕ) : ℝ)
  have hC₀_pos : 0 < C₀ := by positivity
  let ν : ℝ → ℝ := fun ε ↦ ε ^ δ
  have hν_tendsto : Tendsto ν (𝓝[>] 0) (𝓝 0) := by
    have hcont : Tendsto ν (𝓝 0) (𝓝 ((0 : ℝ) ^ δ)) :=
      (Real.continuous_rpow_const hδ0.le).continuousAt
    rw [Real.zero_rpow hδ0.ne'] at hcont
    exact tendsto_nhdsWithin_of_tendsto_nhds hcont
  refine ⟨C₀, ν, hC₀_pos, hν_tendsto, fun M hM_pos hM_mono ↦ ?_⟩
  have hM : ∀ k : Fin d, 1 ≤ M k := fun k ↦
    hM_pos.trans (hM_mono (Fin.mk_le_mk.mpr (Nat.zero_le _)))
  let M_star : ℕ := ∏ k : Fin d, M k
  let k_max : Fin d := ⟨d - 1, Nat.sub_lt hd0 zero_lt_one⟩
  let M_max : ℕ := M k_max
  have hM_max_pos : 1 ≤ M_max := hM k_max
  have hM_le_max (k : Fin d) : M k ≤ M_max := hM_mono (Nat.le_sub_one_of_lt k.isLt)
  let C_M : ℝ :=
    ((M_star : ℝ) * ((2 ^ d : ℕ) : ℝ) + (((2 * M_star + 1) ^ d : ℕ) : ℝ)) *
      (((M_max : ℝ) + K_S) ^ ((d : ℝ) - 1 + δ)) * ((M_max : ℝ) ^ δ) + 1
  have hCM_pos : 0 < C_M := by positivity
  refine ⟨C_M, hCM_pos, fun C hcube {ε} hε hsd S hS ↦ ?_⟩
  have _ : Nonempty (Fin M_star) := ⟨⟨0, MProd_pos hM⟩⟩
  generalize hw_eq : brickMaxWidth C = w
  have hw_pos : 0 < w := hw_eq ▸ brickMaxWidth_pos C hd0
  have hsd' : brickSizeDiscrepancy C ≤ ε := hsd
  have hS' (k : Fin d) : (M k : ℝ) * w ≤ S.sideLen k ∧ S.sideLen k ≤ ((M k : ℝ) + K_S) * w := by
    simpa only [hw_eq] using hS k
  let e_idx : (∀ k : Fin d, Fin (M k)) ≃ Fin M_star :=
    (mixedRadixEquiv M hM).trans (sortDescPerm M C)
  let P : Fin M_star → Brick d := fun n ↦ axisGridCube M hM C hd0 S.lower (e_idx.symm n)
  have hP_conf : IsConfigurationOf C P := axisGridCube_isConfigurationOf M hM C hd0 hcube S.lower
  have hP_pack_all : IsBrickPacking P :=
    (IsBrickPacking.comp_equiv (P := axisGridCube M hM C hd0 S.lower) e_idx.symm).mpr
      (axisGridCube_isBrickPacking M hM C hd0 S.lower)
  have htot := fun k ↦ axisGridTotal_bounds M hM C hd0 S.lower hε hsd' k
  have hP_sub_S : ∀ n : Fin M_star, (P n).toSet ⊆ S.toSet := by
    intro n x hx k
    let i := e_idx.symm n
    have hx' : S.lower k ≤ axisGridCorner M hM C S.lower i k := by
      dsimp only [axisGridCorner]
      have hnn : 0 ≤ ∑ r ∈ Finset.univ.filter (fun r : Fin (M k) ↦ (r : ℕ) < (i k : ℕ)),
          axisStepWidth M hM C k r :=
        Finset.sum_nonneg fun r _ ↦ sortedCubeWidth_nonneg M hM C _
      linarith
    have hup : axisGridCorner M hM C S.lower i k + sortedCubeWidth M hM C i ≤ S.upper k := by
      have h1 := sortedCubeWidth_le_axisStepWidth M hM C i k
      have h2 := axisGridCorner_add_step_le_total M hM C S.lower i k
      have h3 := (htot k).2.1
      rw [hw_eq] at h3
      have h4 : S.lower k + (M k : ℝ) * w ≤ S.upper k := by
        have := (hS' k).1; simp only [Brick.sideLen_def] at this; linarith
      linarith
    exact ⟨hx'.trans (hx k).1, (hx k).2.trans hup⟩
  have hM0_pos : (0 : ℝ) < ((M ⟨0, hd0⟩ : ℕ) : ℝ) := Nat.cast_pos.mpr (hM ⟨0, hd0⟩)
  have hprod_div (k₀ : Fin d) :
      ∏ k ∈ Finset.univ.erase k₀, (M k : ℝ) ≤ (M_star : ℝ) / ((M ⟨0, hd0⟩ : ℕ) : ℝ) := by
    have hprod_eq : (M k₀ : ℝ) * ∏ k ∈ Finset.univ.erase k₀, (M k : ℝ) = (M_star : ℝ) := by
      rw [Finset.mul_prod_erase Finset.univ (fun k : Fin d ↦ (M k : ℝ)) (Finset.mem_univ k₀)]
      simp [M_star]
    have hMk₀_pos : (0 : ℝ) < (M k₀ : ℝ) := Nat.cast_pos.mpr (hM k₀)
    have hMk₀_ge : ((M ⟨0, hd0⟩ : ℕ) : ℝ) ≤ (M k₀ : ℝ) :=
      Nat.cast_le.mpr (hM_mono (Fin.mk_le_mk.mpr (Nat.zero_le _)))
    rw [le_div_iff₀ hM0_pos]
    calc
      (∏ k ∈ Finset.univ.erase k₀, (M k : ℝ)) * ((M ⟨0, hd0⟩ : ℕ) : ℝ)
          ≤ (∏ k ∈ Finset.univ.erase k₀, (M k : ℝ)) * (M k₀ : ℝ) :=
            mul_le_mul_of_nonneg_left hMk₀_ge (Finset.prod_nonneg fun k _ ↦ Nat.cast_nonneg _)
      _ = (M_star : ℝ) := by linarith
  have hexp_pos : 0 < (d : ℝ) - 1 + δ := by
    have : (2 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
    linarith
  have hw_rpow_pos : 0 < w ^ ((d : ℝ) - 1 + δ) := Real.rpow_pos_of_pos hw_pos _
  by_cases hε_small : ε ≤ 1 / (M_max : ℝ)
  · -- Small discrepancy regime `ε ≤ 1 / M_max`: 3-level partition `S → S_box → S_grid → cells`
    let mid₁ : Fin d → ℝ := fun k ↦ S.lower k + (M k : ℝ) * w
    have hlo₁ (k : Fin d) : S.lower k < mid₁ k :=
      lt_add_of_pos_right _ (mul_pos (Nat.cast_pos.mpr (hM k)) hw_pos)
    have hhi₁ (k : Fin d) : mid₁ k ≤ S.upper k := by
      have := (hS' k).1; simp only [Brick.sideLen_def] at this; dsimp [mid₁]; linarith
    obtain ⟨m₁, B₁, hm₁_le, hpart₁, hB₁_props⟩ := exists_twoCut_remainderPartition S mid₁ hlo₁ hhi₁
    let S_box : Brick d := ⟨S.lower, mid₁, hlo₁⟩
    let mid₂ : Fin d → ℝ := fun k ↦ axisGridTotal M hM C S.lower k
    have hlo₂ (k : Fin d) : S_box.lower k < mid₂ k := (htot k).1
    have hhi₂ (k : Fin d) : mid₂ k ≤ S_box.upper k := by
      simpa only [S_box, mid₁, hw_eq] using (htot k).2.1
    obtain ⟨m₂, B₂, hm₂_le, hpart₂, hB₂_props⟩ :=
      exists_twoCut_remainderPartition S_box mid₂ hlo₂ hhi₂
    let S_grid : Brick d := ⟨S_box.lower, mid₂, hlo₂⟩
    -- Partition each grid cell `G i` around `axisGridCube ... i`
    let cutG : ∀ _k : Fin d, ℕ → ℝ := fun k r ↦
      S.lower k + ∑ u ∈ Finset.univ.filter (fun u : Fin (M k) ↦ (u : ℕ) < r),
        axisStepWidth M hM C k u
    have hcutG0 (k : Fin d) : cutG k 0 = S_grid.lower k := by simp [cutG, S_grid, S_box]
    have hcutGn (k : Fin d) : cutG k (M k) = S_grid.upper k := by
      simp [cutG, S_grid, mid₂, axisGridTotal]
    have hcutG_strict (k : Fin d) (r : ℕ) (hr : r < M k) : cutG k r < cutG k (r + 1) := by
      dsimp only [cutG]
      let S_lt := Finset.univ.filter (fun u : Fin (M k) ↦ (u : ℕ) < r)
      let S_le := Finset.univ.filter (fun u : Fin (M k) ↦ (u : ℕ) < r + 1)
      let rk : Fin (M k) := ⟨r, hr⟩
      have hnotmem : rk ∉ S_lt := by simp [S_lt, rk]
      have hins : insert rk S_lt = S_le := by
        ext u; simp only [Finset.mem_insert, S_lt, S_le, rk, Finset.mem_filter,
          Finset.mem_univ, true_and, Fin.ext_iff]; omega
      change S.lower k + ∑ u ∈ S_lt, axisStepWidth M hM C k u <
        S.lower k + ∑ u ∈ S_le, axisStepWidth M hM C k u
      rw [← hins, Finset.sum_insert hnotmem]
      have hstep_pos : 0 < axisStepWidth M hM C k rk :=
        sortedCubeWidth_pos M hM C hd0 (Function.update (fun j ↦ ⟨0, hM j⟩) k rk)
      linarith
    let G : (∀ k : Fin d, Fin (M k)) → Brick d := fun i ↦ boxGridCell M cutG hcutG_strict i
    have hG_lower (i : ∀ k : Fin d, Fin (M k)) (k : Fin d) :
        (G i).lower k = axisGridCorner M hM C S.lower i k := rfl
    have hG_upper (i : ∀ k : Fin d, Fin (M k)) (k : Fin d) :
        (G i).upper k = axisGridCorner M hM C S.lower i k + axisStepWidth M hM C k (i k) := by
      dsimp only [G, boxGridCell, cutG, axisGridCorner]
      let S_lt := Finset.univ.filter (fun u : Fin (M k) ↦ (u : ℕ) < (i k : ℕ))
      let S_le := Finset.univ.filter (fun u : Fin (M k) ↦ (u : ℕ) < (i k : ℕ) + 1)
      have hnotmem : i k ∉ S_lt := by simp [S_lt]
      have hins : insert (i k) S_lt = S_le := by
        ext u; simp only [Finset.mem_insert, S_lt, S_le, Finset.mem_filter,
          Finset.mem_univ, true_and, Fin.ext_iff]; omega
      change S.lower k + ∑ u ∈ S_le, axisStepWidth M hM C k u =
        (S.lower k + ∑ r ∈ S_lt, axisStepWidth M hM C k r) + axisStepWidth M hM C k (i k)
      rw [← hins, Finset.sum_insert hnotmem]; ring
    have hG_pack : IsBrickPackingIn G S_grid.toSet :=
      ⟨boxGridCell_pairwise_disjoint M cutG hcutG_strict,
       fun i ↦ boxGridCell_toSet_subset S_grid M cutG hcutG0 hcutGn hcutG_strict i⟩
    have hG_cov : S_grid.toSet = ⋃ i, (G i).toSet :=
      toSet_eq_iUnion_boxGridCell S_grid M hM cutG hcutG0 hcutGn hcutG_strict
    have hcell_ex (i : ∀ k : Fin d, Fin (M k)) :
        ∃ (mc : ℕ) (Bc : Fin mc → Brick d),
          mc ≤ 2 ^ d ∧
          IsBrickRemainderPartition (G i).toSet
            (fun _ : Unit ↦ axisGridCube M hM C hd0 S.lower i) Bc ∧
          ∀ j : Fin mc, (Bc j).weightedSurf δ ≤ ε ^ δ * w ^ ((d : ℝ) - 1 + δ) := by
      let midc : Fin d → ℝ := fun k ↦ axisGridCorner M hM C S.lower i k + sortedCubeWidth M hM C i
      have hloc (k : Fin d) : (G i).lower k < midc k :=
        lt_add_of_pos_right _ (sortedCubeWidth_pos M hM C hd0 i)
      have hhic (k : Fin d) : midc k ≤ (G i).upper k := by
        rw [hG_upper]; dsimp only [midc]
        linarith [sortedCubeWidth_le_axisStepWidth M hM C i k]
      obtain ⟨mc, Bc, hmc_le, hpartc, hBc_props⟩ :=
        exists_twoCut_remainderPartition (G i) midc hloc hhic
      have heq_cube : (⟨(G i).lower, midc, hloc⟩ : Brick d) =
          axisGridCube M hM C hd0 S.lower i := by
        ext k <;> rfl
      rw [heq_cube] at hpartc
      refine ⟨mc, Bc, hmc_le, hpartc, fun j ↦ ?_⟩
      obtain ⟨⟨k₀, hk₀_eq⟩, hside_le⟩ := hBc_props j
      have hthick : (Bc j).sideLen k₀ ≤ ε * w := by
        rw [hk₀_eq, hG_upper]; dsimp only [midc]
        have hstep_le : axisStepWidth M hM C k₀ (i k₀) ≤ w :=
          hw_eq ▸ sortedCubeWidth_le_max M hM C _
        have hw_lo : w - ε * w ≤ sortedCubeWidth M hM C i := by
          have hwmin_pos : 0 < brickMinWidth C := brickMinWidth_pos C hd0
          have hdiv : w / brickMinWidth C ≤ 1 + ε := by
            have h := hsd'; rw [brickSizeDiscrepancy_def, hw_eq] at h; linarith
          have hw_le : w ≤ (1 + ε) * brickMinWidth C := (div_le_iff₀ hwmin_pos).mp hdiv
          have h1ε_pos : 0 < 1 + ε := by linarith
          have hw_div_le : w / (1 + ε) ≤ brickMinWidth C := (div_le_iff₀ h1ε_pos).mpr (by linarith)
          have hsub_le : w - ε * w ≤ w / (1 + ε) := by
            refine (le_div_iff₀ h1ε_pos).mpr ?_
            have hε2w : 0 ≤ ε * (ε * w) := mul_nonneg hε.le (mul_nonneg hε.le hw_pos.le)
            linarith [show (w - ε * w) * (1 + ε) = w - ε * (ε * w) by ring]
          exact hsub_le.trans (hw_div_le.trans (min_le_sortedCubeWidth M hM C i))
        linarith
      have hall_w (k : Fin d) : (Bc j).sideLen k ≤ w := by
        refine (hside_le k).trans ?_
        have : (G i).sideLen k = axisStepWidth M hM C k (i k) := by
          rw [Brick.sideLen_def, hG_upper, hG_lower]; ring
        rw [this]; exact hw_eq ▸ sortedCubeWidth_le_max M hM C _
      have hεw_le_w : ε * w ≤ w := by
        have hε1 : ε ≤ 1 := hε_small.trans
          ((div_le_one (Nat.cast_pos.mpr hM_max_pos)).mpr (by exact_mod_cast hM_max_pos))
        exact (mul_le_mul_of_nonneg_right hε1 hw_pos.le).trans_eq (one_mul w)
      have hws := weightedSurf_le_rpow_mul_pow hd1 hδ0.le (Bc j) k₀
        (mul_nonneg hε.le hw_pos.le) hthick hεw_le_w hall_w
      have hcast : ((d - 1 : ℕ) : ℝ) = (d : ℝ) - 1 := by simp [Nat.cast_sub hd1]
      calc
        (Bc j).weightedSurf δ ≤ (ε * w) ^ δ * w ^ (d - 1) := hws
        _ = ε ^ δ * w ^ δ * w ^ (((d - 1 : ℕ) : ℝ)) := by
              rw [Real.mul_rpow hε.le hw_pos.le, Real.rpow_natCast]
        _ = ε ^ δ * w ^ ((d : ℝ) - 1 + δ) := by
              rw [mul_assoc, ← Real.rpow_add hw_pos, hcast]; ring_nf
    choose mc Bc hmc_le hpartc hBc_bound using hcell_ex
    let CellRem := Σ i : ∀ k : Fin d, Fin (M k), Fin (mc i)
    let B₃ : CellRem → Brick d := fun p ↦ Bc p.1 p.2
    have hpart₃ : IsBrickRemainderPartition S_grid.toSet
        (fun i ↦ axisGridCube M hM C hd0 S.lower i) B₃ :=
      isBrickRemainderPartition_sigma hG_pack hG_cov hpartc
    have hpart₃_P : IsBrickRemainderPartition S_grid.toSet P (B₃ ∘ Equiv.refl CellRem) := by
      refine ⟨⟨?_, ?_⟩, ?_⟩
      · rintro (n₁ | p₁) (n₂ | p₂) hne
        · exact hP_pack_all (fun h ↦ hne (congrArg Sum.inl h))
        · exact hpart₃.1.1 (show (Sum.inl (e_idx.symm n₁) : _ ⊕ CellRem) ≠ Sum.inr p₂ by simp)
        · exact hpart₃.1.1 (show (Sum.inr p₁ : _ ⊕ CellRem) ≠ Sum.inl (e_idx.symm n₂) by simp)
        · exact hpart₃.1.1 (fun h ↦ hne (congrArg Sum.inr (Sum.inr.inj h)))
      · rintro (n | p)
        · exact hpart₃.1.2 (Sum.inl (e_idx.symm n))
        · exact hpart₃.1.2 (Sum.inr p)
      · rw [hpart₃.2]; congr 1
        ext x; simp only [Set.mem_iUnion, P]
        exact ⟨fun ⟨i, hi⟩ ↦ ⟨e_idx i, by simpa using hi⟩, fun ⟨n, hn⟩ ↦ ⟨e_idx.symm n, hn⟩⟩
    let RemAll := (Fin m₁ ⊕ Fin m₂) ⊕ CellRem
    let B_all : RemAll → Brick d := Sum.elim (Sum.elim B₁ B₂) B₃
    have hpart₁' : IsBrickRemainderPartition S.toSet (fun _ : Unit ↦ S_box) B₁ := hpart₁
    have hpart₂' : IsBrickRemainderPartition S_box.toSet (fun _ : Unit ↦ S_grid) B₂ := hpart₂
    have hpart₁₂ : IsBrickRemainderPartition S.toSet (fun _ : Unit ↦ S_grid) (Sum.elim B₁ B₂) :=
      isBrickRemainderPartition_trans (S' := S_box) hpart₁' hpart₂'
    have hpart_all : IsBrickRemainderPartition S.toSet P B_all :=
      isBrickRemainderPartition_trans (S' := S_grid) hpart₁₂ hpart₃_P
    let m_tot := Fintype.card RemAll
    let e_rem : Fin m_tot ≃ RemAll := (Fintype.equivFin RemAll).symm
    let B_fin : Fin m_tot → Brick d := B_all ∘ e_rem
    have hpart_fin : IsBrickRemainderPartition S.toSet P B_fin := by
      refine ⟨⟨?_, ?_⟩, ?_⟩
      · rintro (n₁ | j₁) (n₂ | j₂) hne
        · exact hpart_all.1.1 (fun h ↦ hne (congrArg Sum.inl (Sum.inl.inj h)))
        · exact hpart_all.1.1 (show (Sum.inl n₁ : Fin M_star ⊕ RemAll) ≠ Sum.inr (e_rem j₂) by simp)
        · exact hpart_all.1.1 (show (Sum.inr (e_rem j₁) : Fin M_star ⊕ RemAll) ≠ Sum.inl n₂ by simp)
        · exact hpart_all.1.1 (fun h ↦ hne (congrArg Sum.inr (e_rem.injective (Sum.inr.inj h))))
      · rintro (n | j)
        · exact hpart_all.1.2 (Sum.inl n)
        · exact hpart_all.1.2 (Sum.inr (e_rem j))
      · rw [hpart_all.2]; congr 1
        ext x; simp only [Set.mem_iUnion, B_fin, Function.comp_apply]
        exact ⟨fun ⟨r, hr⟩ ↦ ⟨e_rem.symm r, by simpa using hr⟩, fun ⟨j, hj⟩ ↦ ⟨e_rem j, hj⟩⟩
    -- Surface area bounds for B₁, B₂, B₃
    have hsurf₁ : brickFamilyWeightedSurf δ B₁ ≤
        ((2 ^ d : ℕ) : ℝ) * A_S * ((M_star : ℝ) / ((M ⟨0, hd0⟩ : ℕ) : ℝ)) *
          w ^ ((d : ℝ) - 1 + δ) := by
      have hterm (j : Fin m₁) : (B₁ j).weightedSurf δ ≤
          A_S * ((M_star : ℝ) / ((M ⟨0, hd0⟩ : ℕ) : ℝ)) * w ^ ((d : ℝ) - 1 + δ) := by
        obtain ⟨⟨k₀, hk₀_eq⟩, hside_le⟩ := hB₁_props j
        have ha_le : (B₁ j).sideLen k₀ ≤ max 1 K_S * w := by
          rw [hk₀_eq]
          have h1 : S.upper k₀ - mid₁ k₀ ≤ K_S * w := by
            have := (hS' k₀).2; simp only [Brick.sideLen_def] at this; dsimp [mid₁]; linarith
          exact h1.trans (mul_le_mul_of_nonneg_right (le_max_right (1 : ℝ) K_S) hw_pos.le)
        let b : Fin d → ℝ := fun k ↦ (1 + K_S) * (M k : ℝ) * w
        have hab (k : Fin d) : max 1 K_S * w ≤ b k := by
          have h1 : max 1 K_S ≤ 1 + K_S := max_le (by linarith) (by linarith)
          have h2 : (1 : ℝ) ≤ (M k : ℝ) := Nat.one_le_cast.mpr (hM k)
          dsimp [b]
          calc
            max 1 K_S * w ≤ (1 + K_S) * w := mul_le_mul_of_nonneg_right h1 hw_pos.le
            _ = (1 + K_S) * 1 * w := by ring
            _ ≤ (1 + K_S) * (M k : ℝ) * w :=
              mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h2 (by linarith)) hw_pos.le
        have hb (k : Fin d) : (B₁ j).sideLen k ≤ b k := by
          refine (hside_le k).trans ((hS' k).2.trans ?_)
          have h2 : (1 : ℝ) ≤ (M k : ℝ) := Nat.one_le_cast.mpr (hM k)
          have hmk : (M k : ℝ) + K_S ≤ (1 + K_S) * (M k : ℝ) := by
            have hKmul : K_S ≤ K_S * (M k : ℝ) :=
              (mul_one K_S).symm.trans_le (mul_le_mul_of_nonneg_left h2 hKS)
            linarith
          dsimp [b]
          exact mul_le_mul_of_nonneg_right hmk hw_pos.le
        have hws := weightedSurf_le_rpow_mul_prod_erase hd1 hδ0.le (B₁ j) k₀
          (mul_nonneg (zero_le_one.trans (le_max_left 1 K_S)) hw_pos.le) ha_le b hab hb
        have hprod_b : ∏ k ∈ Finset.univ.erase k₀, b k =
            (1 + K_S) ^ (d - 1) * (∏ k ∈ Finset.univ.erase k₀, (M k : ℝ)) * w ^ (d - 1) := by
          have hcard : (Finset.univ.erase k₀).card = d - 1 := by
            rw [Finset.card_erase_of_mem (Finset.mem_univ k₀), Finset.card_fin]
          dsimp [b]
          rw [Finset.prod_mul_distrib, Finset.prod_mul_distrib, Finset.prod_const,
            Finset.prod_const, hcard]
        have hcast : ((d - 1 : ℕ) : ℝ) = (d : ℝ) - 1 := by simp [Nat.cast_sub hd1]
        calc
          (B₁ j).weightedSurf δ
              ≤ (max 1 K_S * w) ^ δ * ∏ k ∈ Finset.univ.erase k₀, b k := hws
          _ = ((max 1 K_S) ^ δ * w ^ δ) *
                ((1 + K_S) ^ (d - 1) * (∏ k ∈ Finset.univ.erase k₀, (M k : ℝ)) *
                  w ^ (((d - 1 : ℕ) : ℝ))) := by
                rw [Real.mul_rpow (zero_le_one.trans (le_max_left 1 K_S)) hw_pos.le,
                  hprod_b, Real.rpow_natCast]
          _ = A_S * (∏ k ∈ Finset.univ.erase k₀, (M k : ℝ)) * w ^ ((d : ℝ) - 1 + δ) := by
                have hw_comb : w ^ δ * w ^ (((d - 1 : ℕ) : ℝ)) = w ^ ((d : ℝ) - 1 + δ) := by
                  rw [← Real.rpow_add hw_pos, hcast]; ring_nf
                dsimp [A_S]
                calc
                  ((max 1 K_S) ^ δ * w ^ δ) *
                      ((1 + K_S) ^ (d - 1) * (∏ k ∈ Finset.univ.erase k₀, (M k : ℝ)) *
                        w ^ (((d - 1 : ℕ) : ℝ)))
                      = ((max 1 K_S) ^ δ * (1 + K_S) ^ (d - 1)) *
                          (∏ k ∈ Finset.univ.erase k₀, (M k : ℝ)) *
                          (w ^ δ * w ^ (((d - 1 : ℕ) : ℝ))) := by ring
                  _ = ((max 1 K_S) ^ δ * (1 + K_S) ^ (d - 1)) *
                        (∏ k ∈ Finset.univ.erase k₀, (M k : ℝ)) *
                        w ^ ((d : ℝ) - 1 + δ) := by rw [hw_comb]
          _ ≤ A_S * ((M_star : ℝ) / ((M ⟨0, hd0⟩ : ℕ) : ℝ)) * w ^ ((d : ℝ) - 1 + δ) := by
                gcongr
                exact hprod_div k₀
      calc
        brickFamilyWeightedSurf δ B₁
            ≤ ∑ _j : Fin m₁, (A_S * ((M_star : ℝ) / ((M ⟨0, hd0⟩ : ℕ) : ℝ)) *
                w ^ ((d : ℝ) - 1 + δ)) := Finset.sum_le_sum fun j _ ↦ hterm j
        _ = (m₁ : ℝ) * (A_S * ((M_star : ℝ) / ((M ⟨0, hd0⟩ : ℕ) : ℝ)) *
              w ^ ((d : ℝ) - 1 + δ)) := by simp
        _ ≤ ((2 ^ d : ℕ) : ℝ) * A_S * ((M_star : ℝ) / ((M ⟨0, hd0⟩ : ℕ) : ℝ)) *
              w ^ ((d : ℝ) - 1 + δ) := by
              have hm₁_r : (m₁ : ℝ) ≤ ((2 ^ d : ℕ) : ℝ) := Nat.cast_le.mpr hm₁_le
              have hrest_nonneg : 0 ≤ A_S * ((M_star : ℝ) / ((M ⟨0, hd0⟩ : ℕ) : ℝ)) *
                  w ^ ((d : ℝ) - 1 + δ) := by positivity
              exact (mul_le_mul_of_nonneg_right hm₁_r hrest_nonneg).trans_eq (by ring)
    have hsurf₂ : brickFamilyWeightedSurf δ B₂ ≤
        ((2 ^ d : ℕ) : ℝ) * ((M_star : ℝ) / ((M ⟨0, hd0⟩ : ℕ) : ℝ)) *
          w ^ ((d : ℝ) - 1 + δ) := by
      have hterm (j : Fin m₂) : (B₂ j).weightedSurf δ ≤
          ((M_star : ℝ) / ((M ⟨0, hd0⟩ : ℕ) : ℝ)) * w ^ ((d : ℝ) - 1 + δ) := by
        obtain ⟨⟨k₀, hk₀_eq⟩, hside_le⟩ := hB₂_props j
        have ha_le : (B₂ j).sideLen k₀ ≤ w := by
          rw [hk₀_eq]
          have h3 := (htot k₀).2.2
          rw [hw_eq] at h3
          have hMε : (M k₀ : ℝ) * ε ≤ 1 :=
            (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (hM_le_max k₀)) hε.le).trans
              ((le_div_iff₀' (Nat.cast_pos.mpr hM_max_pos)).mp hε_small)
          have h3' : S_box.upper k₀ - mid₂ k₀ ≤ 1 * w := by
            dsimp [S_box, mid₁, mid₂] at h3 ⊢
            exact h3.trans (mul_le_mul_of_nonneg_right hMε hw_pos.le)
          linarith
        let b : Fin d → ℝ := fun k ↦ (M k : ℝ) * w
        have hab (k : Fin d) : w ≤ b k := by
          dsimp [b]
          exact (one_mul w).symm.trans_le
            (mul_le_mul_of_nonneg_right (Nat.one_le_cast.mpr (hM k)) hw_pos.le)
        have hb (k : Fin d) : (B₂ j).sideLen k ≤ b k := by
          refine (hside_le k).trans ?_
          simp [S_box, mid₁, b, Brick.sideLen_def]
        have hws :=
          weightedSurf_le_rpow_mul_prod_erase hd1 hδ0.le (B₂ j) k₀ hw_pos.le ha_le b hab hb
        have hprod_b : ∏ k ∈ Finset.univ.erase k₀, b k =
            (∏ k ∈ Finset.univ.erase k₀, (M k : ℝ)) * w ^ (d - 1) := by
          have hcard : (Finset.univ.erase k₀).card = d - 1 := by
            rw [Finset.card_erase_of_mem (Finset.mem_univ k₀), Finset.card_fin]
          dsimp [b]
          rw [Finset.prod_mul_distrib, Finset.prod_const, hcard]
        have hcast : ((d - 1 : ℕ) : ℝ) = (d : ℝ) - 1 := by simp [Nat.cast_sub hd1]
        calc
          (B₂ j).weightedSurf δ ≤ w ^ δ * ∏ k ∈ Finset.univ.erase k₀, b k := hws
          _ = (∏ k ∈ Finset.univ.erase k₀, (M k : ℝ)) * (w ^ δ * w ^ (((d - 1 : ℕ) : ℝ))) := by
                rw [hprod_b, Real.rpow_natCast]; ring
          _ = (∏ k ∈ Finset.univ.erase k₀, (M k : ℝ)) * w ^ ((d : ℝ) - 1 + δ) := by
                rw [← Real.rpow_add hw_pos, hcast]; ring_nf
          _ ≤ ((M_star : ℝ) / ((M ⟨0, hd0⟩ : ℕ) : ℝ)) * w ^ ((d : ℝ) - 1 + δ) := by
                gcongr; exact hprod_div k₀
      calc
        brickFamilyWeightedSurf δ B₂
            ≤ ∑ _j : Fin m₂, (((M_star : ℝ) / ((M ⟨0, hd0⟩ : ℕ) : ℝ)) * w ^ ((d : ℝ) - 1 + δ)) :=
              Finset.sum_le_sum fun j _ ↦ hterm j
        _ = (m₂ : ℝ) * (((M_star : ℝ) / ((M ⟨0, hd0⟩ : ℕ) : ℝ)) * w ^ ((d : ℝ) - 1 + δ)) := by simp
        _ ≤ ((2 ^ d : ℕ) : ℝ) * ((M_star : ℝ) / ((M ⟨0, hd0⟩ : ℕ) : ℝ)) *
              w ^ ((d : ℝ) - 1 + δ) := by
              have hm₂_r : (m₂ : ℝ) ≤ ((2 ^ d : ℕ) : ℝ) := Nat.cast_le.mpr hm₂_le
              have hrest_nonneg : 0 ≤ ((M_star : ℝ) / ((M ⟨0, hd0⟩ : ℕ) : ℝ)) *
                  w ^ ((d : ℝ) - 1 + δ) := by positivity
              exact (mul_le_mul_of_nonneg_right hm₂_r hrest_nonneg).trans_eq (by ring)
    have hsurf₃ : brickFamilyWeightedSurf δ B₃ ≤ C_M * ν ε * w ^ ((d : ℝ) - 1 + δ) := by
      have hcell_sum : brickFamilyWeightedSurf δ B₃ =
          ∑ i : ∀ k : Fin d, Fin (M k), brickFamilyWeightedSurf δ (Bc i) := by
        simp only [brickFamilyWeightedSurf_def, B₃]
        exact Fintype.sum_sigma fun p : CellRem ↦ (Bc p.1 p.2).weightedSurf δ
      have hcell_le (i : ∀ k : Fin d, Fin (M k)) :
          brickFamilyWeightedSurf δ (Bc i) ≤ ((2 ^ d : ℕ) : ℝ) * ν ε * w ^ ((d : ℝ) - 1 + δ) := by
        calc
          brickFamilyWeightedSurf δ (Bc i)
              ≤ ∑ _j : Fin (mc i), (ε ^ δ * w ^ ((d : ℝ) - 1 + δ)) :=
                Finset.sum_le_sum fun j _ ↦ hBc_bound i j
          _ = (mc i : ℝ) * (ε ^ δ * w ^ ((d : ℝ) - 1 + δ)) := by simp
          _ ≤ ((2 ^ d : ℕ) : ℝ) * ν ε * w ^ ((d : ℝ) - 1 + δ) := by
                have hmc_r : (mc i : ℝ) ≤ ((2 ^ d : ℕ) : ℝ) := Nat.cast_le.mpr (hmc_le i)
                have hrest_nonneg : 0 ≤ ε ^ δ * w ^ ((d : ℝ) - 1 + δ) := by positivity
                dsimp [ν]
                exact (mul_le_mul_of_nonneg_right hmc_r hrest_nonneg).trans_eq (by ring)
      have hcard_idx : Fintype.card (∀ k : Fin d, Fin (M k)) = M_star := by
        simp [Fintype.card_pi, M_star]
      have hCM_ge : (M_star : ℝ) * ((2 ^ d : ℕ) : ℝ) ≤ C_M := by
        have h1 : (1 : ℝ) ≤ ((M_max : ℝ) + K_S) ^ ((d : ℝ) - 1 + δ) :=
          Real.one_le_rpow
            (by have : (1 : ℝ) ≤ (M_max : ℝ) := Nat.one_le_cast.mpr hM_max_pos; linarith)
            hexp_pos.le
        have h2 : (1 : ℝ) ≤ (M_max : ℝ) ^ δ :=
          Real.one_le_rpow (Nat.one_le_cast.mpr hM_max_pos) hδ0.le
        have hprod_ge : 1 ≤ (((M_max : ℝ) + K_S) ^ ((d : ℝ) - 1 + δ)) * ((M_max : ℝ) ^ δ) :=
          (one_mul (1 : ℝ)).symm.trans_le (mul_le_mul h1 h2 zero_le_one (by positivity))
        have hstep1 : (M_star : ℝ) * ((2 ^ d : ℕ) : ℝ) ≤
            (M_star : ℝ) * ((2 ^ d : ℕ) : ℝ) + (((2 * M_star + 1) ^ d : ℕ) : ℝ) :=
          le_add_of_nonneg_right (Nat.cast_nonneg _)
        have hstep2 : (M_star : ℝ) * ((2 ^ d : ℕ) : ℝ) ≤
            ((M_star : ℝ) * ((2 ^ d : ℕ) : ℝ) + (((2 * M_star + 1) ^ d : ℕ) : ℝ)) *
              ((((M_max : ℝ) + K_S) ^ ((d : ℝ) - 1 + δ)) * ((M_max : ℝ) ^ δ)) :=
          (mul_one _).symm.trans_le (mul_le_mul hstep1 hprod_ge zero_le_one (by positivity))
        dsimp [C_M]
        linarith
      calc
        brickFamilyWeightedSurf δ B₃
            = ∑ i : ∀ k : Fin d, Fin (M k), brickFamilyWeightedSurf δ (Bc i) := hcell_sum
        _ ≤ ∑ _i : ∀ k : Fin d, Fin (M k), (((2 ^ d : ℕ) : ℝ) * ν ε * w ^ ((d : ℝ) - 1 + δ)) :=
              Finset.sum_le_sum fun i _ ↦ hcell_le i
        _ = (M_star : ℝ) * ((2 ^ d : ℕ) : ℝ) * ν ε * w ^ ((d : ℝ) - 1 + δ) := by
              simp [hcard_idx]; ring
        _ ≤ C_M * ν ε * w ^ ((d : ℝ) - 1 + δ) := by gcongr
    refine ⟨P, m_tot, B_fin, hP_conf, hpart_fin, ?_⟩
    rw [hw_eq]
    change brickFamilyWeightedSurf δ B_fin ≤
      C₀ * ((M_star : ℝ) / ((M ⟨0, hd0⟩ : ℕ) : ℝ)) * w ^ ((d : ℝ) - 1 + δ) +
        C_M * ν ε * w ^ ((d : ℝ) - 1 + δ)
    rw [brickFamilyWeightedSurf_comp_equiv, brickFamilyWeightedSurf_sumElim,
      brickFamilyWeightedSurf_sumElim]
    dsimp [C₀]
    linarith
  · -- Large discrepancy regime `1 / M_max < ε`: direct grid partition of `S \ ⋃ P`
    push Not at hε_small
    have hMε_gt : 1 < (M_max : ℝ) * ε :=
      (div_lt_iff₀' (Nat.cast_pos.mpr hM_max_pos)).mp hε_small
    have hP_in : IsBrickPackingIn P S.toSet := ⟨hP_pack_all, hP_sub_S⟩
    obtain ⟨m, B, hm_le, hpart, hB_side⟩ := exists_grid_remainderPartition S P hP_in
    let W_box : ℝ := ((M_max : ℝ) + K_S) * w
    have hW_box_pos : 0 < W_box :=
      mul_pos (by have : (0 : ℝ) < (M_max : ℝ) := Nat.cast_pos.mpr hM_max_pos; linarith) hw_pos
    have hB_ws (j : Fin m) :
        (B j).weightedSurf δ ≤
          (((M_max : ℝ) + K_S) ^ ((d : ℝ) - 1 + δ)) * ((M_max : ℝ) ^ δ) * ν ε *
            w ^ ((d : ℝ) - 1 + δ) := by
      have hall_W (k : Fin d) : (B j).sideLen k ≤ W_box := by
        refine (hB_side j k).trans ((hS' k).2.trans ?_)
        have hle_max : (M k : ℝ) ≤ (M_max : ℝ) := Nat.cast_le.mpr (hM_le_max k)
        dsimp [W_box]
        exact mul_le_mul_of_nonneg_right (by linarith) hw_pos.le
      have hws := weightedSurf_le_rpow_of_all_le hd1 hδ0.le (B j) hW_box_pos hall_W
      have h1_le : (1 : ℝ) ≤ (M_max : ℝ) ^ δ * ν ε := by
        dsimp [ν]
        rw [← Real.mul_rpow (Nat.cast_nonneg M_max) hε.le]
        exact Real.one_le_rpow hMε_gt.le hδ0.le
      have hA_nonneg : 0 ≤ ((M_max : ℝ) + K_S) ^ ((d : ℝ) - 1 + δ) :=
        Real.rpow_nonneg (by positivity) _
      calc
        (B j).weightedSurf δ ≤ W_box ^ ((d : ℝ) - 1 + δ) := hws
        _ = (((M_max : ℝ) + K_S) ^ ((d : ℝ) - 1 + δ)) * w ^ ((d : ℝ) - 1 + δ) := by
              dsimp [W_box]; exact Real.mul_rpow (by positivity) hw_pos.le
        _ = (((M_max : ℝ) + K_S) ^ ((d : ℝ) - 1 + δ)) * 1 * w ^ ((d : ℝ) - 1 + δ) := by ring
        _ ≤ (((M_max : ℝ) + K_S) ^ ((d : ℝ) - 1 + δ)) * ((M_max : ℝ) ^ δ * ν ε) *
              w ^ ((d : ℝ) - 1 + δ) :=
              mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h1_le hA_nonneg)
                hw_rpow_pos.le
        _ = (((M_max : ℝ) + K_S) ^ ((d : ℝ) - 1 + δ)) * ((M_max : ℝ) ^ δ) * ν ε *
              w ^ ((d : ℝ) - 1 + δ) := by ring
    have hCM_ge : (((2 * M_star + 1) ^ d : ℕ) : ℝ) *
        (((M_max : ℝ) + K_S) ^ ((d : ℝ) - 1 + δ)) * ((M_max : ℝ) ^ δ) ≤ C_M := by
      dsimp [C_M]
      have h1 : 0 ≤ ((M_star : ℝ) * ((2 ^ d : ℕ) : ℝ)) *
          (((M_max : ℝ) + K_S) ^ ((d : ℝ) - 1 + δ)) * ((M_max : ℝ) ^ δ) := by positivity
      linarith
    have hsurf_B : brickFamilyWeightedSurf δ B ≤ C_M * ν ε * w ^ ((d : ℝ) - 1 + δ) := by
      calc
        brickFamilyWeightedSurf δ B
            ≤ ∑ _j : Fin m, ((((M_max : ℝ) + K_S) ^ ((d : ℝ) - 1 + δ)) *
                ((M_max : ℝ) ^ δ) * ν ε * w ^ ((d : ℝ) - 1 + δ)) :=
              Finset.sum_le_sum fun j _ ↦ hB_ws j
        _ = (m : ℝ) * ((((M_max : ℝ) + K_S) ^ ((d : ℝ) - 1 + δ)) *
              ((M_max : ℝ) ^ δ) * ν ε * w ^ ((d : ℝ) - 1 + δ)) := by simp
        _ ≤ (((2 * M_star + 1) ^ d : ℕ) : ℝ) *
              (((M_max : ℝ) + K_S) ^ ((d : ℝ) - 1 + δ)) * ((M_max : ℝ) ^ δ) * ν ε *
              w ^ ((d : ℝ) - 1 + δ) := by
              simp only [Fintype.card_fin] at hm_le
              have hm_r : (m : ℝ) ≤ (((2 * M_star + 1) ^ d : ℕ) : ℝ) := Nat.cast_le.mpr hm_le
              have hrest_nonneg : 0 ≤ (((M_max : ℝ) + K_S) ^ ((d : ℝ) - 1 + δ)) *
                  ((M_max : ℝ) ^ δ) * ν ε * w ^ ((d : ℝ) - 1 + δ) := by
                dsimp [ν]; positivity
              exact (mul_le_mul_of_nonneg_right hm_r hrest_nonneg).trans_eq (by ring)
        _ ≤ C_M * ν ε * w ^ ((d : ℝ) - 1 + δ) := by gcongr
    have hfirst_nonneg :
        0 ≤ C₀ * ((M_star : ℝ) / ((M ⟨0, hd0⟩ : ℕ) : ℝ)) * w ^ ((d : ℝ) - 1 + δ) := by
      positivity
    refine ⟨P, m, B, hP_conf, hpart, ?_⟩
    rw [hw_eq]
    change brickFamilyWeightedSurf δ B ≤
      C₀ * ((M_star : ℝ) / ((M ⟨0, hd0⟩ : ℕ) : ℝ)) * w ^ ((d : ℝ) - 1 + δ) +
        C_M * ν ε * w ^ ((d : ℝ) - 1 + δ)
    linarith

end Papers.arxiv_2204_06038
