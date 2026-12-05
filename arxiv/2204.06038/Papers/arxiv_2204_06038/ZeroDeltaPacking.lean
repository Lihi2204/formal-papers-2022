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

public import Papers.arxiv_2204_06038.ShiftedFlushGrid

/-!
# Efficient Cube-Packing Theorem at the Boundary `δ = 0`

This module formalizes the boundary case `δ = 0` of Theorem `\label{r-pack}` (`main.tex` line 179:
`Fix 0 ≤ δ < 1`) and combines it with `exists_efficient_cube_packing` (`BrickPackingTheorem.lean`)
to establish Theorem `\label{r-pack}` across the full parameter range `0 ≤ δ < 1`.

At `δ = 0`, `weightedSurf 0` equals half of the unweighted `(d - 1)`-dimensional surface area.
Placing the `M_* = ∏_{k < d} M_k` cubes via `flushCube` (`ShiftedFlushGrid.lean`) eliminates
interior face mismatches along every axis while keeping all cubes pairwise interior-disjoint via
telescoping coordinate shifts of size `O_M(ε w)`.

## Main declarations

* `exists_efficient_cube_packing_zero`: Theorem `\label{r-pack}` at `δ = 0` for any brick `S`
  satisfying `M_k w ≤ S.sideLen k ≤ (M_k + K_S) w` (`0 ≤ K_S`).
* `exists_efficient_cube_packing_all`: Theorem `\label{r-pack}` across the full range `0 ≤ δ < 1`
  for `0 ≤ K_S`, unifying `exists_efficient_cube_packing_zero` (`δ = 0`) and
  `exists_efficient_cube_packing` (`0 < δ < 1`).
* `exists_efficient_cube_packing_sorted`: Theorem `\label{r-pack}` across `0 ≤ δ < 1` stated in
  terms of sorted sidelengths `S.sortedSide k`.
* `exists_efficient_cube_packing_witness`: unconditional non-degenerate non-vacuity witness for
  `exists_efficient_cube_packing_all` in dimension `d = 3`.

## Source correspondence

* `main.tex` Theorem `\label{r-pack}` (lines 179–183, `0 ≤ δ < 1`).

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2204_06038

open MeasureTheory Set Filter Topology

/-! ### Grid cells and main efficient cube-packing theorems at `δ = 0` and `0 ≤ δ < 1` -/

private def coarseGridCell {d : ℕ} (n : Fin d → ℕ) (cut : ∀ _k : Fin d, ℕ → ℝ)
    (hcut_strict : ∀ k (r : ℕ), r < n k → cut k r < cut k (r + 1))
    (g : ∀ k : Fin d, Fin (n k)) : Brick d :=
  ⟨fun k ↦ cut k (g k).1,
   fun k ↦ cut k ((g k).1 + 1),
   fun k ↦ hcut_strict k (g k).1 (g k).2⟩

private lemma coarseCut_monotone_le {n : ℕ} {f : ℕ → ℝ}
    (hf : ∀ r : ℕ, r < n → f r < f (r + 1)) {a b : ℕ} (hab : a ≤ b) (hb : b ≤ n) :
    f a ≤ f b := by
  induction hab with
  | refl => exact le_rfl
  | @step m _ ih => exact (ih (by omega)).trans (hf m (by omega)).le

private lemma exists_coarseCut_bracket {n : ℕ} (hn : 1 ≤ n) {f : ℕ → ℝ}
    {x : ℝ} (hx0 : f 0 ≤ x) (hxn : x ≤ f n) :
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

private lemma coarseGridCell_pairwise_disjoint {d : ℕ} (n : Fin d → ℕ) (cut : ∀ _k : Fin d, ℕ → ℝ)
    (hcut_strict : ∀ k (r : ℕ), r < n k → cut k r < cut k (r + 1)) :
    Pairwise fun g₁ g₂ : (∀ k : Fin d, Fin (n k)) ↦
      Disjoint (coarseGridCell n cut hcut_strict g₁).openSet
        (coarseGridCell n cut hcut_strict g₂).openSet := by
  intro g₁ g₂ hne
  rw [← Brick.interior_toSet_eq_openSet, ← Brick.interior_toSet_eq_openSet]
  rw [Brick.disjoint_interior_iff_exists_coord_sep]
  obtain ⟨k, hk⟩ := Function.ne_iff.mp hne
  refine ⟨k, ?_⟩
  rcases Nat.lt_trichotomy (g₁ k).1 (g₂ k).1 with hlt | heq | hgt
  · exact Or.inl (coarseCut_monotone_le (hcut_strict k) (Nat.succ_le_of_lt hlt) (g₂ k).2.le)
  · exact absurd (Fin.ext heq) hk
  · exact Or.inr (coarseCut_monotone_le (hcut_strict k) (Nat.succ_le_of_lt hgt) (g₁ k).2.le)

private lemma coarseGridCell_toSet_subset {d : ℕ} (R : Brick d) (n : Fin d → ℕ)
    (cut : ∀ _k : Fin d, ℕ → ℝ) (hcut0 : ∀ k, cut k 0 = R.lower k)
    (hcutn : ∀ k, cut k (n k) = R.upper k)
    (hcut_strict : ∀ k (r : ℕ), r < n k → cut k r < cut k (r + 1))
    (g : ∀ k : Fin d, Fin (n k)) :
    (coarseGridCell n cut hcut_strict g).toSet ⊆ R.toSet := by
  intro x hx k
  refine ⟨?_, ?_⟩
  · rw [← hcut0 k]
    exact (coarseCut_monotone_le (hcut_strict k) (Nat.zero_le _) (g k).2.le).trans (hx k).1
  · rw [← hcutn k]
    exact (hx k).2.trans (coarseCut_monotone_le (hcut_strict k) (Nat.succ_le_of_lt (g k).2) le_rfl)

private lemma toSet_eq_iUnion_coarseGridCell {d : ℕ} (R : Brick d) (n : Fin d → ℕ)
    (hn : ∀ k, 1 ≤ n k) (cut : ∀ _k : Fin d, ℕ → ℝ) (hcut0 : ∀ k, cut k 0 = R.lower k)
    (hcutn : ∀ k, cut k (n k) = R.upper k)
    (hcut_strict : ∀ k (r : ℕ), r < n k → cut k r < cut k (r + 1)) :
    R.toSet = ⋃ g : (∀ k : Fin d, Fin (n k)), (coarseGridCell n cut hcut_strict g).toSet := by
  refine le_antisymm (fun x hx ↦ ?_)
    (Set.iUnion_subset fun g ↦ coarseGridCell_toSet_subset R n cut hcut0 hcutn hcut_strict g)
  choose g hg using fun k : Fin d ↦
    exists_coarseCut_bracket (hn k) (hcut0 k ▸ (hx k).1) (hcutn k ▸ (hx k).2)
  exact Set.mem_iUnion.mpr ⟨g, fun k ↦ hg k⟩

/-- A product of monotone positive natural numbers `M : Fin d → ℕ` (`1 ≤ M 0`) is positive,
so `Fin (∏ k : Fin d, M k)` is nonempty. -/
theorem nonempty_fin_prod {d : ℕ} (hd : 0 < d) {M : Fin d → ℕ}
    (hM_pos : 1 ≤ M ⟨0, hd⟩) (hM_mono : Monotone M) :
    Nonempty (Fin (∏ k : Fin d, M k)) :=
  ⟨⟨0, Finset.prod_pos fun _ _ ↦
    Nat.succ_le_iff.mp (hM_pos.trans (hM_mono (Fin.mk_le_mk.mpr (Nat.zero_le _))))⟩⟩

/-- **Theorem at the boundary `δ = 0`**: efficient packing of
`M_* = ∏_{k < d} M_k` cubes (`1 ≤ M_0 ≤ ⋯ ≤ M_{d-1}`) with maximum width `w` and size discrepancy
at most `ε` into a brick `S` satisfying `M_k w ≤ S.sideLen k ≤ (M_k + K_S) w` (`0 ≤ K_S`),
with unweighted remainder surface area `brickFamilyWeightedSurf 0 B ≤ C₀ * (M_* / M_0) * w ^ (d - 1)
+ C_M * ν ε * w ^ (d - 1)` where `ν ε → 0` as `ε → 0⁺`. -/
theorem exists_efficient_cube_packing_zero {d : ℕ} (hd : 1 < d) {K_S : ℝ} (hKS : 0 ≤ K_S) :
    ∃ (C₀ : ℝ) (ν : ℝ → ℝ),
      0 < C₀ ∧ Tendsto ν (𝓝[>] 0) (𝓝 0) ∧
      ∀ (M : Fin d → ℕ) (hM_pos : 1 ≤ M ⟨0, by omega⟩) (hM_mono : Monotone M),
        ∃ C_M : ℝ, 0 < C_M ∧
          ∀ (C : Fin (∏ k : Fin d, M k) → Brick d),
            (∀ n, (C n).IsCube) →
            ∀ {ε : ℝ}, 0 < ε →
              (have : Nonempty (Fin (∏ k : Fin d, M k)) :=
                nonempty_fin_prod (by omega) hM_pos hM_mono;
                brickSizeDiscrepancy C ≤ ε) →
              ∀ (S : Brick d),
                (have : Nonempty (Fin (∏ k : Fin d, M k)) :=
                  nonempty_fin_prod (by omega) hM_pos hM_mono;
                  ∀ k : Fin d, (M k : ℝ) * brickMaxWidth C ≤ S.sideLen k ∧
                    S.sideLen k ≤ ((M k : ℝ) + K_S) * brickMaxWidth C) →
                have : Nonempty (Fin (∏ k : Fin d, M k)) :=
                  nonempty_fin_prod (by omega) hM_pos hM_mono
                ∃ (P : Fin (∏ k : Fin d, M k) → Brick d) (m : ℕ) (B : Fin m → Brick d),
                  IsConfigurationOf C P ∧
                  IsBrickRemainderPartition S.toSet P B ∧
                  brickFamilyWeightedSurf 0 B ≤
                    C₀ * (((∏ k : Fin d, M k : ℕ) : ℝ) / ((M ⟨0, by omega⟩ : ℕ) : ℝ)) *
                      (brickMaxWidth C) ^ ((d : ℝ) - 1 + 0) +
                    C_M * ν ε * (brickMaxWidth C) ^ ((d : ℝ) - 1 + 0) := by
  have hd0 : 0 < d := by omega
  have hd1 : 1 ≤ d := by omega
  let N_cell : ℕ := (2 * 3 ^ d + 1) ^ d
  let C₀ : ℝ :=
    ((2 ^ d : ℕ) : ℝ) * (1 + K_S) ^ (d - 1) + 2 * (d : ℝ) * (N_cell : ℝ) + 1
  have hC₀_pos : 0 < C₀ := by positivity
  let ν : ℝ → ℝ := fun ε ↦ ε
  have hν_tendsto : Tendsto ν (𝓝[>] 0) (𝓝 0) := tendsto_nhdsWithin_of_tendsto_nhds tendsto_id
  refine ⟨C₀, ν, hC₀_pos, hν_tendsto, fun M hM_pos hM_mono ↦ ?_⟩
  have hM : ∀ k : Fin d, 1 ≤ M k := fun k ↦
    hM_pos.trans (hM_mono (Fin.mk_le_mk.mpr (Nat.zero_le _)))
  let M_star : ℕ := ∏ k : Fin d, M k
  let k_max : Fin d := ⟨d - 1, Nat.sub_lt hd0 zero_lt_one⟩
  let M_max : ℕ := M k_max
  have hM_max_pos : 1 ≤ M_max := hM k_max
  have hM_le_max (k : Fin d) : M k ≤ M_max := hM_mono (Nat.le_sub_one_of_lt k.isLt)
  let N_grid : ℕ := (2 * M_star + 1) ^ d
  let C_M : ℝ :=
    ((M_star * N_cell : ℕ) : ℝ) * (2 * (M_max : ℝ)) +
    (N_grid : ℝ) * ((2 * (M_max : ℝ)) * (((M_max : ℝ) + K_S) ^ (d - 1))) + 1
  have hCM_pos : 0 < C_M := by positivity
  refine ⟨C_M, hCM_pos, fun C hcube {ε} hε hsd S hS ↦ ?_⟩
  have _ : Nonempty (Fin M_star) := ⟨⟨0, MProd_pos hM⟩⟩
  generalize hw_eq : brickMaxWidth C = w
  have hw_pos : 0 < w := hw_eq ▸ brickMaxWidth_pos C hd0
  have hsd' : brickSizeDiscrepancy C ≤ ε := hsd
  have hS' (k : Fin d) :
      (M k : ℝ) * w ≤ S.sideLen k ∧ S.sideLen k ≤ ((M k : ℝ) + K_S) * w := by
    simpa only [hw_eq] using hS k
  have hcast_d : ((d : ℝ) - 1 + 0) = ((d - 1 : ℕ) : ℝ) := by
    simp [Nat.cast_sub hd1]
  have hw_pow_eq : w ^ ((d : ℝ) - 1 + 0) = w ^ (d - 1) := by
    rw [hcast_d, Real.rpow_natCast]
  let e_idx : (∀ k : Fin d, Fin (M k)) ≃ Fin M_star :=
    (mixedRadixEquiv M hM).trans (sortDescPerm M C)
  let P : Fin M_star → Brick d := fun n ↦ flushCube hd0 M hM C S.lower (e_idx.symm n)
  have hP_conf : IsConfigurationOf C P := by
    simpa [P, e_idx, Equiv.symm_trans_apply] using
      flushCube_isConfigurationOf hd0 M hM C hcube S.lower
  have hP_pack : IsBrickPacking P :=
    (IsBrickPacking.comp_equiv (P := flushCube hd0 M hM C S.lower) e_idx.symm).mpr
      (flushCube_isBrickPacking hd0 M hM C S.lower)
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
  by_cases hε_small : 2 * (M_max : ℝ) * ε < 1
  · -- Small discrepancy regime: `flushCube` fits in `S_box = S.lower + M_k * w`
    let τ : ℝ := (M_max : ℝ) * ε * w
    have hτ_pos : 0 < τ :=
      mul_pos (mul_pos (Nat.cast_pos.mpr hM_max_pos) hε) hw_pos
    have h2τ_lt : 2 * τ < w := by
      dsimp [τ]
      calc
        2 * ((M_max : ℝ) * ε * w) = (2 * (M_max : ℝ) * ε) * w := by ring
        _ < 1 * w := mul_lt_mul_of_pos_right hε_small hw_pos
        _ = w := one_mul w
    let mid₁ : Fin d → ℝ := fun k ↦ S.lower k + (M k : ℝ) * w
    have hlo₁ (k : Fin d) : S.lower k < mid₁ k := by
      have : (0 : ℝ) < (M k : ℝ) := Nat.cast_pos.mpr (hM k)
      exact lt_add_of_pos_right _ (mul_pos this hw_pos)
    have hhi₁ (k : Fin d) : mid₁ k ≤ S.upper k := by
      have := (hS' k).1; simp only [Brick.sideLen_def] at this; dsimp [mid₁]; linarith
    obtain ⟨m₁, B₁, hm₁_le, hpart₁, hB₁_props⟩ := exists_twoCut_remainderPartition S mid₁ hlo₁ hhi₁
    let S_box : Brick d := ⟨S.lower, mid₁, hlo₁⟩
    have hP_sub_box : ∀ n : Fin M_star, (P n).toSet ⊆ S_box.toSet := by
      intro n x hx k
      let i := e_idx.symm n
      have hlo_ge : S_box.lower k ≤ (P n).lower k :=
        flushCube_lower_ge hd0 M hM C S.lower i k
      have hup_le : (P n).upper k ≤ S_box.upper k := by
        have hu := flushCube_upper_le hd0 M hM C S.lower i k
        dsimp only at hu
        rw [hw_eq] at hu
        exact hu
      exact ⟨hlo_ge.trans (hx k).1, (hx k).2.trans hup_le⟩
    -- Coarse cell grid on `S_box` with mesh width `w`
    let n_cell : Fin d → ℕ := M
    have hn_cell_pos (k : Fin d) : 1 ≤ n_cell k := hM k
    let cut_cell : ∀ _k : Fin d, ℕ → ℝ := fun k r ↦ S.lower k + (r : ℝ) * w
    have hcut0 (k : Fin d) : cut_cell k 0 = S_box.lower k := by simp [cut_cell, S_box]
    have hcutn (k : Fin d) : cut_cell k (n_cell k) = S_box.upper k := by
      simp [cut_cell, n_cell, S_box, mid₁]
    have hcut_strict (k : Fin d) (r : ℕ) :
        r < n_cell k → cut_cell k r < cut_cell k (r + 1) := by
      intro _; dsimp [cut_cell]; push_cast; linarith
    let CellIdx := ∀ k : Fin d, Fin (M k)
    let G_c : CellIdx → Brick d := coarseGridCell n_cell cut_cell hcut_strict
    have hGc_side (g : CellIdx) (k : Fin d) : (G_c g).sideLen k = w := by
      simp only [G_c, coarseGridCell, Brick.sideLen_def, cut_cell]
      push_cast; ring
    choose m_g B_g hm_g_le hB_g_sub hB_g_disjP hB_g_disjB hB_g_cov hB_g_side using
      fun g : CellIdx ↦ cell_restricted_remainderPartition (G_c g) P hP_pack
    let RemIdx := Σ g : CellIdx, Fin (m_g g)
    let m₂ : ℕ := Fintype.card RemIdx
    let e₂ : Fin m₂ ≃ RemIdx := (Fintype.equivFin RemIdx).symm
    let B₂ : Fin m₂ → Brick d := fun j ↦ B_g (e₂ j).1 (e₂ j).2
    have hpart₂ : IsBrickRemainderPartition S_box.toSet P B₂ := by
      refine ⟨⟨?_, ?_⟩, ?_⟩
      · rintro (n₁ | j₁) (n₂ | j₂) hne
        · exact hP_pack (fun h ↦ hne (congrArg Sum.inl h))
        · simp only [Sum.elim_inl, Sum.elim_inr, Brick.interior_toSet_eq_openSet]
          exact (hB_g_disjP (e₂ j₂).1 (e₂ j₂).2 n₁).symm
        · simp only [Sum.elim_inl, Sum.elim_inr, Brick.interior_toSet_eq_openSet]
          exact hB_g_disjP (e₂ j₁).1 (e₂ j₁).2 n₂
        · simp only [Sum.elim_inr, Brick.interior_toSet_eq_openSet]
          have hjne : e₂ j₁ ≠ e₂ j₂ := fun h ↦ hne (congrArg Sum.inr (e₂.injective h))
          by_cases hg : (e₂ j₁).1 = (e₂ j₂).1
          · rcases hq₁ : e₂ j₁ with ⟨g₁, r₁⟩
            rcases hq₂ : e₂ j₂ with ⟨g₂, r₂⟩
            rw [hq₁, hq₂] at hg hjne
            change g₁ = g₂ at hg
            subst hg
            have hrne : r₁ ≠ r₂ := fun h ↦ hjne (by rw [h])
            dsimp only [B₂]
            rw [hq₁, hq₂]
            exact hB_g_disjB g₁ hrne
          · have hG_disj := coarseGridCell_pairwise_disjoint n_cell cut_cell hcut_strict hg
            have hsub1 : (B₂ j₁).openSet ⊆ (G_c (e₂ j₁).1).openSet := by
              have hsub : (B₂ j₁).openSet ⊆ (G_c (e₂ j₁).1).toSet :=
                (Brick.openSet_subset_toSet _).trans (hB_g_sub (e₂ j₁).1 (e₂ j₁).2)
              simpa [Brick.interior_toSet_eq_openSet] using
                interior_maximal hsub (Brick.isOpen_openSet _)
            have hsub2 : (B₂ j₂).openSet ⊆ (G_c (e₂ j₂).1).openSet := by
              have hsub : (B₂ j₂).openSet ⊆ (G_c (e₂ j₂).1).toSet :=
                (Brick.openSet_subset_toSet _).trans (hB_g_sub (e₂ j₂).1 (e₂ j₂).2)
              simpa [Brick.interior_toSet_eq_openSet] using
                interior_maximal hsub (Brick.isOpen_openSet _)
            exact hG_disj.mono hsub1 hsub2
      · rintro (n | j)
        · exact hP_sub_box n
        · exact (hB_g_sub (e₂ j).1 (e₂ j).2).trans
            (coarseGridCell_toSet_subset S_box n_cell cut_cell hcut0 hcutn hcut_strict (e₂ j).1)
      · refine le_antisymm ?_
          (Set.union_subset (Set.iUnion_subset hP_sub_box)
            (Set.iUnion_subset fun j ↦ (hB_g_sub (e₂ j).1 (e₂ j).2).trans
              (coarseGridCell_toSet_subset S_box n_cell cut_cell hcut0 hcutn hcut_strict (e₂ j).1)))
        rw [toSet_eq_iUnion_coarseGridCell S_box n_cell hn_cell_pos cut_cell hcut0 hcutn
          hcut_strict]
        refine Set.iUnion_subset fun g ↦ (hB_g_cov g).trans ?_
        refine Set.union_subset_union_right _ (Set.iUnion_subset fun r ↦ ?_)
        have heq : (B_g g r).toSet = (B₂ (e₂.symm ⟨g, r⟩)).toSet := by
          dsimp only [B₂]; rw [Equiv.apply_symm_apply]
        rw [heq]
        exact Set.subset_iUnion (fun j ↦ (B₂ j).toSet) (e₂.symm ⟨g, r⟩)
    have hpart_sum : IsBrickRemainderPartition S.toSet P (Sum.elim B₁ B₂) :=
      isBrickRemainderPartition_trans hpart₁ hpart₂
    let m_tot := m₁ + m₂
    let e_fin : Fin m_tot ≃ Fin m₁ ⊕ Fin m₂ := finSumFinEquiv.symm
    let B_fin : Fin m_tot → Brick d := Sum.elim B₁ B₂ ∘ e_fin
    have hpart_fin : IsBrickRemainderPartition S.toSet P B_fin := by
      refine ⟨⟨?_, ?_⟩, ?_⟩
      · rintro (i₁ | j₁) (i₂ | j₂) hne
        · exact hpart_sum.1.1 (fun h ↦ hne (congrArg Sum.inl (Sum.inl.inj h)))
        · exact hpart_sum.1.1 (show Sum.inl i₁ ≠ Sum.inr (e_fin j₂) by simp)
        · exact hpart_sum.1.1 (show Sum.inr (e_fin j₁) ≠ Sum.inl i₂ by simp)
        · exact hpart_sum.1.1 (fun h ↦ hne (congrArg Sum.inr (e_fin.injective (Sum.inr.inj h))))
      · rintro (i | j)
        · exact hpart_sum.1.2 (Sum.inl i)
        · exact hpart_sum.1.2 (Sum.inr (e_fin j))
      · rw [hpart_sum.2]; congr 1
        ext x; simp only [Set.mem_iUnion, B_fin, Function.comp_apply]
        exact ⟨fun ⟨r, hr⟩ ↦ ⟨e_fin.symm r, by simpa using hr⟩, fun ⟨j, hj⟩ ↦ ⟨e_fin j, hj⟩⟩
    -- Surface area of outer remainder `B₁`
    have hsurf_B₁ :
        brickFamilyWeightedSurf 0 B₁ ≤
          ((2 ^ d : ℕ) : ℝ) * (1 + K_S) ^ (d - 1) *
            ((M_star : ℝ) / ((M ⟨0, hd0⟩ : ℕ) : ℝ)) * w ^ (d - 1) := by
      have hB₁_j (j : Fin m₁) :
          (B₁ j).weightedSurf 0 ≤
            (1 + K_S) ^ (d - 1) * ((M_star : ℝ) / ((M ⟨0, hd0⟩ : ℕ) : ℝ)) * w ^ (d - 1) := by
        obtain ⟨⟨k₀, hk₀_eq⟩, hside_le⟩ := hB₁_props j
        have hthick : (B₁ j).sideLen k₀ ≤ K_S * w := by
          rw [hk₀_eq]; dsimp only [mid₁]
          have := (hS' k₀).2; simp only [Brick.sideLen_def] at this; linarith
        let b : Fin d → ℝ := fun k ↦ (1 + K_S) * ((M k : ℝ) * w)
        have hab : ∀ k : Fin d, K_S * w ≤ b k := fun k ↦ by
          dsimp [b]
          have hMk1 : (1 : ℝ) ≤ (M k : ℝ) := Nat.one_le_cast.mpr (hM k)
          have hKmul : K_S ≤ K_S * (M k : ℝ) :=
            (mul_one K_S).symm.trans_le (mul_le_mul_of_nonneg_left hMk1 hKS)
          nlinarith [hw_pos.le]
        have hb : ∀ k : Fin d, (B₁ j).sideLen k ≤ b k := fun k ↦ by
          refine (hside_le k).trans ((hS' k).2.trans ?_)
          dsimp [b]
          have hMk1 : (1 : ℝ) ≤ (M k : ℝ) := Nat.one_le_cast.mpr (hM k)
          have hKmul : K_S ≤ K_S * (M k : ℝ) :=
            (mul_one K_S).symm.trans_le (mul_le_mul_of_nonneg_left hMk1 hKS)
          nlinarith [hw_pos.le]
        have hws := weightedSurf_le_rpow_mul_prod_erase hd1 le_rfl (B₁ j) k₀
          (mul_nonneg hKS hw_pos.le) hthick b hab hb
        rw [Real.rpow_zero, one_mul] at hws
        have hprod_b :
            ∏ k ∈ Finset.univ.erase k₀, b k ≤
              (1 + K_S) ^ (d - 1) * ((M_star : ℝ) / ((M ⟨0, hd0⟩ : ℕ) : ℝ)) * w ^ (d - 1) := by
          calc
            ∏ k ∈ Finset.univ.erase k₀, b k
                = (1 + K_S) ^ (d - 1) *
                    ((∏ k ∈ Finset.univ.erase k₀, (M k : ℝ)) * w ^ (d - 1)) := by
                  have hcard : (Finset.univ.erase k₀).card = d - 1 := by
                    rw [Finset.card_erase_of_mem (Finset.mem_univ k₀), Finset.card_fin]
                  dsimp [b]
                  rw [Finset.prod_mul_distrib, Finset.prod_mul_distrib, Finset.prod_const,
                    Finset.prod_const, hcard]
            _ ≤ (1 + K_S) ^ (d - 1) * (((M_star : ℝ) / ((M ⟨0, hd0⟩ : ℕ) : ℝ)) * w ^ (d - 1)) := by
                  have : 0 ≤ (1 + K_S) ^ (d - 1) := pow_nonneg (by linarith) _
                  have : 0 ≤ w ^ (d - 1) := pow_nonneg hw_pos.le _
                  gcongr
                  exact hprod_div k₀
            _ = (1 + K_S) ^ (d - 1) * ((M_star : ℝ) / ((M ⟨0, hd0⟩ : ℕ) : ℝ)) * w ^ (d - 1) := by
                  ring
        exact hws.trans hprod_b
      calc
        brickFamilyWeightedSurf 0 B₁
            ≤ ∑ _j : Fin m₁, ((1 + K_S) ^ (d - 1) *
                ((M_star : ℝ) / ((M ⟨0, hd0⟩ : ℕ) : ℝ)) * w ^ (d - 1)) :=
              Finset.sum_le_sum fun j _ ↦ hB₁_j j
        _ = (m₁ : ℝ) * ((1 + K_S) ^ (d - 1) *
              ((M_star : ℝ) / ((M ⟨0, hd0⟩ : ℕ) : ℝ)) * w ^ (d - 1)) := by
              rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        _ ≤ ((2 ^ d : ℕ) : ℝ) * (1 + K_S) ^ (d - 1) *
              ((M_star : ℝ) / ((M ⟨0, hd0⟩ : ℕ) : ℝ)) * w ^ (d - 1) := by
              have hm₁_r : (m₁ : ℝ) ≤ ((2 ^ d : ℕ) : ℝ) := Nat.cast_le.mpr hm₁_le
              have hr_nn : 0 ≤ (1 + K_S) ^ (d - 1) *
                  ((M_star : ℝ) / ((M ⟨0, hd0⟩ : ℕ) : ℝ)) * w ^ (d - 1) := by positivity
              exact (mul_le_mul_of_nonneg_right hm₁_r hr_nn).trans_eq (by ring)
    -- Uniform bound `m_g g ≤ N_cell` on every coarse cell `g`
    have hm_g_bound (g : CellIdx) : m_g g ≤ N_cell := by
      let I_g : Finset (Fin M_star) :=
        @Finset.filter (Fin M_star) (fun n : Fin M_star ↦ ¬ Disjoint (G_c g).openSet (P n).openSet)
          (Classical.decPred _) Finset.univ
      have hnear (n : Fin M_star) (hn : n ∈ I_g) (k : Fin d) :
          (g k).1 - 1 ≤ (e_idx.symm n k).1 ∧ (e_idx.symm n k).1 ≤ (g k).1 + 1 := by
        have hnd : ¬ Disjoint (G_c g).openSet (P n).openSet :=
          (@Finset.mem_filter _ _ (Classical.decPred _) _ _).mp hn |>.2
        obtain ⟨x, hxG, hxP⟩ := Set.not_disjoint_iff.mp hnd
        let i := e_idx.symm n
        have hb := flushCube_lower_upper_bounds hd0 M hM M_max hM_le_max C S.lower hε hsd' i k
        dsimp only at hb
        rw [hw_eq] at hb
        have hxGk := hxG k
        have hxPk := hxP k
        dsimp only [G_c, coarseGridCell, cut_cell] at hxGk
        have hlt1 : ((g k).1 : ℝ) * w < (((i k).1 + 2 : ℕ) : ℝ) * w := by
          have : (((i k).1 + 2 : ℕ) : ℝ) * w = (((i k).1 + 1 : ℕ) : ℝ) * w + w := by
            push_cast; ring
          linarith [hxGk.1, hxPk.2, hb.2.2.2]
        have hlt2 : ((i k).1 : ℝ) * w < (((g k).1 + 2 : ℕ) : ℝ) * w := by
          have : (((g k).1 + 2 : ℕ) : ℝ) * w = (((g k).1 + 1 : ℕ) : ℝ) * w + w := by
            push_cast; ring
          linarith [hxGk.2, hxPk.1, hb.1]
        have hnat1 : (g k).1 < (i k).1 + 2 := by
          have : ((g k).1 : ℝ) < (((i k).1 + 2 : ℕ) : ℝ) := lt_of_mul_lt_mul_right hlt1 hw_pos.le
          exact_mod_cast this
        have hnat2 : (i k).1 < (g k).1 + 2 := by
          have : ((i k).1 : ℝ) < (((g k).1 + 2 : ℕ) : ℝ) := lt_of_mul_lt_mul_right hlt2 hw_pos.le
          exact_mod_cast this
        change (g k).1 - 1 ≤ (i k).1 ∧ (i k).1 ≤ (g k).1 + 1
        omega
      let φ : {n : Fin M_star // n ∈ I_g} →
          (∀ k : Fin d, Finset.Icc ((g k).1 - 1) ((g k).1 + 1)) := fun q k ↦
        ⟨(e_idx.symm q.1 k).1, Finset.mem_Icc.mpr (hnear q.1 q.2 k)⟩
      have hφ_inj : Function.Injective φ := by
        intro q₁ q₂ heq
        apply Subtype.ext
        apply e_idx.symm.injective
        funext k
        exact Fin.ext (congrArg Subtype.val (congrFun heq k))
      have hcard_Ig : I_g.card ≤ 3 ^ d := by
        calc
          I_g.card = Fintype.card {n : Fin M_star // n ∈ I_g} := (Fintype.card_coe I_g).symm
          _ ≤ Fintype.card (∀ k : Fin d, Finset.Icc ((g k).1 - 1) ((g k).1 + 1)) :=
                Fintype.card_le_of_injective φ hφ_inj
          _ = ∏ k : Fin d, (Finset.Icc ((g k).1 - 1) ((g k).1 + 1)).card := by
                simp [Fintype.card_pi]
          _ ≤ ∏ _k : Fin d, 3 := by
                refine Finset.prod_le_prod fun k _ ↦ ?_
                have hsub : Finset.Icc ((g k).1 - 1) ((g k).1 + 1) ⊆
                    ({(g k).1 - 1, (g k).1, (g k).1 + 1} : Finset ℕ) := by
                  intro m hm; simp only [Finset.mem_Icc] at hm
                  simp only [Finset.mem_insert, Finset.mem_singleton]; omega
                exact (Finset.card_le_card hsub).trans
                  ((Finset.card_insert_le _ _).trans
                    (add_le_add_left (Finset.card_insert_le _ _) 1))
          _ = 3 ^ d := by simp
      have hmg' : m_g g ≤ (2 * I_g.card + 1) ^ d := by
        convert hm_g_le g
      exact hmg'.trans (Nat.pow_le_pow_left (by omega) d)
    -- Surface area of inner remainder `B₂` via boundary vs strict-interior coarse cells
    have hsurf_B₂ :
        brickFamilyWeightedSurf 0 B₂ ≤
          2 * (d : ℝ) * (N_cell : ℝ) *
            ((M_star : ℝ) / ((M ⟨0, hd0⟩ : ℕ) : ℝ)) * w ^ (d - 1) +
          C_M * ε * w ^ (d - 1) := by
      have hsum_cells :
          brickFamilyWeightedSurf 0 B₂ =
            ∑ g : CellIdx, brickFamilyWeightedSurf 0 (B_g g) := by
        simp only [brickFamilyWeightedSurf_def, B₂]
        rw [Fintype.sum_equiv e₂ _ (fun x : RemIdx ↦ (B_g x.1 x.2).weightedSurf 0) (fun _ ↦ rfl),
          Fintype.sum_sigma]
      let BdyCells : Finset CellIdx :=
        Finset.univ.filter fun g : CellIdx ↦ ∃ k : Fin d, (g k).1 = 0 ∨ (g k).1 + 1 = M k
      let IntCells : Finset CellIdx :=
        Finset.univ.filter fun g : CellIdx ↦ ∀ k : Fin d, 0 < (g k).1 ∧ (g k).1 + 1 < M k
      have hsplit_cells :
          ∑ g : CellIdx, brickFamilyWeightedSurf 0 (B_g g) ≤
            (∑ g ∈ BdyCells, brickFamilyWeightedSurf 0 (B_g g)) +
            (∑ g ∈ IntCells, brickFamilyWeightedSurf 0 (B_g g)) := by
        rw [← Finset.sum_union_inter]
        have hcov : (Finset.univ : Finset CellIdx) ⊆ BdyCells ∪ IntCells := by
          intro g _
          rw [Finset.mem_union]
          by_cases hbdy : ∃ k : Fin d, (g k).1 = 0 ∨ (g k).1 + 1 = M k
          · exact Or.inl (Finset.mem_filter.mpr ⟨Finset.mem_univ g, hbdy⟩)
          · push Not at hbdy
            exact Or.inr (Finset.mem_filter.mpr
              ⟨Finset.mem_univ g, fun k ↦ ⟨Nat.pos_of_ne_zero (hbdy k).1,
                lt_of_le_of_ne (g k).isLt (hbdy k).2⟩⟩)
        have h1 : ∑ g : CellIdx, brickFamilyWeightedSurf 0 (B_g g) ≤
            ∑ g ∈ BdyCells ∪ IntCells, brickFamilyWeightedSurf 0 (B_g g) :=
          Finset.sum_le_sum_of_subset_of_nonneg hcov fun _ _ _ ↦
            Finset.sum_nonneg fun _ _ ↦ Brick.weightedSurf_nonneg _ _
        have h2 : 0 ≤ ∑ g ∈ BdyCells ∩ IntCells, brickFamilyWeightedSurf 0 (B_g g) :=
          Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ Brick.weightedSurf_nonneg _ _
        linarith
      have hBdy_cell_ws (g : CellIdx) :
          brickFamilyWeightedSurf 0 (B_g g) ≤ (N_cell : ℝ) * w ^ (d - 1) := by
        have hj (r : Fin (m_g g)) : (B_g g r).weightedSurf 0 ≤ w ^ (d - 1) := by
          have hall : ∀ k : Fin d, (B_g g r).sideLen k ≤ w := fun k ↦
            (hB_g_side g r k).trans (le_of_eq (hGc_side g k))
          have hws := weightedSurf_le_rpow_of_all_le hd1 le_rfl (B_g g r) hw_pos hall
          rwa [hcast_d, Real.rpow_natCast] at hws
        calc
          brickFamilyWeightedSurf 0 (B_g g)
              ≤ ∑ _r : Fin (m_g g), w ^ (d - 1) := Finset.sum_le_sum fun r _ ↦ hj r
          _ = (m_g g : ℝ) * w ^ (d - 1) := by simp
          _ ≤ (N_cell : ℝ) * w ^ (d - 1) :=
                mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (hm_g_bound g))
                  (pow_nonneg hw_pos.le _)
      have hBdy_card :
          (BdyCells.card : ℝ) ≤
            2 * (d : ℝ) * ((M_star : ℝ) / ((M ⟨0, hd0⟩ : ℕ) : ℝ)) := by
        let Slice (k₀ : Fin d) : Finset CellIdx :=
          Finset.univ.filter fun g : CellIdx ↦ (g k₀).1 = 0 ∨ (g k₀).1 + 1 = M k₀
        have hbdy_sub : BdyCells ⊆ Finset.univ.biUnion Slice := by
          intro g hg
          obtain ⟨k₀, hk₀⟩ := (Finset.mem_filter.mp hg).2
          exact Finset.mem_biUnion.mpr ⟨k₀, Finset.mem_univ k₀,
            Finset.mem_filter.mpr ⟨Finset.mem_univ g, hk₀⟩⟩
        have hslice_card (k₀ : Fin d) :
            ((Slice k₀).card : ℝ) ≤
              2 * ((M_star : ℝ) / ((M ⟨0, hd0⟩ : ℕ) : ℝ)) := by
          let Allowed : Finset (Fin (M k₀)) :=
            Finset.univ.filter fun r : Fin (M k₀) ↦ r.1 = 0 ∨ r.1 + 1 = M k₀
          have hAllowed_card : Allowed.card ≤ 2 := by
            have himg : Allowed.image Fin.val ⊆ ({0, M k₀ - 1} : Finset ℕ) := by
              intro m hm
              obtain ⟨r, hr, rfl⟩ := Finset.mem_image.mp hm
              have hrP := (Finset.mem_filter.mp hr).2
              have hrlt := r.isLt
              simp only [Finset.mem_insert, Finset.mem_singleton]; omega
            rw [← Finset.card_image_of_injective Allowed Fin.val_injective]
            exact (Finset.card_le_card himg).trans (Finset.card_insert_le _ _)
          let e_split := (Equiv.piSplitAt k₀ (fun k : Fin d ↦ Fin (M k))).symm
          have hslice_sub :
              Slice k₀ ⊆
                (Allowed ×ˢ (Finset.univ : Finset (∀ k : {k // k ≠ k₀}, Fin (M k.1)))).image
                  e_split := by
            intro g hg
            refine Finset.mem_image.mpr
              ⟨(g k₀, fun k ↦ g k.1), Finset.mem_product.mpr ⟨?_, Finset.mem_univ _⟩, ?_⟩
            · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hg).2⟩
            · exact Equiv.symm_apply_apply _ g
          have hnat_card :
              (Slice k₀).card ≤ 2 * ∏ k ∈ Finset.univ.erase k₀, M k := by
            calc
              (Slice k₀).card
                  ≤ ((Allowed ×ˢ
                      (Finset.univ : Finset (∀ k : {k // k ≠ k₀}, Fin (M k.1)))).image
                        e_split).card := Finset.card_le_card hslice_sub
              _ ≤ (Allowed ×ˢ (Finset.univ : Finset (∀ k : {k // k ≠ k₀}, Fin (M k.1)))).card :=
                    Finset.card_image_le
              _ = Allowed.card * Fintype.card (∀ k : {k // k ≠ k₀}, Fin (M k.1)) := by
                    rw [Finset.card_product, Finset.card_univ]
              _ = Allowed.card * ∏ k ∈ Finset.univ.erase k₀, M k := by
                    congr 1
                    simp only [Fintype.card_pi, Fintype.card_fin]
                    refine Finset.prod_bij (fun k _ ↦ k.1)
                      (fun k _ ↦ Finset.mem_erase.mpr ⟨k.2, Finset.mem_univ _⟩)
                      (fun _ _ _ _ h ↦ Subtype.ext h)
                      (fun k hk ↦ ⟨⟨k, (Finset.mem_erase.mp hk).1⟩, Finset.mem_univ _, rfl⟩)
                      (fun _ _ ↦ rfl)
              _ ≤ 2 * ∏ k ∈ Finset.univ.erase k₀, M k :=
                    Nat.mul_le_mul_right _ hAllowed_card
          have hcast_card :
              ((Slice k₀).card : ℝ) ≤ 2 * ∏ k ∈ Finset.univ.erase k₀, (M k : ℝ) := by
            exact_mod_cast hnat_card
          calc
            ((Slice k₀).card : ℝ)
                ≤ 2 * ∏ k ∈ Finset.univ.erase k₀, (M k : ℝ) := hcast_card
            _ ≤ 2 * ((M_star : ℝ) / ((M ⟨0, hd0⟩ : ℕ) : ℝ)) :=
                  mul_le_mul_of_nonneg_left (hprod_div k₀) (by positivity)
        calc
          (BdyCells.card : ℝ) ≤ ((Finset.univ.biUnion Slice).card : ℝ) :=
                Nat.cast_le.mpr (Finset.card_le_card hbdy_sub)
          _ ≤ ∑ k₀ : Fin d, ((Slice k₀).card : ℝ) := by
                exact_mod_cast Finset.card_biUnion_le
          _ ≤ ∑ _k₀ : Fin d, (2 * ((M_star : ℝ) / ((M ⟨0, hd0⟩ : ℕ) : ℝ))) :=
                Finset.sum_le_sum fun k₀ _ ↦ hslice_card k₀
          _ = 2 * (d : ℝ) * ((M_star : ℝ) / ((M ⟨0, hd0⟩ : ℕ) : ℝ)) := by
                rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
                ring
      have hBdy_sum :
          ∑ g ∈ BdyCells, brickFamilyWeightedSurf 0 (B_g g) ≤
            2 * (d : ℝ) * (N_cell : ℝ) *
              ((M_star : ℝ) / ((M ⟨0, hd0⟩ : ℕ) : ℝ)) * w ^ (d - 1) := by
        calc
          ∑ g ∈ BdyCells, brickFamilyWeightedSurf 0 (B_g g)
              ≤ ∑ _g ∈ BdyCells, ((N_cell : ℝ) * w ^ (d - 1)) :=
                Finset.sum_le_sum fun g _ ↦ hBdy_cell_ws g
          _ = (BdyCells.card : ℝ) * ((N_cell : ℝ) * w ^ (d - 1)) := by simp
          _ ≤ (2 * (d : ℝ) * ((M_star : ℝ) / ((M ⟨0, hd0⟩ : ℕ) : ℝ))) *
                ((N_cell : ℝ) * w ^ (d - 1)) :=
                mul_le_mul_of_nonneg_right hBdy_card (by positivity)
          _ = 2 * (d : ℝ) * (N_cell : ℝ) *
                ((M_star : ℝ) / ((M ⟨0, hd0⟩ : ℕ) : ℝ)) * w ^ (d - 1) := by ring
      -- Strict interior cells: every remainder brick has ≥ 2 thin sides ≤ 2 * τ
      have hInt_cell_ws (g : CellIdx) (hg : g ∈ IntCells) :
          brickFamilyWeightedSurf 0 (B_g g) ≤
            (N_cell : ℝ) * (2 * (M_max : ℝ)) * ε * w ^ (d - 1) := by
        have hg_strict := (Finset.mem_filter.mp hg).2
        have hj (r : Fin (m_g g)) :
            (B_g g r).weightedSurf 0 ≤ (2 * (M_max : ℝ)) * ε * w ^ (d - 1) := by
          let R := B_g g r
          have htwo_thin :
              ∃ k₁ k₂ : Fin d, k₁ ≠ k₂ ∧ R.sideLen k₁ ≤ 2 * τ ∧ R.sideLen k₂ ≤ 2 * τ := by
            by_contra hnot
            have hex_k₀ : ∃ k₀ : Fin d, ∀ k : Fin d, k ≠ k₀ → 2 * τ < R.sideLen k := by
              by_cases hex1 : ∃ k₀ : Fin d, R.sideLen k₀ ≤ 2 * τ
              · obtain ⟨k₀, hk₀⟩ := hex1
                refine ⟨k₀, fun k hk ↦ ?_⟩
                by_contra hle; push Not at hle
                exact hnot ⟨k₀, k, hk.symm, hk₀, hle⟩
              · push Not at hex1
                exact ⟨⟨0, hd0⟩, fun k _ ↦ hex1 k⟩
            obtain ⟨k₀, hk₀_wide⟩ := hex_k₀
            let x_mid : EuclideanSpace ℝ (Fin d) :=
              WithLp.toLp 2 fun k ↦ (R.lower k + R.upper k) / 2
            have hx_open : x_mid ∈ R.openSet := fun k ↦ by
              have hlt := R.lower_lt_upper k
              dsimp [x_mid]; constructor <;> linarith
            have hx_sub : x_mid ∈ (G_c g).toSet :=
              hB_g_sub g r (Brick.openSet_subset_toSet R hx_open)
            have hx_cell (k : Fin d) :
                S.lower k + ((g k).1 : ℝ) * brickMaxWidth C ≤ x_mid k ∧
                x_mid k ≤ S.lower k + (((g k).1 + 1 : ℕ) : ℝ) * brickMaxWidth C := by
              rw [hw_eq]
              have hk := hx_sub k
              dsimp only [G_c, coarseGridCell, cut_cell] at hk
              exact hk
            have hx_cross : ∃ k₀' : Fin d, ∀ k : Fin d, k ≠ k₀' →
                S.lower k + ((g k).1 : ℝ) * brickMaxWidth C +
                  (M_max : ℝ) * ε * brickMaxWidth C ≤ x_mid k ∧
                x_mid k ≤ S.lower k + (((g k).1 + 1 : ℕ) : ℝ) * brickMaxWidth C -
                  (M_max : ℝ) * ε * brickMaxWidth C := by
              refine ⟨k₀, fun k hk ↦ ?_⟩
              rw [hw_eq]
              have hwide := hk₀_wide k hk
              have hR_sub := hB_g_sub g r
              have hlo_mem : WithLp.toLp 2 R.lower ∈ (G_c g).toSet :=
                hR_sub (fun l ↦ ⟨le_rfl, R.lower_le_upper l⟩)
              have hhi_mem : WithLp.toLp 2 R.upper ∈ (G_c g).toSet :=
                hR_sub (fun l ↦ ⟨R.lower_le_upper l, le_rfl⟩)
              have hlo_k : S.lower k + ((g k).1 : ℝ) * w ≤ R.lower k := by
                have hk' := (hlo_mem k).1
                dsimp only [G_c, coarseGridCell, cut_cell] at hk'
                exact hk'
              have hhi_k : R.upper k ≤ S.lower k + (((g k).1 + 1 : ℕ) : ℝ) * w := by
                have hk' := (hhi_mem k).2
                dsimp only [G_c, coarseGridCell, cut_cell] at hk'
                exact hk'
              simp only [Brick.sideLen_def] at hwide
              dsimp [x_mid, τ] at hwide ⊢
              constructor <;> linarith
            have hτ_lt' :
                2 * ((M_max : ℝ) * ε * brickMaxWidth C) < brickMaxWidth C := by
              rw [hw_eq]; exact h2τ_lt
            obtain ⟨i, hi_mem⟩ := flushCube_cross_cover hd0 M hM M_max hM_le_max C S.lower hε hsd'
              hτ_lt' g hg_strict x_mid hx_cell hx_cross
            have hdisj := disjoint_openSet_toSet_of_disjoint_openSet R (P (e_idx i))
              (hB_g_disjP g r (e_idx i))
            have hP_eq : P (e_idx i) = flushCube hd0 M hM C S.lower i := by
              simp [P]
            rw [hP_eq] at hdisj
            exact Set.disjoint_left.mp hdisj hx_open hi_mem
          obtain ⟨k₁, k₂, hk_ne, hk₁_thin, hk₂_thin⟩ := htwo_thin
          have hall : ∀ k : Fin d, R.sideLen k ≤ w := fun k ↦
            (hB_g_side g r k).trans (le_of_eq (hGc_side g k))
          have hws := weightedSurf_zero_le_of_two_thin hd R (by positivity) hall
            hk_ne hk₁_thin hk₂_thin
          have hw_split : w ^ (d - 1) = w * w ^ (d - 2) := by
            have hd2 : d - 1 = (d - 2) + 1 := by omega
            rw [hd2, pow_succ']
          calc
            R.weightedSurf 0 ≤ (2 * τ) * w ^ (d - 2) := hws
            _ = (2 * (M_max : ℝ)) * ε * (w * w ^ (d - 2)) := by dsimp [τ]; ring
            _ = (2 * (M_max : ℝ)) * ε * w ^ (d - 1) := by rw [← hw_split]
        calc
          brickFamilyWeightedSurf 0 (B_g g)
              ≤ ∑ _r : Fin (m_g g), ((2 * (M_max : ℝ)) * ε * w ^ (d - 1)) :=
                Finset.sum_le_sum fun r _ ↦ hj r
          _ = (m_g g : ℝ) * ((2 * (M_max : ℝ)) * ε * w ^ (d - 1)) := by simp
          _ ≤ (N_cell : ℝ) * ((2 * (M_max : ℝ)) * ε * w ^ (d - 1)) :=
                mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (hm_g_bound g)) (by positivity)
          _ = (N_cell : ℝ) * (2 * (M_max : ℝ)) * ε * w ^ (d - 1) := by ring
      have hInt_card : (IntCells.card : ℝ) ≤ (M_star : ℝ) := by
        have hnat : IntCells.card ≤ M_star := by
          calc
            IntCells.card ≤ Fintype.card CellIdx := Finset.card_le_univ IntCells
            _ = M_star := by simp [CellIdx, Fintype.card_pi, M_star]
        exact_mod_cast hnat
      have hInt_sum :
          ∑ g ∈ IntCells, brickFamilyWeightedSurf 0 (B_g g) ≤ C_M * ε * w ^ (d - 1) := by
        calc
          ∑ g ∈ IntCells, brickFamilyWeightedSurf 0 (B_g g)
              ≤ ∑ _g ∈ IntCells,
                  ((N_cell : ℝ) * (2 * (M_max : ℝ)) * ε * w ^ (d - 1)) :=
                Finset.sum_le_sum fun g hg ↦ hInt_cell_ws g hg
          _ = (IntCells.card : ℝ) *
                ((N_cell : ℝ) * (2 * (M_max : ℝ)) * ε * w ^ (d - 1)) := by simp
          _ ≤ (M_star : ℝ) *
                ((N_cell : ℝ) * (2 * (M_max : ℝ)) * ε * w ^ (d - 1)) :=
                mul_le_mul_of_nonneg_right hInt_card (by positivity)
          _ ≤ C_M * ε * w ^ (d - 1) := by
                dsimp [C_M]
                have h1 : 0 ≤ (N_grid : ℝ) *
                    ((2 * (M_max : ℝ)) * (((M_max : ℝ) + K_S) ^ (d - 1))) *
                      ε * w ^ (d - 1) := by positivity
                have h2 : 0 ≤ ε * w ^ (d - 1) := by positivity
                have h3 :
                    ((M_star * N_cell : ℕ) : ℝ) * (2 * (M_max : ℝ)) *
                      ε * w ^ (d - 1) =
                    (M_star : ℝ) * ((N_cell : ℝ) * (2 * (M_max : ℝ)) * ε * w ^ (d - 1)) := by
                  push_cast; ring
                linarith
      rw [hsum_cells]
      linarith [hsplit_cells, hBdy_sum, hInt_sum]
    have hsurf_tot :
        brickFamilyWeightedSurf 0 B_fin ≤
          C₀ * ((M_star : ℝ) / ((M ⟨0, hd0⟩ : ℕ) : ℝ)) * w ^ (d - 1) + C_M * ε * w ^ (d - 1) := by
      have hsum_eq :
          brickFamilyWeightedSurf 0 B_fin =
            brickFamilyWeightedSurf 0 B₁ + brickFamilyWeightedSurf 0 B₂ := by
        simp only [brickFamilyWeightedSurf_def, B_fin, Function.comp_apply]
        rw [Fintype.sum_equiv e_fin _
          (fun x : Fin m₁ ⊕ Fin m₂ ↦ (Sum.elim B₁ B₂ x).weightedSurf 0) (fun _ ↦ rfl),
          Fintype.sum_sum_type]
        simp
      rw [hsum_eq]
      dsimp [C₀]
      have h1 : 0 ≤ ((M_star : ℝ) / ((M ⟨0, hd0⟩ : ℕ) : ℝ)) * w ^ (d - 1) := by positivity
      nlinarith
    refine ⟨P, m_tot, B_fin, hP_conf, hpart_fin, ?_⟩
    rw [hw_eq, hw_pow_eq]
    exact hsurf_tot
  · -- Large discrepancy regime: elementary cell placement and direct grid partition
    push Not at hε_small
    let P_grid : Fin M_star → Brick d := fun n ↦
      let i := e_idx.symm n
      Brick.cube d (fun k ↦ S.lower k + ((i k).1 : ℝ) * w)
        (sortedCubeWidth M hM C i) (sortedCubeWidth_pos M hM C hd0 i)
    have hP_grid_conf : IsConfigurationOf C P_grid := by
      intro n
      rw [sortedSide_eq_iff_isCube_and_width_eq hd0 (hcube n)]
      dsimp only [P_grid]
      refine ⟨Brick.isCube_cube _ _ _, ?_⟩
      rw [Brick.width_cube hd0]
      simp [e_idx, sortedCubeWidth_def]
    have hP_grid_pack : IsBrickPacking P_grid := by
      intro n₁ n₂ hne
      rw [Brick.disjoint_interior_iff_exists_coord_sep]
      have hi_ne : e_idx.symm n₁ ≠ e_idx.symm n₂ := fun h ↦ hne (e_idx.symm.injective h)
      obtain ⟨k, hk⟩ := Function.ne_iff.mp hi_ne
      have hk_val : (e_idx.symm n₁ k).1 ≠ (e_idx.symm n₂ k).1 := Fin.val_ne_of_ne hk
      refine ⟨k, ?_⟩
      rcases lt_or_gt_of_ne hk_val with hlt | hgt
      · left
        dsimp only [P_grid]
        rw [Brick.upper_cube, Brick.lower_cube]
        have hw_le : sortedCubeWidth M hM C (e_idx.symm n₁) ≤ w :=
          hw_eq ▸ sortedCubeWidth_le_max M hM C _
        have hstep : (((e_idx.symm n₁ k).1 + 1 : ℕ) : ℝ) ≤ ((e_idx.symm n₂ k).1 : ℝ) :=
          Nat.cast_le.mpr hlt
        have hstep_w : (((e_idx.symm n₁ k).1 + 1 : ℕ) : ℝ) * w ≤
            ((e_idx.symm n₂ k).1 : ℝ) * w :=
          mul_le_mul_of_nonneg_right hstep hw_pos.le
        have hcast : (((e_idx.symm n₁ k).1 + 1 : ℕ) : ℝ) * w =
            ((e_idx.symm n₁ k).1 : ℝ) * w + w := by push_cast; ring
        linarith
      · right
        dsimp only [P_grid]
        rw [Brick.upper_cube, Brick.lower_cube]
        have hw_le : sortedCubeWidth M hM C (e_idx.symm n₂) ≤ w :=
          hw_eq ▸ sortedCubeWidth_le_max M hM C _
        have hstep : (((e_idx.symm n₂ k).1 + 1 : ℕ) : ℝ) ≤ ((e_idx.symm n₁ k).1 : ℝ) :=
          Nat.cast_le.mpr hgt
        have hstep_w : (((e_idx.symm n₂ k).1 + 1 : ℕ) : ℝ) * w ≤
            ((e_idx.symm n₁ k).1 : ℝ) * w :=
          mul_le_mul_of_nonneg_right hstep hw_pos.le
        have hcast : (((e_idx.symm n₂ k).1 + 1 : ℕ) : ℝ) * w =
            ((e_idx.symm n₂ k).1 : ℝ) * w + w := by push_cast; ring
        linarith
    have hP_sub_S : ∀ n : Fin M_star, (P_grid n).toSet ⊆ S.toSet := by
      intro n x hx k
      have hlo_ge : S.lower k ≤ (P_grid n).lower k := by
        dsimp only [P_grid]
        rw [Brick.lower_cube]
        have : (0 : ℝ) ≤ ((e_idx.symm n k).1 : ℝ) * w := by positivity
        linarith
      have hup_le : (P_grid n).upper k ≤ S.upper k := by
        dsimp only [P_grid]
        rw [Brick.upper_cube]
        have hw_le : sortedCubeWidth M hM C (e_idx.symm n) ≤ w :=
          hw_eq ▸ sortedCubeWidth_le_max M hM C _
        have hstep : (((e_idx.symm n k).1 + 1 : ℕ) : ℝ) ≤ (M k : ℝ) :=
          Nat.cast_le.mpr (e_idx.symm n k).isLt
        have hstep_w : (((e_idx.symm n k).1 + 1 : ℕ) : ℝ) * w ≤ (M k : ℝ) * w :=
          mul_le_mul_of_nonneg_right hstep hw_pos.le
        have hcast : (((e_idx.symm n k).1 + 1 : ℕ) : ℝ) * w =
            ((e_idx.symm n k).1 : ℝ) * w + w := by push_cast; ring
        have hS_up : S.lower k + (M k : ℝ) * w ≤ S.upper k := by
          have := (hS' k).1; simp only [Brick.sideLen_def] at this; linarith
        linarith
      exact ⟨hlo_ge.trans (hx k).1, (hx k).2.trans hup_le⟩
    have hP_in : IsBrickPackingIn P_grid S.toSet := ⟨hP_grid_pack, hP_sub_S⟩
    obtain ⟨m, B, hm_le, hpart, hB_side⟩ := exists_grid_remainderPartition S P_grid hP_in
    let W_box : ℝ := ((M_max : ℝ) + K_S) * w
    have hW_box_pos : 0 < W_box := by positivity
    have hB_ws (j : Fin m) :
        (B j).weightedSurf 0 ≤
          (2 * (M_max : ℝ)) * (((M_max : ℝ) + K_S) ^ (d - 1)) * ε * w ^ (d - 1) := by
      have hall_W (k : Fin d) : (B j).sideLen k ≤ W_box := by
        refine (hB_side j k).trans ((hS' k).2.trans ?_)
        have hle_max : (M k : ℝ) ≤ (M_max : ℝ) := Nat.cast_le.mpr (hM_le_max k)
        dsimp [W_box]
        exact mul_le_mul_of_nonneg_right (by linarith) hw_pos.le
      have hws := weightedSurf_le_rpow_of_all_le hd1 le_rfl (B j) hW_box_pos hall_W
      rw [hcast_d, Real.rpow_natCast] at hws
      have hW_pow : W_box ^ (d - 1) = ((M_max : ℝ) + K_S) ^ (d - 1) * w ^ (d - 1) :=
        mul_pow _ _ _
      rw [hW_pow] at hws
      have hA_nn : 0 ≤ ((M_max : ℝ) + K_S) ^ (d - 1) * w ^ (d - 1) := by positivity
      calc
        (B j).weightedSurf 0 ≤ 1 * (((M_max : ℝ) + K_S) ^ (d - 1) * w ^ (d - 1)) := by linarith
        _ ≤ (2 * (M_max : ℝ) * ε) *
              (((M_max : ℝ) + K_S) ^ (d - 1) * w ^ (d - 1)) :=
            mul_le_mul_of_nonneg_right hε_small hA_nn
        _ = (2 * (M_max : ℝ)) * (((M_max : ℝ) + K_S) ^ (d - 1)) * ε * w ^ (d - 1) := by ring
    refine ⟨P_grid, m, B, hP_grid_conf, hpart, ?_⟩
    rw [hw_eq, hw_pow_eq]
    have hm_r : (m : ℝ) ≤ (N_grid : ℝ) := by
      simp only [Fintype.card_fin] at hm_le
      exact_mod_cast hm_le
    have hsurf_B : brickFamilyWeightedSurf 0 B ≤ C_M * ε * w ^ (d - 1) := by
      calc
        brickFamilyWeightedSurf 0 B
            ≤ ∑ _j : Fin m, ((2 * (M_max : ℝ)) *
                (((M_max : ℝ) + K_S) ^ (d - 1)) * ε * w ^ (d - 1)) :=
              Finset.sum_le_sum fun j _ ↦ hB_ws j
        _ = (m : ℝ) * ((2 * (M_max : ℝ)) *
              (((M_max : ℝ) + K_S) ^ (d - 1)) * ε * w ^ (d - 1)) := by simp
        _ ≤ (N_grid : ℝ) * ((2 * (M_max : ℝ)) *
              (((M_max : ℝ) + K_S) ^ (d - 1)) * ε * w ^ (d - 1)) := by
              have : 0 ≤ (2 * (M_max : ℝ)) *
                  (((M_max : ℝ) + K_S) ^ (d - 1)) * ε * w ^ (d - 1) := by positivity
              exact mul_le_mul_of_nonneg_right hm_r this
        _ ≤ C_M * ε * w ^ (d - 1) := by
              dsimp only [C_M]
              have h1 : 0 ≤ ((M_star * N_cell : ℕ) : ℝ) *
                  (2 * (M_max : ℝ)) * ε * w ^ (d - 1) := by positivity
              have h2 : 0 ≤ ε * w ^ (d - 1) := by positivity
              have hring :
                  (((M_star * N_cell : ℕ) : ℝ) * (2 * (M_max : ℝ)) +
                    (N_grid : ℝ) * ((2 * (M_max : ℝ)) * (((M_max : ℝ) + K_S) ^ (d - 1))) + 1) *
                      ε * w ^ (d - 1) =
                  ((M_star * N_cell : ℕ) : ℝ) * (2 * (M_max : ℝ)) * ε * w ^ (d - 1) +
                  (N_grid : ℝ) * ((2 * (M_max : ℝ)) * (((M_max : ℝ) + K_S) ^ (d - 1))) *
                    ε * w ^ (d - 1) +
                  ε * w ^ (d - 1) := by ring
              linarith [h1, h2, hring]
    have hfirst_nn :
        0 ≤ C₀ * ((M_star : ℝ) / ((M ⟨0, hd0⟩ : ℕ) : ℝ)) * w ^ (d - 1) := by positivity
    change brickFamilyWeightedSurf 0 B ≤
      C₀ * ((M_star : ℝ) / ((M ⟨0, hd0⟩ : ℕ) : ℝ)) * w ^ (d - 1) + C_M * ε * w ^ (d - 1)
    linarith

/-- **Theorem across the full range `0 ≤ δ < 1`**: efficient packing of
`M_* = ∏_{k < d} M_k` cubes (`1 ≤ M_0 ≤ ⋯ ≤ M_{d-1}`) with maximum width `w` and size discrepancy
at most `ε` into a brick `S` satisfying `M_k w ≤ S.sideLen k ≤ (M_k + K_S) w` (`0 ≤ K_S`),
unifying `exists_efficient_cube_packing_zero` (`δ = 0`) and `exists_efficient_cube_packing`
(`0 < δ < 1`). -/
theorem exists_efficient_cube_packing_all {d : ℕ} (hd : 1 < d) {δ : ℝ} (hδ0 : 0 ≤ δ) (hδ1 : δ < 1)
    {K_S : ℝ} (hKS : 0 ≤ K_S) :
    ∃ (C₀ : ℝ) (ν : ℝ → ℝ),
      0 < C₀ ∧ Tendsto ν (𝓝[>] 0) (𝓝 0) ∧
      ∀ (M : Fin d → ℕ) (hM_pos : 1 ≤ M ⟨0, by omega⟩) (hM_mono : Monotone M),
        ∃ C_M : ℝ, 0 < C_M ∧
          ∀ (C : Fin (∏ k : Fin d, M k) → Brick d),
            (∀ n, (C n).IsCube) →
            ∀ {ε : ℝ}, 0 < ε →
              (have : Nonempty (Fin (∏ k : Fin d, M k)) :=
                nonempty_fin_prod (by omega) hM_pos hM_mono;
                brickSizeDiscrepancy C ≤ ε) →
              ∀ (S : Brick d),
                (have : Nonempty (Fin (∏ k : Fin d, M k)) :=
                  nonempty_fin_prod (by omega) hM_pos hM_mono;
                  ∀ k : Fin d, (M k : ℝ) * brickMaxWidth C ≤ S.sideLen k ∧
                    S.sideLen k ≤ ((M k : ℝ) + K_S) * brickMaxWidth C) →
                have : Nonempty (Fin (∏ k : Fin d, M k)) :=
                  nonempty_fin_prod (by omega) hM_pos hM_mono
                ∃ (P : Fin (∏ k : Fin d, M k) → Brick d) (m : ℕ) (B : Fin m → Brick d),
                  IsConfigurationOf C P ∧
                  IsBrickRemainderPartition S.toSet P B ∧
                  brickFamilyWeightedSurf δ B ≤
                    C₀ * (((∏ k : Fin d, M k : ℕ) : ℝ) / ((M ⟨0, by omega⟩ : ℕ) : ℝ)) *
                      (brickMaxWidth C) ^ ((d : ℝ) - 1 + δ) +
                    C_M * ν ε * (brickMaxWidth C) ^ ((d : ℝ) - 1 + δ) := by
  rcases eq_or_lt_of_le hδ0 with rfl | hδ_pos
  · obtain ⟨C₀, ν, hC₀, hν, hpack⟩ := exists_efficient_cube_packing_zero hd hKS
    refine ⟨C₀, ν, hC₀, hν, fun M hM_pos hM_mono ↦ ?_⟩
    obtain ⟨C_M, hCM, hmain⟩ := hpack M hM_pos hM_mono
    exact ⟨C_M, hCM, fun C hcube {ε} hε hsd S hS ↦ hmain C hcube hε hsd S hS⟩
  · obtain ⟨C₀, ν, hC₀, hν, hpack⟩ := exists_efficient_cube_packing hd hδ_pos hδ1 hKS
    refine ⟨C₀, ν, hC₀, hν, fun M hM_pos hM_mono ↦ ?_⟩
    obtain ⟨C_M, hCM, hmain⟩ := hpack M hM_pos hM_mono
    exact ⟨C_M, hCM, fun C hcube {ε} hε hsd S hS ↦ hmain C hcube hε hsd S hS⟩

/-- **Theorem for arbitrarily axis-ordered bricks**: efficient packing of
`M_* = ∏_{k < d} M_k` cubes (`1 ≤ M_0 ≤ ⋯ ≤ M_{d-1}`) with maximum width `w` and size discrepancy
at most `ε` into any brick `S` whose sorted sidelengths satisfy
`M_k w ≤ S.sortedSide k ≤ (M_k + K_S) w` (`0 ≤ δ < 1`, `0 ≤ K_S`), obtained by permuting axes to
sorted order via `Tuple.sort S.sideLen` and applying `exists_efficient_cube_packing_all`. -/
theorem exists_efficient_cube_packing_sorted {d : ℕ} (hd : 1 < d) {δ : ℝ} (hδ0 : 0 ≤ δ)
    (hδ1 : δ < 1) {K_S : ℝ} (hKS : 0 ≤ K_S) :
    ∃ (C₀ : ℝ) (ν : ℝ → ℝ),
      0 < C₀ ∧ Tendsto ν (𝓝[>] 0) (𝓝 0) ∧
      ∀ (M : Fin d → ℕ) (hM_pos : 1 ≤ M ⟨0, by omega⟩) (hM_mono : Monotone M),
        ∃ C_M : ℝ, 0 < C_M ∧
          ∀ (C : Fin (∏ k : Fin d, M k) → Brick d),
            (∀ n, (C n).IsCube) →
            ∀ {ε : ℝ}, 0 < ε →
              (have : Nonempty (Fin (∏ k : Fin d, M k)) :=
                nonempty_fin_prod (by omega) hM_pos hM_mono;
                brickSizeDiscrepancy C ≤ ε) →
              ∀ (S : Brick d),
                (have : Nonempty (Fin (∏ k : Fin d, M k)) :=
                  nonempty_fin_prod (by omega) hM_pos hM_mono;
                  ∀ k : Fin d, (M k : ℝ) * brickMaxWidth C ≤ S.sortedSide k ∧
                    S.sortedSide k ≤ ((M k : ℝ) + K_S) * brickMaxWidth C) →
                have : Nonempty (Fin (∏ k : Fin d, M k)) :=
                  nonempty_fin_prod (by omega) hM_pos hM_mono
                ∃ (P : Fin (∏ k : Fin d, M k) → Brick d) (m : ℕ) (B : Fin m → Brick d),
                  IsConfigurationOf C P ∧
                  IsBrickRemainderPartition S.toSet P B ∧
                  brickFamilyWeightedSurf δ B ≤
                    C₀ * (((∏ k : Fin d, M k : ℕ) : ℝ) / ((M ⟨0, by omega⟩ : ℕ) : ℝ)) *
                      (brickMaxWidth C) ^ ((d : ℝ) - 1 + δ) +
                    C_M * ν ε * (brickMaxWidth C) ^ ((d : ℝ) - 1 + δ) := by
  obtain ⟨C₀, ν, hC₀, hν, hpack⟩ := exists_efficient_cube_packing_all hd hδ0 hδ1 hKS
  refine ⟨C₀, ν, hC₀, hν, fun M hM_pos hM_mono ↦ ?_⟩
  obtain ⟨C_M, hCM, hmain⟩ := hpack M hM_pos hM_mono
  refine ⟨C_M, hCM, fun C hcube {ε} hε hsd S hS ↦ ?_⟩
  have _ : Nonempty (Fin (∏ k : Fin d, M k)) := nonempty_fin_prod (by omega) hM_pos hM_mono
  let σ : Equiv.Perm (Fin d) := Tuple.sort S.sideLen
  let S' : Brick d := S.permuteAxes σ
  obtain ⟨P', m, B', hP'_conf, hpart', hsurf'⟩ := hmain C hcube hε hsd S' hS
  let P : Fin (∏ k : Fin d, M k) → Brick d := fun n ↦ (P' n).permuteAxes σ.symm
  let B : Fin m → Brick d := fun j ↦ (B' j).permuteAxes σ.symm
  have hP_conf : IsConfigurationOf C P := fun n ↦ by
    simpa only [P, Brick.sortedSide_permuteAxes] using hP'_conf n
  have hS_eq : S'.permuteAxes σ.symm = S := by
    ext k <;> simp [S', Brick.permuteAxes_def]
  have himg : S.toSet = permuteSpace σ '' S'.toSet := by
    rw [S'.permuteSpace_image_toSet σ, hS_eq]
  have hpart : IsBrickRemainderPartition S.toSet P B := by
    refine ⟨?_, ?_⟩
    · have h1 := hpart'.1.permuteAxes σ.symm
      rw [Equiv.symm_symm, ← himg] at h1
      have hsum_eq : Sum.elim P B = fun x ↦ (Sum.elim P' B' x).permuteAxes σ.symm := by
        funext x; rcases x with n | j <;> rfl
      simpa only [hsum_eq] using h1
    · rw [himg, hpart'.2, Set.image_union, Set.image_iUnion, Set.image_iUnion]
      congr 1
      · exact Set.iUnion_congr fun n ↦ Brick.permuteSpace_image_toSet σ (P' n)
      · exact Set.iUnion_congr fun j ↦ Brick.permuteSpace_image_toSet σ (B' j)
  have hsurf : brickFamilyWeightedSurf δ B ≤
      C₀ * (((∏ k : Fin d, M k : ℕ) : ℝ) / ((M ⟨0, by omega⟩ : ℕ) : ℝ)) *
        (brickMaxWidth C) ^ ((d : ℝ) - 1 + δ) +
      C_M * ν ε * (brickMaxWidth C) ^ ((d : ℝ) - 1 + δ) := by
    have hB_eq : brickFamilyWeightedSurf δ B = brickFamilyWeightedSurf δ B' := by
      simp only [brickFamilyWeightedSurf_def, B, Brick.weightedSurf_permuteAxes]
    rwa [hB_eq]
  exact ⟨P, m, B, hP_conf, hpart, hsurf⟩

/-- Unconditional non-degenerate non-vacuity witness for `exists_efficient_cube_packing_all` in
dimension `d = 3` (`δ = 1 / 2`, `K_S = 1`, `M = (2, 2, 2)`), using a cube family `C` of strictly
positive size discrepancy `1 / 2` and a non-cube brick `S` with sidelengths `(2, 5 / 2, 3)`. -/
theorem exists_efficient_cube_packing_witness :
    ∃ (C₀ : ℝ) (ν : ℝ → ℝ) (M : Fin 3 → ℕ) (hM_pos : 1 ≤ M ⟨0, by omega⟩)
      (hM_mono : Monotone M) (C_M : ℝ)
      (C : Fin (∏ k : Fin 3, M k) → Brick 3) (S : Brick 3)
      (P : Fin (∏ k : Fin 3, M k) → Brick 3) (m : ℕ) (B : Fin m → Brick 3),
      have : Nonempty (Fin (∏ k : Fin 3, M k)) :=
        nonempty_fin_prod (by omega) hM_pos hM_mono
      0 < C₀ ∧ Tendsto ν (𝓝[>] 0) (𝓝 0) ∧ 0 < C_M ∧
      (∀ n, (C n).IsCube) ∧
      0 < brickSizeDiscrepancy C ∧
      brickSizeDiscrepancy C ≤ (1 / 2 : ℝ) ∧
      ¬ S.IsCube ∧
      (∀ k : Fin 3, (M k : ℝ) * brickMaxWidth C ≤ S.sideLen k ∧
        S.sideLen k ≤ ((M k : ℝ) + 1) * brickMaxWidth C) ∧
      IsConfigurationOf C P ∧
      IsBrickRemainderPartition S.toSet P B ∧
      brickFamilyWeightedSurf (1 / 2) B ≤
        C₀ * (((∏ k : Fin 3, M k : ℕ) : ℝ) / ((M ⟨0, by omega⟩ : ℕ) : ℝ)) *
          (brickMaxWidth C) ^ ((3 : ℝ) - 1 + (1 / 2 : ℝ)) +
        C_M * ν (1 / 2) * (brickMaxWidth C) ^ ((3 : ℝ) - 1 + (1 / 2 : ℝ)) := by
  obtain ⟨C₀, ν, hC₀, hν, hpack⟩ :=
    exists_efficient_cube_packing_all (by decide : 1 < 3)
      (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (1 / 2 : ℝ) < 1) zero_le_one
  let M : Fin 3 → ℕ := fun _ ↦ 2
  have hM_pos : 1 ≤ M ⟨0, by omega⟩ := by decide
  have hM_mono : Monotone M := fun _ _ _ ↦ le_rfl
  have _ : Nonempty (Fin (∏ k : Fin 3, M k)) := nonempty_fin_prod (by omega) hM_pos hM_mono
  obtain ⟨C_M, hCM, hmain⟩ := hpack M hM_pos hM_mono
  let C : Fin (∏ k : Fin 3, M k) → Brick 3 := fun n ↦
    Brick.originCube 3 (if (n : ℕ) = 7 then 2 / 3 else 1) (by split_ifs <;> norm_num)
  have hcube : ∀ n, (C n).IsCube := fun _ ↦ Brick.isCube_originCube _ _
  have hwidth_n (n : Fin (∏ k : Fin 3, M k)) :
      (C n).width = if (n : ℕ) = 7 then (2 / 3 : ℝ) else 1 := by
    simp [C, Brick.width_originCube]
  have hmax : brickMaxWidth C = 1 := by
    refine le_antisymm ?_ ?_
    · exact Finset.sup'_le _ _ fun n _ ↦ by rw [hwidth_n]; split_ifs <;> norm_num
    · have h0 : (C ⟨0, by decide⟩).width = 1 := by simp [hwidth_n]
      exact h0 ▸ width_le_brickMaxWidth C ⟨0, by decide⟩
  have hmin : brickMinWidth C = 2 / 3 := by
    refine le_antisymm ?_ ?_
    · have h7 : (C ⟨7, by decide⟩).width = 2 / 3 := by simp [hwidth_n]
      exact h7 ▸ brickMinWidth_le_width C ⟨7, by decide⟩
    · exact Finset.le_inf' _ _ fun n _ ↦ by rw [hwidth_n]; split_ifs <;> norm_num
  have hsd_eq : brickSizeDiscrepancy C = 1 / 2 := by
    rw [brickSizeDiscrepancy_def, hmax, hmin]; norm_num
  have hsd_pos : 0 < brickSizeDiscrepancy C := by rw [hsd_eq]; norm_num
  have hsd_le : brickSizeDiscrepancy C ≤ (1 / 2 : ℝ) := hsd_eq.le
  let S : Brick 3 := ⟨0, ![2, 5 / 2, 3], fun k ↦ by fin_cases k <;> norm_num⟩
  have hS_noncube : ¬ S.IsCube := by
    intro hS_cube
    rw [Brick.isCube_iff_sideLen_eq] at hS_cube
    have h01 := hS_cube 0 1
    simp only [S, Brick.sideLen_def, Pi.zero_apply, sub_zero,
      Matrix.cons_val_zero, Matrix.cons_val_one] at h01
    norm_num at h01
  have hS_box : ∀ k : Fin 3, (M k : ℝ) * brickMaxWidth C ≤ S.sideLen k ∧
      S.sideLen k ≤ ((M k : ℝ) + 1) * brickMaxWidth C := by
    intro k
    rw [hmax]
    fin_cases k <;> simp [S, M, Brick.sideLen_def] <;> norm_num
  obtain ⟨P, m, B, hP_conf, hpart, hsurf⟩ :=
    hmain C hcube (by norm_num : (0 : ℝ) < 1 / 2) hsd_le S hS_box
  refine ⟨C₀, ν, M, hM_pos, hM_mono, C_M, C, S, P, m, B,
    hC₀, hν, hCM, hcube, hsd_pos, hsd_le, hS_noncube, hS_box, hP_conf, hpart, ?_⟩
  simpa only [Nat.cast_ofNat] using hsurf

end Papers.arxiv_2204_06038
