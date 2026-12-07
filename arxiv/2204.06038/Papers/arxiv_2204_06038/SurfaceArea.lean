module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Rory McClenagan, "Perfectly packing a cube
   by cubes of nearly harmonic sidelength", arXiv:2204.06038, https://arxiv.org/abs/2204.06038v3,
   DOI: https://doi.org/10.4153/s0008439523000140. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2204_06038.Brick
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Data.Finset.Powerset

/-!
# Surface Area, Weighted Surface Area, Family Functionals, and Size Discrepancy

This module defines the unweighted surface area `surf(B)`, the `δ`-weighted surface area
`surf_δ(B)`, total volume and surface area functionals for finite and countable brick families,
and the size discrepancy `sd(B)` of a finite nonempty brick family.

## Main declarations

* Single-brick surface areas: `Brick.surf`, `Brick.surf_eq_two_mul_sum_erase_sortedSide`,
  `Brick.surf_eq_two_mul_sum_erase_sideLen`, `Brick.weightedSurf`,
  `Brick.weightedSurf_eq_vol_mul_width_rpow`, `Brick.two_mul_weightedSurf_zero_le_surf`, and
  `Brick.surf_le_two_mul_dim_mul_weightedSurf_zero`.
* Brick-family functionals: `brickFamilyVol`, `brickTSumVol`, `brickFamilySurf`, and
  `brickFamilyWeightedSurf`.
* Width extrema and size discrepancy: `brickMaxWidth`, `brickMinWidth`, `brickSizeDiscrepancy`,
  `brickSizeDiscrepancy_nonneg`, and `brickSizeDiscrepancy_eq_zero_iff`.

## Source correspondence

* `main.tex` Section 2 (`\label{s-lemmas}`:
  $\mathrm{vol}(\mathcal{B})$, $\mathrm{surf}(\mathcal{B})$, $\mathrm{surf}_\delta(\mathcal{B})$,
  and $\mathrm{sd}(\mathcal{B})$).

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2204_06038

/-! ### Unweighted and weighted surface area of a single brick -/

section BrickSurface

variable {d : ℕ}

namespace Brick

/-- The unweighted surface area `2 ∑_{|S|=d-1} ∏_{i ∈ S} w_i(B)` of a brick `B`. -/
noncomputable def surf (B : Brick d) : ℝ :=
  2 * ∑ s ∈ Finset.powersetCard (d - 1) (Finset.univ : Finset (Fin d)), ∏ i ∈ s, B.sortedSide i
theorem surf_def (B : Brick d) : B.surf =
    2 * ∑ s ∈ Finset.powersetCard (d - 1) (Finset.univ : Finset (Fin d)),
      ∏ i ∈ s, B.sortedSide i := rfl

/-- For `1 ≤ d`, the unweighted surface area equals `2 ∑ j, ∏ i ≠ j, w_i(B)` in sorted order. -/
theorem surf_eq_two_mul_sum_erase_sortedSide (B : Brick d) (hd : 1 ≤ d) :
    B.surf = 2 * ∑ j : Fin d, ∏ i ∈ Finset.univ.erase j, B.sortedSide i := by
  rw [surf_def]; congr 1; symm
  refine Finset.sum_bij (fun j _ ↦ Finset.univ.erase j) (fun j _ ↦ Finset.mem_powersetCard.mpr
    ⟨Finset.subset_univ _, by rw [Finset.card_erase_of_mem (Finset.mem_univ j), Finset.card_fin]⟩)
    (fun j₁ _ j₂ _ h ↦ by_contra fun hne ↦
      have hm : j₁ ∈ Finset.univ.erase j₂ := Finset.mem_erase.mpr ⟨hne, Finset.mem_univ _⟩
      (Finset.mem_erase.mp (h ▸ hm)).1 rfl)
    (fun s hs ↦ ?_) (fun _ _ ↦ rfl)
  rw [Finset.mem_powersetCard] at hs
  have hcard : (Finset.univ \ s).card = 1 := by
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ s), Finset.card_univ, Fintype.card_fin,
      hs.2]; omega
  obtain ⟨j, hj⟩ := Finset.card_eq_one.mp hcard
  refine ⟨j, Finset.mem_univ _, ?_⟩
  ext i; have hij : i ∈ Finset.univ \ s ↔ i = j := by rw [hj, Finset.mem_singleton]
  simp only [Finset.mem_erase, Finset.mem_univ, and_true, Finset.mem_sdiff, true_and] at hij ⊢
  tauto

/-- For `1 ≤ d`, the unweighted surface area equals `2 ∑ k, ∏ i ≠ k, sideLen i` in coordinate
order. -/
theorem surf_eq_two_mul_sum_erase_sideLen (B : Brick d) (hd : 1 ≤ d) :
    B.surf = 2 * ∑ k : Fin d, ∏ i ∈ Finset.univ.erase k, B.sideLen i := by
  rw [B.surf_eq_two_mul_sum_erase_sortedSide hd]; congr 1
  let σ := Tuple.sort B.sideLen
  refine Fintype.sum_equiv σ _ _ (fun j ↦ ?_)
  have himg : (Finset.univ.erase j).image σ = Finset.univ.erase (σ j) := by
    ext k; simp only [Finset.mem_image, Finset.mem_erase, Finset.mem_univ, and_true]
    exact ⟨fun ⟨i, hi, hik⟩ ↦ hik ▸ σ.injective.ne hi,
      fun hk ↦ ⟨σ.symm k, fun h ↦ hk (by rw [← h, Equiv.apply_symm_apply]), by simp⟩⟩
  rw [← himg, Finset.prod_image (fun a _ b _ hab ↦ σ.injective hab)]; rfl

theorem surf_pos (B : Brick d) : 0 < B.surf := by
  by_cases hd : 1 ≤ d
  · rw [B.surf_eq_two_mul_sum_erase_sortedSide hd]; have : Nonempty (Fin d) := ⟨⟨0, hd⟩⟩
    exact mul_pos zero_lt_two (Finset.sum_pos
      (fun j _ ↦ Finset.prod_pos (fun i _ ↦ B.sortedSide_pos i)) Finset.univ_nonempty)
  · have hd0 : d = 0 := by omega
    subst hd0; simp [surf_def]
theorem surf_nonneg (B : Brick d) : 0 ≤ B.surf := B.surf_pos.le
theorem surf_mono {B₁ B₂ : Brick d} (h : ∀ k, B₁.sideLen k ≤ B₂.sideLen k) :
    B₁.surf ≤ B₂.surf := by
  rw [surf_def, surf_def]
  exact mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun s _ ↦ Finset.prod_le_prod₀
    (fun i _ ↦ B₁.sortedSide_nonneg i) (fun i _ ↦ sortedSide_mono h i)) zero_le_two
@[simp, grind =] theorem surf_permuteAxes (σ : Equiv.Perm (Fin d)) (B : Brick d) :
    (B.permuteAxes σ).surf = B.surf := by simp [surf_def]
theorem IsCube.surf_eq {B : Brick d} (h : B.IsCube) (hd : 1 ≤ d) :
    B.surf = 2 * (d : ℝ) * B.width ^ (d - 1) := by
  rw [B.surf_eq_two_mul_sum_erase_sortedSide hd]
  have hterm (j : Fin d) : ∏ i ∈ Finset.univ.erase j, B.sortedSide i = B.width ^ (d - 1) := by
    rw [Finset.prod_congr rfl (fun i _ ↦ h.sortedSide_eq_width i), Finset.prod_const,
      Finset.card_erase_of_mem (Finset.mem_univ j), Finset.card_univ, Fintype.card_fin]
  simp_rw [hterm, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring

/-- The `δ`-weighted surface area `w₁(B) ^ δ ∏_{i > 1} w_i(B)` of a brick `B`. -/
noncomputable def weightedSurf (δ : ℝ) (B : Brick d) : ℝ :=
  if hd : 0 < d then (B.sortedSide ⟨0, hd⟩) ^ δ * ∏ i ∈ Finset.univ.erase ⟨0, hd⟩, B.sortedSide i
  else 0
theorem weightedSurf_def (δ : ℝ) (B : Brick d) : B.weightedSurf δ = if hd : 0 < d then
    (B.sortedSide ⟨0, hd⟩) ^ δ * ∏ i ∈ Finset.univ.erase ⟨0, hd⟩, B.sortedSide i else 0 := rfl
theorem weightedSurf_eq_of_pos (δ : ℝ) (B : Brick d) (hd : 0 < d) : B.weightedSurf δ =
    (B.sortedSide ⟨0, hd⟩) ^ δ * ∏ i ∈ Finset.univ.erase ⟨0, hd⟩, B.sortedSide i := by
  simp [weightedSurf_def, hd]
theorem weightedSurf_pos (δ : ℝ) (B : Brick d) (hd : 0 < d) : 0 < B.weightedSurf δ := by
  rw [B.weightedSurf_eq_of_pos δ hd]
  exact mul_pos (Real.rpow_pos_of_pos (B.sortedSide_pos _) δ)
    (Finset.prod_pos fun i _ ↦ B.sortedSide_pos i)
theorem weightedSurf_nonneg (δ : ℝ) (B : Brick d) : 0 ≤ B.weightedSurf δ :=
  if hd : 0 < d then (B.weightedSurf_pos δ hd).le else by simp [weightedSurf_def, hd]
theorem weightedSurf_eq_vol_mul_width_rpow (δ : ℝ) (B : Brick d) (hd : 0 < d) :
    B.weightedSurf δ = B.vol * B.width ^ (δ - 1) := by
  rw [B.weightedSurf_eq_of_pos δ hd, B.vol_def, ← B.width_eq_sortedSide_zero hd,
    ← Finset.mul_prod_erase Finset.univ B.sortedSide (Finset.mem_univ (⟨0, hd⟩ : Fin d)),
    ← B.width_eq_sortedSide_zero hd,
    show B.width ^ δ = B.width ^ (1 : ℝ) * B.width ^ (δ - 1) from
      by rw [← Real.rpow_add (B.width_pos hd), add_sub_cancel], Real.rpow_one]
  ring
theorem IsCube.weightedSurf_eq {B : Brick d} (h : B.IsCube) (hd : 1 ≤ d) (δ : ℝ) :
    B.weightedSurf δ = B.width ^ ((d : ℝ) - 1 + δ) := by
  rw [B.weightedSurf_eq_vol_mul_width_rpow δ hd, h.vol_eq_width_pow,
    ← Real.rpow_natCast B.width d, ← Real.rpow_add (B.width_pos hd)]
  congr 1; ring
theorem weightedSurf_mono {δ : ℝ} (hδ : 0 ≤ δ) {B₁ B₂ : Brick d}
    (h : ∀ k, B₁.sideLen k ≤ B₂.sideLen k) : B₁.weightedSurf δ ≤ B₂.weightedSurf δ := by
  by_cases hd : 0 < d
  · rw [B₁.weightedSurf_eq_of_pos δ hd, B₂.weightedSurf_eq_of_pos δ hd]
    exact mul_le_mul (Real.rpow_le_rpow (B₁.sortedSide_nonneg _) (sortedSide_mono h _) hδ)
      (Finset.prod_le_prod₀ (fun i _ ↦ B₁.sortedSide_nonneg i) (fun i _ ↦ sortedSide_mono h i))
      (Finset.prod_nonneg (fun i _ ↦ B₁.sortedSide_nonneg i))
      (Real.rpow_nonneg (B₂.sortedSide_nonneg _) _)
  · simp [weightedSurf_def, hd]
theorem two_mul_weightedSurf_zero_le_surf (B : Brick d) (hd : 1 ≤ d) :
    2 * B.weightedSurf 0 ≤ B.surf := by
  rw [B.surf_eq_two_mul_sum_erase_sortedSide hd, B.weightedSurf_eq_of_pos 0 hd, Real.rpow_zero,
    one_mul]
  gcongr
  exact Finset.single_le_sum (fun j _ ↦ Finset.prod_nonneg (fun i _ ↦ B.sortedSide_nonneg i))
    (Finset.mem_univ (⟨0, hd⟩ : Fin d))
theorem surf_le_two_mul_dim_mul_weightedSurf_zero (B : Brick d) (hd : 1 ≤ d) :
    B.surf ≤ 2 * (d : ℝ) * B.weightedSurf 0 := by
  rw [B.surf_eq_two_mul_sum_erase_sortedSide hd, B.weightedSurf_eq_of_pos 0 hd, Real.rpow_zero,
    one_mul]
  have hterm (j : Fin d) :
      ∏ i ∈ Finset.univ.erase j, B.sortedSide i ≤
        ∏ i ∈ Finset.univ.erase (⟨0, hd⟩ : Fin d), B.sortedSide i := by
    refine le_of_mul_le_mul_left ?_ (B.sortedSide_pos ⟨0, hd⟩)
    calc
      B.sortedSide ⟨0, hd⟩ * ∏ i ∈ Finset.univ.erase j, B.sortedSide i
          ≤ B.sortedSide j * ∏ i ∈ Finset.univ.erase j, B.sortedSide i :=
            mul_le_mul_of_nonneg_right (B.monotone_sortedSide (Fin.mk_le_mk.mpr (Nat.zero_le _)))
              (Finset.prod_nonneg (fun i _ ↦ B.sortedSide_nonneg i))
      _ = B.sortedSide ⟨0, hd⟩ * ∏ i ∈ Finset.univ.erase (⟨0, hd⟩ : Fin d), B.sortedSide i :=
            (Finset.mul_prod_erase Finset.univ B.sortedSide (Finset.mem_univ j)).trans
              (Finset.mul_prod_erase Finset.univ B.sortedSide
                (Finset.mem_univ (⟨0, hd⟩ : Fin d))).symm
  calc
    2 * ∑ j : Fin d, ∏ i ∈ Finset.univ.erase j, B.sortedSide i
        ≤ 2 * ∑ _j : Fin d, ∏ i ∈ Finset.univ.erase (⟨0, hd⟩ : Fin d), B.sortedSide i :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun j _ ↦ hterm j) zero_le_two
    _ = 2 * (d : ℝ) * ∏ i ∈ Finset.univ.erase (⟨0, hd⟩ : Fin d), B.sortedSide i := by
          simp [Finset.sum_const, nsmul_eq_mul]; ring
@[simp, grind =] theorem weightedSurf_permuteAxes (δ : ℝ) (σ : Equiv.Perm (Fin d)) (B : Brick d) :
    (B.permuteAxes σ).weightedSurf δ = B.weightedSurf δ := by simp [weightedSurf_def]

end Brick

end BrickSurface

/-! ### Collection functionals -/

section FamilyFunctionals

variable {d : ℕ} {ι κ : Type*}

/-- Total volume of a finite family of bricks. -/
noncomputable def brickFamilyVol [Fintype ι] (B : ι → Brick d) : ℝ := ∑ i : ι, (B i).vol
theorem brickFamilyVol_def [Fintype ι] (B : ι → Brick d) :
    brickFamilyVol B = ∑ i : ι, (B i).vol := rfl

/-- Total volume of an arbitrary family of bricks via `tsum`. -/
noncomputable def brickTSumVol (B : ι → Brick d) : ℝ := ∑' i : ι, (B i).vol
theorem brickTSumVol_def (B : ι → Brick d) : brickTSumVol B = ∑' i : ι, (B i).vol := rfl

/-- Total unweighted surface area of a finite family of bricks. -/
noncomputable def brickFamilySurf [Fintype ι] (B : ι → Brick d) : ℝ := ∑ i : ι, (B i).surf
theorem brickFamilySurf_def [Fintype ι] (B : ι → Brick d) :
    brickFamilySurf B = ∑ i : ι, (B i).surf := rfl

/-- Total `δ`-weighted surface area of a finite family of bricks. -/
noncomputable def brickFamilyWeightedSurf [Fintype ι] (δ : ℝ) (B : ι → Brick d) : ℝ :=
  ∑ i : ι, (B i).weightedSurf δ
theorem brickFamilyWeightedSurf_def [Fintype ι] (δ : ℝ) (B : ι → Brick d) :
    brickFamilyWeightedSurf δ B = ∑ i : ι, (B i).weightedSurf δ := rfl

private theorem tsum_option_of_summable {f : Option ι → ℝ}
    (hf : Summable (fun i ↦ f (some i))) : ∑' x, f x = f none + ∑' i, f (some i) := by
  have h1 : HasSum (fun x : Option ι ↦ if x = none then f none else 0) (f none) :=
    hasSum_ite_eq none (f none)
  have h2 : HasSum (fun x : Option ι ↦ match x with | none => 0 | some i => f (some i))
      (∑' i, f (some i)) := by
    rw [← (Option.some_injective ι).hasSum_iff (by
      rintro (_ | i) hx <;> [rfl; exact absurd ⟨i, rfl⟩ hx])]
    exact hf.hasSum
  have heq : (fun x : Option ι ↦
      (if x = none then f none else 0) +
        (match x with | none => 0 | some i => f (some i))) = f := by
    ext (_ | i) <;> simp
  simpa [heq] using (h1.add h2).tsum_eq

@[simp] theorem brickTSumVol_of_isEmpty [IsEmpty ι] (B : ι → Brick d) : brickTSumVol B = 0 := by
  simp [brickTSumVol_def]
theorem brickTSumVol_option (B : Option ι → Brick d)
    (hsum : Summable (fun i ↦ (B (some i)).vol)) :
    brickTSumVol B = (B none).vol + brickTSumVol (fun i ↦ B (some i)) :=
  tsum_option_of_summable hsum
theorem brickTSumVol_sumElim (B₁ : ι → Brick d) (B₂ : κ → Brick d)
    (h₁ : Summable (fun i ↦ (B₁ i).vol)) (h₂ : Summable (fun j ↦ (B₂ j).vol)) :
    brickTSumVol (Sum.elim B₁ B₂) = brickTSumVol B₁ + brickTSumVol B₂ := by
  simpa [brickTSumVol_def] using Summable.tsum_sum (f := fun x ↦ (Sum.elim B₁ B₂ x).vol) h₁ h₂
theorem brickTSumVol_comp_equiv (e : κ ≃ ι) (B : ι → Brick d) :
    brickTSumVol (B ∘ e) = brickTSumVol B := Equiv.tsum_eq e (fun i ↦ (B i).vol)
theorem brickTSumVol_nonneg (B : ι → Brick d) : 0 ≤ brickTSumVol B :=
  tsum_nonneg (fun i ↦ (B i).vol_nonneg)

section FintypeFamilies

variable [Fintype ι]

@[simp] theorem brickTSumVol_eq_brickFamilyVol (B : ι → Brick d) :
    brickTSumVol B = brickFamilyVol B := tsum_fintype _
@[simp] theorem brickFamilyVol_of_isEmpty [IsEmpty ι] (B : ι → Brick d) :
    brickFamilyVol B = 0 := by simp [brickFamilyVol_def]
@[simp] theorem brickFamilySurf_of_isEmpty [IsEmpty ι] (B : ι → Brick d) :
    brickFamilySurf B = 0 := by simp [brickFamilySurf_def]
@[simp] theorem brickFamilyWeightedSurf_of_isEmpty [IsEmpty ι] (δ : ℝ) (B : ι → Brick d) :
    brickFamilyWeightedSurf δ B = 0 := by simp [brickFamilyWeightedSurf_def]
@[simp] theorem brickFamilyVol_unique [Unique ι] (B : ι → Brick d) :
    brickFamilyVol B = (B default).vol := by simp [brickFamilyVol_def]
@[simp] theorem brickFamilySurf_unique [Unique ι] (B : ι → Brick d) :
    brickFamilySurf B = (B default).surf := by simp [brickFamilySurf_def]
@[simp] theorem brickFamilyWeightedSurf_unique [Unique ι] (δ : ℝ) (B : ι → Brick d) :
    brickFamilyWeightedSurf δ B = (B default).weightedSurf δ := by
  simp [brickFamilyWeightedSurf_def]
@[simp] theorem brickFamilyVol_option (B : Option ι → Brick d) :
    brickFamilyVol B = (B none).vol + brickFamilyVol (fun i ↦ B (some i)) := by
  simp [brickFamilyVol_def, Fintype.sum_option]
@[simp] theorem brickFamilySurf_option (B : Option ι → Brick d) :
    brickFamilySurf B = (B none).surf + brickFamilySurf (fun i ↦ B (some i)) := by
  simp [brickFamilySurf_def, Fintype.sum_option]
@[simp] theorem brickFamilyWeightedSurf_option (δ : ℝ) (B : Option ι → Brick d) :
    brickFamilyWeightedSurf δ B =
      (B none).weightedSurf δ + brickFamilyWeightedSurf δ (fun i ↦ B (some i)) := by
  simp [brickFamilyWeightedSurf_def, Fintype.sum_option]
@[simp] theorem brickFamilyVol_sumElim [Fintype κ] (B₁ : ι → Brick d) (B₂ : κ → Brick d) :
    brickFamilyVol (Sum.elim B₁ B₂) = brickFamilyVol B₁ + brickFamilyVol B₂ := by
  simp [brickFamilyVol_def, Fintype.sum_sum_type]
@[simp] theorem brickFamilySurf_sumElim [Fintype κ] (B₁ : ι → Brick d) (B₂ : κ → Brick d) :
    brickFamilySurf (Sum.elim B₁ B₂) = brickFamilySurf B₁ + brickFamilySurf B₂ := by
  simp [brickFamilySurf_def, Fintype.sum_sum_type]
@[simp] theorem brickFamilyWeightedSurf_sumElim [Fintype κ] (δ : ℝ) (B₁ : ι → Brick d)
    (B₂ : κ → Brick d) : brickFamilyWeightedSurf δ (Sum.elim B₁ B₂) =
      brickFamilyWeightedSurf δ B₁ + brickFamilyWeightedSurf δ B₂ := by
  simp [brickFamilyWeightedSurf_def, Fintype.sum_sum_type]
@[simp] theorem brickFamilyVol_comp_equiv [Fintype κ] (e : κ ≃ ι) (B : ι → Brick d) :
    brickFamilyVol (B ∘ e) = brickFamilyVol B := Fintype.sum_equiv e _ _ (fun _ ↦ rfl)
@[simp] theorem brickFamilySurf_comp_equiv [Fintype κ] (e : κ ≃ ι) (B : ι → Brick d) :
    brickFamilySurf (B ∘ e) = brickFamilySurf B := Fintype.sum_equiv e _ _ (fun _ ↦ rfl)
@[simp] theorem brickFamilyWeightedSurf_comp_equiv [Fintype κ] (δ : ℝ) (e : κ ≃ ι)
    (B : ι → Brick d) : brickFamilyWeightedSurf δ (B ∘ e) = brickFamilyWeightedSurf δ B :=
  Fintype.sum_equiv e _ _ (fun _ ↦ rfl)
theorem brickFamilyVol_nonneg (B : ι → Brick d) : 0 ≤ brickFamilyVol B :=
  Finset.sum_nonneg (fun i _ ↦ (B i).vol_nonneg)
theorem brickFamilySurf_nonneg (B : ι → Brick d) : 0 ≤ brickFamilySurf B :=
  Finset.sum_nonneg (fun i _ ↦ (B i).surf_nonneg)
theorem brickFamilyWeightedSurf_nonneg (δ : ℝ) (B : ι → Brick d) :
    0 ≤ brickFamilyWeightedSurf δ B := Finset.sum_nonneg (fun i _ ↦ (B i).weightedSurf_nonneg δ)
theorem two_mul_brickFamilyWeightedSurf_zero_le (B : ι → Brick d) (hd : 1 ≤ d) :
    2 * brickFamilyWeightedSurf 0 B ≤ brickFamilySurf B := by
  rw [brickFamilyWeightedSurf_def, brickFamilySurf_def, Finset.mul_sum]
  exact Finset.sum_le_sum (fun i _ ↦ (B i).two_mul_weightedSurf_zero_le_surf hd)
theorem brickFamilySurf_le_two_mul_dim_mul_weightedSurf_zero (B : ι → Brick d) (hd : 1 ≤ d) :
    brickFamilySurf B ≤ 2 * (d : ℝ) * brickFamilyWeightedSurf 0 B := by
  rw [brickFamilySurf_def, brickFamilyWeightedSurf_def, Finset.mul_sum]
  exact Finset.sum_le_sum (fun i _ ↦ (B i).surf_le_two_mul_dim_mul_weightedSurf_zero hd)

end FintypeFamilies

end FamilyFunctionals

/-! ### Width extrema and size discrepancy -/

section SizeDiscrepancy

variable {d : ℕ} {ι κ : Type*} [Fintype ι] [Nonempty ι]

/-- Maximum width among a finite nonempty family of bricks. -/
noncomputable def brickMaxWidth (B : ι → Brick d) : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty (fun i ↦ (B i).width)
theorem brickMaxWidth_def (B : ι → Brick d) :
    brickMaxWidth B = Finset.univ.sup' Finset.univ_nonempty (fun i ↦ (B i).width) := rfl

/-- Minimum width among a finite nonempty family of bricks. -/
noncomputable def brickMinWidth (B : ι → Brick d) : ℝ :=
  Finset.univ.inf' Finset.univ_nonempty (fun i ↦ (B i).width)
theorem brickMinWidth_def (B : ι → Brick d) :
    brickMinWidth B = Finset.univ.inf' Finset.univ_nonempty (fun i ↦ (B i).width) := rfl

/-- Size discrepancy `(max_i w(B_i)) / (min_i w(B_i)) - 1` of a finite nonempty family of
bricks. -/
noncomputable def brickSizeDiscrepancy (B : ι → Brick d) : ℝ :=
  brickMaxWidth B / brickMinWidth B - 1
theorem brickSizeDiscrepancy_def (B : ι → Brick d) :
    brickSizeDiscrepancy B = brickMaxWidth B / brickMinWidth B - 1 := rfl

theorem brickMinWidth_pos (B : ι → Brick d) (hd : 0 < d) : 0 < brickMinWidth B := by
  rw [brickMinWidth_def, Finset.lt_inf'_iff]; exact fun i _ ↦ (B i).width_pos hd
theorem brickMaxWidth_pos (B : ι → Brick d) (hd : 0 < d) : 0 < brickMaxWidth B :=
  ((B (Classical.arbitrary ι)).width_pos hd).trans_le
    (Finset.le_sup' (fun j ↦ (B j).width) (Finset.mem_univ _))
theorem brickMinWidth_nonneg (B : ι → Brick d) : 0 ≤ brickMinWidth B :=
  Finset.le_inf' Finset.univ_nonempty _ (fun i _ ↦ (B i).width_nonneg)
theorem brickMaxWidth_nonneg (B : ι → Brick d) : 0 ≤ brickMaxWidth B :=
  (B (Classical.arbitrary ι)).width_nonneg.trans
    (Finset.le_sup' (fun j ↦ (B j).width) (Finset.mem_univ _))
theorem brickMinWidth_le_width (B : ι → Brick d) (i : ι) : brickMinWidth B ≤ (B i).width :=
  Finset.inf'_le _ (Finset.mem_univ i)
theorem width_le_brickMaxWidth (B : ι → Brick d) (i : ι) : (B i).width ≤ brickMaxWidth B :=
  Finset.le_sup' (fun j ↦ (B j).width) (Finset.mem_univ i)
theorem brickMinWidth_le_brickMaxWidth (B : ι → Brick d) : brickMinWidth B ≤ brickMaxWidth B :=
  (brickMinWidth_le_width B (Classical.arbitrary ι)).trans (width_le_brickMaxWidth B _)
theorem exists_width_eq_brickMaxWidth (B : ι → Brick d) : ∃ i : ι, (B i).width = brickMaxWidth B :=
  let ⟨i, _, hi⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty (fun j ↦ (B j).width)
  ⟨i, hi.symm⟩
theorem exists_width_eq_brickMinWidth (B : ι → Brick d) : ∃ i : ι, (B i).width = brickMinWidth B :=
  let ⟨i, _, hi⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty (fun j ↦ (B j).width)
  ⟨i, hi.symm⟩
theorem brickSizeDiscrepancy_nonneg (B : ι → Brick d) (hd : 0 < d) :
    0 ≤ brickSizeDiscrepancy B := by
  rw [brickSizeDiscrepancy_def, sub_nonneg, one_le_div (brickMinWidth_pos B hd)]
  exact brickMinWidth_le_brickMaxWidth B

/-- The size discrepancy vanishes if and only if every brick in the family has the same width. -/
theorem brickSizeDiscrepancy_eq_zero_iff (B : ι → Brick d) (hd : 0 < d) :
    brickSizeDiscrepancy B = 0 ↔ ∀ i j : ι, (B i).width = (B j).width := by
  rw [brickSizeDiscrepancy_def, sub_eq_zero, div_eq_one_iff_eq (brickMinWidth_pos B hd).ne']
  refine ⟨fun heq i j ↦ ?_, fun hconst ↦ ?_⟩
  · exact (le_antisymm ((width_le_brickMaxWidth B i).trans heq.le)
      (brickMinWidth_le_width B i)).trans
      (le_antisymm ((width_le_brickMaxWidth B j).trans heq.le)
      (brickMinWidth_le_width B j)).symm
  · obtain ⟨i, hi⟩ := exists_width_eq_brickMaxWidth B
    obtain ⟨j, hj⟩ := exists_width_eq_brickMinWidth B
    exact hi ▸ hj ▸ hconst i j
@[simp] theorem brickMaxWidth_comp_equiv [Fintype κ] [Nonempty κ] (e : κ ≃ ι) (B : ι → Brick d) :
    brickMaxWidth (B ∘ e) = brickMaxWidth B :=
  le_antisymm (Finset.sup'_le _ _ (fun k _ ↦ width_le_brickMaxWidth B (e k)))
    (Finset.sup'_le _ _ (fun i _ ↦ by simpa using width_le_brickMaxWidth (B ∘ e) (e.symm i)))
@[simp] theorem brickMinWidth_comp_equiv [Fintype κ] [Nonempty κ] (e : κ ≃ ι) (B : ι → Brick d) :
    brickMinWidth (B ∘ e) = brickMinWidth B :=
  le_antisymm
    (Finset.le_inf' _ _ (fun i _ ↦ by simpa using brickMinWidth_le_width (B ∘ e) (e.symm i)))
    (Finset.le_inf' _ _ (fun k _ ↦ brickMinWidth_le_width B (e k)))
@[simp] theorem brickSizeDiscrepancy_comp_equiv [Fintype κ] [Nonempty κ] (e : κ ≃ ι)
    (B : ι → Brick d) : brickSizeDiscrepancy (B ∘ e) = brickSizeDiscrepancy B := by
  simp [brickSizeDiscrepancy_def]

end SizeDiscrepancy

section SizeDiscrepancyUnique

variable {d : ℕ} {ι : Type*} [Fintype ι] [Unique ι]

@[simp] theorem brickMaxWidth_unique (B : ι → Brick d) :
    brickMaxWidth B = (B default).width :=
  le_antisymm (Finset.sup'_le _ _ (fun i _ ↦ by rw [Unique.eq_default i]))
    (width_le_brickMaxWidth B default)
@[simp] theorem brickMinWidth_unique (B : ι → Brick d) :
    brickMinWidth B = (B default).width :=
  le_antisymm (brickMinWidth_le_width B default)
    (Finset.le_inf' _ _ (fun i _ ↦ by rw [Unique.eq_default i]))
@[simp] theorem brickSizeDiscrepancy_unique (B : ι → Brick d) (hd : 0 < d) :
    brickSizeDiscrepancy B = 0 :=
  (brickSizeDiscrepancy_eq_zero_iff B hd).mpr
    (fun i j ↦ by simp [Unique.eq_default i, Unique.eq_default j])

end SizeDiscrepancyUnique

end Papers.arxiv_2204_06038
