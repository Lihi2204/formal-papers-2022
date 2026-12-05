module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Stefano Ciaci, "Locally almost square
   Banach lattices", arXiv:2210.13306, https://arxiv.org/abs/2210.13306. Original paper
   copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2210_13306.DiameterTwo
public import PaperLib.Analysis.Normed.BanachLattice.ProjectiveTensor

/-!
# Projective Tensor Products with AL-Spaces and the Diameter Two Property

This module formalizes the final corollary in Section 3 of Stefano Ciaci, *"Locally almost square
Banach lattices"* (`arXiv:2210.13306`), showing that the completed projective tensor product
`X ⊗̂_π Y` of a `positive ASQ` Banach lattice `X` and a complete `AL`-space `Y` is `positive LASQ`
and hence has the diameter two property (`D2P`) when nontrivial:

1. `isPositiveLASQ_completedProjectiveTensor_of_hasALNorm`:
   `TauCeti.CompletedProjectiveTensor ℝ X Y` is `positive LASQ` whenever `X` is `positive ASQ`
   and `Y` is a complete `AL`-space (generalizing the paper statement by dropping the redundant
   norming-constant assumption, which already follows from `HasALNorm.exists_normingConst_eq_one`
   when `Y` is nontrivial).
2. `hasD2P_completedProjectiveTensor_of_hasALNorm`: when `X` and `Y` are nontrivial,
   `TauCeti.CompletedProjectiveTensor ℝ X Y` has `D2P`.
3. `hasD2P_completedProjectiveTensor_of_normingConst`: exact paper-hypothesis form extracting
   nontriviality of `Y` from `∃ yStar ∈ S_{Y*}, normingConst Y* yStar = 1`.
4. `completedProjectiveTensor_c0_lpOne_hasD2P`: concrete joint witness on `C₀(ℕ, ℝ) ⊗̂_π ℓ¹(ℕ, ℝ)`.

## Main declarations

- `Papers.arxiv_2210_13306.isPositiveLASQ_completedProjectiveTensor_of_hasALNorm`
- `Papers.arxiv_2210_13306.hasD2P_completedProjectiveTensor_of_hasALNorm`
- `Papers.arxiv_2210_13306.hasD2P_completedProjectiveTensor_of_normingConst`
- `Papers.arxiv_2210_13306.completedProjectiveTensor_c0_lpOne_hasD2P`

## Source correspondence

-
  (`main.tex:242-255`):
  `isPositiveLASQ_completedProjectiveTensor_of_hasALNorm`,
  `hasD2P_completedProjectiveTensor_of_hasALNorm`,
  `hasD2P_completedProjectiveTensor_of_normingConst`,
  `completedProjectiveTensor_c0_lpOne_hasD2P`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2210_13306

/-! ### Completed Projective Tensor Product with an AL-Space -/

section ProjectiveTensorCorollary

open PaperLib
open scoped BanachLattice.ProjectiveTensor TensorProduct ZeroAtInfty

/-- If `X` is a `positive ASQ` real Banach lattice and `Y` is a complete `AL`-Banach lattice,
then the Fremlin projective tensor Banach lattice `TauCeti.CompletedProjectiveTensor ℝ X Y` is
`positive LASQ`. -/
theorem isPositiveLASQ_completedProjectiveTensor_of_hasALNorm {X Y : Type*}
    [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X] [Lattice X]
    [IsOrderedAddMonoid X] [PosSMulMono ℝ X] [HasSolidNorm X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] [CompleteSpace Y] [Lattice Y]
    [IsOrderedAddMonoid Y] [PosSMulMono ℝ Y] [HasSolidNorm Y] [HasALNorm Y]
    (hX : IsPositiveASQ X) :
    IsPositiveLASQ (TauCeti.CompletedProjectiveTensor ℝ X Y) := by
  rw [isPositiveLASQ_iff_nonneg]
  intro u hu hu0 ε hε
  have hu_norm : ‖u‖ = 1 := by simpa [Metric.mem_sphere, dist_zero_right] using hu
  obtain ⟨n, hn, lam, hlam_pos, hlam_sum, x, y, hx_spec, hy_spec, hv_dist⟩ :=
    BanachLattice.ProjectiveTensor.exists_convexComb_nonneg_sphere_tmul_dist_lt hu0 hu_norm
      (half_pos hε)
  let emb (a : X) (b : Y) : TauCeti.CompletedProjectiveTensor ℝ X Y :=
    (↑(⟨a ⊗ₜ b⟩ : TauCeti.ProjectiveTensor ℝ X Y) : TauCeti.CompletedProjectiveTensor ℝ X Y)
  let v : TauCeti.CompletedProjectiveTensor ℝ X Y := ∑ i : Fin n, lam i • emb (x i) (y i)
  have huv_lt : ‖u - v‖ < ε / 2 := hv_dist
  obtain ⟨w, hw_sphere, hw0, hw_add⟩ :=
    (isPositiveASQ_iff X).mp hX n hn x (fun i ↦ (hx_spec i).2) (ε / 2) (half_pos hε)
  have hw_norm : ‖w‖ = 1 := by simpa [Metric.mem_sphere, dist_zero_right] using hw_sphere
  let y₀ : Y := ∑ i : Fin n, lam i • y i
  have hy₀_nonneg : 0 ≤ y₀ :=
    Finset.sum_nonneg fun i _ ↦ smul_nonneg (hlam_pos i).le (hy_spec i).1
  have hy₀_norm : ‖y₀‖ = 1 := by
    rw [HasALNorm.norm_sum_eq_sum_norm_of_nonneg Finset.univ (fun i ↦ lam i • y i)
      (fun i _ ↦ smul_nonneg (hlam_pos i).le (hy_spec i).1)]
    have hterm : ∀ i : Fin n, ‖lam i • y i‖ = lam i := fun i ↦ by
      have hyi_norm : ‖y i‖ = 1 := by
        simpa [Metric.mem_sphere, dist_zero_right] using (hy_spec i).2
      rw [norm_smul, Real.norm_of_nonneg (hlam_pos i).le, hyi_norm, mul_one]
    simp_rw [hterm]
    exact hlam_sum
  let z : TauCeti.CompletedProjectiveTensor ℝ X Y := emb w y₀
  have hz_nonneg : 0 ≤ z := BanachLattice.ProjectiveTensor.tmul_nonneg_of_nonneg hw0 hy₀_nonneg
  have hz_norm : ‖z‖ = 1 := by
    dsimp [z, emb]
    rw [UniformSpace.Completion.norm_coe, TauCeti.ProjectiveTensor.norm_mk_tmul,
      hw_norm, hy₀_norm, mul_one]
  have hvz_eq : v + z = ∑ i : Fin n, lam i • emb (x i + w) (y i) := by
    let v₀ : TauCeti.ProjectiveTensor ℝ X Y :=
      ∑ i : Fin n, lam i • (⟨x i ⊗ₜ y i⟩ : TauCeti.ProjectiveTensor ℝ X Y)
    let z₀ : TauCeti.ProjectiveTensor ℝ X Y := ⟨w ⊗ₜ y₀⟩
    let s₀ : TauCeti.ProjectiveTensor ℝ X Y :=
      ∑ i : Fin n, lam i • (⟨(x i + w) ⊗ₜ y i⟩ : TauCeti.ProjectiveTensor ℝ X Y)
    have hpt : v₀ + z₀ = s₀ := by
      apply TauCeti.ProjectiveTensor.ext
      simp only [v₀, z₀, s₀, ← TauCeti.ProjectiveTensor.linearEquiv_apply, map_add, map_sum,
        map_smul]
      simp only [TauCeti.ProjectiveTensor.linearEquiv_apply]
      have hwy₀ : w ⊗ₜ[ℝ] y₀ = ∑ i : Fin n, lam i • (w ⊗ₜ[ℝ] y i) := by
        dsimp [y₀]
        rw [TensorProduct.tmul_sum]
        exact Finset.sum_congr rfl fun i _ ↦ TensorProduct.tmul_smul (lam i) w (y i)
      rw [hwy₀, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun i _ ↦ by
        rw [← smul_add, ← TensorProduct.add_tmul]
    have hcoe_v : (v₀ : TauCeti.CompletedProjectiveTensor ℝ X Y) = v := by
      change (UniformSpace.Completion.toComplL :
        TauCeti.ProjectiveTensor ℝ X Y →L[ℝ] TauCeti.CompletedProjectiveTensor ℝ X Y) v₀ = v
      simp only [v₀, v, emb, map_sum, map_smul]
      rfl
    have hcoe_s : (s₀ : TauCeti.CompletedProjectiveTensor ℝ X Y) =
        ∑ i : Fin n, lam i • emb (x i + w) (y i) := by
      change (UniformSpace.Completion.toComplL :
        TauCeti.ProjectiveTensor ℝ X Y →L[ℝ] TauCeti.CompletedProjectiveTensor ℝ X Y) s₀ = _
      simp only [s₀, emb, map_sum, map_smul]
      rfl
    calc v + z = (v₀ : TauCeti.CompletedProjectiveTensor ℝ X Y) +
          (z₀ : TauCeti.CompletedProjectiveTensor ℝ X Y) := by rw [hcoe_v]
      _ = ((v₀ + z₀ : TauCeti.ProjectiveTensor ℝ X Y) :
          TauCeti.CompletedProjectiveTensor ℝ X Y) := (UniformSpace.Completion.coe_add v₀ z₀).symm
      _ = (s₀ : TauCeti.CompletedProjectiveTensor ℝ X Y) := by rw [hpt]
      _ = ∑ i : Fin n, lam i • emb (x i + w) (y i) := hcoe_s
  have hvz_norm : ‖v + z‖ ≤ 1 + ε / 2 := by
    rw [hvz_eq]
    calc ‖∑ i : Fin n, lam i • emb (x i + w) (y i)‖
        ≤ ∑ i : Fin n, ‖lam i • emb (x i + w) (y i)‖ := norm_sum_le _ _
      _ = ∑ i : Fin n, lam i * (‖x i + w‖ * ‖y i‖) := Finset.sum_congr rfl fun i _ ↦ by
          dsimp [emb]
          rw [norm_smul, Real.norm_of_nonneg (hlam_pos i).le,
            UniformSpace.Completion.norm_coe, TauCeti.ProjectiveTensor.norm_mk_tmul]
      _ ≤ ∑ i : Fin n, lam i * (1 + ε / 2) := Finset.sum_le_sum fun i _ ↦ by
          have hyi_norm : ‖y i‖ = 1 := by
            simpa [Metric.mem_sphere, dist_zero_right] using (hy_spec i).2
          rw [hyi_norm, mul_one]
          exact mul_le_mul_of_nonneg_left (hw_add i).1 (hlam_pos i).le
      _ = (∑ i : Fin n, lam i) * (1 + ε / 2) := (Finset.sum_mul _ _ _).symm
      _ = 1 + ε / 2 := by rw [hlam_sum, one_mul]
  have huz_norm : ‖u + z‖ ≤ 1 + ε := by
    calc ‖u + z‖ = ‖(u - v) + (v + z)‖ := by congr 1; abel
      _ ≤ ‖u - v‖ + ‖v + z‖ := norm_add_le _ _
      _ ≤ ε / 2 + (1 + ε / 2) := add_le_add huv_lt.le hvz_norm
      _ = 1 + ε := by ring
  exact ⟨z, by simpa [Metric.mem_sphere, dist_zero_right] using hz_norm, hz_nonneg, huz_norm⟩

/-- If `X` is a nontrivial `positive ASQ` real Banach lattice and `Y` is a nontrivial complete
`AL`-Banach lattice, then `TauCeti.CompletedProjectiveTensor ℝ X Y` has the diameter two
property (`D2P`). -/
theorem hasD2P_completedProjectiveTensor_of_hasALNorm {X Y : Type*}
    [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X] [Lattice X]
    [IsOrderedAddMonoid X] [PosSMulMono ℝ X] [HasSolidNorm X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] [CompleteSpace Y] [Lattice Y]
    [IsOrderedAddMonoid Y] [PosSMulMono ℝ Y] [HasSolidNorm Y] [HasALNorm Y]
    [Nontrivial X] [Nontrivial Y] (hX : IsPositiveASQ X) :
    NormedSpace.HasD2P (TauCeti.CompletedProjectiveTensor ℝ X Y) := by
  obtain ⟨x₀, hx₀⟩ := exists_ne (0 : X)
  obtain ⟨y₀, hy₀⟩ := exists_ne (0 : Y)
  let t₀ : TauCeti.CompletedProjectiveTensor ℝ X Y :=
    (↑(⟨x₀ ⊗ₜ y₀⟩ : TauCeti.ProjectiveTensor ℝ X Y) : TauCeti.CompletedProjectiveTensor ℝ X Y)
  have ht₀_norm : ‖t₀‖ = ‖x₀‖ * ‖y₀‖ := by
    dsimp [t₀]
    rw [UniformSpace.Completion.norm_coe, TauCeti.ProjectiveTensor.norm_mk_tmul]
  have ht₀_ne : t₀ ≠ 0 := fun h ↦ by
    rw [h, norm_zero] at ht₀_norm
    exact mul_ne_zero (norm_ne_zero_iff.mpr hx₀) (norm_ne_zero_iff.mpr hy₀) ht₀_norm.symm
  have : Nontrivial (TauCeti.CompletedProjectiveTensor ℝ X Y) := nontrivial_of_ne t₀ 0 ht₀_ne
  exact (isPositiveLASQ_completedProjectiveTensor_of_hasALNorm hX).hasD2P

/-- Exact paper-hypothesis form: if `X` is a nontrivial `positive ASQ` real Banach lattice and
`Y` is a complete `AL`-Banach lattice admitting `y* ∈ S_{Y*}` with `normingConst Y* y* = 1`,
then `TauCeti.CompletedProjectiveTensor ℝ X Y` has the diameter two property (`D2P`). -/
theorem hasD2P_completedProjectiveTensor_of_normingConst {X Y : Type*}
    [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X] [Lattice X]
    [IsOrderedAddMonoid X] [PosSMulMono ℝ X] [HasSolidNorm X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] [CompleteSpace Y] [Lattice Y]
    [IsOrderedAddMonoid Y] [PosSMulMono ℝ Y] [HasSolidNorm Y] [HasALNorm Y]
    [Nontrivial X] (hX : IsPositiveASQ X)
    (hy : ∃ yStar ∈ Metric.sphere (0 : StrongDual ℝ Y) 1,
      normingConst (StrongDual ℝ Y) yStar = 1) :
    NormedSpace.HasD2P (TauCeti.CompletedProjectiveTensor ℝ X Y) := by
  obtain ⟨yStar, hyStar_sphere, _⟩ := hy
  have hyStar_norm : ‖yStar‖ = 1 := by
    simpa [Metric.mem_sphere, dist_zero_right] using hyStar_sphere
  have hyStar_ne : yStar ≠ 0 := fun h ↦ by
    rw [h, norm_zero] at hyStar_norm
    exact zero_ne_one hyStar_norm
  obtain ⟨y₀, hy₀⟩ := DFunLike.ne_iff.mp hyStar_ne
  have hy₀_ne : y₀ ≠ 0 := fun h ↦ by rw [h, map_zero] at hy₀; exact hy₀ rfl
  have : Nontrivial Y := nontrivial_of_ne y₀ 0 hy₀_ne
  exact hasD2P_completedProjectiveTensor_of_hasALNorm hX

/-- Canonical concrete witness: `C₀(ℕ, ℝ) ⊗̂_π ℓ¹(ℕ, ℝ)` has the diameter two property (`D2P`). -/
theorem completedProjectiveTensor_c0_lpOne_hasD2P :
    NormedSpace.HasD2P
      (TauCeti.CompletedProjectiveTensor ℝ C₀(ℕ, ℝ) (lp (fun _ : ℕ ↦ ℝ) 1)) := by
  let x₀ : C₀(ℕ, ℝ) := ZeroAtInftyContinuousMap.single 0 (1 : ℝ)
  have : Nontrivial C₀(ℕ, ℝ) := nontrivial_of_ne x₀ 0 fun h ↦ by
    have hn : ‖x₀‖ = 0 := by rw [h, norm_zero]
    simp [x₀] at hn
  let y₀ : lp (fun _ : ℕ ↦ ℝ) 1 := lp.single 1 0 (1 : ℝ)
  have : Nontrivial (lp (fun _ : ℕ ↦ ℝ) 1) := nontrivial_of_ne y₀ 0 fun h ↦ by
    have hn : ‖y₀‖ = 0 := by rw [h, norm_zero]
    simp [y₀, lp.norm_single] at hn
  exact hasD2P_completedProjectiveTensor_of_hasALNorm isPositiveASQ_c0

end ProjectiveTensorCorollary

end Papers.arxiv_2210_13306
