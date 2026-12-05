module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mingwang Zhao, "Analytical Volume Analysis
   for the Finite-time Controllable Region of the Linear Discrete-time Systems",
   arXiv:2210.08480 (v1), https://arxiv.org/abs/2210.08480v1. Original paper copyright (c) 2022
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.LinearAlgebra.Matrix.Rank
public import Papers.arxiv_2210_08480.Defs

import PaperLib.Geometry.Convex.MixedVolume.Polynomial
import PaperLib.LinearAlgebra.Matrix.ClippedParallelepiped
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import TauCeti.LinearAlgebra.Matrix.Rank

/-!
# Shephard–McMullen Zonotope Volume Formula and Controllable Region Volume Relations

This module formalizes Sections 2.1–2.3 of `arXiv:2210.08480v1` under standard Lean axioms:

- **Combinatorial complexity of ordered submatrix selection** (`card_orderEmb_eq_choose`,
  `card_orderEmb_mul_factorial`): the number of strictly increasing column selections
  `Fin n ↪o Fin m` equals `m.choose n = m! / (n! (m - n)!)`.
- **Shephard–McMullen zonotope volume formula and full-row-rank positivity**
  (`volumeReal_matrixZonotope`, `volumeReal_matrixZonotope_pos_iff_rank_eq`): for any generator
  matrix `Z : Matrix (Fin n) (Fin m) ℝ`, `volume.real (matrixZonotope Z) = zonotopeDetSum Z`, and
  this volume is strictly positive if and only if `Z` has full row rank `Z.rank = n`.
- **Reachable region, narrow controllable region, trajectory recovery, and linear transformation
  laws** (`reachableRegion_eq_vadd_smul_controllabilityZonotope`,
  `volumeReal_reachableRegion_eq_two_pow_mul_controllabilityZonotope`,
  `controllabilityMatrix`, `controllabilityZonotope_eq_matrixZonotope`,
  `volumeReal_reachableRegion_eq_two_pow_mul_zonotopeDetSum`,
  `volumeReal_singleInputReachableRegion_eq_two_pow_mul_zonotopeDetSum`,
  `errata_def2_reachable_ne_controllabilityZonotope`,
  `narrowControllableRegion_eq_image_inv_reachableRegion`,
  `reachableRegion_eq_image_inv_narrowControllableRegion`,
  `mem_narrowControllableRegion_iff_exists_controlTrajectory`,
  `volumeReal_narrowControllableRegion_eq`, `volumeReal_reachableRegion_eq_inv_det_mul_narrow`,
  `reachableRegion_conj`, `volumeReal_reachableRegion_conj`,
  `volumeReal_singleInputReachableRegion_of_conj`, `mulVec_apply_eq_dotProduct_row`,
  `transpose_mulVec_row_of_conj_diagonal`): `2^n` scaling between `[-1, 1]`-bounded reachable
  regions and `[0, 1]`-weighted controllability zonotopes, `N`-step steering to the origin along
  `Matrix.controlTrajectory`, mutual `A⁻¹` conversions with `|det A|⁻¹` volume scaling, and state
  similarity transformations with left-eigenvector row coordinates
  (`\label{eq:e220205}`–`\label{eq:e220213}`).

## Main declarations

- `Papers.arxiv_2210_08480.card_orderEmb_eq_choose`,
  `Papers.arxiv_2210_08480.card_orderEmb_mul_factorial`: determinant-evaluation count
  `m.choose n`.
- `Papers.arxiv_2210_08480.volumeReal_matrixZonotope`,
  `Papers.arxiv_2210_08480.volumeReal_matrixZonotope_pos_iff_rank_eq`: Theorem 1.
- `Papers.arxiv_2210_08480.reachableRegion_eq_vadd_smul_controllabilityZonotope`,
  `Papers.arxiv_2210_08480.volumeReal_reachableRegion_eq_two_pow_mul_controllabilityZonotope`,
  `Papers.arxiv_2210_08480.controllabilityMatrix`,
  `Papers.arxiv_2210_08480.controllabilityZonotope_eq_matrixZonotope`,
  `Papers.arxiv_2210_08480.volumeReal_reachableRegion_eq_two_pow_mul_zonotopeDetSum`,
  `Papers.arxiv_2210_08480.volumeReal_singleInputReachableRegion_eq_two_pow_mul_zonotopeDetSum`,
  `Papers.arxiv_2210_08480.errata_def2_reachable_ne_controllabilityZonotope`: affine scaling and
  `2^n` volume factor.
- `Papers.arxiv_2210_08480.narrowControllableRegion_eq_image_inv_reachableRegion`,
  `Papers.arxiv_2210_08480.reachableRegion_eq_image_inv_narrowControllableRegion`,
  `Papers.arxiv_2210_08480.mem_narrowControllableRegion_iff_exists_controlTrajectory`,
  `Papers.arxiv_2210_08480.volumeReal_narrowControllableRegion_eq`,
  `Papers.arxiv_2210_08480.volumeReal_reachableRegion_eq_inv_det_mul_narrow`: dual conversions,
  `N`-step recovery to `0`, and volume identities (`\label{eq:e220206}`–`\label{eq:e220210}`).
- `Papers.arxiv_2210_08480.reachableRegion_conj`,
  `Papers.arxiv_2210_08480.volumeReal_reachableRegion_conj`,
  `Papers.arxiv_2210_08480.volumeReal_singleInputReachableRegion_of_conj`,
  `Papers.arxiv_2210_08480.transpose_mulVec_row_of_conj_diagonal`: coordinate similarity laws and
  left-eigenvector modal input coordinates (`\label{eq:e220211}`–`\label{eq:e220213}`).

## Source correspondence

Source file: `paper13_2.tex` (`arXiv:2210.08480v1`).

- `\label{th:t22020101}`, `\label{eq:e220203}`:
  `Papers.arxiv_2210_08480.card_orderEmb_eq_choose`,
  `Papers.arxiv_2210_08480.card_orderEmb_mul_factorial`,
  `Papers.arxiv_2210_08480.volumeReal_matrixZonotope`,
  `Papers.arxiv_2210_08480.volumeReal_matrixZonotope_pos_iff_rank_eq`.
- `\label{eq:e220205}`–`\label{eq:e220210}`:
  `Papers.arxiv_2210_08480.reachableRegion_eq_vadd_smul_controllabilityZonotope`,
  `Papers.arxiv_2210_08480.volumeReal_reachableRegion_eq_two_pow_mul_controllabilityZonotope`,
  `Papers.arxiv_2210_08480.controllabilityMatrix`,
  `Papers.arxiv_2210_08480.controllabilityZonotope_eq_matrixZonotope`,
  `Papers.arxiv_2210_08480.volumeReal_reachableRegion_eq_two_pow_mul_zonotopeDetSum`,
  `Papers.arxiv_2210_08480.volumeReal_singleInputReachableRegion_eq_two_pow_mul_zonotopeDetSum`,
  `Papers.arxiv_2210_08480.errata_def2_reachable_ne_controllabilityZonotope`,
  `Papers.arxiv_2210_08480.narrowControllableRegion_eq_image_inv_reachableRegion`,
  `Papers.arxiv_2210_08480.reachableRegion_eq_image_inv_narrowControllableRegion`,
  `Papers.arxiv_2210_08480.mem_narrowControllableRegion_iff_exists_controlTrajectory`,
  `Papers.arxiv_2210_08480.volumeReal_narrowControllableRegion_eq`,
  `Papers.arxiv_2210_08480.volumeReal_reachableRegion_eq_inv_det_mul_narrow`.
- `\label{eq:e220211}`–`\label{eq:e220213}`:
  `Papers.arxiv_2210_08480.reachableRegion_conj`,
  `Papers.arxiv_2210_08480.volumeReal_reachableRegion_conj`,
  `Papers.arxiv_2210_08480.volumeReal_singleInputReachableRegion_of_conj`,
  `Papers.arxiv_2210_08480.mulVec_apply_eq_dotProduct_row`,
  `Papers.arxiv_2210_08480.transpose_mulVec_row_of_conj_diagonal`.

## Formalization Notes

- In Definition 2, the `[-1, 1]`-bounded reachable
  region `R_N^d(A)` and the `[0, 1]`-parameterized zonotope `C(P_N^d)` are written as equal sets;
  `errata_def2_reachable_ne_controllabilityZonotope` exhibits their distinctness on `A = 1, B = 1,
  N = 1` (`[-1, 1] ≠ [0, 1]`), while `reachableRegion_eq_vadd_smul_controllabilityZonotope` proves
  the exact affine dilation `R_N^d(A, B) = (-∑ A^k B 1) +ᵥ 2 • C(P_N^d)`.
-/

public section

namespace Papers.arxiv_2210_08480

open Set Finset Matrix MeasureTheory
open scoped Pointwise

/-! ### 1. Combinatorial complexity of ordered submatrix selection -/

/-- The number of strictly increasing column-index embeddings `Fin n ↪o Fin m` equals `m.choose
n`. -/
theorem card_orderEmb_eq_choose (n m : ℕ) :
    Fintype.card (Fin n ↪o Fin m) = m.choose n := by
  let P := (Finset.univ : Finset (Fin m)).powersetCard n
  have hcardP : Fintype.card P = m.choose n := by
    rw [Fintype.card_coe, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]
  rw [← hcardP]
  refine Fintype.card_congr
    { toFun := fun ι ↦ ⟨Finset.univ.map ι.toEmbedding,
        Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, by simp⟩⟩
      invFun := fun s ↦ s.1.orderEmbOfFin (Finset.mem_powersetCard.mp s.2).2
      left_inv := fun ι ↦ DFunLike.coe_injective <|
        (Finset.orderEmbOfFin_unique (by simp)
          (fun i ↦ Finset.mem_map.mpr ⟨i, Finset.mem_univ i, rfl⟩) ι.strictMono).symm
      right_inv := fun s ↦ Subtype.ext <| by
        ext x
        rw [← Finset.mem_coe, Finset.coe_map, Finset.coe_univ, Set.image_univ]
        change x ∈ Set.range (s.1.orderEmbOfFin (Finset.mem_powersetCard.mp s.2).2) ↔ x ∈ s.1
        rw [Finset.range_orderEmbOfFin, Finset.mem_coe] }

/-- Cleared-denominator factorial form of `\label{eq:e220203}`:
`Fintype.card (Fin n ↪o Fin m) * (n! * (m - n)!) = m!` for `n ≤ m`. -/
theorem card_orderEmb_mul_factorial {n m : ℕ} (hnm : n ≤ m) :
    Fintype.card (Fin n ↪o Fin m) * (n.factorial * (m - n).factorial) = m.factorial := by
  rw [card_orderEmb_eq_choose, ← mul_assoc, Nat.choose_mul_factorial_mul_factorial hnm]

/-! ### 2. Shephard–McMullen zonotope volume formula (Theorem 1) -/

private noncomputable def segBody {n : ℕ} (w : EuclideanSpace ℝ (Fin n)) :
    ConvexBody (EuclideanSpace ℝ (Fin n)) where
  carrier := segment ℝ 0 w
  convex' := convex_segment 0 w
  isCompact' := (Convex.isPolytope_segment 0 w).isCompact
  nonempty' := ⟨0, left_mem_segment ℝ 0 w⟩

private lemma coe_segBody {n : ℕ} (w : EuclideanSpace ℝ (Fin n)) :
    (segBody w : Set (EuclideanSpace ℝ (Fin n))) = segment ℝ 0 w := rfl

private lemma coe_sum_segBody_eq_zonotope {ι : Type*} {n : ℕ} (s : Finset ι)
    (v : ι → EuclideanSpace ℝ (Fin n)) :
    ((∑ i ∈ s, segBody (v i) : ConvexBody (EuclideanSpace ℝ (Fin n))) :
      Set (EuclideanSpace ℝ (Fin n))) = Convex.zonotope s v := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    rw [Finset.sum_empty, Convex.zonotope_empty]
    rfl
  | insert a t ha ih =>
    rw [Finset.sum_insert ha, ConvexBody.coe_add, ih, coe_segBody,
      ← Finset.singleton_union, Convex.zonotope_union (Finset.disjoint_singleton_left.mpr ha),
      Convex.zonotope_singleton]

private lemma volumeReal_toLp_image {n : ℕ} (S : Set (Fin n → ℝ)) :
    volume.real ((WithLp.toLp 2 : (Fin n → ℝ) → EuclideanSpace ℝ (Fin n)) '' S) =
      volume.real S := by
  let e := MeasurableEquiv.toLp 2 (Fin n → ℝ)
  have himg : (WithLp.toLp 2 : (Fin n → ℝ) → EuclideanSpace ℝ (Fin n)) '' S = e.symm ⁻¹' S :=
    e.toEquiv.image_eq_preimage_symm S
  rw [Measure.real, Measure.real, himg,
    (EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin n)).measure_preimage_equiv]

private lemma toLp_image_zonotope {ι : Type*} {n : ℕ} (s : Finset ι) (v : ι → Fin n → ℝ) :
    (WithLp.toLp 2 : (Fin n → ℝ) → EuclideanSpace ℝ (Fin n)) '' Convex.zonotope s v =
      Convex.zonotope s (fun i ↦ WithLp.toLp 2 (v i)) :=
  Convex.image_linearMap_zonotope (WithLp.linearEquiv 2 ℝ (Fin n → ℝ)).symm.toLinearMap s v

private lemma zonotope_finset_eq_image_Icc {n : ℕ} (I : Finset (Fin n)) (w : Fin n → Fin n → ℝ) :
    Convex.zonotope I w =
      (fun c : Fin n → ℝ ↦
        (Matrix.of fun r a : Fin n ↦ if a ∈ I then w a r else 0) *ᵥ c) '' Set.Icc 0 1 := by
  classical
  set W : Matrix (Fin n) (Fin n) ℝ := Matrix.of fun r a ↦ if a ∈ I then w a r else 0
  have hmul : ∀ c : Fin n → ℝ, W *ᵥ c = ∑ a ∈ I, c a • w a := fun c ↦ by
    ext r
    simp only [W, Matrix.mulVec, dotProduct, Matrix.of_apply, Finset.sum_apply, Pi.smul_apply,
      smul_eq_mul]
    rw [← Finset.sum_subset (Finset.subset_univ I) (fun a _ ha ↦ by simp [ha])]
    exact Finset.sum_congr rfl fun a ha ↦ by simp [ha, mul_comm]
  ext x
  simp only [Convex.mem_zonotope_iff, Set.mem_image, Set.mem_Icc, Pi.le_def, Pi.zero_apply,
    Pi.one_apply, hmul]
  constructor
  · rintro ⟨c, hc, rfl⟩
    refine ⟨fun a ↦ if a ∈ I then c a else 0,
      ⟨fun a ↦ by dsimp only; split_ifs with ha <;> [exact (hc a ha).1; exact le_rfl],
       fun a ↦ by dsimp only; split_ifs with ha <;> [exact (hc a ha).2; exact zero_le_one]⟩,
      Finset.sum_congr rfl fun a ha ↦ by simp [ha]⟩
  · rintro ⟨c, ⟨hc0, hc1⟩, rfl⟩
    exact ⟨c, fun a _ ↦ ⟨hc0 a, hc1 a⟩, rfl⟩

private lemma volumeReal_zonotope_finset {n : ℕ} (I : Finset (Fin n)) (w : Fin n → Fin n → ℝ) :
    volume.real (Convex.zonotope I w) =
      if I = Finset.univ then |(Matrix.of fun r a : Fin n ↦ w a r).det| else 0 := by
  classical
  set W : Matrix (Fin n) (Fin n) ℝ := Matrix.of fun r a ↦ if a ∈ I then w a r else 0
  have hvol : volume.real (Convex.zonotope I w) = |W.det| := by
    rw [zonotope_finset_eq_image_Icc, Measure.real]
    change (volume ((fun x ↦ W *ᵥ x) '' Set.Icc (0 : Fin n → ℝ) 1)).toReal = |W.det|
    rw [Matrix.volume_image_mulVec_Icc W (a := (0 : Fin n → ℝ)) (b := (1 : Fin n → ℝ))
      (fun _ ↦ zero_le_one)]
    simp [ENNReal.toReal_ofReal (abs_nonneg W.det)]
  rw [hvol]
  by_cases hI : I = Finset.univ
  · subst hI
    simp [W]
  · simp only [hI, ↓reduceIte, abs_eq_zero]
    obtain ⟨a₀, ha₀⟩ : ∃ a₀ : Fin n, a₀ ∉ I := by
      by_contra hall
      push Not at hall
      exact hI (Finset.eq_univ_iff_forall.mpr hall)
    exact Matrix.det_eq_zero_of_column_eq_zero a₀ fun r ↦ by simp [W, ha₀]

private lemma mixedVolume_segBody_eq {n : ℕ} (w : Fin n → Fin n → ℝ) :
    Convex.mixedVolume (fun a : Fin n ↦ (segBody (WithLp.toLp 2 (w a)) :
      Set (EuclideanSpace ℝ (Fin n)))) =
      (n.factorial : ℝ)⁻¹ * |(Matrix.of fun r a : Fin n ↦ w a r).det| := by
  rw [Convex.mixedVolume_def]
  congr 1
  have hterm : ∀ I : Finset (Fin n),
      volume.real (∑ a ∈ I, (segBody (WithLp.toLp 2 (w a)) : Set (EuclideanSpace ℝ (Fin n)))) =
        if I = Finset.univ then |(Matrix.of fun r a : Fin n ↦ w a r).det| else 0 := fun I ↦ by
    rw [← Convex.coe_finset_sum_convexBody, coe_sum_segBody_eq_zonotope, ← toLp_image_zonotope,
      volumeReal_toLp_image, volumeReal_zonotope_finset]
  simp_rw [hterm]
  rw [Finset.sum_eq_single Finset.univ]
  · simp
  · intro I _ hI; simp [hI]
  · intro h; exact absurd (Finset.mem_univ _) h

private lemma abs_det_submatrix_perm {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ)
    (σ : Equiv.Perm (Fin n)) :
    |(M.submatrix id σ).det| = |M.det| := by
  have htr : (M.submatrix id σ).det = (Mᵀ.submatrix σ id).det := by
    rw [← Matrix.det_transpose]; rfl
  rw [htr, Matrix.det_permute, Matrix.det_transpose]
  rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h | h <;> simp [h]

private lemma sum_abs_det_submatrix_eq_factorial_mul_zonotopeDetSum {n m : ℕ}
    (Z : Matrix (Fin n) (Fin m) ℝ) :
    (∑ f : Fin n → Fin m, |(Z.submatrix id f).det|) =
      (n.factorial : ℝ) * zonotopeDetSum Z := by
  classical
  have hfilt : (∑ f : Fin n → Fin m, |(Z.submatrix id f).det|) =
      ∑ f ∈ Finset.univ.filter (fun f : Fin n → Fin m ↦ Function.Injective f),
        |(Z.submatrix id f).det| := by
    rw [← Finset.sum_subset (Finset.subset_univ _)]
    intro f _ hf
    have hnot : ¬ Function.Injective f := fun h ↦ hf (Finset.mem_filter.mpr ⟨Finset.mem_univ f, h⟩)
    rw [Function.Injective] at hnot
    push Not at hnot
    obtain ⟨a₁, a₂, hfa, hne⟩ := hnot
    rw [abs_eq_zero]
    exact Matrix.det_zero_of_column_eq hne (fun i ↦ by simp [hfa])
  rw [hfilt]
  have hbij : (∑ p : (Fin n ↪o Fin m) × Equiv.Perm (Fin n),
      |(Z.submatrix id p.1).det|) =
      ∑ f ∈ Finset.univ.filter (fun f : Fin n → Fin m ↦ Function.Injective f),
        |(Z.submatrix id f).det| := by
    refine Finset.sum_bij (fun p _ ↦ p.1 ∘ p.2)
      (fun p _ ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, p.1.injective.comp p.2.injective⟩)
      (fun p₁ _ p₂ _ h ↦ ?_)
      (fun f hf ↦ ?_)
      (fun p _ ↦ ?_)
    · have hmap : Finset.univ.map p₁.1.toEmbedding = Finset.univ.map p₂.1.toEmbedding := by
        ext x
        simp only [Finset.mem_map, Finset.mem_univ, true_and]
        refine ⟨fun ⟨a, ha⟩ ↦ ⟨p₂.2 (p₁.2.symm a), ?_⟩, fun ⟨a, ha⟩ ↦ ⟨p₁.2 (p₂.2.symm a), ?_⟩⟩
        · have h1 := congrFun h (p₁.2.symm a)
          change p₂.1 (p₂.2 (p₁.2.symm a)) = x
          rw [← Function.comp_apply (f := p₂.1) (g := p₂.2), ← h1, Function.comp_apply,
            Equiv.apply_symm_apply]
          exact ha
        · have h1 := congrFun h (p₂.2.symm a)
          change p₁.1 (p₁.2 (p₂.2.symm a)) = x
          rw [← Function.comp_apply (f := p₁.1) (g := p₁.2), h1, Function.comp_apply,
            Equiv.apply_symm_apply]
          exact ha
      have h1 : p₁.1 = p₂.1 := by
        have hu1 := (Finset.orderEmbOfFin_unique (s := Finset.univ.map p₁.1.toEmbedding)
          (by simp) (fun i ↦ Finset.mem_map.mpr ⟨i, Finset.mem_univ i, rfl⟩) p₁.1.strictMono).symm
        have hu2 := (Finset.orderEmbOfFin_unique (s := Finset.univ.map p₁.1.toEmbedding)
          (by simp) (fun i ↦ hmap ▸ Finset.mem_map.mpr ⟨i, Finset.mem_univ i, rfl⟩)
          p₂.1.strictMono).symm
        exact DFunLike.coe_injective (hu1.symm.trans hu2)
      have h2 : p₁.2 = p₂.2 := Equiv.ext fun a ↦ p₁.1.injective (by
        have ha := congrFun h a
        simpa [h1] using ha)
      exact Prod.ext h1 h2
    · have hinj : Function.Injective f := (Finset.mem_filter.mp hf).2
      let s : Finset (Fin m) := Finset.univ.image f
      have hs : s.card = n := by
        rw [Finset.card_image_of_injective _ hinj, Finset.card_univ, Fintype.card_fin]
      let ι : Fin n ↪o Fin m := s.orderEmbOfFin hs
      let e_f : Fin n ≃ s := Equiv.ofBijective
        (fun a ↦ ⟨f a, Finset.mem_image_of_mem f (Finset.mem_univ a)⟩)
        ⟨fun a₁ a₂ h ↦ hinj (congrArg Subtype.val h),
         fun ⟨y, hy⟩ ↦ by
           obtain ⟨a, _, rfl⟩ := Finset.mem_image.mp hy
           exact ⟨a, rfl⟩⟩
      let σ : Equiv.Perm (Fin n) := e_f.trans (s.orderIsoOfFin hs).toEquiv.symm
      refine ⟨(ι, σ), Finset.mem_univ _, funext fun a ↦ ?_⟩
      change s.orderEmbOfFin hs ((s.orderIsoOfFin hs).symm (e_f a)) = f a
      have hcoe : s.orderEmbOfFin hs ((s.orderIsoOfFin hs).symm (e_f a)) =
          ((s.orderIsoOfFin hs ((s.orderIsoOfFin hs).symm (e_f a)) : s) : Fin m) := rfl
      rw [hcoe, OrderIso.apply_symm_apply]
      rfl
    · have hsub : Z.submatrix id (p.1 ∘ p.2) = (Z.submatrix id p.1).submatrix id p.2 := rfl
      rw [hsub, abs_det_submatrix_perm]
  rw [← hbij, Fintype.sum_prod_type]
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin,
    nsmul_eq_mul, ← Finset.mul_sum, zonotopeDetSum_def]

/-- **Shephard–McMullen zonotope volume formula (Theorem 1)**: for any generator matrix `Z :
Matrix (Fin n) (Fin m) ℝ`, the Lebesgue volume
of `matrixZonotope Z` equals `zonotopeDetSum Z = ∑ ι : Fin n ↪o Fin m, |(Z.submatrix id ι).det|`. -/
theorem volumeReal_matrixZonotope {n m : ℕ} (Z : Matrix (Fin n) (Fin m) ℝ) :
    volume.real (matrixZonotope Z) = zonotopeDetSum Z := by
  let E := EuclideanSpace ℝ (Fin n)
  let K : Fin m → ConvexBody E := fun j ↦ segBody (WithLp.toLp 2 (Z.col j))
  have hvol : volume.real (matrixZonotope Z) =
      volume.real ((∑ j : Fin m, (1 : ℝ) • K j : ConvexBody E) : Set E) := by
    simp only [one_smul]
    rw [coe_sum_segBody_eq_zonotope, ← toLp_image_zonotope, volumeReal_toLp_image,
      matrixZonotope_def]
  rw [hvol, Convex.volumeReal_sum_smul_eq_sum_mixedVolume K (fun _ ↦ zero_le_one)]
  have hterm : ∀ f : Fin n → Fin m,
      (∏ _a : Fin n, (1 : ℝ)) * Convex.mixedVolume (fun a ↦ (K (f a) : Set E)) =
        (n.factorial : ℝ)⁻¹ * |(Z.submatrix id f).det| := fun f ↦ by
    rw [Finset.prod_const_one, one_mul, mixedVolume_segBody_eq]
    rfl
  simp_rw [hterm, ← Finset.mul_sum, sum_abs_det_submatrix_eq_factorial_mul_zonotopeDetSum]
  exact inv_mul_cancel_left₀ (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)) _

/-- **Full-row-rank positivity characterization for Theorem 1**: the
zonotope `matrixZonotope Z` has strictly positive `n`-dimensional Lebesgue volume if and only if
`Z : Matrix (Fin n) (Fin m) ℝ` has full row rank `Z.rank = n`. -/
theorem volumeReal_matrixZonotope_pos_iff_rank_eq {n m : ℕ} (Z : Matrix (Fin n) (Fin m) ℝ) :
    0 < volume.real (matrixZonotope Z) ↔ Z.rank = n := by
  rw [volumeReal_matrixZonotope]
  have hsum_pos : 0 < zonotopeDetSum Z ↔ ∃ f : Fin n → Fin m, (Z.submatrix id f).det ≠ 0 := by
    have hfac : (0 : ℝ) < n.factorial := Nat.cast_pos.mpr (Nat.factorial_pos n)
    rw [← mul_pos_iff_of_pos_left hfac, ← sum_abs_det_submatrix_eq_factorial_mul_zonotopeDetSum,
      Finset.sum_pos_iff_of_nonneg (fun _ _ ↦ abs_nonneg _)]
    simp [abs_pos]
  rw [hsum_pos]
  have hrank_le : Z.rank ≤ n := by
    simpa using Matrix.rank_le_card_height Z
  have hrank_eq : Z.rank = n ↔ n ≤ Z.rank :=
    ⟨fun h ↦ by omega, fun h ↦ le_antisymm hrank_le h⟩
  rw [hrank_eq, Matrix.le_rank_iff_exists_det_submatrix_ne_zero]
  constructor
  · rintro ⟨f, hf⟩
    have hinj : Function.Injective f := by
      by_contra hnot
      rw [Function.Injective] at hnot
      push Not at hnot
      obtain ⟨a₁, a₂, hfa, hne⟩ := hnot
      exact hf (Matrix.det_zero_of_column_eq hne (fun i ↦ by simp [hfa]))
    exact ⟨⟨id, Function.injective_id⟩, ⟨f, hinj⟩, hf⟩
  · rintro ⟨r, c, hrc⟩
    have hbij : Function.Bijective r := (Fintype.bijective_iff_injective_and_card r).mpr
      ⟨r.injective, by simp⟩
    let σ : Equiv.Perm (Fin n) := Equiv.ofBijective r hbij
    refine ⟨c, ?_⟩
    have hsub : Z.submatrix r c = (Z.submatrix id c).submatrix σ id := rfl
    rw [hsub, Matrix.det_permute] at hrc
    intro h0
    rw [h0, mul_zero] at hrc
    exact hrc rfl

/-! ### 3. Reachable region, narrow controllable region, and volume relations -/

private lemma volumeReal_image_mulVec {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ)
    (S : Set (Fin n → ℝ)) :
    volume.real ((fun x ↦ M *ᵥ x) '' S) = |M.det| * volume.real S := by
  change volume.real (M.toLin' '' S) = |M.det| * volume.real S
  rw [Measure.real, Measure.addHaar_image_linearMap volume M.toLin' S, LinearMap.det_toLin',
    ENNReal.toReal_mul, ENNReal.toReal_ofReal (abs_nonneg M.det), ← Measure.real]

/-- The `N`-step `[-1, 1]`-bounded reachable region `reachableRegion A B N` is the translate by
`-∑ k : Fin N, (A ^ (k : ℕ) * B) *ᵥ 1` of the factor-`2` dilation
`(2 : ℝ) • controllabilityZonotope A B N`. -/
theorem reachableRegion_eq_vadd_smul_controllabilityZonotope {n r : ℕ}
    (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin r) ℝ) (N : ℕ) :
    reachableRegion A B N =
      (-∑ k : Fin N, (A ^ (k : ℕ) * B) *ᵥ 1) +ᵥ (2 : ℝ) • controllabilityZonotope A B N := by
  have hlin : ∀ c : Fin N → Fin r → ℝ,
      (-∑ k : Fin N, (A ^ (k : ℕ) * B) *ᵥ 1) +
        (2 : ℝ) • ∑ k : Fin N, (A ^ (k : ℕ) * B) *ᵥ c k =
      ∑ k : Fin N, (A ^ (k : ℕ) * B) *ᵥ fun j ↦ 2 * c k j - 1 := fun c ↦ by
    rw [Finset.smul_sum, ← Finset.sum_neg_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    ext i
    simp only [Pi.add_apply, Pi.neg_apply, Pi.smul_apply, smul_eq_mul, Matrix.mulVec, dotProduct,
      Pi.one_apply, mul_one, Finset.mul_sum, ← Finset.sum_neg_distrib, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun _ _ ↦ by ring
  ext x
  simp only [mem_reachableRegion_iff, Set.mem_vadd_set, Set.mem_smul_set,
    mem_controllabilityZonotope_iff, vadd_eq_add]
  constructor
  · rintro ⟨u, hu, rfl⟩
    refine ⟨(2 : ℝ) • ∑ k : Fin N, (A ^ (k : ℕ) * B) *ᵥ fun j ↦ (u k j + 1) / 2,
      ⟨_, ⟨fun k j ↦ (u k j + 1) / 2,
        fun k j ↦ ⟨by linarith [(abs_le.mp (hu k j)).1], by linarith [(abs_le.mp (hu k j)).2]⟩,
        rfl⟩, rfl⟩, ?_⟩
    rw [hlin]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    congr 1; ext j; ring
  · rintro ⟨_, ⟨_, ⟨c, hc, rfl⟩, rfl⟩, rfl⟩
    exact ⟨fun k j ↦ 2 * c k j - 1,
      fun k j ↦ abs_le.mpr ⟨by linarith [(hc k j).1], by linarith [(hc k j).2]⟩,
      (hlin c).symm⟩

/-- The volume of `reachableRegion A B N` equals `2^n` times the volume of the `[0, 1]`-weighted
controllability zonotope `controllabilityZonotope A B N`. -/
theorem volumeReal_reachableRegion_eq_two_pow_mul_controllabilityZonotope {n r : ℕ}
    (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin r) ℝ) (N : ℕ) :
    volume.real (reachableRegion A B N) =
      (2 : ℝ) ^ n * volume.real (controllabilityZonotope A B N) := by
  rw [reachableRegion_eq_vadd_smul_controllabilityZonotope, Measure.real, measure_vadd,
    Measure.addHaar_smul_of_nonneg volume (by norm_num : (0 : ℝ) ≤ 2),
    Module.finrank_fin_fun ℝ, ENNReal.toReal_mul,
    ENNReal.toReal_ofReal (pow_nonneg (by norm_num) n), ← Measure.real]

/-- For a single-input system `(A, b)`, the volume of `singleInputReachableRegion A b N` equals
`2^n * zonotopeDetSum (singleInputControllabilityMatrix A b N)`. -/
theorem volumeReal_singleInputReachableRegion_eq_two_pow_mul_zonotopeDetSum {n : ℕ}
    (A : Matrix (Fin n) (Fin n) ℝ) (b : Fin n → ℝ) (N : ℕ) :
    volume.real (singleInputReachableRegion A b N) =
      (2 : ℝ) ^ n * zonotopeDetSum (singleInputControllabilityMatrix A b N) := by
  rw [singleInputReachableRegion_def,
    volumeReal_reachableRegion_eq_two_pow_mul_controllabilityZonotope,
    singleInputControllabilityZonotope_eq_matrixZonotope, volumeReal_matrixZonotope]

/-- The multi-input `N`-step controllability generator matrix
`P_N^d = [B, A B, …, A^{N-1} B] ∈ ℝ^{n × (N * r)}`, whose columns correspond
to `(k, j) : Fin N × Fin r` under `finProdFinEquiv : Fin N × Fin r ≃ Fin (N * r)`. -/
def controllabilityMatrix {n r : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (B : Matrix (Fin n) (Fin r) ℝ) (N : ℕ) : Matrix (Fin n) (Fin (N * r)) ℝ :=
  Matrix.of fun i m ↦
    let kr := finProdFinEquiv.symm m
    (A ^ (kr.1 : ℕ) * B) i kr.2

/-- Definitional unfolding of `controllabilityMatrix`. -/
theorem controllabilityMatrix_def {n r : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (B : Matrix (Fin n) (Fin r) ℝ) (N : ℕ) :
    controllabilityMatrix A B N =
      Matrix.of fun i m ↦
        let kr := finProdFinEquiv.symm m
        (A ^ (kr.1 : ℕ) * B) i kr.2 := by rfl

/-- Entrywise evaluation of `controllabilityMatrix` at column `finProdFinEquiv (k, j)`. -/
theorem controllabilityMatrix_apply_prod {n r : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (B : Matrix (Fin n) (Fin r) ℝ) (N : ℕ) (i : Fin n) (k : Fin N) (j : Fin r) :
    controllabilityMatrix A B N i (finProdFinEquiv (k, j)) = (A ^ (k : ℕ) * B) i j := by
  rw [controllabilityMatrix_def, Matrix.of_apply]
  dsimp only
  rw [Equiv.symm_apply_apply]

/-- For any multi-input system `(A, B)`, `controllabilityZonotope A B N` coincides with
`matrixZonotope (controllabilityMatrix A B N)`. -/
theorem controllabilityZonotope_eq_matrixZonotope {n r : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (B : Matrix (Fin n) (Fin r) ℝ) (N : ℕ) :
    controllabilityZonotope A B N = matrixZonotope (controllabilityMatrix A B N) := by
  ext x
  rw [mem_controllabilityZonotope_iff, matrixZonotope_eq_image_Icc]
  simp only [Set.mem_image, Set.mem_Icc, Pi.le_def, Pi.zero_apply, Pi.one_apply]
  have hmul : ∀ c : Fin N → Fin r → ℝ,
      controllabilityMatrix A B N *ᵥ
        (fun m ↦ c (finProdFinEquiv.symm m).1 (finProdFinEquiv.symm m).2) =
      ∑ k : Fin N, (A ^ (k : ℕ) * B) *ᵥ c k := fun c ↦ by
    ext i
    simp only [Matrix.mulVec, dotProduct, Finset.sum_apply]
    rw [← Equiv.sum_comp finProdFinEquiv, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    rw [controllabilityMatrix_apply_prod, Equiv.symm_apply_apply]
  constructor
  · rintro ⟨c, hc, rfl⟩
    refine ⟨fun m ↦ c (finProdFinEquiv.symm m).1 (finProdFinEquiv.symm m).2,
      ⟨fun m ↦ (hc _ _).1, fun m ↦ (hc _ _).2⟩, hmul c⟩
  · rintro ⟨d, ⟨hd0, hd1⟩, rfl⟩
    let c : Fin N → Fin r → ℝ := fun k j ↦ d (finProdFinEquiv (k, j))
    refine ⟨c, fun k j ↦ ⟨hd0 _, hd1 _⟩, ?_⟩
    have hd_eq : (fun m ↦ c (finProdFinEquiv.symm m).1 (finProdFinEquiv.symm m).2) = d := by
      ext m
      dsimp only [c]
      rw [Equiv.apply_symm_apply]
    rw [← hmul c, hd_eq]

/-- For any multi-input system `(A, B)`, the volume of `reachableRegion A B N` equals
`2^n * zonotopeDetSum (controllabilityMatrix A B N)`. -/
theorem volumeReal_reachableRegion_eq_two_pow_mul_zonotopeDetSum {n r : ℕ}
    (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin r) ℝ) (N : ℕ) :
    volume.real (reachableRegion A B N) =
      (2 : ℝ) ^ n * zonotopeDetSum (controllabilityMatrix A B N) := by
  rw [volumeReal_reachableRegion_eq_two_pow_mul_controllabilityZonotope,
    controllabilityZonotope_eq_matrixZonotope, volumeReal_matrixZonotope]

/-- **Counterexample to direct set equality in Definition 2**: for the
one-dimensional single-input system `A = 1`, `B = 1` at `N = 1`, `-1` lies in
`reachableRegion 1 1 1 = [-1, 1]` but not in `controllabilityZonotope 1 1 1 = [0, 1]`. -/
theorem errata_def2_reachable_ne_controllabilityZonotope :
    reachableRegion (1 : Matrix (Fin 1) (Fin 1) ℝ) (1 : Matrix (Fin 1) (Fin 1) ℝ) 1 ≠
      controllabilityZonotope (1 : Matrix (Fin 1) (Fin 1) ℝ) (1 : Matrix (Fin 1) (Fin 1) ℝ) 1 := by
  intro heq
  have hmem : (fun _ : Fin 1 ↦ (-1 : ℝ)) ∈
      reachableRegion (1 : Matrix (Fin 1) (Fin 1) ℝ) (1 : Matrix (Fin 1) (Fin 1) ℝ) 1 := by
    rw [mem_reachableRegion_iff]
    refine ⟨fun _ _ ↦ -1, fun _ _ ↦ by norm_num, ?_⟩
    ext i; fin_cases i; simp
  rw [heq, mem_controllabilityZonotope_iff] at hmem
  rcases hmem with ⟨c, hc, hsum⟩
  have hval := congrFun hsum 0
  simp only [Finset.univ_unique, Fin.default_eq_zero, Fin.val_zero, pow_zero, Matrix.one_mul,
    Finset.sum_singleton, Matrix.one_mulVec] at hval
  linarith [(hc 0 0).1]

/-- Linear conversion from the reachable region of `(A⁻¹, B)` to the narrow controllable region of
`(A, B)`: `R_N^c(A, B) = A⁻¹ R_N^d(A⁻¹, B)`. -/
theorem narrowControllableRegion_eq_image_inv_reachableRegion {n r : ℕ}
    (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin r) ℝ) (N : ℕ) :
    narrowControllableRegion A B N = (fun x ↦ A⁻¹ *ᵥ x) '' reachableRegion A⁻¹ B N := by
  have hsum : ∀ u : Fin N → Fin r → ℝ,
      (∑ k : Fin N, ((A⁻¹) ^ (N - (k : ℕ)) * B) *ᵥ u k) =
        A⁻¹ *ᵥ ∑ k : Fin N, ((A⁻¹) ^ (k : ℕ) * B) *ᵥ u (Fin.rev k) := fun u ↦ by
    rw [← Equiv.sum_comp Fin.revPerm]
    change (∑ k : Fin N, ((A⁻¹) ^ (N - (Fin.rev k : ℕ)) * B) *ᵥ u (Fin.rev k)) =
      A⁻¹.toLin' (∑ k : Fin N, ((A⁻¹) ^ (k : ℕ) * B) *ᵥ u (Fin.rev k))
    rw [map_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    have hk : N - (Fin.rev k : ℕ) = (k : ℕ) + 1 := by
      have := k.isLt; rw [Fin.val_rev]; omega
    change ((A⁻¹) ^ (N - (Fin.rev k : ℕ)) * B) *ᵥ u (Fin.rev k) =
      A⁻¹ *ᵥ (((A⁻¹) ^ (k : ℕ) * B) *ᵥ u (Fin.rev k))
    rw [hk, pow_succ', Matrix.mul_assoc, Matrix.mulVec_mulVec]
  ext x
  simp only [mem_narrowControllableRegion_iff, Set.mem_image, mem_reachableRegion_iff]
  constructor
  · rintro ⟨u, hu, rfl⟩
    exact ⟨_, ⟨fun k ↦ u (Fin.rev k), fun k j ↦ hu (Fin.rev k) j, rfl⟩, (hsum u).symm⟩
  · rintro ⟨_, ⟨u, hu, rfl⟩, rfl⟩
    refine ⟨fun k ↦ u (Fin.rev k), fun k j ↦ hu (Fin.rev k) j, ?_⟩
    rw [hsum]
    simp

/-- Linear conversion from the narrow controllable region of `(A⁻¹, B)` to the reachable region of
`(A, B)`: `R_N^d(A, B) = A⁻¹ R_N^c(A⁻¹, B)`. -/
theorem reachableRegion_eq_image_inv_narrowControllableRegion {n r : ℕ}
    (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin r) ℝ) (N : ℕ)
    (hA : IsUnit A.det) :
    reachableRegion A B N = (fun x ↦ A⁻¹ *ᵥ x) '' narrowControllableRegion A⁻¹ B N := by
  rw [narrowControllableRegion_eq_image_inv_reachableRegion A⁻¹ B N,
    Matrix.nonsing_inv_nonsing_inv A hA, ← Set.image_comp]
  have hcomp : ((fun x ↦ A⁻¹ *ᵥ x) ∘ fun x ↦ A *ᵥ x) = id := by
    ext x : 1
    simp [Function.comp_apply, Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul A hA]
  rw [hcomp, Set.image_id]

private lemma mul_pow_inv_add {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (hA : IsUnit A.det)
    (k : ℕ) : ∀ d : ℕ, A ^ (k + d) * (A⁻¹) ^ d = A ^ k
  | 0 => by simp
  | d + 1 => by
    rw [← Nat.add_assoc, pow_succ, pow_succ', Matrix.mul_assoc (A ^ (k + d)) A,
      ← Matrix.mul_assoc A A⁻¹ (A⁻¹ ^ d), Matrix.mul_nonsing_inv A hA, Matrix.one_mul]
    exact mul_pow_inv_add A hA k d

private lemma inv_pow_mul_pow_add {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (hA : IsUnit A.det)
    (m : ℕ) : ∀ d : ℕ, (A⁻¹) ^ (m + d) * A ^ d = (A⁻¹) ^ m
  | 0 => by simp
  | d + 1 => by
    rw [← Nat.add_assoc, pow_succ (A⁻¹), pow_succ' A, Matrix.mul_assoc (A⁻¹ ^ (m + d)) A⁻¹,
      ← Matrix.mul_assoc A⁻¹ A (A ^ d), Matrix.nonsing_inv_mul A hA, Matrix.one_mul]
    exact inv_pow_mul_pow_add A hA m d

/-- Dynamical recovery characterization of `narrowControllableRegion A B N`: when `A` is
invertible (`IsUnit A.det`),
`x₀ ∈ narrowControllableRegion A B N` if and only if `x₀` can be steered to the origin `0` at step
`N` along `Matrix.controlTrajectory A B x₀ u` by some `[-1, 1]`-bounded input sequence `u`. -/
theorem mem_narrowControllableRegion_iff_exists_controlTrajectory {n r : ℕ}
    {A : Matrix (Fin n) (Fin n) ℝ} {B : Matrix (Fin n) (Fin r) ℝ} {N : ℕ}
    (hA : IsUnit A.det) {x₀ : Fin n → ℝ} :
    x₀ ∈ narrowControllableRegion A B N ↔
      ∃ u : ℕ → Fin r → ℝ, (∀ k < N, ∀ j, |u k j| ≤ 1) ∧
        Matrix.controlTrajectory A B x₀ u N = 0 := by
  rw [mem_narrowControllableRegion_iff]
  constructor
  · rintro ⟨u, hu, rfl⟩
    refine ⟨fun k ↦ if hk : k < N then -u ⟨N - 1 - k, by omega⟩ else 0,
      fun k hk j ↦ by simp [hk, hu], ?_⟩
    rw [Matrix.controlTrajectory_eq_pow_add_sum, ← Fin.sum_univ_eq_sum_range]
    have hfirst : (A ^ N) *ᵥ (∑ k : Fin N, ((A⁻¹) ^ (N - (k : ℕ)) * B) *ᵥ u k) =
        ∑ k : Fin N, (A ^ (k : ℕ) * B) *ᵥ u k := by
      change (A ^ N).toLin' _ = _
      rw [map_sum]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      change (A ^ N) *ᵥ (((A⁻¹) ^ (N - (k : ℕ)) * B) *ᵥ u k) = _
      rw [Matrix.mulVec_mulVec, ← Matrix.mul_assoc]
      have hpowA : A ^ N = A ^ ((k : ℕ) + (N - (k : ℕ))) :=
        congrArg (A ^ ·) (by have := k.2; omega)
      rw [hpowA, mul_pow_inv_add A hA (k : ℕ) (N - (k : ℕ))]
    have hsecond : (∑ m : Fin N, (A ^ (N - 1 - (m : ℕ)) * B) *ᵥ
        (if hm : (m : ℕ) < N then -u ⟨N - 1 - (m : ℕ), by omega⟩ else 0)) =
        -∑ k : Fin N, (A ^ (k : ℕ) * B) *ᵥ u k := by
      rw [← Equiv.sum_comp Fin.revPerm, ← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      have hk : (Fin.rev k : ℕ) < N := (Fin.rev k).2
      have hidx : N - 1 - (Fin.rev k : ℕ) = (k : ℕ) := by
        have := k.2; rw [Fin.val_rev]; omega
      have hu_eq : u ⟨N - 1 - (Fin.rev k : ℕ), by omega⟩ = u k := congrArg u (Fin.ext hidx)
      simp only [Fin.revPerm_apply, hk, ↓reduceDIte, Matrix.mulVec_neg]
      rw [hu_eq, hidx]
    rw [hfirst, hsecond, add_neg_cancel]
  · rintro ⟨u, hu, htraj⟩
    rw [Matrix.controlTrajectory_eq_pow_add_sum, ← Fin.sum_univ_eq_sum_range] at htraj
    have hx₀ : x₀ = -((A⁻¹ ^ N) *ᵥ ∑ m : Fin N, (A ^ (N - 1 - (m : ℕ)) * B) *ᵥ u m) := by
      have hmul := congrArg ((A⁻¹ ^ N) *ᵥ ·) htraj
      rw [Matrix.mulVec_add, Matrix.mulVec_zero, Matrix.mulVec_mulVec] at hmul
      have hinvN : A⁻¹ ^ N * A ^ N = 1 := by
        simpa using inv_pow_mul_pow_add A hA 0 N
      rw [hinvN, Matrix.one_mulVec] at hmul
      exact eq_neg_of_add_eq_zero_left hmul
    refine ⟨fun k ↦ -u (N - 1 - (k : ℕ)),
      fun k j ↦ by dsimp; rw [abs_neg]; exact hu (N - 1 - (k : ℕ)) (by have := k.2; omega) j, ?_⟩
    rw [hx₀]
    change _ = -((A⁻¹ ^ N).toLin' (∑ m : Fin N, (A ^ (N - 1 - (m : ℕ)) * B) *ᵥ u m))
    rw [map_sum, ← Finset.sum_neg_distrib, ← Equiv.sum_comp Fin.revPerm]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    change ((A⁻¹) ^ (N - (Fin.rev k : ℕ)) * B) *ᵥ (-u (N - 1 - (Fin.rev k : ℕ))) =
      -((A⁻¹ ^ N) *ᵥ ((A ^ (N - 1 - (k : ℕ)) * B) *ᵥ u k))
    have hidx : N - 1 - (Fin.rev k : ℕ) = (k : ℕ) := by
      have := k.2; rw [Fin.val_rev]; omega
    have hsub : N - (Fin.rev k : ℕ) = (k : ℕ) + 1 := by
      have := k.2; rw [Fin.val_rev]; omega
    have hpow_inv : A⁻¹ ^ N = A⁻¹ ^ (((k : ℕ) + 1) + (N - 1 - (k : ℕ))) :=
      congrArg (A⁻¹ ^ ·) (by have := k.2; omega)
    rw [hidx, hsub, Matrix.mulVec_neg, Matrix.mulVec_mulVec, ← Matrix.mul_assoc, hpow_inv,
      inv_pow_mul_pow_add A hA ((k : ℕ) + 1) (N - 1 - (k : ℕ))]

/-- Volume relation between the narrow controllable region `R_N^c(A, B)` and the reachable region
`R_N^d(A⁻¹, B)`: `volume.real (R_N^c(A, B)) = |det A|⁻¹ * volume.real (R_N^d(A⁻¹, B))`. -/
theorem volumeReal_narrowControllableRegion_eq {n r : ℕ}
    (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin r) ℝ) (N : ℕ)
    (hA : IsUnit A.det) :
    volume.real (narrowControllableRegion A B N) =
      |A.det|⁻¹ * volume.real (reachableRegion A⁻¹ B N) := by
  have hdet : (A⁻¹).det = (A.det)⁻¹ := by
    refine eq_inv_of_mul_eq_one_left ?_
    rw [← Matrix.det_mul, Matrix.nonsing_inv_mul A hA, Matrix.det_one]
  rw [narrowControllableRegion_eq_image_inv_reachableRegion A B N,
    volumeReal_image_mulVec, hdet, abs_inv]

/-- Volume relation between the reachable region `R_N^d(A, B)` and the narrow controllable region
`R_N^c(A⁻¹, B)`: `volume.real (R_N^d(A, B)) = |det A|⁻¹ * volume.real (R_N^c(A⁻¹, B))`. -/
theorem volumeReal_reachableRegion_eq_inv_det_mul_narrow {n r : ℕ}
    (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin r) ℝ) (N : ℕ)
    (hA : IsUnit A.det) :
    volume.real (reachableRegion A B N) =
      |A.det|⁻¹ * volume.real (narrowControllableRegion A⁻¹ B N) := by
  rw [reachableRegion_eq_image_inv_narrowControllableRegion A B N hA,
    volumeReal_image_mulVec, Matrix.det_nonsing_inv, Ring.inverse_eq_inv', abs_inv]

private lemma conj_pow_mul {n r : ℕ} (W A : Matrix (Fin n) (Fin n) ℝ)
    (B : Matrix (Fin n) (Fin r) ℝ) (hW : IsUnit W.det) (k : ℕ) :
    (W * A * W⁻¹) ^ k * (W * B) = W * (A ^ k * B) := by
  have hpow : (W * A * W⁻¹) ^ k = W * A ^ k * W⁻¹ := by
    induction k with
    | zero => simp [Matrix.mul_nonsing_inv W hW]
    | succ k ih =>
      rw [pow_succ, ih, pow_succ]
      calc (W * A ^ k * W⁻¹) * (W * A * W⁻¹)
          = W * A ^ k * (W⁻¹ * W) * A * W⁻¹ := by simp only [Matrix.mul_assoc]
        _ = W * (A ^ k * A) * W⁻¹ := by
            rw [Matrix.nonsing_inv_mul W hW, Matrix.mul_one]
            simp only [Matrix.mul_assoc]
  rw [hpow]
  calc (W * A ^ k * W⁻¹) * (W * B)
      = W * A ^ k * (W⁻¹ * W) * B := by simp only [Matrix.mul_assoc]
    _ = W * (A ^ k * B) := by
        rw [Matrix.nonsing_inv_mul W hW, Matrix.mul_one, Matrix.mul_assoc]

/-- Under an invertible state transformation `x̄ = W x`, the reachable region transforms as
`R_N^d(W A W⁻¹, W B) = W R_N^d(A, B)`. -/
theorem reachableRegion_conj {n r : ℕ} (W A : Matrix (Fin n) (Fin n) ℝ)
    (B : Matrix (Fin n) (Fin r) ℝ) (N : ℕ) (hW : IsUnit W.det) :
    reachableRegion (W * A * W⁻¹) (W * B) N =
      (fun x ↦ W *ᵥ x) '' reachableRegion A B N := by
  have hsum : ∀ u : Fin N → Fin r → ℝ,
      (∑ k : Fin N, ((W * A * W⁻¹) ^ (k : ℕ) * (W * B)) *ᵥ u k) =
        W *ᵥ ∑ k : Fin N, (A ^ (k : ℕ) * B) *ᵥ u k := fun u ↦ by
    change _ = W.toLin' (∑ k : Fin N, (A ^ (k : ℕ) * B) *ᵥ u k)
    rw [map_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    change ((W * A * W⁻¹) ^ (k : ℕ) * (W * B)) *ᵥ u k = W *ᵥ ((A ^ (k : ℕ) * B) *ᵥ u k)
    rw [conj_pow_mul W A B hW, Matrix.mulVec_mulVec]
  ext x
  simp only [mem_reachableRegion_iff, Set.mem_image]
  constructor
  · rintro ⟨u, hu, rfl⟩
    exact ⟨_, ⟨u, hu, rfl⟩, (hsum u).symm⟩
  · rintro ⟨_, ⟨u, hu, rfl⟩, rfl⟩
    exact ⟨u, hu, hsum u⟩

/-- Volume transformation under a state similarity transformation `Σ(W A W⁻¹, W B)`:
`volume.real (R_N^d(W A W⁻¹, W B)) = |det W| * volume.real (R_N^d(A, B))`. -/
theorem volumeReal_reachableRegion_conj {n r : ℕ} (W A : Matrix (Fin n) (Fin n) ℝ)
    (B : Matrix (Fin n) (Fin r) ℝ) (N : ℕ) (hW : IsUnit W.det) :
    volume.real (reachableRegion (W * A * W⁻¹) (W * B) N) =
      |W.det| * volume.real (reachableRegion A B N) := by
  rw [reachableRegion_conj W A B N hW, volumeReal_image_mulVec]

/-- Single-input reachable-region volume under similarity transformation `(W A W⁻¹, W *ᵥ b)`:
`volume.real (R_N^d(A, b)) = |det(W⁻¹)| * volume.real (R_N^d(W A W⁻¹, W *ᵥ b))`
(`\label{eq:e220211}`–`\label{eq:e220213}`). -/
theorem volumeReal_singleInputReachableRegion_of_conj {n : ℕ}
    (W A : Matrix (Fin n) (Fin n) ℝ) (b : Fin n → ℝ) (N : ℕ) (hW : IsUnit W.det) :
    volume.real (singleInputReachableRegion A b N) =
      |(W⁻¹).det| * volume.real (singleInputReachableRegion (W * A * W⁻¹) (W *ᵥ b) N) := by
  have hB : singleInputMatrix (W *ᵥ b) = W * singleInputMatrix b := by
    ext i j
    simp [Matrix.mul_apply, Matrix.mulVec, dotProduct]
  have himg : singleInputReachableRegion A b N =
      (fun x ↦ W⁻¹ *ᵥ x) '' singleInputReachableRegion (W * A * W⁻¹) (W *ᵥ b) N := by
    rw [singleInputReachableRegion_def, singleInputReachableRegion_def, hB,
      reachableRegion_conj W A (singleInputMatrix b) N hW, ← Set.image_comp]
    have hcomp : ((fun x ↦ W⁻¹ *ᵥ x) ∘ fun x ↦ W *ᵥ x) = id := by
      ext x : 1
      simp [Function.comp_apply, Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul W hW]
    rw [hcomp, Set.image_id]
  rw [himg, volumeReal_image_mulVec]

/-- Modal input coordinate identity `\label{eq:e220213}`: the `i`-th entry `β_i` of `W *ᵥ b` equals
the inner product `dotProduct (W.row i) b` (`q_i b`) of the `i`-th row of `W` with `b`. -/
theorem mulVec_apply_eq_dotProduct_row {n : ℕ} (W : Matrix (Fin n) (Fin n) ℝ) (b : Fin n → ℝ)
    (i : Fin n) :
    (W *ᵥ b) i = dotProduct (W.row i) b := by rfl

/-- Left-eigenvector row property: when `W * A * W⁻¹ = Matrix.diagonal lam`
with `IsUnit W.det`, each row `q_i = W.row i` of `W` is a left eigenvector of `A` with eigenvalue
`lam i`, i.e., `Aᵀ *ᵥ W.row i = lam i • W.row i`. -/
theorem transpose_mulVec_row_of_conj_diagonal {n : ℕ} {W A : Matrix (Fin n) (Fin n) ℝ}
    {lam : Fin n → ℝ} (hW : IsUnit W.det) (hdiag : W * A * W⁻¹ = Matrix.diagonal lam)
    (i : Fin n) :
    Aᵀ *ᵥ W.row i = lam i • W.row i := by
  have hWA : W * A = Matrix.diagonal lam * W := by
    calc W * A = (W * A * W⁻¹) * W := by
          rw [Matrix.mul_assoc (W * A) W⁻¹ W, Matrix.nonsing_inv_mul W hW, Matrix.mul_one]
      _ = Matrix.diagonal lam * W := by rw [hdiag]
  ext j
  have hij : (W * A) i j = (Matrix.diagonal lam * W) i j := congrArg (fun M ↦ M i j) hWA
  rw [Matrix.diagonal_mul] at hij
  simpa [Matrix.mulVec, dotProduct, Matrix.mul_apply, Matrix.row_apply, mul_comm] using hij

end Papers.arxiv_2210_08480
