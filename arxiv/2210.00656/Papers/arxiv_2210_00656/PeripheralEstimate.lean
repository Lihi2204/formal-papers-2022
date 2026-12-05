module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Boris Pittel, "Perfect partitions of a
   random set of integers", arXiv:2210.00656, https://arxiv.org/abs/2210.00656, DOI:
   https://doi.org/10.1017/jpr.2026.10086. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2210_00656.CharFunBounds
public import Papers.arxiv_2210_00656.PhaseThresholds

import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Data.Nat.Choose.Multinomial
import Mathlib.LinearAlgebra.Matrix.SchurComplement
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-!
# Peripheral Regions, Coordinate Shear Jacobians, and Non-Asymptotic Peripheral Bounds

Proves under standard Lean axioms the peripheral decomposition `D = D₁ ∪ D₂ ⊆ fourierCube ν`, the
pivot-`μ` coordinate shear linear equivalence and Jacobian determinant `M^(ν - 1) * ν^(ν - 2)`, and
the non-asymptotic multinomial and Gaussian-tail integral bounds over `D₁`, `D₂`, and
`fourierCube ν \ D` for the Fourier representation of the expected number of perfect ordered
partitions (`arXiv:2210.00656`).

## Main declarations

* `peripheralSetD1`, `peripheralSetD2`, `peripheralSetD`, `fourierCube_sdiff_peripheralSetD_eq`,
  `peripheralSetD_eq_of_cutoff`: peripheral subsets of `fourierCube ν`, measurability, and
  complement identity with the central localization region.
* `coordShear`, `coordShearInv`, `coordShearEquiv`, `det_coordShear`: the pivot-`μ` shear map
  `(x_μ, (M y_γ(x))_{γ ≠ μ})`, its explicit linear inverse, and determinant `M^(ν - 1) * ν^(ν - 2)`.
* `integral_min_pi_div_pow_le`, `exists_integral_peripheralSetD1_le`,
  `exists_integral_peripheralSetD2_le`, `exists_integral_sdiff_peripheralSetD_le`: one-dimensional
  outer-tail bound, adaptive-pivot multinomial bound on `D₁`, Gaussian-tail bound on `D₂` valid for
  all parities of `n`, and central-box volume/integral bound on `fourierCube ν \ D`.
* `det_coordShear_three_four`, `exists_nonempty_peripheralSetD1_three`: concrete intended-domain
  witnesses for `ν = 3`.

## Source correspondence

`main.tex` (`arXiv:2210.00656`), Section 3 Part (II), lines 564–810
(Lemma `\ref{lem2.55}` definitions, Jacobian determinant, `\eqref{3.502}`, `\eqref{3.503}`,
`\eqref{3.504}`, `\eqref{3.8new}`, `\eqref{3.81new}`, `\eqref{star'}`, `\eqref{new3.72}`).

## Formalization Notes

None.
-/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped Topology ENNReal

namespace Papers.arxiv_2210_00656

/-! ### Peripheral regions `D₁`, `D₂`, `D` and central complement identity -/

/-- The outer peripheral region `D₁` of `fourierCube ν` where fewer than `ν` reduced
part-difference coordinates lie within `charFunCutoff b M / M` of `0`. -/
noncomputable def peripheralSetD1 (ν M : ℕ) (b : ℝ) : Set (Fin ν → ℝ) :=
  {x ∈ fourierCube ν | (nearZeroCoordFinset ν M b x).card < ν}

/-- Unfolding lemma for `peripheralSetD1`. -/
lemma peripheralSetD1_def (ν M : ℕ) (b : ℝ) :
    peripheralSetD1 ν M b = {x ∈ fourierCube ν | (nearZeroCoordFinset ν M b x).card < ν} := rfl

/-- The inner-tail peripheral region `D₂` of `fourierCube ν` where all `ν` reduced coordinates lie
within `charFunCutoff b M / M` of `0` while `∑ a, (M * z_a(x)) ^ 2 ≥ (log n) ^ 2 / n`. -/
noncomputable def peripheralSetD2 (ν n M : ℕ) (b : ℝ) : Set (Fin ν → ℝ) :=
  {x ∈ fourierCube ν | (nearZeroCoordFinset ν M b x).card = ν ∧
    (Real.log (n : ℝ)) ^ 2 / (n : ℝ) ≤
      ∑ a : Fin ν, ((M : ℝ) * reducedCoord (partDiffCoord ν x a)) ^ 2}

/-- Unfolding lemma for `peripheralSetD2`. -/
lemma peripheralSetD2_def (ν n M : ℕ) (b : ℝ) :
    peripheralSetD2 ν n M b = {x ∈ fourierCube ν | (nearZeroCoordFinset ν M b x).card = ν ∧
      (Real.log (n : ℝ)) ^ 2 / (n : ℝ) ≤
        ∑ a : Fin ν, ((M : ℝ) * reducedCoord (partDiffCoord ν x a)) ^ 2} := rfl

/-- The combined peripheral region `D = D₁ ∪ D₂` of `fourierCube ν`. -/
noncomputable def peripheralSetD (ν n M : ℕ) (b : ℝ) : Set (Fin ν → ℝ) :=
  peripheralSetD1 ν M b ∪ peripheralSetD2 ν n M b

/-- Unfolding lemma for `peripheralSetD`. -/
lemma peripheralSetD_def (ν n M : ℕ) (b : ℝ) :
    peripheralSetD ν n M b = peripheralSetD1 ν M b ∪ peripheralSetD2 ν n M b := rfl

private lemma card_nearZeroCoordFinset_le (ν M : ℕ) (b : ℝ) (x : Fin ν → ℝ) :
    (nearZeroCoordFinset ν M b x).card ≤ ν :=
  (Finset.card_le_univ _).trans_eq (Fintype.card_fin ν)

private lemma card_nearZeroCoordFinset_eq_univ_iff (ν M : ℕ) (b : ℝ) (x : Fin ν → ℝ) :
    (nearZeroCoordFinset ν M b x).card = ν ↔ nearZeroCoordFinset ν M b x = Finset.univ := by
  rw [← Finset.card_eq_iff_eq_univ, Fintype.card_fin]

private lemma measurable_reduced_partDiffCoord (ν : ℕ) (a : Fin ν) :
    Measurable (fun x : Fin ν → ℝ ↦ reducedCoord (partDiffCoord ν x a)) :=
  measurable_reducedCoord.comp (continuous_partDiffCoord ν a).measurable

private lemma measurableSet_nearZeroCoordFinset_eq (ν M : ℕ) (b : ℝ) (A : Finset (Fin ν)) :
    MeasurableSet {x : Fin ν → ℝ | nearZeroCoordFinset ν M b x = A} := by
  have hset : {x : Fin ν → ℝ | nearZeroCoordFinset ν M b x = A} =
      (⋂ a ∈ A, {x | |reducedCoord (partDiffCoord ν x a)| ≤ charFunCutoff b M / (M : ℝ)}) ∩
        ⋂ a ∈ Aᶜ, {x | |reducedCoord (partDiffCoord ν x a)| ≤ charFunCutoff b M / (M : ℝ)}ᶜ := by
    ext x; simp only [Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_iInter, Finset.mem_compl,
      Set.mem_compl_iff, Finset.ext_iff, mem_nearZeroCoordFinset_iff]
    exact ⟨fun h ↦ ⟨fun a ha ↦ (h a).mpr ha, fun a ha hx ↦ ha ((h a).mp hx)⟩,
      fun ⟨h1, h2⟩ a ↦ ⟨fun hx ↦ by_contra fun ha ↦ h2 a ha hx, fun ha ↦ h1 a ha⟩⟩
  rw [hset]
  have hm : ∀ a : Fin ν, MeasurableSet
      {x : Fin ν → ℝ | |reducedCoord (partDiffCoord ν x a)| ≤ charFunCutoff b M / (M : ℝ)} :=
    fun a ↦ measurableSet_le
      (continuous_abs.measurable.comp (measurable_reduced_partDiffCoord ν a)) measurable_const
  exact (Finset.measurableSet_biInter A fun a _ ↦ hm a).inter
    (Finset.measurableSet_biInter Aᶜ fun a _ ↦ (hm a).compl)

/-- `peripheralSetD1 ν M b` is a Borel-measurable subset of `Fin ν → ℝ`. -/
theorem measurableSet_peripheralSetD1 (ν M : ℕ) (b : ℝ) :
    MeasurableSet (peripheralSetD1 ν M b) := by
  have heq : peripheralSetD1 ν M b =
      fourierCube ν ∩ {x | nearZeroCoordFinset ν M b x = Finset.univ}ᶜ := by
    ext x; simp only [peripheralSetD1_def, Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_compl_iff,
      ← card_nearZeroCoordFinset_eq_univ_iff]
    have hle := card_nearZeroCoordFinset_le ν M b x
    exact and_congr_right fun _ ↦ by omega
  rw [heq]
  exact (measurableSet_fourierCube ν).inter
    (measurableSet_nearZeroCoordFinset_eq ν M b Finset.univ).compl

/-- `peripheralSetD2 ν n M b` is a Borel-measurable subset of `Fin ν → ℝ`. -/
theorem measurableSet_peripheralSetD2 (ν n M : ℕ) (b : ℝ) :
    MeasurableSet (peripheralSetD2 ν n M b) := by
  have heq : peripheralSetD2 ν n M b =
      (fourierCube ν ∩ {x | nearZeroCoordFinset ν M b x = Finset.univ}) ∩
        {x | (Real.log (n : ℝ)) ^ 2 / (n : ℝ) ≤
          ∑ a : Fin ν, ((M : ℝ) * reducedCoord (partDiffCoord ν x a)) ^ 2} := by
    ext x; simp only [peripheralSetD2_def, Set.mem_ofPred_eq, Set.mem_inter_iff,
      card_nearZeroCoordFinset_eq_univ_iff, and_assoc]
  rw [heq]
  exact ((measurableSet_fourierCube ν).inter
    (measurableSet_nearZeroCoordFinset_eq ν M b Finset.univ)).inter
      (measurableSet_le measurable_const <| Finset.measurable_sum Finset.univ fun a _ ↦
        (measurable_const.mul (measurable_reduced_partDiffCoord ν a)).pow_const 2)

/-- `peripheralSetD ν n M b` is a Borel-measurable subset of `Fin ν → ℝ`. -/
theorem measurableSet_peripheralSetD (ν n M : ℕ) (b : ℝ) :
    MeasurableSet (peripheralSetD ν n M b) :=
  (measurableSet_peripheralSetD1 ν M b).union (measurableSet_peripheralSetD2 ν n M b)

/-- `peripheralSetD1` and `peripheralSetD2` are disjoint. -/
theorem disjoint_peripheralSetD1_peripheralSetD2 (ν n M : ℕ) (b : ℝ) :
    Disjoint (peripheralSetD1 ν M b) (peripheralSetD2 ν n M b) :=
  Set.disjoint_left.mpr fun _ hx1 hx2 ↦ hx1.2.ne hx2.2.1

/-- `peripheralSetD ν n M b` is contained in `fourierCube ν`. -/
theorem peripheralSetD_subset_fourierCube (ν n M : ℕ) (b : ℝ) :
    peripheralSetD ν n M b ⊆ fourierCube ν := by rintro x (hx | hx) <;> exact hx.1

/-- When `1 ≤ M`, `0 ≤ b`, and `(log n) ^ 2 / n ≤ (charFunCutoff b M) ^ 2`, the complement
`fourierCube ν \ peripheralSetD ν n M b` equals `{x ∈ fourierCube ν | ∑ a, (M z_a)² < (log n)²/n}`.
-/
theorem fourierCube_sdiff_peripheralSetD_eq (ν n : ℕ) {M : ℕ} (hM : 1 ≤ M) {b : ℝ} (hb : 0 ≤ b)
    (hcut : (Real.log (n : ℝ)) ^ 2 / (n : ℝ) ≤ (charFunCutoff b M) ^ 2) :
    fourierCube ν \ peripheralSetD ν n M b = {x ∈ fourierCube ν |
      ∑ a : Fin ν, ((M : ℝ) * reducedCoord (partDiffCoord ν x a)) ^ 2 <
        (Real.log (n : ℝ)) ^ 2 / (n : ℝ)} := by
  have hM0 : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr hM
  have hcut_nn : 0 ≤ charFunCutoff b M :=
    mul_nonneg (by positivity) (Real.arcsin_nonneg.mpr (div_nonneg hb hM0.le))
  ext x; simp only [Set.mem_sdiff, peripheralSetD_def, Set.mem_union, peripheralSetD1_def,
    peripheralSetD2_def, Set.mem_ofPred_eq]
  refine ⟨fun ⟨hx, hnot⟩ ↦ ?_, fun ⟨hx, hsum⟩ ↦ ?_⟩
  · push Not at hnot
    exact ⟨hx, hnot.2 hx (le_antisymm (card_nearZeroCoordFinset_le ν M b x) (hnot.1 hx))⟩
  · have hcard : (nearZeroCoordFinset ν M b x).card = ν := by
      rw [card_nearZeroCoordFinset_eq_univ_iff, Finset.eq_univ_iff_forall]
      intro a; rw [mem_nearZeroCoordFinset_iff]
      have hsq := (Finset.single_le_sum
        (fun c _ ↦ sq_nonneg ((M : ℝ) * reducedCoord (partDiffCoord ν x c)))
        (Finset.mem_univ a)).trans (hsum.le.trans hcut)
      have habs : |(M : ℝ) * reducedCoord (partDiffCoord ν x a)| ≤ charFunCutoff b M := by
        simpa [Real.sqrt_sq_eq_abs, Real.sqrt_sq hcut_nn] using Real.sqrt_le_sqrt hsq
      rw [abs_mul, abs_of_pos hM0] at habs; exact (le_div_iff₀' hM0).mpr habs
    exact ⟨hx, fun h ↦ h.elim (fun h1 ↦ h1.2.ne hcard) (fun h2 ↦ not_le_of_gt hsum h2.2.2)⟩

/-- Under `(log n) ^ 2 / n ≤ (charFunCutoff b M) ^ 2` (`1 ≤ M`, `0 ≤ b`), `peripheralSetD ν n M b`
equals `{x ∈ fourierCube ν | (log n) ^ 2 / n ≤ ∑ a, (M * z_a(x)) ^ 2}`. -/
theorem peripheralSetD_eq_of_cutoff (ν n : ℕ) {M : ℕ} (hM : 1 ≤ M) {b : ℝ} (hb : 0 ≤ b)
    (hcut : (Real.log (n : ℝ)) ^ 2 / (n : ℝ) ≤ (charFunCutoff b M) ^ 2) :
    peripheralSetD ν n M b = {x ∈ fourierCube ν |
      (Real.log (n : ℝ)) ^ 2 / (n : ℝ) ≤
        ∑ a : Fin ν, ((M : ℝ) * reducedCoord (partDiffCoord ν x a)) ^ 2} := by
  have hsdiff := fourierCube_sdiff_peripheralSetD_eq ν n hM hb hcut
  have hsub := peripheralSetD_subset_fourierCube ν n M b
  ext x; refine ⟨fun hx ↦ ⟨hsub hx, not_lt.mp fun hlt ↦ ?_⟩, fun ⟨hx, hge⟩ ↦ ?_⟩
  · have hmem : x ∈ fourierCube ν \ peripheralSetD ν n M b := by rw [hsdiff]; exact ⟨hsub hx, hlt⟩
    exact hmem.2 hx
  · by_contra hnot
    have hmem : x ∈ fourierCube ν \ peripheralSetD ν n M b := ⟨hx, hnot⟩
    rw [hsdiff] at hmem; exact not_lt_of_ge hge hmem.2

/-! ### Coordinate shear linear equivalence, determinant, and `k`-cell Jacobian bound -/

/-- The coordinate shear linear map at pivot `μ : Fin ν`, sending `x` to `x μ` at `μ` and to
`(M : ℝ) * partDiffCoord ν x γ` at every `γ ≠ μ`. -/
noncomputable def coordShear (ν M : ℕ) (μ : Fin ν) : (Fin ν → ℝ) →ₗ[ℝ] (Fin ν → ℝ) where
  toFun x γ := if γ = μ then x μ else (M : ℝ) * partDiffCoord ν x γ
  map_add' x y := by
    ext γ; simp only [Pi.add_apply]; split_ifs
    · rfl
    · rw [partDiffCoord_add]; ring
  map_smul' c x := by
    ext γ; simp only [Pi.smul_apply, RingHom.id_apply, smul_eq_mul]; split_ifs
    · rfl
    · rw [partDiffCoord_smul]; ring

/-- Unfolding lemma for `coordShear`. -/
lemma coordShear_def (ν M : ℕ) (μ : Fin ν) (x : Fin ν → ℝ) (γ : Fin ν) :
    coordShear ν M μ x γ = if γ = μ then x μ else (M : ℝ) * partDiffCoord ν x γ := rfl

@[simp]
theorem coordShear_apply_self (ν M : ℕ) (μ : Fin ν) (x : Fin ν → ℝ) :
    coordShear ν M μ x μ = x μ := by simp [coordShear_def]

/-- Evaluation of `coordShear ν M μ` away from the pivot `μ`. -/
theorem coordShear_apply_of_ne (ν M : ℕ) {μ γ : Fin ν} (hγ : γ ≠ μ) (x : Fin ν → ℝ) :
    coordShear ν M μ x γ = (M : ℝ) * partDiffCoord ν x γ := by simp [coordShear_def, hγ]

/-- Explicit linear inverse candidate for `coordShear ν M μ`, sending `y` to `y μ` at `μ` and to
`y μ + (M * ν)⁻¹ * (y γ + ∑ δ ∈ univ.erase μ, y δ)` at `γ ≠ μ`. -/
noncomputable def coordShearInv (ν M : ℕ) (μ : Fin ν) : (Fin ν → ℝ) →ₗ[ℝ] (Fin ν → ℝ) where
  toFun y γ := if γ = μ then y μ
    else y μ + ((M : ℝ) * (ν : ℝ))⁻¹ * (y γ + ∑ δ ∈ Finset.univ.erase μ, y δ)
  map_add' x y := by
    ext γ; simp only [Pi.add_apply]; split_ifs
    · rfl
    · rw [Finset.sum_add_distrib]; ring
  map_smul' c x := by
    ext γ; simp only [Pi.smul_apply, RingHom.id_apply, smul_eq_mul]; split_ifs
    · rfl
    · rw [← Finset.mul_sum]; ring

/-- Unfolding lemma for `coordShearInv`. -/
lemma coordShearInv_def (ν M : ℕ) (μ : Fin ν) (y : Fin ν → ℝ) (γ : Fin ν) :
    coordShearInv ν M μ y γ = if γ = μ then y μ
      else y μ + ((M : ℝ) * (ν : ℝ))⁻¹ * (y γ + ∑ δ ∈ Finset.univ.erase μ, y δ) := rfl

/-- Left inverse identity `coordShearInv ν M μ (coordShear ν M μ x) = x` (`1 ≤ ν`, `1 ≤ M`). -/
theorem coordShearInv_coordShear {ν M : ℕ} (hν : 1 ≤ ν) (hM : 1 ≤ M) (μ : Fin ν)
    (x : Fin ν → ℝ) : coordShearInv ν M μ (coordShear ν M μ x) = x := by
  have hν0 : (ν : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hM0 : (M : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hsum : ∑ δ ∈ Finset.univ.erase μ, coordShear ν M μ x δ = -(M : ℝ) * partDiffCoord ν x μ := by
    have h0 := sum_partDiffCoord ν x
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ μ)] at h0
    rw [Finset.sum_congr rfl fun δ hδ ↦ coordShear_apply_of_ne ν M (Finset.ne_of_mem_erase hδ) x,
      ← Finset.mul_sum, show ∑ δ ∈ Finset.univ.erase μ, partDiffCoord ν x δ =
        -partDiffCoord ν x μ by linarith]; ring
  ext γ; simp only [coordShearInv_def]; split_ifs with hγ
  · subst hγ; simp
  · rw [coordShear_apply_self, coordShear_apply_of_ne ν M hγ, hsum, partDiffCoord_def,
      partDiffCoord_def]; field_simp; ring

/-- Right inverse identity `coordShear ν M μ (coordShearInv ν M μ y) = y` (`1 ≤ ν`, `1 ≤ M`). -/
theorem coordShear_coordShearInv {ν M : ℕ} (hν : 1 ≤ ν) (hM : 1 ≤ M) (μ : Fin ν)
    (y : Fin ν → ℝ) : coordShear ν M μ (coordShearInv ν M μ y) = y := by
  have hν0 : (ν : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hM0 : (M : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  set S : ℝ := ∑ δ ∈ Finset.univ.erase μ, y δ
  have hsum_inv : ∑ δ : Fin ν, coordShearInv ν M μ y δ = (ν : ℝ) * y μ + (M : ℝ)⁻¹ * S := by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ μ)]
    have hself : coordShearInv ν M μ y μ = y μ := by simp [coordShearInv_def]
    have herase : ∑ δ ∈ Finset.univ.erase μ, coordShearInv ν M μ y δ =
        ∑ δ ∈ Finset.univ.erase μ, (y μ + ((M : ℝ) * (ν : ℝ))⁻¹ * (y δ + S)) :=
      Finset.sum_congr rfl fun δ hδ ↦ by simp [coordShearInv_def, Finset.ne_of_mem_erase hδ, S]
    rw [hself, herase, Finset.sum_add_distrib, Finset.sum_const, ← Finset.mul_sum,
      Finset.sum_add_distrib, Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ μ),
      Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, nsmul_eq_mul, Nat.cast_sub hν, Nat.cast_one]
    change y μ + (((ν : ℝ) - 1) * y μ + ((M : ℝ) * (ν : ℝ))⁻¹ * (S + ((ν : ℝ) - 1) * S)) = _
    field_simp; ring
  ext γ; simp only [coordShear_def]; split_ifs with hγ
  · subst hγ; simp [coordShearInv_def]
  · rw [partDiffCoord_def, hsum_inv]; simp only [coordShearInv_def, hγ, ite_false, S]
    field_simp; ring

/-- The linear equivalence packaged from `coordShear` and `coordShearInv` (`1 ≤ ν`, `1 ≤ M`). -/
noncomputable def coordShearEquiv {ν M : ℕ} (hν : 1 ≤ ν) (hM : 1 ≤ M) (μ : Fin ν) :
    (Fin ν → ℝ) ≃ₗ[ℝ] (Fin ν → ℝ) :=
  LinearEquiv.ofLinearMap (coordShear ν M μ) (coordShearInv ν M μ)
    (LinearMap.ext (coordShear_coordShearInv hν hM μ))
    (LinearMap.ext (coordShearInv_coordShear hν hM μ))

/-- For `2 ≤ ν`, `LinearMap.det (coordShear ν M μ) = (M : ℝ) ^ (ν - 1) * (ν : ℝ) ^ (ν - 2)`. -/
theorem det_coordShear {ν : ℕ} (hν : 2 ≤ ν) (M : ℕ) (μ : Fin ν) :
    LinearMap.det (coordShear ν M μ) = (M : ℝ) ^ (ν - 1) * (ν : ℝ) ^ (ν - 2) := by
  have hν0 : (ν : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  let d : Fin ν → ℝ := fun i ↦ if i = μ then 1 else (M : ℝ) * (ν : ℝ)
  let u : Fin ν → ℝ := fun i ↦ if i = μ then 0 else -(ν : ℝ)⁻¹
  let v : Fin ν → ℝ := fun _ ↦ 1
  have hmat : LinearMap.toMatrix' (coordShear ν M μ) =
      Matrix.diagonal d * (1 + Matrix.replicateCol Unit u * Matrix.replicateRow Unit v) := by
    ext i j; change coordShear ν M μ (Pi.single j 1) i = _
    simp only [coordShear_def, partDiffCoord_def,
      Matrix.diagonal_mul, Matrix.add_apply, Matrix.one_apply, ← Matrix.vecMulVec_eq (ι := Unit),
      Matrix.vecMulVec_apply, d, u, v]
    by_cases hi : i = μ
    · subst hi
      by_cases hj : i = j
      · subst hj; simp
      · simp [hj]
    · by_cases hj : i = j
      · subst hj; simp [hi]; field_simp; ring
      · simp [hi, hj]; field_simp
  rw [← LinearMap.det_toMatrix', hmat, Matrix.det_mul, Matrix.det_diagonal,
    Matrix.det_one_add_replicateCol_mul_replicateRow]
  have hd : ∏ i : Fin ν, d i = ((M : ℝ) * (ν : ℝ)) ^ (ν - 1) := by
    rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ μ),
      Finset.prod_congr rfl fun i hi ↦
        ite_eq_right_iff.mpr fun h ↦ absurd h (Finset.ne_of_mem_erase hi)]
    simp [d, Finset.card_erase_of_mem (Finset.mem_univ μ)]
  have hdot : 1 + v ⬝ᵥ u = (ν : ℝ)⁻¹ := by
    simp only [dotProduct, v, u, one_mul]
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ μ),
      Finset.sum_congr rfl fun i hi ↦
        ite_eq_right_iff.mpr fun h ↦ absurd h (Finset.ne_of_mem_erase hi)]
    simp only [ite_true, zero_add, Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ μ),
      Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_sub (by omega : 1 ≤ ν),
      Nat.cast_one]
    field_simp; ring
  rw [hd, hdot, mul_pow, show ν - 1 = (ν - 2) + 1 by omega, pow_succ (ν : ℝ)]; field_simp

private def kCell (ν : ℕ) (k : Fin ν → ℤ) : Set (Fin ν → ℝ) :=
  {x ∈ fourierCube ν | ∀ a : Fin ν, nearestEvenPiMultiple (partDiffCoord ν x a) = k a}

private lemma measurableSet_kCell (ν : ℕ) (k : Fin ν → ℤ) : MeasurableSet (kCell ν k) := by
  have heq : kCell ν k = fourierCube ν ∩
      ⋂ a : Fin ν, (fun x : Fin ν → ℝ ↦ nearestEvenPiMultiple (partDiffCoord ν x a)) ⁻¹' {k a} := by
    ext x; simp [kCell]
  rw [heq]; exact (measurableSet_fourierCube ν).inter (MeasurableSet.iInter fun a ↦
    (measurable_nearestEvenPiMultiple.comp (continuous_partDiffCoord ν a).measurable)
      (measurableSet_singleton (k a)))

private def evenTupleFinset (ν : ℕ) : Finset (Fin ν → ℤ) :=
  Fintype.piFinset fun _ : Fin ν ↦ (Finset.Icc (-((ν : ℤ) - 1)) ((ν : ℤ) - 1)).image (2 * ·)

private lemma card_evenTupleFinset {ν : ℕ} (hν : 1 ≤ ν) :
    (evenTupleFinset ν).card = (2 * ν - 1) ^ ν := by
  rw [evenTupleFinset, Fintype.card_piFinset, Finset.prod_const, Finset.card_univ,
    Fintype.card_fin, Finset.card_image_of_injective _ (fun _ _ h ↦ by omega), Int.card_Icc]
  congr 1; omega

private lemma mem_evenTupleFinset_of_mem_fourierCube {ν : ℕ} (hν : 1 ≤ ν) {x : Fin ν → ℝ}
    (hx : x ∈ fourierCube ν) :
    (fun a : Fin ν ↦ nearestEvenPiMultiple (partDiffCoord ν x a)) ∈ evenTupleFinset ν := by
  rw [evenTupleFinset, Fintype.mem_piFinset]; intro a; rw [Finset.mem_image]
  refine ⟨⌊(partDiffCoord ν x a + Real.pi) / (2 * Real.pi)⌋, ?_, (nearestEvenPiMultiple_def _).symm⟩
  have habs := abs_le.mp (abs_nearestEvenPiMultiple_partDiffCoord_le hν hx a)
  rw [nearestEvenPiMultiple_def] at habs; exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩

private lemma setIntegral_le_sum_of_subset_biUnion {α ι : Type*} [MeasurableSpace α]
    {μ : Measure α} {S : Set α} (hS : MeasurableSet S) (t : Finset ι) (s : ι → Set α)
    (hs : ∀ i ∈ t, MeasurableSet (s i)) (hsub : S ⊆ ⋃ i ∈ t, s i) {f : α → ℝ}
    (hfS : IntegrableOn f S μ) (hfs : ∀ i ∈ t, IntegrableOn f (s i) μ) (hf_nn : ∀ x, 0 ≤ f x) :
    ∫ x in S, f x ∂μ ≤ ∑ i ∈ t, ∫ x in s i, f x ∂μ := by
  rw [← integral_indicator hS,
    Finset.sum_congr rfl fun i hi ↦ (integral_indicator (hs i hi)).symm,
    ← integral_finsetSum t fun i hi ↦ (hfs i hi).integrable_indicator (hs i hi)]
  refine integral_mono (hfS.integrable_indicator hS)
    (integrable_finsetSum t fun i hi ↦ (hfs i hi).integrable_indicator (hs i hi)) fun x ↦ ?_
  by_cases hx : x ∈ S
  · obtain ⟨i, hi, hxi⟩ := Set.mem_iUnion₂.mp (hsub hx)
    rw [Set.indicator_of_mem hx]
    exact (Set.indicator_of_mem hxi f).symm.trans_le
      (Finset.single_le_sum (fun _ _ ↦ Set.indicator_nonneg (fun _ _ ↦ hf_nn _) _) hi)
  · rw [Set.indicator_of_notMem hx]
    exact Finset.sum_nonneg fun _ _ ↦ Set.indicator_nonneg (fun _ _ ↦ hf_nn _) _

private noncomputable def affineShear (ν M : ℕ) (μ : Fin ν) (k : Fin ν → ℤ) (x : Fin ν → ℝ) :
    Fin ν → ℝ :=
  coordShear ν M μ x - fun γ : Fin ν ↦ if γ = μ then 0 else (M : ℝ) * (k γ : ℝ) * Real.pi

private lemma affineShear_eq_on_kCell {ν M : ℕ} (μ : Fin ν) {k : Fin ν → ℤ} {x : Fin ν → ℝ}
    (hx : x ∈ kCell ν k) (γ : Fin ν) :
    affineShear ν M μ k x γ =
      if γ = μ then x μ else (M : ℝ) * reducedCoord (partDiffCoord ν x γ) := by
  simp only [affineShear, Pi.sub_apply, coordShear_def]; split_ifs with hγ
  · ring
  · rw [reducedCoord_def, hx.2 γ]; ring

private lemma integrable_and_integral_affineShear_prod {ν M : ℕ} (hν : 2 ≤ ν) (hM : 1 ≤ M)
    (μ : Fin ν) (k : Fin ν → ℤ) {h : Fin ν → ℝ → ℝ}
    (hh_int : ∀ γ : Fin ν, Integrable (h γ) volume) :
    Integrable (fun x : Fin ν → ℝ ↦ ∏ γ : Fin ν, h γ (affineShear ν M μ k x γ)) volume ∧
      (∫ x : Fin ν → ℝ, ∏ γ : Fin ν, h γ (affineShear ν M μ k x γ)) =
        ((M : ℝ) ^ (ν - 1) * (ν : ℝ) ^ (ν - 2))⁻¹ * ∏ γ : Fin ν, ∫ t : ℝ, h γ t := by
  set shift : Fin ν → ℝ := fun γ ↦ if γ = μ then 0 else (M : ℝ) * (k γ : ℝ) * Real.pi
  let H : (Fin ν → ℝ) → ℝ := fun y ↦ ∏ γ : Fin ν, h γ (y γ)
  let H' : (Fin ν → ℝ) → ℝ := fun z ↦ H (z - shift)
  have hH'_int : Integrable H' volume := (Integrable.fintype_prod hh_int).comp_sub_right shift
  have hdet_pos : 0 < LinearMap.det (coordShear ν M μ) := by
    rw [det_coordShear hν M μ]
    exact mul_pos (pow_pos (Nat.cast_pos.mpr hM) _) (pow_pos (Nat.cast_pos.mpr (by omega)) _)
  have hmap := Real.map_linearMap_volume_pi_eq_smul_volume_pi hdet_pos.ne'
  have hmeas_shear : Measurable (coordShear ν M μ) :=
    (LinearMap.continuous_on_pi (coordShear ν M μ)).measurable
  have haesm : AEStronglyMeasurable H' (Measure.map (coordShear ν M μ) volume) := by
    rw [hmap]; exact (hH'_int.smul_measure ENNReal.ofReal_ne_top).aestronglyMeasurable
  refine ⟨(integrable_map_measure haesm hmeas_shear.aemeasurable).mp
    (by rw [hmap]; exact hH'_int.smul_measure ENNReal.ofReal_ne_top), ?_⟩
  change ∫ x : Fin ν → ℝ, H' (coordShear ν M μ x) = _
  rw [← integral_map hmeas_shear.aemeasurable haesm, hmap, integral_smul_measure,
    ENNReal.toReal_ofReal (abs_nonneg _), smul_eq_mul, abs_of_pos (inv_pos.mpr hdet_pos),
    det_coordShear hν M μ, show (∫ z : Fin ν → ℝ, H' z) = ∫ y : Fin ν → ℝ, H y from
      integral_sub_right_eq_self H shift]
  congr 1; exact integral_fintype_prod_volume_eq_prod h

private lemma setIntegral_kCell_le_sum_prod {ι : Type*} {ν M : ℕ} (hν : 2 ≤ ν) (hM : 1 ≤ M)
    (k : Fin ν → ℤ) {S : Set (Fin ν → ℝ)} (hS_meas : MeasurableSet S) (hS_sub : S ⊆ kCell ν k)
    {F : (Fin ν → ℝ) → ℝ} (hF_int : IntegrableOn F S volume)
    {t : Finset ι} {μ : ι → Fin ν} {c : ι → ℝ} (hc : ∀ i ∈ t, 0 ≤ c i)
    {h : ι → Fin ν → ℝ → ℝ} (hh_int : ∀ i ∈ t, ∀ γ : Fin ν, Integrable (h i γ) volume)
    (hh_nn : ∀ i ∈ t, ∀ (γ : Fin ν) (u : ℝ), 0 ≤ h i γ u)
    (hle : ∀ x ∈ S, F x ≤ ∑ i ∈ t, c i * ∏ γ : Fin ν,
      h i γ (if γ = μ i then x (μ i) else (M : ℝ) * reducedCoord (partDiffCoord ν x γ))) :
    ∫ x in S, F x ≤ ((M : ℝ) ^ (ν - 1) * (ν : ℝ) ^ (ν - 2))⁻¹ *
      ∑ i ∈ t, c i * ∏ γ : Fin ν, ∫ u : ℝ, h i γ u := by
  let G : ι → (Fin ν → ℝ) → ℝ := fun i x ↦
    c i * ∏ γ : Fin ν, h i γ (affineShear ν M (μ i) k x γ)
  have hG_int : ∀ i ∈ t, Integrable (G i) volume := fun i hi ↦
    (integrable_and_integral_affineShear_prod hν hM (μ i) k (hh_int i hi)).1.const_mul (c i)
  have hsum_int : Integrable (fun x : Fin ν → ℝ ↦ ∑ i ∈ t, G i x) volume :=
    integrable_finsetSum t hG_int
  calc
    ∫ x in S, F x ≤ ∫ x in S, ∑ i ∈ t, G i x :=
      setIntegral_mono_on hF_int hsum_int.integrableOn hS_meas fun x hx ↦
        (hle x hx).trans_eq (Finset.sum_congr rfl fun i _ ↦ congrArg (c i * ·)
          (Finset.prod_congr rfl fun γ _ ↦ by rw [affineShear_eq_on_kCell (μ i) (hS_sub hx) γ]))
    _ ≤ ∫ x : Fin ν → ℝ, ∑ i ∈ t, G i x :=
      setIntegral_le_integral hsum_int (Eventually.of_forall fun _ ↦ Finset.sum_nonneg fun i hi ↦
        mul_nonneg (hc i hi) (Finset.prod_nonneg fun γ _ ↦ hh_nn i hi γ _))
    _ = ((M : ℝ) ^ (ν - 1) * (ν : ℝ) ^ (ν - 2))⁻¹ *
          ∑ i ∈ t, c i * ∏ γ : Fin ν, ∫ u : ℝ, h i γ u := by
      rw [integral_finsetSum t hG_int, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i hi ↦ ?_
      simp only [G, integral_const_mul,
        (integrable_and_integral_affineShear_prod hν hM (μ i) k (hh_int i hi)).2]; ring

/-! ### Non-asymptotic bounds on `D₁` and `D₂` -/

/-- One-dimensional outer-tail bound: for `1 < b`, `0 < b₀`, `M : ℕ`, and `1 ≤ r`,
`∫ ξ in Icc b₀ (π M), min (π / ξ) b⁻¹ ^ (2 * r) ≤ 4 * π / b ^ (2 * r - 1)`. -/
theorem integral_min_pi_div_pow_le {b b₀ : ℝ} (hb : 1 < b) (hb₀ : 0 < b₀) (M : ℕ) {r : ℕ}
    (hr : 1 ≤ r) :
    ∫ ξ in Set.Icc b₀ (Real.pi * (M : ℝ)), min (Real.pi / ξ) b⁻¹ ^ (2 * r) ≤
      4 * Real.pi / b ^ (2 * r - 1) := by
  have hb_pos : 0 < b := by linarith
  have hpib_pos : 0 < Real.pi * b := mul_pos Real.pi_pos hb_pos
  have hpi_div : Real.pi / (Real.pi * b) = b⁻¹ := by
    have := Real.pi_ne_zero; field_simp
  set R : ℝ := max (Real.pi * b) (Real.pi * (M : ℝ))
  have hpib_le_R : Real.pi * b ≤ R := le_max_left _ _
  let g : ℝ → ℝ := fun ξ ↦ (Real.pi / max ξ (Real.pi * b)) ^ (2 * r)
  have hg_cont : Continuous g :=
    (continuous_const.div (continuous_id.max continuous_const) fun _ ↦
      (lt_of_lt_of_le hpib_pos (le_max_right _ _)).ne').pow (2 * r)
  have hstep1 : ∫ ξ in Set.Icc b₀ (Real.pi * (M : ℝ)), min (Real.pi / ξ) b⁻¹ ^ (2 * r) ≤
      ∫ ξ in Set.Icc 0 R, g ξ := by
    have heq_on : Set.EqOn (fun ξ ↦ min (Real.pi / ξ) b⁻¹ ^ (2 * r)) g
        (Set.Icc b₀ (Real.pi * (M : ℝ))) := fun ξ hξ ↦ by
      have hξ_pos : 0 < ξ := lt_of_lt_of_le hb₀ hξ.1
      simp only [g]; rcases le_or_gt ξ (Real.pi * b) with hle | hgt
      · rw [min_eq_right
            (by rw [inv_eq_one_div, div_le_div_iff₀ hb_pos hξ_pos, one_mul]; exact hle),
          max_eq_right hle, hpi_div]
      · rw [min_eq_left
            (by rw [inv_eq_one_div, div_le_div_iff₀ hξ_pos hb_pos, one_mul]; exact hgt.le),
          max_eq_left hgt.le]
    rw [setIntegral_congr_fun measurableSet_Icc heq_on]
    exact setIntegral_mono_set hg_cont.continuousOn.integrableOn_Icc
      (Eventually.of_forall fun _ ↦ pow_nonneg (div_nonneg Real.pi_pos.le
        (hpib_pos.le.trans (le_max_right _ _))) _)
      (LE.le.eventuallySubset fun _ hξ ↦ ⟨hb₀.le.trans hξ.1, hξ.2.trans (le_max_right _ _)⟩)
  have hsplit_R : ∫ ξ in Set.Icc 0 R, g ξ =
      (∫ ξ in (0 : ℝ)..(Real.pi * b), g ξ) + ∫ ξ in (Real.pi * b)..R, g ξ := by
    rw [MeasureTheory.integral_Icc_eq_integral_Ioc,
      ← intervalIntegral.integral_of_le (hpib_pos.le.trans hpib_le_R),
      ← intervalIntegral.integral_add_adjacent_intervals
        (hg_cont.intervalIntegrable 0 (Real.pi * b)) (hg_cont.intervalIntegrable (Real.pi * b) R)]
  set m : ℕ := 2 * r - 1
  have h2r : 2 * r = m + 1 := by omega
  change ∫ ξ in Set.Icc b₀ (Real.pi * (M : ℝ)), min (Real.pi / ξ) b⁻¹ ^ (2 * r) ≤
    4 * Real.pi / b ^ m
  have hint1 : ∫ ξ in (0 : ℝ)..(Real.pi * b), g ξ = Real.pi / b ^ m := by
    have hcongr : ∀ᵐ ξ : ℝ, ξ ∈ Set.uIoc 0 (Real.pi * b) → g ξ = (b ^ (2 * r))⁻¹ :=
      ae_of_all _ fun ξ hξ ↦ by
        rw [Set.uIoc_of_le hpib_pos.le] at hξ; simp only [g, max_eq_right hξ.2]
        rw [hpi_div, inv_pow]
    rw [intervalIntegral.integral_congr_ae hcongr, intervalIntegral.integral_const, sub_zero,
      smul_eq_mul, h2r, pow_succ, mul_inv,
      show Real.pi * b * ((b ^ m)⁻¹ * b⁻¹) = Real.pi * (b * b⁻¹) / b ^ m by ring,
      mul_inv_cancel₀ hb_pos.ne', mul_one]
  let Fprim : ℝ → ℝ := fun ξ ↦ -(Real.pi ^ (2 * r) / (m : ℝ)) * (ξ ^ m)⁻¹
  have hint2 : ∫ ξ in (Real.pi * b)..R, g ξ ≤ Real.pi / b ^ m := by
    have hcongr2 : ∀ᵐ ξ : ℝ, ξ ∈ Set.uIoc (Real.pi * b) R → g ξ = (Real.pi / ξ) ^ (2 * r) :=
      ae_of_all _ fun ξ hξ ↦ by
        rw [Set.uIoc_of_le hpib_le_R] at hξ; simp only [g, max_eq_left hξ.1.le]
    rw [intervalIntegral.integral_congr_ae hcongr2]
    have hderiv : ∀ ξ ∈ Set.uIcc (Real.pi * b) R,
        HasDerivAt Fprim ((Real.pi / ξ) ^ (2 * r)) ξ := fun ξ hξ ↦ by
      rw [Set.uIcc_of_le hpib_le_R] at hξ
      have hξ_pos : 0 < ξ := lt_of_lt_of_le hpib_pos hξ.1
      refine (((hasDerivAt_pow m ξ).inv (pow_pos hξ_pos m).ne').const_mul
        (-(Real.pi ^ (2 * r) / (m : ℝ)))).congr_deriv ?_
      have hm0 : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      have hpow_id : ξ ^ (m - 1) * ξ ^ (2 * r) = (ξ ^ m) ^ 2 := by
        rw [← pow_add, ← pow_mul, show m - 1 + 2 * r = m * 2 by omega]
      rw [div_pow]; field_simp; exact hpow_id
    have hint_cont : ContinuousOn (fun ξ : ℝ ↦ (Real.pi / ξ) ^ (2 * r))
        (Set.uIcc (Real.pi * b) R) := by
      rw [Set.uIcc_of_le hpib_le_R]
      have hc : ContinuousOn (fun ξ : ℝ ↦ Real.pi / ξ) (Set.Icc (Real.pi * b) R) :=
        continuousOn_const.div continuousOn_id fun ξ hξ ↦ (lt_of_lt_of_le hpib_pos hξ.1).ne'
      exact hc.pow (2 * r)
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint_cont.intervalIntegrable]
    have hR_pos : 0 < R := lt_of_lt_of_le hpib_pos hpib_le_R
    have hFR_nonpos : Fprim R ≤ 0 := by
      simp only [Fprim]; linarith [show 0 ≤ (Real.pi ^ (2 * r) / (m : ℝ)) * (R ^ m)⁻¹ by positivity]
    have hFpib : -Fprim (Real.pi * b) = (Real.pi / (m : ℝ)) / b ^ m := by
      simp only [Fprim, neg_mul, neg_neg, mul_pow, mul_inv]
      rw [show Real.pi ^ (2 * r) = Real.pi ^ m * Real.pi by rw [h2r, pow_succ]]
      have hpi_ne : Real.pi ^ m ≠ 0 := (pow_pos Real.pi_pos m).ne'
      have hm0 : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      field_simp
    have hdiv_le : (Real.pi / (m : ℝ)) / b ^ m ≤ Real.pi / b ^ m :=
      div_le_div_of_nonneg_right (div_le_self Real.pi_pos.le (Nat.one_le_cast.mpr (by omega)))
        (by positivity)
    linarith
  rw [mul_div_assoc]; linarith [show 0 ≤ Real.pi / b ^ m by positivity]

private noncomputable def cubeCoordInd (c : ℝ) : ℝ → ℝ :=
  (Set.Icc (-Real.pi) Real.pi).indicator fun _ ↦ c

private lemma integrable_cubeCoordInd (c : ℝ) : Integrable (cubeCoordInd c) volume :=
  (integrableOn_const (hs := measure_Icc_lt_top.ne)).integrable_indicator measurableSet_Icc

private lemma integral_cubeCoordInd (c : ℝ) : ∫ t : ℝ, cubeCoordInd c t = 2 * Real.pi * c := by
  rw [cubeCoordInd, integral_indicator measurableSet_Icc, setIntegral_const, smul_eq_mul,
    Real.volume_real_Icc, max_eq_left (by linarith [Real.pi_pos])]; ring

private noncomputable def innerCutoffInd (b₀ : ℝ) : ℝ → ℝ :=
  (Set.Icc (-b₀) b₀).indicator fun _ ↦ 1

private lemma integrable_innerCutoffInd (b₀ : ℝ) : Integrable (innerCutoffInd b₀) volume :=
  (integrableOn_const (hs := measure_Icc_lt_top.ne)).integrable_indicator measurableSet_Icc

private lemma integral_innerCutoffInd_le {b₀ b : ℝ} (hb₀ : b₀ ≤ Real.pi * b) (hb : 1 < b) :
    ∫ t : ℝ, innerCutoffInd b₀ t ≤ 8 * Real.pi * b := by
  rw [innerCutoffInd, integral_indicator measurableSet_Icc, setIntegral_const, smul_eq_mul,
    mul_one, Real.volume_real_Icc]
  rcases le_or_gt (-b₀) b₀ with h | h
  · rw [max_eq_left (sub_nonneg.mpr h)]; nlinarith [Real.pi_pos]
  · rw [max_eq_right (sub_nonpos.mpr h.le)]; positivity

private noncomputable def outerTailPos (b₀ : ℝ) (M : ℕ) (b : ℝ) (r : ℕ) : ℝ → ℝ :=
  (Set.Icc b₀ (Real.pi * (M : ℝ))).indicator fun ξ ↦ min (Real.pi / ξ) b⁻¹ ^ (2 * r)

private lemma integrable_outerTailPos {b₀ b : ℝ} (hb₀ : 0 < b₀) (M : ℕ) (r : ℕ) :
    Integrable (outerTailPos b₀ M b r) volume := by
  rw [outerTailPos, integrable_indicator_iff measurableSet_Icc]
  have hc : ContinuousOn (fun ξ : ℝ ↦ Real.pi / ξ) (Set.Icc b₀ (Real.pi * (M : ℝ))) :=
    continuousOn_const.div continuousOn_id fun _ hξ ↦ (lt_of_lt_of_le hb₀ hξ.1).ne'
  exact ((hc.inf continuousOn_const).pow (2 * r)).integrableOn_Icc

private noncomputable def outerTailInd (b₀ : ℝ) (M : ℕ) (b : ℝ) (r : ℕ) (t : ℝ) : ℝ :=
  outerTailPos b₀ M b r t + outerTailPos b₀ M b r (-t)

private lemma integrable_outerTailInd {b₀ b : ℝ} (hb₀ : 0 < b₀) (M : ℕ) (r : ℕ) :
    Integrable (outerTailInd b₀ M b r) volume :=
  (integrable_outerTailPos hb₀ M r).add (integrable_outerTailPos hb₀ M r).comp_neg

private lemma le_outerTailInd {b₀ b : ℝ} (M : ℕ) (r : ℕ) {t : ℝ}
    (hlo : b₀ ≤ |t|) (hhi : |t| ≤ Real.pi * (M : ℝ)) :
    min (Real.pi / |t|) b⁻¹ ^ (2 * r) ≤ outerTailInd b₀ M b r t := by
  have hnn : ∀ u : ℝ, 0 ≤ outerTailPos b₀ M b r u :=
    fun u ↦ Set.indicator_nonneg (fun _ _ ↦ Even.pow_nonneg ⟨r, by ring⟩ _) u
  simp only [outerTailInd]; rcases le_or_gt 0 t with ht | ht
  · rw [abs_of_nonneg ht] at hlo hhi ⊢
    have hmem : outerTailPos b₀ M b r t = min (Real.pi / t) b⁻¹ ^ (2 * r) :=
      Set.indicator_of_mem (Set.mem_Icc.mpr ⟨hlo, hhi⟩) _
    linarith [hnn (-t)]
  · rw [abs_of_neg ht] at hlo hhi ⊢
    have hmem : outerTailPos b₀ M b r (-t) = min (Real.pi / (-t)) b⁻¹ ^ (2 * r) :=
      Set.indicator_of_mem (Set.mem_Icc.mpr ⟨hlo, hhi⟩) _
    linarith [hnn t]

private lemma integral_outerTailInd_le {b₀ b : ℝ} (hb₀ : 0 < b₀) (hb : 1 < b) {M : ℕ}
    (hM : 1 ≤ M) (r : ℕ) :
    ∫ t : ℝ, outerTailInd b₀ M b r t ≤
      8 * Real.pi * b * (if r = 0 then (M : ℝ) else 1) * ((b ^ 2)⁻¹) ^ r := by
  have hp := integrable_outerTailPos (b := b) hb₀ M r
  change (∫ t : ℝ, outerTailPos b₀ M b r t + outerTailPos b₀ M b r (-t)) ≤ _
  rw [integral_add hp hp.comp_neg, integral_neg_eq_self, ← two_mul, outerTailPos,
    integral_indicator measurableSet_Icc]
  rcases Nat.eq_zero_or_pos r with rfl | hr_pos
  · simp only [mul_zero, pow_zero, ite_true, mul_one, setIntegral_const, smul_eq_mul,
      Real.volume_real_Icc]
    have hM_pos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr hM
    rcases le_or_gt b₀ (Real.pi * (M : ℝ)) with h | h
    · rw [max_eq_left (sub_nonneg.mpr h)]; nlinarith [Real.pi_pos]
    · rw [max_eq_right (sub_nonpos.mpr h.le), mul_zero]; positivity
  · simp only [hr_pos.ne', ite_false, mul_one]
    have hb_pos : 0 < b := by linarith
    set m : ℕ := 2 * r - 1
    have h2r : 2 * r = m + 1 := by omega
    have hrew : 2 * (4 * Real.pi / b ^ m) = 8 * Real.pi * b * ((b ^ 2)⁻¹) ^ r := by
      rw [inv_pow, ← pow_mul, h2r, pow_succ]
      have hb_pow_ne : b ^ m ≠ 0 := (pow_pos hb_pos _).ne'
      field_simp; ring
    linarith [integral_min_pi_div_pow_le hb hb₀ M hr_pos]

private lemma norm_integral_perfectCharKernel_pow_le_mul_sq_pow (ν M n : ℕ) (x : Fin ν → ℝ) :
    ‖∫ η : ℤ, perfectCharKernel ν x η ∂uniformIccMeasure M‖ ^ n ≤
      (if n % 2 = 0 then 1 else (ν : ℝ)) *
        (‖∫ η : ℤ, perfectCharKernel ν x η ∂uniformIccMeasure M‖ ^ 2) ^ (n / 2) := by
  set u := ‖∫ η : ℤ, perfectCharKernel ν x η ∂uniformIccMeasure M‖
  have hu_le : u ≤ (ν : ℝ) := (norm_integral_perfectCharKernel_le_sum_reducedCoord ν M x).trans
    ((Finset.sum_le_sum fun _ _ ↦ norm_uniformIccCharFun_le_one M _).trans_eq (by simp))
  rcases Nat.mod_two_eq_zero_or_one n with hm0 | hm1
  · simp only [hm0, ↓reduceIte, one_mul, ← pow_mul, show 2 * (n / 2) = n by omega, le_rfl]
  · simp only [hm1, show ¬(1 = 0) by decide, ↓reduceIte, ← pow_mul]
    conv_lhs => rw [show n = 2 * (n / 2) + 1 by omega, pow_succ, mul_comm]
    exact mul_le_mul_of_nonneg_right hu_le (pow_nonneg (norm_nonneg _) _)

private lemma setIntegral_cellD1_le {ν M n : ℕ} (hν : 3 ≤ ν) (hM : 1 ≤ M) (hn : 2 ≤ n)
    {b : ℝ} (hb : 1 < b) (hbM : b ≤ (M : ℝ)) {A : Finset (Fin ν)} (hA_lt : A.card < ν)
    (k : Fin ν → ℤ) :
    ∫ x in {x ∈ kCell ν k | nearZeroCoordFinset ν M b x = A},
        ‖∫ η, perfectCharKernel ν x η ∂uniformIccMeasure M‖ ^ n ≤
      (ν : ℝ) * (ν : ℝ) ^ (n / 2) * ((M : ℝ) ^ (ν - 1) * (ν : ℝ) ^ (ν - 2))⁻¹ *
        (8 * Real.pi * b) ^ ν * (M : ℝ) ^ (ν - max A.card 1 - 1) *
          ((A.card : ℝ) + (ν : ℝ) * (b ^ 2)⁻¹) ^ (n / 2) := by
  have hb_pos : 0 < b := by linarith
  have hM_pos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr hM
  set b₀ : ℝ := charFunCutoff b M
  have hb₀_pos : 0 < b₀ := lt_of_lt_of_le (by positivity) (two_mul_le_charFunCutoff hb_pos hbM)
  have hb₀_le : b₀ ≤ Real.pi * b := charFunCutoff_le_pi_mul hb_pos hbM
  set m : ℕ := n / 2; have hm1 : 1 ≤ m := by omega
  set B : ℝ := 8 * Real.pi * b
  let cell : Set (Fin ν → ℝ) := {x ∈ kCell ν k | nearZeroCoordFinset ν M b x = A}
  have hcell_meas : MeasurableSet cell :=
    (measurableSet_kCell ν k).inter (measurableSet_nearZeroCoordFinset_eq ν M b A)
  have hAc_ne : Aᶜ.Nonempty := by
    rw [← Finset.card_pos, Finset.card_compl, Fintype.card_fin]; omega
  let S_opt : Finset (Option (Fin ν)) := insert none (Aᶜ.map ⟨some, Option.some_injective _⟩)
  let Zof : (Option (Fin ν) → ℕ) → Finset (Fin ν) := fun r ↦ Aᶜ.filter fun β ↦ r (some β) = 0
  let μof : (Option (Fin ν) → ℕ) → Fin ν :=
    fun r ↦ if hZ : (Zof r).Nonempty then (Zof r).min' hZ else Aᶜ.min' hAc_ne
  have hμ_Ac : ∀ r, μof r ∈ Aᶜ := fun r ↦ by
    simp only [μof]; split_ifs with hZ
    · exact (Finset.mem_filter.mp (Finset.min'_mem _ hZ)).1
    · exact Finset.min'_mem _ hAc_ne
  let hfn : (Option (Fin ν) → ℕ) → Fin ν → ℝ → ℝ := fun r γ ↦
    if γ = μof r then cubeCoordInd (((b ^ 2)⁻¹) ^ (r (some (μof r))))
    else if γ ∈ A then innerCutoffInd b₀ else outerTailInd b₀ M b (r (some γ))
  have hfn_nn : ∀ r γ, 0 ≤ hfn r γ := fun r γ u ↦ by
    simp only [hfn]; split_ifs
    · exact Set.indicator_nonneg (fun _ _ ↦ by positivity) u
    · exact Set.indicator_nonneg (fun _ _ ↦ zero_le_one) u
    · exact add_nonneg (Set.indicator_nonneg (fun _ _ ↦ Even.pow_nonneg ⟨_, by ring⟩ _) u)
        (Set.indicator_nonneg (fun _ _ ↦ Even.pow_nonneg ⟨_, by ring⟩ _) (-u))
  let coeff : (Option (Fin ν) → ℕ) → ℝ := fun r ↦
    (ν : ℝ) * (ν : ℝ) ^ m * (Nat.multinomial S_opt r : ℝ) * (A.card : ℝ) ^ (r none)
  have hpt : ∀ x ∈ cell, ‖∫ η, perfectCharKernel ν x η ∂uniformIccMeasure M‖ ^ n ≤
      ∑ r ∈ Finset.piAntidiag S_opt m, coeff r * ∏ γ : Fin ν,
        hfn r γ
          (if γ = μof r then x (μof r) else (M : ℝ) * reducedCoord (partDiffCoord ν x γ)) := by
    intro x hx
    have hpar := norm_integral_perfectCharKernel_pow_le_mul_sq_pow ν M n x
    have hpar_le : (if n % 2 = 0 then (1 : ℝ) else (ν : ℝ)) ≤ (ν : ℝ) := by
      split_ifs
      · exact_mod_cast (show 1 ≤ ν by omega)
      · exact le_rfl
    have hsq := sq_norm_integral_perfectCharKernel_le_split ν hM hb_pos hbM x
    rw [hx.2] at hsq
    have hsumA : ∑ a ∈ A, ‖uniformIccCharFun M (reducedCoord (partDiffCoord ν x a))‖ ^ 2 ≤
        (A.card : ℝ) :=
      (Finset.sum_le_sum (g := fun _ ↦ (1 : ℝ)) fun _ _ ↦ by
        simpa using pow_le_pow_left₀ (norm_nonneg _) (norm_uniformIccCharFun_le_one M _) 2
        ).trans_eq (by simp)
    let w : Option (Fin ν) → ℝ := fun o ↦ match o with
      | none => (A.card : ℝ)
      | some β => min (Real.pi / |(M : ℝ) * reducedCoord (partDiffCoord ν x β)|) b⁻¹ ^ 2
    have h1 : ‖∫ η, perfectCharKernel ν x η ∂uniformIccMeasure M‖ ^ n ≤
        (ν : ℝ) * (ν : ℝ) ^ m * (∑ o ∈ S_opt, w o) ^ m := by
      have hw_sum : ∑ o ∈ S_opt, w o = (A.card : ℝ) + ∑ β ∈ Aᶜ,
          min (Real.pi / |(M : ℝ) * reducedCoord (partDiffCoord ν x β)|) b⁻¹ ^ 2 := by
        rw [Finset.sum_insert (by simp), Finset.sum_map]; rfl
      rw [hw_sum, show (ν : ℝ) * (ν : ℝ) ^ m *
          ((A.card : ℝ) + ∑ β ∈ Aᶜ,
            min (Real.pi / |(M : ℝ) * reducedCoord (partDiffCoord ν x β)|) b⁻¹ ^ 2) ^ m =
          (ν : ℝ) * ((ν : ℝ) * ((A.card : ℝ) + ∑ β ∈ Aᶜ,
            min (Real.pi / |(M : ℝ) * reducedCoord (partDiffCoord ν x β)|) b⁻¹ ^ 2)) ^ m by
        rw [mul_pow, ← mul_assoc]]
      exact (hpar.trans (mul_le_mul_of_nonneg_right hpar_le (pow_nonneg (sq_nonneg _) m))).trans
        (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (sq_nonneg _)
          (hsq.trans (mul_le_mul_of_nonneg_left (add_le_add hsumA le_rfl)
            (Nat.cast_nonneg ν))) m) (Nat.cast_nonneg ν))
    rw [Finset.sum_pow_eq_sum_piAntidiag, Finset.mul_sum] at h1
    refine h1.trans (Finset.sum_le_sum fun r _ ↦ ?_)
    rw [Finset.prod_insert (by simp), Finset.prod_map]
    simp only [coeff, w, Function.Embedding.coeFn_mk]
    rw [show (ν : ℝ) * (ν : ℝ) ^ m * ((Nat.multinomial S_opt r : ℝ) * ((A.card : ℝ) ^ r none *
          ∏ β ∈ Aᶜ, (min (Real.pi / |(M : ℝ) * reducedCoord (partDiffCoord ν x β)|) b⁻¹ ^ 2) ^
            r (some β))) =
        ((ν : ℝ) * (ν : ℝ) ^ m * (Nat.multinomial S_opt r : ℝ) * (A.card : ℝ) ^ r none) *
          ∏ β ∈ Aᶜ, min (Real.pi / |(M : ℝ) * reducedCoord (partDiffCoord ν x β)|) b⁻¹ ^
            (2 * r (some β)) by
      rw [Finset.prod_congr rfl fun _ _ ↦ (pow_mul _ 2 _).symm]; ring]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    rw [← Finset.prod_compl_mul_prod A (fun γ ↦ hfn r γ _)]
    have hprodA : ∏ α ∈ A, hfn r α
        (if α = μof r then x (μof r) else (M : ℝ) * reducedCoord (partDiffCoord ν x α)) = 1 :=
      Finset.prod_eq_one fun α hα ↦ by
        have hne : α ≠ μof r := fun h ↦ Finset.mem_compl.mp (h ▸ hμ_Ac r) hα
        have hin := mem_nearZeroCoordFinset_iff.mp (hx.2.symm ▸ hα)
        have hmem_Icc : (M : ℝ) * reducedCoord (partDiffCoord ν x α) ∈ Set.Icc (-b₀) b₀ := by
          refine Set.mem_Icc.mpr (abs_le.mp ?_)
          rw [abs_mul, abs_of_pos hM_pos]; exact (le_div_iff₀' hM_pos).mp hin
        simp [hfn, hne, hα, innerCutoffInd, Set.indicator_of_mem hmem_Icc]
    rw [hprodA, mul_one]
    refine Finset.prod_le_prod₀ (fun β _ ↦ Even.pow_nonneg ⟨r (some β), by ring⟩ _) fun β hβ ↦ ?_
    by_cases hβμ : β = μof r
    · subst hβμ
      have hxμ : x (μof r) ∈ Set.Icc (-Real.pi) Real.pi := mem_fourierCube_iff.mp hx.1.1 (μof r)
      simp only [ite_true, hfn, cubeCoordInd, Set.indicator_of_mem hxμ]
      by_cases hZ : (Zof r).Nonempty
      · simp [show r (some (μof r)) = 0 by
          simp only [μof, hZ, dite_true]; exact (Finset.mem_filter.mp (Finset.min'_mem _ hZ)).2]
      · rw [inv_pow, ← pow_mul, ← inv_pow]
        exact pow_le_pow_left₀ (by
          rcases eq_or_ne ((M : ℝ) * reducedCoord (partDiffCoord ν x (μof r))) 0 with h0 | h0
          · simp [h0, hb_pos.le]
          · exact le_min (div_nonneg Real.pi_pos.le (abs_nonneg _)) (by positivity))
          (min_le_right _ _) _
    · have hnotA : β ∉ A := Finset.mem_compl.mp hβ
      have hnot_in : β ∉ nearZeroCoordFinset ν M b x := by rw [hx.2]; exact hnotA
      rw [mem_nearZeroCoordFinset_iff, not_le] at hnot_in
      simp only [hβμ, hfn, hnotA, ↓reduceIte]
      exact le_outerTailInd M _
        (by rw [abs_mul, abs_of_pos hM_pos]; exact ((div_lt_iff₀' hM_pos).mp hnot_in).le)
        (by rw [abs_mul, abs_of_pos hM_pos]
            exact (mul_le_mul_of_nonneg_left (abs_reducedCoord_le_pi _) hM_pos.le).trans_eq
              (mul_comm _ _))
  have hstep := setIntegral_kCell_le_sum_prod (by omega) hM k hcell_meas (fun _ hx ↦ hx.1)
    ((integrableOn_fourierCube_of_continuous
      ((continuous_integral_perfectCharKernel ν M).norm.pow n)).mono_set fun _ hx ↦ hx.1.1)
    (fun _ _ ↦ by positivity)
    (fun r _ γ ↦ by
      simp only [hfn]; split_ifs
      · exact integrable_cubeCoordInd _
      · exact integrable_innerCutoffInd b₀
      · exact integrable_outerTailInd hb₀_pos M _)
    (fun r _ γ u ↦ hfn_nn r γ u) hpt
  have hr_bound : ∀ r ∈ Finset.piAntidiag S_opt m,
      coeff r * ∏ γ : Fin ν, (∫ u : ℝ, hfn r γ u) ≤
        coeff r * (B ^ ν * (M : ℝ) ^ (ν - max A.card 1 - 1) *
          ∏ β ∈ Aᶜ, ((b ^ 2)⁻¹) ^ (r (some β))) := by
    intro r hr
    by_cases hc0 : coeff r = 0
    · simp [hc0]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    rw [← Finset.prod_compl_mul_prod A]
    have hprodA_le : ∏ α ∈ A, (∫ u : ℝ, hfn r α u) ≤ B ^ A.card :=
      (Finset.prod_le_prod₀ (fun α _ ↦ integral_nonneg (f := hfn r α) (hfn_nn r α)) fun α hα ↦ by
        have hne : α ≠ μof r := fun h ↦ Finset.mem_compl.mp (h ▸ hμ_Ac r) hα
        simp only [hfn, hne, hα, ↓reduceIte]; exact integral_innerCutoffInd_le hb₀_le hb
        ).trans_eq (by simp [B])
    have hprodAc_le : ∏ β ∈ Aᶜ, (∫ u : ℝ, hfn r β u) ≤
        B ^ Aᶜ.card * (M : ℝ) ^ (ν - max A.card 1 - 1) *
          ∏ β ∈ Aᶜ, ((b ^ 2)⁻¹) ^ (r (some β)) := by
      rw [← Finset.mul_prod_erase Aᶜ _ (hμ_Ac r)]
      have hμ_int : ∫ u : ℝ, hfn r (μof r) u ≤ B * ((b ^ 2)⁻¹) ^ (r (some (μof r))) := by
        simp only [hfn, ↓reduceIte, integral_cubeCoordInd, B]
        exact mul_le_mul_of_nonneg_right (by nlinarith [Real.pi_pos]) (by positivity)
      have herase_le : ∏ β ∈ Aᶜ.erase (μof r), (∫ u : ℝ, hfn r β u) ≤
          B ^ (Aᶜ.erase (μof r)).card *
            (∏ β ∈ Aᶜ.erase (μof r), (if r (some β) = 0 then (M : ℝ) else 1)) *
              ∏ β ∈ Aᶜ.erase (μof r), ((b ^ 2)⁻¹) ^ (r (some β)) :=
        (Finset.prod_le_prod₀ (fun β _ ↦ integral_nonneg (f := hfn r β) (hfn_nn r β)) fun β hβ ↦ by
          simp only [hfn, Finset.ne_of_mem_erase hβ,
            Finset.mem_compl.mp (Finset.mem_of_mem_erase hβ), ↓reduceIte]
          exact integral_outerTailInd_le hb₀_pos hb hM _).trans_eq
            (by rw [Finset.prod_mul_distrib, Finset.prod_mul_distrib, Finset.prod_const])
      have hM_prod_le : (∏ β ∈ Aᶜ.erase (μof r), (if r (some β) = 0 then (M : ℝ) else 1)) ≤
          (M : ℝ) ^ (ν - max A.card 1 - 1) := by
        rw [Finset.prod_ite, Finset.prod_const_one, mul_one, Finset.prod_const]
        refine pow_le_pow_right₀ (Nat.one_le_cast.mpr hM) ?_
        by_cases hZ : (Zof r).Nonempty
        · have hμZ : μof r ∈ Zof r := by simp only [μof, hZ, dite_true]; exact Finset.min'_mem _ hZ
          rw [show (Aᶜ.erase (μof r)).filter (fun β ↦ r (some β) = 0) = (Zof r).erase (μof r) by
            ext β; simp only [Zof, Finset.mem_filter, Finset.mem_erase, Finset.mem_compl]; tauto,
            Finset.card_erase_of_mem hμZ]
          by_cases hA0 : A.card = 0
          · have hr_none0 : r none = 0 := by
              by_contra hne0; exact hc0 (by simp [coeff, hA0, zero_pow hne0])
            have hZ_lt_ν : (Zof r).card < ν := by
              have hAc_u : Aᶜ = Finset.univ := by
                rw [Finset.card_eq_zero.mp hA0]; exact Finset.compl_empty
              have hAc_card : Aᶜ.card = ν := by
                rw [hAc_u, Finset.card_univ, Fintype.card_fin]
              have hlt : (Zof r).card < Aᶜ.card := Finset.card_lt_card
                (Finset.ssubset_iff_subset_ne.mpr ⟨Finset.filter_subset _ _, fun hZ_all ↦ ?_⟩)
              · omega
              · have hsum_r := (Finset.mem_piAntidiag.mp hr).1
                rw [Finset.sum_insert (by simp), Finset.sum_map, hr_none0, zero_add] at hsum_r
                simp only [Function.Embedding.coeFn_mk] at hsum_r
                have h0 : ∑ β ∈ Aᶜ, r (some β) = 0 := Finset.sum_eq_zero fun β hβ ↦ by
                  have hβZ : β ∈ Zof r := hZ_all.symm ▸ hβ
                  exact (Finset.mem_filter.mp hβZ).2
                omega
            omega
          · have hZ_le : (Zof r).card ≤ ν - A.card :=
              (Finset.card_le_card (Finset.filter_subset (fun β ↦ r (some β) = 0) Aᶜ)).trans_eq
                (by rw [Finset.card_compl, Fintype.card_fin])
            omega
        · rw [Finset.filter_eq_empty_iff.mpr fun β hβ hr0 ↦
            hZ ⟨β, Finset.mem_filter.mpr ⟨Finset.mem_of_mem_erase hβ, hr0⟩⟩, Finset.card_empty]
          omega
      have hcard_Ac : 1 + (Aᶜ.erase (μof r)).card = Aᶜ.card := by
        have hAc_pos : 1 ≤ Aᶜ.card := Finset.card_pos.mpr hAc_ne
        rw [Finset.card_erase_of_mem (hμ_Ac r)]; omega
      calc
        (∫ u : ℝ, hfn r (μof r) u) * ∏ β ∈ Aᶜ.erase (μof r), (∫ u : ℝ, hfn r β u)
            ≤ (B * ((b ^ 2)⁻¹) ^ (r (some (μof r)))) * (B ^ (Aᶜ.erase (μof r)).card *
                (M : ℝ) ^ (ν - max A.card 1 - 1) *
                  ∏ β ∈ Aᶜ.erase (μof r), ((b ^ 2)⁻¹) ^ (r (some β))) :=
          mul_le_mul hμ_int (herase_le.trans (mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left hM_prod_le (by positivity)) (by positivity)))
            (Finset.prod_nonneg fun β _ ↦ integral_nonneg (f := hfn r β) (hfn_nn r β))
            (by positivity)
        _ = B ^ Aᶜ.card * (M : ℝ) ^ (ν - max A.card 1 - 1) *
              ∏ β ∈ Aᶜ, ((b ^ 2)⁻¹) ^ (r (some β)) := by
          rw [← Finset.mul_prod_erase Aᶜ (fun β ↦ ((b ^ 2)⁻¹) ^ (r (some β))) (hμ_Ac r),
            ← hcard_Ac, pow_add, pow_one]; ring
    have hcard_tot : Aᶜ.card + A.card = ν := by rw [Finset.card_compl_add_card, Fintype.card_fin]
    have hB_pow : B ^ ν = B ^ Aᶜ.card * B ^ A.card := by rw [← pow_add, hcard_tot]
    exact (mul_le_mul hprodAc_le hprodA_le
      (Finset.prod_nonneg fun α _ ↦ integral_nonneg (f := hfn r α) (hfn_nn r α))
      (by positivity)).trans_eq (by rw [hB_pow]; ring)
  let u_opt : Option (Fin ν) → ℝ := fun o ↦
    match o with | none => (A.card : ℝ) | some _ => (b ^ 2)⁻¹
  have hcoll : ∑ r ∈ Finset.piAntidiag S_opt m, coeff r *
        (B ^ ν * (M : ℝ) ^ (ν - max A.card 1 - 1) * ∏ β ∈ Aᶜ, ((b ^ 2)⁻¹) ^ (r (some β))) =
      (ν : ℝ) * (ν : ℝ) ^ m * B ^ ν * (M : ℝ) ^ (ν - max A.card 1 - 1) *
        (∑ o ∈ S_opt, u_opt o) ^ m := by
    rw [Finset.sum_pow_eq_sum_piAntidiag, Finset.mul_sum]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    rw [Finset.prod_insert (by simp), Finset.prod_map]
    simp only [coeff, u_opt, Function.Embedding.coeFn_mk]; ring
  have hu_le : (∑ o ∈ S_opt, u_opt o) ^ m ≤ ((A.card : ℝ) + (ν : ℝ) * (b ^ 2)⁻¹) ^ m := by
    refine pow_le_pow_left₀ (Finset.sum_nonneg fun o _ ↦ by cases o <;> positivity) ?_ m
    rw [Finset.sum_insert (by simp), Finset.sum_map]
    simp only [Function.Embedding.coeFn_mk, u_opt, Finset.sum_const, nsmul_eq_mul]
    exact add_le_add le_rfl (mul_le_mul_of_nonneg_right
      (by exact_mod_cast (Finset.card_le_univ Aᶜ).trans_eq (Fintype.card_fin ν)) (by positivity))
  exact (hstep.trans (mul_le_mul_of_nonneg_left
    (((Finset.sum_le_sum hr_bound).trans_eq hcoll).trans
      (mul_le_mul_of_nonneg_left hu_le (by positivity))) (by positivity))).trans_eq (by ring)

private lemma exists_integral_peripheralSetD1_le_sum {ν : ℕ} (hν : 3 ≤ ν) {b : ℝ} (hb : 1 < b) :
    ∃ (M₀ : ℕ) (C₁ : ℝ), 1 ≤ M₀ ∧ 0 < C₁ ∧ ∀ (M : ℕ), M₀ ≤ M → ∀ (n : ℕ), 2 ≤ n →
      ∫ x in peripheralSetD1 ν M b,
          ‖∫ η, perfectCharKernel ν x η ∂uniformIccMeasure M‖ ^ n ≤
        C₁ * ((ν : ℝ) ^ ((n : ℝ) / 2) / (M : ℝ)) *
          ∑ a ∈ Finset.Ico 1 ν,
            (M : ℝ) ^ (-(a : ℝ) + 1) * ((a : ℝ) + (ν : ℝ) * b ^ (-2 : ℝ)) ^ ((n : ℝ) / 2) := by
  have hb_pos : 0 < b := by linarith
  have hν1 : 1 ≤ ν := by omega
  have h2ν_pos : (0 : ℝ) < ((2 * ν - 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
  set C₁ : ℝ := (ν : ℝ) * ((2 * ν - 1 : ℕ) : ℝ) ^ ν * (2 : ℝ) ^ ν *
    ((ν : ℝ) ^ (ν - 2))⁻¹ * (8 * Real.pi * b) ^ ν
  refine ⟨⌈b⌉₊ + 1, C₁, by omega, by positivity, fun M hM n hn ↦ ?_⟩
  have hM1 : 1 ≤ M := by omega
  have hM_pos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr hM1
  have hbM : b ≤ (M : ℝ) := (Nat.le_ceil b).trans (by exact_mod_cast (by omega : ⌈b⌉₊ ≤ M))
  set m : ℕ := n / 2
  let Φ : (Fin ν → ℝ) → ℝ := fun x ↦ ‖∫ η, perfectCharKernel ν x η ∂uniformIccMeasure M‖ ^ n
  have hΦ_cont : Continuous Φ := (continuous_integral_perfectCharKernel ν M).norm.pow n
  let subFinsets : Finset (Finset (Fin ν)) := Finset.univ.filter fun A : Finset (Fin ν) ↦ A.card < ν
  let cell : Finset (Fin ν) × (Fin ν → ℤ) → Set (Fin ν → ℝ) :=
    fun p ↦ {x ∈ kCell ν p.2 | nearZeroCoordFinset ν M b x = p.1}
  have htot := (setIntegral_le_sum_of_subset_biUnion (measurableSet_peripheralSetD1 ν M b)
    (subFinsets ×ˢ evenTupleFinset ν) cell
    (fun p _ ↦ (measurableSet_kCell ν p.2).inter (measurableSet_nearZeroCoordFinset_eq ν M b p.1))
    (fun x hx ↦ Set.mem_iUnion₂.mpr
      ⟨(nearZeroCoordFinset ν M b x, fun a ↦ nearestEvenPiMultiple (partDiffCoord ν x a)),
        Finset.mem_product.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hx.2⟩,
          mem_evenTupleFinset_of_mem_fourierCube hν1 hx.1⟩,
        ⟨⟨hx.1, fun _ ↦ rfl⟩, rfl⟩⟩)
    ((integrableOn_fourierCube_of_continuous hΦ_cont).mono_set fun _ hx ↦ hx.1)
    (fun _ _ ↦ (integrableOn_fourierCube_of_continuous hΦ_cont).mono_set fun _ hx ↦ hx.1.1)
    (fun _ ↦ pow_nonneg (norm_nonneg _) n)).trans (Finset.sum_le_sum fun p hp ↦
      setIntegral_cellD1_le hν hM1 hn hb hbM (Finset.mem_filter.mp (Finset.mem_product.mp hp).1).2
        p.2)
  rw [Finset.sum_product] at htot
  simp only [Finset.sum_const, card_evenTupleFinset hν1, nsmul_eq_mul, Nat.cast_pow] at htot
  set K : ℝ := ((2 * ν - 1 : ℕ) : ℝ) ^ ν * (ν : ℝ) * ((ν : ℝ) ^ (ν - 2))⁻¹ * (8 * Real.pi * b) ^ ν
  have hhalf_ge : (m : ℝ) ≤ (n : ℝ) / 2 := by
    linarith [show (2 : ℝ) * (m : ℝ) ≤ (n : ℝ) by exact_mod_cast Nat.mul_div_le n 2]
  have hν_m_le : (ν : ℝ) ^ m ≤ (ν : ℝ) ^ ((n : ℝ) / 2) := by
    rw [← Real.rpow_natCast]
    exact Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hν1) hhalf_ge
  have hb_inv_eq : (b ^ 2)⁻¹ = b ^ (-2 : ℝ) := by
    rw [show (-2 : ℝ) = -(2 : ℕ) by norm_num, Real.rpow_neg hb_pos.le, Real.rpow_natCast]
  let termFn : ℕ → ℝ := fun a ↦
    (M : ℝ) ^ (-(a : ℝ) + 1) * ((a : ℝ) + (ν : ℝ) * b ^ (-2 : ℝ)) ^ ((n : ℝ) / 2)
  have hterm_le : ∀ A ∈ subFinsets,
      ((2 * ν - 1 : ℕ) : ℝ) ^ ν * ((ν : ℝ) * (ν : ℝ) ^ m *
        ((M : ℝ) ^ (ν - 1) * (ν : ℝ) ^ (ν - 2))⁻¹ * (8 * Real.pi * b) ^ ν *
          (M : ℝ) ^ (ν - max A.card 1 - 1) * ((A.card : ℝ) + (ν : ℝ) * (b ^ 2)⁻¹) ^ m) ≤
        K * ((ν : ℝ) ^ ((n : ℝ) / 2) / (M : ℝ)) * ∑ a ∈ Finset.Ico 1 ν, termFn a := by
    intro A hA
    set a' : ℕ := max A.card 1
    have ha'_ge1 : 1 ≤ a' := le_max_right _ _
    have ha'_lt : a' < ν := max_lt (Finset.mem_filter.mp hA).2 (by omega)
    have hM_ratio : (M : ℝ) ^ (ν - a' - 1) * ((M : ℝ) ^ (ν - 1))⁻¹ =
        (M : ℝ)⁻¹ * (M : ℝ) ^ (-(a' : ℝ) + 1) := by
      have h1 : (M : ℝ) ^ (ν - 1) = (M : ℝ) ^ (ν - a' - 1) * (M : ℝ) * (M : ℝ) ^ (a' - 1) := by
        rw [← pow_succ, ← pow_add, show ν - a' - 1 + 1 + (a' - 1) = ν - 1 by omega]
      have h2 : (M : ℝ) ^ (-(a' : ℝ) + 1) = ((M : ℝ) ^ (a' - 1))⁻¹ := by
        rw [show -(a' : ℝ) + 1 = -(((a' - 1 : ℕ) : ℝ)) by
          rw [Nat.cast_sub ha'_ge1, Nat.cast_one]; ring, Real.rpow_neg hM_pos.le, Real.rpow_natCast]
      rw [h1, h2, mul_inv, mul_inv]
      have hne : (M : ℝ) ^ (ν - a' - 1) ≠ 0 := (pow_pos hM_pos _).ne'; field_simp
    have hbase_le : ((A.card : ℝ) + (ν : ℝ) * (b ^ 2)⁻¹) ^ m ≤
        ((a' : ℝ) + (ν : ℝ) * b ^ (-2 : ℝ)) ^ ((n : ℝ) / 2) := by
      rw [hb_inv_eq]
      have hge1 : 1 ≤ (a' : ℝ) + (ν : ℝ) * b ^ (-2 : ℝ) := by
        linarith [Nat.one_le_cast (α := ℝ) |>.mpr ha'_ge1,
          show (0 : ℝ) ≤ (ν : ℝ) * b ^ (-2 : ℝ) by positivity]
      exact (pow_le_pow_left₀ (by positivity)
        (add_le_add (Nat.cast_le.mpr (le_max_left _ _)) le_rfl) m).trans
          ((Real.rpow_natCast _ m).symm.trans_le (Real.rpow_le_rpow_of_exponent_le hge1 hhalf_ge))
    have hsingle : termFn a' ≤ ∑ a ∈ Finset.Ico 1 ν, termFn a :=
      Finset.single_le_sum (fun _ _ ↦ by simp only [termFn]; positivity)
        (Finset.mem_Ico.mpr ⟨ha'_ge1, ha'_lt⟩)
    rw [show ((2 * ν - 1 : ℕ) : ℝ) ^ ν * ((ν : ℝ) * (ν : ℝ) ^ m *
        ((M : ℝ) ^ (ν - 1) * (ν : ℝ) ^ (ν - 2))⁻¹ * (8 * Real.pi * b) ^ ν *
          (M : ℝ) ^ (ν - a' - 1) * ((A.card : ℝ) + (ν : ℝ) * (b ^ 2)⁻¹) ^ m) =
        K * ((M : ℝ) ^ (ν - a' - 1) * ((M : ℝ) ^ (ν - 1))⁻¹) *
          ((ν : ℝ) ^ m * ((A.card : ℝ) + (ν : ℝ) * (b ^ 2)⁻¹) ^ m) by
        simp only [K, mul_inv]; ring,
      hM_ratio]
    exact (mul_le_mul_of_nonneg_left (mul_le_mul hν_m_le hbase_le (by positivity) (by positivity))
      (by positivity)).trans ((by simp only [termFn]; ring : _ =
        K * ((ν : ℝ) ^ ((n : ℝ) / 2) / (M : ℝ)) * termFn a').trans_le
          (mul_le_mul_of_nonneg_left hsingle (by positivity)))
  have htot2 := htot.trans (Finset.sum_le_sum hterm_le)
  rw [Finset.sum_const, nsmul_eq_mul] at htot2
  have hcard_sub : (subFinsets.card : ℝ) ≤ (2 : ℝ) ^ ν := by
    have h1 := Finset.card_le_univ subFinsets
    rw [Fintype.card_finset, Fintype.card_fin] at h1; exact_mod_cast h1
  exact (htot2.trans (mul_le_mul_of_nonneg_right hcard_sub
    (mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ ↦ by simp only [termFn]; positivity)))
    ).trans_eq (by simp only [C₁, K]; ring)

/-- Adaptive-pivot multinomial upper bound on the outer peripheral integral over `peripheralSetD1`
valid for all `3 ≤ ν`, `1 < b`, `M ≥ M₀`, and all `n ≥ 2` (both even and odd). -/
theorem exists_integral_peripheralSetD1_le {ν : ℕ} (hν : 3 ≤ ν) {b : ℝ} (hb : 1 < b) :
    ∃ (M₀ : ℕ) (C₁ : ℝ), 1 ≤ M₀ ∧ 0 < C₁ ∧ ∀ (M : ℕ), M₀ ≤ M → ∀ (n : ℕ), 2 ≤ n →
      ∫ x in peripheralSetD1 ν M b,
          ‖∫ η, perfectCharKernel ν x η ∂uniformIccMeasure M‖ ^ n ≤
        C₁ * ((ν : ℝ) ^ ((n : ℝ) / 2) / (M : ℝ)) * (b ^ (-(n : ℝ)) +
          ∑ a ∈ Finset.Ico 1 ν,
            (M : ℝ) ^ (-(a : ℝ) + 1) * ((a : ℝ) + (ν : ℝ) * b ^ (-2 : ℝ)) ^ ((n : ℝ) / 2)) := by
  have hb_pos : 0 < b := by linarith
  obtain ⟨M₀, C₁, hM₀, hC₁, hle⟩ := exists_integral_peripheralSetD1_le_sum hν hb
  refine ⟨M₀, C₁, hM₀, hC₁, fun M hM n hn ↦ (hle M hM n hn).trans ?_⟩
  have hM_pos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr (le_trans hM₀ hM)
  exact mul_le_mul_of_nonneg_left (by linarith [show (0 : ℝ) ≤ b ^ (-(n : ℝ)) by positivity])
    (by positivity)

/-- Gaussian-tail upper bound on the inner peripheral integral over `peripheralSetD2`, valid for
all `3 ≤ ν`, `1 < b`, `M ≥ M₀`, and all `n ≥ 9` (both even and odd). -/
theorem exists_integral_peripheralSetD2_le {ν : ℕ} (hν : 3 ≤ ν) {b : ℝ} (hb : 1 < b) :
    ∃ (M₀ : ℕ) (C₂ : ℝ), 1 ≤ M₀ ∧ 0 < C₂ ∧ ∀ (M : ℕ), M₀ ≤ M → ∀ (n : ℕ), 9 ≤ n →
      ∫ x in peripheralSetD2 ν n M b,
          ‖∫ η, perfectCharKernel ν x η ∂uniformIccMeasure M‖ ^ n ≤
        C₂ * ((ν : ℝ) ^ n / (M : ℝ) ^ (ν - 1)) *
          Real.exp (-charFunDecayConst b * (Real.log ((n : ℝ) / 2)) ^ 2 / (4 * (ν : ℝ))) := by
  have hb_pos : 0 < b := by linarith
  have hν1 : 1 ≤ ν := by omega
  have h2ν_pos : (0 : ℝ) < ((2 * ν - 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
  have hdecay_pos : 0 < charFunDecayConst b := charFunDecayConst_pos hb_pos
  set cg : ℝ := 5 * charFunDecayConst b / (32 * (ν : ℝ))
  have hcg_pos : 0 < cg := by positivity
  set C₂ : ℝ := (ν : ℝ) * ((2 * ν - 1 : ℕ) : ℝ) ^ ν * ((ν : ℝ) ^ (ν - 2))⁻¹ *
    (2 * Real.pi) * (Real.sqrt (Real.pi / cg)) ^ (ν - 1)
  refine ⟨max 11 (⌈4 * b⌉₊ + 1), C₂, le_trans (by decide : 1 ≤ 11) (le_max_left _ _),
    by positivity, fun M hM n hn ↦ ?_⟩
  have hM1 : 1 ≤ M := le_trans (le_trans (by decide : 1 ≤ 11) (le_max_left _ _)) hM
  have hM_pos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr hM1
  set m : ℕ := n / 2
  let Φ : (Fin ν → ℝ) → ℝ := fun x ↦ ‖∫ η, perfectCharKernel ν x η ∂uniformIccMeasure M‖ ^ n
  have hΦ_cont : Continuous Φ := (continuous_integral_perfectCharKernel ν M).norm.pow n
  let cell : Fin ν × (Fin ν → ℤ) → Set (Fin ν → ℝ) := fun p ↦
    (peripheralSetD2 ν n M b ∩ kCell ν p.2) ∩ ⋂ γ : Fin ν,
      {x : Fin ν → ℝ | |reducedCoord (partDiffCoord ν x p.1)| ≤
        |reducedCoord (partDiffCoord ν x γ)|}
  have hcell_meas : ∀ p, MeasurableSet (cell p) := fun p ↦
    ((measurableSet_peripheralSetD2 ν n M b).inter (measurableSet_kCell ν p.2)).inter
      (MeasurableSet.iInter fun γ ↦ measurableSet_le
        (continuous_abs.measurable.comp (measurable_reduced_partDiffCoord ν p.1))
        (continuous_abs.measurable.comp (measurable_reduced_partDiffCoord ν γ)))
  have hsum_cells := setIntegral_le_sum_of_subset_biUnion (measurableSet_peripheralSetD2 ν n M b)
    ((Finset.univ : Finset (Fin ν)) ×ˢ evenTupleFinset ν) cell
    (fun p _ ↦ hcell_meas p)
    (fun x hx ↦ by
      obtain ⟨μ, _, hμ_min⟩ := Finset.exists_min_image Finset.univ
        (fun γ : Fin ν ↦ |reducedCoord (partDiffCoord ν x γ)|) ⟨⟨0, by omega⟩, Finset.mem_univ _⟩
      exact Set.mem_iUnion₂.mpr ⟨(μ, fun a ↦ nearestEvenPiMultiple (partDiffCoord ν x a)),
        Finset.mem_product.mpr ⟨Finset.mem_univ μ,
          mem_evenTupleFinset_of_mem_fourierCube hν1 hx.1⟩,
        ⟨⟨hx, hx.1, fun _ ↦ rfl⟩, Set.mem_iInter.mpr fun γ ↦ hμ_min γ (Finset.mem_univ γ)⟩⟩)
    ((integrableOn_fourierCube_of_continuous hΦ_cont).mono_set fun _ hx ↦ hx.1)
    (fun _ _ ↦ (integrableOn_fourierCube_of_continuous hΦ_cont).mono_set fun _ hx ↦ hx.1.1.1)
    (fun _ ↦ pow_nonneg (norm_nonneg _) n)
  set E_tail : ℝ :=
    (ν : ℝ) ^ n * Real.exp (-charFunDecayConst b * (Real.log ((n : ℝ) / 2)) ^ 2 / (4 * (ν : ℝ)))
  have hcell_bound : ∀ p ∈ (Finset.univ : Finset (Fin ν)) ×ˢ evenTupleFinset ν,
      ∫ x in cell p, Φ x ≤ ((M : ℝ) ^ (ν - 1) * (ν : ℝ) ^ (ν - 2))⁻¹ *
        (2 * Real.pi * E_tail * (Real.sqrt (Real.pi / cg)) ^ (ν - 1)) := by
    rintro ⟨μ, k⟩ _
    let hfn : Fin ν → ℝ → ℝ := fun γ ↦
      if γ = μ then cubeCoordInd E_tail else fun t ↦ Real.exp (-cg * t ^ 2)
    have hpt : ∀ x ∈ cell (μ, k), Φ x ≤ 1 * ∏ γ : Fin ν,
        hfn γ (if γ = μ then x μ else (M : ℝ) * reducedCoord (partDiffCoord ν x γ)) := by
      intro x hx; rw [one_mul]; have hxD2 := hx.1.1
      have hcard_univ : nearZeroCoordFinset ν M b x = Finset.univ :=
        (card_nearZeroCoordFinset_eq_univ_iff ν M b x).mp hxD2.2.1
      have hsq := sq_norm_integral_perfectCharKernel_le_card_mul_exp ν hb_pos hM x
      rw [hcard_univ, Finset.compl_univ, Finset.sum_empty, add_zero, Finset.card_univ,
        Fintype.card_fin, ← mul_assoc, ← sq] at hsq
      have hpow_m : (‖∫ η, perfectCharKernel ν x η ∂uniformIccMeasure M‖ ^ 2) ^ m ≤
          (ν : ℝ) ^ (2 * m) * Real.exp (-(charFunDecayConst b * (m : ℝ) / (ν : ℝ)) *
            ∑ a : Fin ν, ((M : ℝ) * reducedCoord (partDiffCoord ν x a)) ^ 2) :=
        (pow_le_pow_left₀ (sq_nonneg _) hsq m).trans_eq
          (by rw [mul_pow, ← pow_mul, ← Real.exp_nat_mul]; congr 2; ring)
      have hΦ_le : Φ x ≤ (ν : ℝ) ^ n * Real.exp (-(charFunDecayConst b * (m : ℝ) / (ν : ℝ)) *
          ∑ a : Fin ν, ((M : ℝ) * reducedCoord (partDiffCoord ν x a)) ^ 2) := by
        have hpar := norm_integral_perfectCharKernel_pow_le_mul_sq_pow ν M n x
        rcases Nat.mod_two_eq_zero_or_one n with hm0 | hm1
        · simp only [hm0, ↓reduceIte, one_mul] at hpar
          exact hpar.trans (hpow_m.trans_eq (by rw [show 2 * m = n by omega]))
        · simp only [hm1, show ¬(1 = 0) by decide, ↓reduceIte] at hpar
          refine hpar.trans ((mul_le_mul_of_nonneg_left hpow_m (Nat.cast_nonneg ν)).trans_eq ?_)
          rw [← mul_assoc, ← pow_succ', show 2 * m + 1 = n by omega]
      set S : ℝ := ∑ γ ∈ Finset.univ.erase μ, ((M : ℝ) * reducedCoord (partDiffCoord ν x γ)) ^ 2
      have hS_nn : 0 ≤ S := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
      have htot_eq : ∑ a : Fin ν, ((M : ℝ) * reducedCoord (partDiffCoord ν x a)) ^ 2 =
          ((M : ℝ) * reducedCoord (partDiffCoord ν x μ)) ^ 2 + S :=
        (Finset.add_sum_erase _ _ (Finset.mem_univ μ)).symm
      have hmin_sq : ((ν : ℝ) - 1) * ((M : ℝ) * reducedCoord (partDiffCoord ν x μ)) ^ 2 ≤ S := by
        refine (Finset.sum_le_sum
          (f := fun _ ↦ ((M : ℝ) * reducedCoord (partDiffCoord ν x μ)) ^ 2)
          fun γ (_ : γ ∈ Finset.univ.erase μ) ↦ ?_).trans_eq' ?_
        · have hle_abs := mul_le_mul_of_nonneg_left (Set.mem_iInter.mp hx.2 γ) hM_pos.le
          simpa only [mul_pow, sq_abs] using pow_le_pow_left₀ (by positivity) hle_abs 2
        · rw [Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ μ), Finset.card_univ,
            Fintype.card_fin, nsmul_eq_mul, Nat.cast_sub hν1, Nat.cast_one]
      have hS_lower : (((ν : ℝ) - 1) / (ν : ℝ)) * ((Real.log (n : ℝ)) ^ 2 / (n : ℝ)) ≤ S := by
        have hν_pos : (0 : ℝ) < (ν : ℝ) := Nat.cast_pos.mpr (by omega)
        have hd2 := hxD2.2.2; rw [htot_eq] at hd2
        have h2 : ((ν : ℝ) - 1) * ((Real.log (n : ℝ)) ^ 2 / (n : ℝ)) ≤ (ν : ℝ) * S :=
          (mul_le_mul_of_nonneg_left hd2
            (by linarith [Nat.ofNat_le_cast (α := ℝ) |>.mpr hν])).trans (by linarith)
        rw [div_mul_eq_mul_div, div_le_iff₀ hν_pos, mul_comm S]; linarith
      have hexp_split : -(charFunDecayConst b * (m : ℝ) / (ν : ℝ)) *
            (((M : ℝ) * reducedCoord (partDiffCoord ν x μ)) ^ 2 + S) ≤
          -charFunDecayConst b * (Real.log ((n : ℝ) / 2)) ^ 2 / (4 * (ν : ℝ)) + -cg * S := by
        have hdrop_μ : -(charFunDecayConst b * (m : ℝ) / (ν : ℝ)) *
              (((M : ℝ) * reducedCoord (partDiffCoord ν x μ)) ^ 2 + S) ≤
            -(27 / 32) * (charFunDecayConst b * (m : ℝ) / (ν : ℝ)) * S +
              -(5 / 32) * (charFunDecayConst b * (m : ℝ) / (ν : ℝ)) * S := by
          have hc_pos : 0 ≤ charFunDecayConst b * (m : ℝ) / (ν : ℝ) := by positivity
          nlinarith [sq_nonneg ((M : ℝ) * reducedCoord (partDiffCoord ν x μ))]
        have hmn : (4 : ℝ) / 9 ≤ (m : ℝ) / (n : ℝ) := by
          rw [div_le_div_iff₀ (by norm_num) (Nat.cast_pos.mpr (by omega))]
          exact_mod_cast (show 4 * n ≤ m * 9 by omega)
        have hν_frac : (2 : ℝ) / 3 ≤ ((ν : ℝ) - 1) / (ν : ℝ) := by
          rw [div_le_div_iff₀ (by norm_num) (Nat.cast_pos.mpr (by omega))]
          linarith [Nat.ofNat_le_cast (α := ℝ) |>.mpr hν]
        have hlog_le : (Real.log ((n : ℝ) / 2)) ^ 2 ≤ (Real.log (n : ℝ)) ^ 2 := by
          have hn9 : (9 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
          exact pow_le_pow_left₀ (Real.log_nonneg (by linarith))
            (Real.log_le_log (by linarith) (by linarith)) 2
        have hprod_ge : (1 : ℝ) / 4 ≤
            (27 / 32) * ((m : ℝ) / (n : ℝ)) * (((ν : ℝ) - 1) / (ν : ℝ)) := by
          linarith [mul_le_mul hmn hν_frac (by norm_num) (by positivity)]
        have h_first : charFunDecayConst b * (Real.log ((n : ℝ) / 2)) ^ 2 / (4 * (ν : ℝ)) ≤
            (27 / 32) * (charFunDecayConst b * (m : ℝ) / (ν : ℝ)) * S := by
          calc
            charFunDecayConst b * (Real.log ((n : ℝ) / 2)) ^ 2 / (4 * (ν : ℝ))
                ≤ (charFunDecayConst b / (ν : ℝ)) * ((1 / 4) * (Real.log (n : ℝ)) ^ 2) := by
              rw [show charFunDecayConst b * (Real.log ((n : ℝ) / 2)) ^ 2 / (4 * (ν : ℝ)) =
                (charFunDecayConst b / (ν : ℝ)) * ((1 / 4) * (Real.log ((n : ℝ) / 2)) ^ 2) by ring]
              exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hlog_le (by norm_num))
                (by positivity)
            _ ≤ (charFunDecayConst b / (ν : ℝ)) *
                  (((27 / 32) * ((m : ℝ) / (n : ℝ)) * (((ν : ℝ) - 1) / (ν : ℝ))) *
                    (Real.log (n : ℝ)) ^ 2) :=
              mul_le_mul_of_nonneg_left
                (mul_le_mul_of_nonneg_right hprod_ge (sq_nonneg _)) (by positivity)
            _ = (27 / 32) * (charFunDecayConst b * (m : ℝ) / (ν : ℝ)) *
                  ((((ν : ℝ) - 1) / (ν : ℝ)) * ((Real.log (n : ℝ)) ^ 2 / (n : ℝ))) := by ring
            _ ≤ (27 / 32) * (charFunDecayConst b * (m : ℝ) / (ν : ℝ)) * S :=
              mul_le_mul_of_nonneg_left hS_lower (by positivity)
        have h_second : cg * S ≤ (5 / 32) * (charFunDecayConst b * (m : ℝ) / (ν : ℝ)) * S :=
          mul_le_mul_of_nonneg_right
            (by rw [show (5 / 32) * (charFunDecayConst b * (m : ℝ) / (ν : ℝ)) = cg * (m : ℝ) by
                  simp only [cg]; ring]
                exact le_mul_of_one_le_right hcg_pos.le (by exact_mod_cast (show 1 ≤ m by omega)))
            hS_nn
        have hneg_eq : -charFunDecayConst b * (Real.log ((n : ℝ) / 2)) ^ 2 / (4 * (ν : ℝ)) =
            -(charFunDecayConst b * (Real.log ((n : ℝ) / 2)) ^ 2 / (4 * (ν : ℝ))) := by ring
        linarith
      rw [htot_eq] at hΦ_le
      refine (hΦ_le.trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hexp_split)
        (by positivity))).trans_eq ?_
      have hxμ : x μ ∈ Set.Icc (-Real.pi) Real.pi := mem_fourierCube_iff.mp hxD2.1 μ
      rw [Real.exp_add, ← mul_assoc, ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ μ)]
      simp only [hfn, ↓reduceIte, cubeCoordInd, Set.indicator_of_mem hxμ, E_tail]
      congr 1; simp only [S, Finset.mul_sum, Real.exp_sum]
      exact Finset.prod_congr rfl fun γ hγ ↦ by simp [Finset.ne_of_mem_erase hγ]
    have hstep := setIntegral_kCell_le_sum_prod (t := {()}) (μ := fun _ ↦ μ) (c := fun _ ↦ 1)
      (h := fun _ ↦ hfn) (by omega) hM1 k (hcell_meas (μ, k)) (fun _ hx ↦ hx.1.2)
      ((integrableOn_fourierCube_of_continuous hΦ_cont).mono_set fun _ hx ↦ hx.1.1.1)
      (fun _ _ ↦ zero_le_one)
      (fun _ _ γ ↦ by
        simp only [hfn]; split_ifs
        · exact integrable_cubeCoordInd E_tail
        · exact integrable_exp_neg_mul_sq hcg_pos)
      (fun _ _ γ u ↦ by
        simp only [hfn]; split_ifs
        · exact Set.indicator_nonneg (fun _ _ ↦ by positivity) u
        · exact (Real.exp_pos _).le)
      (fun x hx ↦ by simpa using hpt x hx)
    refine hstep.trans_eq ?_
    rw [Finset.sum_singleton, one_mul, ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ μ)]
    simp only [hfn, ↓reduceIte, integral_cubeCoordInd]
    have herase : ∀ γ ∈ Finset.univ.erase μ,
        (∫ u : ℝ, (if γ = μ then cubeCoordInd E_tail else fun t ↦ Real.exp (-cg * t ^ 2)) u) =
          Real.sqrt (Real.pi / cg) := fun γ hγ ↦ by
      simp only [Finset.ne_of_mem_erase hγ, ↓reduceIte]; exact integral_gaussian cg
    rw [Finset.prod_congr rfl herase, Finset.prod_const,
      Finset.card_erase_of_mem (Finset.mem_univ μ), Finset.card_univ, Fintype.card_fin]
  have htot := hsum_cells.trans (Finset.sum_le_sum hcell_bound)
  rw [Finset.sum_const, Finset.card_product, Finset.card_univ, Fintype.card_fin,
    card_evenTupleFinset hν1, nsmul_eq_mul] at htot
  exact htot.trans_eq (by simp only [C₂, E_tail, mul_inv]; push_cast; ring)

/-- Central-box upper bound on the integral over `fourierCube ν \ peripheralSetD ν n M b`, valid
for all `2 ≤ ν`, `1 < b`, `M ≥ M₀`, and all `n : ℕ`. -/
theorem exists_integral_sdiff_peripheralSetD_le {ν : ℕ} (hν : 2 ≤ ν) {b : ℝ} (hb : 1 < b) :
    ∃ (M₀ : ℕ) (C₀ : ℝ), 1 ≤ M₀ ∧ 0 < C₀ ∧ ∀ (M : ℕ), M₀ ≤ M → ∀ (n : ℕ),
      ∫ x in fourierCube ν \ peripheralSetD ν n M b,
          ‖∫ η, perfectCharKernel ν x η ∂uniformIccMeasure M‖ ^ n ≤
        C₀ * ((ν : ℝ) ^ n / (M : ℝ) ^ (ν - 1)) := by
  have hb_pos : 0 < b := by linarith
  have hν1 : 1 ≤ ν := by omega
  have h2ν_pos : (0 : ℝ) < ((2 * ν - 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
  set C₀ : ℝ := ((2 * ν - 1 : ℕ) : ℝ) ^ ν * ((ν : ℝ) ^ (ν - 2))⁻¹ *
    (2 * Real.pi) * (8 * Real.pi * b) ^ (ν - 1)
  refine ⟨⌈b⌉₊ + 1, C₀, by omega, by positivity, fun M hM n ↦ ?_⟩
  have hM1 : 1 ≤ M := by omega
  have hM_pos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr hM1
  have hbM : b ≤ (M : ℝ) := (Nat.le_ceil b).trans (by exact_mod_cast (by omega : ⌈b⌉₊ ≤ M))
  set b₀ : ℝ := charFunCutoff b M
  have hb₀_le : b₀ ≤ Real.pi * b := charFunCutoff_le_pi_mul hb_pos hbM
  let μ₀ : Fin ν := ⟨0, by omega⟩
  let Φ : (Fin ν → ℝ) → ℝ := fun x ↦ ‖∫ η, perfectCharKernel ν x η ∂uniformIccMeasure M‖ ^ n
  have hΦ_cont : Continuous Φ := (continuous_integral_perfectCharKernel ν M).norm.pow n
  let cell : (Fin ν → ℤ) → Set (Fin ν → ℝ) :=
    fun k ↦ {x ∈ kCell ν k | nearZeroCoordFinset ν M b x = Finset.univ}
  have hcell_meas : ∀ k, MeasurableSet (cell k) := fun k ↦
    (measurableSet_kCell ν k).inter (measurableSet_nearZeroCoordFinset_eq ν M b Finset.univ)
  have hsdiff_meas : MeasurableSet (fourierCube ν \ peripheralSetD ν n M b) :=
    (measurableSet_fourierCube ν).diff (measurableSet_peripheralSetD ν n M b)
  have hsum_cells := setIntegral_le_sum_of_subset_biUnion hsdiff_meas
    (evenTupleFinset ν) cell (fun k _ ↦ hcell_meas k)
    (fun x hx ↦ by
      have hcard : nearZeroCoordFinset ν M b x = Finset.univ := by
        rw [← card_nearZeroCoordFinset_eq_univ_iff]
        have hnot1 : x ∉ peripheralSetD1 ν M b := fun h1 ↦ hx.2 (Or.inl h1)
        have hle := card_nearZeroCoordFinset_le ν M b x
        have hge : ν ≤ (nearZeroCoordFinset ν M b x).card :=
          not_lt.mp fun hlt ↦ hnot1 ⟨hx.1, hlt⟩
        omega
      exact Set.mem_iUnion₂.mpr ⟨fun a ↦ nearestEvenPiMultiple (partDiffCoord ν x a),
        mem_evenTupleFinset_of_mem_fourierCube hν1 hx.1, ⟨hx.1, fun _ ↦ rfl⟩, hcard⟩)
    ((integrableOn_fourierCube_of_continuous hΦ_cont).mono_set Set.sdiff_subset)
    (fun _ _ ↦ (integrableOn_fourierCube_of_continuous hΦ_cont).mono_set fun _ hx ↦ hx.1.1)
    (fun _ ↦ pow_nonneg (norm_nonneg _) n)
  let hfn : Fin ν → ℝ → ℝ := fun γ ↦ if γ = μ₀ then cubeCoordInd 1 else innerCutoffInd b₀
  have hfn_nn : ∀ γ u, 0 ≤ hfn γ u := fun γ u ↦ by
    simp only [hfn]; split_ifs
    · exact Set.indicator_nonneg (fun _ _ ↦ zero_le_one) u
    · exact Set.indicator_nonneg (fun _ _ ↦ zero_le_one) u
  have hcell_bound : ∀ k ∈ evenTupleFinset ν, ∫ x in cell k, Φ x ≤
      ((M : ℝ) ^ (ν - 1) * (ν : ℝ) ^ (ν - 2))⁻¹ *
        ((ν : ℝ) ^ n * (2 * Real.pi * (8 * Real.pi * b) ^ (ν - 1))) := by
    intro k _
    have hpt : ∀ x ∈ cell k, Φ x ≤ (ν : ℝ) ^ n * ∏ γ : Fin ν,
        hfn γ (if γ = μ₀ then x μ₀ else (M : ℝ) * reducedCoord (partDiffCoord ν x γ)) := by
      intro x hx
      have hnorm : ‖∫ η, perfectCharKernel ν x η ∂uniformIccMeasure M‖ ≤ (ν : ℝ) :=
        (norm_integral_perfectCharKernel_le_sum_reducedCoord ν M x).trans
          ((Finset.sum_le_sum fun _ _ ↦ norm_uniformIccCharFun_le_one M _).trans_eq (by simp))
      have hpow : Φ x ≤ (ν : ℝ) ^ n := pow_le_pow_left₀ (norm_nonneg _) hnorm n
      have hprod : ∏ γ : Fin ν,
          hfn γ (if γ = μ₀ then x μ₀ else (M : ℝ) * reducedCoord (partDiffCoord ν x γ)) = 1 :=
        Finset.prod_eq_one fun γ _ ↦ by
          simp only [hfn]; split_ifs with hγ
          · subst hγ
            exact Set.indicator_of_mem (mem_fourierCube_iff.mp hx.1.1 μ₀) _
          · have hin : γ ∈ nearZeroCoordFinset ν M b x := by rw [hx.2]; exact Finset.mem_univ γ
            have hmem_Icc : (M : ℝ) * reducedCoord (partDiffCoord ν x γ) ∈ Set.Icc (-b₀) b₀ := by
              refine Set.mem_Icc.mpr (abs_le.mp ?_)
              rw [abs_mul, abs_of_pos hM_pos]
              exact (le_div_iff₀' hM_pos).mp (mem_nearZeroCoordFinset_iff.mp hin)
            exact Set.indicator_of_mem hmem_Icc _
      simpa [hprod] using hpow
    have hstep := setIntegral_kCell_le_sum_prod (t := {()}) (μ := fun _ ↦ μ₀)
      (c := fun _ ↦ (ν : ℝ) ^ n) (h := fun _ ↦ hfn) hν hM1 k (hcell_meas k) (fun _ hx ↦ hx.1)
      ((integrableOn_fourierCube_of_continuous hΦ_cont).mono_set fun _ hx ↦ hx.1.1)
      (fun _ _ ↦ by positivity)
      (fun _ _ γ ↦ by
        simp only [hfn]; split_ifs
        · exact integrable_cubeCoordInd 1
        · exact integrable_innerCutoffInd b₀)
      (fun _ _ γ u ↦ hfn_nn γ u)
      (fun x hx ↦ by simpa using hpt x hx)
    refine hstep.trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
    rw [Finset.sum_singleton]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ μ₀)]
    simp only [hfn, ↓reduceIte, integral_cubeCoordInd, mul_one]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    exact (Finset.prod_le_prod₀ (fun γ _ ↦ integral_nonneg (hfn_nn γ)) fun γ hγ ↦ by
      simp only [Finset.ne_of_mem_erase hγ, ↓reduceIte]
      exact integral_innerCutoffInd_le hb₀_le hb).trans_eq
        (by rw [Finset.prod_const, Finset.card_erase_of_mem (Finset.mem_univ μ₀),
          Finset.card_univ, Fintype.card_fin])
  have htot := hsum_cells.trans (Finset.sum_le_sum hcell_bound)
  rw [Finset.sum_const, card_evenTupleFinset hν1, nsmul_eq_mul] at htot
  exact htot.trans_eq (by simp only [C₀, mul_inv]; push_cast; ring)

/-! ### Concrete intended-domain witnesses -/

/-- At `ν = 3` and `M = 4`, the pivot-`0` shear map has determinant `4^(3 - 1) * 3^(3 - 2) = 48`. -/
theorem det_coordShear_three_four : LinearMap.det (coordShear 3 4 (0 : Fin 3)) = 48 := by
  rw [det_coordShear (by decide : 2 ≤ 3) 4 (0 : Fin 3)]
  norm_num

/-- At `ν = 3`, `M = 16`, and `b = 2`, the outer peripheral set `peripheralSetD1 3 16 2` is
nonempty. -/
theorem exists_nonempty_peripheralSetD1_three : (peripheralSetD1 3 16 2).Nonempty := by
  let x : Fin 3 → ℝ := fun i ↦ if i = 0 then Real.pi / 3 else 0
  refine ⟨x, ?_, ?_⟩
  · rw [mem_fourierCube_iff]; intro i
    simp only [x]; split_ifs <;> constructor <;> linarith [Real.pi_pos]
  · by_contra hge
    have hle := card_nearZeroCoordFinset_le 3 16 2 x
    have huniv := (card_nearZeroCoordFinset_eq_univ_iff 3 16 2 x).mp (by omega)
    have h0 : (0 : Fin 3) ∈ nearZeroCoordFinset 3 16 2 x := by rw [huniv]; exact Finset.mem_univ 0
    rw [mem_nearZeroCoordFinset_iff] at h0
    have hy0 : partDiffCoord 3 x 0 = 2 * Real.pi / 3 := by
      simp only [partDiffCoord_def, x, Fin.sum_univ_three]
      have h10 : (1 : Fin 3) ≠ 0 := by decide
      have h20 : (2 : Fin 3) ≠ 0 := by decide
      simp only [↓reduceIte, h10, h20]; ring
    have hred : reducedCoord (2 * Real.pi / 3) = 2 * Real.pi / 3 := by
      simpa using reducedCoord_eq_sub_of_abs_lt_pi (y := 2 * Real.pi / 3) Even.zero
        (by simp only [Int.cast_zero, zero_mul, sub_zero,
          abs_of_pos (by positivity : 0 < 2 * Real.pi / 3)]; linarith [Real.pi_pos])
    rw [hy0, hred, abs_of_pos (by positivity : 0 < 2 * Real.pi / 3)] at h0
    have hcut := charFunCutoff_le_pi_mul (b := 2) (M := 16) (by norm_num) (by norm_num)
    have hcut_div : charFunCutoff 2 16 / (16 : ℝ) ≤ Real.pi / 8 := by linarith
    linarith [Real.pi_pos]

end Papers.arxiv_2210_00656
