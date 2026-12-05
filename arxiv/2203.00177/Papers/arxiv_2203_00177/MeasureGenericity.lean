module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lloyd Nesbitt, "Leveraging the Cayley
   Hamilton Theorem for Efficiently Solving the Jordan Canonical Form Problem",
   arXiv:2203.00177, https://arxiv.org/abs/2203.00177. Original paper copyright (c) 2022 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2203_00177.SpectralProjection
public import Mathlib.MeasureTheory.Measure.Lebesgue.Complex

import PaperLib.LinearAlgebra.JordanNormalForm.Decomposition
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.LinearAlgebra.Eigenspace.Triangularizable

/-!
# Measure-Zero and Probability-One Coordinate Genericity in `ℂ^n`

This module formalizes Theorem 6 and the probabilistic maximal-chain guarantee of Lloyd Nesbitt,
*Leveraging the Cayley Hamilton Theorem for Efficiently Solving the Jordan Canonical Form
Problem* (`arXiv:2203.00177`), under standard Lean axioms:

1. **Nullity of coordinate hyperplanes (`volume_repr_eq_zero_eq_zero`)**: in any `ℂ`-basis
   `{v_1, ..., v_n}` of `Fin n → ℂ`, each coordinate hyperplane `{w | v.repr w i = 0}` is a
   proper `ℝ`-subspace and therefore has Lebesgue volume `0` (`Measure.addHaar_submodule`),
   whence the finite union `{w | ∃ i, v.repr w i = 0}` has Lebesgue volume `0`
   (`volume_exists_repr_eq_zero_eq_zero`).
2. **Probability-`1` non-vanishing coordinates (`prob_forall_repr_ne_zero_eq_one`)**: for every
   probability measure `μ ≪ volume` on `Fin n → ℂ` (instantiated explicitly by the normalized
   unit-ball measure `unitBallProbMeasure n`), `μ {w | ∃ i, v.repr w i = 0} = 0` and
   `μ {w | w ≠ 0 ∧ ∀ i, v.repr w i ≠ 0} = 1` (`0 < n`).
3. **Generic maximal Jordan chains (`prob_isMaximalJordanChain_complementaryCharFactor_eq_one`)**:
   combining the Jordan chain basis of `A.mulVecLin` with Theorem 5 and Theorem 6 shows that
   `complementaryCharFactor A lam j k *ᵥ w` generates a maximal Jordan chain for `lam k` with
   `μ`-probability `1`, illustrated on a concrete non-diagonalizable `3 × 3` complex matrix.

## Main declarations

* `volume_repr_eq_zero_eq_zero`, `volume_exists_repr_eq_zero_eq_zero`,
  `volume_ne_zero_and_exists_repr_eq_zero_eq_zero`, `ae_forall_repr_ne_zero`.
* `prob_exists_repr_eq_zero_eq_zero`, `prob_forall_repr_ne_zero_eq_one`,
  `prob_ne_zero_and_forall_repr_ne_zero_eq_one`.
* `unitBallProbMeasure`, `unitBallProbMeasure_def`, `isProbabilityMeasure_unitBallProbMeasure`,
  `absolutelyContinuous_unitBallProbMeasure`.
* `ae_isMaximalJordanChain_complementaryCharFactor`,
  `prob_isMaximalJordanChain_complementaryCharFactor_eq_one`,
  `maximalJordanChain_fin_three_witness`.

## Source correspondence

Corresponds to `jordPap.tex`:
* Section 4, Step A.1 & Step C.1 (lines 79, 175): almost-sure linear independence and non-zero
  basis coordinates of a random starting vector `w`.
* Section 6, Theorem 6 (lines 238–243): for any basis `{v_1, ..., v_n}` of `V`, the probability
  that a random vector `w = a_1 v_1 + ... + a_n v_n` has `a_i = 0` for any `i` is zero.

## Formalization Notes

None.
-/

@[expose] public section

open scoped Matrix MeasureTheory ENNReal

namespace Papers.arxiv_2203_00177

/-- For any `ℂ`-basis `v` of `Fin n → ℂ` and any coordinate index `i : Fin n`, the coordinate
hyperplane `{w : Fin n → ℂ | v.repr w i = 0}` has Lebesgue volume `0`. -/
theorem volume_repr_eq_zero_eq_zero {n : ℕ} (v : Module.Basis (Fin n) ℂ (Fin n → ℂ))
    (i : Fin n) : MeasureTheory.volume {w : Fin n → ℂ | v.repr w i = 0} = 0 := by
  let S : Submodule ℝ (Fin n → ℂ) := (LinearMap.ker (v.coord i)).restrictScalars ℝ
  have hne_top : S ≠ ⊤ := by
    intro htop
    have hmem : v i ∈ S := htop ▸ Submodule.mem_top
    change v.coord i (v i) = 0 at hmem
    rw [Module.Basis.coord_apply, v.repr_self, Finsupp.single_eq_same] at hmem
    exact one_ne_zero hmem
  have hset : {w : Fin n → ℂ | v.repr w i = 0} = (S : Set (Fin n → ℂ)) := by
    ext w; simp [S, Module.Basis.coord_apply]
  rw [hset]; exact MeasureTheory.Measure.addHaar_submodule MeasureTheory.volume S hne_top

/-- For any `ℂ`-basis `v` of `Fin n → ℂ`, the union of coordinate hyperplanes
`{w : Fin n → ℂ | ∃ i : Fin n, v.repr w i = 0}` has Lebesgue volume `0`. -/
theorem volume_exists_repr_eq_zero_eq_zero {n : ℕ} (v : Module.Basis (Fin n) ℂ (Fin n → ℂ)) :
    MeasureTheory.volume {w : Fin n → ℂ | ∃ i : Fin n, v.repr w i = 0} = 0 := by
  rw [show {w : Fin n → ℂ | ∃ i : Fin n, v.repr w i = 0} =
    ⋃ i : Fin n, {w : Fin n → ℂ | v.repr w i = 0} by ext w; simp]
  exact MeasureTheory.measure_iUnion_null (volume_repr_eq_zero_eq_zero v)

/-- For any `ℂ`-basis `v` of `Fin n → ℂ`, the set of non-zero vectors having at least one zero
basis coordinate has Lebesgue volume `0`. -/
theorem volume_ne_zero_and_exists_repr_eq_zero_eq_zero {n : ℕ}
    (v : Module.Basis (Fin n) ℂ (Fin n → ℂ)) :
    MeasureTheory.volume {w : Fin n → ℂ | w ≠ 0 ∧ ∃ i : Fin n, v.repr w i = 0} = 0 :=
  MeasureTheory.measure_mono_null (fun _ hw ↦ hw.2) (volume_exists_repr_eq_zero_eq_zero v)

/-- With respect to Lebesgue volume on `Fin n → ℂ`, almost every vector has all basis coordinates
non-zero in any `ℂ`-basis `v`. -/
theorem ae_forall_repr_ne_zero {n : ℕ} (v : Module.Basis (Fin n) ℂ (Fin n → ℂ)) :
    ∀ᵐ w ∂(MeasureTheory.volume : MeasureTheory.Measure (Fin n → ℂ)),
      ∀ i : Fin n, v.repr w i ≠ 0 := by
  rw [MeasureTheory.ae_iff, show {w : Fin n → ℂ | ¬ ∀ i : Fin n, v.repr w i ≠ 0} =
    {w : Fin n → ℂ | ∃ i : Fin n, v.repr w i = 0} by ext w; simp]
  exact volume_exists_repr_eq_zero_eq_zero v

private theorem prob_eq_one_of_ae {Ω : Type*} [MeasurableSpace Ω] (μ : MeasureTheory.Measure Ω)
    [MeasureTheory.IsProbabilityMeasure μ] {s : Set Ω} (hs : ∀ᵐ x ∂μ, x ∈ s) : μ s = 1 := by
  have hnull : μ sᶜ = 0 := MeasureTheory.ae_iff.mp hs
  apply le_antisymm MeasureTheory.prob_le_one
  calc
    (1 : ℝ≥0∞) = μ Set.univ := MeasureTheory.measure_univ.symm
    _ = μ (s ∪ sᶜ) := by rw [Set.union_compl_self]
    _ ≤ μ s + μ sᶜ := MeasureTheory.measure_union_le s sᶜ
    _ = μ s := by rw [hnull, add_zero]

/-- Under any measure `μ ≪ volume` on `Fin n → ℂ`, `{w | ∃ i, v.repr w i = 0}` has measure `0`. -/
theorem prob_exists_repr_eq_zero_eq_zero {n : ℕ} (v : Module.Basis (Fin n) ℂ (Fin n → ℂ))
    (μ : MeasureTheory.Measure (Fin n → ℂ))
    (habs : μ ≪ MeasureTheory.volume) : μ {w : Fin n → ℂ | ∃ i : Fin n, v.repr w i = 0} = 0 :=
  habs (volume_exists_repr_eq_zero_eq_zero v)

/-- Under any probability measure `μ ≪ volume` on `Fin n → ℂ`, `{w | ∀ i, v.repr w i ≠ 0}` has
probability `1`. -/
theorem prob_forall_repr_ne_zero_eq_one {n : ℕ} (v : Module.Basis (Fin n) ℂ (Fin n → ℂ))
    (μ : MeasureTheory.Measure (Fin n → ℂ)) [MeasureTheory.IsProbabilityMeasure μ]
    (habs : μ ≪ MeasureTheory.volume) : μ {w : Fin n → ℂ | ∀ i : Fin n, v.repr w i ≠ 0} = 1 :=
  prob_eq_one_of_ae μ (habs.ae_le (ae_forall_repr_ne_zero v))

/-- For `0 < n` and any probability measure `μ ≪ volume` on `Fin n → ℂ`,
`{w | w ≠ 0 ∧ ∀ i, v.repr w i ≠ 0}` has probability `1`. -/
theorem prob_ne_zero_and_forall_repr_ne_zero_eq_one {n : ℕ} (hn : 0 < n)
    (v : Module.Basis (Fin n) ℂ (Fin n → ℂ))
    (μ : MeasureTheory.Measure (Fin n → ℂ)) [MeasureTheory.IsProbabilityMeasure μ]
    (habs : μ ≪ MeasureTheory.volume) :
    μ {w : Fin n → ℂ | w ≠ 0 ∧ ∀ i : Fin n, v.repr w i ≠ 0} = 1 := by
  rw [show {w : Fin n → ℂ | w ≠ 0 ∧ ∀ i : Fin n, v.repr w i ≠ 0} =
    {w : Fin n → ℂ | ∀ i : Fin n, v.repr w i ≠ 0} by
    ext w; refine ⟨fun hw ↦ hw.2, fun hw ↦ ⟨fun h0 ↦ hw ⟨0, hn⟩ (by simp [h0]), hw⟩⟩]
  exact prob_forall_repr_ne_zero_eq_one v μ habs

/-- Normalized Lebesgue restriction to the open unit ball `Metric.ball (0 : Fin n → ℂ) 1`,
providing a canonical probability measure on `Fin n → ℂ` absolutely continuous with respect to
`MeasureTheory.volume` for every dimension `n : ℕ`. -/
noncomputable def unitBallProbMeasure (n : ℕ) : MeasureTheory.Measure (Fin n → ℂ) :=
  (MeasureTheory.volume (Metric.ball (0 : Fin n → ℂ) 1))⁻¹ •
    MeasureTheory.volume.restrict (Metric.ball (0 : Fin n → ℂ) 1)

/-- Definitional expansion of `unitBallProbMeasure`. -/
theorem unitBallProbMeasure_def (n : ℕ) :
    unitBallProbMeasure n = (MeasureTheory.volume (Metric.ball (0 : Fin n → ℂ) 1))⁻¹ •
      MeasureTheory.volume.restrict (Metric.ball (0 : Fin n → ℂ) 1) := by rfl

/-- `unitBallProbMeasure n` is a genuine probability measure on `Fin n → ℂ` for every `n : ℕ`. -/
instance isProbabilityMeasure_unitBallProbMeasure (n : ℕ) :
    MeasureTheory.IsProbabilityMeasure (unitBallProbMeasure n) where
  measure_univ := by
    let B : Set (Fin n → ℂ) := Metric.ball (0 : Fin n → ℂ) 1
    have hpos : 0 < MeasureTheory.volume B :=
      Metric.isOpen_ball.measure_pos MeasureTheory.volume ⟨0, Metric.mem_ball_self zero_lt_one⟩
    have htop : MeasureTheory.volume B < ⊤ := MeasureTheory.measure_ball_lt_top
    rw [unitBallProbMeasure_def, FunLike.coe_smul, Pi.smul_apply,
      MeasureTheory.Measure.restrict_apply_univ, smul_eq_mul,
      ENNReal.inv_mul_cancel hpos.ne' htop.ne]

/-- `unitBallProbMeasure n` is absolutely continuous with respect to `MeasureTheory.volume`. -/
theorem absolutelyContinuous_unitBallProbMeasure (n : ℕ) :
    unitBallProbMeasure n ≪ MeasureTheory.volume := by
  refine MeasureTheory.Measure.AbsolutelyContinuous.mk fun s hs_meas hs ↦ ?_
  rw [unitBallProbMeasure_def, FunLike.coe_smul, Pi.smul_apply,
    MeasureTheory.Measure.restrict_apply hs_meas,
    MeasureTheory.measure_mono_null Set.inter_subset_left hs, smul_zero]

/-- **Generic Maximal Jordan Chain Theorem (Lebesgue almost-everywhere form)**: for any complex
matrix `A : Matrix (Fin n) (Fin n) ℂ`, injective family `lam : Fin m → ℂ` covering all eigenvalues
of `A`, algebraic multiplicities `j i = finrank ℂ (maxGenEigenspace (lam i))`, and index `k` with
`Module.End.HasEigenvalue A.mulVecLin (lam k)`, there exists `r : ℕ` such that for `volume`-almost
every `w : Fin n → ℂ`, `complementaryCharFactor A lam j k *ᵥ w` generates a maximal Jordan chain
of index `r` (length `r + 1`) for `lam k`. -/
theorem ae_isMaximalJordanChain_complementaryCharFactor {n m : ℕ}
    (A : Matrix (Fin n) (Fin n) ℂ) {lam : Fin m → ℂ} {j : Fin m → ℕ}
    (hlam_inj : Function.Injective lam)
    (hlam_eig : ∀ μ : ℂ, Module.End.HasEigenvalue A.mulVecLin μ → ∃ i, lam i = μ)
    (hj : ∀ i : Fin m, j i = Module.finrank ℂ (Module.End.maxGenEigenspace A.mulVecLin (lam i)))
    (k : Fin m) (hk : Module.End.HasEigenvalue A.mulVecLin (lam k)) :
    ∃ r : ℕ, ∀ᵐ w ∂(MeasureTheory.volume : MeasureTheory.Measure (Fin n → ℂ)),
      IsMaximalJordanChain A (lam k) (complementaryCharFactor A lam j k *ᵥ w) r := by
  classical
  let f : Module.End ℂ (Fin n → ℂ) := A.mulVecLin
  let W : Fin m → Submodule ℂ (Fin n → ℂ) := fun i ↦ f.maxGenEigenspace (lam i)
  have hds : DirectSum.IsInternal W :=
    directSum_isInternal_maxGenEigenspace_of_iSup_eq_top A
      (Module.End.iSup_maxGenEigenspace_eq_top f) hlam_inj hlam_eig
  have hmap (i : Fin m) :
      ∀ x ∈ W i, (f - algebraMap ℂ (Module.End ℂ (Fin n → ℂ)) (lam i)) x ∈ W i :=
    fun _ hx ↦ Module.End.mapsTo_maxGenEigenspace_of_comm
      (Algebra.mul_sub_algebraMap_commutes f (lam i)) (lam i) hx
  have hnil (i : Fin m) :
      IsNilpotent ((f - algebraMap ℂ (Module.End ℂ (Fin n → ℂ)) (lam i)).restrict (hmap i)) :=
    Module.End.isNilpotent_restrict_maxGenEigenspace_sub_algebraMap f (lam i)
      (fun _ hx ↦ hmap i _ hx)
  let ι : Fin m → Type := fun i ↦ (Module.End.exists_jordanChainBasis (hnil i)).choose
  let instF : ∀ i : Fin m, Fintype (ι i) :=
    fun i ↦ (Module.End.exists_jordanChainBasis (hnil i)).choose_spec.choose
  let c : ∀ i : Fin m,
      Module.End.JordanChainBasis
        ((f - algebraMap ℂ (Module.End ℂ (Fin n → ℂ)) (lam i)).restrict (hmap i)) (ι i) :=
    fun i ↦ Classical.choice (Module.End.exists_jordanChainBasis (hnil i)).choose_spec.choose_spec
  have hpos_wk : 0 < Module.finrank ℂ (W k) :=
    (Module.End.pos_finrank_genEigenspace_of_hasEigenvalue hk zero_lt_one).trans_le
      (Submodule.finrank_mono (f.genEigenspace_le_maximal (lam k) 1))
  have hne_univ : (Finset.univ : Finset (ι k)).Nonempty := by
    rw [Finset.nonempty_iff_ne_empty]; intro hemp
    have hsum := (c k).finrank_eq_sum_len; rw [hemp, Finset.sum_empty] at hsum; omega
  obtain ⟨i_max, _, hmax_univ⟩ := Finset.exists_max_image Finset.univ (c k).len hne_univ
  have hmax : ∀ idx : ι k, (c k).len idx ≤ (c k).len i_max :=
    fun idx ↦ hmax_univ idx (Finset.mem_univ idx)
  let b₀ : Module.Basis (Σ i : Fin m, Σ idx : ι i, Fin ((c i).len idx)) ℂ (Fin n → ℂ) :=
    hds.collectedBasis fun i ↦ (c i).basis
  have hcard : Fintype.card (Σ i : Fin m, Σ idx : ι i, Fin ((c i).len idx)) = n := by
    have hfin := Module.finrank_eq_card_basis b₀; rwa [Module.finrank_fin_fun, eq_comm] at hfin
  let e : (Σ i : Fin m, Σ idx : ι i, Fin ((c i).len idx)) ≃ Fin n := Fintype.equivFinOfCardEq hcard
  let b : Module.Basis (Fin n) ℂ (Fin n → ℂ) := b₀.reindex e
  refine ⟨(c k).len i_max - 1, ?_⟩
  filter_upwards [ae_forall_repr_ne_zero b] with w hw
  let d := (LinearEquiv.ofBijective (DirectSum.coeLinearMap W) hds).symm w
  have hw_sum : w = ∑ i : Fin m, (d i : Fin n → ℂ) := by
    have hcoe : DirectSum.coeLinearMap W d = w :=
      (LinearEquiv.ofBijective (DirectSum.coeLinearMap W) hds).apply_symm_apply w
    rw [← hcoe, DirectSum.coeLinearMap_eq_dfinsuppSum, DFinsupp.sum_eq_sum_fintype] <;> simp
  rw [hw_sum]
  refine isMaximalJordanChain_complementaryCharFactor_of_coord_ne_zero hds (fun i ↦ (hj i).symm) k
    (c k) hmax (fun i ↦ (d i).2) ?_
  let p₀ : Σ idx : ι k, Fin ((c k).len idx) := ⟨i_max, ⟨0, (c k).len_pos i_max⟩⟩
  have hcoord_eq : b.repr w (e ⟨k, p₀⟩) = (c k).basis.repr (d k) p₀ := by
    have hb : b.repr w (e ⟨k, p₀⟩) = b₀.coord ⟨k, p₀⟩ w := by simp [b]
    rw [hb, hw_sum, map_sum, Finset.sum_eq_single k]
    · rw [Module.Basis.coord_apply]
      exact hds.collectedBasis_repr_of_mem (fun i ↦ (c i).basis) (d k).2
    · intro i _ hik; rw [Module.Basis.coord_apply]
      exact hds.collectedBasis_repr_of_mem_ne (fun idx ↦ (c idx).basis) hik (d i).2
    · exact fun hmem ↦ False.elim (hmem (Finset.mem_univ k))
  change (c k).basis.repr (d k) p₀ ≠ 0
  rw [← hcoord_eq]; exact hw (e ⟨k, p₀⟩)

/-- **Generic Maximal Jordan Chain Theorem (probability-`1` form)**: under any probability measure
`μ` on `Fin n → ℂ` absolutely continuous with respect to `MeasureTheory.volume` (such as
`unitBallProbMeasure n`), `complementaryCharFactor A lam j k *ᵥ w` generates a maximal Jordan chain
for `lam k` with `μ`-probability `1`. -/
theorem prob_isMaximalJordanChain_complementaryCharFactor_eq_one {n m : ℕ}
    (A : Matrix (Fin n) (Fin n) ℂ) {lam : Fin m → ℂ} {j : Fin m → ℕ}
    (hlam_inj : Function.Injective lam)
    (hlam_eig : ∀ μ : ℂ, Module.End.HasEigenvalue A.mulVecLin μ → ∃ i, lam i = μ)
    (hj : ∀ i : Fin m, j i = Module.finrank ℂ (Module.End.maxGenEigenspace A.mulVecLin (lam i)))
    (k : Fin m) (hk : Module.End.HasEigenvalue A.mulVecLin (lam k))
    (μ : MeasureTheory.Measure (Fin n → ℂ)) [MeasureTheory.IsProbabilityMeasure μ]
    (habs : μ ≪ MeasureTheory.volume) :
    ∃ r : ℕ, μ {w : Fin n → ℂ |
      IsMaximalJordanChain A (lam k) (complementaryCharFactor A lam j k *ᵥ w) r} = 1 := by
  obtain ⟨r, hae⟩ := ae_isMaximalJordanChain_complementaryCharFactor A hlam_inj hlam_eig hj k hk
  exact ⟨r, prob_eq_one_of_ae μ (habs.ae_le hae)⟩

/-- Concrete non-diagonalizable `3 × 3` complex benchmark witness: on
`A = Matrix.jordanNormalMatrix ![2, 1] ![3, 2] _`, `w = ![1, 1, 1]` produces a maximal Jordan chain
of length `2` (`r = 1`) for eigenvalue `3` via `complementaryCharFactor`, and
`unitBallProbMeasure 3` assigns probability `1` to vectors generating a maximal chain for `3`. -/
theorem maximalJordanChain_fin_three_witness :
    let r_blk : Fin 2 → ℕ := ![2, 1]
    let μ_blk : Fin 2 → ℂ := ![3, 2]
    let hsum : ∑ i, r_blk i = 3 := by decide
    let A : Matrix (Fin 3) (Fin 3) ℂ := Matrix.jordanNormalMatrix r_blk μ_blk hsum
    IsMaximalJordanChain A 3 (complementaryCharFactor A ![3, 2] ![2, 1] 0 *ᵥ ![1, 1, 1]) 1 ∧
      ∃ r : ℕ, unitBallProbMeasure 3 {u : Fin 3 → ℂ |
        IsMaximalJordanChain A 3 (complementaryCharFactor A ![3, 2] ![2, 1] 0 *ᵥ u) r} = 1 := by
  intro r_blk μ_blk hsum A
  let lam : Fin 2 → ℂ := ![3, 2]
  let j : Fin 2 → ℕ := ![2, 1]
  have hr_pos : ∀ i : Fin 2, 0 < r_blk i := fun i ↦ by fin_cases i <;> decide
  have hlam_inj : Function.Injective lam := by
    intro i₁ i₂ h; fin_cases i₁ <;> fin_cases i₂ <;> simp [lam] at h ⊢
  have hlam_eig : ∀ μ : ℂ, Module.End.HasEigenvalue A.mulVecLin μ → ∃ i : Fin 2, lam i = μ :=
    fun μ hμ ↦ (Matrix.hasEigenvalue_jordanNormalMatrix_iff r_blk μ_blk hsum hr_pos μ).mp hμ
  have hj : ∀ i : Fin 2,
      j i = Module.finrank ℂ (Module.End.maxGenEigenspace A.mulVecLin (lam i)) := by
    classical
    intro i
    have hmax := Module.End.maxGenEigenspace_eq_genEigenspace_finrank
      (A.mulVecLin : Module.End ℂ (Fin 3 → ℂ)) (lam i)
    rw [Module.finrank_fin_fun] at hmax
    have hker : Module.End.genEigenspace A.mulVecLin (lam i) ((3 : ℕ) : ℕ∞) =
        LinearMap.ker (((A - algebraMap ℂ (Matrix (Fin 3) (Fin 3) ℂ) (lam i)) ^ 3).mulVecLin) := by
      ext v; rw [mem_genEigenspace_mulVecLin_iff, LinearMap.mem_ker]; rfl
    rw [hmax, hker, Matrix.finrank_ker_jordanNormalMatrix_sub_pow r_blk μ_blk hsum (lam i) 3,
      Finset.sum_filter, Fin.sum_univ_two]
    fin_cases i <;> norm_num [lam, μ_blk, r_blk, j]
  have hk3 : Module.End.HasEigenvalue A.mulVecLin (lam 0) :=
    (Matrix.hasEigenvalue_jordanNormalMatrix_iff r_blk μ_blk hsum hr_pos (lam 0)).mpr ⟨0, rfl⟩
  refine ⟨?_, prob_isMaximalJordanChain_complementaryCharFactor_eq_one A hlam_inj hlam_eig hj 0
    hk3 (unitBallProbMeasure 3) (absolutelyContinuous_unitBallProbMeasure 3)⟩
  have h0 : (0 : Fin 3) = Fin.cast hsum (finSigmaFinEquiv ⟨0, ⟨0, by decide⟩⟩) := by decide
  have h1 : (1 : Fin 3) = Fin.cast hsum (finSigmaFinEquiv ⟨0, ⟨1, by decide⟩⟩) := by decide
  have h2 : (2 : Fin 3) = Fin.cast hsum (finSigmaFinEquiv ⟨1, ⟨0, by decide⟩⟩) := by decide
  have htri : A.IsUpperTriangular := Matrix.isUpperTriangular_jordanNormalMatrix r_blk μ_blk hsum
  have hA_eq : A = !![3, 1, 0; 0, 3, 0; 0, 0, 2] := by
    let hs := Matrix.jordanNormalMatrix_apply_same r_blk μ_blk hsum
    ext r c; fin_cases r <;> fin_cases c <;> dsimp
    · rw [h0]; exact (hs 0 _ _).trans (by simp [μ_blk])
    · rw [h0, h1]; exact (hs 0 _ _).trans (by simp)
    · rw [h0, h2]; exact Matrix.jordanNormalMatrix_apply_ne r_blk μ_blk hsum (by decide) _ _
    · exact htri (by decide)
    · rw [h1]; exact (hs 0 _ _).trans (by simp [μ_blk])
    · rw [h1, h2]; exact Matrix.jordanNormalMatrix_apply_ne r_blk μ_blk hsum (by decide) _ _
    · exact htri (by decide)
    · exact htri (by decide)
    · conv_lhs => rw [h2]
      exact (hs 1 _ _).trans (by simp [μ_blk])
  have hB : complementaryCharFactor A lam j 0 = A - algebraMap ℂ (Matrix (Fin 3) (Fin 3) ℂ) 2 := by
    rw [complementaryCharFactor_eq_list_prod, show (List.finRange 2).erase (0 : Fin 2) = [1]
      by decide]; simp [lam, j]
  let g₀ : Fin 3 → ℂ := complementaryCharFactor A lam j 0 *ᵥ ![1, 1, 1]
  have hg₀ : g₀ = ![2, 1, 0] := by
    dsimp [g₀]; rw [hB, hA_eq]; ext idx
    fin_cases idx <;> simp [Matrix.mulVec, dotProduct, Fin.sum_univ_three,
      Matrix.algebraMap_matrix_apply] <;> norm_num
  have hstab2 : Module.End.genEigenspace A.mulVecLin 3 ((2 : ℕ) : ℕ∞) =
      Module.End.maxGenEigenspace A.mulVecLin 3 :=
    genEigenspace_eq_maxGenEigenspace_of_finrank_eq A 3 (hj 0).symm
  rw [isMaximalJordanChain_iff, show ((1 : ℕ) : ℕ∞) + 1 = ((2 : ℕ) : ℕ∞) by norm_num, hstab2]
  have hg₀_mem : g₀ ∈ Module.End.maxGenEigenspace A.mulVecLin 3 := by
    rw [← hstab2, mem_genEigenspace_mulVecLin_iff, sq, ← Matrix.mulVec_mulVec, hg₀, hA_eq]
    ext idx; fin_cases idx <;>
      simp [Matrix.mulVec, dotProduct, Fin.sum_univ_three, Matrix.algebraMap_matrix_apply]
  have hg₀_not : g₀ ∉ Module.End.genEigenspace A.mulVecLin 3 (1 : ℕ) := by
    rw [mem_genEigenspace_mulVecLin_iff, pow_one, hg₀, hA_eq]; intro h0_vec
    have hrow0 := congrFun h0_vec 0
    simp [Matrix.mulVec, dotProduct, Fin.sum_univ_three, Matrix.algebraMap_matrix_apply] at hrow0
  exact ⟨hg₀_mem, hg₀_not, rfl⟩

end Papers.arxiv_2203_00177
