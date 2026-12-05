module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Priyanka Grover, Sushil Singla, "A distance
   formula for tuples of operators", arXiv:2206.01503, https://arxiv.org/abs/2206.01503, DOI:
   https://doi.org/10.1016/j.laa.2022.06.002. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2206_01503.GeneralTuples
public import PaperLib.Analysis.Matrix.BolotnikovRodman

import PaperLib.Analysis.InnerProductSpace.StampfliConvexity
import PaperLib.Analysis.Matrix.TensorSlotRange
import Mathlib.Analysis.Convex.Hull
import Mathlib.Analysis.LocallyConvex.Separation
import Mathlib.Analysis.Matrix.Spectrum
import TauCeti.Analysis.Convex.Caratheodory
import TauCeti.Analysis.Matrix.EuclideanLin

/-!
# Birkhoff–James Orthogonality and Distance Formula for Doubly Commuting Matrices

This module formalizes Section 1 of Priyanka Grover and Sushil Singla, *A distance formula for
tuples of operators* (`arXiv:2206.01503`), proved under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2206_01503.IsZietakDualWitness`,
  `Papers.arxiv_2206_01503.exists_isZietakDualWitness_iff_isBirkhoffJamesOrthogonalToScalars`,
  `Papers.arxiv_2206_01503.isBirkhoffJamesOrthogonalToScalars_iff_zero_mem_convexHull`:
  Theorem 1 together with Ziętak's positive semidefinite dual density
  matrix characterization and its spectral-theorem deduction.
- `Papers.arxiv_2206_01503.normAttainingNumericalRange_matrix_eq_compression`,
  `Papers.arxiv_2206_01503.isBirkhoffJamesOrthogonalToScalars_iff_exists_normAttaining`:
  compression identity `𝒱(A) = W(P A|_E)` and Corollary 2.
- `normAttainingNumericalRange_tensorSlotMatrix`: Lemma 4, `𝒱(A_1, ..., A_d) = ∏_j 𝒱(X_j)`.
- `Papers.arxiv_2206_01503.normAttainingNumericalRange_blockDiagonal'`,
  `normAttainingNumericalRange_eq_convexHull_tensorSlot`: Lemma 5 and Equation (6).
- `convex_normAttainingNumericalRange_of_isDoublyCommuting`: Lemma 3, convexity of `𝒱(A)` and
  `W₀(A)` for doubly commuting matrices.
- `Papers.arxiv_2206_01503.distScalarTuple_sq_eq_supTupleVariance_of_isDoublyCommuting`,
  `Papers.arxiv_2206_01503.exists_unit_tupleVariance_eq_distScalarTuple_sq_of_isDoublyCommuting`,
  `Papers.arxiv_2206_01503.distScalarTuple_sq_eq_supTupleVariance_of_isDoublyCommuting_clm`:
  Theorem 6, variance-distance equality with unit-vector attainment for
  doubly commuting matrix tuples and finite-dimensional Hilbert-space operators.

## Source correspondence

Corresponds to `main.tex` (Section 1):
- Theorem 1 (`\label{orthogonality1}`, `main.tex:111-124`):
  `IsZietakDualWitness`,
  `zero_mem_convexHull_normAttaining_of_isZietakDualWitness`,
  `exists_isZietakDualWitness_iff_isBirkhoffJamesOrthogonalToScalars`,
  `isBirkhoffJamesOrthogonalToScalars_iff_zero_mem_convexHull`.
- Compression (`main.tex:129`) & Corollary 2 (`\label{orthogonality}`, `main.tex:131-132`):
  `normAttainingNumericalRange_matrix_eq_compression`,
  `isBirkhoffJamesOrthogonalToScalars_iff_exists_normAttaining`.
- Lemma 3 (`\label{doubly}`, `main.tex:138-140`):
  `convex_normAttainingNumericalRange_of_isDoublyCommuting`,
  `convex_jointMaximalNumericalRange_of_isDoublyCommuting`.
- Lemma 4 (`\label{lemma2}`, `main.tex:151-181`):
  `normAttainingNumericalRange_tensorSlotMatrix`.
- Lemma 5 (`\label{lemma1}`, `main.tex:182-212`) & Equation (6) (`main.tex:149`):
  `normAttainingNumericalRange_blockDiagonal'`,
  `normAttainingNumericalRange_eq_convexHull_tensorSlot`.
- Theorem 6 (`\label{main thm}`, `main.tex:228-242` & `main.tex:99`):
  `distScalarTuple_sq_eq_supTupleVariance_of_isDoublyCommuting`,
  `exists_unit_tupleVariance_eq_distScalarTuple_sq_of_isDoublyCommuting`,
  `distScalarTuple_sq_eq_supTupleVariance_of_isDoublyCommuting_clm`.

## Formalization Notes

Lemma 3 is proved directly from Lemmas 4–5 and Equation (6) rather than via Chō's false implication
(`W(A)` convex implies `W₀(A)` convex, `main.tex:135`), and `𝒱(A)` is compressed to the maximal
eigenspace `E` rather than ambient `ℂ^n` (`main.tex:129`); see `README.md#formalization-notes`.
-/

public section

namespace Papers.arxiv_2206_01503

open ContinuousLinearMap Filter Set Topology
open scoped InnerProductSpace Matrix ComplexConjugate ComplexOrder Matrix.Norms.L2Operator

/-! ### 1. Rank-One Spectral Decomposition, Ziętak PSD Criterion, and Theorem 1 -/

section RankOneAndSpectral

variable {n : Type*}

/-- `rankOneMatrix x x` is Hermitian. -/
theorem isHermitian_rankOneMatrix_self (x : EuclideanSpace ℂ n) :
    (rankOneMatrix x x).IsHermitian := by
  ext a b
  simp [Matrix.conjTranspose_apply, rankOneMatrix_apply, mul_comm]

/-- Left multiplication of `rankOneMatrix x₁ x₂` by `B` applies `B.toEuclideanCLM` to `x₁`. -/
theorem mul_rankOneMatrix [Fintype n] [DecidableEq n] (B : Matrix n n ℂ)
    (x₁ x₂ : EuclideanSpace ℂ n) :
    B * rankOneMatrix x₁ x₂ = rankOneMatrix (Matrix.toEuclideanCLM (𝕜 := ℂ) B x₁) x₂ := by
  ext a b
  simp only [Matrix.mul_apply, rankOneMatrix_apply, Matrix.toEuclideanCLM_apply_apply,
    Finset.sum_mul]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  ring

/-- `rankOneMatrix x x` is positive semidefinite. -/
theorem posSemidef_rankOneMatrix_self [Finite n] (x : EuclideanSpace ℂ n) :
    (rankOneMatrix x x).PosSemidef := by
  classical
  have := Fintype.ofFinite n
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg (isHermitian_rankOneMatrix_self x) fun y ↦ ?_
  let yL : EuclideanSpace ℂ n := WithLp.toLp 2 y
  have hval : star y ⬝ᵥ (rankOneMatrix x x *ᵥ y) =
      ((‖⟪x, yL⟫_ℂ‖ ^ 2 : ℝ) : ℂ) := by
    have hmul : rankOneMatrix x x *ᵥ y =
        (Matrix.toEuclideanCLM (𝕜 := ℂ) (rankOneMatrix x x) yL).ofLp :=
      rfl
    rw [hmul, toEuclideanCLM_rankOneMatrix_apply]
    simp only [dotProduct, Pi.star_apply, PiLp.smul_apply, smul_eq_mul]
    have hsum : ∑ i : n, star (y i) * (⟪x, yL⟫_ℂ * x i) = ⟪yL, ⟪x, yL⟫_ℂ • x⟫_ℂ := by
      rw [PiLp.inner_apply]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      simp only [RCLike.inner_apply, PiLp.smul_apply, smul_eq_mul]
      change star (y i) * (⟪x, yL⟫_ℂ * x i) = (⟪x, yL⟫_ℂ * x i) * star (yL i)
      ring
    rw [hsum, inner_smul_right, ← inner_conj_symm yL x, Complex.mul_conj', ← Complex.ofReal_pow]
  rw [hval]
  exact Complex.zero_le_real.mpr (sq_nonneg _)

/-- **Spectral decomposition of a positive semidefinite matrix** into rank-one outer products
`s_i • (x_i ⊗̄ x_i)` with `0 ≤ s_i` and orthonormal eigenvectors `x_i`. -/
theorem posSemidef_eq_sum_rankOneMatrix [Fintype n] [DecidableEq n]
    {T : Matrix n n ℂ} (hT : T.PosSemidef) :
    T = ∑ i : n, ((hT.isHermitian.eigenvalues i : ℝ) : ℂ) •
      rankOneMatrix (hT.isHermitian.eigenvectorBasis i) (hT.isHermitian.eigenvectorBasis i) := by
  let b := hT.isHermitian.eigenvectorBasis
  let lam := hT.isHermitian.eigenvalues
  apply (Matrix.toEuclideanCLM (n := n) (𝕜 := ℂ)).injective
  have hsum : Matrix.toEuclideanCLM (𝕜 := ℂ) (∑ i : n, ((lam i : ℝ) : ℂ) •
      rankOneMatrix (b i) (b i)) =
      ∑ i : n, ((lam i : ℝ) : ℂ) •
        Matrix.toEuclideanCLM (𝕜 := ℂ) (rankOneMatrix (b i) (b i)) := by
    rw [map_sum]
    exact Finset.sum_congr rfl fun i _ ↦ map_smul _ _ _
  change Matrix.toEuclideanCLM (𝕜 := ℂ) T = Matrix.toEuclideanCLM (𝕜 := ℂ) _
  rw [hsum]
  ext y : 1
  have hy : y = ∑ i : n, ⟪b i, y⟫_ℂ • b i := (b.sum_repr' y).symm
  conv_lhs => rw [hy, map_sum]
  simp only [map_smul, FunLike.coe_sum, FunLike.coe_smul,
    Finset.sum_apply, Pi.smul_apply, toEuclideanCLM_rankOneMatrix_apply]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have heig : Matrix.toEuclideanCLM (𝕜 := ℂ) T (b i) = ((lam i : ℝ) : ℂ) • b i := by
    ext k
    simpa [Matrix.toEuclideanCLM_apply_apply, RCLike.real_smul_eq_coe_smul] using
      congrFun (hT.isHermitian.mulVec_eigenvectorBasis i) k
  rw [heig, smul_comm]

end RankOneAndSpectral

section Theorem1

variable {ι H : Type*} [Fintype ι] [NormedAddCommGroup H] [InnerProductSpace ℂ H]

private lemma tendsto_finset_sum_nhds_dc {α M : Type*} [TopologicalSpace M] [AddCommMonoid M]
    [ContinuousAdd M] (s : Finset α) {f : α → ℕ → M} {g : α → M}
    (hf : ∀ a ∈ s, Tendsto (f a) atTop (𝓝 (g a))) :
    Tendsto (fun n ↦ ∑ a ∈ s, f a n) atTop (𝓝 (∑ a ∈ s, g a)) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [tendsto_const_nhds]
  | @insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun b hb ↦ hf b (Finset.mem_insert_of_mem hb))

private lemma clm_euclideanSpace_apply_eq_sum_dc [DecidableEq ι]
    (f : EuclideanSpace ℂ ι →L[ℂ] ℂ) (y : EuclideanSpace ℂ ι) :
    f y = ∑ j, f (EuclideanSpace.single j 1) * y j := by
  have hy : y = ∑ j : ι, y j • EuclideanSpace.single j (1 : ℂ) := by
    ext k
    have hk : ∀ v : EuclideanSpace ℂ ι, v k = ⟪EuclideanSpace.single k (1 : ℂ), v⟫_ℂ := fun v ↦ by
      rw [EuclideanSpace.inner_single_left, map_one, one_mul]
    rw [hk, hk, inner_sum]
    simp [inner_smul_right, EuclideanSpace.inner_single_left, PiLp.single_apply]
  conv_lhs => rw [hy]
  rw [map_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [map_smul, smul_eq_mul, mul_comm]

/-- If `(0 : EuclideanSpace ℂ ι) ∈ convexHull ℝ (jointMaximalNumericalRange A)`, then
`IsBirkhoffJamesOrthogonalToScalars A` (`‖A‖ ≤ ‖A - zI‖` for all `z`). -/
theorem isBirkhoffJamesOrthogonalToScalars_of_zero_mem_convexHull (A : ι → H →L[ℂ] H)
    (h0 : (0 : EuclideanSpace ℂ ι) ∈ convexHull ℝ (jointMaximalNumericalRange A)) :
    IsBirkhoffJamesOrthogonalToScalars A := by
  rw [convexHull_eq] at h0
  rcases h0 with ⟨κ, t, c, w, hc_nn, hc_sum, hw_mem, hw_eq⟩
  rw [isBirkhoffJamesOrthogonalToScalars_iff]
  intro z
  have hsingle : ∀ k ∈ t, ‖columnOp A‖ ^ 2 - 2 * RCLike.re (∑ j, z j * conj (w k j)) + ‖z‖ ^ 2 ≤
      ‖columnOp (shiftScalar A z)‖ ^ 2 := fun k hk ↦ by
    obtain ⟨u, hu_unit, hu_norm, hu_inner⟩ := mem_jointMaximalNumericalRange_iff.mp (hw_mem k hk)
    have hre_lim : Tendsto
        (fun n ↦ RCLike.re (∑ j, z j * conj ⟪u n, A j (u n)⟫_ℂ)) atTop
        (𝓝 (RCLike.re (∑ j, z j * conj (w k j)))) := by
      refine (RCLike.continuous_re (K := ℂ)).continuousAt.tendsto.comp ?_
      exact tendsto_finset_sum_nhds_dc Finset.univ fun j _ ↦
        ((continuous_star.continuousAt.tendsto).comp (hu_inner j)).const_mul (z j)
    have hshift_sq : ∀ n : ℕ, ‖columnOp (shiftScalar A z) (u n)‖ ^ 2 =
        ‖columnOp A (u n)‖ ^ 2 - 2 * RCLike.re (∑ j, z j * conj ⟪u n, A j (u n)⟫_ℂ) +
          ‖z‖ ^ 2 := fun n ↦ by
      rw [columnOp_shiftScalar, sub_apply]
      have hns := @norm_sub_sq ℂ _ _ _ _ (columnOp A (u n)) (columnOp (scalarTuple z) (u n))
      have hinner : ⟪columnOp A (u n), columnOp (scalarTuple z) (u n)⟫_ℂ =
          ∑ j, z j * conj ⟪u n, A j (u n)⟫_ℂ := by
        rw [inner_columnOp_apply]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [columnOp_apply, scalarTuple_apply, smul_apply, id_apply, inner_smul_right,
          inner_conj_symm]
      rw [hinner, norm_columnOp_scalarTuple_apply, hu_unit n, mul_one] at hns
      exact hns
    have hlim : Tendsto (fun n ↦ ‖columnOp (shiftScalar A z) (u n)‖ ^ 2) atTop
        (𝓝 (‖columnOp A‖ ^ 2 - 2 * RCLike.re (∑ j, z j * conj (w k j)) + ‖z‖ ^ 2)) :=
      (((hu_norm.pow 2).sub (hre_lim.const_mul 2)).add_const (‖z‖ ^ 2)).congr
        fun n ↦ (hshift_sq n).symm
    refine le_of_tendsto hlim (Filter.Eventually.of_forall fun n ↦ ?_)
    have hop : ‖columnOp (shiftScalar A z) (u n)‖ ≤ ‖columnOp (shiftScalar A z)‖ := by
      simpa [hu_unit n] using (columnOp (shiftScalar A z)).le_opNorm (u n)
    exact pow_le_pow_left₀ (norm_nonneg _) hop 2
  have hsum_bd : ∑ k ∈ t, c k * (‖columnOp A‖ ^ 2 - 2 * RCLike.re (∑ j, z j * conj (w k j)) +
      ‖z‖ ^ 2) ≤ ∑ k ∈ t, c k * ‖columnOp (shiftScalar A z)‖ ^ 2 :=
    Finset.sum_le_sum fun k hk ↦ mul_le_mul_of_nonneg_left (hsingle k hk) (hc_nn k hk)
  have hcross_zero : ∑ k ∈ t, c k * RCLike.re (∑ j, z j * conj (w k j)) = 0 := by
    have h1 : (∑ k ∈ t, c k * RCLike.re (∑ j, z j * conj (w k j))) =
        RCLike.re (∑ j, z j * conj (∑ k ∈ t, (c k : ℂ) * w k j)) := by
      rw [Finset.sum_congr rfl fun k _ ↦ by rw [← RCLike.smul_re], ← map_sum]
      refine congrArg RCLike.re ?_
      simp only [Complex.real_smul, Finset.mul_sum, map_sum, map_mul, Complex.conj_ofReal]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun k _ ↦ ?_
      ring
    have hcenter : ∀ j, ∑ k ∈ t, (c k : ℂ) * w k j = 0 := fun j ↦ by
      have h0 : (t.centerMass c w) j = 0 := by rw [hw_eq]; rfl
      rw [Finset.centerMass, hc_sum, inv_one, one_smul] at h0
      simpa [WithLp.ofLp_sum, Finset.sum_apply, Complex.real_smul] using h0
    rw [h1]
    simp [hcenter]
  have hlhs : ∑ k ∈ t, c k * (‖columnOp A‖ ^ 2 - 2 * RCLike.re (∑ j, z j * conj (w k j)) +
      ‖z‖ ^ 2) = ‖columnOp A‖ ^ 2 + ‖z‖ ^ 2 := by
    simp_rw [mul_add, mul_sub, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.sum_mul,
      hc_sum, one_mul, mul_left_comm _ (2 : ℝ), ← Finset.mul_sum, hcross_zero, mul_zero, sub_zero]
  have hrhs : ∑ k ∈ t, c k * ‖columnOp (shiftScalar A z)‖ ^ 2 =
      ‖columnOp (shiftScalar A z)‖ ^ 2 := by
    rw [← Finset.sum_mul, hc_sum, one_mul]
  rw [hlhs, hrhs] at hsum_bd
  nlinarith [sq_nonneg ‖z‖, norm_nonneg (columnOp A), norm_nonneg (columnOp (shiftScalar A z))]

/-- Converse without convexity of `W₀(A)`: if `A` is Birkhoff–James orthogonal to scalar tuples on a
nontrivial space `H`, then `(0 : EuclideanSpace ℂ ι) ∈ convexHull ℝ (jointMaximalNumericalRange A)`.
-/
theorem zero_mem_convexHull_jointMaximalNumericalRange_of_isBirkhoffJamesOrthogonalToScalars
    [Nontrivial H] {A : ι → H →L[ℂ] H} (hBJ : IsBirkhoffJamesOrthogonalToScalars A) :
    (0 : EuclideanSpace ℂ ι) ∈ convexHull ℝ (jointMaximalNumericalRange A) := by
  classical
  rw [isBirkhoffJamesOrthogonalToScalars_iff] at hBJ
  let K : Set (EuclideanSpace ℂ ι) := convexHull ℝ (jointMaximalNumericalRange A)
  by_contra h0_not_mem
  have hA_pos : 0 < ‖columnOp A‖ := by
    rcases eq_or_lt_of_le (norm_nonneg (columnOp A)) with h0 | hpos
    · exfalso
      obtain ⟨v, hv⟩ := exists_ne (0 : H)
      set x₀ : H := (‖v‖⁻¹ : ℝ) • v
      have hx₀ : ‖x₀‖ = 1 := by simp [x₀, norm_smul, inv_mul_cancel₀ (norm_ne_zero_iff.mpr hv)]
      have hcol_x₀ : ‖columnOp A x₀‖ = 0 := le_antisymm
        (by simpa [hx₀, ← h0] using (columnOp A).le_opNorm x₀) (norm_nonneg _)
      have hmem0 : (0 : EuclideanSpace ℂ ι) ∈ jointMaximalNumericalRange A := by
        refine mem_jointMaximalNumericalRange_iff.mpr
          ⟨fun _ ↦ x₀, fun _ ↦ hx₀, by simp [hcol_x₀, ← h0], fun j ↦ ?_⟩
        have hAj : A j x₀ = 0 := by
          have hsq : ‖A j x₀‖ ^ 2 ≤ 0 := by
            have hsum := norm_columnOp_apply_sq A x₀
            rw [hcol_x₀, zero_pow two_ne_zero] at hsum
            exact (Finset.single_le_sum (fun i _ ↦ sq_nonneg ‖A i x₀‖)
              (Finset.mem_univ j)).trans hsum.symm.le
          exact norm_eq_zero.mp (by nlinarith [norm_nonneg (A j x₀)])
        simp [PiLp.zero_apply, hAj]
      exact h0_not_mem (subset_convexHull ℝ _ hmem0)
    · exact hpos
  have hK_cpt : IsCompact K := (isCompact_jointMaximalNumericalRange A).convexHull
  obtain ⟨f, δ, hf0, hf_gt⟩ := RCLike.geometric_hahn_banach_point_closed (𝕜 := ℂ)
    (convex_convexHull ℝ _) hK_cpt.isClosed h0_not_mem
  rw [map_zero, RCLike.re_to_complex, Complex.zero_re] at hf0
  set u : EuclideanSpace ℂ ι := WithLp.toLp 2 (fun j ↦ f (EuclideanSpace.single j 1))
  obtain ⟨y₀, hy₀⟩ := jointMaximalNumericalRange_nonempty A
  have hy₀_K : y₀ ∈ K := subset_convexHull ℝ _ hy₀
  have hu_ne : u ≠ 0 := by
    intro hu0
    have hgt := hf_gt y₀ hy₀_K
    rw [clm_euclideanSpace_apply_eq_sum_dc f y₀] at hgt
    have hsum0 : ∑ j, f (EuclideanSpace.single j 1) * y₀ j = 0 := by
      refine Finset.sum_eq_zero fun j _ ↦ ?_
      have hj : u j = 0 := by rw [hu0]; rfl
      change f (EuclideanSpace.single j 1) = 0 at hj
      rw [hj, zero_mul]
    rw [hsum0, RCLike.re_to_complex, Complex.zero_re] at hgt
    linarith
  have hu_pos : 0 < ‖u‖ := norm_pos_iff.mpr hu_ne
  set w : EuclideanSpace ℂ ι := (‖u‖⁻¹ : ℝ) • u
  have hw_norm : ‖w‖ = 1 := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hu_pos), inv_mul_cancel₀ hu_pos.ne']
  set τ : ℝ := δ / ‖u‖
  have hτ_pos : 0 < τ := div_pos hf0 hu_pos
  have hsep : ∀ y ∈ K, τ < RCLike.re (∑ j, w j * y j) := fun y hy ↦ by
    have hwy : ∑ j, w j * y j = ((‖u‖⁻¹ : ℝ) : ℂ) * f y := by
      rw [clm_euclideanSpace_apply_eq_sum_dc f y, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      change ((‖u‖⁻¹ : ℝ) • u j) * y j = ((‖u‖⁻¹ : ℝ) : ℂ) * (u j * y j)
      rw [Complex.real_smul, mul_assoc]
    dsimp only [τ]
    rw [hwy, RCLike.re_to_complex, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
      zero_mul, sub_zero, div_eq_inv_mul]
    exact mul_lt_mul_of_pos_left (by simpa [RCLike.re_to_complex] using hf_gt y hy)
      (inv_pos.mpr hu_pos)
  set wc : EuclideanSpace ℂ ι := WithLp.toLp 2 (fun j ↦ conj (w j))
  have hwc_norm : ‖wc‖ = 1 := by
    have hsq : ‖wc‖ ^ 2 = ‖w‖ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      change ‖conj (w j)‖ ^ 2 = ‖w j‖ ^ 2
      rw [RCLike.norm_conj]
    rw [hw_norm, one_pow] at hsq
    nlinarith [norm_nonneg wc]
  have hτ_lt_A : τ < ‖columnOp A‖ := by
    have hinner : ∑ j, w j * y₀ j = ⟪wc, y₀⟫_ℂ := by
      rw [PiLp.inner_apply]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      change w j * y₀ j = y₀ j * conj (conj (w j))
      rw [RingHomCompTriple.comp_apply, RingHom.id_apply, mul_comm]
    have hy₀_norm : ‖y₀‖ ≤ ‖columnOp A‖ := by
      simpa [Metric.mem_closedBall, dist_zero_right] using
        jointMaximalNumericalRange_subset_closedBall A hy₀
    calc τ < RCLike.re (∑ j, w j * y₀ j) := hsep y₀ hy₀_K
      _ = RCLike.re ⟪wc, y₀⟫_ℂ := by rw [hinner]
      _ ≤ ‖⟪wc, y₀⟫_ℂ‖ := RCLike.re_le_norm _
      _ ≤ ‖wc‖ * ‖y₀‖ := norm_inner_le_norm wc y₀
      _ ≤ ‖columnOp A‖ := by rw [hwc_norm, one_mul]; exact hy₀_norm
  set S : Set H := {x : H | ‖x‖ = 1 ∧ RCLike.re (∑ j, w j * ⟪x, A j x⟫_ℂ) ≤ τ / 2}
  have hS_bdd : BddAbove ((fun x ↦ ‖columnOp A x‖) '' S) :=
    ⟨‖columnOp A‖, by rintro _ ⟨x, hx, rfl⟩; simpa [hx.1] using (columnOp A).le_opNorm x⟩
  set η : ℝ := sSup ((fun x ↦ ‖columnOp A x‖) '' S)
  have hη_nonneg : 0 ≤ η := by
    rcases S.eq_empty_or_nonempty with hS_empty | ⟨x₀, hx₀⟩
    · simp [η, hS_empty]
    · exact (norm_nonneg (columnOp A x₀)).trans (le_csSup hS_bdd ⟨x₀, hx₀, rfl⟩)
  have hη_lt : η < ‖columnOp A‖ := by
    rcases S.eq_empty_or_nonempty with hS_empty | hS_ne
    · simpa [η, hS_empty] using hA_pos
    · have hη_le : η ≤ ‖columnOp A‖ := csSup_le (hS_ne.image _) <| by
        rintro _ ⟨x, hx, rfl⟩; simpa [hx.1] using (columnOp A).le_opNorm x
      refine lt_of_le_of_ne hη_le fun hη_eq ↦ ?_
      have hex : ∀ n : ℕ, ∃ v : H, v ∈ S ∧
          ‖columnOp A‖ - 1 / ((n : ℝ) + 1) < ‖columnOp A v‖ := by
        intro n
        have hlt : η - 1 / ((n : ℝ) + 1) < η := sub_lt_self _ (by positivity)
        obtain ⟨r, ⟨v, hv, rfl⟩, hr⟩ := exists_lt_of_lt_csSup (hS_ne.image _) hlt
        dsimp only at hr; rw [hη_eq] at hr; exact ⟨v, hv, hr⟩
      choose v hv_mem hv_gt using hex
      have hv_norm : Tendsto (fun n ↦ ‖columnOp A (v n)‖) atTop (𝓝 ‖columnOp A‖) := by
        have hlow : Tendsto (fun n : ℕ ↦ ‖columnOp A‖ - 1 / ((n : ℝ) + 1)) atTop
            (𝓝 ‖columnOp A‖) := by
          simpa using (tendsto_const_nhds (x := ‖columnOp A‖)).sub
            tendsto_one_div_add_atTop_nhds_zero_nat
        exact tendsto_of_tendsto_of_tendsto_of_le_of_le hlow tendsto_const_nhds
          (fun n ↦ (hv_gt n).le)
          (fun n ↦ by simpa [(hv_mem n).1] using (columnOp A).le_opNorm (v n))
      set q : ℕ → EuclideanSpace ℂ ι :=
        fun n ↦ WithLp.toLp 2 (fun j ↦ ⟪v n, A j (v n)⟫_ℂ)
      have hq_ball : ∀ n, q n ∈ Metric.closedBall (0 : EuclideanSpace ℂ ι) ‖columnOp A‖ :=
        fun n ↦ jointNumericalRange_subset_closedBall A
          (mem_jointNumericalRange_iff.mpr ⟨v n, (hv_mem n).1, fun _ ↦ rfl⟩)
      obtain ⟨z₀, -, φ, hφ, hφ_lim⟩ :=
        (isCompact_closedBall (0 : EuclideanSpace ℂ ι) ‖columnOp A‖).tendsto_subseq hq_ball
      have hφ_coord : ∀ j, Tendsto (fun m ↦ ⟪v (φ m), A j (v (φ m))⟫_ℂ) atTop (𝓝 (z₀ j)) :=
        fun j ↦ (PiLp.continuous_apply 2 _ j).continuousAt.tendsto.comp hφ_lim
      have hz₀_mem : z₀ ∈ K := subset_convexHull ℝ _ <| mem_jointMaximalNumericalRange_iff.mpr
        ⟨v ∘ φ, fun m ↦ (hv_mem (φ m)).1, hv_norm.comp hφ.tendsto_atTop, hφ_coord⟩
      have hre_lim : Tendsto
          (fun m ↦ RCLike.re (∑ j, w j * ⟪v (φ m), A j (v (φ m))⟫_ℂ)) atTop
          (𝓝 (RCLike.re (∑ j, w j * z₀ j))) :=
        (RCLike.continuous_re (K := ℂ)).continuousAt.tendsto.comp
          (tendsto_finset_sum_nhds_dc Finset.univ fun j _ ↦ (hφ_coord j).const_mul (w j))
      have hle_half : RCLike.re (∑ j, w j * z₀ j) ≤ τ / 2 :=
        le_of_tendsto hre_lim (Filter.Eventually.of_forall fun m ↦ (hv_mem (φ m)).2)
      linarith [hsep z₀ hz₀_mem]
  set μ : ℝ := min (τ / 2) ((‖columnOp A‖ - η) / 2)
  have hμ_pos : 0 < μ := lt_min (half_pos hτ_pos) (half_pos (sub_pos.mpr hη_lt))
  have hμ_le_τ : μ ≤ τ / 2 := min_le_left _ _
  have hμ_le_gap : μ ≤ (‖columnOp A‖ - η) / 2 := min_le_right _ _
  have hμ_lt_A : μ < ‖columnOp A‖ := by linarith
  set w₀ : EuclideanSpace ℂ ι := μ • wc
  have hw₀_norm : ‖w₀‖ = μ := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos hμ_pos, hwc_norm, mul_one]
  set M : ℝ := max (η + μ) (Real.sqrt (‖columnOp A‖ ^ 2 - μ ^ 2))
  have hM_nonneg : 0 ≤ M := le_max_of_le_left (by linarith)
  have hM_lt : M < ‖columnOp A‖ := by
    refine max_lt (by linarith) ?_
    have hpos : 0 < ‖columnOp A‖ ^ 2 - μ ^ 2 := by nlinarith [hA_pos, hμ_pos, hμ_lt_A]
    have hlt : ‖columnOp A‖ ^ 2 - μ ^ 2 < ‖columnOp A‖ ^ 2 := by nlinarith [hμ_pos]
    calc Real.sqrt (‖columnOp A‖ ^ 2 - μ ^ 2) < Real.sqrt (‖columnOp A‖ ^ 2) :=
          Real.sqrt_lt_sqrt hpos.le hlt
      _ = ‖columnOp A‖ := Real.sqrt_sq (norm_nonneg (columnOp A))
  have hunit_bd : ∀ x : H, ‖x‖ = 1 → ‖columnOp (shiftScalar A w₀) x‖ ≤ M := fun x hx ↦ by
    by_cases hxS : x ∈ S
    · have hx_le_η : ‖columnOp A x‖ ≤ η := le_csSup hS_bdd ⟨x, hxS, rfl⟩
      calc ‖columnOp (shiftScalar A w₀) x‖
          = ‖columnOp A x - columnOp (scalarTuple w₀) x‖ := by rw [columnOp_shiftScalar, sub_apply]
        _ ≤ ‖columnOp A x‖ + ‖columnOp (scalarTuple w₀) x‖ := norm_sub_le _ _
        _ = ‖columnOp A x‖ + μ := by rw [norm_columnOp_scalarTuple_apply, hx, mul_one, hw₀_norm]
        _ ≤ η + μ := by linarith
        _ ≤ M := le_max_left _ _
    · have hx_gt : τ / 2 < RCLike.re (∑ j, w j * ⟪x, A j x⟫_ℂ) := by
        by_contra hle; exact hxS ⟨hx, not_lt.mp hle⟩
      have hsq : ‖columnOp (shiftScalar A w₀) x‖ ^ 2 ≤ ‖columnOp A‖ ^ 2 - μ ^ 2 := by
        rw [columnOp_shiftScalar, sub_apply]
        have hns := @norm_sub_sq ℂ _ _ _ _ (columnOp A x) (columnOp (scalarTuple w₀) x)
        have hinner : RCLike.re ⟪columnOp A x, columnOp (scalarTuple w₀) x⟫_ℂ =
            μ * RCLike.re (∑ j, w j * ⟪x, A j x⟫_ℂ) := by
          rw [inner_columnOp_apply]
          have hsum : ∑ j, ⟪A j x, columnOp (scalarTuple w₀) x j⟫_ℂ =
              (μ : ℂ) * conj (∑ j, w j * ⟪x, A j x⟫_ℂ) := by
            rw [map_sum, Finset.mul_sum]
            refine Finset.sum_congr rfl fun j _ ↦ ?_
            rw [columnOp_apply, scalarTuple_apply, smul_apply, id_apply, inner_smul_right]
            have hw₀j : w₀ j = (μ : ℂ) * conj (w j) := by
              change (μ • wc) j = _; rw [PiLp.smul_apply, Complex.real_smul]
            rw [hw₀j, mul_assoc]
            refine congrArg ((μ : ℂ) * ·) ?_
            rw [map_mul, inner_conj_symm]
          rw [hsum, RCLike.re_to_complex, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
            zero_mul, sub_zero, Complex.conj_re, RCLike.re_to_complex]
        have hop_x : ‖columnOp A x‖ ^ 2 ≤ ‖columnOp A‖ ^ 2 := by
          have h := (columnOp A).le_opNorm x; rw [hx, mul_one] at h
          exact pow_le_pow_left₀ (norm_nonneg _) h 2
        rw [hinner, norm_columnOp_scalarTuple_apply, hx, mul_one, hw₀_norm] at hns
        nlinarith
      exact (Real.le_sqrt_of_sq_le hsq).trans (le_max_right _ _)
  have hop_le : ‖columnOp (shiftScalar A w₀)‖ ≤ M := by
    refine opNorm_le_bound _ hM_nonneg fun y ↦ ?_
    by_cases hy : y = 0
    · simp [hy]
    · have hy_pos : 0 < ‖y‖ := norm_pos_iff.mpr hy
      set u₀ : H := ((‖y‖ : ℂ)⁻¹) • y
      have hu₀ : ‖u₀‖ = 1 := by
        rw [norm_smul, norm_inv, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hy_pos,
          inv_mul_cancel₀ hy_pos.ne']
      have hbd := hunit_bd u₀ hu₀
      dsimp only [u₀] at hbd
      rw [map_smul, norm_smul, norm_inv, Complex.norm_real, Real.norm_eq_abs,
        abs_of_pos hy_pos] at hbd
      exact ((inv_mul_le_iff₀ hy_pos).mp hbd).trans_eq (mul_comm _ _)
  linarith [hBJ w₀]

/-- **Theorem 1 (general finite-dimensional operator form)**: for any operator tuple on a
nontrivial finite-dimensional complex Hilbert space, Birkhoff–James orthogonality to scalar tuples
holds if and only if `(0 : EuclideanSpace ℂ ι) ∈ convexHull ℝ (normAttainingNumericalRange A)`. -/
theorem isBirkhoffJamesOrthogonalToScalars_iff_zero_mem_convexHull [CompleteSpace H]
    [FiniteDimensional ℂ H] [Nontrivial H] (A : ι → H →L[ℂ] H) :
    IsBirkhoffJamesOrthogonalToScalars A ↔
      (0 : EuclideanSpace ℂ ι) ∈ convexHull ℝ (normAttainingNumericalRange A) := by
  rw [normAttainingNumericalRange_eq_jointMaximalNumericalRange]
  exact ⟨zero_mem_convexHull_jointMaximalNumericalRange_of_isBirkhoffJamesOrthogonalToScalars,
    isBirkhoffJamesOrthogonalToScalars_of_zero_mem_convexHull A⟩

end Theorem1

section ZietakMatrix

variable {ι n : Type*} [Fintype ι] [Fintype n] [DecidableEq n]

/-- **Ziętak's positive semidefinite dual witness** (`main.tex:114`): a PSD matrix `T` with
`T.trace = 1`, `(∑ j, (A j)ᴴ * A j) * T = ‖A‖² • T`, and `tr((∑ j, (A j)ᴴ * (z_j I)) * T) = 0`
for all `z : EuclideanSpace ℂ ι`. -/
def IsZietakDualWitness (A : ι → Matrix n n ℂ) (T : Matrix n n ℂ) : Prop :=
  T.PosSemidef ∧ T.trace = 1 ∧
    (∑ j, (A j)ᴴ * A j) * T = ((‖columnOp (matrixTupleCLM A)‖ ^ 2 : ℝ) : ℂ) • T ∧
    ∀ z : EuclideanSpace ℂ ι,
      (∑ j, (A j)ᴴ * ((z j) • (1 : Matrix n n ℂ)) * T).trace = 0

/-- Spectral-theorem step of Theorem 1 (`main.tex:114-124`): any `IsZietakDualWitness A T`
decomposes into rank-one eigenspace terms yielding `0 ∈ convexHull ℝ (𝒱(matrixTupleCLM A))`. -/
theorem zero_mem_convexHull_normAttaining_of_isZietakDualWitness
    {A : ι → Matrix n n ℂ} {T : Matrix n n ℂ} (hT : IsZietakDualWitness A T) :
    (0 : EuclideanSpace ℂ ι) ∈ convexHull ℝ (normAttainingNumericalRange (matrixTupleCLM A)) := by
  classical
  rcases hT with ⟨hpsd, htr, heigT, hzeroT⟩
  let x := hpsd.isHermitian.eigenvectorBasis
  let s := hpsd.isHermitian.eigenvalues
  have hT_eq : T = ∑ i : n, ((s i : ℝ) : ℂ) • rankOneMatrix (x i) (x i) :=
    posSemidef_eq_sum_rankOneMatrix hpsd
  have hs_nn : ∀ i : n, 0 ≤ s i := hpsd.eigenvalues_nonneg
  have hs_sum : ∑ i : n, s i = 1 := by
    have htrC : ∑ i : n, (s i : ℂ) = 1 := by
      simpa [hT_eq, Matrix.trace_sum, Matrix.trace_smul, smul_eq_mul, trace_rankOneMatrix,
        x.orthonormal.1] using htr
    exact_mod_cast htrC
  let B := matrixTupleCLM A
  have hsum_adj_clm : Matrix.toEuclideanCLM (𝕜 := ℂ) (∑ j, (A j)ᴴ * A j) =
      ∑ j, (B j).adjoint ∘L B j := by
    simp only [map_sum, map_mul, Matrix.adjoint_toEuclideanCLM, B, matrixTupleCLM_apply]
    rfl
  have htr_lhs : ((∑ j, (A j)ᴴ * A j) * T).trace =
      ∑ i : n, ((s i * ‖columnOp B (x i)‖ ^ 2 : ℝ) : ℂ) := by
    rw [hT_eq, Finset.mul_sum, Matrix.trace_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Matrix.mul_smul, Matrix.trace_smul, trace_mul_rankOneMatrix, hsum_adj_clm,
      ← adjoint_columnOp_comp_self, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.adjoint_inner_right, inner_self_eq_norm_sq_to_K, smul_eq_mul]
    push_cast
    rfl
  have htr_rhs : (((‖columnOp B‖ ^ 2 : ℝ) : ℂ) • T).trace = ((‖columnOp B‖ ^ 2 : ℝ) : ℂ) := by
    rw [Matrix.trace_smul, htr, smul_eq_mul, mul_one]
  have hnorm_sum_eq : ∑ i : n, s i * ‖columnOp B (x i)‖ ^ 2 = ∑ i : n, s i * ‖columnOp B‖ ^ 2 := by
    have hC : ((∑ i : n, s i * ‖columnOp B (x i)‖ ^ 2 : ℝ) : ℂ) =
        ((∑ i : n, s i * ‖columnOp B‖ ^ 2 : ℝ) : ℂ) := by
      rw [Complex.ofReal_sum, ← htr_lhs, heigT, htr_rhs, ← Finset.sum_mul, hs_sum, one_mul]
    exact_mod_cast hC
  have hle : ∀ i : n, s i * ‖columnOp B (x i)‖ ^ 2 ≤ s i * ‖columnOp B‖ ^ 2 := fun i ↦ by
    refine mul_le_mul_of_nonneg_left ?_ (hs_nn i)
    have h := (columnOp B).le_opNorm (x i)
    rw [x.orthonormal.norm_eq_one i, mul_one] at h
    exact pow_le_pow_left₀ (norm_nonneg _) h 2
  have hterm := (Finset.sum_eq_sum_iff_of_le fun i _ ↦ hle i).mp hnorm_sum_eq
  let S : Finset n := Finset.univ.filter (fun i ↦ 0 < s i)
  have hS_sum : ∑ i ∈ S, s i = 1 := by
    rw [← hs_sum]
    refine Finset.sum_subset (Finset.subset_univ S) fun i _ hi ↦ ?_
    simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, not_lt] at hi
    exact le_antisymm hi (hs_nn i)
  let w : n → EuclideanSpace ℂ ι := fun i ↦ WithLp.toLp 2 (fun j ↦ ⟪x i, B j (x i)⟫_ℂ)
  have hw_mem : ∀ i ∈ S, w i ∈ normAttainingNumericalRange B := fun i hi ↦ by
    simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at hi
    have hsq : ‖columnOp B (x i)‖ ^ 2 = ‖columnOp B‖ ^ 2 :=
      mul_left_cancel₀ hi.ne' (hterm i (Finset.mem_univ i))
    have hnorm : ‖columnOp B (x i)‖ = ‖columnOp B‖ := by
      nlinarith [norm_nonneg (columnOp B (x i)), norm_nonneg (columnOp B)]
    exact mem_normAttainingNumericalRange_iff_norm_columnOp.mpr
      ⟨x i, x.orthonormal.norm_eq_one i, hnorm, fun _ ↦ rfl⟩
  have hcenter_eq : ∑ i ∈ S, s i • w i = 0 := by
    ext j
    have hz := hzeroT (EuclideanSpace.single j 1)
    have htr_z : (∑ j', (A j')ᴴ * ((EuclideanSpace.single j (1 : ℂ) j') • (1 : Matrix n n ℂ)) *
        T).trace = ∑ i : n, (s i : ℂ) * ⟪B j (x i), x i⟫_ℂ := by
      rw [Finset.sum_eq_single j]
      · rw [PiLp.single_eq_same, one_smul, Matrix.mul_one, hT_eq, Matrix.mul_sum, Matrix.trace_sum]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [Matrix.mul_smul, Matrix.trace_smul, trace_mul_rankOneMatrix,
          ← Matrix.adjoint_toEuclideanCLM, ContinuousLinearMap.adjoint_inner_right, smul_eq_mul,
          ← matrixTupleCLM_apply]
      · intro j' _ hj'
        simp [hj']
      · exact fun h ↦ (h (Finset.mem_univ j)).elim
    rw [htr_z] at hz
    have hconj : ∑ i : n, (s i : ℂ) * ⟪x i, B j (x i)⟫_ℂ = 0 := by
      have hc := congrArg star hz
      simp only [map_sum, map_mul, Complex.star_def, Complex.conj_ofReal,
        inner_conj_symm, star_zero] at hc
      exact hc
    have hj_sum : (∑ i ∈ S, s i • w i) j = ∑ i ∈ S, (s i : ℂ) * ⟪x i, B j (x i)⟫_ℂ := by
      simp only [WithLp.ofLp_sum, Finset.sum_apply, PiLp.smul_apply, Complex.real_smul, w]
    rw [PiLp.zero_apply, hj_sum, ← hconj]
    refine Finset.sum_subset (Finset.subset_univ S) fun i _ hi ↦ ?_
    simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, not_lt] at hi
    rw [le_antisymm hi (hs_nn i), Complex.ofReal_zero, zero_mul]
  rw [← hcenter_eq]
  exact (convex_convexHull ℝ _).sum_mem (fun i _ ↦ hs_nn i) hS_sum fun i hi ↦
    subset_convexHull ℝ _ (hw_mem i hi)

/-- **Ziętak's Theorem 8.4** and **Theorem 1 (`\label{orthogonality1}`, `main.tex:111-124`)** for
tuples of complex matrices: Birkhoff–James orthogonality to scalar tuples holds if and only if a
Ziętak positive semidefinite witness `T` exists, if and only if `0 ∈ convexHull ℝ (𝒱(A))`. -/
theorem exists_isZietakDualWitness_iff_isBirkhoffJamesOrthogonalToScalars [Nonempty n]
    (A : ι → Matrix n n ℂ) :
    (∃ T : Matrix n n ℂ, IsZietakDualWitness A T) ↔
      IsBirkhoffJamesOrthogonalToScalars (matrixTupleCLM A) := by
  constructor
  · rintro ⟨T, hT⟩
    exact (isBirkhoffJamesOrthogonalToScalars_iff_zero_mem_convexHull (matrixTupleCLM A)).mpr
      (zero_mem_convexHull_normAttaining_of_isZietakDualWitness hT)
  · classical
    intro hBJ
    have h0 : (0 : EuclideanSpace ℂ ι) ∈
        convexHull ℝ (normAttainingNumericalRange (matrixTupleCLM A)) :=
      (isBirkhoffJamesOrthogonalToScalars_iff_zero_mem_convexHull (matrixTupleCLM A)).mp hBJ
    rw [convexHull_eq] at h0
    rcases h0 with ⟨κ, t, s, w, hs_nn, hs_sum, hw_mem, hw_eq⟩
    choose x hx_unit hx_eig hx_w using fun k (hk : k ∈ t) ↦
      mem_normAttainingNumericalRange_iff.mp (hw_mem k hk)
    let x' : κ → EuclideanSpace ℂ n := fun k ↦ if h : k ∈ t then x k h else 0
    refine ⟨∑ k ∈ t, (s k : ℂ) • rankOneMatrix (x' k) (x' k), ?_, ?_, ?_, ?_⟩
    · refine Matrix.posSemidef_sum t fun k hk ↦ ?_
      exact (posSemidef_rankOneMatrix_self (x' k)).smul (Complex.zero_le_real.mpr (hs_nn k hk))
    · rw [Matrix.trace_sum]
      have htr : ∑ k ∈ t, ((s k : ℂ) • rankOneMatrix (x' k) (x' k)).trace =
          ((∑ k ∈ t, s k : ℝ) : ℂ) := by
        rw [Complex.ofReal_sum]
        refine Finset.sum_congr rfl fun k hk ↦ ?_
        have hx' : x' k = x k hk := dite_eq_left hk
        rw [Matrix.trace_smul, trace_rankOneMatrix, inner_self_eq_norm_sq_to_K, hx', hx_unit k hk]
        simp
      rw [htr, hs_sum, Complex.ofReal_one]
    · rw [Matrix.mul_sum, Finset.smul_sum]
      refine Finset.sum_congr rfl fun k hk ↦ ?_
      rw [Matrix.mul_smul, mul_rankOneMatrix, smul_comm]
      congr 1
      have hx' : x' k = x k hk := dite_eq_left hk
      have hsum_op : Matrix.toEuclideanCLM (𝕜 := ℂ) (∑ j, (A j)ᴴ * A j) =
          ∑ j, (matrixTupleCLM A j).adjoint ∘L matrixTupleCLM A j := by
        simp only [map_sum, map_mul, Matrix.adjoint_toEuclideanCLM, matrixTupleCLM_apply]
        rfl
      have hsum_adj : Matrix.toEuclideanCLM (𝕜 := ℂ) (∑ j, (A j)ᴴ * A j) (x' k) =
          ((‖columnOp (matrixTupleCLM A)‖ ^ 2 : ℝ) : ℂ) • x' k := by
        rw [hsum_op, hx']
        exact hx_eig k hk
      rw [hsum_adj]
      ext a b
      simp only [rankOneMatrix_apply, Matrix.smul_apply, smul_eq_mul, PiLp.smul_apply]
      ring
    · intro z
      have hcenter : ∀ j : ι, ∑ k ∈ t, (s k : ℂ) * ⟪x' k, matrixTupleCLM A j (x' k)⟫_ℂ = 0 := by
        intro j
        have h0' : (t.centerMass s w) j = 0 := by rw [hw_eq]; rfl
        rw [Finset.centerMass, hs_sum, inv_one, one_smul] at h0'
        have h0'' : ∑ k ∈ t, (s k : ℂ) * w k j = 0 := by
          simpa [WithLp.ofLp_sum, Finset.sum_apply, Complex.real_smul] using h0'
        rw [← h0'']
        refine Finset.sum_congr rfl fun k hk ↦ ?_
        have hx' : x' k = x k hk := dite_eq_left hk
        rw [hx', hx_w k hk j]
      rw [Matrix.trace_sum]
      have hterm : ∀ j : ι,
          ((A j)ᴴ * ((z j) • (1 : Matrix n n ℂ)) *
            ∑ k ∈ t, (s k : ℂ) • rankOneMatrix (x' k) (x' k)).trace =
          z j * star (∑ k ∈ t, (s k : ℂ) * ⟪x' k, matrixTupleCLM A j (x' k)⟫_ℂ) := fun j ↦ by
        rw [Matrix.mul_sum, Matrix.trace_sum, star_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        rw [Matrix.mul_smul, Matrix.trace_smul, trace_mul_rankOneMatrix, Matrix.mul_smul,
          Matrix.mul_one, map_smul, smul_apply, inner_smul_right,
          ← Matrix.adjoint_toEuclideanCLM, ContinuousLinearMap.adjoint_inner_right, star_mul,
          Complex.star_def, Complex.conj_ofReal, inner_conj_symm, smul_eq_mul,
          ← matrixTupleCLM_apply]
        change (s k : ℂ) * (z j * ⟪matrixTupleCLM A j (x' k), x' k⟫_ℂ) = _
        ring
      simp_rw [hterm, hcenter, star_zero, mul_zero, Finset.sum_const_zero]

/-- Explicit unit-eigenvector statement of **Theorem 1** (`\label{orthogonality1}`,
`main.tex:111-113`). -/
theorem isBirkhoffJamesOrthogonalToScalars_matrix_iff_zero_mem_convexHull [Nonempty n]
    (A : ι → Matrix n n ℂ) :
    IsBirkhoffJamesOrthogonalToScalars (matrixTupleCLM A) ↔
      (0 : EuclideanSpace ℂ ι) ∈ convexHull ℝ
        {w : EuclideanSpace ℂ ι | ∃ x : EuclideanSpace ℂ n, ‖x‖ = 1 ∧
          (∑ j, (matrixTupleCLM A j).adjoint ∘L matrixTupleCLM A j) x =
            ((‖columnOp (matrixTupleCLM A)‖ ^ 2 : ℝ) : ℂ) • x ∧
          ∀ j, w j = ⟪x, matrixTupleCLM A j x⟫_ℂ} := by
  rw [← normAttainingNumericalRange_def]
  exact isBirkhoffJamesOrthogonalToScalars_iff_zero_mem_convexHull (matrixTupleCLM A)

end ZietakMatrix

/-! ### 2. Compression Identity, Corollary 2, Lemmas 4–5, Equation (6), Lemma 3, and Theorem 6 -/

section Corollary2

variable {ι n : Type*} [Fintype ι] [Fintype n] [DecidableEq n]

/-- **Maximal-eigenspace compression identity** (`main.tex:129`): `𝒱(A)` equals the joint
numerical range of the orthogonal compression `P A|_E` onto the maximal eigenspace
`E = ker (‖A‖² I - ∑ j, A_j^* A_j)`. -/
theorem normAttainingNumericalRange_matrix_eq_compression (A : ι → Matrix n n ℂ) :
    let E := LinearMap.ker (ContinuousLinearMap.toLinearMap
      (((‖columnOp (matrixTupleCLM A)‖ ^ 2 : ℝ) : ℂ) •
        ContinuousLinearMap.id ℂ (EuclideanSpace ℂ n) -
        ∑ j, (matrixTupleCLM A j).adjoint ∘L matrixTupleCLM A j))
    normAttainingNumericalRange (matrixTupleCLM A) =
      jointNumericalRange (fun j ↦ E.orthogonalProjectionOnto ∘L
        matrixTupleCLM A j ∘L E.subtypeL) :=
  normAttainingNumericalRange_eq_jointNumericalRange_compression (matrixTupleCLM A)

/-- **Corollary 2 (`\label{orthogonality}`, `main.tex:131-132`)**: when
`normAttainingNumericalRange (matrixTupleCLM A)` is convex, `A` is Birkhoff–James orthogonal to
scalar tuples if and only if there exists a unit vector attaining `‖columnOp A‖` with
`⟪x, A_j x⟫_ℂ = 0` for all `j`. -/
theorem isBirkhoffJamesOrthogonalToScalars_iff_exists_normAttaining [Nonempty n]
    {A : ι → Matrix n n ℂ} (hconv : Convex ℝ (normAttainingNumericalRange (matrixTupleCLM A))) :
    IsBirkhoffJamesOrthogonalToScalars (matrixTupleCLM A) ↔
      ∃ x : EuclideanSpace ℂ n, ‖x‖ = 1 ∧
        ‖columnOp (matrixTupleCLM A) x‖ = ‖columnOp (matrixTupleCLM A)‖ ∧
        ∀ j, ⟪x, matrixTupleCLM A j x⟫_ℂ = 0 := by
  rw [isBirkhoffJamesOrthogonalToScalars_iff_zero_mem_convexHull, hconv.convexHull_eq,
    mem_normAttainingNumericalRange_iff_norm_columnOp]
  exact exists_congr fun x ↦ and_congr_right fun _ ↦ and_congr_right fun _ ↦
    forall_congr' fun j ↦ by rw [PiLp.zero_apply, eq_comm]

end Corollary2

section TensorAndBlockLemmas

/-- **Lemma 4 (`\label{lemma2}`, `main.tex:151-181`)**: for a tensor-slot tuple
`(tensorSlotMatrix p X j)_{j : Fin d}` with positive dimensions `∀ j, 0 < p j`, its norm-attaining
joint numerical range equals the Cartesian product of the single-matrix norm-attaining ranges
`𝒱(X_j)`. -/
theorem normAttainingNumericalRange_tensorSlotMatrix {d : ℕ} {p : Fin d → ℕ}
    (hp : ∀ j, 0 < p j) (X : ∀ j, Matrix (Fin (p j)) (Fin (p j)) ℂ) :
    normAttainingNumericalRange (matrixTupleCLM (Matrix.tensorSlotMatrix p X)) =
      {w : EuclideanSpace ℂ (Fin d) | ∀ j,
        WithLp.toLp 2 (fun _ : Unit ↦ w j) ∈
          normAttainingNumericalRange (matrixTupleCLM (fun _ : Unit ↦ X j))} := by
  classical
  let A := Matrix.tensorSlotMatrix p X
  have hnorm_sq : ‖columnOp (matrixTupleCLM A)‖ ^ 2 =
      ∑ j : Fin d, ‖Matrix.toEuclideanCLM (𝕜 := ℂ) (X j)‖ ^ 2 := by
    have hS : ‖columnOp (matrixTupleCLM A)‖ ^ 2 =
        ‖∑ j : Fin d, (A j)ᴴ * A j‖ := by
      rw [norm_columnOp_sq, ← Matrix.l2_opNorm_toEuclideanCLM]
      congr 1
      simp only [map_sum, map_mul, Matrix.adjoint_toEuclideanCLM, matrixTupleCLM_apply]
      rfl
    rw [hS, Matrix.l2_opNorm_sum_conjTranspose_mul_tensorSlotMatrix hp X]
    exact Finset.sum_congr rfl fun j _ ↦ by rw [Matrix.l2_opNorm_toEuclideanCLM]
  ext w
  rw [mem_normAttainingNumericalRange_iff_norm_columnOp, Set.mem_ofPred]
  constructor
  · rintro ⟨x, hx1, hxnorm, hxw⟩ j
    have hsum_eq : ∑ i : Fin d,
        ‖Matrix.toEuclideanCLM (𝕜 := ℂ) (Matrix.tensorSlotMatrix p X i) x‖ ^ 2 =
        (∑ i : Fin d, ‖X i‖ ^ 2) * ‖x‖ ^ 2 := by
      simp_rw [← matrixTupleCLM_apply]
      rw [← norm_columnOp_apply_sq, hxnorm, hx1, one_pow, mul_one, hnorm_sq]
      exact Finset.sum_congr rfl fun i _ ↦ by rw [Matrix.l2_opNorm_toEuclideanCLM]
    let Tj := Matrix.toEuclideanCLM (𝕜 := ℂ) (X j)
    let s := fun α' ↦ Matrix.tensorSliceVec x j α'
    have hsum_sq : ∑ α', ‖s α'‖ ^ 2 = 1 := by
      simpa [s, hx1] using Matrix.sum_norm_tensorSliceVec_sq x j
    have hs_att : ∀ α', ‖Tj (s α')‖ = ‖Tj‖ * ‖s α'‖ := fun α' ↦ by
      dsimp only [Tj]
      rw [Matrix.l2_opNorm_toEuclideanCLM]
      exact Matrix.norm_toEuclideanCLM_tensorSliceVec_eq_of_sum_sq_eq p X hsum_eq j α'
    let S_act := Finset.univ.filter (fun α' ↦ s α' ≠ 0)
    have hS_sum : ∑ α' ∈ S_act, ‖s α'‖ ^ 2 = 1 := by
      rw [← hsum_sq]
      refine Finset.sum_subset (Finset.subset_univ S_act) fun α' _ hα' ↦ ?_
      simp only [S_act, Finset.mem_filter, Finset.mem_univ, true_and, not_not] at hα'
      simp [hα']
    let u := fun α' ↦ ((‖s α'‖ : ℂ)⁻¹) • s α'
    let pt := fun α' ↦ WithLp.toLp 2 (fun _ : Unit ↦ ⟪u α', Tj (u α')⟫_ℂ)
    have hfun : matrixTupleCLM (fun _ : Unit ↦ X j) =
        fun _ : Unit ↦ Matrix.toEuclideanCLM (𝕜 := ℂ) (X j) :=
      funext fun _ ↦ matrixTupleCLM_apply _ _
    have hpt_mem : ∀ α' ∈ S_act,
        pt α' ∈ normAttainingNumericalRange (matrixTupleCLM (fun _ : Unit ↦ X j)) := fun α' hα' ↦ by
      simp only [S_act, Finset.mem_filter, Finset.mem_univ, true_and] at hα'
      have hn : ‖s α'‖ ≠ 0 := norm_ne_zero_iff.mpr hα'
      have hu1 : ‖u α'‖ = 1 := by simp [u, norm_smul, Complex.norm_real, inv_mul_cancel₀ hn]
      have hunorm : ‖columnOp (matrixTupleCLM (fun _ : Unit ↦ X j)) (u α')‖ =
          ‖columnOp (matrixTupleCLM (fun _ : Unit ↦ X j))‖ := by
        rw [hfun, ContinuousLinearMap.norm_columnOp_unique_apply,
          ContinuousLinearMap.norm_columnOp_unique]
        dsimp only [u]
        rw [map_smul, norm_smul, hs_att α', norm_inv, Complex.norm_real,
          Real.norm_of_nonneg (norm_nonneg _), mul_comm ‖Tj‖, ← mul_assoc, inv_mul_cancel₀ hn,
          one_mul]
      exact mem_normAttainingNumericalRange_iff_norm_columnOp.mpr
        ⟨u α', hu1, hunorm, fun _ ↦ by simp [pt, Tj, matrixTupleCLM_apply]⟩
    have hw_eq : ∑ α' ∈ S_act, (‖s α'‖ ^ 2) • pt α' = WithLp.toLp 2 (fun _ : Unit ↦ w j) := by
      ext _
      rw [WithLp.ofLp_sum, Finset.sum_apply, hxw j, matrixTupleCLM_apply,
        Matrix.inner_tensorSlotMatrix_eq_sum_tensorSliceVec]
      refine (Finset.sum_congr rfl fun α' hα' ↦ ?_).trans
        (Finset.sum_subset (Finset.subset_univ S_act) fun α' _ hα' ↦ ?_)
      · simp only [S_act, Finset.mem_filter, Finset.mem_univ, true_and] at hα'
        have hn : (‖s α'‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hα')
        simp only [PiLp.smul_apply, Complex.real_smul, pt, u, map_smul, inner_smul_left,
          inner_smul_right, map_inv₀, Complex.conj_ofReal]
        push_cast
        field_simp [hn]
        rfl
      · simp only [S_act, Finset.mem_filter, Finset.mem_univ, true_and, not_not] at hα'
        simp [hα', s]
    have hconv : Convex ℝ (normAttainingNumericalRange (matrixTupleCLM (fun _ : Unit ↦ X j))) :=
      convex_normAttainingNumericalRange_of_subsingleton _
    rw [← hw_eq]
    exact hconv.sum_mem (fun _ _ ↦ sq_nonneg _) hS_sum hpt_mem
  · intro hw
    choose x hx1 hxnorm hxw using fun j ↦
      mem_normAttainingNumericalRange_iff_norm_columnOp.mp (hw j)
    let u := Matrix.pureTensorVec x
    have hu1 : ‖u‖ = 1 := Matrix.norm_pureTensorVec_eq_one hx1
    have hu_sq : ‖columnOp (matrixTupleCLM A) u‖ ^ 2 = ‖columnOp (matrixTupleCLM A)‖ ^ 2 := by
      rw [norm_columnOp_apply_sq, hnorm_sq]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      have hju := Matrix.norm_tensorSlotMatrix_pureTensorVec_sq_of_unit p X hx1 j
      have hxj := hxnorm j
      have hfun : matrixTupleCLM (fun _ : Unit ↦ X j) =
          fun _ : Unit ↦ Matrix.toEuclideanCLM (𝕜 := ℂ) (X j) :=
        funext fun _ ↦ matrixTupleCLM_apply _ _
      rw [hfun, ContinuousLinearMap.norm_columnOp_unique_apply,
        ContinuousLinearMap.norm_columnOp_unique] at hxj
      rw [matrixTupleCLM_apply]
      change ‖Matrix.toEuclideanCLM (𝕜 := ℂ) (A j) u‖ ^ 2 =
        ‖Matrix.toEuclideanCLM (𝕜 := ℂ) (X j)‖ ^ 2
      rw [hju, hxj]
    have hu_norm : ‖columnOp (matrixTupleCLM A) u‖ = ‖columnOp (matrixTupleCLM A)‖ := by
      nlinarith [norm_nonneg (columnOp (matrixTupleCLM A) u),
        norm_nonneg (columnOp (matrixTupleCLM A))]
    refine ⟨u, hu1, hu_norm, fun j ↦ ?_⟩
    rw [matrixTupleCLM_apply, Matrix.inner_tensorSlotMatrix_pureTensorVec p X hx1 j, hxw j (),
      matrixTupleCLM_apply]

private def blockSliceDC {κ : Type*} {s : κ → Type*} (x : EuclideanSpace ℂ (Σ k, s k)) (k : κ) :
    EuclideanSpace ℂ (s k) :=
  WithLp.toLp 2 (fun q ↦ x ⟨k, q⟩)

private lemma sum_norm_blockSliceDC_sq {κ : Type*} [Fintype κ] {s : κ → Type*}
    [∀ k, Fintype (s k)] (x : EuclideanSpace ℂ (Σ k, s k)) :
    ∑ k : κ, ‖blockSliceDC x k‖ ^ 2 = ‖x‖ ^ 2 := by
  simp only [EuclideanSpace.norm_sq_eq, blockSliceDC]
  exact (Fintype.sum_sigma (f := fun p : Σ k, s k ↦ ‖x p‖ ^ 2)).symm

private lemma norm_columnOp_blockDiagonal'_apply_sq {ι κ : Type*} [Fintype ι] [Fintype κ]
    [DecidableEq κ] {s : κ → Type*} [∀ k, Fintype (s k)] [∀ k, DecidableEq (s k)]
    (B : ι → ∀ k : κ, Matrix (s k) (s k) ℂ) (x : EuclideanSpace ℂ (Σ k, s k)) :
    ‖columnOp (matrixTupleCLM (fun i ↦ Matrix.blockDiagonal' (B i))) x‖ ^ 2 =
      ∑ k : κ, ‖columnOp (matrixTupleCLM (fun i ↦ B i k)) (blockSliceDC x k)‖ ^ 2 := by
  simp only [norm_columnOp_apply_sq, matrixTupleCLM_apply]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have h1 : Matrix.toEuclideanCLM (𝕜 := ℂ) (Matrix.blockDiagonal' (B i)) x =
      WithLp.toLp 2 (fun p : Σ k, s k ↦
        Matrix.toEuclideanCLM (𝕜 := ℂ) (B i p.1) (blockSliceDC x p.1) p.2) := by
    ext ⟨k, q⟩
    simp only [Matrix.toEuclideanCLM_apply_apply, Fintype.sum_sigma, blockSliceDC]
    rw [Finset.sum_eq_single k]
    · exact Finset.sum_congr rfl fun q' _ ↦ by simp [Matrix.blockDiagonal'_apply]
    · intro k' _ hk'
      exact Finset.sum_eq_zero fun q' _ ↦ by simp [Matrix.blockDiagonal'_apply, hk'.symm]
    · exact fun h ↦ (h (Finset.mem_univ k)).elim
  rw [h1, EuclideanSpace.norm_sq_eq, Fintype.sum_sigma]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [EuclideanSpace.norm_sq_eq]

private lemma inner_blockDiagonal'_dc {κ : Type*} [Fintype κ] [DecidableEq κ]
    {s : κ → Type*} [∀ k, Fintype (s k)] [∀ k, DecidableEq (s k)]
    (M : ∀ k : κ, Matrix (s k) (s k) ℂ) (x : EuclideanSpace ℂ (Σ k, s k)) :
    ⟪x, Matrix.toEuclideanCLM (𝕜 := ℂ) (Matrix.blockDiagonal' M) x⟫_ℂ =
      ∑ k : κ, ⟪blockSliceDC x k, Matrix.toEuclideanCLM (𝕜 := ℂ) (M k) (blockSliceDC x k)⟫_ℂ := by
  simp only [PiLp.inner_apply, Matrix.toEuclideanCLM_apply_apply, RCLike.inner_apply, blockSliceDC]
  rw [Fintype.sum_sigma]
  refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun q _ ↦ ?_
  congr 1
  rw [Fintype.sum_sigma, Finset.sum_eq_single k]
  · exact Finset.sum_congr rfl fun q' _ ↦ by simp [Matrix.blockDiagonal'_apply]
  · intro k' _ hk'
    exact Finset.sum_eq_zero fun q' _ ↦ by simp [Matrix.blockDiagonal'_apply, hk'.symm]
  · exact fun h ↦ (h (Finset.mem_univ k)).elim

/-- **Lemma 5 (`\label{lemma1}`, `main.tex:182-212`)**: for any block-diagonal matrix family
`i ↦ Matrix.blockDiagonal' (B i)` whose maximal-norm blocks have convex `𝒱(B · k)`, the
norm-attaining joint numerical range equals the convex hull of the union of `𝒱(B · k)` over blocks
attaining `‖columnOp (blockDiagonal' B)‖`. -/
theorem normAttainingNumericalRange_blockDiagonal' {ι κ : Type*} [Fintype ι] [Fintype κ]
    [DecidableEq κ] {s : κ → Type*} [∀ k, Fintype (s k)] [∀ k, DecidableEq (s k)]
    (B : ι → ∀ k : κ, Matrix (s k) (s k) ℂ)
    (hconv : ∀ k : κ,
      ‖columnOp (matrixTupleCLM (fun i ↦ B i k))‖ =
        ‖columnOp (matrixTupleCLM (fun i ↦ Matrix.blockDiagonal' (B i)))‖ →
      Convex ℝ (normAttainingNumericalRange (matrixTupleCLM (fun i ↦ B i k)))) :
    normAttainingNumericalRange (matrixTupleCLM (fun i ↦ Matrix.blockDiagonal' (B i))) =
      convexHull ℝ (⋃ (k : κ) (_ : ‖columnOp (matrixTupleCLM (fun i ↦ B i k))‖ =
        ‖columnOp (matrixTupleCLM (fun i ↦ Matrix.blockDiagonal' (B i)))‖),
        normAttainingNumericalRange (matrixTupleCLM (fun i ↦ B i k))) := by
  classical
  let T_tot := matrixTupleCLM (fun i ↦ Matrix.blockDiagonal' (B i))
  let T_blk : ∀ k : κ, ι → EuclideanSpace ℂ (s k) →L[ℂ] EuclideanSpace ℂ (s k) :=
    fun k ↦ matrixTupleCLM (fun i ↦ B i k)
  have hblk_le : ∀ k : κ, ‖columnOp (T_blk k)‖ ≤ ‖columnOp T_tot‖ := fun k ↦ by
    refine opNorm_le_bound _ (norm_nonneg (columnOp T_tot)) fun y ↦ ?_
    let x : EuclideanSpace ℂ (Σ k', s k') :=
      WithLp.toLp 2 (fun p ↦ if h : p.1 = k then y (h ▸ p.2) else 0)
    have hx_slice_k : blockSliceDC x k = y := by ext q; simp [blockSliceDC, x]
    have hx_slice_ne : ∀ k' : κ, k' ≠ k → blockSliceDC x k' = 0 := fun k' hk' ↦ by
      ext q; simp [blockSliceDC, x, hk']
    have hx_norm : ‖x‖ = ‖y‖ := by
      refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
      rw [← sum_norm_blockSliceDC_sq x, Finset.sum_eq_single k]
      · rw [hx_slice_k]
      · intro k' _ hk'; simp [hx_slice_ne k' hk']
      · exact fun h ↦ (h (Finset.mem_univ k)).elim
    have hx_app : ‖columnOp T_tot x‖ = ‖columnOp (T_blk k) y‖ := by
      refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
      rw [norm_columnOp_blockDiagonal'_apply_sq, Finset.sum_eq_single k]
      · rw [hx_slice_k]
      · intro k' _ hk'; simp [hx_slice_ne k' hk']
      · exact fun h ↦ (h (Finset.mem_univ k)).elim
    rw [← hx_app, ← hx_norm]
    exact (columnOp T_tot).le_opNorm x
  refine Subset.antisymm ?_ ?_
  · intro w hw
    obtain ⟨x, hx1, hxnorm, hxw⟩ := mem_normAttainingNumericalRange_iff_norm_columnOp.mp hw
    have hnorm_sum : ∑ k : κ, ‖columnOp (T_blk k) (blockSliceDC x k)‖ ^ 2 =
        ∑ k : κ, ‖columnOp T_tot‖ ^ 2 * ‖blockSliceDC x k‖ ^ 2 := by
      rw [← norm_columnOp_blockDiagonal'_apply_sq, hxnorm, ← Finset.mul_sum,
        sum_norm_blockSliceDC_sq, hx1, one_pow, mul_one]
    have hle_k : ∀ k : κ, ‖columnOp (T_blk k) (blockSliceDC x k)‖ ^ 2 ≤
        ‖columnOp T_tot‖ ^ 2 * ‖blockSliceDC x k‖ ^ 2 := fun k ↦ by
      have h1 : ‖columnOp (T_blk k) (blockSliceDC x k)‖ ≤
          ‖columnOp T_tot‖ * ‖blockSliceDC x k‖ :=
        ((columnOp (T_blk k)).le_opNorm _).trans
          (mul_le_mul_of_nonneg_right (hblk_le k) (norm_nonneg _))
      exact (pow_le_pow_left₀ (norm_nonneg _) h1 2).trans_eq (mul_pow _ _ 2)
    have hterm_k := (Finset.sum_eq_sum_iff_of_le fun k _ ↦ hle_k k).mp hnorm_sum
    let S : Finset κ := Finset.univ.filter (fun k ↦ blockSliceDC x k ≠ 0)
    have hsum_S : ∑ k ∈ S, ‖blockSliceDC x k‖ ^ 2 = 1 := by
      have h1 : ∑ k : κ, ‖blockSliceDC x k‖ ^ 2 = 1 := by
        rw [sum_norm_blockSliceDC_sq, hx1, one_pow]
      rw [← h1]
      refine Finset.sum_subset (Finset.subset_univ S) fun k _ hk ↦ ?_
      simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, not_not] at hk
      simp [hk]
    let u := fun k : κ ↦ ((‖blockSliceDC x k‖ : ℂ)⁻¹) • blockSliceDC x k
    let p := fun k : κ ↦ WithLp.toLp 2 (fun i ↦ ⟪u k, T_blk k i (u k)⟫_ℂ)
    have hp_mem : ∀ k ∈ S, p k ∈ ⋃ (k' : κ) (_ : ‖columnOp (T_blk k')‖ = ‖columnOp T_tot‖),
        normAttainingNumericalRange (T_blk k') := fun k hk ↦ by
      simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at hk
      have hns_pos : 0 < ‖blockSliceDC x k‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hk)
      have hkeq_sq : ‖columnOp (T_blk k) (blockSliceDC x k)‖ ^ 2 =
          ‖columnOp T_tot‖ ^ 2 * ‖blockSliceDC x k‖ ^ 2 := hterm_k k (Finset.mem_univ k)
      have hle_blk : ‖columnOp (T_blk k) (blockSliceDC x k)‖ ^ 2 ≤
          ‖columnOp (T_blk k)‖ ^ 2 * ‖blockSliceDC x k‖ ^ 2 :=
        (pow_le_pow_left₀ (norm_nonneg _) ((columnOp (T_blk k)).le_opNorm _) 2).trans_eq
          (mul_pow _ _ 2)
      have hnorm_k : ‖columnOp (T_blk k)‖ = ‖columnOp T_tot‖ := by
        have hsq : ‖columnOp T_tot‖ ^ 2 ≤ ‖columnOp (T_blk k)‖ ^ 2 :=
          le_of_mul_le_mul_right (hkeq_sq ▸ hle_blk) hns_pos
        have hge : ‖columnOp T_tot‖ ≤ ‖columnOp (T_blk k)‖ := by
          nlinarith [norm_nonneg (columnOp T_tot), norm_nonneg (columnOp (T_blk k))]
        exact le_antisymm (hblk_le k) hge
      have huk : ‖u k‖ = 1 := by
        simp [u, norm_smul, Complex.norm_real, inv_mul_cancel₀ (norm_ne_zero_iff.mpr hk)]
      have hunorm : ‖columnOp (T_blk k) (u k)‖ = ‖columnOp (T_blk k)‖ := by
        have hsq : ‖columnOp (T_blk k) (u k)‖ ^ 2 = ‖columnOp (T_blk k)‖ ^ 2 := by
          dsimp only [u]
          rw [map_smul, norm_smul, norm_inv, Complex.norm_real,
            Real.norm_of_nonneg (norm_nonneg _), mul_pow, inv_pow, hkeq_sq, hnorm_k,
            mul_left_comm, inv_mul_cancel₀ hns_pos.ne', mul_one]
        nlinarith [norm_nonneg (columnOp (T_blk k) (u k)), norm_nonneg (columnOp (T_blk k))]
      refine Set.mem_iUnion.mpr ⟨k, Set.mem_iUnion.mpr ⟨hnorm_k,
        mem_normAttainingNumericalRange_iff_norm_columnOp.mpr ⟨u k, huk, hunorm, fun _ ↦ rfl⟩⟩⟩
    have hw_eq : ∑ k ∈ S, (‖blockSliceDC x k‖ ^ 2) • p k = w := by
      ext i
      rw [WithLp.ofLp_sum, Finset.sum_apply, hxw i, matrixTupleCLM_apply, inner_blockDiagonal'_dc]
      refine (Finset.sum_congr rfl fun k hk ↦ ?_).trans
        (Finset.sum_subset (Finset.subset_univ S) fun k _ hk ↦ ?_)
      · simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at hk
        have hn : (‖blockSliceDC x k‖ : ℂ) ≠ 0 :=
          Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hk)
        simp only [PiLp.smul_apply, Complex.real_smul, p, u, map_smul, inner_smul_left,
          inner_smul_right, map_inv₀, Complex.conj_ofReal]
        push_cast
        field_simp [hn]
        simp only [T_blk, matrixTupleCLM_apply]
      · simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, not_not] at hk
        simp [hk]
    rw [← hw_eq]
    exact (convex_convexHull ℝ _).sum_mem (fun _ _ ↦ sq_nonneg _) hsum_S fun k hk ↦
      subset_convexHull ℝ _ (hp_mem k hk)
  · intro w hw
    rw [convexHull_eq] at hw
    rcases hw with ⟨κ₀, t, c, v, hc_nn, hc_sum, hv_mem, hv_eq⟩
    have hv_ex : ∀ a ∈ t, ∃ k : κ, ‖columnOp (T_blk k)‖ = ‖columnOp T_tot‖ ∧
        v a ∈ normAttainingNumericalRange (T_blk k) := fun a ha ↦ by
      obtain ⟨k, hk⟩ := Set.mem_iUnion.mp (hv_mem a ha)
      obtain ⟨hkn, hmem⟩ := Set.mem_iUnion.mp hk
      exact ⟨k, hkn, hmem⟩
    choose blk hblk_norm hblk_mem using hv_ex
    let t' : Finset κ₀ := t.filter (fun a ↦ 0 < c a)
    have hc_sum' : ∑ a ∈ t', c a = 1 := by
      rw [← hc_sum]
      refine Finset.sum_subset (Finset.filter_subset _ _) fun a ha hna ↦ ?_
      simp only [t', Finset.mem_filter, ha, true_and, not_lt] at hna
      exact le_antisymm hna (hc_nn a ha)
    have hw_eq' : ∑ a ∈ t', c a • v a = w := by
      have hcm : t.centerMass c v = w := hv_eq
      rw [Finset.centerMass, hc_sum, inv_one, one_smul] at hcm
      rw [← hcm]
      refine Finset.sum_subset (Finset.filter_subset _ _) fun a ha hna ↦ ?_
      simp only [t', Finset.mem_filter, ha, true_and, not_lt] at hna
      rw [le_antisymm hna (hc_nn a ha), zero_smul]
    obtain ⟨a₀_ne, ha₀_ne⟩ : t'.Nonempty :=
      Finset.nonempty_of_sum_ne_zero (by rw [hc_sum']; exact one_ne_zero)
    let k₀ : κ := blk a₀_ne (Finset.filter_subset _ _ ha₀_ne)
    let bk : κ₀ → κ := fun a ↦ if h : a ∈ t then blk a h else k₀
    let K_act : Finset κ := t'.image bk
    let S_wt : κ → ℝ := fun k ↦ ∑ a ∈ t'.filter (fun a ↦ bk a = k), c a
    have hS_pos : ∀ k ∈ K_act, 0 < S_wt k := fun k hk ↦ by
      simp only [K_act, Finset.mem_image] at hk
      rcases hk with ⟨a, ha', rfl⟩
      have hca : 0 < c a := (Finset.mem_filter.mp ha').2
      refine lt_of_lt_of_le hca ?_
      exact Finset.single_le_sum
        (fun b hb ↦ hc_nn b (Finset.mem_filter.mp (Finset.mem_filter.mp hb).1).1)
        (Finset.mem_filter.mpr ⟨ha', rfl⟩)
    have hK_sum : ∑ k ∈ K_act, S_wt k = 1 := by
      rw [← hc_sum']
      dsimp only [S_wt]
      exact Finset.sum_fiberwise_of_maps_to (s := t') (t := K_act) (g := bk)
        (fun a ha ↦ Finset.mem_image_of_mem bk ha) c
    have hK_blk : ∀ k ∈ K_act, ‖columnOp (T_blk k)‖ = ‖columnOp T_tot‖ ∧
        ∃ wk ∈ normAttainingNumericalRange (T_blk k),
          S_wt k • wk = ∑ a ∈ t'.filter (fun a ↦ bk a = k), c a • v a := fun k hk ↦ by
      simp only [K_act, Finset.mem_image] at hk
      rcases hk with ⟨a₀, ha₀', ha₀k⟩
      have ha₀ : a₀ ∈ t := (Finset.mem_filter.mp ha₀').1
      have hbk_a₀ : bk a₀ = blk a₀ ha₀ := dite_eq_left ha₀
      have hk_norm : ‖columnOp (T_blk k)‖ = ‖columnOp T_tot‖ := by
        rw [← ha₀k, hbk_a₀]
        exact hblk_norm a₀ ha₀
      have hSk_pos : 0 < S_wt k := hS_pos k (ha₀k ▸ Finset.mem_image_of_mem bk ha₀')
      let filt := t'.filter (fun a ↦ bk a = k)
      let wk : EuclideanSpace ℂ ι := (S_wt k)⁻¹ • ∑ a ∈ filt, c a • v a
      have hwk_mem : wk ∈ normAttainingNumericalRange (T_blk k) := by
        have hsum1 : ∑ a ∈ filt, c a / S_wt k = 1 := by
          rw [← Finset.sum_div, div_self hSk_pos.ne']
        have hwk_eq : ∑ a ∈ filt, (c a / S_wt k) • v a = wk := by
          dsimp only [wk]
          rw [Finset.smul_sum]
          refine Finset.sum_congr rfl fun a _ ↦ ?_
          rw [smul_smul, div_eq_inv_mul]
        rw [← hwk_eq]
        refine (hconv k hk_norm).sum_mem
          (fun a ha ↦ div_nonneg (hc_nn a (Finset.mem_filter.mp (Finset.mem_filter.mp ha).1).1)
            hSk_pos.le) hsum1 fun a ha ↦ ?_
        have hat : a ∈ t := (Finset.mem_filter.mp (Finset.mem_filter.mp ha).1).1
        have hbk_eq : blk a hat = k := (dite_eq_left hat).symm.trans (Finset.mem_filter.mp ha).2
        rw [← hbk_eq]
        exact hblk_mem a hat
      refine ⟨hk_norm, wk, hwk_mem, ?_⟩
      dsimp only [wk]
      rw [smul_smul, mul_inv_cancel₀ hSk_pos.ne', one_smul]
    choose hK_norm wk hwk_mem hwk_eq using fun k (hk : k ∈ K_act) ↦ hK_blk k hk
    choose yk hyk1 hyknorm hykw using fun k (hk : k ∈ K_act) ↦
      mem_normAttainingNumericalRange_iff_norm_columnOp.mp (hwk_mem k hk)
    let x : EuclideanSpace ℂ (Σ k, s k) := WithLp.toLp 2 fun p ↦
      if h : p.1 ∈ K_act then ((Real.sqrt (S_wt p.1) : ℝ) : ℂ) • yk p.1 h p.2 else 0
    have hslice_in : ∀ k (hk : k ∈ K_act),
        blockSliceDC x k = ((Real.sqrt (S_wt k) : ℝ) : ℂ) • yk k hk := fun k hk ↦ by
      ext q; simp [blockSliceDC, x, hk]
    have hslice_out : ∀ k, k ∉ K_act → blockSliceDC x k = 0 := fun k hnk ↦ by
      ext q; simp [blockSliceDC, x, hnk]
    have hx1 : ‖x‖ = 1 := by
      have hsq : ‖x‖ ^ 2 = 1 := by
        rw [← sum_norm_blockSliceDC_sq x, ← Finset.sum_subset (Finset.subset_univ K_act)
          fun k _ hk ↦ by simp [hslice_out k hk]]
        have hsum_s : ∑ k ∈ K_act, ‖blockSliceDC x k‖ ^ 2 = ∑ k ∈ K_act, S_wt k := by
          refine Finset.sum_congr rfl fun k hk ↦ ?_
          rw [hslice_in k hk, norm_smul, Complex.norm_real,
            Real.norm_of_nonneg (Real.sqrt_nonneg _), hyk1 k hk, mul_one,
            Real.sq_sqrt (hS_pos k hk).le]
        rw [hsum_s, hK_sum]
      nlinarith [norm_nonneg x]
    have hxnorm : ‖columnOp T_tot x‖ = ‖columnOp T_tot‖ := by
      have hsq : ‖columnOp T_tot x‖ ^ 2 = ‖columnOp T_tot‖ ^ 2 := by
        rw [norm_columnOp_blockDiagonal'_apply_sq]
        have hsub : ∑ k : κ, ‖columnOp (T_blk k) (blockSliceDC x k)‖ ^ 2 =
            ∑ k ∈ K_act, ‖columnOp (T_blk k) (blockSliceDC x k)‖ ^ 2 :=
          (Finset.sum_subset (Finset.subset_univ K_act) fun k _ hk ↦ by
            simp [hslice_out k hk]).symm
        rw [hsub]
        have hsum_t : ∑ k ∈ K_act, ‖columnOp (T_blk k) (blockSliceDC x k)‖ ^ 2 =
            ∑ k ∈ K_act, S_wt k * ‖columnOp T_tot‖ ^ 2 := by
          refine Finset.sum_congr rfl fun k hk ↦ ?_
          rw [hslice_in k hk, map_smul, norm_smul, Complex.norm_real,
            Real.norm_of_nonneg (Real.sqrt_nonneg _), mul_pow, Real.sq_sqrt (hS_pos k hk).le,
            hyknorm k hk, hK_norm k hk]
        rw [hsum_t, ← Finset.sum_mul, hK_sum, one_mul]
      nlinarith [norm_nonneg (columnOp T_tot x), norm_nonneg (columnOp T_tot)]
    have hxw : ∀ i, w i = ⟪x, T_tot i x⟫_ℂ := fun i ↦ by
      have hw_sum : w = ∑ k ∈ K_act, S_wt k • (if h : k ∈ K_act then wk k h else 0) := by
        rw [← hw_eq', ← Finset.sum_fiberwise_of_maps_to (s := t') (t := K_act) (g := bk)
          (fun a ha ↦ Finset.mem_image_of_mem bk ha) (fun a ↦ c a • v a)]
        refine Finset.sum_congr rfl fun k hk ↦ ?_
        rw [dite_eq_left hk, hwk_eq k hk]
      have hTi : T_tot i = Matrix.toEuclideanCLM (𝕜 := ℂ) (Matrix.blockDiagonal' (B i)) :=
        matrixTupleCLM_apply _ i
      rw [hw_sum, WithLp.ofLp_sum, Finset.sum_apply, hTi, inner_blockDiagonal'_dc]
      refine (Finset.sum_congr rfl fun k hk ↦ ?_).trans
        (Finset.sum_subset (Finset.subset_univ K_act) fun k _ hk ↦ ?_)
      · dsimp only [T_blk] at hykw
        rw [dite_eq_left hk, hslice_in k hk, map_smul, inner_smul_left, inner_smul_right,
          Complex.conj_ofReal, ← mul_assoc, ← Complex.ofReal_mul,
          Real.mul_self_sqrt (hS_pos k hk).le, PiLp.smul_apply, Complex.real_smul,
          hykw k hk i, matrixTupleCLM_apply]
      · simp [hslice_out k hk]
    exact mem_normAttainingNumericalRange_iff_norm_columnOp.mpr ⟨x, hx1, hxnorm, hxw⟩

private lemma normAttainingNumericalRange_eq_convexHull_tensorSlot_aux {d : ℕ} {n : Type*}
    [Fintype n] [DecidableEq n] (A : Fin d → Matrix n n ℂ)
    (ℓ : ℕ) (p : Fin ℓ → Fin d → ℕ)
    (X : ∀ k : Fin ℓ, ∀ j : Fin d, Matrix (Fin (p k j)) (Fin (p k j)) ℂ)
    (e : (Σ k : Fin ℓ, ∀ j : Fin d, Fin (p k j)) ≃ n) (U : Matrix n n ℂ)
    (hU : U ∈ Matrix.unitaryGroup n ℂ) (hp : ∀ k j, 0 < p k j)
    (hnorm_eq : ∀ j : Fin d, U * A j * Uᴴ =
      Matrix.reindex e e (Matrix.blockDiagonal' (fun k ↦ Matrix.tensorSlotMatrix (p k) (X k) j))) :
    normAttainingNumericalRange (matrixTupleCLM A) = convexHull ℝ
      (⋃ (k : Fin ℓ) (_ : ∑ j, ‖Matrix.toEuclideanCLM (𝕜 := ℂ) (X k j)‖ ^ 2 =
          ‖columnOp (matrixTupleCLM A)‖ ^ 2),
        {w : EuclideanSpace ℂ (Fin d) | ∀ j,
          WithLp.toLp 2 (fun _ : Unit ↦ w j) ∈
            normAttainingNumericalRange (matrixTupleCLM (fun _ : Unit ↦ X k j))}) := by
  classical
  let B : Fin d → ∀ k : Fin ℓ,
      Matrix (∀ j : Fin d, Fin (p k j)) (∀ j : Fin d, Fin (p k j)) ℂ :=
    fun j k ↦ Matrix.tensorSlotMatrix (p k) (X k) j
  let S := Σ k : Fin ℓ, ∀ j : Fin d, Fin (p k j)
  let R_e : EuclideanSpace ℂ S ≃ₗᵢ[ℂ] EuclideanSpace ℂ n :=
    LinearIsometryEquiv.ofSurjective
      { toLinearMap :=
          { toFun := fun x ↦ WithLp.toLp 2 fun b ↦ x (e.symm b)
            map_add' := fun _ _ ↦ rfl
            map_smul' := fun _ _ ↦ rfl }
        norm_map' := fun x ↦ (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp <| by
          simp only [EuclideanSpace.norm_sq_eq]
          exact Equiv.sum_comp e.symm fun a ↦ ‖x a‖ ^ 2 }
      fun y ↦ ⟨WithLp.toLp 2 fun a ↦ y (e a), by
        ext b
        change y (e (e.symm b)) = y b
        rw [e.apply_symm_apply]⟩
  let Ψ_U : EuclideanSpace ℂ n ≃ₗᵢ[ℂ] EuclideanSpace ℂ n :=
    Matrix.UnitaryGroup.toLinearIsometryEquiv ⟨U, hU⟩
  let W : EuclideanSpace ℂ S ≃ₗᵢ[ℂ] EuclideanSpace ℂ n := R_e.trans Ψ_U.symm
  have hΨ_U : ∀ x, Ψ_U x = Matrix.toEuclideanCLM (𝕜 := ℂ) U x := fun x ↦ by
    ext i
    rw [Matrix.UnitaryGroup.toLinearIsometryEquiv_apply, Matrix.toEuclideanCLM_apply_apply]
    rfl
  have hΨ_U_symm : ∀ y, Ψ_U.symm y = Matrix.toEuclideanCLM (𝕜 := ℂ) Uᴴ y := fun y ↦ by
    ext i
    rw [← Matrix.UnitaryGroup.toLinearIsometryEquiv_inv_apply,
      Matrix.UnitaryGroup.toLinearIsometryEquiv_apply, Matrix.toEuclideanCLM_apply_apply]
    rfl
  have hR_e_apply : ∀ (x : EuclideanSpace ℂ S) (b : n), R_e x b = x (e.symm b) := fun _ _ ↦ rfl
  have hR_e_symm : ∀ y a, R_e.symm y a = y (e a) := fun y a ↦ by
    have h := congrFun (congrArg WithLp.ofLp (R_e.apply_symm_apply y)) (e a)
    change (R_e.symm y).ofLp (e.symm (e a)) = y.ofLp (e a) at h
    rwa [e.symm_apply_apply] at h
  have hW_apply : ∀ y, W y = Ψ_U.symm (R_e y) := fun _ ↦ rfl
  have hW_symm : ∀ z, W.symm z = R_e.symm (Ψ_U z) := fun _ ↦ rfl
  have hconj : (fun j : Fin d ↦
      (W.symm : EuclideanSpace ℂ n →L[ℂ] EuclideanSpace ℂ S) ∘L
        matrixTupleCLM A j ∘L (W : EuclideanSpace ℂ S →L[ℂ] EuclideanSpace ℂ n)) =
      matrixTupleCLM (fun j ↦ Matrix.blockDiagonal' (B j)) := by
    ext j y a
    rw [comp_apply, comp_apply, LinearIsometryEquiv.coe_coe'', LinearIsometryEquiv.coe_coe'',
      hW_apply, hW_symm, hΨ_U, hΨ_U_symm]
    have hmul : Matrix.toEuclideanCLM (𝕜 := ℂ) U (matrixTupleCLM A j
        (Matrix.toEuclideanCLM (𝕜 := ℂ) Uᴴ (R_e y))) =
        Matrix.toEuclideanCLM (𝕜 := ℂ) (U * A j * Uᴴ) (R_e y) := by
      have hm : Matrix.toEuclideanCLM (𝕜 := ℂ) (U * A j * Uᴴ) =
          Matrix.toEuclideanCLM (𝕜 := ℂ) U * Matrix.toEuclideanCLM (𝕜 := ℂ) (A j) *
            Matrix.toEuclideanCLM (𝕜 := ℂ) Uᴴ := by
        rw [map_mul, map_mul]
      rw [hm, matrixTupleCLM_apply]
      rfl
    rw [hmul, hnorm_eq j, hR_e_symm, Matrix.toEuclideanCLM_apply_apply,
      matrixTupleCLM_apply, Matrix.toEuclideanCLM_apply_apply]
    simp only [Matrix.reindex_apply, Matrix.submatrix_apply]
    rw [← Equiv.sum_comp e]
    refine Finset.sum_congr rfl fun a' _ ↦ ?_
    simp only [e.symm_apply_apply, hR_e_apply]
    rfl
  let T_blk := matrixTupleCLM (fun j ↦ Matrix.blockDiagonal' (B j))
  have hV_eq :
      normAttainingNumericalRange T_blk = normAttainingNumericalRange (matrixTupleCLM A) := by
    dsimp only [T_blk]
    rw [← hconj]
    exact normAttainingNumericalRange_linearIsometryEquiv_conj W (matrixTupleCLM A)
  have hN_eq : ‖columnOp T_blk‖ = ‖columnOp (matrixTupleCLM A)‖ := by
    dsimp only [T_blk]
    rw [← hconj]
    exact norm_columnOp_linearIsometryEquiv_conj W (matrixTupleCLM A)
  have hBk_eq : ∀ k : Fin ℓ, (fun j ↦ B j k) = Matrix.tensorSlotMatrix (p k) (X k) := fun _ ↦ rfl
  have hblk_conv : ∀ k : Fin ℓ,
      Convex ℝ (normAttainingNumericalRange (matrixTupleCLM (fun j ↦ B j k))) := by
    intro k
    rw [hBk_eq k, normAttainingNumericalRange_tensorSlotMatrix (hp k) (X k)]
    intro w₁ hw₁ w₂ hw₂ a b ha hb hab j
    have hj := convex_normAttainingNumericalRange_of_subsingleton
      (matrixTupleCLM (fun _ : Unit ↦ X k j)) (hw₁ j) (hw₂ j) ha hb hab
    have heq : WithLp.toLp 2 (fun _ : Unit ↦ (a • w₁ + b • w₂) j) =
        a • WithLp.toLp 2 (fun _ : Unit ↦ w₁ j) + b • WithLp.toLp 2 (fun _ : Unit ↦ w₂ j) := by
      ext _; simp [Complex.real_smul]
    rwa [heq]
  rw [← hV_eq]
  change normAttainingNumericalRange (matrixTupleCLM (fun j ↦ Matrix.blockDiagonal' (B j))) = _
  rw [normAttainingNumericalRange_blockDiagonal' B fun k _ ↦ hblk_conv k]
  congr 1
  ext w
  simp only [Set.mem_iUnion]
  refine exists_congr fun k ↦ ?_
  have hk_norm : ‖columnOp (matrixTupleCLM (fun j ↦ B j k))‖ = ‖columnOp T_blk‖ ↔
      ∑ j : Fin d, ‖Matrix.toEuclideanCLM (𝕜 := ℂ) (X k j)‖ ^ 2 =
        ‖columnOp (matrixTupleCLM A)‖ ^ 2 := by
    have hk_sq : ‖columnOp (matrixTupleCLM (fun j ↦ B j k))‖ ^ 2 =
        ∑ j : Fin d, ‖Matrix.toEuclideanCLM (𝕜 := ℂ) (X k j)‖ ^ 2 := by
      have hS : ‖columnOp (matrixTupleCLM (fun j ↦ B j k))‖ ^ 2 =
          ‖∑ j : Fin d, (B j k)ᴴ * B j k‖ := by
        rw [norm_columnOp_sq, ← Matrix.l2_opNorm_toEuclideanCLM]
        congr 1
        simp only [map_sum, map_mul, Matrix.adjoint_toEuclideanCLM, matrixTupleCLM_apply]
        rfl
      rw [hS]
      exact (Matrix.l2_opNorm_sum_conjTranspose_mul_tensorSlotMatrix (hp k) (X k)).trans <|
        Finset.sum_congr rfl fun j _ ↦ by rw [Matrix.l2_opNorm_toEuclideanCLM]
    rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), hk_sq, hN_eq]
  have hslot : normAttainingNumericalRange (matrixTupleCLM (fun j ↦ B j k)) =
      {w : EuclideanSpace ℂ (Fin d) | ∀ j,
        WithLp.toLp 2 (fun _ : Unit ↦ w j) ∈
          normAttainingNumericalRange (matrixTupleCLM (fun _ : Unit ↦ X k j))} := by
    rw [hBk_eq k]
    exact normAttainingNumericalRange_tensorSlotMatrix (hp k) (X k)
  refine ⟨fun ⟨h1, h2⟩ ↦ ⟨hk_norm.mp h1, ?_⟩, fun ⟨h1, h2⟩ ↦ ⟨hk_norm.mpr h1, ?_⟩⟩
  · rwa [← hslot]
  · rwa [hslot]

/-- **Equation (6) (`\label{equation6}`, `main.tex:149`)**: for a doubly commuting matrix tuple
`A : Fin d → Matrix n n ℂ`, decomposing `A` into Bolotnikov–Rodman tensor-slot blocks `(p, X)`
expresses `𝒱(A)` as the convex hull of the product sets `∏_j 𝒱(X_{k,j})` over blocks satisfying
`∑_j ‖X_{k,j}‖² = ‖A‖²`. -/
theorem normAttainingNumericalRange_eq_convexHull_tensorSlot {d : ℕ} {n : Type*}
    [Fintype n] [DecidableEq n] {A : Fin d → Matrix n n ℂ} (hA : Matrix.IsDoublyCommuting A) :
    let hbr := Matrix.exists_bolotnikovRodman_normalForm hA
    let ℓ := hbr.choose
    let X := hbr.choose_spec.choose_spec.choose
    normAttainingNumericalRange (matrixTupleCLM A) = convexHull ℝ
      (⋃ (k : Fin ℓ) (_ : ∑ j, ‖Matrix.toEuclideanCLM (𝕜 := ℂ) (X k j)‖ ^ 2 =
          ‖columnOp (matrixTupleCLM A)‖ ^ 2),
        {w : EuclideanSpace ℂ (Fin d) | ∀ j,
          WithLp.toLp 2 (fun _ : Unit ↦ w j) ∈
            normAttainingNumericalRange (matrixTupleCLM (fun _ : Unit ↦ X k j))}) := by
  let hbr := Matrix.exists_bolotnikovRodman_normalForm hA
  let e := hbr.choose_spec.choose_spec.choose_spec.choose
  let U := hbr.choose_spec.choose_spec.choose_spec.choose_spec.choose
  have hspec := hbr.choose_spec.choose_spec.choose_spec.choose_spec.choose_spec
  exact normAttainingNumericalRange_eq_convexHull_tensorSlot_aux A hbr.choose
    hbr.choose_spec.choose hbr.choose_spec.choose_spec.choose e U hspec.1 hspec.2.1 hspec.2.2

end TensorAndBlockLemmas

/-! ### 3. Lemma 3 and Theorem 6 (`main thm`) for Doubly Commuting Tuples -/

section DoublyCommutingMain

/-- **Lemma 3 (`\label{doubly}`, `main.tex:138-140`)**: for any finite doubly commuting tuple of
matrices `A : Fin d → Matrix n n ℂ`, the norm-attaining joint numerical range `𝒱(A)` is convex. -/
theorem convex_normAttainingNumericalRange_of_isDoublyCommuting {d : ℕ} {n : Type*} [Fintype n]
    [DecidableEq n] {A : Fin d → Matrix n n ℂ} (hA : Matrix.IsDoublyCommuting A) :
    Convex ℝ (normAttainingNumericalRange (matrixTupleCLM A)) := by
  rw [normAttainingNumericalRange_eq_convexHull_tensorSlot hA]
  exact convex_convexHull ℝ _

/-- For any finite doubly commuting tuple of matrices `A : Fin d → Matrix n n ℂ`, the joint
maximal numerical range `W₀(A)` is convex (equal to `𝒱(A)` in finite dimensions). -/
theorem convex_jointMaximalNumericalRange_of_isDoublyCommuting {d : ℕ} {n : Type*} [Fintype n]
    [DecidableEq n] {A : Fin d → Matrix n n ℂ} (hA : Matrix.IsDoublyCommuting A) :
    Convex ℝ (jointMaximalNumericalRange (matrixTupleCLM A)) := by
  rw [← normAttainingNumericalRange_eq_jointMaximalNumericalRange]
  exact convex_normAttainingNumericalRange_of_isDoublyCommuting hA

/-- **Theorem 6 (`\label{main thm}`, `main.tex:228-242`)**: for every finite doubly commuting tuple
of complex matrices `A : Fin d → Matrix n n ℂ`, the squared distance to scalar tuples equals the
supremum variance:
`distScalarTuple (matrixTupleCLM A) ^ 2 = supTupleVariance (matrixTupleCLM A)`. -/
theorem distScalarTuple_sq_eq_supTupleVariance_of_isDoublyCommuting {d : ℕ} {n : Type*}
    [Fintype n] [DecidableEq n] {A : Fin d → Matrix n n ℂ} (hA : Matrix.IsDoublyCommuting A) :
    distScalarTuple (matrixTupleCLM A) ^ 2 = supTupleVariance (matrixTupleCLM A) := by
  by_cases hn : Nonempty n
  · have hA0 : Matrix.IsDoublyCommuting
        (fun j ↦ A j - bestScalarApprox (matrixTupleCLM A) j • (1 : Matrix n n ℂ)) :=
      hA.sub_smul_one _
    have hconv : Convex ℝ (jointMaximalNumericalRange (centeredTuple (matrixTupleCLM A))) := by
      rw [centeredTuple_def, ← matrixTupleCLM_sub_smul_one]
      exact convex_jointMaximalNumericalRange_of_isDoublyCommuting hA0
    exact (supTupleVariance_eq_distScalarTuple_sq_of_convex hconv).symm
  · rw [not_nonempty_iff] at hn
    have hcol : ∀ z : EuclideanSpace ℂ (Fin d),
        ‖columnOp (shiftScalar (matrixTupleCLM A) z)‖ = 0 := fun z ↦
      le_antisymm (opNorm_le_bound _ le_rfl fun x ↦ by simp [Subsingleton.elim x 0])
        (norm_nonneg _)
    have hd : distScalarTuple (matrixTupleCLM A) = 0 := by
      simp [distScalarTuple_def, hcol]
    have hv : supTupleVariance (matrixTupleCLM A) = 0 := by
      have hempty : ({x : EuclideanSpace ℂ n | ‖x‖ = 1} : Set (EuclideanSpace ℂ n)) = ∅ := by
        ext x; simp [Subsingleton.elim x 0]
      simp [supTupleVariance_def, hempty]
    rw [hd, hv, zero_pow two_ne_zero]

/-- **Attainment in Theorem 6 (`\label{main thm}`, `main.tex:229, 233-242`)**: for every finite
doubly commuting tuple `A : Fin d → Matrix n n ℂ` with `[Nonempty n]`, there exists a unit vector
`x : EuclideanSpace ℂ n` attaining
`tupleVariance (matrixTupleCLM A) x = distScalarTuple (matrixTupleCLM A) ^ 2`. -/
theorem exists_unit_tupleVariance_eq_distScalarTuple_sq_of_isDoublyCommuting {d : ℕ} {n : Type*}
    [Fintype n] [DecidableEq n] [Nonempty n] {A : Fin d → Matrix n n ℂ}
    (hA : Matrix.IsDoublyCommuting A) :
    ∃ x : EuclideanSpace ℂ n, ‖x‖ = 1 ∧
      tupleVariance (matrixTupleCLM A) x = distScalarTuple (matrixTupleCLM A) ^ 2 := by
  let z0 := bestScalarApprox (matrixTupleCLM A)
  let A0 : Fin d → Matrix n n ℂ := fun j ↦ A j - z0 j • (1 : Matrix n n ℂ)
  have hconv : Convex ℝ (normAttainingNumericalRange (matrixTupleCLM A0)) :=
    convex_normAttainingNumericalRange_of_isDoublyCommuting (hA.sub_smul_one z0)
  have hBJ : IsBirkhoffJamesOrthogonalToScalars (matrixTupleCLM A0) := by
    change IsBirkhoffJamesOrthogonalToScalars
      (matrixTupleCLM (fun j ↦ A j - z0 j • (1 : Matrix n n ℂ)))
    rw [matrixTupleCLM_sub_smul_one, ← centeredTuple_def]
    exact isBirkhoffJamesOrthogonalToScalars_centeredTuple (matrixTupleCLM A)
  obtain ⟨x, hx1, hxnorm, hxinner⟩ :=
    (isBirkhoffJamesOrthogonalToScalars_iff_exists_normAttaining hconv).mp hBJ
  refine ⟨x, hx1, ?_⟩
  rw [← tupleVariance_shiftScalar z0 hx1]
  have hA0' : shiftScalar (matrixTupleCLM A) z0 = matrixTupleCLM A0 :=
    (matrixTupleCLM_sub_smul_one A z0).symm
  rw [hA0', tupleVariance_def, hxnorm]
  simp_rw [hxinner, norm_zero, zero_pow two_ne_zero, Finset.sum_const_zero, sub_zero]
  rw [← hA0', ← centeredTuple_def, norm_columnOp_centeredTuple]

private lemma tupleVariance_conjCLM {ι V₁ V₂ : Type*} [Fintype ι] [NormedAddCommGroup V₁]
    [InnerProductSpace ℂ V₁] [NormedAddCommGroup V₂] [InnerProductSpace ℂ V₂]
    (Φ : V₁ ≃ₗᵢ[ℂ] V₂) (T : ι → V₂ →L[ℂ] V₂) (y : V₁) :
    tupleVariance (fun j ↦ (Φ.symm : V₂ →L[ℂ] V₁) ∘L T j ∘L (Φ : V₁ →L[ℂ] V₂)) y =
      tupleVariance T (Φ y) :=
  tupleVariance_linearIsometryEquiv_conj Φ T y

/-- **Theorem 6 for finite-dimensional Hilbert spaces (`main.tex:99, 228-242`)**: every doubly
commuting tuple `T : Fin d → H →L[ℂ] H` on a finite-dimensional complex Hilbert space `H`
satisfies `distScalarTuple T ^ 2 = supTupleVariance T`. -/
theorem distScalarTuple_sq_eq_supTupleVariance_of_isDoublyCommuting_clm {d : ℕ} {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] [FiniteDimensional ℂ H]
    {T : Fin d → H →L[ℂ] H} (hT : OperatorDilation.IsDoublyCommuting T) :
    distScalarTuple T ^ 2 = supTupleVariance T := by
  let m := Module.finrank ℂ H
  let b : OrthonormalBasis (Fin m) ℂ H := stdOrthonormalBasis ℂ H
  let T₀ : Fin d → EuclideanSpace ℂ (Fin m) →L[ℂ] EuclideanSpace ℂ (Fin m) :=
    fun j ↦ (b.repr : H →L[ℂ] EuclideanSpace ℂ (Fin m)) ∘L T j ∘L
      (b.repr.symm : EuclideanSpace ℂ (Fin m) →L[ℂ] H)
  let A : Fin d → Matrix (Fin m) (Fin m) ℂ :=
    fun j ↦ (Matrix.toEuclideanCLM (n := Fin m) (𝕜 := ℂ)).symm (T₀ j)
  have hfun : (fun i ↦ Matrix.toEuclideanCLM (𝕜 := ℂ) (A i)) = T₀ :=
    funext fun j ↦ (Matrix.toEuclideanCLM (n := Fin m) (𝕜 := ℂ)).apply_symm_apply (T₀ j)
  have hAT₀ : matrixTupleCLM A = T₀ := by
    funext j
    rw [matrixTupleCLM_apply]
    exact congrFun hfun j
  have hA_dc : Matrix.IsDoublyCommuting A := by
    rw [← Matrix.isDoublyCommuting_toEuclideanCLM_iff, hfun, OperatorDilation.isDoublyCommuting_iff]
    rw [OperatorDilation.isDoublyCommuting_iff] at hT
    have hadj : ∀ j : Fin d, (T₀ j).adjoint =
        (b.repr : H →L[ℂ] EuclideanSpace ℂ (Fin m)) ∘L (T j).adjoint ∘L
          (b.repr.symm : EuclideanSpace ℂ (Fin m) →L[ℂ] H) := fun j ↦ by
      ext v : 1
      refine ext_inner_left ℂ fun u ↦ ?_
      rw [ContinuousLinearMap.adjoint_inner_right]
      calc ⟪b.repr (T j (b.repr.symm u)), v⟫_ℂ
          = ⟪b.repr (T j (b.repr.symm u)), b.repr (b.repr.symm v)⟫_ℂ := by
              rw [b.repr.apply_symm_apply]
        _ = ⟪T j (b.repr.symm u), b.repr.symm v⟫_ℂ := b.repr.inner_map_map _ _
        _ = ⟪b.repr.symm u, (T j).adjoint (b.repr.symm v)⟫_ℂ :=
              (ContinuousLinearMap.adjoint_inner_right _ _ _).symm
        _ = ⟪b.repr (b.repr.symm u), b.repr ((T j).adjoint (b.repr.symm v))⟫_ℂ :=
              (b.repr.inner_map_map _ _).symm
        _ = ⟪u, b.repr ((T j).adjoint (b.repr.symm v))⟫_ℂ := by
              rw [b.repr.apply_symm_apply]
    have hcomp : ∀ (S₁ S₂ : H →L[ℂ] H),
        ((b.repr : H →L[ℂ] EuclideanSpace ℂ (Fin m)) ∘L S₁ ∘L
          (b.repr.symm : EuclideanSpace ℂ (Fin m) →L[ℂ] H)) ∘L
        ((b.repr : H →L[ℂ] EuclideanSpace ℂ (Fin m)) ∘L S₂ ∘L
          (b.repr.symm : EuclideanSpace ℂ (Fin m) →L[ℂ] H)) =
        (b.repr : H →L[ℂ] EuclideanSpace ℂ (Fin m)) ∘L (S₁ ∘L S₂) ∘L
          (b.repr.symm : EuclideanSpace ℂ (Fin m) →L[ℂ] H) := fun S₁ S₂ ↦ by
      ext v : 1
      change b.repr (S₁ (b.repr.symm (b.repr (S₂ (b.repr.symm v))))) =
        b.repr (S₁ (S₂ (b.repr.symm v)))
      rw [b.repr.symm_apply_apply]
    refine ⟨fun i j ↦ ?_, fun i j hij ↦ ?_⟩
    · dsimp only [T₀]; rw [hcomp, hcomp, hT.1 i j]
    · dsimp only [T₀]; rw [hadj j, hcomp, hcomp, hT.2 i j hij]
  have hdist : distScalarTuple T₀ = distScalarTuple T := by
    simp only [distScalarTuple_def]
    refine iInf_congr fun z ↦ ?_
    have hshift : shiftScalar T₀ z = fun j ↦
        (b.repr : H →L[ℂ] EuclideanSpace ℂ (Fin m)) ∘L shiftScalar T z j ∘L
          (b.repr.symm : EuclideanSpace ℂ (Fin m) →L[ℂ] H) := by
      ext j v
      simp only [shiftScalar_apply, T₀, sub_apply, comp_apply, smul_apply, id_apply,
        LinearIsometryEquiv.coe_coe'', map_sub, map_smul, b.repr.apply_symm_apply]
    rw [hshift]
    exact norm_columnOp_linearIsometryEquiv_conj b.repr.symm (shiftScalar T z)
  have hvar : supTupleVariance T₀ = supTupleVariance T := by
    simp only [supTupleVariance_def]
    congr 1; ext r
    refine ⟨fun ⟨y, hy1, hyr⟩ ↦ ⟨b.repr.symm y, by simpa using hy1, ?_⟩,
      fun ⟨x, hx1, hxr⟩ ↦ ⟨b.repr x, by simpa using hx1, ?_⟩⟩
    · rw [← hyr]; exact (tupleVariance_conjCLM b.repr.symm T y).symm
    · rw [← hxr]
      exact (tupleVariance_conjCLM b.repr.symm T (b.repr x)).trans (by rw [b.repr.symm_apply_apply])
  rw [← hdist, ← hvar, ← hAT₀]
  exact distScalarTuple_sq_eq_supTupleVariance_of_isDoublyCommuting hA_dc

end DoublyCommutingMain

end Papers.arxiv_2206_01503
