module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alexander Barvinok, "Computing the theta
   function", arXiv:2208.05405, https://arxiv.org/abs/2208.05405. Original paper copyright (c)
   2022 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.LinearAlgebra.Matrix.OrthogonalProjectionMinor
public import PaperLib.NumberTheory.GeometryOfNumbers.LatticeTheta
public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.LinearAlgebra.Matrix.Rank
public import Papers.arxiv_2208_05405.Defs

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Topology.Algebra.InfiniteSum.Order
import TauCeti.Analysis.Matrix.L2OpNorm
import TauCeti.Analysis.Normed.Ring.InfiniteSum

/-!
# Integer Points in a Subspace (Sections 2.2 and 5)

This module formalizes Section 2.2 and Section 5 of Alexander Barvinok,
*Computing the theta function* (`arXiv:2208.05405`):

1. The kernel subspace `kerSubspace A = ker A` and subspace lattice `kerLattice A = ℤⁿ ∩ ker A`
   for an `m × n` integer matrix `A`, with discreteness and theta-series representation.
2. Lemma 5.3: `‖A‖⁻¹ ≤ dist(x, ker A)` for `x ∈ ℤⁿ \ ker A` when `rank A = m`.
3. Lemma 5.4: upper bound `Θ(s I) ≤ exp(2 n e^{-s} / (1 - e^{-s}))` and the tail bound
   `∑_{‖x‖² ≥ k} exp(-s ‖x‖²) ≤ exp(-k)` for `30 n e^{-s} ≤ k ≤ 4 n e^{-1}`.
4. `subspaceSplitMatrix`, membership in `InSimpleDirectThetaRange` for `s ≥ 3`, `t = e^s / 5`,
   and Theorem 5.1 bounding `|Θ(B) - Θ_Λ(s)|`.
5. Example 5.2 explicit and asymptotic `o(1)` error bounds, and Section 5.5 separation between
   subspaces with no short nonzero integer vectors (`Θ_Λ(s) = 1 + o(1)`) and coordinate
   subspaces of dimension `≥ α n` (`Θ_Λ(s) ≥ exp(α n^{1/2 - δ})`).

All results in this module are proved under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`).
-/

namespace Papers.arxiv_2208_05405

open Matrix MeasureTheory Filter
open scoped Real InnerProductSpace Matrix.Norms.L2Operator Topology

public section

/-! ## Section 5.1: Kernel Subspace and Subspace Lattice -/

/-- The real kernel subspace `L = ker (A : ℝⁿ → ℝᵐ)` of an `m × n` integer matrix `A`. -/
@[nolint defsWithUnderscore]
noncomputable def kerSubspace {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℤ) :
    Submodule ℝ (EuclideanSpace ℝ (Fin n)) :=
  LinearMap.ker (Matrix.toEuclideanLin (A.map (Int.cast : ℤ → ℝ)))

theorem kerSubspace_def {m n : ℕ} :
    (@kerSubspace m n) = fun A ↦
      LinearMap.ker (Matrix.toEuclideanLin (A.map (Int.cast : ℤ → ℝ))) := by
  rfl

@[simp, grind =]
theorem mem_kerSubspace_iff {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℤ)
    {v : EuclideanSpace ℝ (Fin n)} :
    v ∈ kerSubspace A ↔ Matrix.toEuclideanLin (A.map (Int.cast : ℤ → ℝ)) v = 0 := by
  rfl

theorem mem_kerSubspace_iff_mulVec {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℤ)
    {v : EuclideanSpace ℝ (Fin n)} :
    v ∈ kerSubspace A ↔ (A.map (Int.cast : ℤ → ℝ)) *ᵥ v.ofLp = 0 := by
  rw [mem_kerSubspace_iff]
  exact ⟨fun h ↦ by simpa [Matrix.toLpLin_apply] using congrArg WithLp.ofLp h,
    fun h ↦ WithLp.ofLp_injective 2 (by simpa [Matrix.toLpLin_apply] using h)⟩

@[grind =]
theorem zVec_mem_kerSubspace_iff {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℤ) (x : Fin n → ℤ) :
    zVec x ∈ kerSubspace A ↔ A *ᵥ x = 0 := by
  rw [mem_kerSubspace_iff_mulVec]
  have hmul : ((A.map (Int.cast : ℤ → ℝ)) *ᵥ (zVec x).ofLp) =
      fun i ↦ ((A *ᵥ x) i : ℝ) := by
    ext i
    simp [Matrix.mulVec, dotProduct]
  rw [hmul]
  exact ⟨fun h ↦ funext fun i ↦
      Int.cast_injective ((congrFun h i).trans Int.cast_zero.symm),
    fun h ↦ funext fun i ↦ by simp [h]⟩

/-- The integer lattice `Λ = ℤⁿ ∩ ker A` of integer points in `kerSubspace A`. -/
@[nolint defsWithUnderscore]
noncomputable def kerLattice {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℤ) :
    Submodule ℤ (EuclideanSpace ℝ (Fin n)) :=
  stdZLattice n ⊓ (kerSubspace A).restrictScalars ℤ

theorem kerLattice_def {m n : ℕ} :
    (@kerLattice m n) = fun A ↦ stdZLattice n ⊓ (kerSubspace A).restrictScalars ℤ := by
  rfl

@[simp, grind =]
theorem mem_kerLattice_iff {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℤ)
    {u : EuclideanSpace ℝ (Fin n)} :
    u ∈ kerLattice A ↔ u ∈ stdZLattice n ∧ u ∈ kerSubspace A := by
  rfl

@[grind =]
theorem zVec_mem_kerLattice_iff {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℤ) (x : Fin n → ℤ) :
    zVec x ∈ kerLattice A ↔ A *ᵥ x = 0 := by
  rw [mem_kerLattice_iff, zVec_mem_kerSubspace_iff]
  exact and_iff_right (zVec_mem_stdZLattice x)

theorem zero_mem_kerLattice {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℤ) :
    (0 : EuclideanSpace ℝ (Fin n)) ∈ kerLattice A :=
  (kerLattice A).zero_mem

instance instDiscreteTopologyKerLattice {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℤ) :
    DiscreteTopology (kerLattice A) := by
  let f : kerLattice A → stdZLattice n := fun u ↦ ⟨u.1, ((mem_kerLattice_iff A).mp u.2).1⟩
  have hf_cont : Continuous f := continuous_subtype_val.subtype_mk _
  have hf_inj : Function.Injective f := fun _ _ h ↦
    Subtype.ext (congrArg (Subtype.val : stdZLattice n → EuclideanSpace ℝ (Fin n)) h)
  rw [discreteTopology_iff_isOpen_singleton]
  intro u
  have hpre : f ⁻¹' ({f u} : Set (stdZLattice n)) = {u} := by
    ext v
    simp [hf_inj.eq_iff]
  rw [← hpre]
  exact (isOpen_discrete {f u}).preimage hf_cont

theorem shiftedTheta_kerLattice_eq {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℤ) (s : ℝ) :
    ZLattice.shiftedTheta (kerLattice A) s 0 =
      ∑' u : kerLattice A, Real.exp (-s * ‖(u : EuclideanSpace ℝ (Fin n))‖ ^ 2) := by
  rw [ZLattice.shiftedTheta_def]
  simp only [sub_zero]

/-! ## Section 5.3: Distance from Off-Subspace Integer Points to `ker A` -/

private lemma toEuclideanLin_one_apply {n : ℕ} (x : EuclideanSpace ℝ (Fin n)) :
    Matrix.toEuclideanLin (1 : Matrix (Fin n) (Fin n) ℝ) x = x :=
  WithLp.ofLp_injective 2 (by simp)

private lemma posDef_mul_transpose_of_rank_eq {m n : ℕ} {A : Matrix (Fin m) (Fin n) ℝ}
    (h_rk : A.rank = m) :
    (A * Aᵀ).PosDef := by
  have hspan : Fintype.card (Fin m) = Module.finrank ℝ (Submodule.span ℝ (Set.range A.row)) := by
    rw [← A.rank_eq_finrank_span_row, h_rk, Fintype.card_fin]
  have hli : LinearIndependent ℝ A.row := linearIndependent_iff_card_eq_finrank_span.mpr hspan
  have hinj : Function.Injective A.vecMul := Matrix.vecMul_injective_iff.mpr hli
  simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using
    Matrix.PosDef.mul_conjTranspose_self A hinj

theorem starProjectionMatrix_orthogonal_kerSubspace {m n : ℕ}
    (A : Matrix (Fin m) (Fin n) ℤ) (h_rk : (A.map (Int.cast : ℤ → ℝ)).rank = m) :
    let Aℝ := A.map (Int.cast : ℤ → ℝ)
    (kerSubspace A)ᗮ.starProjectionMatrix = Aℝᵀ * (Aℝ * Aℝᵀ)⁻¹ * Aℝ := by
  intro Aℝ
  have hpd : (Aℝ * Aℝᵀ).PosDef := posDef_mul_transpose_of_rank_eq h_rk
  have hdet : IsUnit (Aℝ * Aℝᵀ).det := isUnit_iff_ne_zero.mpr hpd.det_pos.ne'
  let P : Matrix (Fin n) (Fin n) ℝ := Aℝᵀ * (Aℝ * Aℝᵀ)⁻¹ * Aℝ
  apply Matrix.toEuclideanLin.injective
  rw [Submodule.starProjectionMatrix_orthogonal]
  ext x i
  have hmem_orth : Matrix.toEuclideanLin P x ∈ (kerSubspace A)ᗮ := by
    rw [Submodule.mem_orthogonal]
    intro y hy
    rw [mem_kerSubspace_iff_mulVec] at hy
    rw [PiLp.inner_apply]
    change ∑ j : Fin n, (P *ᵥ x.ofLp) j * y.ofLp j = 0
    change (P *ᵥ x.ofLp) ⬝ᵥ y.ofLp = 0
    calc
      (P *ᵥ x.ofLp) ⬝ᵥ y.ofLp
        = y.ofLp ⬝ᵥ (Aℝᵀ *ᵥ (((Aℝ * Aℝᵀ)⁻¹ * Aℝ) *ᵥ x.ofLp)) := by
            rw [dotProduct_comm]
            dsimp [P]
            rw [Matrix.mul_assoc Aℝᵀ, ← mulVec_mulVec]
      _ = (Aℝ *ᵥ y.ofLp) ⬝ᵥ (((Aℝ * Aℝᵀ)⁻¹ * Aℝ) *ᵥ x.ofLp) := by
            rw [dotProduct_mulVec, vecMul_transpose]
      _ = 0 := by rw [show Aℝ *ᵥ y.ofLp = 0 from hy, zero_dotProduct]
  have hmem_ker : x - Matrix.toEuclideanLin P x ∈ kerSubspace A := by
    rw [mem_kerSubspace_iff_mulVec]
    have hAP : Aℝ * P = Aℝ := by
      calc
        Aℝ * (Aℝᵀ * (Aℝ * Aℝᵀ)⁻¹ * Aℝ)
          = ((Aℝ * Aℝᵀ) * (Aℝ * Aℝᵀ)⁻¹) * Aℝ := by simp only [Matrix.mul_assoc]
        _ = (1 : Matrix (Fin m) (Fin m) ℝ) * Aℝ := by rw [Matrix.mul_nonsing_inv _ hdet]
        _ = Aℝ := Matrix.one_mul Aℝ
    have hsub : (x - Matrix.toEuclideanLin P x).ofLp = x.ofLp - P *ᵥ x.ofLp := rfl
    rw [hsub, mulVec_sub, mulVec_mulVec, hAP, sub_self]
  have hproj : (kerSubspace A).starProjection x = x - Matrix.toEuclideanLin P x :=
    Submodule.eq_starProjection_of_mem_orthogonal hmem_ker
      (by simpa [sub_sub_cancel] using hmem_orth)
  rw [map_sub, LinearMap.sub_apply, toEuclideanLin_one_apply,
    Submodule.toEuclideanLin_starProjectionMatrix]
  change (x - (kerSubspace A).starProjection x).ofLp i = (Matrix.toEuclideanLin P x).ofLp i
  rw [hproj, sub_sub_cancel]

theorem infDist_kerSubspace_sq_eq_quadForm {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℤ)
    (h_rk : (A.map (Int.cast : ℤ → ℝ)).rank = m) (x : EuclideanSpace ℝ (Fin n)) :
    let Aℝ := A.map (Int.cast : ℤ → ℝ)
    Metric.infDist x (kerSubspace A : Set (EuclideanSpace ℝ (Fin n))) ^ 2 =
      quadForm (Aℝ * Aℝᵀ)⁻¹ (Matrix.toEuclideanLin Aℝ x) := by
  intro Aℝ
  have hpd : (Aℝ * Aℝᵀ).PosDef := posDef_mul_transpose_of_rank_eq h_rk
  have hdet : IsUnit (Aℝ * Aℝᵀ).det := isUnit_iff_ne_zero.mpr hpd.det_pos.ne'
  have hdist : Metric.infDist x (kerSubspace A : Set (EuclideanSpace ℝ (Fin n))) =
      ‖(kerSubspace A)ᗮ.starProjection x‖ := by
    rw [← Submodule.dist_starProjection_eq_infDist, dist_eq_norm,
      Submodule.starProjection_orthogonal_val]
  have hP := starProjectionMatrix_orthogonal_kerSubspace A h_rk
  have hPx : (kerSubspace A)ᗮ.starProjection x =
      Matrix.toEuclideanLin (Aℝᵀ * (Aℝ * Aℝᵀ)⁻¹ * Aℝ) x := by
    have h1 := LinearMap.congr_fun
      (Submodule.toEuclideanLin_starProjectionMatrix (kerSubspace A)ᗮ) x
    simpa [hP] using h1.symm
  rw [hdist, hPx, EuclideanSpace.norm_sq_eq]
  have hlhs : ∑ i : Fin n, ‖(Matrix.toEuclideanLin (Aℝᵀ * (Aℝ * Aℝᵀ)⁻¹ * Aℝ) x) i‖ ^ 2 =
      ((Aℝᵀ * (Aℝ * Aℝᵀ)⁻¹ * Aℝ) *ᵥ x.ofLp) ⬝ᵥ ((Aℝᵀ * (Aℝ * Aℝᵀ)⁻¹ * Aℝ) *ᵥ x.ofLp) := by
    simp only [Matrix.toLpLin_apply, Real.norm_eq_abs, sq_abs]
    simp only [dotProduct, sq]
  let w : Fin m → ℝ := (Aℝ * Aℝᵀ)⁻¹ *ᵥ (Aℝ *ᵥ x.ofLp)
  have hmul : (Aℝᵀ * (Aℝ * Aℝᵀ)⁻¹ * Aℝ) *ᵥ x.ofLp = Aℝᵀ *ᵥ w := by
    rw [Matrix.mul_assoc, ← mulVec_mulVec, ← mulVec_mulVec]
  have hquad : (Aℝᵀ *ᵥ w) ⬝ᵥ (Aℝᵀ *ᵥ w) = (Aℝ *ᵥ x.ofLp) ⬝ᵥ w := by
    calc
      (Aℝᵀ *ᵥ w) ⬝ᵥ (Aℝᵀ *ᵥ w)
        = (Aℝ *ᵥ (Aℝᵀ *ᵥ w)) ⬝ᵥ w := by rw [dotProduct_mulVec, vecMul_transpose]
      _ = (((Aℝ * Aℝᵀ) * (Aℝ * Aℝᵀ)⁻¹) *ᵥ (Aℝ *ᵥ x.ofLp)) ⬝ᵥ w := by
            rw [mulVec_mulVec, mulVec_mulVec]
      _ = (Aℝ *ᵥ x.ofLp) ⬝ᵥ w := by rw [Matrix.mul_nonsing_inv _ hdet, one_mulVec]
  rw [hlhs, hmul, hquad, quadForm_eq_dotProduct]
  rfl

private lemma loewnerLE_opNorm_smul_one_of_isHermitian {m : ℕ} {G : Matrix (Fin m) (Fin m) ℝ}
    (hG : G.IsHermitian) :
    loewnerLE G (‖G‖ • (1 : Matrix (Fin m) (Fin m) ℝ)) := by
  have h1 : (‖G‖ • (1 : Matrix (Fin m) (Fin m) ℝ)).IsHermitian := by simp [IsHermitian]
  rw [loewnerLE_iff_forall_quadForm_le hG h1]
  intro y
  rw [quadForm_def, quadForm_smul, quadForm_one]
  have hcs : ⟪y, Matrix.toEuclideanLin G y⟫_ℝ ≤ ‖y‖ * ‖Matrix.toEuclideanLin G y‖ :=
    real_inner_le_norm _ _
  have hop : ‖Matrix.toEuclideanLin G y‖ ≤ ‖G‖ * ‖y‖ := by
    have hclm : Matrix.toEuclideanLin G y = Matrix.toEuclideanCLM (𝕜 := ℝ) G y := by
      rw [← Matrix.coe_toEuclideanCLM_eq_toEuclideanLin]
      rfl
    rw [hclm, ← Matrix.l2_opNorm_toEuclideanCLM G]
    exact ContinuousLinearMap.le_opNorm _ _
  calc
    ⟪y, Matrix.toEuclideanLin G y⟫_ℝ ≤ ‖y‖ * (‖G‖ * ‖y‖) :=
      hcs.trans (mul_le_mul_of_nonneg_left hop (norm_nonneg y))
    _ = ‖G‖ * ‖y‖ ^ 2 := by ring

/-- **Lemma 5.3**: For an integer matrix `A` with `rank A = m` and `x ∈ ℤⁿ \ ker A`,
`‖A‖⁻¹ ≤ dist(x, ker A)`. -/
theorem opNorm_inv_le_infDist_kerSubspace {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℤ)
    (h_rk : (A.map (Int.cast : ℤ → ℝ)).rank = m) {x : EuclideanSpace ℝ (Fin n)}
    (hx_lat : x ∈ stdZLattice n) (hx_not : x ∉ kerSubspace A) :
    ‖A.map (Int.cast : ℤ → ℝ)‖⁻¹ ≤
      Metric.infDist x (kerSubspace A : Set (EuclideanSpace ℝ (Fin n))) := by
  let Aℝ : Matrix (Fin m) (Fin n) ℝ := A.map (Int.cast : ℤ → ℝ)
  obtain ⟨ξ, rfl⟩ := (mem_stdZLattice_iff).mp hx_lat
  have hAx_ne : A *ᵥ ξ ≠ 0 := fun h0 ↦ hx_not ((zVec_mem_kerSubspace_iff A ξ).mpr h0)
  have h_exists_nz : ∃ i₀ : Fin m, (A *ᵥ ξ) i₀ ≠ 0 := by
    by_contra h_all
    push Not at h_all
    exact hAx_ne (funext h_all)
  obtain ⟨i₀, hi₀⟩ := h_exists_nz
  let y : EuclideanSpace ℝ (Fin m) := Matrix.toEuclideanLin Aℝ (zVec ξ)
  have hy_apply : ∀ i : Fin m, y i = ((A *ᵥ ξ) i : ℝ) := fun i ↦ by
    change (Aℝ *ᵥ (zVec ξ).ofLp) i = ((A *ᵥ ξ) i : ℝ)
    simp [Aℝ, Matrix.mulVec, dotProduct]
  have hy_sq_ge : 1 ≤ ‖y‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq]
    have hi₀_ge : (1 : ℝ) ≤ ‖y i₀‖ ^ 2 := by
      rw [hy_apply i₀, Real.norm_eq_abs, sq_abs]
      have habsR : (1 : ℝ) ≤ |((A *ᵥ ξ) i₀ : ℝ)| := by exact_mod_cast Int.one_le_abs hi₀
      nlinarith [sq_abs ((A *ᵥ ξ) i₀ : ℝ), abs_nonneg ((A *ᵥ ξ) i₀ : ℝ)]
    have hterm_le : ‖y i₀‖ ^ 2 ≤ ∑ i : Fin m, ‖y i‖ ^ 2 :=
      Finset.single_le_sum (f := fun i : Fin m ↦ ‖y i‖ ^ 2) (fun i _ ↦ sq_nonneg _)
        (Finset.mem_univ i₀)
    linarith
  have hA_pos : 0 < ‖Aℝ‖ := by
    by_contra hle
    have hA0 : Aℝ = 0 := norm_eq_zero.mp (le_antisymm (not_lt.mp hle) (norm_nonneg Aℝ))
    have hy0 : y = 0 := by simp [y, hA0]
    rw [hy0, norm_zero, zero_pow two_ne_zero] at hy_sq_ge
    linarith
  let G : Matrix (Fin m) (Fin m) ℝ := Aℝ * Aℝᵀ
  have hG_pd : G.PosDef := posDef_mul_transpose_of_rank_eq h_rk
  obtain ⟨c, hc, hcoerc⟩ := hG_pd.exists_pos_forall_le_dotProduct_mulVec
  have hG_lo : loewnerLE (c • 1) G := by
    have h1 : (c • (1 : Matrix (Fin m) (Fin m) ℝ)).IsHermitian := by simp [IsHermitian]
    rw [loewnerLE_iff_forall_quadForm_le h1 hG_pd.isHermitian]
    intro v
    rw [quadForm_smul, quadForm_one, quadForm_eq_dotProduct]
    have hv := hcoerc v.ofLp
    have hnorm : v.ofLp ⬝ᵥ v.ofLp = ‖v‖ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq]
      simp [dotProduct, sq]
    change c * ‖v‖ ^ 2 ≤ v.ofLp ⬝ᵥ (G *ᵥ v.ofLp)
    rwa [← hnorm]
  have hG_hi : loewnerLE G (‖G‖ • 1) := loewnerLE_opNorm_smul_one_of_isHermitian hG_pd.isHermitian
  obtain ⟨hinv_lo, _⟩ := loewnerLE_inv_of_posDef hG_pd hc hG_lo hG_hi
  have hG_norm : ‖G‖ = ‖Aℝ‖ ^ 2 := by
    have htr : G = (Aℝᵀ)ᴴ * Aℝᵀ := by simp [G, Matrix.conjTranspose_eq_transpose_of_trivial]
    rw [htr, Matrix.l2_opNorm_conjTranspose_mul_self,
      ← Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.l2_opNorm_conjTranspose, sq]
  have hdist_sq : ‖Aℝ‖⁻¹ ^ 2 ≤
      Metric.infDist (zVec ξ) (kerSubspace A : Set (EuclideanSpace ℝ (Fin n))) ^ 2 := by
    rw [infDist_kerSubspace_sq_eq_quadForm A h_rk (zVec ξ)]
    have hq := quadForm_le_of_loewnerLE hinv_lo y
    rw [quadForm_smul, quadForm_one, hG_norm, ← inv_pow] at hq
    calc
      ‖Aℝ‖⁻¹ ^ 2 = ‖Aℝ‖⁻¹ ^ 2 * 1 := (mul_one _).symm
      _ ≤ ‖Aℝ‖⁻¹ ^ 2 * ‖y‖ ^ 2 := mul_le_mul_of_nonneg_left hy_sq_ge (by positivity)
      _ ≤ quadForm G⁻¹ y := hq
  have h_nn : 0 ≤ Metric.infDist (zVec ξ) (kerSubspace A : Set (EuclideanSpace ℝ (Fin n))) :=
    Metric.infDist_nonneg
  nlinarith [inv_nonneg.mpr hA_pos.le]

/-! ## Section 5.4: Scalar Theta Bounds and Tail Estimates -/

private def intEquivNatSumNat : ℤ ≃ ℕ ⊕ ℕ where
  toFun
    | (k : ℕ) => Sum.inl k
    | Int.negSucc k => Sum.inr k
  invFun
    | Sum.inl k => (k : ℤ)
    | Sum.inr k => Int.negSucc k
  left_inv z := by cases z <;> rfl
  right_inv s := by cases s <;> rfl

private lemma exp_neg_mul_nat_sq_le {s : ℝ} (hs : 0 < s) (k : ℕ) :
    Real.exp (-s * (k : ℝ) ^ 2) ≤ Real.exp (-s) ^ k := by
  rw [← Real.exp_nat_mul]
  refine Real.exp_le_exp.mpr ?_
  have hk : (k : ℝ) ≤ (k : ℝ) ^ 2 := by exact_mod_cast Nat.le_self_pow two_ne_zero k
  have hmul := mul_le_mul_of_nonpos_left hk (by linarith : -s ≤ 0)
  linarith

private lemma summable_exp_neg_mul_int_sq {s : ℝ} (hs : 0 < s) :
    Summable fun ξ : ℤ ↦ Real.exp (-s * (ξ : ℝ) ^ 2) := by
  have hq0 : 0 ≤ Real.exp (-s) := (Real.exp_pos (-s)).le
  have hq1 : Real.exp (-s) < 1 := Real.exp_lt_one_iff.mpr (by linarith)
  have hnat : Summable fun k : ℕ ↦ Real.exp (-s * (k : ℝ) ^ 2) :=
    Summable.of_nonneg_of_le (fun _ ↦ (Real.exp_pos _).le) (exp_neg_mul_nat_sq_le hs)
      (summable_geometric_of_lt_one hq0 hq1)
  have hneg : Summable fun k : ℕ ↦ Real.exp (-s * (Int.negSucc k : ℝ) ^ 2) := by
    refine (hnat.comp_injective Nat.succ_injective).congr fun k ↦ congrArg Real.exp ?_
    rw [Int.cast_negSucc, Nat.cast_succ]
    ring
  have hinl : Summable ((fun ξ : ℤ ↦ Real.exp (-s * (ξ : ℝ) ^ 2)) ∘
      intEquivNatSumNat.symm ∘ Sum.inl) :=
    hnat.congr fun k ↦ by simp [intEquivNatSumNat]
  rw [← intEquivNatSumNat.symm.summable_iff]
  exact Summable.sum _ hinl hneg

private lemma tsum_exp_neg_mul_int_sq_le {s : ℝ} (hs : 0 < s) :
    (∑' ξ : ℤ, Real.exp (-s * (ξ : ℝ) ^ 2)) ≤ 1 + 2 * Real.exp (-s) / (1 - Real.exp (-s)) := by
  have hq0 : 0 ≤ Real.exp (-s) := (Real.exp_pos (-s)).le
  have hq1 : Real.exp (-s) < 1 := Real.exp_lt_one_iff.mpr (by linarith)
  have hq_sub : 1 - Real.exp (-s) ≠ 0 := by linarith
  have hgeom : Summable fun k : ℕ ↦ Real.exp (-s) ^ k := summable_geometric_of_lt_one hq0 hq1
  have hnat : Summable fun k : ℕ ↦ Real.exp (-s * (k : ℝ) ^ 2) :=
    Summable.of_nonneg_of_le (fun _ ↦ (Real.exp_pos _).le) (exp_neg_mul_nat_sq_le hs) hgeom
  have hneg : Summable fun k : ℕ ↦ Real.exp (-s * (Int.negSucc k : ℝ) ^ 2) := by
    refine (hnat.comp_injective Nat.succ_injective).congr fun k ↦ congrArg Real.exp ?_
    rw [Int.cast_negSucc, Nat.cast_succ]
    ring
  have h1 : (∑' k : ℕ, Real.exp (-s * (k : ℝ) ^ 2)) ≤ 1 / (1 - Real.exp (-s)) := by
    rw [one_div, ← tsum_geometric_of_lt_one hq0 hq1]
    exact hnat.tsum_le_tsum (exp_neg_mul_nat_sq_le hs) hgeom
  have h2 : (∑' k : ℕ, Real.exp (-s * (Int.negSucc k : ℝ) ^ 2)) ≤
      Real.exp (-s) / (1 - Real.exp (-s)) := by
    have hgeom1 : Summable fun k : ℕ ↦ Real.exp (-s) * Real.exp (-s) ^ k := hgeom.mul_left _
    have hle : ∀ k : ℕ, Real.exp (-s * (Int.negSucc k : ℝ) ^ 2) ≤
        Real.exp (-s) * Real.exp (-s) ^ k := fun k ↦ by
      rw [Int.cast_negSucc, neg_sq, ← pow_succ']
      exact exp_neg_mul_nat_sq_le hs (k + 1)
    calc
      (∑' k : ℕ, Real.exp (-s * (Int.negSucc k : ℝ) ^ 2))
        ≤ ∑' k : ℕ, Real.exp (-s) * Real.exp (-s) ^ k := hneg.tsum_le_tsum hle hgeom1
      _ = Real.exp (-s) * ∑' k : ℕ, Real.exp (-s) ^ k := tsum_mul_left
      _ = Real.exp (-s) / (1 - Real.exp (-s)) := by
            rw [tsum_geometric_of_lt_one hq0 hq1]; ring
  have hinl : Summable ((fun ξ : ℤ ↦ Real.exp (-s * (ξ : ℝ) ^ 2)) ∘
      intEquivNatSumNat.symm ∘ Sum.inl) :=
    hnat.congr fun k ↦ by simp [intEquivNatSumNat]
  rw [← intEquivNatSumNat.symm.tsum_eq, Summable.tsum_sum hinl hneg]
  simp only [intEquivNatSumNat, Equiv.coe_fn_symm_mk, Int.cast_natCast]
  calc
    (∑' k : ℕ, Real.exp (-s * (k : ℝ) ^ 2)) +
        (∑' k : ℕ, Real.exp (-s * (Int.negSucc k : ℝ) ^ 2))
      ≤ 1 / (1 - Real.exp (-s)) + Real.exp (-s) / (1 - Real.exp (-s)) := add_le_add h1 h2
    _ = 1 + 2 * Real.exp (-s) / (1 - Real.exp (-s)) := by
        field_simp [hq_sub]; ring

private lemma posDefTheta_smul_one_eq_pow (n : ℕ) {s : ℝ} (hs : 0 < s) :
    Matrix.posDefTheta (s • (1 : Matrix (Fin n) (Fin n) ℝ)) =
      (∑' ξ : ℤ, Real.exp (-s * (ξ : ℝ) ^ 2)) ^ n := by
  have hnorm : ∀ _ : Fin n, Summable fun ξ : ℤ ↦ ‖Real.exp (-s * (ξ : ℝ) ^ 2)‖ := fun _ ↦
    (summable_exp_neg_mul_int_sq hs).congr fun ξ ↦
      (Real.norm_of_nonneg (Real.exp_pos _).le).symm
  have hprod := TauCeti.prod_tsum_of_summable_norm hnorm
  simp only [Finset.prod_const, Finset.card_fin] at hprod
  rw [hprod, Matrix.posDefTheta_def]
  refine tsum_congr fun x ↦ ?_
  simp only [smul_mulVec, one_mulVec, dotProduct, Pi.smul_apply, smul_eq_mul]
  rw [← Finset.sum_neg_distrib, Real.exp_sum]
  refine Finset.prod_congr rfl fun i _ ↦ congrArg Real.exp (by ring)

/-- **Lemma 5.4(1)**: For `s > 0`, `Θ(s I) ≤ exp(2 n e^{-s} / (1 - e^{-s}))`. -/
theorem posDefTheta_smul_one_le (n : ℕ) {s : ℝ} (hs : 0 < s) :
    Matrix.posDefTheta (s • (1 : Matrix (Fin n) (Fin n) ℝ)) ≤
      Real.exp (2 * (n : ℝ) * Real.exp (-s) / (1 - Real.exp (-s))) := by
  rw [posDefTheta_smul_one_eq_pow n hs]
  have h1d_nn : 0 ≤ ∑' ξ : ℤ, Real.exp (-s * (ξ : ℝ) ^ 2) :=
    tsum_nonneg fun _ ↦ (Real.exp_pos _).le
  have h1d_le : (∑' ξ : ℤ, Real.exp (-s * (ξ : ℝ) ^ 2)) ≤
      Real.exp (2 * Real.exp (-s) / (1 - Real.exp (-s))) :=
    (tsum_exp_neg_mul_int_sq_le hs).trans (by
      linarith [Real.add_one_le_exp (2 * Real.exp (-s) / (1 - Real.exp (-s)))])
  calc
    (∑' ξ : ℤ, Real.exp (-s * (ξ : ℝ) ^ 2)) ^ n
      ≤ (Real.exp (2 * Real.exp (-s) / (1 - Real.exp (-s)))) ^ n :=
        pow_le_pow_left₀ h1d_nn h1d_le n
    _ = Real.exp (2 * (n : ℝ) * Real.exp (-s) / (1 - Real.exp (-s))) := by
        rw [← Real.exp_nat_mul]; congr 1; ring

private lemma exp_two_lt_fifteen_halves : Real.exp 2 < 15 / 2 := by
  have h1 : Real.exp 1 < 272 / 100 := lt_trans Real.exp_one_lt_d9 (by norm_num)
  have hsq : Real.exp 2 = Real.exp 1 ^ 2 := by rw [← Real.exp_nat_mul]; norm_num
  rw [hsq]
  nlinarith [(Real.exp_pos 1).le]

/-- **Lemma 5.4(2)**: For `s > 0` and `30 n e^{-s} ≤ k ≤ 4 n e^{-1}`,
`∑_{x ∈ ℤⁿ, ‖x‖² ≥ k} exp(-s ‖x‖²) ≤ exp(-k)`. -/
theorem tsum_exp_neg_mul_norm_zVec_sq_ge_le (n : ℕ) {s k : ℝ} (_hs : 0 < s)
    (hk_lo : 30 * (n : ℝ) * Real.exp (-s) ≤ k) (hk_hi : k ≤ 4 * (n : ℝ) * Real.exp (-1)) :
    (∑' x : {x : Fin n → ℤ // k ≤ ‖zVec x‖ ^ 2}, Real.exp (-s * ‖zVec x.1‖ ^ 2)) ≤
      Real.exp (-k) := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · have hk0 : k = 0 := by
      simp only [Nat.cast_zero, mul_zero, zero_mul] at hk_lo hk_hi
      linarith
    subst hk0
    rw [tsum_eq_single (⟨0, by simp⟩ : {x : Fin 0 → ℤ // (0 : ℝ) ≤ ‖zVec x‖ ^ 2})
      fun x hx ↦ False.elim (hx (Subtype.ext (funext fun i ↦ Fin.elim0 i)))]
    simp [norm_zVec_sq]
  · have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
    have hk_pos : 0 < k := by
      have : 0 < 30 * (n : ℝ) * Real.exp (-s) := by positivity
      linarith
    let τ : ℝ := s + Real.log (k / (4 * (n : ℝ)))
    have hτ_gt_two : 2 < τ := by
      have hratio : 15 / 2 * Real.exp (-s) ≤ k / (4 * (n : ℝ)) := by
        rw [le_div_iff₀ (by positivity)]
        linarith
      have hlog := Real.log_le_log (by positivity) hratio
      rw [Real.log_mul (by norm_num) (Real.exp_pos _).ne', Real.log_exp] at hlog
      have hlog15 : 2 < Real.log (15 / 2) := by
        rw [Real.lt_log_iff_exp_lt (by norm_num)]
        exact exp_two_lt_fifteen_halves
      dsimp [τ]
      linarith
    have hτ_pos : 0 < τ := by linarith
    have hs_sub_ge : 1 ≤ s - τ := by
      have hratio : k / (4 * (n : ℝ)) ≤ Real.exp (-1) := by
        rw [div_le_iff₀ (by positivity)]
        linarith
      have hlog : Real.log (k / (4 * (n : ℝ))) ≤ -1 :=
        (Real.log_le_log (div_pos hk_pos (by positivity)) hratio).trans_eq (Real.log_exp _)
      dsimp [τ]
      linarith
    have hs_sub_pos : 0 < s - τ := by linarith
    have hterm : ∀ x : {x : Fin n → ℤ // k ≤ ‖zVec x‖ ^ 2},
        Real.exp (-s * ‖zVec x.1‖ ^ 2) ≤
          Real.exp (-τ * k) * Real.exp (-(s - τ) * ‖zVec x.1‖ ^ 2) := fun x ↦ by
      rw [← Real.exp_add]
      exact Real.exp_le_exp.mpr (by nlinarith [x.2])
    have hsub_sum : Summable fun x : Fin n → ℤ ↦ Real.exp (-(s - τ) * ‖zVec x‖ ^ 2) := by
      refine ((Matrix.PosDef.one.smul hs_sub_pos).summable_posDefTheta).congr fun x ↦
        congrArg Real.exp ?_
      rw [← quadForm_zVec, quadForm_smul, quadForm_one, neg_mul]
    have htail_sum : Summable fun x : {x : Fin n → ℤ // k ≤ ‖zVec x‖ ^ 2} ↦
        Real.exp (-s * ‖zVec x.1‖ ^ 2) :=
      Summable.of_nonneg_of_le (fun _ ↦ (Real.exp_pos _).le) hterm
        ((hsub_sum.subtype fun x ↦ k ≤ ‖zVec x‖ ^ 2).mul_left _)
    have hsum_le : (∑' x : {x : Fin n → ℤ // k ≤ ‖zVec x‖ ^ 2},
        Real.exp (-s * ‖zVec x.1‖ ^ 2)) ≤
        Real.exp (-τ * k) * Matrix.posDefTheta ((s - τ) • (1 : Matrix (Fin n) (Fin n) ℝ)) := by
      calc
        (∑' x : {x : Fin n → ℤ // k ≤ ‖zVec x‖ ^ 2}, Real.exp (-s * ‖zVec x.1‖ ^ 2))
          ≤ ∑' x : {x : Fin n → ℤ // k ≤ ‖zVec x‖ ^ 2},
              Real.exp (-τ * k) * Real.exp (-(s - τ) * ‖zVec x.1‖ ^ 2) :=
            htail_sum.tsum_le_tsum hterm
              ((hsub_sum.subtype fun x ↦ k ≤ ‖zVec x‖ ^ 2).mul_left _)
        _ = Real.exp (-τ * k) *
              ∑' x : {x : Fin n → ℤ // k ≤ ‖zVec x‖ ^ 2},
                Real.exp (-(s - τ) * ‖zVec x.1‖ ^ 2) := tsum_mul_left
        _ ≤ Real.exp (-τ * k) * ∑' x : Fin n → ℤ, Real.exp (-(s - τ) * ‖zVec x‖ ^ 2) :=
            mul_le_mul_of_nonneg_left
              (Summable.tsum_subtype_le _ {x : Fin n → ℤ | k ≤ ‖zVec x‖ ^ 2}
                (fun _ ↦ (Real.exp_pos _).le) hsub_sum)
              (Real.exp_pos _).le
        _ = Real.exp (-τ * k) *
              Matrix.posDefTheta ((s - τ) • (1 : Matrix (Fin n) (Fin n) ℝ)) := by
            congr 1
            rw [Matrix.posDefTheta_def]
            refine tsum_congr fun x ↦ congrArg Real.exp ?_
            rw [← quadForm_zVec, quadForm_smul, quadForm_one, neg_mul]
    have hdenom : (1 / 2 : ℝ) ≤ 1 - Real.exp (-(s - τ)) := by
      have hexp : Real.exp (-(s - τ)) ≤ Real.exp (-1) := Real.exp_le_exp.mpr (by linarith)
      linarith [Real.exp_neg_one_lt_half]
    have htheta_exp :
        Matrix.posDefTheta ((s - τ) • (1 : Matrix (Fin n) (Fin n) ℝ)) ≤ Real.exp k := by
      refine (posDefTheta_smul_one_le n hs_sub_pos).trans (Real.exp_le_exp.mpr ?_)
      have hexp_eq : Real.exp (-(s - τ)) = k / (4 * (n : ℝ)) := by
        rw [show -(s - τ) = Real.log (k / (4 * (n : ℝ))) by dsimp [τ]; ring,
          Real.exp_log (div_pos hk_pos (by positivity))]
      have hdiv_le : 2 * (n : ℝ) * Real.exp (-(s - τ)) / (1 - Real.exp (-(s - τ))) ≤
          4 * (n : ℝ) * Real.exp (-(s - τ)) := by
        rw [div_le_iff₀ (by linarith)]
        have hnn : 0 ≤ (n : ℝ) * Real.exp (-(s - τ)) := by positivity
        nlinarith
      calc
        2 * (n : ℝ) * Real.exp (-(s - τ)) / (1 - Real.exp (-(s - τ)))
          ≤ 4 * (n : ℝ) * Real.exp (-(s - τ)) := hdiv_le
        _ = k := by rw [hexp_eq]; field_simp [hn_pos.ne']
    calc
      (∑' x : {x : Fin n → ℤ // k ≤ ‖zVec x‖ ^ 2}, Real.exp (-s * ‖zVec x.1‖ ^ 2))
        ≤ Real.exp (-τ * k) * Real.exp k :=
          hsum_le.trans (mul_le_mul_of_nonneg_left htheta_exp (Real.exp_pos _).le)
      _ = Real.exp (-τ * k + k) := (Real.exp_add _ _).symm
      _ ≤ Real.exp (-k) := Real.exp_le_exp.mpr (by nlinarith)

/-! ## Section 5.5: Subspace-Splitting Matrix and Theorem 5.1 -/

/-- The `n × n` real matrix `s I + t P_{Lᗮ}` having eigenvalue `s` on `L` and `s + t` on `Lᗮ`. -/
@[nolint defsWithUnderscore]
noncomputable def subspaceSplitMatrix {n : ℕ}
    (L : Submodule ℝ (EuclideanSpace ℝ (Fin n))) (s t : ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  s • (1 : Matrix (Fin n) (Fin n) ℝ) + t • Lᗮ.starProjectionMatrix

theorem subspaceSplitMatrix_def {n : ℕ} :
    (@subspaceSplitMatrix n) = fun (L : Submodule ℝ (EuclideanSpace ℝ (Fin n))) (s t : ℝ) ↦
      s • (1 : Matrix (Fin n) (Fin n) ℝ) + t • Lᗮ.starProjectionMatrix := by
  rfl

@[simp, grind =]
theorem subspaceSplitMatrix_apply {n : ℕ} (L : Submodule ℝ (EuclideanSpace ℝ (Fin n)))
    (s t : ℝ) :
    subspaceSplitMatrix L s t =
      s • (1 : Matrix (Fin n) (Fin n) ℝ) + t • Lᗮ.starProjectionMatrix := by
  rfl

theorem isHermitian_subspaceSplitMatrix {n : ℕ}
    (L : Submodule ℝ (EuclideanSpace ℝ (Fin n))) (s t : ℝ) :
    (subspaceSplitMatrix L s t).IsHermitian := by
  rw [subspaceSplitMatrix_apply]
  have h1 : (s • (1 : Matrix (Fin n) (Fin n) ℝ)).IsHermitian := by simp [IsHermitian]
  have h2 : (t • Lᗮ.starProjectionMatrix).IsHermitian := by
    rw [Matrix.IsHermitian, Matrix.conjTranspose_smul, star_trivial,
      (Submodule.isHermitian_starProjectionMatrix Lᗮ).eq]
  exact h1.add h2

theorem toEuclideanLin_subspaceSplitMatrix_of_mem {n : ℕ}
    (L : Submodule ℝ (EuclideanSpace ℝ (Fin n))) (s t : ℝ)
    {v : EuclideanSpace ℝ (Fin n)} (hv : v ∈ L) :
    Matrix.toEuclideanLin (subspaceSplitMatrix L s t) v = s • v := by
  rw [subspaceSplitMatrix_apply, map_add, map_smul, map_smul, LinearMap.add_apply,
    LinearMap.smul_apply, LinearMap.smul_apply, toEuclideanLin_one_apply,
    Submodule.toEuclideanLin_starProjectionMatrix]
  change s • v + t • Lᗮ.starProjection v = s • v
  rw [Submodule.starProjection_orthogonal_apply_eq_zero hv, smul_zero, add_zero]

theorem toEuclideanLin_subspaceSplitMatrix_of_mem_orthogonal {n : ℕ}
    (L : Submodule ℝ (EuclideanSpace ℝ (Fin n))) (s t : ℝ)
    {v : EuclideanSpace ℝ (Fin n)} (hv : v ∈ Lᗮ) :
    Matrix.toEuclideanLin (subspaceSplitMatrix L s t) v = (s + t) • v := by
  rw [subspaceSplitMatrix_apply, map_add, map_smul, map_smul, LinearMap.add_apply,
    LinearMap.smul_apply, LinearMap.smul_apply, toEuclideanLin_one_apply,
    Submodule.toEuclideanLin_starProjectionMatrix]
  change s • v + t • Lᗮ.starProjection v = (s + t) • v
  rw [Submodule.starProjection_eq_self_iff.mpr hv, add_smul]

private lemma quadForm_eq_of_eigenspaces {n : ℕ}
    (L : Submodule ℝ (EuclideanSpace ℝ (Fin n))) {s t : ℝ} {B : Matrix (Fin n) (Fin n) ℝ}
    (hBL : ∀ v ∈ L, B.toEuclideanLin v = s • v)
    (hBL_orth : ∀ v ∈ Lᗮ, B.toEuclideanLin v = (s + t) • v)
    (x : EuclideanSpace ℝ (Fin n)) :
    quadForm B x =
      s * ‖x‖ ^ 2 + t * Metric.infDist x (L : Set (EuclideanSpace ℝ (Fin n))) ^ 2 := by
  let u : EuclideanSpace ℝ (Fin n) := L.starProjection x
  let w : EuclideanSpace ℝ (Fin n) := Lᗮ.starProjection x
  have huL : u ∈ L := L.starProjection_apply_mem x
  have hwL : w ∈ Lᗮ := Lᗮ.starProjection_apply_mem x
  have hsum : u + w = x := L.starProjection_add_starProjection_orthogonal x
  have huw : ⟪u, w⟫_ℝ = 0 := Submodule.inner_right_of_mem_orthogonal huL hwL
  have hxw : ⟪x, w⟫_ℝ = ‖w‖ ^ 2 := by
    calc
      ⟪x, w⟫_ℝ = ⟪u + w, w⟫_ℝ := by rw [hsum]
      _ = ⟪u, w⟫_ℝ + ⟪w, w⟫_ℝ := inner_add_left _ _ _
      _ = ‖w‖ ^ 2 := by rw [huw, zero_add, real_inner_self_eq_norm_sq]
  have hBx : B.toEuclideanLin x = s • x + t • w := by
    calc
      B.toEuclideanLin x = B.toEuclideanLin (u + w) := by rw [hsum]
      _ = B.toEuclideanLin u + B.toEuclideanLin w := map_add _ _ _
      _ = s • u + (s + t) • w := by rw [hBL u huL, hBL_orth w hwL]
      _ = s • (u + w) + t • w := by rw [smul_add, add_smul]; abel
      _ = s • x + t • w := by rw [hsum]
  have hdist : ‖w‖ = Metric.infDist x (L : Set (EuclideanSpace ℝ (Fin n))) := by
    rw [← Submodule.dist_starProjection_eq_infDist, dist_eq_norm,
      ← Submodule.starProjection_orthogonal_val]
  rw [quadForm_def, hBx, inner_add_right, inner_smul_right, inner_smul_right,
    real_inner_self_eq_norm_sq, hxw, hdist]

theorem posDef_subspaceSplitMatrix {n : ℕ}
    (L : Submodule ℝ (EuclideanSpace ℝ (Fin n))) {s t : ℝ} (hs : 0 < s) (ht : 0 ≤ t) :
    (subspaceSplitMatrix L s t).PosDef := by
  rw [posDef_iff_dotProduct_mulVec]
  refine ⟨isHermitian_subspaceSplitMatrix L s t, fun x hx ↦ ?_⟩
  let v : EuclideanSpace ℝ (Fin n) := WithLp.toLp 2 x
  have hv : v ≠ 0 := fun h0 ↦ hx (congrArg WithLp.ofLp h0)
  have hq : star x ⬝ᵥ ((subspaceSplitMatrix L s t) *ᵥ x) =
      quadForm (subspaceSplitMatrix L s t) v := by
    rw [star_trivial, quadForm_eq_dotProduct]
  rw [hq, quadForm_eq_of_eigenspaces L
    (fun w hw ↦ toEuclideanLin_subspaceSplitMatrix_of_mem L s t hw)
    (fun w hw ↦ toEuclideanLin_subspaceSplitMatrix_of_mem_orthogonal L s t hw) v]
  have hnn : 0 ≤ t * Metric.infDist v (L : Set (EuclideanSpace ℝ (Fin n))) ^ 2 :=
    mul_nonneg ht (sq_nonneg _)
  linarith [mul_pos hs (sq_pos_of_pos (norm_pos_iff.mpr hv))]

theorem loewnerLE_subspaceSplitMatrix {n : ℕ}
    (L : Submodule ℝ (EuclideanSpace ℝ (Fin n))) (s : ℝ) {t : ℝ} (ht : 0 ≤ t) :
    loewnerLE (s • (1 : Matrix (Fin n) (Fin n) ℝ)) (subspaceSplitMatrix L s t) := by
  have h1 : (s • (1 : Matrix (Fin n) (Fin n) ℝ)).IsHermitian := by simp [IsHermitian]
  rw [loewnerLE_iff_forall_quadForm_le h1 (isHermitian_subspaceSplitMatrix L s t)]
  intro x
  rw [quadForm_smul, quadForm_one, quadForm_eq_of_eigenspaces L
    (fun w hw ↦ toEuclideanLin_subspaceSplitMatrix_of_mem L s t hw)
    (fun w hw ↦ toEuclideanLin_subspaceSplitMatrix_of_mem_orthogonal L s t hw) x]
  linarith [mul_nonneg ht (sq_nonneg (Metric.infDist x (L : Set (EuclideanSpace ℝ (Fin n)))))]

theorem subspaceSplitMatrix_loewnerLE {n : ℕ}
    (L : Submodule ℝ (EuclideanSpace ℝ (Fin n))) (s : ℝ) {t : ℝ} (ht : 0 ≤ t) :
    loewnerLE (subspaceSplitMatrix L s t) ((s + t) • (1 : Matrix (Fin n) (Fin n) ℝ)) := by
  have h1 : ((s + t) • (1 : Matrix (Fin n) (Fin n) ℝ)).IsHermitian := by simp [IsHermitian]
  rw [loewnerLE_iff_forall_quadForm_le (isHermitian_subspaceSplitMatrix L s t) h1]
  intro x
  rw [quadForm_smul, quadForm_one, quadForm_eq_of_eigenspaces L
    (fun w hw ↦ toEuclideanLin_subspaceSplitMatrix_of_mem L s t hw)
    (fun w hw ↦ toEuclideanLin_subspaceSplitMatrix_of_mem_orthogonal L s t hw) x]
  have hdist_le : Metric.infDist x (L : Set (EuclideanSpace ℝ (Fin n))) ≤ ‖x‖ := by
    rw [← Submodule.dist_starProjection_eq_infDist, dist_eq_norm,
      ← Submodule.starProjection_orthogonal_val]
    exact Lᗮ.norm_starProjection_apply_le x
  have hdist_sq : Metric.infDist x (L : Set (EuclideanSpace ℝ (Fin n))) ^ 2 ≤ ‖x‖ ^ 2 :=
    pow_le_pow_left₀ Metric.infDist_nonneg hdist_le 2
  nlinarith

theorem inSimpleDirectThetaRange_subspaceSplitMatrix {n : ℕ}
    (L : Submodule ℝ (EuclideanSpace ℝ (Fin n))) {s : ℝ} (hs : 3 ≤ s) :
    InSimpleDirectThetaRange s (subspaceSplitMatrix L s (Real.exp s / 5)) := by
  have ht : 0 ≤ Real.exp s / 5 := div_nonneg (Real.exp_pos s).le (by norm_num)
  rw [inSimpleDirectThetaRange_iff, simpleDirectThetaUpper_apply]
  exact ⟨hs, posDef_subspaceSplitMatrix L (by linarith) ht,
    loewnerLE_subspaceSplitMatrix L s ht, subspaceSplitMatrix_loewnerLE L s ht⟩

private lemma posDefTheta_sub_shiftedTheta_kerLattice_eq {m n : ℕ}
    (A : Matrix (Fin m) (Fin n) ℤ) {s t : ℝ} {B : Matrix (Fin n) (Fin n) ℝ}
    (hB : B.PosDef)
    (hBL : ∀ v ∈ kerSubspace A, B.toEuclideanLin v = s • v)
    (hBL_orth : ∀ v ∈ (kerSubspace A)ᗮ, B.toEuclideanLin v = (s + t) • v) :
    let S : Set (Fin n → ℤ) := {x | zVec x ∈ kerSubspace A}
    B.posDefTheta - ZLattice.shiftedTheta (kerLattice A) s 0 =
      ∑' x : (Sᶜ : Set (Fin n → ℤ)), Real.exp (-quadForm B (zVec x.1)) := by
  intro S
  have hB_sum : Summable fun x : Fin n → ℤ ↦ Real.exp (-quadForm B (zVec x)) :=
    hB.summable_posDefTheta.congr fun x ↦ congrArg Real.exp (by rw [quadForm_zVec])
  have hB_eq : B.posDefTheta =
      (∑' x : S, Real.exp (-quadForm B (zVec x.1))) +
        (∑' x : (Sᶜ : Set (Fin n → ℤ)), Real.exp (-quadForm B (zVec x.1))) := by
    rw [Matrix.posDefTheta_def]
    simp_rw [← quadForm_zVec]
    exact (hB_sum.tsum_subtype_add_tsum_subtype_compl S).symm
  let e : S ≃ kerLattice A :=
    { toFun := fun ⟨x, hx⟩ ↦ ⟨zVec x, (mem_kerLattice_iff A).mpr ⟨zVec_mem_stdZLattice x, hx⟩⟩
      invFun := fun ⟨u, hu⟩ ↦
        ⟨Classical.choose ((mem_stdZLattice_iff).mp ((mem_kerLattice_iff A).mp hu).1), by
          have hs := Classical.choose_spec
            ((mem_stdZLattice_iff).mp ((mem_kerLattice_iff A).mp hu).1)
          change zVec _ ∈ kerSubspace A
          rw [hs]
          exact ((mem_kerLattice_iff A).mp hu).2⟩
      left_inv := fun ⟨x, _⟩ ↦ Subtype.ext (zVec_injective
        (Classical.choose_spec ((mem_stdZLattice_iff).mp (zVec_mem_stdZLattice x))))
      right_inv := fun ⟨u, hu⟩ ↦ Subtype.ext
        (Classical.choose_spec ((mem_stdZLattice_iff).mp ((mem_kerLattice_iff A).mp hu).1)) }
  have hker_eq : (∑' x : S, Real.exp (-quadForm B (zVec x.1))) =
      ZLattice.shiftedTheta (kerLattice A) s 0 := by
    rw [shiftedTheta_kerLattice_eq, ← e.tsum_eq]
    refine tsum_congr fun ⟨x, hx⟩ ↦ congrArg Real.exp ?_
    have hxL : zVec x ∈ (kerSubspace A : Set (EuclideanSpace ℝ (Fin n))) := hx
    rw [quadForm_eq_of_eigenspaces (kerSubspace A) hBL hBL_orth (zVec x),
      Metric.infDist_zero_of_mem hxL, zero_pow two_ne_zero, mul_zero, add_zero]
    dsimp [e]
    ring
  rw [hB_eq, hker_eq]
  ring

/-- **Theorem 5.1**: If `‖A‖ ≤ γ` (`γ ≥ 1`), `rank A = m < n`, and `B` is positive definite with
eigenvalue `s > 0` on `ker A` and `s + t` (`t > 0`) on `(ker A)ᗮ`, then
`|Θ(B) - Θ_Λ(s)| ≤ exp(-t / γ² + 2 n e^{-s} / (1 - e^{-s}))`. -/
theorem abs_posDefTheta_sub_shiftedTheta_kerLattice_le {m n : ℕ}
    (A : Matrix (Fin m) (Fin n) ℤ) (h_rk : (A.map (Int.cast : ℤ → ℝ)).rank = m)
    (_h_lt : m < n) {γ s t : ℝ} (hγ1 : 1 ≤ γ)
    (hA : ‖A.map (Int.cast : ℤ → ℝ)‖ ≤ γ) (hs : 0 < s) (ht : 0 < t)
    {B : Matrix (Fin n) (Fin n) ℝ} (hB : B.PosDef)
    (hBL : ∀ v ∈ kerSubspace A, B.toEuclideanLin v = s • v)
    (hBL_orth : ∀ v ∈ (kerSubspace A)ᗮ, B.toEuclideanLin v = (s + t) • v) :
    |B.posDefTheta - ZLattice.shiftedTheta (kerLattice A) s 0| ≤
      Real.exp (-t / γ ^ 2 + 2 * (n : ℝ) * Real.exp (-s) / (1 - Real.exp (-s))) := by
  let S : Set (Fin n → ℤ) := {x | zVec x ∈ kerSubspace A}
  have hdiff := posDefTheta_sub_shiftedTheta_kerLattice_eq A hB hBL hBL_orth
  have hdiff_nn : 0 ≤ B.posDefTheta - ZLattice.shiftedTheta (kerLattice A) s 0 := by
    rw [hdiff]
    exact tsum_nonneg fun _ ↦ (Real.exp_pos _).le
  rw [abs_of_nonneg hdiff_nn, hdiff]
  have hB_sum : Summable fun x : Fin n → ℤ ↦ Real.exp (-quadForm B (zVec x)) :=
    hB.summable_posDefTheta.congr fun x ↦ congrArg Real.exp (by rw [quadForm_zVec])
  have hs_pd : (s • (1 : Matrix (Fin n) (Fin n) ℝ)).PosDef := Matrix.PosDef.one.smul hs
  have hs_sum : Summable fun x : Fin n → ℤ ↦ Real.exp (-s * ‖zVec x‖ ^ 2) := by
    refine hs_pd.summable_posDefTheta.congr fun x ↦ congrArg Real.exp ?_
    rw [← quadForm_zVec, quadForm_smul, quadForm_one, neg_mul]
  have hterm : ∀ x : (Sᶜ : Set (Fin n → ℤ)),
      Real.exp (-quadForm B (zVec x.1)) ≤
        Real.exp (-t / γ ^ 2) * Real.exp (-s * ‖zVec x.1‖ ^ 2) := by
    intro ⟨x, hx⟩
    have hx_not : zVec x ∉ kerSubspace A := hx
    have hdist_ge := opNorm_inv_le_infDist_kerSubspace A h_rk (zVec_mem_stdZLattice x) hx_not
    have hA_pos : 0 < ‖A.map (Int.cast : ℤ → ℝ)‖ := by
      by_contra hle
      have h0 : A.map (Int.cast : ℤ → ℝ) = 0 :=
        norm_eq_zero.mp (le_antisymm (not_lt.mp hle) (norm_nonneg _))
      exact hx_not (by rw [mem_kerSubspace_iff_mulVec, h0, zero_mulVec])
    have hγ_inv :
        γ⁻¹ ≤ Metric.infDist (zVec x) (kerSubspace A : Set (EuclideanSpace ℝ (Fin n))) :=
      (inv_anti₀ hA_pos hA).trans hdist_ge
    have hγ_sq : γ⁻¹ ^ 2 ≤
        Metric.infDist (zVec x) (kerSubspace A : Set (EuclideanSpace ℝ (Fin n))) ^ 2 :=
      pow_le_pow_left₀ (inv_nonneg.mpr (by linarith)) hγ_inv 2
    rw [← Real.exp_add]
    refine Real.exp_le_exp.mpr ?_
    rw [quadForm_eq_of_eigenspaces (kerSubspace A) hBL hBL_orth (zVec x)]
    have hmul : t / γ ^ 2 ≤
        t * Metric.infDist (zVec x) (kerSubspace A : Set (EuclideanSpace ℝ (Fin n))) ^ 2 := by
      calc
        t / γ ^ 2 = t * γ⁻¹ ^ 2 := by ring
        _ ≤ t * Metric.infDist (zVec x) (kerSubspace A : Set (EuclideanSpace ℝ (Fin n))) ^ 2 :=
          mul_le_mul_of_nonneg_left hγ_sq ht.le
    dsimp only
    rw [neg_div, neg_mul]
    linarith
  calc
    (∑' x : (Sᶜ : Set (Fin n → ℤ)), Real.exp (-quadForm B (zVec x.1)))
      ≤ ∑' x : (Sᶜ : Set (Fin n → ℤ)),
          Real.exp (-t / γ ^ 2) * Real.exp (-s * ‖zVec x.1‖ ^ 2) :=
        (hB_sum.subtype (· ∈ Sᶜ)).tsum_le_tsum hterm ((hs_sum.subtype (· ∈ Sᶜ)).mul_left _)
    _ = Real.exp (-t / γ ^ 2) *
          ∑' x : (Sᶜ : Set (Fin n → ℤ)), Real.exp (-s * ‖zVec x.1‖ ^ 2) := tsum_mul_left
    _ ≤ Real.exp (-t / γ ^ 2) * ∑' x : Fin n → ℤ, Real.exp (-s * ‖zVec x‖ ^ 2) :=
        mul_le_mul_of_nonneg_left
          (Summable.tsum_subtype_le _ Sᶜ (fun _ ↦ (Real.exp_pos _).le) hs_sum)
          (Real.exp_pos _).le
    _ = Real.exp (-t / γ ^ 2) * Matrix.posDefTheta (s • (1 : Matrix (Fin n) (Fin n) ℝ)) := by
        congr 1
        rw [Matrix.posDefTheta_def]
        refine tsum_congr fun x ↦ congrArg Real.exp ?_
        rw [← quadForm_zVec, quadForm_smul, quadForm_one, neg_mul]
    _ ≤ Real.exp (-t / γ ^ 2) * Real.exp (2 * (n : ℝ) * Real.exp (-s) / (1 - Real.exp (-s))) :=
        mul_le_mul_of_nonneg_left (posDefTheta_smul_one_le n hs) (Real.exp_pos _).le
    _ = Real.exp (-t / γ ^ 2 + 2 * (n : ℝ) * Real.exp (-s) / (1 - Real.exp (-s))) :=
        (Real.exp_add _ _).symm

/-! ## Section 5.2 & 5.5: Example 5.2 and Short-Vector Separation -/

private lemma exp_neg_example52_s (n : ℕ) (hn : 1 ≤ n) (δ : ℝ) :
    Real.exp (-((1 / 2 + δ) * Real.log (n : ℝ))) = (n : ℝ) ^ (-(1 / 2 + δ)) := by
  rw [Real.rpow_def_of_pos (by exact_mod_cast hn)]
  congr 1
  ring

private lemma natCast_mul_rpow_neg_example52 (n : ℕ) (hn : 1 ≤ n) (δ : ℝ) :
    (n : ℝ) * (n : ℝ) ^ (-(1 / 2 + δ)) = (n : ℝ) ^ (1 / 2 - δ) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  conv_lhs => arg 1; rw [← Real.rpow_one (n : ℝ)]
  rw [← Real.rpow_add hn_pos]
  congr 1
  ring

/-- **Example 5.2 explicit error bound**: For `n ≥ 2`, `δ > 0`, `s = (1 / 2 + δ) * ln n`, and
`t = e^s / 5 = n^{1 / 2 + δ} / 5`,
`|Θ(B) - Θ_Λ(s)| ≤ exp(-n^{1/2 + δ} / (5 γ²) + 2 n^{1/2 - δ} / (1 - n^{-1/2 - δ}))`. -/
theorem abs_posDefTheta_sub_shiftedTheta_kerLattice_example52_le {m n : ℕ}
    (hn : 2 ≤ n) (A : Matrix (Fin m) (Fin n) ℤ) (h_rk : (A.map (Int.cast : ℤ → ℝ)).rank = m)
    (h_lt : m < n) {γ δ : ℝ} (hγ1 : 1 ≤ γ) (hδ : 0 < δ)
    (hA : ‖A.map (Int.cast : ℤ → ℝ)‖ ≤ γ)
    {B : Matrix (Fin n) (Fin n) ℝ} (hB : B.PosDef)
    (hBL : ∀ v ∈ kerSubspace A, B.toEuclideanLin v = ((1 / 2 + δ) * Real.log (n : ℝ)) • v)
    (hBL_orth : ∀ v ∈ (kerSubspace A)ᗮ, B.toEuclideanLin v =
      ((1 / 2 + δ) * Real.log (n : ℝ) + Real.exp ((1 / 2 + δ) * Real.log (n : ℝ)) / 5) • v) :
    |B.posDefTheta - ZLattice.shiftedTheta (kerLattice A) ((1 / 2 + δ) * Real.log (n : ℝ)) 0| ≤
      Real.exp (-(n : ℝ) ^ (1 / 2 + δ) / (5 * γ ^ 2) +
        2 * (n : ℝ) ^ (1 / 2 - δ) / (1 - (n : ℝ) ^ (-(1 / 2 + δ)))) := by
  have hn1 : 1 ≤ n := le_trans (by decide) hn
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn1
  let s : ℝ := (1 / 2 + δ) * Real.log (n : ℝ)
  let t : ℝ := Real.exp s / 5
  have hs_pos : 0 < s := mul_pos (by linarith) (Real.log_pos (by exact_mod_cast hn))
  have ht_pos : 0 < t := div_pos (Real.exp_pos s) (by norm_num)
  have ht_eq : t = (n : ℝ) ^ (1 / 2 + δ) / 5 := by
    dsimp [t, s]
    rw [Real.rpow_def_of_pos hn_pos, mul_comm (Real.log (n : ℝ))]
  refine (abs_posDefTheta_sub_shiftedTheta_kerLattice_le A h_rk h_lt hγ1 hA hs_pos ht_pos
    hB hBL hBL_orth).trans_eq ?_
  congr 1
  rw [ht_eq, exp_neg_example52_s n hn1 δ,
    show 2 * (n : ℝ) * (n : ℝ) ^ (-(1 / 2 + δ)) = 2 * ((n : ℝ) * (n : ℝ) ^ (-(1 / 2 + δ)))
      from by ring,
    natCast_mul_rpow_neg_example52 n hn1 δ]
  ring

/-- In the non-smooth regime `0 < δ ≤ 1 / 2`, if `γ n = o(n^δ)` and `1 ≤ γ n`, the exponential
error bound from Example 5.2 converges to `0` as `n → ∞`. -/
theorem tendsto_example52_bound_atTop {δ : ℝ} (hδ₀ : 0 < δ) (hδ₁ : δ ≤ 1 / 2)
    {γ : ℕ → ℝ} (hγ : ∀ᶠ n in atTop, 1 ≤ γ n)
    (h_o : Asymptotics.IsLittleO atTop γ (fun n : ℕ ↦ (n : ℝ) ^ δ)) :
    Tendsto (fun n : ℕ ↦
      Real.exp (-(n : ℝ) ^ (1 / 2 + δ) / (5 * γ n ^ 2) +
        2 * (n : ℝ) ^ (1 / 2 - δ) / (1 - (n : ℝ) ^ (-(1 / 2 + δ))))) atTop (𝓝 0) := by
  rw [Real.tendsto_exp_comp_nhds_zero]
  have hratio_sq : Tendsto (fun n : ℕ ↦ (γ n / (n : ℝ) ^ δ) ^ 2) atTop (𝓝 0) := by
    simpa using h_o.tendsto_div_nhds_zero.pow 2
  have hratio_pos : ∀ᶠ n : ℕ in atTop, 0 < (γ n / (n : ℝ) ^ δ) ^ 2 := by
    filter_upwards [hγ, eventually_ge_atTop 1] with n hγn hn1
    exact sq_pos_of_pos (div_pos (by linarith)
      (Real.rpow_pos_of_pos (by exact_mod_cast hn1) δ))
  have hinv5 : Tendsto (fun n : ℕ ↦ ((γ n / (n : ℝ) ^ δ) ^ 2)⁻¹ / 5) atTop atTop :=
    (tendsto_inv_nhdsGT_zero.comp (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
      hratio_sq hratio_pos)).atTop_div_const (by norm_num)
  have hneg_rpow : Tendsto (fun n : ℕ ↦ (n : ℝ) ^ (-(1 / 2 + δ))) atTop (𝓝 0) :=
    (tendsto_rpow_neg_atTop (by linarith : 0 < 1 / 2 + δ)).comp tendsto_natCast_atTop_atTop
  have hsecond : Tendsto (fun n : ℕ ↦ 2 / (1 - (n : ℝ) ^ (-(1 / 2 + δ)))) atTop (𝓝 2) := by
    simpa [div_eq_mul_inv] using ((hneg_rpow.const_sub 1).inv₀ (by norm_num)).const_mul 2
  have hbracket : Tendsto (fun n : ℕ ↦
      ((γ n / (n : ℝ) ^ δ) ^ 2)⁻¹ / 5 - 2 / (1 - (n : ℝ) ^ (-(1 / 2 + δ)))) atTop atTop :=
    hinv5.atTop_add hsecond.neg
  have hprod : Tendsto (fun n : ℕ ↦ (n : ℝ) ^ (1 / 2 - δ) *
      (((γ n / (n : ℝ) ^ δ) ^ 2)⁻¹ / 5 - 2 / (1 - (n : ℝ) ^ (-(1 / 2 + δ))))) atTop atTop := by
    refine tendsto_atTop_mono' atTop ?_ hbracket
    filter_upwards [eventually_ge_atTop 1, hbracket.eventually_gt_atTop 0] with n hn1 hbr_pos
    exact le_mul_of_one_le_left hbr_pos.le
      (Real.one_le_rpow (by exact_mod_cast hn1) (by linarith))
  refine (tendsto_neg_atTop_atBot.comp hprod).congr' ?_
  filter_upwards [hγ, eventually_ge_atTop 1] with n hγn hn1
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn1
  have hrpow_eq : (n : ℝ) ^ (1 / 2 + δ) = (n : ℝ) ^ (1 / 2 - δ) * ((n : ℝ) ^ δ) ^ 2 := by
    rw [sq, ← Real.rpow_add hn_pos, ← Real.rpow_add hn_pos]
    congr 1
    ring
  dsimp only [Function.comp_def]
  rw [hrpow_eq, div_pow, inv_div]
  have hγ0 : γ n ≠ 0 := by linarith
  have hd0 : (n : ℝ) ^ δ ≠ 0 := (Real.rpow_pos_of_pos hn_pos δ).ne'
  rw [neg_div, mul_sub, neg_sub, sub_eq_neg_add]
  congr 1
  · field_simp [hγ0, hd0]
  · ring

private lemma abs_posDefTheta_sub_shiftedTheta_le_smooth {m n : ℕ}
    (A : Matrix (Fin m) (Fin n) ℤ) {s t : ℝ} (hs : 0 < s) (ht : 0 < t)
    {B : Matrix (Fin n) (Fin n) ℝ} (hB : B.PosDef)
    (hBL : ∀ v ∈ kerSubspace A, B.toEuclideanLin v = s • v)
    (hBL_orth : ∀ v ∈ (kerSubspace A)ᗮ, B.toEuclideanLin v = (s + t) • v) :
    |B.posDefTheta - ZLattice.shiftedTheta (kerLattice A) s 0| ≤
      Real.exp (2 * (n : ℝ) * Real.exp (-s) / (1 - Real.exp (-s))) - 1 := by
  have hdiff := posDefTheta_sub_shiftedTheta_kerLattice_eq A hB hBL hBL_orth
  have hker_le_B : ZLattice.shiftedTheta (kerLattice A) s 0 ≤ B.posDefTheta := by
    have hnn : 0 ≤ B.posDefTheta - ZLattice.shiftedTheta (kerLattice A) s 0 := by
      rw [hdiff]
      exact tsum_nonneg fun _ ↦ (Real.exp_pos _).le
    linarith
  have hs_pd : (s • (1 : Matrix (Fin n) (Fin n) ℝ)).PosDef := Matrix.PosDef.one.smul hs
  have hB_le_s : B.posDefTheta ≤ Matrix.posDefTheta (s • (1 : Matrix (Fin n) (Fin n) ℝ)) := by
    rw [Matrix.posDefTheta_def, Matrix.posDefTheta_def]
    refine hB.summable_posDefTheta.tsum_le_tsum (fun x ↦ ?_) hs_pd.summable_posDefTheta
    rw [← quadForm_zVec, ← quadForm_zVec, quadForm_smul, quadForm_one,
      quadForm_eq_of_eigenspaces (kerSubspace A) hBL hBL_orth (zVec x)]
    exact Real.exp_le_exp.mpr (by
      linarith [mul_nonneg ht.le (sq_nonneg (Metric.infDist (zVec x)
        (kerSubspace A : Set (EuclideanSpace ℝ (Fin n)))))])
  have h1_le : 1 ≤ ZLattice.shiftedTheta (kerLattice A) s 0 :=
    ZLattice.one_le_shiftedTheta_zero (kerLattice A) hs
  rw [abs_of_nonneg (sub_nonneg.mpr hker_le_B)]
  linarith [posDefTheta_smul_one_le n hs]

/-- **Example 5.2 asymptotic `(5.2.2)`**: For any fixed `δ > 0`, if `rank Aₙ = mₙ < n`,
`‖Aₙ‖ ≤ γₙ` with `1 ≤ γₙ` and `γₙ = o(n^δ)`, and `Bₙ` has eigenvalue `sₙ = (1/2 + δ) ln n` on
`ker Aₙ` and `sₙ + e^{sₙ}/5` on `(ker Aₙ)ᗮ`, then `|Θ(Bₙ) - Θ_{Λₙ}(sₙ)| → 0` as `n → ∞`. -/
theorem tendsto_abs_posDefTheta_sub_shiftedTheta_kerLattice_example52 {δ : ℝ} (hδ : 0 < δ)
    {m : ℕ → ℕ} (A : ∀ n : ℕ, Matrix (Fin (m n)) (Fin n) ℤ)
    (h_rk : ∀ᶠ n in atTop, ((A n).map (Int.cast : ℤ → ℝ)).rank = m n)
    (h_lt : ∀ᶠ n in atTop, m n < n)
    {γ : ℕ → ℝ} (hγ : ∀ᶠ n in atTop, 1 ≤ γ n)
    (hA : ∀ᶠ n in atTop, ‖(A n).map (Int.cast : ℤ → ℝ)‖ ≤ γ n)
    (h_o : Asymptotics.IsLittleO atTop γ (fun n : ℕ ↦ (n : ℝ) ^ δ))
    (B : ∀ n : ℕ, Matrix (Fin n) (Fin n) ℝ)
    (hB : ∀ᶠ n in atTop, (B n).PosDef)
    (hBL : ∀ᶠ n in atTop, ∀ v ∈ kerSubspace (A n),
      (B n).toEuclideanLin v = ((1 / 2 + δ) * Real.log (n : ℝ)) • v)
    (hBL_orth : ∀ᶠ n in atTop, ∀ v ∈ (kerSubspace (A n))ᗮ, (B n).toEuclideanLin v =
      ((1 / 2 + δ) * Real.log (n : ℝ) +
        Real.exp ((1 / 2 + δ) * Real.log (n : ℝ)) / 5) • v) :
    Tendsto (fun n : ℕ ↦
      |(B n).posDefTheta -
        ZLattice.shiftedTheta (kerLattice (A n)) ((1 / 2 + δ) * Real.log (n : ℝ)) 0|)
      atTop (𝓝 0) := by
  by_cases hδ_le : δ ≤ 1 / 2
  · have hbound := tendsto_example52_bound_atTop hδ hδ_le hγ h_o
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hbound
      (Eventually.of_forall fun _ ↦ abs_nonneg _) ?_
    filter_upwards [eventually_ge_atTop 2, h_rk, h_lt, hγ, hA, hB, hBL, hBL_orth] with
      n hn hrk hlt hγn hAn hBn hBLn hBLon
    exact abs_posDefTheta_sub_shiftedTheta_kerLattice_example52_le hn (A n) hrk hlt hγn hδ hAn
      hBn hBLn hBLon
  · have hδ_gt : 1 / 2 < δ := lt_of_not_ge hδ_le
    have hpow_neg : Tendsto (fun n : ℕ ↦ (n : ℝ) ^ (1 / 2 - δ)) atTop (𝓝 0) := by
      have : (fun n : ℕ ↦ (n : ℝ) ^ (1 / 2 - δ)) = fun n : ℕ ↦ (n : ℝ) ^ (-(δ - 1 / 2)) := by
        ext n; ring_nf
      rw [this]
      exact (tendsto_rpow_neg_atTop (by linarith)).comp tendsto_natCast_atTop_atTop
    have hneg_rpow : Tendsto (fun n : ℕ ↦ (n : ℝ) ^ (-(1 / 2 + δ))) atTop (𝓝 0) :=
      (tendsto_rpow_neg_atTop (by linarith : 0 < 1 / 2 + δ)).comp tendsto_natCast_atTop_atTop
    have harg : Tendsto (fun n : ℕ ↦
        2 * (n : ℝ) ^ (1 / 2 - δ) / (1 - (n : ℝ) ^ (-(1 / 2 + δ)))) atTop (𝓝 0) := by
      simpa [div_eq_mul_inv] using
        (hpow_neg.const_mul 2).mul ((hneg_rpow.const_sub 1).inv₀ (by norm_num))
    have hbound : Tendsto (fun n : ℕ ↦
        Real.exp (2 * (n : ℝ) ^ (1 / 2 - δ) / (1 - (n : ℝ) ^ (-(1 / 2 + δ)))) - 1)
        atTop (𝓝 0) := by
      simpa using ((Real.continuous_exp.tendsto 0).comp harg).sub_const 1
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hbound
      (Eventually.of_forall fun _ ↦ abs_nonneg _) ?_
    filter_upwards [eventually_ge_atTop 2, hB, hBL, hBL_orth] with n hn hBn hBLn hBLon
    have hn1 : 1 ≤ n := le_trans (by decide) hn
    have hs_pos : 0 < (1 / 2 + δ) * Real.log (n : ℝ) :=
      mul_pos (by linarith) (Real.log_pos (by exact_mod_cast hn))
    have ht_pos : 0 < Real.exp ((1 / 2 + δ) * Real.log (n : ℝ)) / 5 :=
      div_pos (Real.exp_pos _) (by norm_num)
    refine (abs_posDefTheta_sub_shiftedTheta_le_smooth (A n) hs_pos ht_pos
      hBn hBLn hBLon).trans_eq ?_
    congr 2
    rw [exp_neg_example52_s n hn1 δ,
      show 2 * (n : ℝ) * (n : ℝ) ^ (-(1 / 2 + δ)) = 2 * ((n : ℝ) * (n : ℝ) ^ (-(1 / 2 + δ)))
        from by ring,
      natCast_mul_rpow_neg_example52 n hn1 δ]

/-- **Section 5.5 short-vector nonexistence upper bound**: If `0 < δ < 1 / 2`, `n ≥ 2`,
`30 n^{1/2 - δ} ≤ 4 n e^{-1}`, and no nonzero `u ∈ kerLattice A` satisfies
`‖u‖² ≤ 30 n^{1/2 - δ}`, then `Θ_Λ((1/2 + δ) ln n) ≤ 1 + exp(-30 n^{1/2 - δ})`. -/
theorem shiftedTheta_kerLattice_le_one_add_exp_of_no_short_vec {m n : ℕ}
    (hn : 2 ≤ n) (A : Matrix (Fin m) (Fin n) ℤ) {δ : ℝ} (hδ₀ : 0 < δ) (_hδ₁ : δ < 1 / 2)
    (h_no_short : ¬ ∃ u ∈ kerLattice A,
      u ≠ 0 ∧ ‖u‖ ^ 2 ≤ 30 * (n : ℝ) ^ (1 / 2 - δ))
    (h_hi : 30 * (n : ℝ) ^ (1 / 2 - δ) ≤ 4 * (n : ℝ) * Real.exp (-1)) :
    ZLattice.shiftedTheta (kerLattice A) ((1 / 2 + δ) * Real.log (n : ℝ)) 0 ≤
      1 + Real.exp (-30 * (n : ℝ) ^ (1 / 2 - δ)) := by
  have hn1 : 1 ≤ n := le_trans (by decide) hn
  let s : ℝ := (1 / 2 + δ) * Real.log (n : ℝ)
  let k : ℝ := 30 * (n : ℝ) ^ (1 / 2 - δ)
  have hs_pos : 0 < s := mul_pos (by linarith) (Real.log_pos (by exact_mod_cast hn))
  have hk_lo : 30 * (n : ℝ) * Real.exp (-s) ≤ k := by
    dsimp [k, s]
    rw [mul_assoc, exp_neg_example52_s n hn1 δ, natCast_mul_rpow_neg_example52 n hn1 δ]
  have hsum_lat : Summable fun u : kerLattice A ↦
      Real.exp (-s * ‖(u : EuclideanSpace ℝ (Fin n))‖ ^ 2) := by
    simpa only [sub_zero] using ZLattice.summable_shiftedTheta (kerLattice A) hs_pos 0
  let S0 : Set (kerLattice A) := {0}
  have hsplit := hsum_lat.tsum_subtype_add_tsum_subtype_compl S0
  have hzero_term : (∑' u : S0,
      Real.exp (-s * ‖(u.1 : EuclideanSpace ℝ (Fin n))‖ ^ 2)) = 1 := by
    rw [tsum_eq_single (⟨0, rfl⟩ : S0) fun u hu ↦ False.elim (hu (Subtype.ext u.2))]
    simp
  have htail_le : (∑' u : (S0ᶜ : Set (kerLattice A)),
      Real.exp (-s * ‖(u.1 : EuclideanSpace ℝ (Fin n))‖ ^ 2)) ≤
      ∑' x : {x : Fin n → ℤ // k ≤ ‖zVec x‖ ^ 2}, Real.exp (-s * ‖zVec x.1‖ ^ 2) := by
    let f : (S0ᶜ : Set (kerLattice A)) → {x : Fin n → ℤ // k ≤ ‖zVec x‖ ^ 2} := fun u ↦
      ⟨Classical.choose ((mem_stdZLattice_iff).mp ((mem_kerLattice_iff A).mp u.1.2).1), by
        have hs' := Classical.choose_spec
          ((mem_stdZLattice_iff).mp ((mem_kerLattice_iff A).mp u.1.2).1)
        rw [hs']
        by_contra hlt
        exact h_no_short ⟨(u.1 : EuclideanSpace ℝ (Fin n)), u.1.2,
          fun h0 ↦ u.2 (Subtype.ext h0), (not_le.mp hlt).le⟩⟩
    have hf_inj : Function.Injective f := fun u v huv ↦ by
      apply Subtype.ext
      apply Subtype.ext
      have h1 := Classical.choose_spec
        ((mem_stdZLattice_iff).mp ((mem_kerLattice_iff A).mp u.1.2).1)
      have h2 := Classical.choose_spec
        ((mem_stdZLattice_iff).mp ((mem_kerLattice_iff A).mp v.1.2).1)
      have hch : (f u).1 = (f v).1 := congrArg Subtype.val huv
      dsimp [f] at hch
      rw [← h1, ← h2, hch]
    have hfull : Summable fun x : Fin n → ℤ ↦ Real.exp (-s * ‖zVec x‖ ^ 2) := by
      refine ((Matrix.PosDef.one.smul hs_pos).summable_posDefTheta).congr fun x ↦
        congrArg Real.exp ?_
      rw [← quadForm_zVec, quadForm_smul, quadForm_one, neg_mul]
    refine (hsum_lat.subtype _).tsum_le_tsum_of_inj f hf_inj (fun _ _ ↦ (Real.exp_pos _).le)
      (fun u ↦ ?_) (hfull.subtype fun x ↦ k ≤ ‖zVec x‖ ^ 2)
    have hs' := Classical.choose_spec
      ((mem_stdZLattice_iff).mp ((mem_kerLattice_iff A).mp u.1.2).1)
    change Real.exp (-s * ‖(u.1 : EuclideanSpace ℝ (Fin n))‖ ^ 2) ≤
      Real.exp (-s * ‖zVec (f u).1‖ ^ 2)
    rw [show zVec (f u).1 = (u.1 : EuclideanSpace ℝ (Fin n)) from hs']
  rw [shiftedTheta_kerLattice_eq, ← hsplit, hzero_term]
  have h54 : (∑' x : {x : Fin n → ℤ // k ≤ ‖zVec x‖ ^ 2}, Real.exp (-s * ‖zVec x.1‖ ^ 2)) ≤
      Real.exp (-30 * (n : ℝ) ^ (1 / 2 - δ)) :=
    (tsum_exp_neg_mul_norm_zVec_sq_ge_le n hs_pos hk_lo h_hi).trans_eq
      (congrArg Real.exp (by dsimp [k]; ring))
  linarith

/-- **Section 5.5 asymptotic `1 + o(1)`**: If `0 < δ < 1 / 2` and eventually no nonzero
`u ∈ kerLattice (A n)` has `‖u‖² ≤ 30 n^{1/2 - δ}`, then
`Θ_{Λₙ}((1/2 + δ) ln n) → 1` as `n → ∞`. -/
theorem tendsto_shiftedTheta_kerLattice_one_of_no_short_vec {δ : ℝ} (hδ₀ : 0 < δ)
    (hδ₁ : δ < 1 / 2) {m : ℕ → ℕ} (A : ∀ n : ℕ, Matrix (Fin (m n)) (Fin n) ℤ)
    (h_no_short : ∀ᶠ n in atTop, ¬ ∃ u ∈ kerLattice (A n),
      u ≠ 0 ∧ ‖u‖ ^ 2 ≤ 30 * (n : ℝ) ^ (1 / 2 - δ)) :
    Tendsto (fun n : ℕ ↦
      ZLattice.shiftedTheta (kerLattice (A n)) ((1 / 2 + δ) * Real.log (n : ℝ)) 0)
      atTop (𝓝 1) := by
  have hpow : Tendsto (fun n : ℕ ↦ (n : ℝ) ^ (1 / 2 - δ)) atTop atTop :=
    (tendsto_rpow_atTop (by linarith : 0 < 1 / 2 - δ)).comp tendsto_natCast_atTop_atTop
  have hexp_zero : Tendsto (fun n : ℕ ↦ Real.exp (-30 * (n : ℝ) ^ (1 / 2 - δ))) atTop (𝓝 0) := by
    rw [Real.tendsto_exp_comp_nhds_zero]
    exact (tendsto_neg_atTop_atBot.comp (hpow.const_mul_atTop (by norm_num : (0 : ℝ) < 30))).congr
      fun n ↦ by dsimp only [Function.comp_def]; ring
  have hupper : Tendsto (fun n : ℕ ↦ 1 + Real.exp (-30 * (n : ℝ) ^ (1 / 2 - δ))) atTop (𝓝 1) := by
    simpa using tendsto_const_nhds.add hexp_zero
  have hneg_rpow : Tendsto (fun n : ℕ ↦ (n : ℝ) ^ (-(1 / 2 + δ))) atTop (𝓝 0) :=
    (tendsto_rpow_neg_atTop (by linarith : 0 < 1 / 2 + δ)).comp tendsto_natCast_atTop_atTop
  have hev_hi : ∀ᶠ n : ℕ in atTop, 30 * (n : ℝ) ^ (1 / 2 - δ) ≤ 4 * (n : ℝ) * Real.exp (-1) := by
    have hlt := hneg_rpow.eventually
      (gt_mem_nhds (by positivity : 0 < 4 * Real.exp (-1) / 30))
    filter_upwards [eventually_ge_atTop 1, hlt] with n hn1 hn_lt
    have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn1
    rw [← natCast_mul_rpow_neg_example52 n hn1 δ]
    have h30 : 30 * (n : ℝ) ^ (-(1 / 2 + δ)) ≤ 4 * Real.exp (-1) := by
      rw [← le_div_iff₀' (by norm_num : (0 : ℝ) < 30)]
      exact hn_lt.le
    nlinarith [hn_pos]
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hupper ?_ ?_
  · filter_upwards [eventually_ge_atTop 2] with n hn2
    exact ZLattice.one_le_shiftedTheta_zero (kerLattice (A n))
      (mul_pos (by linarith) (Real.log_pos (by exact_mod_cast hn2)))
  · filter_upwards [eventually_ge_atTop 2, h_no_short, hev_hi] with n hn2 hns hhi
    exact shiftedTheta_kerLattice_le_one_add_exp_of_no_short_vec hn2 (A n) hδ₀ hδ₁ hns hhi

/-- Coordinate subspace of `EuclideanSpace ℝ (Fin n)` spanned by the standard basis vectors
indexed by `I : Finset (Fin n)`. -/
@[nolint defsWithUnderscore]
noncomputable def coordSubspace {n : ℕ} (I : Finset (Fin n)) :
    Submodule ℝ (EuclideanSpace ℝ (Fin n)) :=
  Submodule.span ℝ ((EuclideanSpace.basisFun (Fin n) ℝ) '' (I : Set (Fin n)))

theorem coordSubspace_def {n : ℕ} :
    (@coordSubspace n) = fun (I : Finset (Fin n)) ↦
      Submodule.span ℝ ((EuclideanSpace.basisFun (Fin n) ℝ) '' (I : Set (Fin n))) := by
  rfl

theorem basisFun_mem_coordSubspace {n : ℕ} {I : Finset (Fin n)} {i : Fin n} (hi : i ∈ I) :
    EuclideanSpace.basisFun (Fin n) ℝ i ∈ coordSubspace I :=
  Submodule.subset_span ⟨i, hi, rfl⟩

@[simp, grind =]
theorem mem_coordSubspace_iff {n : ℕ} (I : Finset (Fin n)) {v : EuclideanSpace ℝ (Fin n)} :
    v ∈ coordSubspace I ↔ ∀ j : Fin n, j ∉ I → v j = 0 := by
  constructor
  · intro hv j hj
    induction hv using Submodule.span_induction with
    | mem x hx =>
      rcases hx with ⟨k, hk, rfl⟩
      have hne : k ≠ j := fun h ↦ hj (h ▸ hk)
      simp [EuclideanSpace.basisFun_apply, hne]
    | zero => simp
    | add x y _ _ hx hy => simp [hx, hy]
    | smul a x _ hx => simp [hx]
  · intro hv
    have hv_eq : v = ∑ i : I, v i.1 • EuclideanSpace.basisFun (Fin n) ℝ i.1 := by
      ext k
      change v.ofLp k = (∑ i : I, v i.1 • EuclideanSpace.basisFun (Fin n) ℝ i.1).ofLp k
      rw [WithLp.ofLp_sum, Finset.sum_apply]
      by_cases hk : k ∈ I
      · rw [Finset.sum_eq_single ⟨k, hk⟩]
        · simp [EuclideanSpace.basisFun_apply]
        · intro b _ hb
          have hne : b.1 ≠ k := fun h ↦ hb (Subtype.ext h)
          simp [EuclideanSpace.basisFun_apply, hne]
        · intro hmem
          exact (hmem (Finset.mem_univ _)).elim
      · rw [hv k hk]
        symm
        refine Finset.sum_eq_zero fun b _ ↦ ?_
        have hne : b.1 ≠ k := fun h ↦ hk (h ▸ b.2)
        simp [EuclideanSpace.basisFun_apply, hne]
    rw [hv_eq]
    exact Submodule.sum_mem _ fun i _ ↦ Submodule.smul_mem _ _ (basisFun_mem_coordSubspace i.2)

theorem finrank_coordSubspace {n : ℕ} (I : Finset (Fin n)) :
    Module.finrank ℝ (coordSubspace I) = I.card := by
  let b := (EuclideanSpace.basisFun (Fin n) ℝ).toBasis
  have hli : LinearIndependent ℝ (fun i : I ↦ b i.1) :=
    b.linearIndependent.comp Subtype.val Subtype.val_injective
  have hspan : coordSubspace I = Submodule.span ℝ (Set.range (fun i : I ↦ b i.1)) := by
    rw [coordSubspace_def]
    refine congrArg (Submodule.span ℝ) ?_
    ext v
    simp [b]
  rw [hspan, finrank_span_eq_card hli, Fintype.card_coe]

/-- For all `n ≥ 1`, `δ ≥ 0`, and `α ≥ 0`,
`exp(α n^{1/2 - δ}) ≤ (1 + 2 / n^{1/2 + δ})^{α n}`. -/
theorem exp_le_one_add_div_rpow (n : ℕ) (hn : 1 ≤ n) {α δ : ℝ} (hα : 0 ≤ α) (hδ : 0 ≤ δ) :
    Real.exp (α * (n : ℝ) ^ (1 / 2 - δ)) ≤
      (1 + 2 / (n : ℝ) ^ (1 / 2 + δ)) ^ (α * (n : ℝ)) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  let x : ℝ := 2 / (n : ℝ) ^ (1 / 2 + δ)
  have hx_nn : 0 ≤ x := by positivity
  have hx_le2 : x ≤ 2 :=
    div_le_self (by norm_num) (Real.one_le_rpow (by exact_mod_cast hn) (by linarith))
  have hlog_ge : x / 2 ≤ Real.log (1 + x) := by
    have hdiv : x / 2 ≤ 2 * x / (x + 2) := by
      rw [div_le_div_iff₀ (by norm_num) (by linarith)]
      nlinarith
    exact hdiv.trans (Real.le_log_one_add_of_nonneg hx_nn)
  have hrpow_id : (n : ℝ) * (x / 2) = (n : ℝ) ^ (1 / 2 - δ) := by
    have hx2 : x / 2 = (n : ℝ) ^ (-(1 / 2 + δ)) := by
      dsimp [x]
      rw [div_div, mul_comm ((n : ℝ) ^ (1 / 2 + δ)) 2, ← div_div, div_self two_ne_zero,
        one_div, Real.rpow_neg hn_pos.le]
    rw [hx2, natCast_mul_rpow_neg_example52 n hn δ]
  have hlog_mul : α * (n : ℝ) ^ (1 / 2 - δ) ≤ (α * (n : ℝ)) * Real.log (1 + x) := by
    calc
      α * (n : ℝ) ^ (1 / 2 - δ) = (α * (n : ℝ)) * (x / 2) := by rw [← hrpow_id]; ring
      _ ≤ (α * (n : ℝ)) * Real.log (1 + x) :=
        mul_le_mul_of_nonneg_left hlog_ge (mul_nonneg hα hn_pos.le)
  have hexp := Real.exp_le_exp.mpr hlog_mul
  rwa [mul_comm (α * (n : ℝ)), ← Real.rpow_def_of_pos (by linarith)] at hexp

/-- **Section 5.5 coordinate-subspace exponential lower bound**: If `n ≥ 2`, `δ > 0`, `α ≥ 0`,
and `coordSubspace I ≤ kerSubspace A` with `(I.card : ℝ) ≥ α n`, then
`exp(α n^{1/2 - δ}) ≤ Θ_Λ((1/2 + δ) ln n)`. -/
theorem exp_le_shiftedTheta_kerLattice_of_coordSubspace {m n : ℕ} (hn : 2 ≤ n)
    (A : Matrix (Fin m) (Fin n) ℤ) (I : Finset (Fin n)) (hsub : coordSubspace I ≤ kerSubspace A)
    {α δ : ℝ} (hα : 0 ≤ α) (hδ : 0 < δ) (hdim : α * (n : ℝ) ≤ (I.card : ℝ)) :
    Real.exp (α * (n : ℝ) ^ (1 / 2 - δ)) ≤
      ZLattice.shiftedTheta (kerLattice A) ((1 / 2 + δ) * Real.log (n : ℝ)) 0 := by
  have hn1 : 1 ≤ n := le_trans (by decide) hn
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn1
  let s : ℝ := (1 / 2 + δ) * Real.log (n : ℝ)
  have hs_pos : 0 < s := mul_pos (by linarith) (Real.log_pos (by exact_mod_cast hn))
  have hx_eq : 2 * Real.exp (-s) = 2 / (n : ℝ) ^ (1 / 2 + δ) := by
    dsimp [s]
    rw [exp_neg_example52_s n hn1 δ, Real.rpow_neg hn_pos.le, ← div_eq_mul_inv]
  have hexp_le_pow : Real.exp (α * (n : ℝ) ^ (1 / 2 - δ)) ≤ (1 + 2 * Real.exp (-s)) ^ I.card := by
    have h1 := exp_le_one_add_div_rpow n hn1 hα hδ.le
    have hbase : 1 ≤ 1 + 2 * Real.exp (-s) := by linarith [(Real.exp_pos (-s)).le]
    have hpow := Real.rpow_le_rpow_of_exponent_le hbase hdim
    rw [← hx_eq] at h1
    rw [Real.rpow_natCast] at hpow
    exact h1.trans hpow
  have h1d_ge : 1 + 2 * Real.exp (-s) ≤ ∑' ξ : ℤ, Real.exp (-s * (ξ : ℝ) ^ 2) := by
    let T : Finset ℤ := {0, 1, -1}
    have hsum_T : (∑ ξ ∈ T, Real.exp (-s * (ξ : ℝ) ^ 2)) = 1 + 2 * Real.exp (-s) := by
      have h01 : (0 : ℤ) ∉ ({1, -1} : Finset ℤ) := by decide
      have h1m1 : (1 : ℤ) ∉ ({-1} : Finset ℤ) := by decide
      rw [show T = insert (0 : ℤ) ({1, -1} : Finset ℤ) from rfl, Finset.sum_insert h01,
        Finset.sum_insert h1m1, Finset.sum_singleton]
      simp [two_mul]
    rw [← hsum_T]
    exact (summable_exp_neg_mul_int_sq hs_pos).sum_le_tsum T (fun _ _ ↦ (Real.exp_pos _).le)
  have hpow_le_prod : (1 + 2 * Real.exp (-s)) ^ I.card ≤
      (∑' ξ : ℤ, Real.exp (-s * (ξ : ℝ) ^ 2)) ^ I.card :=
    pow_le_pow_left₀ (by linarith [(Real.exp_pos (-s)).le]) h1d_ge I.card
  have hnorm : ∀ _ : I, Summable fun ξ : ℤ ↦ ‖Real.exp (-s * (ξ : ℝ) ^ 2)‖ := fun _ ↦
    (summable_exp_neg_mul_int_sq hs_pos).congr fun ξ ↦
      (Real.norm_of_nonneg (Real.exp_pos _).le).symm
  have hprod : (∑' ξ : ℤ, Real.exp (-s * (ξ : ℝ) ^ 2)) ^ I.card =
      ∑' y : I → ℤ, Real.exp (-s * ∑ i : I, (y i : ℝ) ^ 2) := by
    have hpt := TauCeti.prod_tsum_of_summable_norm hnorm
    simp only [Finset.prod_const, Finset.card_univ, Fintype.card_coe] at hpt
    rw [hpt]
    refine tsum_congr fun y ↦ ?_
    rw [← Real.exp_sum, ← Finset.mul_sum]
  let liftZ : (I → ℤ) → Fin n → ℤ := fun y j ↦ if hj : j ∈ I then y ⟨j, hj⟩ else 0
  have hmem_ker : ∀ y : I → ℤ, zVec (liftZ y) ∈ kerLattice A := fun y ↦
    (mem_kerLattice_iff A).mpr ⟨zVec_mem_stdZLattice _,
      hsub ((mem_coordSubspace_iff I).mpr fun j hj ↦ by simp [liftZ, hj])⟩
  let emb : (I → ℤ) → kerLattice A := fun y ↦ ⟨zVec (liftZ y), hmem_ker y⟩
  have hemb_inj : Function.Injective emb := fun y₁ y₂ h ↦ funext fun i ↦ by
    have hval := congrArg (fun u : kerLattice A ↦ (u.1 : EuclideanSpace ℝ (Fin n)) i.1) h
    simpa [emb, liftZ, i.2] using hval
  have hnorm_lift : ∀ y : I → ℤ, ‖(emb y : EuclideanSpace ℝ (Fin n))‖ ^ 2 =
      ∑ i : I, (y i : ℝ) ^ 2 := fun y ↦ by
    change ‖zVec (liftZ y)‖ ^ 2 = _
    rw [norm_zVec_sq]
    have hsum_ite : (∑ j : Fin n, (liftZ y j : ℝ) ^ 2) =
        ∑ j : Fin n, if j ∈ I then ∑ i : I, if i.1 = j then (y i : ℝ) ^ 2 else 0 else 0 := by
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      by_cases hj : j ∈ I
      · simp only [liftZ, hj, ↓reduceDIte]
        symm
        rw [Finset.sum_eq_single ⟨j, hj⟩]
        · simp
        · intro b _ hb
          simp [show b.1 ≠ j from fun h ↦ hb (Subtype.ext h)]
        · intro hmem; exact (hmem (Finset.mem_univ _)).elim
      · simp [liftZ, hj]
    rw [hsum_ite]
    simp only [Finset.sum_ite_mem, Finset.univ_inter]
    rw [← Finset.sum_coe_sort I (fun j ↦ ∑ i : I, if i.1 = j then (y i : ℝ) ^ 2 else 0),
      Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ ↦ by simp
  have hsum_I : Summable fun y : I → ℤ ↦ Real.exp (-s * ∑ i : I, (y i : ℝ) ^ 2) := by
    refine ((Matrix.PosDef.one.smul hs_pos).summable_posDefTheta).congr fun y ↦
      congrArg Real.exp ?_
    simp only [smul_mulVec, one_mulVec, dotProduct, Pi.smul_apply, smul_eq_mul]
    rw [neg_mul, Finset.mul_sum]
    congr 1
    exact Finset.sum_congr rfl fun i _ ↦ by ring
  have hsum_lat : Summable fun u : kerLattice A ↦
      Real.exp (-s * ‖(u : EuclideanSpace ℝ (Fin n))‖ ^ 2) := by
    simpa only [sub_zero] using ZLattice.summable_shiftedTheta (kerLattice A) hs_pos 0
  have hle_theta : (∑' y : I → ℤ, Real.exp (-s * ∑ i : I, (y i : ℝ) ^ 2)) ≤
      ZLattice.shiftedTheta (kerLattice A) s 0 := by
    rw [shiftedTheta_kerLattice_eq]
    refine hsum_I.tsum_le_tsum_of_inj emb hemb_inj (fun _ _ ↦ (Real.exp_pos _).le)
      (fun y ↦ ?_) hsum_lat
    rw [hnorm_lift]
  exact hexp_le_pow.trans (hpow_le_prod.trans (hprod.symm ▸ hle_theta))

/-- Concrete witness for a coordinate subspace of dimension `d` in `ℝⁿ` (`d < n`) realized as
`kerSubspace A` for an `(n - d) × n` `{0, 1}` matrix `A` of full row rank and norm `≤ 1`. -/
theorem exists_coordSubspace_matrix {n d : ℕ} (hdn : d < n) :
    ∃ (I : Finset (Fin n)) (A : Matrix (Fin (n - d)) (Fin n) ℤ),
      I.card = d ∧
      kerSubspace A = coordSubspace I ∧
      (A.map (Int.cast : ℤ → ℝ)).rank = n - d ∧
      ‖A.map (Int.cast : ℤ → ℝ)‖ ≤ 1 := by
  let I : Finset (Fin n) := Finset.univ.filter fun j : Fin n ↦ j.1 < d
  have hI_card : I.card = d := by
    have himg : I = (Finset.univ : Finset (Fin d)).image (Fin.castLE hdn.le) := by
      ext j
      simp only [I, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image, Fin.ext_iff,
        Fin.val_castLE]
      exact ⟨fun hj ↦ ⟨⟨j.1, hj⟩, rfl⟩, fun ⟨k, hk⟩ ↦ hk ▸ k.2⟩
    rw [himg, Finset.card_image_of_injective _ (Fin.castLE_injective hdn.le), Finset.card_fin]
  let A : Matrix (Fin (n - d)) (Fin n) ℤ :=
    Matrix.of fun i j ↦ if j.1 = d + i.1 then 1 else 0
  have hA_ker : kerSubspace A = coordSubspace I := by
    ext v
    rw [mem_kerSubspace_iff_mulVec, mem_coordSubspace_iff, funext_iff]
    constructor
    · intro hv j hj
      have hj_ge : d ≤ j.1 := by simpa [I] using hj
      let i : Fin (n - d) := ⟨j.1 - d, by omega⟩
      have hrow : ((A.map (Int.cast : ℤ → ℝ)) *ᵥ v.ofLp) i = v j := by
        simp only [Matrix.mulVec, dotProduct, Matrix.map_apply, Matrix.of_apply, A]
        rw [Finset.sum_eq_single j]
        · have hij : j.1 = d + i.1 := by dsimp [i]; omega
          simp [hij]
        · intro k _ hk
          simp [show k.1 ≠ d + i.1 from fun h ↦ hk (Fin.ext (by dsimp [i] at h; omega))]
        · intro hm; exact (hm (Finset.mem_univ j)).elim
      simpa [hrow] using hv i
    · intro hv i
      let j : Fin n := ⟨d + i.1, by omega⟩
      have hj_not : j ∉ I := by simp [I, j]
      simp only [Matrix.mulVec, dotProduct, Matrix.map_apply, Matrix.of_apply, A]
      rw [Finset.sum_eq_single j]
      · simp [j, hv j hj_not]
      · intro k _ hk
        simp [show k.1 ≠ d + i.1 from fun h ↦ hk (Fin.ext (by dsimp [j]; omega))]
      · intro hm; exact (hm (Finset.mem_univ j)).elim
  have hAAt : (A.map (Int.cast : ℤ → ℝ)) * (A.map (Int.cast : ℤ → ℝ))ᵀ = 1 := by
    ext i k
    simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.map_apply, Matrix.of_apply, A]
    let ji : Fin n := ⟨d + i.1, by omega⟩
    rw [Finset.sum_eq_single ji]
    · by_cases hik : i = k
      · subst hik; simp [ji, Matrix.one_apply_eq]
      · have hne : ji.1 ≠ d + k.1 := by dsimp [ji]; omega
        simp [Matrix.one_apply_ne hik, hne]
    · intro j _ hj
      simp [show j.1 ≠ d + i.1 from fun h ↦ hj (Fin.ext (by dsimp [ji]; omega))]
    · intro hj; exact (hj (Finset.mem_univ ji)).elim
  have h_rk : (A.map (Int.cast : ℤ → ℝ)).rank = n - d := by
    have hr_le : n - d ≤ (A.map (Int.cast : ℤ → ℝ)).rank :=
      calc
        n - d = ((A.map (Int.cast : ℤ → ℝ)) * (A.map (Int.cast : ℤ → ℝ))ᵀ).rank := by
          rw [hAAt, Matrix.rank_one, Fintype.card_fin]
        _ ≤ (A.map (Int.cast : ℤ → ℝ)).rank := Matrix.rank_mul_le_left _ _
    exact le_antisymm (Matrix.rank_le_height _) hr_le
  have hnorm : ‖A.map (Int.cast : ℤ → ℝ)‖ ≤ 1 := by
    have hsq : ‖A.map (Int.cast : ℤ → ℝ)‖ ^ 2 ≤ 1 := by
      have h1 : ‖(A.map (Int.cast : ℤ → ℝ))ᵀ‖ = ‖A.map (Int.cast : ℤ → ℝ)‖ := by
        simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using
          Matrix.l2_opNorm_conjTranspose (A.map (Int.cast : ℤ → ℝ))
      have h2 := Matrix.l2_opNorm_conjTranspose_mul_self (A.map (Int.cast : ℤ → ℝ))ᵀ
      rw [Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.transpose_transpose,
        hAAt, h1, ← sq] at h2
      rw [← h2]
      exact Matrix.l2_opNorm_one_le
    nlinarith [norm_nonneg (A.map (Int.cast : ℤ → ℝ))]
  exact ⟨I, A, hI_card, hA_ker, h_rk, hnorm⟩

end

end Papers.arxiv_2208_05405
