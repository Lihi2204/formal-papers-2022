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

public import Papers.arxiv_2206_01503.DoublyCommuting
public import PaperLib.Analysis.Matrix.TensorSlotRange
public import Mathlib.Analysis.InnerProductSpace.l2Space
public import Mathlib.Analysis.Normed.Lp.lpSpace
public import Mathlib.Analysis.Normed.Operator.Compact.Basic

import PaperLib.Analysis.InnerProductSpace.StampfliConvexity
import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.LinearAlgebra.FiniteDimensional.Defs
import Mathlib.Tactic.TFAE
import TauCeti.Analysis.Matrix.EuclideanLin
import TauCeti.Analysis.Normed.Lp.Diagonal.Basic
import TauCeti.Analysis.Normed.Operator.Compact.Finite.Rank

/-!
# Remarks 1, 2, and 4: Countable Orthogonality, Commuting Matrices, and Sharpness Witnesses

This module formalizes Remarks 1, 2, and 4 from Section 3 of Priyanka Grover and Sushil Singla,
*A distance formula for tuples of operators* (`arXiv:2206.01503`), together with sharpness witnesses
documenting the domain boundaries recorded in `README.md#formalization-notes`, all proved under
standard Lean axioms.

## Main declarations

- `Papers.arxiv_2206_01503.zero_mem_convexHull_normAttaining_of_countable`,
  `Papers.arxiv_2206_01503.isBirkhoffJamesOrthogonalToScalars_of_countable_eigenvectors`:
  unconditional countable-convex-combination sufficiency in Remark 1 (`main.tex:374-382`).
- Remark 1 characterizations for compact operator tuples and finite complex matrix tuples:
  `isBirkhoffJamesOrthogonalToScalars_iff_countable_orthonormal_of_compact` and
  `isBirkhoffJamesOrthogonalToScalars_iff_countable_orthonormal_matrix`.
- `Papers.arxiv_2206_01503.remark1DiagonalOp`,
  `Papers.arxiv_2206_01503.remark1_noncompact_counterexample`: non-compact $\ell^2(\mathbb{N})$
  diagonal operator witnessing Birkhoff–James orthogonality to $\mathbb{C}\boldsymbol{I}$ with no
  norm-attaining unit vector (`README.md#formalization-notes`).
- `Papers.arxiv_2206_01503.convex_normAttainingNumericalRange_fin_two_of_commute`,
  `Papers.arxiv_2206_01503.convex_jointMaximalNumericalRange_fin_two_of_commute`,
  `Papers.arxiv_2206_01503.distScalarTuple_sq_eq_supTupleVariance_fin_two_of_commute`:
  unconditional Remark 2 convexity and variance-distance formula for commuting $2 \times 2$ matrix
  tuples (`main.tex:383`).
- `Papers.arxiv_2206_01503.commutingThreeByThreeCounterexample`,
  `Papers.arxiv_2206_01503.distScalarTuple_sq_gt_supTupleVariance_commuting_three_by_three`:
  commuting pair of $3 \times 3$ matrices violating both $W_0(\boldsymbol{A}^0)$ convexity and
  $\sup_{\|x\|=1} \mathrm{var}_x(\boldsymbol{A}) = \mathrm{dist}(\boldsymbol{A}, \mathbb{C}^d
  \boldsymbol{I})^2$ (`README.md#formalization-notes` for Remark 2, `main.tex:383, 387`).
- `Papers.arxiv_2206_01503.orthogPairInnerSet_eq_variance_sublevel_of_commute`,
  `Papers.arxiv_2206_01503.orthogPairInnerSet_fin_one_empty`: Tsing's constrained bilinear
  identity for commuting matrices with $n \ge 2$ (`main.tex:384-386`) and $n = 1$ emptiness
  witness (`README.md#formalization-notes`).
- `Papers.arxiv_2206_01503.remark4_tfae`: three-way equivalence under convexity of
  $W_0(\boldsymbol{A})$ (`main.tex:392-397`).

## Source correspondence

Corresponds to `main.tex` (Section 3):
- Remark 1 (`main.tex:374-382`): `zero_mem_convexHull_normAttaining_of_countable`,
  `isBirkhoffJamesOrthogonalToScalars_of_countable_eigenvectors`,
  `isBirkhoffJamesOrthogonalToScalars_iff_countable_orthonormal_of_compact`,
  `isBirkhoffJamesOrthogonalToScalars_iff_countable_orthonormal_matrix`,
  `remark1DiagonalOp`, `remark1_noncompact_counterexample`.
- Remark 2 (`main.tex:383-387`): `convex_normAttainingNumericalRange_fin_two_of_commute`,
  `convex_jointMaximalNumericalRange_fin_two_of_commute`,
  `distScalarTuple_sq_eq_supTupleVariance_fin_two_of_commute`,
  `commutingThreeByThreeCounterexample`,
  `distScalarTuple_sq_gt_supTupleVariance_commuting_three_by_three`,
  `orthogPairInnerSet_eq_variance_sublevel_of_commute`, `orthogPairInnerSet_fin_one_empty`.
- Remark 4 (`main.tex:392-397`): `remark4_tfae`.
-/

public section

namespace Papers.arxiv_2206_01503

open ContinuousLinearMap Filter MeasureTheory Set Topology
open scoped ENNReal InnerProductSpace Matrix ComplexConjugate ComplexOrder

/-! ### 1. Remark 1: Countable Orthonormal Characterization and Non-Compact Sharpness -/

section Remark1

variable {ι H : Type*} [Fintype ι] [NormedAddCommGroup H] [InnerProductSpace ℂ H]

/-- **Countable convex-combination step in Remark 1 (`main.tex:380-382`)**: using
`Convex.tsum_mem`, any convergent countable convex combination of points in
`normAttainingNumericalRange A` summing to `0` shows `0 ∈ convexHull ℝ (𝒱(A))`. -/
theorem zero_mem_convexHull_normAttaining_of_countable [CompleteSpace H]
    (A : ι → H →L[ℂ] H) {s : ℕ → ℝ} {x : ℕ → H}
    (hs_nn : ∀ k, 0 ≤ s k) (hs_sum : HasSum s 1)
    (hx_unit : ∀ k, s k ≠ 0 → ‖x k‖ = 1)
    (hx_norm : ∀ k, s k ≠ 0 → ‖columnOp A (x k)‖ = ‖columnOp A‖)
    (hx_zero : ∀ j, HasSum (fun k ↦ (s k : ℂ) * ⟪x k, A j (x k)⟫_ℂ) 0) :
    (0 : EuclideanSpace ℂ ι) ∈ convexHull ℝ (normAttainingNumericalRange A) := by
  let z : ℕ → EuclideanSpace ℂ ι := fun k ↦ WithLp.toLp 2 (fun j ↦ ⟪x k, A j (x k)⟫_ℂ)
  have hz_mem : ∀ k, s k ≠ 0 →
      z k ∈ convexHull ℝ (normAttainingNumericalRange A) := fun k hk ↦
    subset_convexHull ℝ _ <| mem_normAttainingNumericalRange_iff_norm_columnOp.mpr
      ⟨x k, hx_unit k hk, hx_norm k hk, fun _ ↦ rfl⟩
  have hsumm : Summable (fun k ↦ s k • z k) := by
    refine Summable.of_norm_bounded (hs_sum.summable.mul_right ‖columnOp A‖) fun k ↦ ?_
    by_cases hk : s k = 0
    · simp [hk]
    · have hzk_mem : z k ∈ jointNumericalRange A :=
        mem_jointNumericalRange_iff.mpr ⟨x k, hx_unit k hk, fun _ ↦ rfl⟩
      have hzk_bd : ‖z k‖ ≤ ‖columnOp A‖ := by
        simpa [Metric.mem_closedBall, dist_zero_right] using
          jointNumericalRange_subset_closedBall A hzk_mem
      rw [norm_smul, Real.norm_of_nonneg (hs_nn k)]
      exact mul_le_mul_of_nonneg_left hzk_bd (hs_nn k)
  have htsum_mem : (∑' k, s k • z k) ∈ convexHull ℝ (normAttainingNumericalRange A) :=
    (convex_convexHull ℝ _).tsum_mem hs_nn hs_sum hz_mem hsumm
  have htsum_zero : (∑' k, s k • z k) = 0 := by
    ext j
    let proj : EuclideanSpace ℂ ι →+ ℂ :=
      { toFun := fun v ↦ v j
        map_zero' := rfl
        map_add' := fun _ _ ↦ rfl }
    have hproj : HasSum (fun k ↦ (s k : ℂ) * ⟪x k, A j (x k)⟫_ℂ) ((∑' k, s k • z k) j) := by
      have hm := hsumm.hasSum.map proj (PiLp.continuous_apply 2 _ j)
      refine hm.congr_fun fun k ↦ ?_
      change s k • z k j = (s k : ℂ) * ⟪x k, A j (x k)⟫_ℂ
      rw [Complex.real_smul]
    exact (hproj.unique (hx_zero j)).trans rfl
  rwa [← htsum_zero]

/-- **Remark 1 sufficiency (`main.tex:374-382`)**: unconditionally on any complex Hilbert space
`H`, any countable family of norm-attaining eigenvectors with convex weights `s_k` summing to `1`
and `∑' k, s_k ⟨x_k, A_j x_k⟩ = 0` witnesses `IsBirkhoffJamesOrthogonalToScalars A`. -/
theorem isBirkhoffJamesOrthogonalToScalars_of_countable_eigenvectors [CompleteSpace H]
    {A : ι → H →L[ℂ] H} {J : Set ℕ} {s : ℕ → ℝ} {x : ℕ → H}
    (hs_pos : ∀ k ∈ J, 0 < s k) (hs_supp : ∀ k ∉ J, s k = 0) (hs_sum : HasSum s 1)
    (hx_unit : ∀ k ∈ J, ‖x k‖ = 1)
    (hx_eig : ∀ k ∈ J,
      (∑ j, (A j).adjoint ∘L A j) (x k) = ((‖columnOp A‖ ^ 2 : ℝ) : ℂ) • x k)
    (hx_zero : ∀ j, HasSum (fun k ↦ (s k : ℂ) * ⟪x k, A j (x k)⟫_ℂ) 0) :
    IsBirkhoffJamesOrthogonalToScalars A := by
  have hs_nn : ∀ k, 0 ≤ s k := fun k ↦ by
    by_cases hk : k ∈ J
    · exact (hs_pos k hk).le
    · rw [hs_supp k hk]
  have hx_u' : ∀ k, s k ≠ 0 → ‖x k‖ = 1 := fun k hk ↦ by
    by_cases hJ : k ∈ J
    · exact hx_unit k hJ
    · exact (hk (hs_supp k hJ)).elim
  have hx_n' : ∀ k, s k ≠ 0 → ‖columnOp A (x k)‖ = ‖columnOp A‖ := fun k hk ↦ by
    by_cases hJ : k ∈ J
    · exact (norm_columnOp_apply_eq_norm_iff (hx_unit k hJ)).mpr (hx_eig k hJ)
    · exact (hk (hs_supp k hJ)).elim
  have h0_v : (0 : EuclideanSpace ℂ ι) ∈ convexHull ℝ (normAttainingNumericalRange A) :=
    zero_mem_convexHull_normAttaining_of_countable A hs_nn hs_sum hx_u' hx_n' hx_zero
  have h0_w : (0 : EuclideanSpace ℂ ι) ∈ convexHull ℝ (jointMaximalNumericalRange A) :=
    convexHull_mono (normAttainingNumericalRange_subset_jointMaximalNumericalRange A) h0_v
  exact isBirkhoffJamesOrthogonalToScalars_of_zero_mem_convexHull A h0_w

/-- **Remark 1 characterization for compact operator tuples (`main.tex:374-380`)**: when every
component `A j` is compact on a nontrivial complex Hilbert space `H`, `A` is Birkhoff–James
orthogonal to scalar tuples if and only if there exists a (countable) orthonormal family
`{x_k : k ∈ J}` of eigenvectors of `∑ j, A_j^* A_j` for `‖A‖²` with positive weights `s_k`
summing to `1` and `∑' k, s_k ⟨x_k, A_j x_k⟩ = 0`. -/
theorem isBirkhoffJamesOrthogonalToScalars_iff_countable_orthonormal_of_compact
    [CompleteSpace H] [Nontrivial H] {A : ι → H →L[ℂ] H}
    (hA : ∀ j, IsCompactOperator (A j)) :
    IsBirkhoffJamesOrthogonalToScalars A ↔
      ∃ (J : Set ℕ) (s : ℕ → ℝ) (x : ℕ → H),
        (∀ k ∈ J, 0 < s k) ∧ (∀ k ∉ J, s k = 0) ∧ HasSum s 1 ∧
        (∀ a ∈ J, ∀ b ∈ J, a ≠ b → ⟪x a, x b⟫_ℂ = 0) ∧
        (∀ k ∈ J, ‖x k‖ = 1 ∧
          (∑ j, (A j).adjoint ∘L A j) (x k) = ((‖columnOp A‖ ^ 2 : ℝ) : ℂ) • x k) ∧
        (∀ j, HasSum (fun k ↦ (s k : ℂ) * ⟪x k, A j (x k)⟫_ℂ) 0) := by
  classical
  constructor
  · intro hBJ
    have h0_w : (0 : EuclideanSpace ℂ ι) ∈ convexHull ℝ (jointMaximalNumericalRange A) :=
      zero_mem_convexHull_jointMaximalNumericalRange_of_isBirkhoffJamesOrthogonalToScalars hBJ
    rw [← normAttainingNumericalRange_eq_jointMaximalNumericalRange_of_compact hA] at h0_w
    rw [convexHull_eq] at h0_w
    rcases h0_w with ⟨κ, t, c, w, hc_nn, hc_sum, hw_mem, hw_eq⟩
    let t' := t.filter (fun a ↦ 0 < c a)
    have hsum_t' : ∑ a ∈ t', c a = 1 := by
      rw [← hc_sum]
      refine Finset.sum_subset (Finset.filter_subset (fun a ↦ 0 < c a) t) fun a ha hna ↦ ?_
      simp only [t', Finset.mem_filter, ha, true_and, not_lt] at hna
      exact le_antisymm hna (hc_nn a ha)
    have hne_t' : t'.Nonempty :=
      Finset.nonempty_of_sum_ne_zero (by rw [hsum_t']; exact one_ne_zero)
    have hw_eq' : ∑ a ∈ t', c a • w a = 0 := by
      have hcm : t.centerMass c w = 0 := hw_eq
      rw [Finset.centerMass, hc_sum, inv_one, one_smul] at hcm
      rw [← hcm]
      dsimp only [t']
      exact Finset.sum_subset (f := fun a ↦ c a • w a)
        (Finset.filter_subset (fun a ↦ 0 < c a) t) fun a ha hna ↦ by
          simp only [Finset.mem_filter, ha, true_and, not_lt] at hna
          rw [le_antisymm hna (hc_nn a ha), zero_smul]
    choose u hu_unit hu_eig hu_w using fun a (ha : a ∈ t') ↦
      mem_normAttainingNumericalRange_iff.mp (hw_mem a (Finset.filter_subset _ _ ha))
    let m := t'.card
    have hm_pos : 0 < m := Finset.card_pos.mpr hne_t'
    let e_idx := t'.equivFin
    let c' : Fin m → ℝ := fun a ↦ c (e_idx.symm a)
    let u' : Fin m → H := fun a ↦ u (e_idx.symm a) (e_idx.symm a).2
    have hc'_pos : ∀ a, 0 < c' a := fun a ↦ (Finset.mem_filter.mp (e_idx.symm a).2).2
    have hc'_sum : ∑ a : Fin m, c' a = 1 := by
      rw [← hsum_t']
      exact (Fintype.sum_equiv e_idx.symm _ (fun x ↦ c x.1) fun _ ↦ rfl).trans
        (Finset.sum_coe_sort t' c)
    have hu'_eig : ∀ a : Fin m,
        (∑ j, (A j).adjoint ∘L A j) (u' a) = ((‖columnOp A‖ ^ 2 : ℝ) : ℂ) • u' a :=
      fun a ↦ hu_eig (e_idx.symm a) (e_idx.symm a).2
    have hcenter_u : ∀ j : ι, ∑ a : Fin m, (c' a : ℂ) * ⟪u' a, A j (u' a)⟫_ℂ = 0 := by
      intro j
      have hj0 : (∑ a ∈ t', c a • w a) j = 0 := by rw [hw_eq']; rfl
      simp only [WithLp.ofLp_sum, Finset.sum_apply, PiLp.smul_apply, Complex.real_smul] at hj0
      have hsum_e : ∑ a : Fin m, (c' a : ℂ) * ⟪u' a, A j (u' a)⟫_ℂ =
          ∑ a ∈ t', (c a : ℂ) * w a j := by
        refine (Fintype.sum_equiv e_idx.symm _
          (fun x ↦ (c x.1 : ℂ) * ⟪u x.1 x.2, A j (u x.1 x.2)⟫_ℂ) fun _ ↦ rfl).trans ?_
        rw [← Finset.sum_coe_sort t' (fun a ↦ (c a : ℂ) * w a j)]
        refine Finset.sum_congr rfl fun x _ ↦ ?_
        rw [hu_w x.1 x.2 j]
      exact hsum_e.trans hj0
    let E : Submodule ℂ H :=
      LinearMap.ker (ContinuousLinearMap.toLinearMap
        ((∑ j, (A j).adjoint ∘L A j) -
          ((‖columnOp A‖ ^ 2 : ℝ) : ℂ) • ContinuousLinearMap.id ℂ H))
    have hu'_mem_E : ∀ a : Fin m, u' a ∈ E := fun a ↦ by
      change ((∑ j, (A j).adjoint ∘L A j) -
        ((‖columnOp A‖ ^ 2 : ℝ) : ℂ) • ContinuousLinearMap.id ℂ H) (u' a) = 0
      rw [sub_apply, smul_apply, id_apply, sub_eq_zero]
      exact hu'_eig a
    let K : Submodule ℂ H := Submodule.span ℂ (Set.range u')
    have hKE : K ≤ E := Submodule.span_le.mpr <| by
      rintro _ ⟨a, rfl⟩; exact hu'_mem_E a
    have : FiniteDimensional ℂ K := FiniteDimensional.span_of_finite ℂ (Set.finite_range u')
    let r := Module.finrank ℂ K
    let b : OrthonormalBasis (Fin r) ℂ K := stdOrthonormalBasis ℂ K
    let v : Fin m → EuclideanSpace ℂ (Fin r) :=
      fun a ↦ b.repr ⟨u' a, Submodule.subset_span ⟨a, rfl⟩⟩
    have hv_unit : ∀ a : Fin m, ‖v a‖ = 1 := fun a ↦ by
      change ‖b.repr ⟨u' a, _⟩‖ = 1
      rw [b.repr.norm_map]
      exact hu_unit (e_idx.symm a) (e_idx.symm a).2
    let T : Matrix (Fin r) (Fin r) ℂ := ∑ a : Fin m, (c' a : ℂ) • rankOneMatrix (v a) (v a)
    have hT_psd : T.PosSemidef :=
      Matrix.posSemidef_sum Finset.univ fun a _ ↦
        (posSemidef_rankOneMatrix_self (v a)).smul (Complex.zero_le_real.mpr (hc'_pos a).le)
    let ev := hT_psd.isHermitian.eigenvectorBasis
    let lam := hT_psd.isHermitian.eigenvalues
    have hT_eq : T = ∑ i : Fin r, ((lam i : ℝ) : ℂ) • rankOneMatrix (ev i) (ev i) :=
      posSemidef_eq_sum_rankOneMatrix hT_psd
    have hlam_nn : ∀ i : Fin r, 0 ≤ lam i := hT_psd.eigenvalues_nonneg
    have htr_T : T.trace = 1 := by
      simp only [T, Matrix.trace_sum, Matrix.trace_smul, trace_rankOneMatrix,
        inner_self_eq_norm_sq_to_K, RCLike.ofReal_eq_complex_ofReal, hv_unit, one_pow,
        Complex.ofReal_one, smul_eq_mul, mul_one, ← Complex.ofReal_sum, hc'_sum]
    have hlam_sum : ∑ i : Fin r, lam i = 1 := by
      have hC : ∑ i : Fin r, (lam i : ℂ) = 1 := by
        simpa [hT_eq, Matrix.trace_sum, Matrix.trace_smul, smul_eq_mul, trace_rankOneMatrix,
          ev.orthonormal.1] using htr_T
      exact_mod_cast hC
    let x_vec : Fin r → H := fun i ↦ (b.repr.symm (ev i) : H)
    have hx_orth : ∀ i₁ i₂ : Fin r, ⟪x_vec i₁, x_vec i₂⟫_ℂ = if i₁ = i₂ then 1 else 0 :=
      fun i₁ i₂ ↦ by
        change ⟪b.repr.symm (ev i₁), b.repr.symm (ev i₂)⟫_ℂ = _
        rw [b.repr.symm.inner_map_map]
        exact orthonormal_iff_ite.mp ev.orthonormal i₁ i₂
    have hx_unit : ∀ i : Fin r, ‖x_vec i‖ = 1 := fun i ↦ by
      have hsq : ‖x_vec i‖ ^ 2 = 1 := by
        have h := hx_orth i i
        simp only [↓reduceIte, inner_self_eq_norm_sq_to_K, RCLike.ofReal_eq_complex_ofReal] at h
        rw [← Complex.ofReal_pow, ← Complex.ofReal_one] at h
        exact Complex.ofReal_injective h
      nlinarith [norm_nonneg (x_vec i)]
    have hx_eig : ∀ i : Fin r,
        (∑ j, (A j).adjoint ∘L A j) (x_vec i) = ((‖columnOp A‖ ^ 2 : ℝ) : ℂ) • x_vec i := by
      intro i
      have hmemE : x_vec i ∈ E := hKE (b.repr.symm (ev i)).2
      change ((∑ j, (A j).adjoint ∘L A j) -
        ((‖columnOp A‖ ^ 2 : ℝ) : ℂ) • ContinuousLinearMap.id ℂ H) (x_vec i) = 0 at hmemE
      rwa [sub_apply, smul_apply, id_apply, sub_eq_zero] at hmemE
    have hlam_zero : ∀ j : ι, ∑ i : Fin r, (lam i : ℂ) * ⟪x_vec i, A j (x_vec i)⟫_ℂ = 0 := by
      intro j
      let Mj : Matrix (Fin r) (Fin r) ℂ := Matrix.of fun p q ↦ ⟪(b p : H), A j (b q : H)⟫_ℂ
      have hrepr : ∀ y : EuclideanSpace ℂ (Fin r),
          (b.repr.symm y : H) = ∑ p : Fin r, y p • (b p : H) := fun y ↦ by
        have hy : y = ∑ p : Fin r, y p • EuclideanSpace.single p (1 : ℂ) := by
          ext q
          simp [Pi.single_apply]
        have hK : b.repr.symm y = ∑ p : Fin r, y p • b p := by
          conv_lhs => rw [hy]
          rw [map_sum]
          refine Finset.sum_congr rfl fun p _ ↦ ?_
          rw [map_smul, b.repr_symm_single]
        rw [hK]
        simp only [Submodule.coe_sum, Submodule.coe_smul]
      have hMj_inner : ∀ y : EuclideanSpace ℂ (Fin r),
          ⟪(b.repr.symm y : H), A j (b.repr.symm y : H)⟫_ℂ =
            ⟪y, Matrix.toEuclideanCLM (𝕜 := ℂ) Mj y⟫_ℂ := fun y ↦ by
        rw [hrepr y, sum_inner]
        simp_rw [inner_smul_left, map_sum, map_smul, inner_sum, inner_smul_right]
        rw [PiLp.inner_apply]
        refine Finset.sum_congr rfl fun p _ ↦ ?_
        rw [Finset.mul_sum, Matrix.toEuclideanCLM_apply_apply, RCLike.inner_apply, Finset.sum_mul]
        refine Finset.sum_congr rfl fun q _ ↦ ?_
        simp only [Mj, Matrix.of_apply]
        ring
      have htr_lhs : ∑ i : Fin r, (lam i : ℂ) * ⟪x_vec i, A j (x_vec i)⟫_ℂ = (Mj * T).trace := by
        rw [hT_eq, Matrix.mul_sum, Matrix.trace_sum]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [Matrix.mul_smul, Matrix.trace_smul, trace_mul_rankOneMatrix, smul_eq_mul,
          ← hMj_inner (ev i)]
      have htr_rhs : (Mj * T).trace = ∑ a : Fin m, (c' a : ℂ) * ⟪u' a, A j (u' a)⟫_ℂ := by
        rw [Matrix.mul_sum, Matrix.trace_sum]
        refine Finset.sum_congr rfl fun a _ ↦ ?_
        rw [Matrix.mul_smul, Matrix.trace_smul, trace_mul_rankOneMatrix, smul_eq_mul,
          ← hMj_inner (v a)]
        congr 1
        have hback : (b.repr.symm (v a) : H) = u' a :=
          congrArg Subtype.val (b.repr.symm_apply_apply _)
        rw [hback]
      exact (htr_lhs.trans htr_rhs).trans (hcenter_u j)
    let J : Set ℕ := {k : ℕ | ∃ h : k < r, 0 < lam ⟨k, h⟩}
    let s : ℕ → ℝ := fun k ↦ if h : k < r then max 0 (lam ⟨k, h⟩) else 0
    let x : ℕ → H := fun k ↦ if h : k < r then x_vec ⟨k, h⟩ else 0
    have hs_pos : ∀ k ∈ J, 0 < s k := fun k ⟨h, hpos⟩ ↦ by
      simp only [s, dite_eq_left h, max_eq_right hpos.le, hpos]
    have hs_supp : ∀ k ∉ J, s k = 0 := fun k hk ↦ by
      dsimp only [s]
      split_ifs with h
      · have hle : lam ⟨k, h⟩ ≤ 0 := not_lt.mp fun hpos ↦ hk ⟨h, hpos⟩
        exact max_eq_left hle
      · rfl
    have hs_val : ∀ k, (h : k < r) → s k = lam ⟨k, h⟩ := fun k h ↦ by
      simp only [s, dite_eq_left h, max_eq_right (hlam_nn ⟨k, h⟩)]
    have hs_sum : HasSum s 1 := by
      have hfin : ∑ k ∈ Finset.range r, s k = 1 := by
        have h1 : (∑ i : Fin r, s (i : ℕ)) = ∑ i : Fin r, lam i :=
          Finset.sum_congr rfl fun i _ ↦ hs_val i.1 i.2
        rw [← Fin.sum_univ_eq_sum_range s r, h1, hlam_sum]
      rw [← hfin]
      exact hasSum_sum_of_ne_finset_zero fun k hk ↦ by
        simp only [Finset.mem_range, not_lt] at hk
        simp only [s, dite_eq_right (not_lt.mpr hk)]
    have hx_orth' : ∀ a ∈ J, ∀ b ∈ J, a ≠ b → ⟪x a, x b⟫_ℂ = 0 := by
      rintro a ⟨ha, -⟩ b ⟨hb, -⟩ hab
      simp only [x, dite_eq_left ha, dite_eq_left hb]
      rw [hx_orth ⟨a, ha⟩ ⟨b, hb⟩, ite_eq_right]
      intro heq
      exact hab (congrArg Fin.val heq)
    have hx_eig' : ∀ k ∈ J, ‖x k‖ = 1 ∧
        (∑ j, (A j).adjoint ∘L A j) (x k) = ((‖columnOp A‖ ^ 2 : ℝ) : ℂ) • x k := by
      rintro k ⟨hk, -⟩
      simp only [x, dite_eq_left hk]
      exact ⟨hx_unit ⟨k, hk⟩, hx_eig ⟨k, hk⟩⟩
    have hx_zero : ∀ j : ι, HasSum (fun k ↦ (s k : ℂ) * ⟪x k, A j (x k)⟫_ℂ) 0 := by
      intro j
      have hfin : ∑ k ∈ Finset.range r, (s k : ℂ) * ⟪x k, A j (x k)⟫_ℂ = 0 := by
        have h1 : (∑ i : Fin r, (s (i : ℕ) : ℂ) * ⟪x (i : ℕ), A j (x (i : ℕ))⟫_ℂ) =
            ∑ i : Fin r, (lam i : ℂ) * ⟪x_vec i, A j (x_vec i)⟫_ℂ :=
          Finset.sum_congr rfl fun i _ ↦ by
            rw [hs_val i.1 i.2]
            simp only [x, dite_eq_left i.2]
        rw [← Fin.sum_univ_eq_sum_range (fun k ↦ (s k : ℂ) * ⟪x k, A j (x k)⟫_ℂ) r, h1, hlam_zero j]
      rw [← hfin]
      exact hasSum_sum_of_ne_finset_zero fun k hk ↦ by
        simp only [Finset.mem_range, not_lt] at hk
        simp only [s, dite_eq_right (not_lt.mpr hk), Complex.ofReal_zero, zero_mul]
    exact ⟨J, s, x, hs_pos, hs_supp, hs_sum, hx_orth', hx_eig', hx_zero⟩
  · rintro ⟨J, s, x, hs_pos, hs_supp, hs_sum, -, hx_eig, hx_zero⟩
    exact isBirkhoffJamesOrthogonalToScalars_of_countable_eigenvectors hs_pos hs_supp hs_sum
      (fun k hk ↦ (hx_eig k hk).1) (fun k hk ↦ (hx_eig k hk).2) hx_zero

/-- **Remark 1 characterization for matrix tuples (`main.tex:374-380`)**. -/
theorem isBirkhoffJamesOrthogonalToScalars_iff_countable_orthonormal_matrix {n : Type*} [Fintype n]
    [DecidableEq n] [Nonempty n] (A : ι → Matrix n n ℂ) :
    IsBirkhoffJamesOrthogonalToScalars (matrixTupleCLM A) ↔
      ∃ (J : Set ℕ) (s : ℕ → ℝ) (x : ℕ → EuclideanSpace ℂ n),
        (∀ k ∈ J, 0 < s k) ∧ (∀ k ∉ J, s k = 0) ∧ HasSum s 1 ∧
        (∀ a ∈ J, ∀ b ∈ J, a ≠ b → ⟪x a, x b⟫_ℂ = 0) ∧
        (∀ k ∈ J, ‖x k‖ = 1 ∧
          (∑ j, (matrixTupleCLM A j).adjoint ∘L matrixTupleCLM A j) (x k) =
            ((‖columnOp (matrixTupleCLM A)‖ ^ 2 : ℝ) : ℂ) • x k) ∧
        (∀ j, HasSum (fun k ↦ (s k : ℂ) * ⟪x k, matrixTupleCLM A j (x k)⟫_ℂ) 0) :=
  isBirkhoffJamesOrthogonalToScalars_iff_countable_orthonormal_of_compact fun _ ↦
    LinearMap.HasFiniteRange.isCompactOperator
      (LinearMap.hasFiniteRange_iff_range.mpr
        ((Submodule.fg_iff_finiteDimensional _).mpr inferInstance))

private noncomputable def remark1DiagSeq : lp (fun _ : ℕ ↦ ℂ) ∞ :=
  ⟨fun n ↦ ((-1 : ℂ) ^ n) * ((1 - (1 : ℝ) / ((n : ℝ) + 2) : ℝ) : ℂ),
    memℓp_infty ⟨1, by
      rintro _ ⟨n, rfl⟩
      have hn : (0 : ℝ) < (n : ℝ) + 2 := by positivity
      have h1 : 0 < 1 - (1 : ℝ) / ((n : ℝ) + 2) := by
        rw [sub_pos, div_lt_one hn]; linarith
      have h2 : 1 - (1 : ℝ) / ((n : ℝ) + 2) < 1 := by
        rw [sub_lt_self_iff]; exact div_pos one_pos hn
      simp only [norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul, Complex.norm_real,
        Real.norm_of_nonneg h1.le]
      exact h2.le⟩⟩

/-- Non-compact diagonal operator on `ℓ²(ℕ, ℂ)` with entries `(-1)^n * (1 - 1 / (n + 2))`
(`README.md#formalization-notes` for Remark 1, `main.tex:374-379`). -/
noncomputable def remark1DiagonalOp : lp (fun _ : ℕ ↦ ℂ) 2 →L[ℂ] lp (fun _ : ℕ ↦ ℂ) 2 :=
  lp.diagonalCLM (p := 2) remark1DiagSeq

private lemma norm_remark1DiagSeq_apply (n : ℕ) :
    ‖remark1DiagSeq n‖ = 1 - (1 : ℝ) / ((n : ℝ) + 2) := by
  have hn : (0 : ℝ) < (n : ℝ) + 2 := by positivity
  have h1 : 0 < 1 - (1 : ℝ) / ((n : ℝ) + 2) := by
    rw [sub_pos, div_lt_one hn]; linarith
  change ‖((-1 : ℂ) ^ n) * ((1 - (1 : ℝ) / ((n : ℝ) + 2) : ℝ) : ℂ)‖ = _
  rw [norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul, Complex.norm_real,
    Real.norm_of_nonneg h1.le]

private lemma norm_remark1DiagonalOp_eq_one : ‖remark1DiagonalOp‖ = 1 := by
  rw [remark1DiagonalOp, lp.norm_diagonalCLM, lp.norm_eq_ciSup]
  refine le_antisymm ?_ ?_
  · refine ciSup_le fun n ↦ ?_
    rw [norm_remark1DiagSeq_apply, sub_le_self_iff]
    exact div_nonneg zero_le_one (by positivity)
  · have hlim : Tendsto (fun n : ℕ ↦ ‖remark1DiagSeq n‖) atTop (𝓝 1) := by
      have ht : Tendsto (fun n : ℕ ↦ n + 1) atTop atTop := tendsto_add_atTop_nat 1
      have h1 : Tendsto (fun n : ℕ ↦ (1 : ℝ) / ((n : ℝ) + 2)) atTop (𝓝 0) :=
        (tendsto_one_div_add_atTop_nhds_zero_nat.comp ht).congr fun n ↦ by
          rw [Function.comp_apply, one_div]; push_cast; ring
      simpa only [sub_zero] using ((tendsto_const_nhds (x := (1 : ℝ))).sub h1).congr
        fun n ↦ (norm_remark1DiagSeq_apply n).symm
    have hbdd : BddAbove (Set.range fun m : ℕ ↦ ‖remark1DiagSeq m‖) :=
      ⟨1, by
        rintro _ ⟨m, rfl⟩
        dsimp only
        rw [norm_remark1DiagSeq_apply]
        linarith [div_pos (one_pos : (0 : ℝ) < 1) (by positivity : (0 : ℝ) < (m : ℝ) + 2)]⟩
    exact le_of_tendsto hlim (Filter.Eventually.of_forall fun n ↦ le_ciSup hbdd n)

/-- **Remark 1 sharpness witness (`README.md#formalization-notes`, `main.tex:374-379`)**:
`remark1DiagonalOp` is
Birkhoff–James orthogonal to scalar multiples (`∀ z, ‖T‖ ≤ ‖T - z I‖`), yet attains `‖T‖ = 1`
at **no** unit vector (hence Remark 1's orthonormal norm-attaining set is empty for non-compact
operators without norm attainment). -/
theorem remark1_noncompact_counterexample :
    IsBirkhoffJamesOrthogonalToScalars (fun _ : Fin 1 ↦ remark1DiagonalOp) ∧
      ∀ x : lp (fun _ : ℕ ↦ ℂ) 2, ‖x‖ = 1 →
        ‖columnOp (fun _ : Fin 1 ↦ remark1DiagonalOp) x‖ <
          ‖columnOp (fun _ : Fin 1 ↦ remark1DiagonalOp)‖ := by
  have hcol_norm : ‖columnOp (fun _ : Fin 1 ↦ remark1DiagonalOp)‖ = 1 :=
    (ContinuousLinearMap.norm_columnOp_unique (ι := Fin 1) remark1DiagonalOp).trans
      norm_remark1DiagonalOp_eq_one
  refine ⟨?_, ?_⟩
  · rw [isBirkhoffJamesOrthogonalToScalars_iff]
    intro z
    rw [hcol_norm]
    set c : ℂ := z 0
    let id₂ : lp (fun _ : ℕ ↦ ℂ) 2 →L[ℂ] lp (fun _ : ℕ ↦ ℂ) 2 := ContinuousLinearMap.id ℂ _
    have hshift_eq : shiftScalar (fun _ : Fin 1 ↦ remark1DiagonalOp) z =
        fun _ : Fin 1 ↦ remark1DiagonalOp - c • id₂ := by
      ext j x n
      rw [Unique.eq_default j]
      simp [c, id₂]
    have hnorm_shift :
        ‖columnOp (fun _ : Fin 1 ↦ remark1DiagonalOp - c • id₂)‖ =
          ‖remark1DiagonalOp - c • id₂‖ :=
      ContinuousLinearMap.norm_columnOp_unique (ι := Fin 1) (remark1DiagonalOp - c • id₂)
    rw [hshift_eq, hnorm_shift]
    by_cases hre : c.re ≤ 0
    · have h1c : 1 ≤ ‖(1 : ℂ) - c‖ := by
        have hsq : 1 ≤ ‖(1 : ℂ) - c‖ ^ 2 := by
          rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
          simp only [Complex.sub_re, Complex.one_re, Complex.sub_im, Complex.one_im, zero_sub]
          nlinarith [sq_nonneg c.im]
        nlinarith [norm_nonneg ((1 : ℂ) - c)]
      have hlim : Tendsto (fun k : ℕ ↦
          ‖(remark1DiagonalOp - c • id₂)
            (lp.single 2 (2 * k) (1 : ℂ))‖) atTop (𝓝 ‖(1 : ℂ) - c‖) := by
        have hval : ∀ k : ℕ,
            ‖(remark1DiagonalOp - c • id₂) (lp.single 2 (2 * k) (1 : ℂ))‖ =
              ‖((1 - (1 : ℝ) / (((2 * k : ℕ) : ℝ) + 2) : ℝ) : ℂ) - c‖ := fun k ↦ by
          have heq : (remark1DiagonalOp - c • id₂) (lp.single 2 (2 * k) (1 : ℂ)) =
              lp.single 2 (2 * k) (remark1DiagSeq (2 * k) - c) := by
            ext n
            rw [sub_apply, smul_apply]
            change (remark1DiagonalOp (lp.single 2 (2 * k) (1 : ℂ)) n) -
                c * ((lp.single 2 (2 * k) (1 : ℂ) : lp (fun _ : ℕ ↦ ℂ) 2) n) =
              (lp.single 2 (2 * k) (remark1DiagSeq (2 * k) - c) : lp (fun _ : ℕ ↦ ℂ) 2) n
            rw [remark1DiagonalOp, lp.diagonalCLM_single, mul_one]
            simp only [lp.single_apply, Pi.single_apply]
            split_ifs <;> ring
          rw [heq, lp.norm_single (two_pos : (0 : ENNReal) < 2)]
          have hseq : remark1DiagSeq (2 * k) =
              ((1 - (1 : ℝ) / (((2 * k : ℕ) : ℝ) + 2) : ℝ) : ℂ) := by
            change (-1 : ℂ) ^ (2 * k) * ((1 - (1 : ℝ) / (((2 * k : ℕ) : ℝ) + 2) : ℝ) : ℂ) = _
            have hpow : (-1 : ℂ) ^ (2 * k) = 1 := by simp [pow_mul]
            rw [hpow, one_mul]
          rw [hseq]
        have hsub : Tendsto (fun k : ℕ ↦
            ((1 - (1 : ℝ) / (((2 * k : ℕ) : ℝ) + 2) : ℝ) : ℂ) - c)
            atTop (𝓝 ((1 : ℂ) - c)) := by
          have h0 : Tendsto (fun k : ℕ ↦ (1 : ℝ) / (((2 * k : ℕ) : ℝ) + 2)) atTop (𝓝 0) := by
            refine tendsto_zero_iff_norm_tendsto_zero.mpr ?_
            have ht : Tendsto (fun n : ℕ ↦ n + 1) atTop atTop := tendsto_add_atTop_nat 1
            refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
              (tendsto_one_div_add_atTop_nhds_zero_nat.comp ht)
              (fun _ ↦ norm_nonneg _) (fun k ↦ ?_)
            rw [Real.norm_of_nonneg (by positivity)]
            exact div_le_div_of_nonneg_left zero_le_one (by positivity) (by push_cast; linarith)
          have hr₀ : Tendsto (fun k : ℕ ↦ (1 : ℝ) - 1 / (((2 * k : ℕ) : ℝ) + 2))
              atTop (𝓝 (1 : ℝ)) := by
            simpa only [sub_zero] using (tendsto_const_nhds (x := (1 : ℝ))).sub h0
          have hr : Tendsto (fun k : ℕ ↦
              ((1 - (1 : ℝ) / (((2 * k : ℕ) : ℝ) + 2) : ℝ) : ℂ)) atTop (𝓝 (1 : ℂ)) :=
            Complex.continuous_ofReal.continuousAt.tendsto.comp hr₀
          exact hr.sub tendsto_const_nhds
        refine hsub.norm.congr fun k ↦ (hval k).symm
      refine h1c.trans (le_of_tendsto hlim (Filter.Eventually.of_forall fun k ↦ ?_))
      have hbd := (remark1DiagonalOp - c • id₂).le_opNorm (lp.single 2 (2 * k) (1 : ℂ))
      rwa [lp.norm_single (two_pos : (0 : ENNReal) < 2), norm_one, mul_one] at hbd
    · push Not at hre
      have h1c : 1 ≤ ‖(-1 : ℂ) - c‖ := by
        have hsq : 1 ≤ ‖(-1 : ℂ) - c‖ ^ 2 := by
          rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
          simp only [Complex.sub_re, Complex.neg_re, Complex.one_re, Complex.sub_im,
            Complex.neg_im, Complex.one_im]
          nlinarith [sq_nonneg c.im]
        nlinarith [norm_nonneg ((-1 : ℂ) - c)]
      have hlim : Tendsto (fun k : ℕ ↦
          ‖(remark1DiagonalOp - c • id₂)
            (lp.single 2 (2 * k + 1) (1 : ℂ))‖) atTop (𝓝 ‖(-1 : ℂ) - c‖) := by
        have hval : ∀ k : ℕ,
            ‖(remark1DiagonalOp - c • id₂) (lp.single 2 (2 * k + 1) (1 : ℂ))‖ =
              ‖-((1 - (1 : ℝ) / (((2 * k + 1 : ℕ) : ℝ) + 2) : ℝ) : ℂ) - c‖ := fun k ↦ by
          have heq : (remark1DiagonalOp - c • id₂) (lp.single 2 (2 * k + 1) (1 : ℂ)) =
              lp.single 2 (2 * k + 1) (remark1DiagSeq (2 * k + 1) - c) := by
            ext n
            rw [sub_apply, smul_apply]
            change (remark1DiagonalOp (lp.single 2 (2 * k + 1) (1 : ℂ)) n) -
                c * ((lp.single 2 (2 * k + 1) (1 : ℂ) : lp (fun _ : ℕ ↦ ℂ) 2) n) =
              (lp.single 2 (2 * k + 1) (remark1DiagSeq (2 * k + 1) - c) :
                lp (fun _ : ℕ ↦ ℂ) 2) n
            rw [remark1DiagonalOp, lp.diagonalCLM_single, mul_one]
            simp only [lp.single_apply, Pi.single_apply]
            split_ifs <;> ring
          rw [heq, lp.norm_single (two_pos : (0 : ENNReal) < 2)]
          have hseq : remark1DiagSeq (2 * k + 1) =
              -((1 - (1 : ℝ) / (((2 * k + 1 : ℕ) : ℝ) + 2) : ℝ) : ℂ) := by
            change (-1 : ℂ) ^ (2 * k + 1) *
                ((1 - (1 : ℝ) / (((2 * k + 1 : ℕ) : ℝ) + 2) : ℝ) : ℂ) = _
            have hpow : (-1 : ℂ) ^ (2 * k + 1) = -1 := by simp [pow_add, pow_mul]
            rw [hpow, neg_one_mul]
          rw [hseq]
        have hsub : Tendsto (fun k : ℕ ↦
            -((1 - (1 : ℝ) / (((2 * k + 1 : ℕ) : ℝ) + 2) : ℝ) : ℂ) - c)
            atTop (𝓝 ((-1 : ℂ) - c)) := by
          have h0 : Tendsto (fun k : ℕ ↦ (1 : ℝ) / (((2 * k + 1 : ℕ) : ℝ) + 2))
              atTop (𝓝 0) := by
            refine tendsto_zero_iff_norm_tendsto_zero.mpr ?_
            have ht : Tendsto (fun n : ℕ ↦ n + 1) atTop atTop := tendsto_add_atTop_nat 1
            refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
              (tendsto_one_div_add_atTop_nhds_zero_nat.comp ht)
              (fun _ ↦ norm_nonneg _) (fun k ↦ ?_)
            rw [Real.norm_of_nonneg (by positivity)]
            exact div_le_div_of_nonneg_left zero_le_one (by positivity) (by push_cast; linarith)
          have hr₀ : Tendsto (fun k : ℕ ↦ (1 : ℝ) - 1 / (((2 * k + 1 : ℕ) : ℝ) + 2))
              atTop (𝓝 (1 : ℝ)) := by
            simpa only [sub_zero] using (tendsto_const_nhds (x := (1 : ℝ))).sub h0
          have hr : Tendsto (fun k : ℕ ↦
              ((1 - (1 : ℝ) / (((2 * k + 1 : ℕ) : ℝ) + 2) : ℝ) : ℂ)) atTop (𝓝 (1 : ℂ)) :=
            Complex.continuous_ofReal.continuousAt.tendsto.comp hr₀
          exact hr.neg.sub tendsto_const_nhds
        refine hsub.norm.congr fun k ↦ (hval k).symm
      refine h1c.trans (le_of_tendsto hlim (Filter.Eventually.of_forall fun k ↦ ?_))
      have hbd := (remark1DiagonalOp - c • id₂).le_opNorm (lp.single 2 (2 * k + 1) (1 : ℂ))
      rwa [lp.norm_single (two_pos : (0 : ENNReal) < 2), norm_one, mul_one] at hbd
  · intro x hx
    have hnorm_apply :
        ‖columnOp (fun _ : Fin 1 ↦ remark1DiagonalOp) x‖ = ‖remark1DiagonalOp x‖ :=
      ContinuousLinearMap.norm_columnOp_unique_apply (ι := Fin 1) remark1DiagonalOp x
    rw [hcol_norm, hnorm_apply]
    have hsq_lt : ‖remark1DiagonalOp x‖ ^ 2 < 1 := by
      have hp : (0 : ℝ) < (2 : ENNReal).toReal := by norm_num
      have h1 : ‖x‖ ^ 2 = ∑' n : ℕ, ‖x n‖ ^ 2 := by
        simpa using lp.norm_rpow_eq_tsum hp x
      have h2 : ‖remark1DiagonalOp x‖ ^ 2 = ∑' n : ℕ, ‖remark1DiagonalOp x n‖ ^ 2 := by
        simpa using lp.norm_rpow_eq_tsum hp (remark1DiagonalOp x)
      have hs1 : Summable (fun n : ℕ ↦ ‖x n‖ ^ 2) := by
        simpa using (lp.memℓp x).summable hp
      have hs2 : Summable (fun n : ℕ ↦ ‖remark1DiagonalOp x n‖ ^ 2) := by
        simpa using (lp.memℓp (remark1DiagonalOp x)).summable hp
      have hne : ∃ n₀ : ℕ, x n₀ ≠ 0 := by
        by_contra hall
        push Not at hall
        have hx0 : x = 0 := by ext n; exact hall n
        rw [hx0, norm_zero] at hx
        exact zero_ne_one hx
      obtain ⟨n₀, hn₀⟩ := hne
      have hle_n : ∀ n : ℕ, ‖remark1DiagonalOp x n‖ ^ 2 ≤ ‖x n‖ ^ 2 := fun n ↦ by
        rw [remark1DiagonalOp, lp.diagonalCLM_apply, norm_mul, norm_remark1DiagSeq_apply, mul_pow]
        have hlt1 : (1 - (1 : ℝ) / ((n : ℝ) + 2)) ^ 2 < 1 := by
          have hn : (0 : ℝ) < (n : ℝ) + 2 := by positivity
          have ha : 0 < 1 - (1 : ℝ) / ((n : ℝ) + 2) := by rw [sub_pos, div_lt_one hn]; linarith
          have hb : 1 - (1 : ℝ) / ((n : ℝ) + 2) < 1 := by rw [sub_lt_self_iff]; positivity
          nlinarith
        exact mul_le_of_le_one_left (sq_nonneg _) hlt1.le
      have hlt_n₀ : ‖remark1DiagonalOp x n₀‖ ^ 2 < ‖x n₀‖ ^ 2 := by
        rw [remark1DiagonalOp, lp.diagonalCLM_apply, norm_mul, norm_remark1DiagSeq_apply, mul_pow]
        have hlt1 : (1 - (1 : ℝ) / ((n₀ : ℝ) + 2)) ^ 2 < 1 := by
          have hn : (0 : ℝ) < (n₀ : ℝ) + 2 := by positivity
          have ha : 0 < 1 - (1 : ℝ) / ((n₀ : ℝ) + 2) := by rw [sub_pos, div_lt_one hn]; linarith
          have hb : 1 - (1 : ℝ) / ((n₀ : ℝ) + 2) < 1 := by rw [sub_lt_self_iff]; positivity
          nlinarith
        exact mul_lt_of_lt_one_left (sq_pos_of_pos (norm_pos_iff.mpr hn₀)) hlt1
      have hlt_sum := hs2.tsum_lt_tsum hle_n hlt_n₀ hs1
      rwa [← h2, ← h1, hx, one_pow] at hlt_sum
    nlinarith [norm_nonneg (remark1DiagonalOp x)]

end Remark1

/-! ### 2. Remark 2: Commuting `2 × 2` Matrices and Tsing's Constrained Identity -/

section Remark2

/-- **Remark 2 (`main.tex:383`) for commuting `2 × 2` matrices**: for any finite pairwise
commuting family `A : ι → Matrix (Fin 2) (Fin 2) ℂ`, `𝒱(matrixTupleCLM A)` is convex (via
compression to the maximal eigenspace `E`: either `dim E = 2` so `𝒱(A) = W(A)`, convex by
Lau–Li–Poon, or `dim E = 1` so `𝒱(A)` is a singleton). -/
theorem convex_normAttainingNumericalRange_fin_two_of_commute {ι : Type*} [Fintype ι]
    {A : ι → Matrix (Fin 2) (Fin 2) ℂ} (hcomm : ∀ i j, A i * A j = A j * A i) :
    Convex ℝ (normAttainingNumericalRange (matrixTupleCLM A)) := by
  classical
  let E : Submodule ℂ (EuclideanSpace ℂ (Fin 2)) :=
    LinearMap.ker (ContinuousLinearMap.toLinearMap
      ((∑ j, (matrixTupleCLM A j).adjoint ∘L matrixTupleCLM A j) -
        ((‖columnOp (matrixTupleCLM A)‖ ^ 2 : ℝ) : ℂ) •
          ContinuousLinearMap.id ℂ (EuclideanSpace ℂ (Fin 2))))
  have hmemE_iff : ∀ x : EuclideanSpace ℂ (Fin 2), x ∈ E ↔
      (∑ j, (matrixTupleCLM A j).adjoint ∘L matrixTupleCLM A j) x =
        ((‖columnOp (matrixTupleCLM A)‖ ^ 2 : ℝ) : ℂ) • x := fun x ↦ by
    change ((∑ j, (matrixTupleCLM A j).adjoint ∘L matrixTupleCLM A j) -
      ((‖columnOp (matrixTupleCLM A)‖ ^ 2 : ℝ) : ℂ) •
        ContinuousLinearMap.id ℂ (EuclideanSpace ℂ (Fin 2))) x = 0 ↔ _
    rw [sub_apply, smul_apply, id_apply, sub_eq_zero]
  have hne_V : (normAttainingNumericalRange (matrixTupleCLM A)).Nonempty := by
    obtain ⟨w, hw⟩ := jointMaximalNumericalRange_nonempty (matrixTupleCLM A)
    rw [← normAttainingNumericalRange_eq_jointMaximalNumericalRange] at hw
    exact ⟨w, hw⟩
  obtain ⟨w₀, hw₀⟩ := hne_V
  obtain ⟨x₀, hx₀1, hx₀eig, -⟩ := mem_normAttainingNumericalRange_iff.mp hw₀
  have hx₀E : x₀ ∈ E := (hmemE_iff x₀).mpr hx₀eig
  have hx₀_ne : x₀ ≠ 0 := by intro h0; rw [h0, norm_zero] at hx₀1; exact zero_ne_one hx₀1
  have hfin_pos : 0 < Module.finrank ℂ E :=
    Module.finrank_pos_iff_exists_ne_zero.mpr ⟨⟨x₀, hx₀E⟩, by simp [hx₀_ne]⟩
  have hfin_le : Module.finrank ℂ E ≤ 2 := by
    simpa [finrank_euclideanSpace_fin] using Submodule.finrank_le E
  rcases Nat.lt_or_eq_of_le hfin_le with hlt | heq2
  · have hfin1 : Module.finrank ℂ E = 1 := by omega
    have hspan_eq : Submodule.span ℂ ({x₀} : Set (EuclideanSpace ℂ (Fin 2))) = E := by
      refine Submodule.eq_of_le_of_finrank_eq
        (Submodule.span_le.mpr (Set.singleton_subset_iff.mpr hx₀E)) ?_
      rw [finrank_span_singleton hx₀_ne, hfin1]
    have hsing : normAttainingNumericalRange (matrixTupleCLM A) =
        {WithLp.toLp 2 (fun j ↦ ⟪x₀, matrixTupleCLM A j x₀⟫_ℂ)} := by
      ext w
      rw [mem_normAttainingNumericalRange_iff, Set.mem_singleton_iff]
      refine ⟨fun ⟨x, hx1, hxeig, hxw⟩ ↦ ?_, fun hw ↦ ?_⟩
      · have hxE : x ∈ Submodule.span ℂ ({x₀} : Set (EuclideanSpace ℂ (Fin 2))) :=
          hspan_eq ▸ (hmemE_iff x).mpr hxeig
        obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hxE
        have hc_norm : ‖c‖ = 1 := by rwa [norm_smul, hx₀1, mul_one] at hx1
        ext j
        rw [hxw j, map_smul, inner_smul_left, inner_smul_right, ← mul_assoc, Complex.conj_mul',
          ← Complex.ofReal_pow, hc_norm, one_pow, Complex.ofReal_one, one_mul]
      · refine ⟨x₀, hx₀1, hx₀eig, fun j ↦ by rw [hw]⟩
    rw [hsing]
    exact convex_singleton _
  · have hE_top : E = ⊤ := by
      refine Submodule.eq_top_of_finrank_eq ?_
      rw [heq2, finrank_euclideanSpace_fin]
    have hV_eq_W : normAttainingNumericalRange (matrixTupleCLM A) =
        jointNumericalRange (matrixTupleCLM A) := by
      ext w
      rw [mem_normAttainingNumericalRange_iff, mem_jointNumericalRange_iff]
      refine ⟨fun ⟨x, hx1, _, hxw⟩ ↦ ⟨x, hx1, hxw⟩, fun ⟨x, hx1, hxw⟩ ↦ ⟨x, hx1, ?_, hxw⟩⟩
      exact (hmemE_iff x).mp (hE_top ▸ Submodule.mem_top)
    rw [hV_eq_W, matrixTupleCLM_def]
    exact Matrix.convex_jointNumericalRange_fin_two_of_commute hcomm

/-- For any finite pairwise commuting tuple of `2 × 2` matrices, `W₀(A)` is convex. -/
theorem convex_jointMaximalNumericalRange_fin_two_of_commute {ι : Type*} [Fintype ι]
    {A : ι → Matrix (Fin 2) (Fin 2) ℂ} (hcomm : ∀ i j, A i * A j = A j * A i) :
    Convex ℝ (jointMaximalNumericalRange (matrixTupleCLM A)) := by
  rw [← normAttainingNumericalRange_eq_jointMaximalNumericalRange]
  exact convex_normAttainingNumericalRange_fin_two_of_commute hcomm

/-- **Remark 2 variance-distance formula for commuting `2 × 2` matrices (`main.tex:383`)**:
`distScalarTuple (matrixTupleCLM A) ^ 2 = supTupleVariance (matrixTupleCLM A)` holds for every
finite pairwise commuting family `A : ι → Matrix (Fin 2) (Fin 2) ℂ`. -/
theorem distScalarTuple_sq_eq_supTupleVariance_fin_two_of_commute {ι : Type*} [Fintype ι]
    {A : ι → Matrix (Fin 2) (Fin 2) ℂ} (hcomm : ∀ i j, A i * A j = A j * A i) :
    distScalarTuple (matrixTupleCLM A) ^ 2 = supTupleVariance (matrixTupleCLM A) := by
  let z0 := bestScalarApprox (matrixTupleCLM A)
  have hcomm0 : ∀ i j,
      (A i - z0 i • (1 : Matrix (Fin 2) (Fin 2) ℂ)) *
        (A j - z0 j • (1 : Matrix (Fin 2) (Fin 2) ℂ)) =
      (A j - z0 j • (1 : Matrix (Fin 2) (Fin 2) ℂ)) *
        (A i - z0 i • (1 : Matrix (Fin 2) (Fin 2) ℂ)) := fun i j ↦ by
    simp only [sub_mul, mul_sub, Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul, Matrix.mul_one,
      smul_smul]
    rw [hcomm i j, mul_comm (z0 i) (z0 j)]
    abel
  have hconv : Convex ℝ (jointMaximalNumericalRange (centeredTuple (matrixTupleCLM A))) := by
    rw [centeredTuple_def, ← matrixTupleCLM_sub_smul_one]
    exact convex_jointMaximalNumericalRange_fin_two_of_commute hcomm0
  exact (supTupleVariance_eq_distScalarTuple_sq_of_convex hconv).symm

/-- **Tsing's constrained orthogonal-pair identity (`main.tex:384-386`)**: for any nonempty finite
pairwise commuting family `A : ι → Matrix n n ℂ` with `2 ≤ Fintype.card n`,
`orthogPairInnerSet (matrixTupleCLM A) = {z | ∃ x, ‖x‖ = 1 ∧ ‖z‖ ^ 2 ≤ var_x(A)}`. -/
theorem orthogPairInnerSet_eq_variance_sublevel_of_commute {ι n : Type*} [Fintype ι] [Nonempty ι]
    [Fintype n] [DecidableEq n] (hn : 2 ≤ Fintype.card n)
    {A : ι → Matrix n n ℂ} (hcomm : ∀ i j, A i * A j = A j * A i) :
    orthogPairInnerSet (matrixTupleCLM A) =
      {z : ℂ | ∃ x : EuclideanSpace ℂ n,
        ‖x‖ = 1 ∧ ‖z‖ ^ 2 ≤ tupleVariance (matrixTupleCLM A) x} := by
  classical
  have : Nonempty n := Fintype.card_pos_iff.mp (by omega)
  have hrank : 1 < Module.rank ℂ (EuclideanSpace ℂ n) := by
    have hfin : Module.finrank ℂ (EuclideanSpace ℂ n) = Fintype.card n := finrank_euclideanSpace
    rw [← Module.finrank_eq_rank, hfin]
    exact_mod_cast (by omega : 1 < Fintype.card n)
  let T := matrixTupleCLM A
  ext z
  rw [mem_orthogPairInnerSet_iff, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨x, y, hx, hy, horth, rfl⟩
    refine ⟨x, hx, ?_⟩
    let u : PiLp 2 (fun _ : ι ↦ EuclideanSpace ℂ n) :=
      WithLp.toLp 2 (fun j ↦ T j x - ⟪x, T j x⟫_ℂ • x)
    have hinner : ⟪columnOp T x, y⟫_ℂ = ⟪u, y⟫_ℂ := by
      rw [inner_columnOp_apply, PiLp.inner_apply]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      change ⟪T j x, y j⟫_ℂ = ⟪T j x - ⟪x, T j x⟫_ℂ • x, y j⟫_ℂ
      rw [inner_sub_left, inner_smul_left, horth j, mul_zero, sub_zero]
    have hcs : ‖⟪u, y⟫_ℂ‖ ≤ ‖u‖ * ‖y‖ := norm_inner_le_norm u y
    rw [← hinner, hy, mul_one] at hcs
    have hu_sq : ‖u‖ ^ 2 = tupleVariance T x := by
      rw [PiLp.norm_sq_eq_of_L2, tupleVariance_eq_sum_norm_sub_sq hx]
    exact (pow_le_pow_left₀ (norm_nonneg _) hcs 2).trans_eq hu_sq
  · rintro ⟨x, hx, hz_le⟩
    obtain ⟨x₀, hx₀, hx₀_eig⟩ := Matrix.exists_common_unit_eigenvector_of_commute hcomm
    rcases eq_or_ne z 0 with rfl | hz0
    · obtain ⟨u, hu, hxu⟩ := exists_unit_inner_eq_zero_of_one_lt_rank hrank hx₀
      let j₀ : ι := Classical.arbitrary ι
      let y : PiLp 2 (fun _ : ι ↦ EuclideanSpace ℂ n) := PiLp.single 2 j₀ u
      have hy : ‖y‖ = 1 := by rw [PiLp.norm_single, hu]
      have horth : ∀ j, ⟪x₀, y j⟫_ℂ = 0 := fun j ↦ by
        simp only [y, PiLp.single_apply]
        split_ifs
        · exact hxu
        · simp
      have h0 : (0 : ℂ) = ⟪columnOp T x₀, y⟫_ℂ := by
        rw [inner_columnOp_apply]
        symm
        refine Finset.sum_eq_zero fun j _ ↦ ?_
        obtain ⟨μ, hμ⟩ := hx₀_eig j
        have hTj : T j x₀ = μ • x₀ := by
          dsimp only [T]
          rw [matrixTupleCLM_apply]
          exact hμ
        rw [hTj, inner_smul_left, horth j, mul_zero]
      exact ⟨x₀, y, hx₀, hy, horth, h0⟩
    · let c : ℂ := if ⟪x₀, x⟫_ℂ = 0 then 1 else ‖⟪x₀, x⟫_ℂ‖⁻¹ * conj ⟪x₀, x⟫_ℂ
      have hc1 : ‖c‖ = 1 := by
        dsimp only [c]
        split_ifs with h0
        · exact norm_one
        · have hpos : 0 < ‖⟪x₀, x⟫_ℂ‖ := norm_pos_iff.mpr h0
          rw [norm_mul, Complex.norm_real, norm_inv, norm_norm, RCLike.norm_conj,
            inv_mul_cancel₀ hpos.ne']
      have hre_nonneg : 0 ≤ RCLike.re ⟪x₀, c • x⟫_ℂ := by
        rw [inner_smul_right]
        dsimp only [c]
        split_ifs with h0
        · simp [h0]
        · rw [mul_assoc, Complex.conj_mul', ← Complex.ofReal_pow, sq, Complex.ofReal_mul,
            Complex.ofReal_inv,
            inv_mul_cancel_left₀ (Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr h0)),
            RCLike.re_to_complex, Complex.ofReal_re]
          exact norm_nonneg _
      let v : ℝ → EuclideanSpace ℂ n := fun t ↦ (1 - t) • x₀ + t • (c • x)
      have hv_ne : ∀ t ∈ Set.Icc (0 : ℝ) 1, v t ≠ 0 := fun t ht hv0 ↦ by
        have hsq : 0 < ‖v t‖ ^ 2 := by
          dsimp only [v]
          have hadd := @norm_add_sq ℂ _ _ _ _ ((1 - t) • x₀) (t • (c • x))
          have hre : 0 ≤ t * (1 - t) * RCLike.re ⟪x₀, c • x⟫_ℂ :=
            mul_nonneg (mul_nonneg ht.1 (sub_nonneg.mpr ht.2)) hre_nonneg
          have h1 : ‖(1 - t) • x₀‖ ^ 2 = (1 - t) ^ 2 := by
            rw [norm_smul, Real.norm_of_nonneg (sub_nonneg.mpr ht.2), hx₀, mul_one]
          have h2 : ‖t • (c • x)‖ ^ 2 = t ^ 2 := by
            rw [norm_smul, norm_smul, Real.norm_of_nonneg ht.1, hc1, hx, mul_one, mul_one]
          have hre2 : RCLike.re ⟪(1 - t) • x₀, t • (c • x)⟫_ℂ =
              (1 - t) * t * RCLike.re ⟪x₀, c • x⟫_ℂ := by
            rw [← Complex.coe_smul (1 - t) x₀, ← Complex.coe_smul t (c • x), inner_smul_left,
              inner_smul_right, Complex.conj_ofReal]
            simp only [RCLike.re_to_complex, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
              zero_mul, sub_zero]
            ring
          rw [h1, h2, hre2] at hadd
          have hpos_quad : (0 : ℝ) < (1 - t) ^ 2 + t ^ 2 := by nlinarith
          nlinarith
        rw [hv0, norm_zero, zero_pow two_ne_zero] at hsq
        exact lt_irrefl 0 hsq
      let γ : ℝ → EuclideanSpace ℂ n := fun t ↦ (‖v t‖⁻¹ : ℝ) • v t
      have hγ_cont : ContinuousOn γ (Set.Icc 0 1) := by
        have hv_cont : Continuous v :=
          ((continuous_const.sub continuous_id).smul continuous_const).add
            (continuous_id.smul continuous_const)
        refine ContinuousOn.smul (f := fun t ↦ ‖v t‖⁻¹) ?_ hv_cont.continuousOn
        exact (hv_cont.norm.continuousOn).inv₀ fun t ht ↦ norm_ne_zero_iff.mpr (hv_ne t ht)
      have hγ_unit : ∀ t ∈ Set.Icc (0 : ℝ) 1, ‖γ t‖ = 1 := fun t ht ↦ by
        simp [γ, norm_smul, inv_mul_cancel₀ (norm_ne_zero_iff.mpr (hv_ne t ht))]
      have hγ0 : tupleVariance T (γ 0) = 0 := by
        have hv0 : γ 0 = x₀ := by
          simp [γ, v, hx₀]
        rw [hv0, tupleVariance_eq_sum_norm_sub_sq hx₀]
        refine Finset.sum_eq_zero fun j _ ↦ ?_
        obtain ⟨μ, hμ⟩ := hx₀_eig j
        have hTj : T j x₀ = μ • x₀ := by
          dsimp only [T]
          rw [matrixTupleCLM_apply]
          exact hμ
        rw [hTj, inner_smul_right, inner_self_eq_norm_sq_to_K, hx₀, RCLike.ofReal_one, one_pow,
          mul_one, sub_self, norm_zero, zero_pow two_ne_zero]
      have hγ1 : tupleVariance T (γ 1) = tupleVariance T x := by
        have hv1 : γ 1 = c • x := by
          simp [γ, v, norm_smul, hc1, hx]
        rw [hv1, tupleVariance_eq_sum, tupleVariance_eq_sum]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [map_smul, norm_smul, hc1, one_mul, inner_smul_left, inner_smul_right,
          norm_mul, norm_mul, RCLike.norm_conj, hc1, one_mul, one_mul]
      have hvar_cont : Continuous (fun y : EuclideanSpace ℂ n ↦ tupleVariance T y) := by
        simp_rw [tupleVariance_def]
        refine ((columnOp T).continuous.norm.pow 2).sub ?_
        have hsum_cont : ∀ s : Finset ι,
            Continuous (fun y : EuclideanSpace ℂ n ↦ ∑ j ∈ s, ‖⟪y, T j y⟫_ℂ‖ ^ 2) := by
          intro s
          induction s using Finset.induction_on with
          | empty => simp [continuous_const]
          | @insert a s ha ih =>
            simp_rw [Finset.sum_insert ha]
            exact ((continuous_id.inner ((T a).continuous.comp continuous_id)).norm.pow 2).add ih
        exact hsum_cont Finset.univ
      have hmem_Icc : ‖z‖ ^ 2 ∈ Set.Icc (tupleVariance T (γ 0)) (tupleVariance T (γ 1)) :=
        ⟨by rw [hγ0]; positivity, by rw [hγ1]; exact hz_le⟩
      obtain ⟨t, ht, ht_eq⟩ := intermediate_value_Icc (zero_le_one' ℝ)
        (hvar_cont.continuousOn.comp hγ_cont fun _ _ ↦ Set.mem_univ _) hmem_Icc
      let u : PiLp 2 (fun _ : ι ↦ EuclideanSpace ℂ n) :=
        WithLp.toLp 2 (fun j ↦ T j (γ t) - ⟪γ t, T j (γ t)⟫_ℂ • γ t)
      have hu_norm : ‖u‖ = ‖z‖ := by
        have hsq : ‖u‖ ^ 2 = ‖z‖ ^ 2 := by
          rw [PiLp.norm_sq_eq_of_L2]
          change ∑ j, ‖T j (γ t) - ⟪γ t, T j (γ t)⟫_ℂ • γ t‖ ^ 2 = ‖z‖ ^ 2
          rw [← tupleVariance_eq_sum_norm_sub_sq (hγ_unit t ht)]
          exact ht_eq
        nlinarith [norm_nonneg u, norm_nonneg z]
      have hnz : ‖z‖ ≠ 0 := norm_ne_zero_iff.mpr hz0
      let α : ℂ := ((‖z‖ ^ 2 : ℝ) : ℂ)⁻¹ * z
      let y : PiLp 2 (fun _ : ι ↦ EuclideanSpace ℂ n) := α • u
      have hy_unit : ‖y‖ = 1 := by
        rw [norm_smul, hu_norm, norm_mul, norm_inv, Complex.norm_real,
          Real.norm_of_nonneg (sq_nonneg _)]
        field_simp [hnz]
      have horth : ∀ j, ⟪γ t, y j⟫_ℂ = 0 := fun j ↦ by
        change ⟪γ t, α • (T j (γ t) - ⟪γ t, T j (γ t)⟫_ℂ • γ t)⟫_ℂ = 0
        rw [inner_smul_right, inner_sub_right, inner_smul_right, inner_self_eq_norm_sq_to_K,
          hγ_unit t ht, RCLike.ofReal_one, one_pow, mul_one, sub_self, mul_zero]
      have hinner : z = ⟪columnOp T (γ t), y⟫_ℂ := by
        have h1 : ⟪columnOp T (γ t), y⟫_ℂ = ⟪u, y⟫_ℂ := by
          rw [inner_columnOp_apply, PiLp.inner_apply]
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          change ⟪T j (γ t), y j⟫_ℂ = ⟪T j (γ t) - ⟪γ t, T j (γ t)⟫_ℂ • γ t, y j⟫_ℂ
          rw [inner_sub_left, inner_smul_left, horth j, mul_zero, sub_zero]
        rw [h1, inner_smul_right, inner_self_eq_norm_sq_to_K, hu_norm,
          RCLike.ofReal_eq_complex_ofReal, ← Complex.ofReal_pow]
        dsimp only [α]
        have hnzC : ((‖z‖ ^ 2 : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (pow_ne_zero 2 hnz)
        field_simp [hnzC]
      exact ⟨γ t, y, hγ_unit t ht, hy_unit, horth, hinner⟩

/-- **Sharpness witness (`README.md#formalization-notes`)**: when `Fintype.card n = 1` (e.g.,
`Fin 1`),
`orthogPairInnerSet A` is empty for every `A : ι → Matrix n n ℂ`. -/
theorem orthogPairInnerSet_fin_one_empty {ι : Type*} [Fintype ι]
    (A : ι → Matrix (Fin 1) (Fin 1) ℂ) :
    orthogPairInnerSet (matrixTupleCLM A) = ∅ := by
  ext w
  simp only [mem_orthogPairInnerSet_iff, Set.mem_empty_iff_false, iff_false]
  rintro ⟨x, y, hx, hy, horth, -⟩
  have hx0 : x 0 ≠ 0 := fun h0 ↦ by
    have hsq := EuclideanSpace.norm_sq_eq x
    rw [hx, one_pow, Fin.sum_univ_one, h0, norm_zero, zero_pow two_ne_zero] at hsq
    exact one_ne_zero hsq
  have hy0 : ∀ j, y j = 0 := fun j ↦ by
    have h := horth j
    rw [PiLp.inner_apply, Fin.sum_univ_one, RCLike.inner_apply, mul_eq_zero] at h
    have hyj0 : y j 0 = 0 := h.resolve_right ((map_ne_zero _).mpr hx0)
    ext a
    fin_cases a
    exact hyj0
  have hsq := PiLp.norm_sq_eq_of_L2 (fun _ : ι ↦ EuclideanSpace ℂ (Fin 1)) y
  simp [hy, hy0] at hsq

/-- Explicit commuting pair of `3 × 3` complex matrices (`README.md#formalization-notes`, Remark 2
at
`main.tex:383, 387`) violating both convexity of $W_0(\boldsymbol{A}^0)$ and the variance-distance
formula: `A 0` is rank-1 nilpotent and `A 1` is a scalar-shifted rank-1 idempotent with
`A 0 * A 1 = A 1 * A 0` and `(A 0)^* A 0 + (A 1)^* A 1 = diag(1111242825, 1111242825, 294902825)`.
-/
def commutingThreeByThreeCounterexample : Fin 2 → Matrix (Fin 3) (Fin 3) ℂ :=
  ![Matrix.of
      ![![0, (8976 : ℂ), 0],
        ![0, 0, 0],
        ![0, (-13068 + 21780 * Complex.I : ℂ), 0]],
    Matrix.of
      ![![(19635 : ℂ), 0, (7140 + 11900 * Complex.I : ℂ)],
        ![0, (-19635 : ℂ), 0],
        ![(13860 - 23100 * Complex.I : ℂ), 0, (-10115 : ℂ)]]]

private lemma commutingThreeByThreeCounterexample_apply_norm_sq
    (x : EuclideanSpace ℂ (Fin 3)) :
    ‖columnOp (matrixTupleCLM commutingThreeByThreeCounterexample) x‖ ^ 2 =
      1111242825 * (‖x 0‖ ^ 2 + ‖x 1‖ ^ 2) + 294902825 * ‖x 2‖ ^ 2 := by
  rw [norm_columnOp_apply_sq, Fin.sum_univ_two, matrixTupleCLM_apply, matrixTupleCLM_apply,
    EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, Fin.sum_univ_three, Fin.sum_univ_three]
  simp_rw [Matrix.toEuclideanCLM_apply_apply, Fin.sum_univ_three,
    ← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
  simp [commutingThreeByThreeCounterexample]
  ring

private lemma commutingThreeByThreeCounterexample_inner0 (x : EuclideanSpace ℂ (Fin 3)) :
    ⟪x, matrixTupleCLM commutingThreeByThreeCounterexample 0 x⟫_ℂ =
      8976 * (conj (x 0) * x 1) + (-13068 + 21780 * Complex.I) * (conj (x 2) * x 1) := by
  rw [PiLp.inner_apply, Fin.sum_univ_three, matrixTupleCLM_apply]
  simp_rw [Matrix.toEuclideanCLM_apply_apply, Fin.sum_univ_three]
  apply Complex.ext <;>
    simp [commutingThreeByThreeCounterexample, RCLike.inner_apply] <;>
    ring

private lemma commutingThreeByThreeCounterexample_inner1 (x : EuclideanSpace ℂ (Fin 3)) :
    ⟪x, matrixTupleCLM commutingThreeByThreeCounterexample 1 x⟫_ℂ =
      19635 * ((‖x 0‖ ^ 2 - ‖x 1‖ ^ 2 : ℝ) : ℂ) +
        (7140 + 11900 * Complex.I) * (conj (x 0) * x 2) +
        (13860 - 23100 * Complex.I) * (conj (x 2) * x 0) - 10115 * ((‖x 2‖ ^ 2 : ℝ) : ℂ) := by
  rw [PiLp.inner_apply, Fin.sum_univ_three, matrixTupleCLM_apply]
  simp_rw [Matrix.toEuclideanCLM_apply_apply, Fin.sum_univ_three,
    ← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
  apply Complex.ext <;>
    simp [commutingThreeByThreeCounterexample, RCLike.inner_apply] <;>
    ring

/-- **Remark 2 counterexample for commuting `3 × 3` matrices (`README.md#formalization-notes`,
`main.tex:383, 387`)**:
`commutingThreeByThreeCounterexample` is a pairwise commuting pair of `3 × 3` matrices whose
centered maximal numerical range `W₀(A⁰)` is not convex and for which
`supTupleVariance A < distScalarTuple A ^ 2` (with `bestScalarApprox A = 0` and
`distScalarTuple A ^ 2 = 1111242825`). -/
theorem distScalarTuple_sq_gt_supTupleVariance_commuting_three_by_three :
    (∀ i j : Fin 2,
        commutingThreeByThreeCounterexample i * commutingThreeByThreeCounterexample j =
          commutingThreeByThreeCounterexample j * commutingThreeByThreeCounterexample i) ∧
      bestScalarApprox (matrixTupleCLM commutingThreeByThreeCounterexample) = 0 ∧
      distScalarTuple (matrixTupleCLM commutingThreeByThreeCounterexample) ^ 2 = 1111242825 ∧
      ¬ Convex ℝ (jointMaximalNumericalRange
        (centeredTuple (matrixTupleCLM commutingThreeByThreeCounterexample))) ∧
      supTupleVariance (matrixTupleCLM commutingThreeByThreeCounterexample) <
        distScalarTuple (matrixTupleCLM commutingThreeByThreeCounterexample) ^ 2 := by
  let A := commutingThreeByThreeCounterexample
  have hcomm : ∀ i j : Fin 2, A i * A j = A j * A i := by
    have h01 : A 0 * A 1 = A 1 * A 0 := by
      ext a b
      fin_cases a <;> fin_cases b <;>
        · apply Complex.ext <;>
            simp [A, commutingThreeByThreeCounterexample, Matrix.mul_apply, Fin.sum_univ_three] <;>
            norm_num
    intro i j
    fin_cases i <;> fin_cases j
    · rfl
    · exact h01
    · exact h01.symm
    · rfl
  have hcol_sq : ‖columnOp (matrixTupleCLM A)‖ ^ 2 = 1111242825 := by
    have hnorm : ‖columnOp (matrixTupleCLM A)‖ = Real.sqrt 1111242825 := by
      refine le_antisymm (opNorm_le_bound _ (Real.sqrt_nonneg _) fun x ↦ ?_) ?_
      · rw [← Real.sqrt_sq (norm_nonneg _),
          ← Real.sqrt_sq (mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _)),
          Real.sqrt_le_sqrt_iff (sq_nonneg _)]
        have hsq : ‖x 0‖ ^ 2 + ‖x 1‖ ^ 2 + ‖x 2‖ ^ 2 = ‖x‖ ^ 2 := by
          rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]
        rw [commutingThreeByThreeCounterexample_apply_norm_sq, mul_pow,
          Real.sq_sqrt (by norm_num)]
        nlinarith [sq_nonneg ‖x 2‖]
      · let e0 : EuclideanSpace ℂ (Fin 3) := EuclideanSpace.single 0 1
        have he0 : ‖e0‖ = 1 := by simp [e0]
        have hbd := (columnOp (matrixTupleCLM A)).le_opNorm e0
        have he0_norm : ‖columnOp (matrixTupleCLM A) e0‖ = Real.sqrt 1111242825 := by
          rw [← Real.sqrt_sq (norm_nonneg _)]
          congr 1
          rw [commutingThreeByThreeCounterexample_apply_norm_sq]
          simp [e0]
        rwa [he0, mul_one, he0_norm] at hbd
    rw [hnorm, Real.sq_sqrt (by norm_num)]
  have hcol_eq : ‖columnOp (matrixTupleCLM A)‖ = Real.sqrt 1111242825 := by
    rw [← Real.sqrt_sq (norm_nonneg _), hcol_sq]
  have he0_mem : WithLp.toLp 2 ![0, (19635 : ℂ)] ∈
      normAttainingNumericalRange (matrixTupleCLM A) := by
    rw [mem_normAttainingNumericalRange_iff_norm_columnOp]
    refine ⟨EuclideanSpace.single 0 1, by simp, ?_, fun j ↦ ?_⟩
    · rw [← Real.sqrt_sq (norm_nonneg _), commutingThreeByThreeCounterexample_apply_norm_sq]
      simp [hcol_eq]
    · fin_cases j <;> dsimp
      · rw [commutingThreeByThreeCounterexample_inner0]; simp
      · rw [commutingThreeByThreeCounterexample_inner1]; simp
  have he1_mem : WithLp.toLp 2 ![0, (-19635 : ℂ)] ∈
      normAttainingNumericalRange (matrixTupleCLM A) := by
    rw [mem_normAttainingNumericalRange_iff_norm_columnOp]
    refine ⟨EuclideanSpace.single 1 1, by simp, ?_, fun j ↦ ?_⟩
    · rw [← Real.sqrt_sq (norm_nonneg _), commutingThreeByThreeCounterexample_apply_norm_sq]
      simp [hcol_eq]
    · fin_cases j <;> dsimp
      · rw [commutingThreeByThreeCounterexample_inner0]; simp
      · rw [commutingThreeByThreeCounterexample_inner1]; simp
  have h0_conv : (0 : EuclideanSpace ℂ (Fin 2)) ∈
      convexHull ℝ (jointMaximalNumericalRange (matrixTupleCLM A)) := by
    have hm0 : WithLp.toLp 2 ![0, (19635 : ℂ)] ∈
        convexHull ℝ (jointMaximalNumericalRange (matrixTupleCLM A)) :=
      subset_convexHull ℝ _
        (normAttainingNumericalRange_subset_jointMaximalNumericalRange _ he0_mem)
    have hm1 : WithLp.toLp 2 ![0, (-19635 : ℂ)] ∈
        convexHull ℝ (jointMaximalNumericalRange (matrixTupleCLM A)) :=
      subset_convexHull ℝ _
        (normAttainingNumericalRange_subset_jointMaximalNumericalRange _ he1_mem)
    have hmid := (convex_convexHull ℝ _) hm0 hm1
      (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
    have hzero : (1 / 2 : ℝ) • WithLp.toLp 2 ![0, (19635 : ℂ)] +
        (1 / 2 : ℝ) • WithLp.toLp 2 ![0, (-19635 : ℂ)] = 0 := by
      ext j
      fin_cases j <;> simp [Complex.real_smul]
    rwa [hzero] at hmid
  have hBJ : IsBirkhoffJamesOrthogonalToScalars (matrixTupleCLM A) :=
    isBirkhoffJamesOrthogonalToScalars_of_zero_mem_convexHull (matrixTupleCLM A) h0_conv
  have hz0 : bestScalarApprox (matrixTupleCLM A) = 0 :=
    (isBirkhoffJamesOrthogonalToScalars_iff_bestScalarApprox_eq_zero (matrixTupleCLM A)).mp hBJ
  have hcent : centeredTuple (matrixTupleCLM A) = matrixTupleCLM A := by
    rw [centeredTuple_def, hz0, shiftScalar_zero]
  have hdist_sq : distScalarTuple (matrixTupleCLM A) ^ 2 = 1111242825 := by
    rw [← norm_columnOp_centeredTuple, hcent, hcol_sq]
  have hnot_mem : (0 : EuclideanSpace ℂ (Fin 2)) ∉
      jointMaximalNumericalRange (centeredTuple (matrixTupleCLM A)) := by
    rw [hcent, ← normAttainingNumericalRange_eq_jointMaximalNumericalRange,
      mem_normAttainingNumericalRange_iff_norm_columnOp]
    rintro ⟨x, hx1, hxnorm, hxw⟩
    have hx_sum : ‖x 0‖ ^ 2 + ‖x 1‖ ^ 2 + ‖x 2‖ ^ 2 = 1 := by
      have h := EuclideanSpace.norm_sq_eq x
      rw [hx1, one_pow, Fin.sum_univ_three] at h
      linarith
    have hx2_sq : ‖x 2‖ ^ 2 = 0 := by
      have hsq := congrArg (· ^ 2) hxnorm
      rw [commutingThreeByThreeCounterexample_apply_norm_sq, hcol_sq] at hsq
      linarith
    have hx2 : x 2 = 0 := norm_eq_zero.mp (sq_eq_zero_iff.mp hx2_sq)
    have hw0 := hxw 0
    have hw1 := hxw 1
    rw [commutingThreeByThreeCounterexample_inner0, hx2, PiLp.zero_apply] at hw0
    rw [commutingThreeByThreeCounterexample_inner1, hx2, PiLp.zero_apply] at hw1
    simp only [map_zero, zero_mul, mul_zero, add_zero, norm_zero, zero_pow two_ne_zero,
      Complex.ofReal_zero, sub_zero] at hw0 hw1
    have hprod0 : conj (x 0) * x 1 = 0 := by
      have hm := (mul_eq_zero.mp hw0.symm).resolve_left (by norm_num)
      exact hm
    have hx01 : ‖x 0‖ ^ 2 = ‖x 1‖ ^ 2 := by
      have hsub : ((‖x 0‖ ^ 2 - ‖x 1‖ ^ 2 : ℝ) : ℂ) = 0 :=
        (mul_eq_zero.mp hw1.symm).resolve_left (by norm_num)
      exact sub_eq_zero.mp (Complex.ofReal_injective hsub)
    rcases mul_eq_zero.mp hprod0 with h0 | h1
    · have hx0 : x 0 = 0 := star_eq_zero.mp h0
      rw [hx0, norm_zero, zero_pow two_ne_zero] at hx01
      rw [hx0, norm_zero, zero_pow two_ne_zero, ← hx01, hx2_sq] at hx_sum
      norm_num at hx_sum
    · rw [h1, norm_zero, zero_pow two_ne_zero] at hx01
      rw [hx01, h1, norm_zero, zero_pow two_ne_zero, hx2_sq] at hx_sum
      norm_num at hx_sum
  have hlt : supTupleVariance (matrixTupleCLM A) < distScalarTuple (matrixTupleCLM A) ^ 2 :=
    lt_of_le_of_ne (supTupleVariance_le_distScalarTuple_sq _)
      (ne_comm.mp ((distScalarTuple_sq_eq_supTupleVariance_iff_zero_mem _).not.mpr hnot_mem))
  have hnot_conv : ¬ Convex ℝ (jointMaximalNumericalRange (centeredTuple (matrixTupleCLM A))) :=
    fun hc ↦ hnot_mem ((isBirkhoffJamesOrthogonalToScalars_iff_zero_mem hc).mp
      (isBirkhoffJamesOrthogonalToScalars_centeredTuple _))
  exact ⟨hcomm, hz0, hdist_sq, hnot_conv, hlt⟩

end Remark2

/-! ### 3. Remark 4: Three-Way Equivalence When $W_0(\boldsymbol{A})$ Is Convex -/

section Remark4

/-- **Remark 4 (`main.tex:392-397`)**: whenever $W_0(\boldsymbol{A})$ is convex on a nontrivial
complex inner product space `H`, the following three conditions are equivalent:
(i) Birkhoff–James orthogonality `∀ z, ‖columnOp A‖ ≤ ‖columnOp (shiftScalar A z)‖`;
(ii) `0 ∈ jointMaximalNumericalRange A`;
(iii) the Pythagorean lower bound `∀ z, ‖columnOp A‖² + ‖z‖² ≤ ‖columnOp (shiftScalar A z)‖²`. -/
theorem remark4_tfae {ι H : Type*} [Fintype ι] [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [Nontrivial H] {A : ι → H →L[ℂ] H}
    (hconv : Convex ℝ (jointMaximalNumericalRange A)) :
    List.TFAE [
      IsBirkhoffJamesOrthogonalToScalars A,
      (0 : EuclideanSpace ℂ ι) ∈ jointMaximalNumericalRange A,
      ∀ z : EuclideanSpace ℂ ι,
        ‖columnOp A‖ ^ 2 + ‖z‖ ^ 2 ≤ ‖columnOp (shiftScalar A z)‖ ^ 2] := by
  tfae_have 1 ↔ 2 := isBirkhoffJamesOrthogonalToScalars_iff_zero_mem hconv
  tfae_have 2 → 3 := fun h0 z ↦ norm_columnOp_sq_add_norm_sq_le_shiftScalar h0 z
  tfae_have 3 → 1 := fun hpyth ↦ by
    rw [isBirkhoffJamesOrthogonalToScalars_iff]
    intro z
    have h := hpyth z
    nlinarith [sq_nonneg ‖z‖, norm_nonneg (columnOp A), norm_nonneg (columnOp (shiftScalar A z))]
  tfae_finish

end Remark4

end Papers.arxiv_2206_01503
