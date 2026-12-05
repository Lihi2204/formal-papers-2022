/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Papers contributors
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shunhua Sun, Anjian Xu, "Characterizations
   of functions in wandering subspaces of the Bergman Shift via the Hardy space of the Bidisc",
   arXiv:2209.08981 (arXiv:2209.08981v1), https://arxiv.org/abs/2209.08981v1, DOI:
   https://doi.org/10.1007/s11425-022-2011-6. Original paper copyright (c) 2022 Shunhua Sun,
   Anjian Xu, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Analysis.Complex.PolydiskHardy.BergmanShift
public import PaperLib.Analysis.Complex.PolydiskHardy.Toeplitz

/-!
# Bidisk Hardy Model of the Bergman Shift, Series Representation, and Dirichlet Space Isometry

Formalizes the symmetric bidisk Hardy model $\mathcal{H} = H^2(\mathbb{T}^2) \ominus [z - w]$ of the
Bergman shift, Proposition 2.1, and Remarks 2.7 and 2.10 of Shunhua Sun and Anjian Xu,
*Characterizations of functions in wandering subspaces of the Bergman Shift via the Hardy space of
the Bidisc* (`arXiv:2209.08981v1`, `main.tex`), in Lean with standard
axioms.

## Main declarations

All declarations below reside in `namespace Papers.arxiv_2209_08981`:

* `rudinPoly`, `rudinSubspace`, `SymmetricBidiskSpace`,
  `mem_rudinSubspace_iff`, `rudinBasis`,
  `diagDiffOp`, `diagDiffSubmodule`,
  `diagDiffSubmodule_eq_rudinSubspace_orthogonal`,
  `rudinSubspace_sup_diagDiffSubmodule`:
  homogeneous symmetric polynomials $p_n(z, w) = \sum_{i=0}^n z^i w^{n-i}$, Rudin's symmetric
  subspace $\mathcal{H} \subseteq H^2(\mathbb{T}^2)$, its orthonormal basis
  $\{(n + 1)^{-1/2} p_n\}_{n \ge 0}$, the diagonal difference submodule $[z - w]$, and the
  orthogonal decomposition $H^2(\mathbb{T}^2) = \mathcal{H} \oplus [z - w]$.
* `rudinCompression_coordShift_zero_eq_one`, `bergmanCompression`,
  `bergmanCompression_pow_apply_zero`,
  `bergmanCompression_pow_apply_one`,
  `coe_pow_adjoint_bergmanCompression_zero`,
  `coe_pow_adjoint_bergmanCompression_one`,
  `bergmanToRudinEquiv`, `coe_bergmanToRudinEquiv_monomial`,
  `bergmanToRudinEquiv_shift`,
  `exists_infinite_wandering_chain_bergmanCompression`:
  the compressed shift $B = P_{\mathcal{H}} T_z|_{\mathcal{H}} =
  P_{\mathcal{H}} T_w|_{\mathcal{H}}$, its unitary equivalence
  $U : A^2(\mathbb{D}) \xrightarrow{\sim} \mathcal{H}$ sending $z^n$ to $(n + 1)^{-1} p_n$, and
  the transported infinite-index invariant subspace chain.
* `bidiskToLpHardy_of_mem_rudinSubspace`,
  `hasSum_series_repr_of_mem_rudinSubspace`,
  `SymmetricBidiskSpace.hasSum_series_repr`,
  `diskFunction_eq_tsum_pow_mul_backwardShift_sliceZero`,
  `SymmetricBidiskSpace.hasSum_inner_backwardShift_sliceZero`:
  Proposition 2.1 expanding $q \in \mathcal{H}$ as $\sum_{j=0}^\infty z^j T_w^{* j} q(0, w)$ in
  $H^2(\mathbb{T}^2)$ and on the open unit bidisk.
* `dirichletToHardy`, `dirichletToRudin`,
  `inner_dirichletToRudin`,
  `bidiskSliceZero_dirichletToRudin`,
  `dirichletToRudin_symm_sliceZero`,
  `inner_dirichletToRudin_adjoint_bergmanCompression`:
  Remarks 2.7 and 2.10 realizing the radial-derivative Dirichlet inner product and backward shift on
  `Complex.DiskDirichletSpace 2` inside $\mathcal{H}$.

## Source correspondence

In `main.tex`:
* Section 1 (`lines 90–100`): `rudinPoly`, `rudinSubspace`,
  `SymmetricBidiskSpace`, `diagDiffSubmodule`,
  `diagDiffSubmodule_eq_rudinSubspace_orthogonal`,
  `rudinCompression_coordShift_zero_eq_one`, `bergmanCompression`,
  `bergmanToRudinEquiv`, `coe_bergmanToRudinEquiv_monomial`,
  `bergmanToRudinEquiv_shift`.
* Proposition 2.1 (`lines 106–121`): `bidiskToLpHardy_of_mem_rudinSubspace`,
  `hasSum_series_repr_of_mem_rudinSubspace`,
  `SymmetricBidiskSpace.hasSum_series_repr`,
  `diskFunction_eq_tsum_pow_mul_backwardShift_sliceZero`.
* Remark 2.7 (`lines 195–204`): `dirichletToHardy`, `dirichletToRudin`,
  `hasSum_dirichletToRudin`, `inner_dirichletToRudin`.
* Remark 2.10 (`lines 231–237`): `bidiskSliceZero_dirichletToRudin`,
  `dirichletToRudin_symm_sliceZero`,
  `adjoint_bergmanCompression_dirichletToRudin`,
  `inner_dirichletToRudin_adjoint_bergmanCompression`.

## Formalization Notes

None.
-/

public section

noncomputable section

open Filter MeasureTheory UnitAddTorus Metric Set Submodule TopologicalSpace Topology
open scoped ComplexConjugate ENNReal InnerProductSpace Real

namespace Papers.arxiv_2209_08981

/-! ### Section 1: Rudin's Symmetric Subspace $\mathcal{H}$ and $[z - w]$ -/

private lemma separableSpace_of_hilbertBasis {ι E : Type*} [Countable ι]
    [NormedAddCommGroup E] [InnerProductSpace ℂ E] (b : HilbertBasis ι ℂ E) :
    SeparableSpace E := by
  rw [← TopologicalSpace.isSeparable_univ_iff]
  have hcl : closure (Submodule.span ℂ (Set.range b) : Set E) = Set.univ := by
    rw [← Submodule.topologicalClosure_coe, b.dense_span, Submodule.top_coe]
  exact hcl ▸ ((Set.countable_range b).isSeparable.span (R := ℂ)).closure

/-- The homogeneous symmetric polynomial $p_n(z, w) = \sum_{i=0}^n z^i w^{n-i}$ in
`PolydiskHardySpace (Fin 2)`. -/
def rudinPoly (n : ℕ) : PolydiskHardySpace (Fin 2) :=
  ∑ i ∈ Finset.range (n + 1), hardyBasis (Fin 2) ![i, n - i]

/-- Definitional expansion of `rudinPoly`. -/
theorem rudinPoly_def (n : ℕ) :
    rudinPoly n = ∑ i ∈ Finset.range (n + 1), hardyBasis (Fin 2) ![i, n - i] := by
  rfl

@[simp, grind =]
theorem hardyBasis_repr_rudinPoly (n : ℕ) (α : Fin 2 → ℕ) :
    (hardyBasis (Fin 2)).repr (rudinPoly n) α = if α 0 + α 1 = n then 1 else 0 := by
  rw [HilbertBasis.repr_apply_apply, rudinPoly_def, inner_sum]
  have hon := orthonormal_iff_ite.mp (hardyBasis (Fin 2)).orthonormal
  by_cases hsum : α 0 + α 1 = n
  · rw [ite_eq_left hsum]
    have hmem : α 0 ∈ Finset.range (n + 1) := Finset.mem_range.mpr (by omega)
    rw [Finset.sum_eq_single (α 0)]
    · rw [hon, ite_eq_left]
      ext j; fin_cases j
      · rfl
      · simp; omega
    · intro i _ hne
      rw [hon, ite_eq_right]
      intro heq
      exact hne (by simpa using (congrFun heq 0).symm)
    · intro hnot; exact absurd hmem hnot
  · rw [ite_eq_right hsum]
    refine Finset.sum_eq_zero fun i hi ↦ ?_
    have hi_le : i ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
    rw [hon, ite_eq_right]
    intro heq
    have h0 : α 0 = i := by simpa using congrFun heq 0
    have h1 : α 1 = n - i := by simpa using congrFun heq 1
    omega

private lemma diskFunction_finset_sum {d ι : Type*} [Fintype d] (s : Finset ι)
    (f : ι → PolydiskHardySpace d) {z : d → ℂ} (hz : ∀ j, ‖z j‖ < 1) :
    (∑ i ∈ s, f i).diskFunction z = ∑ i ∈ s, (f i).diskFunction z := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, PolydiskHardySpace.diskFunction_add _ _ hz, ih]

/-- On the open unit bidisk (`‖z‖ < 1`, `‖w‖ < 1`), the interior power series of `rudinPoly n` at
`![z, w]` evaluates to $\sum_{i=0}^n z^i w^{n-i}$. -/
theorem diskFunction_rudinPoly (n : ℕ) {z w : ℂ} (hz : ‖z‖ < 1) (hw : ‖w‖ < 1) :
    (rudinPoly n).diskFunction ![z, w] = ∑ i ∈ Finset.range (n + 1), z ^ i * w ^ (n - i) := by
  have hzw : ∀ j : Fin 2, ‖(![z, w] : Fin 2 → ℂ) j‖ < 1 := fun j ↦ by fin_cases j <;> simpa
  rw [rudinPoly_def, diskFunction_finset_sum _ _ hzw]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [PolydiskHardySpace.diskFunction_hardyBasis, Fin.prod_univ_two]
  simp

/-- Orthogonality and inner product of `rudinPoly`:
`⟪rudinPoly m, rudinPoly n⟫_ℂ` equals `(n : ℂ) + 1` when `m = n` and `0` otherwise. -/
theorem inner_rudinPoly (m n : ℕ) :
    ⟪rudinPoly m, rudinPoly n⟫_ℂ = if m = n then (n : ℂ) + 1 else 0 := by
  rw [rudinPoly_def, sum_inner]
  have hcongr : ∑ i ∈ Finset.range (m + 1), ⟪hardyBasis (Fin 2) ![i, m - i], rudinPoly n⟫_ℂ =
      ∑ _i ∈ Finset.range (m + 1), (if m = n then (1 : ℂ) else 0) := by
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    have hi_le : i ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
    rw [← HilbertBasis.repr_apply_apply, hardyBasis_repr_rudinPoly]
    simp [Nat.add_sub_of_le hi_le]
  rw [hcongr, Finset.sum_const, Finset.card_range]
  split_ifs with hmn
  · subst hmn; simp
  · simp

/-- Norm of `rudinPoly n`: `‖rudinPoly n‖ = Real.sqrt ((n : ℝ) + 1)`. -/
theorem norm_rudinPoly (n : ℕ) : ‖rudinPoly n‖ = Real.sqrt ((n : ℝ) + 1) := by
  have hsq : ‖rudinPoly n‖ ^ 2 = (n : ℝ) + 1 := by
    rw [norm_sq_eq_re_inner (𝕜 := ℂ), inner_rudinPoly, ite_eq_left rfl]
    simp
  have hrt := congrArg Real.sqrt hsq
  rwa [Real.sqrt_sq (norm_nonneg _)] at hrt

/-- Rudin's symmetric subspace $\mathcal{H} \subseteq H^2(\mathbb{T}^2)$, defined as the closed
complex linear span of `{rudinPoly n | n : ℕ}`. -/
def rudinSubspace : Submodule ℂ (PolydiskHardySpace (Fin 2)) :=
  (Submodule.span ℂ (Set.range rudinPoly)).topologicalClosure

/-- Definitional expansion of `rudinSubspace`. -/
theorem rudinSubspace_def :
    rudinSubspace = (Submodule.span ℂ (Set.range rudinPoly)).topologicalClosure := by
  rfl

/-- `rudinSubspace` is norm-closed in `PolydiskHardySpace (Fin 2)`. -/
theorem isClosed_rudinSubspace :
    IsClosed (rudinSubspace : Set (PolydiskHardySpace (Fin 2))) :=
  Submodule.isClosed_topologicalClosure _

/-- Every `rudinPoly n` belongs to `rudinSubspace`. -/
theorem rudinPoly_mem_rudinSubspace (n : ℕ) : rudinPoly n ∈ rudinSubspace :=
  Submodule.le_topologicalClosure _ (Submodule.subset_span ⟨n, rfl⟩)

/-- The Hilbert space $\mathcal{H} = \overline{\mathrm{span}}\{p_n : n \in \mathbb{N}\} \subseteq
H^2(\mathbb{T}^2)$ of symmetric bidisk Hardy functions. -/
abbrev SymmetricBidiskSpace := ↥rudinSubspace

/-- `SymmetricBidiskSpace` is a complete complex Hilbert space. -/
instance instCompleteSpaceSymmetricBidiskSpace : CompleteSpace SymmetricBidiskSpace :=
  isClosed_rudinSubspace.completeSpace_coe

private def rudinMode (n : ℕ) : SymmetricBidiskSpace :=
  ⟨(Real.sqrt ((n : ℝ) + 1) : ℂ)⁻¹ • rudinPoly n,
    rudinSubspace.smul_mem _ (rudinPoly_mem_rudinSubspace n)⟩

private lemma orthonormal_rudinMode : Orthonormal ℂ rudinMode := by
  rw [orthonormal_iff_ite]
  intro m n
  change ⟪(rudinMode m : PolydiskHardySpace (Fin 2)),
    (rudinMode n : PolydiskHardySpace (Fin 2))⟫_ℂ = _
  dsimp only [rudinMode]
  rw [inner_smul_left, inner_smul_right, inner_rudinPoly, map_inv₀, Complex.conj_ofReal]
  split_ifs with hmn
  · subst hmn
    have hpos : (0 : ℝ) < (m : ℝ) + 1 := by positivity
    have hsq : (Real.sqrt ((m : ℝ) + 1) : ℂ) * (Real.sqrt ((m : ℝ) + 1) : ℂ) = (m : ℂ) + 1 := by
      rw [← Complex.ofReal_mul, Real.mul_self_sqrt hpos.le]; push_cast; rfl
    rw [← mul_assoc, ← mul_inv, hsq, inv_mul_cancel₀ (by exact_mod_cast hpos.ne')]
  · simp

private lemma top_le_closure_span_rudinMode :
    (⊤ : Submodule ℂ SymmetricBidiskSpace) ≤
      (Submodule.span ℂ (Set.range rudinMode)).topologicalClosure := by
  rintro ⟨q, hq⟩ _
  rw [← SetLike.mem_coe, Submodule.topologicalClosure_coe, Metric.mem_closure_iff]
  intro ε hε
  have hq_cl : q ∈ closure (Submodule.span ℂ (Set.range rudinPoly) : Set _) := by
    rwa [← Submodule.topologicalClosure_coe]
  obtain ⟨u, hu, hdist⟩ := Metric.mem_closure_iff.mp hq_cl ε hε
  have hu_in : ∃ y ∈ Submodule.span ℂ (Set.range rudinMode),
      (y : PolydiskHardySpace (Fin 2)) = u := by
    refine Submodule.span_induction ?_ ⟨0, Submodule.zero_mem _, rfl⟩
      (fun x₁ x₂ _ _ ⟨y₁, hy₁, h₁⟩ ⟨y₂, hy₂, h₂⟩ ↦
        ⟨y₁ + y₂, Submodule.add_mem _ hy₁ hy₂, by simp [h₁, h₂]⟩)
      (fun c x _ ⟨y, hy, h⟩ ↦ ⟨c • y, Submodule.smul_mem _ c hy, by simp [h]⟩) hu
    rintro _ ⟨n, rfl⟩
    refine ⟨(Real.sqrt ((n : ℝ) + 1) : ℂ) • rudinMode n,
      Submodule.smul_mem _ _ (Submodule.subset_span ⟨n, rfl⟩), ?_⟩
    have hne : (Real.sqrt ((n : ℝ) + 1) : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr (by positivity)).ne'
    change (Real.sqrt ((n : ℝ) + 1) : ℂ) • ((Real.sqrt ((n : ℝ) + 1) : ℂ)⁻¹ • rudinPoly n) = _
    rw [smul_smul, mul_inv_cancel₀ hne, one_smul]
  obtain ⟨y, hy, rfl⟩ := hu_in
  exact ⟨y, hy, hdist⟩

/-- The orthonormal Hilbert basis $\{(n + 1)^{-1/2} p_n\}_{n \ge 0}$ of `SymmetricBidiskSpace`. -/
def rudinBasis : HilbertBasis ℕ ℂ SymmetricBidiskSpace :=
  HilbertBasis.mk orthonormal_rudinMode top_le_closure_span_rudinMode

@[simp, grind =]
theorem coe_rudinBasis (n : ℕ) :
    (rudinBasis n : PolydiskHardySpace (Fin 2)) =
      (Real.sqrt ((n : ℝ) + 1) : ℂ)⁻¹ • rudinPoly n := by
  change ((HilbertBasis.mk orthonormal_rudinMode top_le_closure_span_rudinMode n :
    SymmetricBidiskSpace) : PolydiskHardySpace (Fin 2)) = _
  rw [HilbertBasis.coe_mk]
  rfl

/-- `SymmetricBidiskSpace` is a separable complex Hilbert space. -/
instance instSeparableSpaceSymmetricBidiskSpace : SeparableSpace SymmetricBidiskSpace :=
  separableSpace_of_hilbertBasis rudinBasis

private lemma repr_eq_of_mem_rudinSubspace {q : PolydiskHardySpace (Fin 2)}
    (hq : q ∈ rudinSubspace) (i j : ℕ) :
    (hardyBasis (Fin 2)).repr q ![i, j] = (hardyBasis (Fin 2)).repr q ![0, i + j] := by
  let L : PolydiskHardySpace (Fin 2) →L[ℂ] ℂ :=
    innerSL ℂ (hardyBasis (Fin 2) ![i, j] - hardyBasis (Fin 2) ![0, i + j])
  have hsub : Submodule.span ℂ (Set.range rudinPoly) ≤ LinearMap.ker L.toLinearMap := by
    refine Submodule.span_le.mpr ?_
    rintro _ ⟨n, rfl⟩
    simp only [SetLike.mem_coe, LinearMap.mem_ker, ContinuousLinearMap.coe_coe, L,
      innerSL_apply_apply, inner_sub_left, ← HilbertBasis.repr_apply_apply,
      hardyBasis_repr_rudinPoly]
    simp
  have hmem : q ∈ LinearMap.ker L.toLinearMap :=
    (Submodule.span ℂ (Set.range rudinPoly)).topologicalClosure_minimal hsub L.isClosed_ker hq
  simp only [LinearMap.mem_ker, ContinuousLinearMap.coe_coe, L, innerSL_apply_apply,
    inner_sub_left, ← HilbertBasis.repr_apply_apply, sub_eq_zero] at hmem
  exact hmem

/-- **Fourier-mode characterization of Rudin's subspace $\mathcal{H}$**: a bidisk Hardy function
`q` belongs to `rudinSubspace` if and only if its `(i, j)`-th Hardy coefficient depends only on
`i + j`. -/
theorem mem_rudinSubspace_iff (q : PolydiskHardySpace (Fin 2)) :
    q ∈ rudinSubspace ↔
      ∀ i j : ℕ, (hardyBasis (Fin 2)).repr q ![i, j] = (hardyBasis (Fin 2)).repr q ![0, i + j] := by
  refine ⟨fun hq i j ↦ repr_eq_of_mem_rudinSubspace hq i j, fun hq ↦ ?_⟩
  let r : PolydiskHardySpace (Fin 2) := q - rudinSubspace.starProjection q
  have hr_orth : r ∈ rudinSubspaceᗮ := rudinSubspace.sub_starProjection_mem_orthogonal q
  have hr_sym : ∀ i j : ℕ, (hardyBasis (Fin 2)).repr r ![i, j] =
      (hardyBasis (Fin 2)).repr r ![0, i + j] := fun i j ↦ by
    have hproj := repr_eq_of_mem_rudinSubspace (rudinSubspace.starProjection_apply_mem q) i j
    simp only [r, map_sub, lp.coeFn_sub, Pi.sub_apply, hq i j, hproj]
  have hr0 : ∀ n : ℕ, (hardyBasis (Fin 2)).repr r ![0, n] = 0 := fun n ↦ by
    have horth : ⟪rudinPoly n, r⟫_ℂ = 0 :=
      (rudinSubspace.mem_orthogonal r).mp hr_orth (rudinPoly n) (rudinPoly_mem_rudinSubspace n)
    rw [rudinPoly_def, sum_inner] at horth
    have hcongr : ∑ i ∈ Finset.range (n + 1), ⟪hardyBasis (Fin 2) ![i, n - i], r⟫_ℂ =
        ∑ _i ∈ Finset.range (n + 1), (hardyBasis (Fin 2)).repr r ![0, n] := by
      refine Finset.sum_congr rfl fun i hi ↦ ?_
      have hi_le : i ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
      rw [← HilbertBasis.repr_apply_apply, hr_sym i (n - i), Nat.add_sub_of_le hi_le]
    rw [hcongr, Finset.sum_const, Finset.card_range, nsmul_eq_mul] at horth
    have hne : ((n + 1 : ℕ) : ℂ) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero n
    exact (mul_eq_zero.mp horth).resolve_left hne
  have hr_eq_zero : r = 0 := by
    refine (hardyBasis (Fin 2)).repr.injective ?_
    rw [map_zero]
    refine lp.ext (funext fun α ↦ ?_)
    have hα : α = ![α 0, α 1] := funext fun k ↦ by fin_cases k <;> rfl
    rw [lp.coeFn_zero, Pi.zero_apply, hα, hr_sym, hr0]
  have hq_eq : q = rudinSubspace.starProjection q := sub_eq_zero.mp hr_eq_zero
  rw [hq_eq]
  exact rudinSubspace.starProjection_apply_mem q

/-- Coordinate symmetry of every `q ∈ rudinSubspace`:
`(hardyBasis (Fin 2)).repr q ![i, j] = (hardyBasis (Fin 2)).repr q ![j, i]`. -/
theorem repr_swap_of_mem_rudinSubspace {q : PolydiskHardySpace (Fin 2)}
    (hq : q ∈ rudinSubspace) (i j : ℕ) :
    (hardyBasis (Fin 2)).repr q ![i, j] = (hardyBasis (Fin 2)).repr q ![j, i] := by
  rw [(mem_rudinSubspace_iff q).mp hq i j, (mem_rudinSubspace_iff q).mp hq j i, add_comm]

/-- Coordinate formula for `rudinBasis`:
`rudinBasis.repr q n = √(n + 1) * (hardyBasis (Fin 2)).repr q ![0, n]`. -/
theorem rudinBasis_repr (q : SymmetricBidiskSpace) (n : ℕ) :
    rudinBasis.repr q n =
      (Real.sqrt ((n : ℝ) + 1) : ℂ) *
        (hardyBasis (Fin 2)).repr (q : PolydiskHardySpace (Fin 2)) ![0, n] := by
  rw [HilbertBasis.repr_apply_apply]
  change ⟪(rudinBasis n : PolydiskHardySpace (Fin 2)), (q : PolydiskHardySpace (Fin 2))⟫_ℂ = _
  rw [coe_rudinBasis, inner_smul_left, rudinPoly_def, sum_inner, map_inv₀, Complex.conj_ofReal]
  have hcongr : ∑ i ∈ Finset.range (n + 1),
      ⟪hardyBasis (Fin 2) ![i, n - i], (q : PolydiskHardySpace (Fin 2))⟫_ℂ =
      ∑ _i ∈ Finset.range (n + 1),
        (hardyBasis (Fin 2)).repr (q : PolydiskHardySpace (Fin 2)) ![0, n] := by
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    have hi_le : i ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
    rw [← HilbertBasis.repr_apply_apply, repr_eq_of_mem_rudinSubspace q.2, Nat.add_sub_of_le hi_le]
  rw [hcongr, Finset.sum_const, Finset.card_range, nsmul_eq_mul, ← mul_assoc]
  congr 1
  have hpos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  have hne : (Real.sqrt ((n : ℝ) + 1) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr hpos).ne'
  have hsq : (Real.sqrt ((n : ℝ) + 1) : ℂ) * (Real.sqrt ((n : ℝ) + 1) : ℂ) = ((n + 1 : ℕ) : ℂ) := by
    rw [← Complex.ofReal_mul, Real.mul_self_sqrt hpos.le]; push_cast; rfl
  rw [← hsq, inv_mul_cancel_left₀ hne]

/-- The diagonal difference operator $T_z - T_w$ on `PolydiskHardySpace (Fin 2)`. -/
def diagDiffOp : PolydiskHardySpace (Fin 2) →L[ℂ] PolydiskHardySpace (Fin 2) :=
  coordShift (Fin 2) 0 - coordShift (Fin 2) 1

/-- Definitional expansion of `diagDiffOp`. -/
theorem diagDiffOp_def : diagDiffOp = coordShift (Fin 2) 0 - coordShift (Fin 2) 1 := by
  rfl

/-- The closed submodule $[z - w] = \overline{(T_z - T_w) H^2(\mathbb{T}^2)}$ of
`PolydiskHardySpace (Fin 2)`. -/
def diagDiffSubmodule : Submodule ℂ (PolydiskHardySpace (Fin 2)) :=
  (LinearMap.range diagDiffOp.toLinearMap).topologicalClosure

/-- Definitional expansion of `diagDiffSubmodule`. -/
theorem diagDiffSubmodule_def :
    diagDiffSubmodule = (LinearMap.range diagDiffOp.toLinearMap).topologicalClosure := by
  rfl

/-- `diagDiffSubmodule` is norm-closed in `PolydiskHardySpace (Fin 2)`. -/
theorem isClosed_diagDiffSubmodule :
    IsClosed (diagDiffSubmodule : Set (PolydiskHardySpace (Fin 2))) :=
  Submodule.isClosed_topologicalClosure _

/-- `diagDiffSubmodule` is invariant under `coordShift (Fin 2) i` for every `i : Fin 2`. -/
theorem map_coordShift_diagDiffSubmodule_le (i : Fin 2) :
    diagDiffSubmodule.map (coordShift (Fin 2) i).toLinearMap ≤ diagDiffSubmodule := by
  have hrange : (LinearMap.range diagDiffOp.toLinearMap).map (coordShift (Fin 2) i).toLinearMap ≤
      diagDiffSubmodule := by
    rintro _ ⟨_, ⟨h, rfl⟩, rfl⟩
    refine Submodule.le_topologicalClosure _ ⟨coordShift (Fin 2) i h, ?_⟩
    change diagDiffOp (coordShift (Fin 2) i h) = coordShift (Fin 2) i (diagDiffOp h)
    have hc0 := congrArg (fun T : PolydiskHardySpace (Fin 2) →L[ℂ] _ ↦ T h)
      (coordShift_comm (d := Fin 2) i 0).eq
    have hc1 := congrArg (fun T : PolydiskHardySpace (Fin 2) →L[ℂ] _ ↦ T h)
      (coordShift_comm (d := Fin 2) i 1).eq
    simp only [mul_apply_eq_comp] at hc0 hc1
    rw [diagDiffOp_def, _root_.sub_apply, _root_.sub_apply, map_sub, hc0, hc1]
  rw [diagDiffSubmodule_def, Submodule.map_le_iff_le_comap]
  refine (LinearMap.range diagDiffOp.toLinearMap).topologicalClosure_minimal ?_
    (isClosed_diagDiffSubmodule.preimage (coordShift (Fin 2) i).continuous)
  rwa [← Submodule.map_le_iff_le_comap]

/-- `diagDiffSubmodule` is invariant under $T_z = \mathrm{coordShift}\ 0$. -/
theorem map_coordShift_zero_diagDiffSubmodule_le :
    diagDiffSubmodule.map (coordShift (Fin 2) 0).toLinearMap ≤ diagDiffSubmodule :=
  map_coordShift_diagDiffSubmodule_le 0

/-- `diagDiffSubmodule` is invariant under $T_w = \mathrm{coordShift}\ 1$. -/
theorem map_coordShift_one_diagDiffSubmodule_le :
    diagDiffSubmodule.map (coordShift (Fin 2) 1).toLinearMap ≤ diagDiffSubmodule :=
  map_coordShift_diagDiffSubmodule_le 1

/-- For every `k : ℕ` and `h : PolydiskHardySpace (Fin 2)`, $(T_z^k - T_w^k) h \in [z - w]$. -/
theorem coordShift_pow_sub_mem_diagDiffSubmodule (k : ℕ) (h : PolydiskHardySpace (Fin 2)) :
    (coordShift (Fin 2) 0 ^ k - coordShift (Fin 2) 1 ^ k) h ∈ diagDiffSubmodule := by
  induction k with
  | zero => simp
  | succ k ih =>
    have htel : (coordShift (Fin 2) 0 ^ (k + 1) - coordShift (Fin 2) 1 ^ (k + 1)) h =
        diagDiffOp ((coordShift (Fin 2) 0 ^ k) h) +
          coordShift (Fin 2) 1 ((coordShift (Fin 2) 0 ^ k - coordShift (Fin 2) 1 ^ k) h) := by
      simp only [diagDiffOp_def, pow_succ', _root_.sub_apply, mul_apply_eq_comp, map_sub]
      abel
    rw [htel]
    exact diagDiffSubmodule.add_mem
      (Submodule.le_topologicalClosure _ ⟨(coordShift (Fin 2) 0 ^ k) h, rfl⟩)
      (map_coordShift_one_diagDiffSubmodule_le ⟨_, ih, rfl⟩)

/-- Rudin's symmetric subspace $\mathcal{H}$ is the orthogonal complement of $[z - w]$. -/
theorem rudinSubspace_eq_diagDiffSubmodule_orthogonal :
    rudinSubspace = diagDiffSubmoduleᗮ := by
  ext q
  rw [diagDiffSubmodule_def, Submodule.orthogonal_closure, mem_rudinSubspace_iff,
    Submodule.mem_orthogonal]
  refine ⟨?_, fun hq i j ↦ ?_⟩
  · intro hq
    rintro _ ⟨h, rfl⟩
    let L : PolydiskHardySpace (Fin 2) →L[ℂ] ℂ := (innerSL ℂ q).comp diagDiffOp
    have hker : ∀ α : Fin 2 → ℕ, hardyBasis (Fin 2) α ∈ LinearMap.ker L.toLinearMap := fun α ↦ by
      rw [LinearMap.mem_ker, ContinuousLinearMap.coe_coe, ContinuousLinearMap.comp_apply,
        innerSL_apply_apply, inner_eq_zero_symm, diagDiffOp_def, _root_.sub_apply,
        coordShift_hardyBasis, coordShift_hardyBasis]
      change ⟪hardyBasis (Fin 2) (α + Pi.single 0 1) - hardyBasis (Fin 2) (α + Pi.single 1 1),
        q⟫_ℂ = 0
      rw [inner_sub_left, ← HilbertBasis.repr_apply_apply, ← HilbertBasis.repr_apply_apply,
        show α + Pi.single 0 1 = ![α 0 + 1, α 1] by ext k; fin_cases k <;> simp,
        show α + Pi.single 1 1 = ![α 0, α 1 + 1] by ext k; fin_cases k <;> simp,
        hq (α 0 + 1) (α 1), hq (α 0) (α 1 + 1),
        show (![0, α 0 + 1 + α 1] : Fin 2 → ℕ) = ![0, α 0 + (α 1 + 1)] by
          ext k; fin_cases k <;> simp; omega,
        sub_self]
    have htop : (⊤ : Submodule ℂ (PolydiskHardySpace (Fin 2))) ≤ LinearMap.ker L.toLinearMap := by
      rw [← (hardyBasis (Fin 2)).dense_span]
      refine (Submodule.span ℂ (Set.range (hardyBasis (Fin 2)))).topologicalClosure_minimal
        (Submodule.span_le.mpr ?_) L.isClosed_ker
      rintro _ ⟨α, rfl⟩
      exact hker α
    have hh : L h = 0 := htop (Submodule.mem_top : h ∈ ⊤)
    simpa only [L, ContinuousLinearMap.comp_apply, ContinuousLinearMap.coe_coe,
      innerSL_apply_apply, inner_eq_zero_symm] using hh
  · have hstep : ∀ a b : ℕ, (hardyBasis (Fin 2)).repr q ![a + 1, b] =
        (hardyBasis (Fin 2)).repr q ![a, b + 1] := fun a b ↦ by
      have h0 := hq (diagDiffOp (hardyBasis (Fin 2) ![a, b])) ⟨hardyBasis (Fin 2) ![a, b], rfl⟩
      rw [diagDiffOp_def, _root_.sub_apply, inner_sub_left, coordShift_hardyBasis,
        coordShift_hardyBasis, ← HilbertBasis.repr_apply_apply, ← HilbertBasis.repr_apply_apply,
        show (![a, b] : Fin 2 → ℕ) + Pi.single 0 1 = ![a + 1, b] by ext k; fin_cases k <;> simp,
        show (![a, b] : Fin 2 → ℕ) + Pi.single 1 1 = ![a, b + 1] by ext k; fin_cases k <;> simp,
        sub_eq_zero] at h0
      exact h0
    induction i generalizing j with
    | zero => simp
    | succ i ih =>
      rw [hstep i j, ih (j + 1)]
      exact congrArg ((hardyBasis (Fin 2)).repr q) (by ext k; fin_cases k <;> simp; omega)

/-- $[z - w]$ is the orthogonal complement of Rudin's symmetric subspace $\mathcal{H}$. -/
theorem diagDiffSubmodule_eq_rudinSubspace_orthogonal :
    diagDiffSubmodule = rudinSubspaceᗮ := by
  let : CompleteSpace ↥diagDiffSubmodule := isClosed_diagDiffSubmodule.completeSpace_coe
  rw [rudinSubspace_eq_diagDiffSubmodule_orthogonal, Submodule.orthogonal_orthogonal]

/-- Orthogonal sum decomposition $H^2(\mathbb{T}^2) = \mathcal{H} \oplus [z - w]$. -/
theorem rudinSubspace_sup_diagDiffSubmodule : rudinSubspace ⊔ diagDiffSubmodule = ⊤ := by
  rw [diagDiffSubmodule_eq_rudinSubspace_orthogonal]
  exact Submodule.sup_orthogonal_of_hasOrthogonalProjection

/-- `rudinSubspace` and `diagDiffSubmodule` are complementary submodules of
`PolydiskHardySpace (Fin 2)`. -/
theorem isCompl_rudinSubspace_diagDiffSubmodule : IsCompl rudinSubspace diagDiffSubmodule := by
  rw [diagDiffSubmodule_eq_rudinSubspace_orthogonal]
  exact rudinSubspace.isCompl_orthogonal

/-! ### Section 2: Compressed Bergman Shift $B$ and Unitary Equivalence $U$ -/

/-- The compressions of $T_z$ and $T_w$ to `rudinSubspace` coincide:
$P_{\mathcal{H}} T_z|_{\mathcal{H}} = P_{\mathcal{H}} T_w|_{\mathcal{H}}$. -/
theorem rudinCompression_coordShift_zero_eq_one :
    rudinSubspace.orthogonalProjectionOnto ∘L coordShift (Fin 2) 0 ∘L rudinSubspace.subtypeL =
      rudinSubspace.orthogonalProjectionOnto ∘L coordShift (Fin 2) 1 ∘L rudinSubspace.subtypeL := by
  refine ContinuousLinearMap.ext fun q ↦ ?_
  simp only [ContinuousLinearMap.comp_apply, Submodule.subtypeL_apply]
  rw [← sub_eq_zero, ← map_sub, Submodule.orthogonalProjectionOnto_eq_zero_iff,
    ← diagDiffSubmodule_eq_rudinSubspace_orthogonal]
  exact Submodule.le_topologicalClosure _ ⟨q, rfl⟩

/-- The compressed Bergman shift $B = P_{\mathcal{H}} T_z|_{\mathcal{H}}$ on
`SymmetricBidiskSpace`. -/
def bergmanCompression : SymmetricBidiskSpace →L[ℂ] SymmetricBidiskSpace :=
  rudinSubspace.orthogonalProjectionOnto ∘L coordShift (Fin 2) 0 ∘L rudinSubspace.subtypeL

/-- Definitional expansion of `bergmanCompression`. -/
theorem bergmanCompression_def :
    bergmanCompression =
      rudinSubspace.orthogonalProjectionOnto ∘L coordShift (Fin 2) 0 ∘L rudinSubspace.subtypeL := by
  rfl

/-- `bergmanCompression` also equals the compression of $T_w = \mathrm{coordShift}\ 1$ to
`rudinSubspace`. -/
theorem bergmanCompression_eq_compress_coordShift_one :
    bergmanCompression =
      rudinSubspace.orthogonalProjectionOnto ∘L coordShift (Fin 2) 1 ∘L rudinSubspace.subtypeL :=
  rudinCompression_coordShift_zero_eq_one

private lemma bergmanCompression_apply_coordShift (i : Fin 2)
    (x : PolydiskHardySpace (Fin 2)) :
    bergmanCompression (rudinSubspace.orthogonalProjectionOnto x) =
      rudinSubspace.orthogonalProjectionOnto (coordShift (Fin 2) i x) := by
  have hcomp : bergmanCompression =
      rudinSubspace.orthogonalProjectionOnto ∘L coordShift (Fin 2) i ∘L rudinSubspace.subtypeL := by
    fin_cases i
    · exact bergmanCompression_def
    · exact bergmanCompression_eq_compress_coordShift_one
  rw [hcomp, ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply,
    Submodule.subtypeL_apply, Submodule.coe_orthogonalProjectionOnto_apply]
  symm
  rw [← sub_eq_zero, ← map_sub, Submodule.orthogonalProjectionOnto_eq_zero_iff,
    ← diagDiffSubmodule_eq_rudinSubspace_orthogonal, ← map_sub]
  have hmem : x - rudinSubspace.starProjection x ∈ diagDiffSubmodule := by
    rw [diagDiffSubmodule_eq_rudinSubspace_orthogonal]
    exact rudinSubspace.sub_starProjection_mem_orthogonal x
  exact map_coordShift_diagDiffSubmodule_le i ⟨_, hmem, rfl⟩

private lemma bergmanCompression_pow_apply_aux (i : Fin 2) (k : ℕ) (q : SymmetricBidiskSpace) :
    (bergmanCompression ^ k) q =
      rudinSubspace.orthogonalProjectionOnto
        ((coordShift (Fin 2) i ^ k) (q : PolydiskHardySpace (Fin 2))) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ', mul_apply_eq_comp, ih, bergmanCompression_apply_coordShift i, pow_succ',
      mul_apply_eq_comp]

/-- Power compression identity along $T_z$: $(B^k) q = P_{\mathcal{H}}(T_z^k q)$. -/
theorem bergmanCompression_pow_apply_zero (k : ℕ) (q : SymmetricBidiskSpace) :
    (bergmanCompression ^ k) q =
      rudinSubspace.orthogonalProjectionOnto
        ((coordShift (Fin 2) 0 ^ k) (q : PolydiskHardySpace (Fin 2))) :=
  bergmanCompression_pow_apply_aux 0 k q

/-- Power compression identity along $T_w$: $(B^k) q = P_{\mathcal{H}}(T_w^k q)$. -/
theorem bergmanCompression_pow_apply_one (k : ℕ) (q : SymmetricBidiskSpace) :
    (bergmanCompression ^ k) q =
      rudinSubspace.orthogonalProjectionOnto
        ((coordShift (Fin 2) 1 ^ k) (q : PolydiskHardySpace (Fin 2))) :=
  bergmanCompression_pow_apply_aux 1 k q

/-- Inner-product identity for $B^k$ via $T_z^k$:
`⟪(bergmanCompression ^ k) q₁, q₂⟫_ℂ = ⟪(coordShift (Fin 2) 0 ^ k) q₁, q₂⟫_ℂ`. -/
theorem inner_bergmanCompression_pow_left_zero (k : ℕ) (q₁ q₂ : SymmetricBidiskSpace) :
    ⟪(bergmanCompression ^ k) q₁, q₂⟫_ℂ =
      ⟪(coordShift (Fin 2) 0 ^ k) (q₁ : PolydiskHardySpace (Fin 2)),
        (q₂ : PolydiskHardySpace (Fin 2))⟫_ℂ := by
  rw [bergmanCompression_pow_apply_zero, ← inner_conj_symm,
    Submodule.inner_orthogonalProjectionOnto_eq_of_mem_left, inner_conj_symm]

/-- Inner-product identity for $B^k$ via $T_w^k$:
`⟪(bergmanCompression ^ k) q₁, q₂⟫_ℂ = ⟪(coordShift (Fin 2) 1 ^ k) q₁, q₂⟫_ℂ`. -/
theorem inner_bergmanCompression_pow_left_one (k : ℕ) (q₁ q₂ : SymmetricBidiskSpace) :
    ⟪(bergmanCompression ^ k) q₁, q₂⟫_ℂ =
      ⟪(coordShift (Fin 2) 1 ^ k) (q₁ : PolydiskHardySpace (Fin 2)),
        (q₂ : PolydiskHardySpace (Fin 2))⟫_ℂ := by
  rw [bergmanCompression_pow_apply_one, ← inner_conj_symm,
    Submodule.inner_orthogonalProjectionOnto_eq_of_mem_left, inner_conj_symm]

private lemma coe_pow_adjoint_bergmanCompression_aux (i : Fin 2) (k : ℕ)
    (q : SymmetricBidiskSpace) :
    (((ContinuousLinearMap.adjoint bergmanCompression) ^ k) q : PolydiskHardySpace (Fin 2)) =
      ((ContinuousLinearMap.adjoint (coordShift (Fin 2) i)) ^ k)
        (q : PolydiskHardySpace (Fin 2)) := by
  have hadj_one : ∀ u : SymmetricBidiskSpace,
      ((ContinuousLinearMap.adjoint bergmanCompression) u : PolydiskHardySpace (Fin 2)) =
        (ContinuousLinearMap.adjoint (coordShift (Fin 2) i))
          (u : PolydiskHardySpace (Fin 2)) := fun u ↦ by
    let u₀ : PolydiskHardySpace (Fin 2) := u.1
    have hmem : (ContinuousLinearMap.adjoint (coordShift (Fin 2) i)) u₀ ∈ rudinSubspace := by
      rw [rudinSubspace_eq_diagDiffSubmodule_orthogonal, Submodule.mem_orthogonal]
      intro y hy
      rw [ContinuousLinearMap.adjoint_inner_right]
      have hy' : coordShift (Fin 2) i y ∈ diagDiffSubmodule :=
        map_coordShift_diagDiffSubmodule_le i ⟨y, hy, rfl⟩
      have hu' : u₀ ∈ diagDiffSubmoduleᗮ := by
        rw [← rudinSubspace_eq_diagDiffSubmodule_orthogonal]; exact u.2
      exact (diagDiffSubmodule.mem_orthogonal _).mp hu' _ hy'
    suffices hsub : (ContinuousLinearMap.adjoint bergmanCompression) u =
        ⟨(ContinuousLinearMap.adjoint (coordShift (Fin 2) i)) u₀, hmem⟩ from
      congrArg Subtype.val hsub
    refine ext_inner_left ℂ fun v ↦ ?_
    rw [ContinuousLinearMap.adjoint_inner_right]
    change ⟪bergmanCompression v, u⟫_ℂ =
      ⟪(v : PolydiskHardySpace (Fin 2)),
        (ContinuousLinearMap.adjoint (coordShift (Fin 2) i)) u₀⟫_ℂ
    rw [ContinuousLinearMap.adjoint_inner_right]
    fin_cases i
    · have h0 := inner_bergmanCompression_pow_left_zero 1 v u
      rwa [pow_one, pow_one] at h0
    · have h1 := inner_bergmanCompression_pow_left_one 1 v u
      rwa [pow_one, pow_one] at h1
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ', mul_apply_eq_comp, hadj_one, ih, pow_succ', mul_apply_eq_comp]

/-- Co-invariance adjoint identity along $T_z^*$: $(B^{* k} q) = T_z^{* k} q$ in
`PolydiskHardySpace (Fin 2)`. -/
theorem coe_pow_adjoint_bergmanCompression_zero (k : ℕ) (q : SymmetricBidiskSpace) :
    (((ContinuousLinearMap.adjoint bergmanCompression) ^ k) q : PolydiskHardySpace (Fin 2)) =
      ((ContinuousLinearMap.adjoint (coordShift (Fin 2) 0)) ^ k)
        (q : PolydiskHardySpace (Fin 2)) :=
  coe_pow_adjoint_bergmanCompression_aux 0 k q

/-- Co-invariance adjoint identity along $T_w^*$: $(B^{* k} q) = T_w^{* k} q$ in
`PolydiskHardySpace (Fin 2)`. -/
theorem coe_pow_adjoint_bergmanCompression_one (k : ℕ) (q : SymmetricBidiskSpace) :
    (((ContinuousLinearMap.adjoint bergmanCompression) ^ k) q : PolydiskHardySpace (Fin 2)) =
      ((ContinuousLinearMap.adjoint (coordShift (Fin 2) 1)) ^ k)
        (q : PolydiskHardySpace (Fin 2)) :=
  coe_pow_adjoint_bergmanCompression_aux 1 k q

/-- The unitary operator $U : A^2(\mathbb{D}) \xrightarrow{\sim} \mathcal{H}$ identifying
`Complex.DiskBergmanSpace 2` with `SymmetricBidiskSpace`. -/
def bergmanToRudinEquiv : Complex.DiskBergmanSpace 2 ≃ₗᵢ[ℂ] SymmetricBidiskSpace :=
  Complex.DiskBergmanSpace.orthonormalBasis.repr.trans rudinBasis.repr.symm

/-- Definitional expansion of `bergmanToRudinEquiv`. -/
theorem bergmanToRudinEquiv_def :
    bergmanToRudinEquiv =
      Complex.DiskBergmanSpace.orthonormalBasis.repr.trans rudinBasis.repr.symm := by
  rfl

/-- `bergmanToRudinEquiv` maps the `n`-th orthonormal basis vector of `DiskBergmanSpace 2` to
`rudinBasis n`. -/
@[grind =]
theorem bergmanToRudinEquiv_orthonormalBasis (n : ℕ) :
    bergmanToRudinEquiv (Complex.DiskBergmanSpace.orthonormalBasis n) = rudinBasis n := by
  rw [bergmanToRudinEquiv_def, LinearIsometryEquiv.trans_apply,
    Complex.DiskBergmanSpace.orthonormalBasis.repr_self, rudinBasis.repr_symm_single]

/-- Action of `bergmanToRudinEquiv` on monomials: $U(z^n) = \frac{p_n(z, w)}{n + 1}$. -/
theorem coe_bergmanToRudinEquiv_monomial (n : ℕ) :
    (bergmanToRudinEquiv (Complex.DiskBergmanSpace.monomial 2 n) : PolydiskHardySpace (Fin 2)) =
      (((n : ℂ) + 1)⁻¹) • rudinPoly n := by
  have hpos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  have hne : (Real.sqrt ((n : ℝ) + 1) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr hpos).ne'
  have hmono : Complex.DiskBergmanSpace.monomial 2 n =
      (Real.sqrt ((n : ℝ) + 1) : ℂ)⁻¹ • Complex.DiskBergmanSpace.orthonormalBasis n := by
    rw [Complex.DiskBergmanSpace.orthonormalBasis_apply, smul_smul, inv_mul_cancel₀ hne, one_smul]
  rw [hmono, map_smul, bergmanToRudinEquiv_orthonormalBasis, Submodule.coe_smul_of_tower,
    coe_rudinBasis, smul_smul, ← mul_inv, ← Complex.ofReal_mul, Real.mul_self_sqrt hpos.le]
  push_cast; rfl

/-- Weighted-shift action of `bergmanCompression` on `rudinBasis`:
$B(e_n) = \sqrt{\frac{n + 1}{n + 2}}\,e_{n+1}$. -/
theorem bergmanCompression_rudinBasis (n : ℕ) :
    bergmanCompression (rudinBasis n) =
      (Real.sqrt (((n : ℝ) + 1) / ((n : ℝ) + 2)) : ℂ) • rudinBasis (n + 1) := by
  refine rudinBasis.repr.injective (lp.ext (funext fun m ↦ ?_))
  rw [HilbertBasis.repr_apply_apply, ← inner_conj_symm]
  have h1 := inner_bergmanCompression_pow_left_zero 1 (rudinBasis n) (rudinBasis m)
  rw [pow_one, pow_one] at h1
  rw [h1, coe_rudinBasis, coe_rudinBasis, map_smul, inner_smul_left, inner_smul_right,
    rudinPoly_def, map_sum, sum_inner]
  have hsum : ∑ i ∈ Finset.range (n + 1),
      ⟪coordShift (Fin 2) 0 (hardyBasis (Fin 2) ![i, n - i]), rudinPoly m⟫_ℂ =
      if n + 1 = m then (n : ℂ) + 1 else 0 := by
    have hcongr : ∑ i ∈ Finset.range (n + 1),
        ⟪coordShift (Fin 2) 0 (hardyBasis (Fin 2) ![i, n - i]), rudinPoly m⟫_ℂ =
        ∑ _i ∈ Finset.range (n + 1), (if n + 1 = m then (1 : ℂ) else 0) := by
      refine Finset.sum_congr rfl fun i hi ↦ ?_
      have hi_le : i ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
      rw [coordShift_hardyBasis, ← HilbertBasis.repr_apply_apply, hardyBasis_repr_rudinPoly]
      have hadd : ((![i, n - i] : Fin 2 → ℕ) + Pi.single (M := fun _ : Fin 2 ↦ ℕ) 0 1) 0 +
          ((![i, n - i] : Fin 2 → ℕ) + Pi.single (M := fun _ : Fin 2 ↦ ℕ) 0 1) 1 = n + 1 := by
        simp; omega
      rw [hadd]
    rw [hcongr, Finset.sum_const, Finset.card_range]
    split_ifs <;> simp
  rw [hsum, map_smul, rudinBasis.repr_self, lp.coeFn_smul, Pi.smul_apply, smul_eq_mul,
    lp.single_apply]
  by_cases hmn : m = n + 1
  · subst hmn
    simp only [↓reduceIte, Pi.single_eq_same, mul_one, map_mul, map_inv₀, Complex.conj_ofReal,
      map_add, Complex.conj_natCast, map_one]
    have h1_pos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
    have h2_pos : (0 : ℝ) < (n : ℝ) + 2 := by positivity
    have hsq : (Real.sqrt ((n : ℝ) + 1) : ℂ) * (Real.sqrt ((n : ℝ) + 1) : ℂ) = (n : ℂ) + 1 := by
      rw [← Complex.ofReal_mul, Real.mul_self_sqrt h1_pos.le]; push_cast; rfl
    rw [show ((n + 1 : ℕ) : ℝ) + 1 = (n : ℝ) + 2 by push_cast; ring,
      Real.sqrt_div h1_pos.le, Complex.ofReal_div, ← hsq]
    have hne1 : (Real.sqrt ((n : ℝ) + 1) : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr h1_pos).ne'
    have hne2 : (Real.sqrt ((n : ℝ) + 2) : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr h2_pos).ne'
    field_simp [hne1, hne2]
  · rw [ite_eq_right (Ne.symm hmn), Pi.single_eq_of_ne hmn]
    simp

/-- `bergmanToRudinEquiv` intertwines `Complex.DiskBergmanSpace.shift` with
`bergmanCompression`. -/
theorem bergmanToRudinEquiv_shift (f : Complex.DiskBergmanSpace 2) :
    bergmanToRudinEquiv (Complex.DiskBergmanSpace.shift f) =
      bergmanCompression (bergmanToRudinEquiv f) := by
  let U : Complex.DiskBergmanSpace 2 →L[ℂ] SymmetricBidiskSpace :=
    bergmanToRudinEquiv.toContinuousLinearEquiv.toContinuousLinearMap
  let L : Complex.DiskBergmanSpace 2 →L[ℂ] SymmetricBidiskSpace :=
    U.comp Complex.DiskBergmanSpace.shift - bergmanCompression.comp U
  have hker : ∀ n : ℕ, Complex.DiskBergmanSpace.orthonormalBasis n ∈ LinearMap.ker L.toLinearMap :=
    fun n ↦ by
      simp only [LinearMap.mem_ker, ContinuousLinearMap.coe_coe, L, _root_.sub_apply,
        ContinuousLinearMap.comp_apply, U, ContinuousLinearEquiv.coe_coe,
        LinearIsometryEquiv.coe_toContinuousLinearEquiv,
        Complex.DiskBergmanSpace.shift_orthonormalBasis, map_smul,
        bergmanToRudinEquiv_orthonormalBasis, bergmanCompression_rudinBasis, sub_self]
  have htop : (⊤ : Submodule ℂ (Complex.DiskBergmanSpace 2)) ≤ LinearMap.ker L.toLinearMap := by
    rw [← Complex.DiskBergmanSpace.orthonormalBasis.dense_span]
    refine (Submodule.span ℂ
      (Set.range Complex.DiskBergmanSpace.orthonormalBasis)).topologicalClosure_minimal
      (Submodule.span_le.mpr ?_) L.isClosed_ker
    rintro _ ⟨n, rfl⟩
    exact hker n
  exact sub_eq_zero.mp (htop (Submodule.mem_top : f ∈ ⊤))

/-- Sharp lower bound for `bergmanCompression`:
`(Real.sqrt 2)⁻¹ * ‖q‖ ≤ ‖bergmanCompression q‖`. -/
theorem one_div_sqrt_two_mul_norm_le_norm_bergmanCompression (q : SymmetricBidiskSpace) :
    (Real.sqrt 2)⁻¹ * ‖q‖ ≤ ‖bergmanCompression q‖ := by
  have h := Complex.DiskBergmanSpace.one_div_sqrt_two_mul_norm_le_norm_shift
    (bergmanToRudinEquiv.symm q)
  rw [← bergmanToRudinEquiv.norm_map (Complex.DiskBergmanSpace.shift _),
    bergmanToRudinEquiv_shift, LinearIsometryEquiv.apply_symm_apply,
    LinearIsometryEquiv.norm_map] at h
  exact h

/-- The operator norm of `bergmanCompression` equals `1`. -/
theorem norm_bergmanCompression_eq_one : ‖bergmanCompression‖ = 1 := by
  refine le_antisymm ?_ ?_
  · refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun q ↦ ?_
    rw [one_mul, ← bergmanToRudinEquiv.apply_symm_apply q, ← bergmanToRudinEquiv_shift,
      bergmanToRudinEquiv.norm_map, LinearIsometryEquiv.apply_symm_apply]
    exact (Complex.DiskBergmanSpace.norm_shift_apply_le _).trans_eq
      (LinearIsometryEquiv.norm_map _ _)
  · have hle : ‖Complex.DiskBergmanSpace.shift‖ ≤ ‖bergmanCompression‖ := by
      refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun f ↦ ?_
      rw [← bergmanToRudinEquiv.norm_map (Complex.DiskBergmanSpace.shift f),
        bergmanToRudinEquiv_shift, ← bergmanToRudinEquiv.norm_map f]
      exact bergmanCompression.le_opNorm (bergmanToRudinEquiv f)
    rwa [Complex.DiskBergmanSpace.norm_shift_eq_one] at hle

/-- **Infinite-index invariant subspace chain for `bergmanCompression`**: there exists a strictly
decreasing sequence `(M r)` of closed `bergmanCompression`-invariant subspaces of
`SymmetricBidiskSpace` whose wandering subspaces are all infinite-dimensional. -/
theorem exists_infinite_wandering_chain_bergmanCompression :
    ∃ M : ℕ → Submodule ℂ SymmetricBidiskSpace,
      ∀ r : ℕ,
        IsClosed (M r : Set SymmetricBidiskSpace) ∧
          (M r).map bergmanCompression.toLinearMap ≤ M r ∧
          M (r + 1) < M r ∧
          ¬ FiniteDimensional ℂ ↥(bergmanCompression.wanderingSubmodule (M r)) := by
  obtain ⟨N, hN⟩ := Complex.DiskBergmanSpace.exists_infinite_wandering_chain
  let e := bergmanToRudinEquiv
  let fL : Complex.DiskBergmanSpace 2 →ₗ[ℂ] SymmetricBidiskSpace := e.toLinearEquiv
  refine ⟨fun r ↦ (N r).map fL, fun r ↦ ?_⟩
  rcases hN r with ⟨hclosed, hinv, hlt, hinf⟩
  have hMr_closed : IsClosed (((N r).map fL : Submodule ℂ SymmetricBidiskSpace) :
      Set SymmetricBidiskSpace) := by
    rw [Submodule.map_coe]
    exact e.toHomeomorph.isClosedMap (N r : Set _) hclosed
  have hMr_inv : ((N r).map fL).map bergmanCompression.toLinearMap ≤ (N r).map fL := by
    rintro _ ⟨_, ⟨x, hx, rfl⟩, rfl⟩
    exact ⟨Complex.DiskBergmanSpace.shift x, hinv ⟨x, hx, rfl⟩, bergmanToRudinEquiv_shift x⟩
  have hMr_lt : (N (r + 1)).map fL < (N r).map fL := by
    refine lt_of_le_of_ne (Submodule.map_mono hlt.le) fun heq ↦ hlt.ne ?_
    have hcomap := congrArg (Submodule.comap fL) heq
    rwa [Submodule.comap_map_eq_of_injective e.injective,
      Submodule.comap_map_eq_of_injective e.injective] at hcomap
  have hmap_shift : ((N r).map Complex.DiskBergmanSpace.shift.toLinearMap).map fL =
      ((N r).map fL).map bergmanCompression.toLinearMap := by
    ext y; simp only [Submodule.mem_map]
    constructor
    · rintro ⟨_, ⟨x, hx, rfl⟩, rfl⟩
      exact ⟨e x, ⟨x, hx, rfl⟩, (bergmanToRudinEquiv_shift x).symm⟩
    · rintro ⟨_, ⟨x, hx, rfl⟩, rfl⟩
      exact ⟨Complex.DiskBergmanSpace.shift x, ⟨x, hx, rfl⟩, bergmanToRudinEquiv_shift x⟩
  have hwand_eq : bergmanCompression.wanderingSubmodule ((N r).map fL) =
      (Complex.DiskBergmanSpace.shift.wanderingSubmodule (N r)).map fL := by
    rw [ContinuousLinearMap.wanderingSubmodule_def, ContinuousLinearMap.wanderingSubmodule_def,
      Submodule.map_inf fL e.injective, ← hmap_shift]
    dsimp only [fL]
    rw [Submodule.map_orthogonal_equiv _ e]
  have hMr_inf : ¬ FiniteDimensional ℂ ↥(bergmanCompression.wanderingSubmodule ((N r).map fL)) :=
    fun hfin ↦ by
      rw [hwand_eq] at hfin
      let : FiniteDimensional ℂ
        ↥((Complex.DiskBergmanSpace.shift.wanderingSubmodule (N r)).map fL) := hfin
      exact hinf (Module.Finite.equiv (Submodule.equivMapOfInjective fL e.injective _).symm)
  exact ⟨hMr_closed, hMr_inv, hMr_lt, hMr_inf⟩

/-! ### Section 3: Proposition 2.1 (Series Representation in $\mathcal{H}$) -/

private lemma hardyBasis_repr_pow_hardyBackwardShift (j m : ℕ) (g : TauCeti.HardySpace) :
    TauCeti.hardyBasis.repr ((TauCeti.hardyBackwardShift ^ j) g) m =
      TauCeti.hardyBasis.repr g (j + m) := by
  induction j generalizing m with
  | zero => simp
  | succ j ih =>
    rw [pow_succ', mul_apply_eq_comp, TauCeti.hardyBasis_repr_hardyBackwardShift, ih,
      show j + (m + 1) = j + 1 + m by omega]

/-- For every `q ∈ rudinSubspace` and `j : ℕ`, the `j`-th bidisk slice `bidiskToLpHardy q j` equals
`(TauCeti.hardyBackwardShift ^ j) (bidiskSliceZero q)`. -/
theorem bidiskToLpHardy_of_mem_rudinSubspace {q : PolydiskHardySpace (Fin 2)}
    (hq : q ∈ rudinSubspace) (j : ℕ) :
    bidiskToLpHardy q j = (TauCeti.hardyBackwardShift ^ j) (bidiskSliceZero q) := by
  refine TauCeti.hardyBasis.repr.injective (lp.ext (funext fun m ↦ ?_))
  rw [hardyBasis_repr_bidiskToLpHardy, hardyBasis_repr_pow_hardyBackwardShift,
    hardyBasis_repr_bidiskSliceZero, (mem_rudinSubspace_iff q).mp hq j m]

@[simp]
theorem bidiskToLpHardy_coe_symmetricBidiskSpace (q : SymmetricBidiskSpace) (j : ℕ) :
    bidiskToLpHardy (q : PolydiskHardySpace (Fin 2)) j =
      (TauCeti.hardyBackwardShift ^ j) (bidiskSliceZero (q : PolydiskHardySpace (Fin 2))) :=
  bidiskToLpHardy_of_mem_rudinSubspace q.2 j

/-- Every `q ∈ rudinSubspace` expands unconditionally in `PolydiskHardySpace (Fin 2)` as
$\sum_{j=0}^\infty T_z^j \iota_w(T_w^{* j} q(0, \cdot))$. -/
theorem hasSum_series_repr_of_mem_rudinSubspace {q : PolydiskHardySpace (Fin 2)}
    (hq : q ∈ rudinSubspace) :
    HasSum (fun j : ℕ ↦ (coordShift (Fin 2) 0 ^ j)
      (bidiskEmbedRight ((TauCeti.hardyBackwardShift ^ j) (bidiskSliceZero q)))) q := by
  simpa only [bidiskToLpHardy_of_mem_rudinSubspace hq] using
    hasSum_coordShift_zero_pow_bidiskEmbedRight q

/-- Every `q : SymmetricBidiskSpace` expands unconditionally in `PolydiskHardySpace (Fin 2)` as
$\sum_{j=0}^\infty T_z^j \iota_w(T_w^{* j} q(0, \cdot))$. -/
theorem SymmetricBidiskSpace.hasSum_series_repr (q : SymmetricBidiskSpace) :
    HasSum (fun j : ℕ ↦ (coordShift (Fin 2) 0 ^ j)
      (bidiskEmbedRight ((TauCeti.hardyBackwardShift ^ j)
        (bidiskSliceZero (q : PolydiskHardySpace (Fin 2))))))
      (q : PolydiskHardySpace (Fin 2)) :=
  hasSum_series_repr_of_mem_rudinSubspace q.2

private lemma diskFunction_coordShift_zero_pow (j : ℕ) (h : PolydiskHardySpace (Fin 2))
    {z w : ℂ} (hz : ‖z‖ < 1) (hw : ‖w‖ < 1) :
    ((coordShift (Fin 2) 0 ^ j) h).diskFunction ![z, w] = z ^ j * h.diskFunction ![z, w] := by
  have hzw : ∀ i : Fin 2, ‖(![z, w] : Fin 2 → ℂ) i‖ < 1 := fun i ↦ by fin_cases i <;> simpa
  have hone : ∀ u : PolydiskHardySpace (Fin 2),
      (coordShift (Fin 2) 0 u).diskFunction ![z, w] = z * u.diskFunction ![z, w] := fun u ↦ by
    let E := PolydiskHardySpace.evalCLM hzw
    let L : PolydiskHardySpace (Fin 2) →L[ℂ] ℂ := E.comp (coordShift (Fin 2) 0) - z • E
    have hker : ∀ α : Fin 2 → ℕ, hardyBasis (Fin 2) α ∈ LinearMap.ker L.toLinearMap := fun α ↦ by
      simp only [LinearMap.mem_ker, ContinuousLinearMap.coe_coe, L, _root_.sub_apply,
        ContinuousLinearMap.comp_apply, _root_.smul_apply, smul_eq_mul, E,
        PolydiskHardySpace.evalCLM_apply, coordShift_hardyBasis,
        PolydiskHardySpace.diskFunction_hardyBasis, Fin.prod_univ_two]
      simp [pow_add]; ring
    have htop : (⊤ : Submodule ℂ (PolydiskHardySpace (Fin 2))) ≤ LinearMap.ker L.toLinearMap := by
      rw [← (hardyBasis (Fin 2)).dense_span]
      refine (Submodule.span ℂ (Set.range (hardyBasis (Fin 2)))).topologicalClosure_minimal
        (Submodule.span_le.mpr ?_) L.isClosed_ker
      rintro _ ⟨α, rfl⟩
      exact hker α
    have hu : L u = 0 := htop (Submodule.mem_top : u ∈ ⊤)
    simp only [L, _root_.sub_apply, ContinuousLinearMap.comp_apply, _root_.smul_apply,
      smul_eq_mul, E, PolydiskHardySpace.evalCLM_apply] at hu
    exact sub_eq_zero.mp hu
  induction j with
  | zero => simp
  | succ j ih => rw [pow_succ', mul_apply_eq_comp, hone, ih, pow_succ', mul_assoc]

/-- Interior bidisk power-series expansion: for `q ∈ rudinSubspace` and `‖z‖ < 1`, `‖w‖ < 1`,
$F_q(z, w) = \sum_{j=0}^\infty z^j F_{T_w^{* j} q(0, \cdot)}(w)$. -/
theorem diskFunction_eq_tsum_pow_mul_backwardShift_sliceZero {q : PolydiskHardySpace (Fin 2)}
    (hq : q ∈ rudinSubspace) {z w : ℂ} (hz : ‖z‖ < 1) (hw : ‖w‖ < 1) :
    q.diskFunction ![z, w] =
      ∑' j : ℕ, z ^ j * ((TauCeti.hardyBackwardShift ^ j) (bidiskSliceZero q)).diskFunction w := by
  have hzw : ∀ i : Fin 2, ‖(![z, w] : Fin 2 → ℂ) i‖ < 1 := fun i ↦ by fin_cases i <;> simpa
  rw [← PolydiskHardySpace.evalCLM_apply hzw q]
  have hsum := (PolydiskHardySpace.evalCLM hzw).hasSum (hasSum_series_repr_of_mem_rudinSubspace hq)
  refine (hsum.congr_fun fun j ↦ ?_).tsum_eq.symm
  simp only [PolydiskHardySpace.evalCLM_apply, diskFunction_coordShift_zero_pow j _ hz hw,
    diskFunction_bidiskEmbedRight _ hz hw]

/-- Inner-product Parseval expansion of `q₁, q₂ : SymmetricBidiskSpace` along backward shifts of
their `z = 0` slices. -/
theorem SymmetricBidiskSpace.hasSum_inner_backwardShift_sliceZero
    (q₁ q₂ : SymmetricBidiskSpace) :
    HasSum (fun j : ℕ ↦
      ⟪(TauCeti.hardyBackwardShift ^ j) (bidiskSliceZero (q₁ : PolydiskHardySpace (Fin 2))),
        (TauCeti.hardyBackwardShift ^ j) (bidiskSliceZero (q₂ : PolydiskHardySpace (Fin 2)))⟫_ℂ)
      ⟪q₁, q₂⟫_ℂ := by
  change HasSum _ ⟪(q₁ : PolydiskHardySpace (Fin 2)), (q₂ : PolydiskHardySpace (Fin 2))⟫_ℂ
  simpa only [bidiskToLpHardy_coe_symmetricBidiskSpace] using
    hasSum_inner_bidiskToLpHardy (q₁ : PolydiskHardySpace (Fin 2))
      (q₂ : PolydiskHardySpace (Fin 2))

/-! ### Section 4: Remarks 2.7 and 2.10 (Dirichlet Space Isometric Model in $\mathcal{H}$) -/

private lemma hasSum_dirichlet_taylor_weighted_sq (f : Complex.DiskDirichletSpace 2) :
    HasSum (fun k : ℕ ↦ ((k : ℝ) + 1) * ‖Complex.DiskDirichletSpace.taylorCoeffCLM 2 k f‖ ^ 2)
      (‖Complex.DiskDirichletSpace.bergmanIso 2 f‖ ^ 2) := by
  have hre := Complex.reCLM.hasSum (Complex.DiskDirichletSpace.hasSum_radialDerivInner f f)
  have hrhs : Complex.reCLM (Complex.DiskDirichletSpace.radialDerivInner f f) =
      ‖Complex.DiskDirichletSpace.bergmanIso 2 f‖ ^ 2 := by
    rw [Complex.reCLM_apply, Complex.DiskDirichletSpace.radialDerivInner_def,
      ← RCLike.re_to_complex, ← norm_sq_eq_re_inner (𝕜 := ℂ)]
  rw [hrhs] at hre
  refine hre.congr_fun fun k ↦ ?_
  let c := Complex.DiskDirichletSpace.taylorCoeffCLM 2 k f
  have hsc : star c * c = ((‖c‖ ^ 2 : ℝ) : ℂ) := by
    rw [Complex.star_def, Complex.conj_mul']; push_cast; rfl
  symm
  change (((k : ℂ) + 1) * star c * c).re = ((k : ℝ) + 1) * ‖c‖ ^ 2
  rw [mul_assoc, hsc,
    show ((k : ℂ) + 1) * ((‖c‖ ^ 2 : ℝ) : ℂ) = ((((k : ℝ) + 1) * ‖c‖ ^ 2 : ℝ) : ℂ) by
      push_cast; rfl,
    Complex.ofReal_re]

private lemma memℓp_dirichlet_taylor (f : Complex.DiskDirichletSpace 2) :
    Memℓp (fun k : ℕ ↦ Complex.DiskDirichletSpace.taylorCoeffCLM 2 k f) 2 := by
  refine memℓp_gen ?_
  simp only [ENNReal.toReal_ofNat, Real.rpow_two]
  exact (hasSum_dirichlet_taylor_weighted_sq f).summable.of_nonneg_of_le
    (fun _ ↦ sq_nonneg _) fun k ↦
      le_mul_of_one_le_left (sq_nonneg _) (by linarith [Nat.cast_nonneg (α := ℝ) k])

private def dirichletToHardyFun (f : Complex.DiskDirichletSpace 2) : TauCeti.HardySpace :=
  TauCeti.hardyBasis.repr.symm ⟨fun k ↦ Complex.DiskDirichletSpace.taylorCoeffCLM 2 k f,
    memℓp_dirichlet_taylor f⟩

private lemma norm_dirichletToHardyFun_le (f : Complex.DiskDirichletSpace 2) :
    ‖dirichletToHardyFun f‖ ≤
      ‖(Complex.DiskDirichletSpace.bergmanIso 2).toContinuousLinearMap‖ * ‖f‖ := by
  have h1 := lp.hasSum_norm (by norm_num : 0 < (2 : ℝ≥0∞).toReal)
    (TauCeti.hardyBasis.repr (dirichletToHardyFun f))
  rw [LinearIsometryEquiv.norm_map] at h1
  simp only [ENNReal.toReal_ofNat, Real.rpow_two] at h1
  have h1' : HasSum (fun k : ℕ ↦ ‖Complex.DiskDirichletSpace.taylorCoeffCLM 2 k f‖ ^ 2)
      (‖dirichletToHardyFun f‖ ^ 2) :=
    h1.congr_fun fun k ↦ by
      simp [dirichletToHardyFun]
  have hsq : ‖dirichletToHardyFun f‖ ^ 2 ≤
      ‖Complex.DiskDirichletSpace.bergmanIso 2 f‖ ^ 2 :=
    hasSum_le (fun k ↦ le_mul_of_one_le_left (sq_nonneg _)
      (by linarith [Nat.cast_nonneg (α := ℝ) k])) h1' (hasSum_dirichlet_taylor_weighted_sq f)
  have hrt := Real.sqrt_le_sqrt hsq
  rw [Real.sqrt_sq (norm_nonneg _), Real.sqrt_sq (norm_nonneg _)] at hrt
  exact hrt.trans ((Complex.DiskDirichletSpace.bergmanIso 2).toContinuousLinearMap.le_opNorm f)

/-- Continuous linear embedding of `Complex.DiskDirichletSpace 2` into `TauCeti.HardySpace`
sending `f` to the boundary Hardy function with Fourier coefficients `taylorCoeffCLM 2 k f`. -/
def dirichletToHardy : Complex.DiskDirichletSpace 2 →L[ℂ] TauCeti.HardySpace :=
  LinearMap.mkContinuous
    { toFun := dirichletToHardyFun
      map_add' := fun f g ↦ TauCeti.hardyBasis.repr.injective <| lp.ext <| funext fun k ↦ by
        simp only [dirichletToHardyFun, LinearIsometryEquiv.apply_symm_apply, map_add]
        rfl
      map_smul' := fun c f ↦ TauCeti.hardyBasis.repr.injective <| lp.ext <| funext fun k ↦ by
        simp only [dirichletToHardyFun, LinearIsometryEquiv.apply_symm_apply, map_smul]
        rfl }
    ‖(Complex.DiskDirichletSpace.bergmanIso 2).toContinuousLinearMap‖
    norm_dirichletToHardyFun_le

@[simp, grind =]
theorem hardyBasis_repr_dirichletToHardy (f : Complex.DiskDirichletSpace 2) (k : ℕ) :
    TauCeti.hardyBasis.repr (dirichletToHardy f) k =
      Complex.DiskDirichletSpace.taylorCoeffCLM 2 k f := by
  change (TauCeti.hardyBasis.repr (dirichletToHardyFun f)) k = _
  simp [dirichletToHardyFun]

/-- On `Metric.ball (0 : ℂ) 1`, the interior disk function of `dirichletToHardy f` agrees with
`f`. -/
theorem diskFunction_dirichletToHardy (f : Complex.DiskDirichletSpace 2) {w : ℂ}
    (hw : w ∈ Metric.ball (0 : ℂ) 1) :
    (dirichletToHardy f).diskFunction w = f w := by
  refine ((dirichletToHardy f).hasSum_diskFunction (mem_ball_zero_iff.mp hw)).unique ?_
  refine (f.hasSum_taylorCoeffCLM_mul_pow hw).congr_fun fun k ↦ ?_
  rw [← TauCeti.hardyBasis_repr, hardyBasis_repr_dirichletToHardy]

private lemma taylorCoeffCLM_bergmanIso_two (k : ℕ) (f : Complex.DiskDirichletSpace 2) :
    Complex.DiskBergmanSpace.taylorCoeffCLM 2 k (Complex.DiskDirichletSpace.bergmanIso 2 f) =
      ((k : ℂ) + 1) * Complex.DiskDirichletSpace.taylorCoeffCLM 2 k f := by
  let L : Complex.DiskDirichletSpace 2 →L[ℂ] ℂ :=
    (Complex.DiskBergmanSpace.taylorCoeffCLM 2 k).comp
      (Complex.DiskDirichletSpace.bergmanIso 2).toContinuousLinearMap -
      ((k : ℂ) + 1) • Complex.DiskDirichletSpace.taylorCoeffCLM 2 k
  have hsub : Submodule.span ℂ (Set.range (Complex.DiskDirichletSpace.monomial 2)) ≤
      LinearMap.ker L.toLinearMap := by
    refine Submodule.span_le.mpr ?_
    rintro _ ⟨m, rfl⟩
    have hm_dir : Complex.DiskDirichletSpace.taylorCoeffCLM 2 k
        (Complex.DiskDirichletSpace.monomial 2 m) = if k = m then 1 else 0 := by
      have heq : (Complex.DiskDirichletSpace.monomial 2 m : ℂ → ℂ) =ᶠ[𝓝 0] (fun z : ℂ ↦ z ^ m) :=
        Filter.eventuallyEq_of_mem (isOpen_ball.mem_nhds (mem_ball_self zero_lt_one))
          fun _ hz ↦ Complex.DiskDirichletSpace.monomial_apply_of_mem 2 m hz
      rw [Complex.DiskDirichletSpace.taylorCoeffCLM_apply, heq.iteratedDeriv_eq k,
        iteratedDeriv_pow]
      by_cases hkm : k = m
      · subst hkm; simp only [↓reduceIte, Nat.descFactorial_self, Nat.sub_self, pow_zero, mul_one]
        exact inv_mul_cancel₀ (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k))
      · simp only [hkm, ↓reduceIte]
        rcases lt_or_gt_of_ne hkm with hlt | hgt
        · simp [zero_pow (by omega : m - k ≠ 0)]
        · rw [Nat.descFactorial_eq_zero_iff_lt.mpr hgt]; simp
    simp only [SetLike.mem_coe, LinearMap.mem_ker, ContinuousLinearMap.coe_coe, L,
      _root_.sub_apply, ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe,
      Complex.DiskDirichletSpace.bergmanIso_monomial, map_smul, smul_eq_mul, _root_.smul_apply,
      Complex.DiskBergmanSpace.taylorCoeffCLM_monomial, hm_dir]
    split_ifs with hkm
    · subst hkm; ring
    · simp
  have hmem : f ∈ LinearMap.ker L.toLinearMap :=
    (Submodule.span ℂ
      (Set.range (Complex.DiskDirichletSpace.monomial 2))).topologicalClosure_minimal
      hsub L.isClosed_ker <| by
        rw [← SetLike.mem_coe, Submodule.topologicalClosure_coe]
        exact (Complex.DiskDirichletSpace.dense_span_monomial (p := 2)).closure_eq ▸ mem_univ f
  exact sub_eq_zero.mp hmem

/-- `dirichletToHardy` intertwines `Complex.DiskDirichletSpace.backwardShift 2` with
`TauCeti.hardyBackwardShift`. -/
theorem dirichletToHardy_backwardShift (f : Complex.DiskDirichletSpace 2) :
    dirichletToHardy (Complex.DiskDirichletSpace.backwardShift 2 f) =
      TauCeti.hardyBackwardShift (dirichletToHardy f) := by
  refine TauCeti.hardyBasis.repr.injective (lp.ext (funext fun k ↦ ?_))
  rw [hardyBasis_repr_dirichletToHardy, TauCeti.hardyBasis_repr_hardyBackwardShift,
    hardyBasis_repr_dirichletToHardy]
  have h1 := taylorCoeffCLM_bergmanIso_two k (Complex.DiskDirichletSpace.backwardShift 2 f)
  rw [Complex.DiskDirichletSpace.bergmanIso_backwardShift,
    Complex.DiskDirichletSpace.derivOp_apply,
    Complex.DiskDirichletSpace.taylorCoeffCLM_derivBergman] at h1
  exact mul_left_cancel₀ (by exact_mod_cast Nat.succ_ne_zero k : ((k : ℂ) + 1) ≠ 0) h1.symm

/-- Linear equivalence `Complex.DiskDirichletSpace 2 ≃ₗ[ℂ] SymmetricBidiskSpace` sending `f` to
$q_f(z, w) = \sum_{j=0}^\infty z^j T_w^{* j} f(w)$. -/
def dirichletToRudin : Complex.DiskDirichletSpace 2 ≃ₗ[ℂ] SymmetricBidiskSpace :=
  (Complex.DiskDirichletSpace.bergmanIso 2).toLinearEquiv.trans bergmanToRudinEquiv.toLinearEquiv

/-- Definitional expansion of `dirichletToRudin`. -/
theorem dirichletToRudin_def :
    dirichletToRudin =
      (Complex.DiskDirichletSpace.bergmanIso 2).toLinearEquiv.trans
        bergmanToRudinEquiv.toLinearEquiv := by
  rfl

/-- Evaluating the `z = 0` slice of `dirichletToRudin f` recovers `dirichletToHardy f`. -/
@[simp]
theorem bidiskSliceZero_dirichletToRudin (f : Complex.DiskDirichletSpace 2) :
    bidiskSliceZero (dirichletToRudin f : PolydiskHardySpace (Fin 2)) = dirichletToHardy f := by
  refine TauCeti.hardyBasis.repr.injective (lp.ext (funext fun k ↦ ?_))
  rw [hardyBasis_repr_bidiskSliceZero, hardyBasis_repr_dirichletToHardy]
  have hpos : (0 : ℝ) < (k : ℝ) + 1 := by positivity
  have hne : (Real.sqrt ((k : ℝ) + 1) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr hpos).ne'
  apply mul_left_cancel₀ hne
  rw [← rudinBasis_repr]
  change (rudinBasis.repr (bergmanToRudinEquiv (Complex.DiskDirichletSpace.bergmanIso 2 f))) k = _
  rw [bergmanToRudinEquiv_def, LinearIsometryEquiv.trans_apply,
    LinearIsometryEquiv.apply_symm_apply, Complex.DiskBergmanSpace.orthonormalBasis_repr_apply,
    taylorCoeffCLM_bergmanIso_two]
  have hsq : (Real.sqrt ((k : ℝ) + 1) : ℂ) * (Real.sqrt ((k : ℝ) + 1) : ℂ) = ((k : ℂ) + 1) := by
    rw [← Complex.ofReal_mul, Real.mul_self_sqrt hpos.le]; push_cast; rfl
  rw [← mul_assoc, ← hsq, inv_mul_cancel_left₀ hne]

/-- Series representation of `dirichletToRudin f`:
$q_f = \sum_{j=0}^\infty T_z^j \iota_w(T_w^{* j} f)$. -/
theorem hasSum_dirichletToRudin (f : Complex.DiskDirichletSpace 2) :
    HasSum (fun j : ℕ ↦ (coordShift (Fin 2) 0 ^ j)
      (bidiskEmbedRight ((TauCeti.hardyBackwardShift ^ j) (dirichletToHardy f))))
      (dirichletToRudin f : PolydiskHardySpace (Fin 2)) := by
  simpa only [bidiskSliceZero_dirichletToRudin] using (dirichletToRudin f).hasSum_series_repr

/-- `dirichletToRudin` is an inner-product isometry from `Complex.DiskDirichletSpace 2` (equipped
with `radialDerivInner`) onto `SymmetricBidiskSpace`. -/
theorem inner_dirichletToRudin (f g : Complex.DiskDirichletSpace 2) :
    ⟪dirichletToRudin f, dirichletToRudin g⟫_ℂ =
      Complex.DiskDirichletSpace.radialDerivInner f g := by
  change ⟪bergmanToRudinEquiv (Complex.DiskDirichletSpace.bergmanIso 2 f),
    bergmanToRudinEquiv (Complex.DiskDirichletSpace.bergmanIso 2 g)⟫_ℂ = _
  rw [bergmanToRudinEquiv.inner_map_map, Complex.DiskDirichletSpace.radialDerivInner_def]

/-- Inverse slice formula: for every `q : SymmetricBidiskSpace`, the boundary Hardy image of
`dirichletToRudin.symm q` equals `bidiskSliceZero q`. -/
theorem dirichletToRudin_symm_sliceZero (q : SymmetricBidiskSpace) :
    dirichletToHardy (dirichletToRudin.symm q) =
      bidiskSliceZero (q : PolydiskHardySpace (Fin 2)) := by
  rw [← bidiskSliceZero_dirichletToRudin, dirichletToRudin.apply_symm_apply]

/-- `dirichletToRudin` intertwines `Complex.DiskDirichletSpace.backwardShift 2` with
`ContinuousLinearMap.adjoint bergmanCompression`. -/
theorem adjoint_bergmanCompression_dirichletToRudin (g : Complex.DiskDirichletSpace 2) :
    (ContinuousLinearMap.adjoint bergmanCompression) (dirichletToRudin g) =
      dirichletToRudin (Complex.DiskDirichletSpace.backwardShift 2 g) := by
  refine rudinBasis.repr.injective (lp.ext (funext fun k ↦ ?_))
  rw [rudinBasis_repr, rudinBasis_repr]
  congr 1
  rw [← hardyBasis_repr_bidiskSliceZero, ← hardyBasis_repr_bidiskSliceZero,
    bidiskSliceZero_dirichletToRudin, dirichletToHardy_backwardShift]
  have hcoe := coe_pow_adjoint_bergmanCompression_one 1 (dirichletToRudin g)
  rw [pow_one, pow_one] at hcoe
  rw [hcoe, bidiskSliceZero_apply, bidiskToLpHardy_adjoint_coordShift_one,
    ← bidiskSliceZero_apply, bidiskSliceZero_dirichletToRudin]

/-- Pairing `dirichletToRudin f` against $B^* (q_g)$ equals the Dirichlet radial-derivative inner
product $\langle f, T_w^* g \rangle_{\mathcal{D}}$. -/
theorem inner_dirichletToRudin_adjoint_bergmanCompression
    (f g : Complex.DiskDirichletSpace 2) :
    ⟪dirichletToRudin f,
      (ContinuousLinearMap.adjoint bergmanCompression) (dirichletToRudin g)⟫_ℂ =
      Complex.DiskDirichletSpace.radialDerivInner f
        (Complex.DiskDirichletSpace.backwardShift 2 g) := by
  rw [adjoint_bergmanCompression_dirichletToRudin, inner_dirichletToRudin]

end Papers.arxiv_2209_08981
