module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Carlos Cabrelli, Ursula Molter, Daniel
   Suárez, "Frames of iterations and vector-valued model spaces", arXiv:2203.01301,
   https://arxiv.org/abs/2203.01301. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Normed.Lp.MeasurableSpace
public import Papers.arxiv_2203_01301.Defs
public import TauCeti.Analysis.Fourier.LaurentOperator
public import TauCeti.MeasureTheory.Function.Lp.Norm

/-!
# Section 3 (Part 1): Bilateral Orbits, Doubly Invariant Subspaces, and Range Functions

This module formalizes the first part of Section 3 of *Frames of iterations and vector-valued
model spaces* by Carlos Cabrelli, Ursula Molter, and Daniel Suárez (`arXiv:2203.01301v3`):

1. **Theorem 3.1 (`genedoubly`)**: characterization of bilateral orbit frames
   $\{T^n f_j : n \in \mathbb{Z}, j \in J\}$ of an invertible operator $T$ on a Hilbert space via
   doubly invariant subspaces $K \subset L^2(\mathbb{T}, \ell^2(J))$ and $U|_K$.
2. **Range functions and Helson's projection representation**: self-adjoint idempotent matrices
   $\sigma \in (L^\infty)^{m \times m}$ define measurable range functions and doubly invariant
   subspaces $\mathfrak{M} = \mathrm{Ran}\, M_\sigma \subset (L^2)^m$ with
   $P_{\mathfrak{M}} = M_\sigma$ and dense subspace
   $M_\sigma (L^\infty)^m = (L^\infty)^m \cap \mathfrak{M}$; conversely every doubly invariant
   subspace $\mathfrak{M} \subset (L^2)^m$ has a unique $\sigma \in (L^\infty)^{m \times m}$ with
   $M_\sigma = P_{\mathfrak{M}}$.
3. **Subsection 3.1 (Parseval identities and Lemma 3.3)**: equations `(3.1)` and `(3.2)`
   (`bibess0`, `bibess2-frame`) and **Lemma 3.3 (`biDon`, `bisarasony`)** characterizing when
   $M_{\vec{g}^*}$ is bounded on $(L^\infty)^m \cap \mathfrak{M}$.
-/

public section

namespace Papers.arxiv_2203_01301

open MeasureTheory Complex TauCeti InnerProductSpace Filter Set Topology ContinuousLinearMap
open scoped ENNReal NNReal ComplexConjugate Matrix lp

/-! ### Integer powers of invertible operators and bilateral shift basis -/

private def cleToUnit {H : Type*} [NormedAddCommGroup H] [NormedSpace ℂ H]
    (T : H ≃L[ℂ] H) : (H →L[ℂ] H)ˣ where
  val := (T : H →L[ℂ] H)
  inv := (T.symm : H →L[ℂ] H)
  val_inv := by ext x; exact T.apply_symm_apply x
  inv_val := by ext x; exact T.symm_apply_apply x

private lemma clmZPow_eq_cleToUnit_zpow {H : Type*} [NormedAddCommGroup H] [NormedSpace ℂ H]
    (T : H ≃L[ℂ] H) (n : ℤ) :
    clmZPow T n = ((cleToUnit T ^ n : (H →L[ℂ] H)ˣ) : H →L[ℂ] H) := by
  cases n with
  | ofNat k =>
    rw [clmZPow_ofNat, Int.ofNat_eq_natCast, zpow_natCast, Units.val_pow_eq_pow_val]; rfl
  | negSucc k =>
    rw [clmZPow_negSucc, zpow_negSucc, ← inv_pow, Units.val_pow_eq_pow_val]; rfl

theorem clmZPow_add {H : Type*} [NormedAddCommGroup H] [NormedSpace ℂ H]
    (T : H ≃L[ℂ] H) (m n : ℤ) :
    clmZPow T (m + n) = (clmZPow T m).comp (clmZPow T n) := by
  rw [clmZPow_eq_cleToUnit_zpow, clmZPow_eq_cleToUnit_zpow, clmZPow_eq_cleToUnit_zpow,
    zpow_add, Units.val_mul]; rfl

@[simp]
theorem clmZPow_apply_add {H : Type*} [NormedAddCommGroup H] [NormedSpace ℂ H]
    (T : H ≃L[ℂ] H) (m n : ℤ) (x : H) :
    clmZPow T (m + n) x = clmZPow T m (clmZPow T n x) := by
  rw [clmZPow_add, ContinuousLinearMap.comp_apply]

private lemma fourierLp_zero_eq_one' :
    fourierLp (T := 1) ∞ (0 : ℤ) = (1 : CircleLInfty) := Lp.ext <| by
  filter_upwards [coeFn_fourierLp (T := 1) ∞ 0,
    Lp.coeFn_one (E := ℂ) (μ := AddCircle.haarAddCircle (T := 1))] with t h0 h1
  rw [h0, h1, fourier_zero, Pi.one_apply]

private lemma fourierLp_add_eq_mul' (m n : ℤ) :
    fourierLp (T := 1) ∞ (m + n) = fourierLp (T := 1) ∞ m * fourierLp (T := 1) ∞ n :=
  Lp.ext <| by
    filter_upwards [coeFn_fourierLp (T := 1) ∞ (m + n),
      Lp.coeFn_mul (fourierLp (T := 1) ∞ m) (fourierLp (T := 1) ∞ n),
      coeFn_fourierLp (T := 1) ∞ m, coeFn_fourierLp (T := 1) ∞ n] with t hmn hmul hm hn
    rw [hmn, hmul, Pi.mul_apply, hm, hn, fourier_add]

theorem clmZPow_scalarBilateralShift (n : ℤ) :
    clmZPow scalarBilateralShift n =
      MeasureTheory.Lp.multiplicationOperator (fourierLp (T := 1) ∞ n) := by
  induction n using Int.induction_on with
  | zero =>
    rw [clmZPow_zero, fourierLp_zero_eq_one', ← map_one (algebraMap ℂ CircleLInfty),
      MeasureTheory.Lp.multiplicationOperator_algebraMap, one_smul]
  | succ k ih =>
    rw [clmZPow_add, ih, clmZPow_one, coe_scalarBilateralShift,
      MeasureTheory.Lp.multiplicationOperator_comp_multiplicationOperator, ← fourierLp_add_eq_mul']
  | pred k ih =>
    have hsub : (- (k : ℤ) - 1) = (- (k : ℤ)) + (-1) := by ring
    rw [hsub, clmZPow_add, ih, clmZPow_neg_one, coe_scalarBilateralShift_symm,
      MeasureTheory.Lp.multiplicationOperator_comp_multiplicationOperator, ← fourierLp_add_eq_mul']

theorem clmZPow_scalarBilateralShift_fourierBasis (n m : ℤ) :
    clmZPow scalarBilateralShift n (fourierBasis (T := 1) m) =
      fourierBasis (T := 1) (n + m) := by
  rw [clmZPow_scalarBilateralShift, MeasureTheory.Lp.multiplicationOperator_apply,
    TauCeti.fourierLp_smul_fourierBasis]

@[simp]
theorem clmZPow_vecBilateralShift_apply {J : Type*} (n : ℤ) (g : VecL2Space J) (j : J) :
    clmZPow (vecBilateralShift J) n g j = clmZPow scalarBilateralShift n (g j) := by
  induction n using Int.induction_on generalizing g with
  | zero => simp
  | succ k ih =>
    rw [clmZPow_apply_add, ih, clmZPow_one, ContinuousLinearEquiv.coe_coe,
      vecBilateralShift_apply, clmZPow_apply_add, clmZPow_one, ContinuousLinearEquiv.coe_coe]
  | pred k ih =>
    have hsub : (-(k : ℤ) - 1) = (-(k : ℤ)) + (-1) := by ring
    rw [hsub, clmZPow_apply_add, ih, clmZPow_neg_one, ContinuousLinearEquiv.coe_coe,
      vecBilateralShift_symm_apply, clmZPow_apply_add, clmZPow_neg_one,
      ContinuousLinearEquiv.coe_coe]

@[simp]
theorem clmZPow_vecBilateralShift_single {J : Type*} [DecidableEq J]
    (n : ℤ) (j : J) (f : CircleL2) :
    clmZPow (vecBilateralShift J) n (lp.single 2 j f) =
      lp.single 2 j (clmZPow scalarBilateralShift n f) := by
  refine lp.ext (funext fun k ↦ ?_)
  rw [clmZPow_vecBilateralShift_apply]
  by_cases hkj : k = j
  · subst hkj; simp
  · simp [lp.single_apply, Pi.single_eq_of_ne hkj]

@[simp]
theorem bilateralOrbit_vecBilateralShift_stdBasis {J : Type*} [DecidableEq J] (p : ℤ × J) :
    bilateralOrbit (vecBilateralShift J) vecL2StdBasis p =
      lp.single 2 p.2 (fourierBasis (T := 1) p.1) := by
  rcases p with ⟨n, j⟩
  rw [bilateralOrbit_apply, vecL2StdBasis_def, clmZPow_vecBilateralShift_single,
    clmZPow_scalarBilateralShift_fourierBasis, add_zero]

/-- The bilateral orbit $\{U^n e_j : n \in \mathbb{Z}, j \in J\}$ of the standard basis of
$\ell^2(J)$ under the bilateral shift $U$ forms an orthonormal Hilbert basis of
$L^2(\mathbb{T}, \ell^2(J))$. -/
noncomputable def vecL2OrbitBasis (J : Type*) [DecidableEq J] :
    HilbertBasis (ℤ × J) ℂ (VecL2Space J) :=
  HilbertBasis.mkOfOrthogonalEqBot
    (v := bilateralOrbit (vecBilateralShift J) vecL2StdBasis)
    (by
      rw [orthonormal_iff_ite]
      rintro ⟨n, j⟩ ⟨m, k⟩
      rw [bilateralOrbit_vecBilateralShift_stdBasis, bilateralOrbit_vecBilateralShift_stdBasis,
        lp.inner_single_left]
      by_cases hjk : j = k
      · subst hjk
        rw [lp.single_apply_self, orthonormal_iff_ite.mp (fourierBasis (T := 1)).orthonormal]
        simp only [Prod.mk.injEq, and_true]
      · rw [lp.single_apply_ne 2 k _ hjk, inner_zero_right]; simp [hjk])
    (by
      rw [Submodule.eq_bot_iff]; intro x hx; rw [Submodule.mem_orthogonal] at hx
      refine lp.ext (funext fun j ↦ ?_); rw [lp.coeFn_zero, Pi.zero_apply]
      apply (fourierBasis (T := 1)).repr.injective; refine lp.ext (funext fun n ↦ ?_)
      rw [map_zero, lp.coeFn_zero, Pi.zero_apply, HilbertBasis.repr_apply_apply]
      have h0 := hx (bilateralOrbit (vecBilateralShift J) vecL2StdBasis (n, j))
        (Submodule.subset_span ⟨(n, j), rfl⟩)
      rwa [bilateralOrbit_vecBilateralShift_stdBasis, lp.inner_single_left] at h0)

@[simp]
theorem coe_vecL2OrbitBasis (J : Type*) [DecidableEq J] :
    ⇑(vecL2OrbitBasis J) = bilateralOrbit (vecBilateralShift J) vecL2StdBasis := by
  exact HilbertBasis.coe_mkOfOrthogonalEqBot _ _

/-! ### Theorem 3.1 (`genedoubly`): Characterization of Bilateral Orbit Frames -/

theorem adjoint_vecBilateralShift (J : Type*) :
    (vecBilateralShift J : VecL2Space J →L[ℂ] VecL2Space J).adjoint =
      ((vecBilateralShift J).symm : VecL2Space J →L[ℂ] VecL2Space J) := by
  rw [coe_vecBilateralShift, coe_vecBilateralShift_symm, lp.adjoint_ampliation,
    coe_scalarBilateralShift, coe_scalarBilateralShift_symm,
    MeasureTheory.Lp.adjoint_multiplicationOperator, TauCeti.star_fourierLp]

theorem inner_vecBilateralShift_left {J : Type*} (f g : VecL2Space J) :
    ⟪vecBilateralShift J f, g⟫_ℂ = ⟪f, (vecBilateralShift J).symm g⟫_ℂ := by
  calc ⟪(vecBilateralShift J : VecL2Space J →L[ℂ] VecL2Space J) f, g⟫_ℂ
      = ⟪f, (vecBilateralShift J : VecL2Space J →L[ℂ] VecL2Space J).adjoint g⟫_ℂ :=
        (ContinuousLinearMap.adjoint_inner_right _ f g).symm
    _ = ⟪f, (vecBilateralShift J).symm g⟫_ℂ := by rw [adjoint_vecBilateralShift]; rfl

theorem inner_vecBilateralShift_symm_left {J : Type*} (f g : VecL2Space J) :
    ⟪(vecBilateralShift J).symm f, g⟫_ℂ = ⟪f, vecBilateralShift J g⟫_ℂ := by
  have h := inner_vecBilateralShift_left ((vecBilateralShift J).symm f) (vecBilateralShift J g)
  rw [ContinuousLinearEquiv.apply_symm_apply, ContinuousLinearEquiv.symm_apply_apply] at h
  exact h.symm

theorem IsVecBilateralDoublyInvariant.isClosed {J : Type*}
    {K : Submodule ℂ (VecL2Space J)} (hK : IsVecBilateralDoublyInvariant K) :
    IsClosed (K : Set (VecL2Space J)) :=
  (isVecBilateralDoublyInvariant_iff.mp hK).1

theorem IsVecBilateralDoublyInvariant.mem_of_mem {J : Type*}
    {K : Submodule ℂ (VecL2Space J)} (hK : IsVecBilateralDoublyInvariant K)
    {x : VecL2Space J} (hx : x ∈ K) :
    vecBilateralShift J x ∈ K :=
  (isVecBilateralDoublyInvariant_iff.mp hK).2.1 x hx

theorem IsVecBilateralDoublyInvariant.mem_orthogonal_of_mem {J : Type*}
    {K : Submodule ℂ (VecL2Space J)} (hK : IsVecBilateralDoublyInvariant K)
    {x : VecL2Space J} (hx : x ∈ Kᗮ) :
    vecBilateralShift J x ∈ Kᗮ :=
  (isVecBilateralDoublyInvariant_iff.mp hK).2.2 x hx

theorem IsVecBilateralDoublyInvariant.symm_mem {J : Type*}
    {K : Submodule ℂ (VecL2Space J)} (hK : IsVecBilateralDoublyInvariant K)
    {x : VecL2Space J} (hx : x ∈ K) :
    (vecBilateralShift J).symm x ∈ K := by
  have : CompleteSpace K := hK.isClosed.completeSpace_coe
  rw [← K.orthogonal_orthogonal, Submodule.mem_orthogonal]; intro y hy
  rw [← inner_vecBilateralShift_left]
  exact Submodule.inner_left_of_mem_orthogonal hx (hK.mem_orthogonal_of_mem hy)

theorem IsVecBilateralDoublyInvariant.symm_mem_orthogonal {J : Type*}
    {K : Submodule ℂ (VecL2Space J)} (hK : IsVecBilateralDoublyInvariant K)
    {y : VecL2Space J} (hy : y ∈ Kᗮ) :
    (vecBilateralShift J).symm y ∈ Kᗮ := by
  rw [Submodule.mem_orthogonal]; intro x hx; rw [← inner_vecBilateralShift_left]
  exact Submodule.inner_right_of_mem_orthogonal (hK.mem_of_mem hx) hy

theorem IsVecBilateralDoublyInvariant.clmZPow_mem {J : Type*}
    {K : Submodule ℂ (VecL2Space J)} (hK : IsVecBilateralDoublyInvariant K)
    (n : ℤ) {x : VecL2Space J} (hx : x ∈ K) :
    clmZPow (vecBilateralShift J) n x ∈ K := by
  induction n using Int.induction_on with
  | zero => simpa using hx
  | succ k ih => rw [add_comm, clmZPow_apply_add, clmZPow_one]; exact hK.mem_of_mem ih
  | pred k ih =>
    rw [show (-(k : ℤ) - 1) = (-1) + (-(k : ℤ)) by ring, clmZPow_apply_add, clmZPow_neg_one]
    exact hK.symm_mem ih

theorem IsVecBilateralDoublyInvariant.clmZPow_mem_orthogonal {J : Type*}
    {K : Submodule ℂ (VecL2Space J)} (hK : IsVecBilateralDoublyInvariant K)
    (n : ℤ) {y : VecL2Space J} (hy : y ∈ Kᗮ) :
    clmZPow (vecBilateralShift J) n y ∈ Kᗮ := by
  induction n using Int.induction_on with
  | zero => simpa using hy
  | succ k ih => rw [add_comm, clmZPow_apply_add, clmZPow_one]; exact hK.mem_orthogonal_of_mem ih
  | pred k ih =>
    rw [show (-(k : ℤ) - 1) = (-1) + (-(k : ℤ)) by ring, clmZPow_apply_add, clmZPow_neg_one]
    exact hK.symm_mem_orthogonal ih

/-- The restriction $U|_K : K \simeqL[\mathbb{C}] K$ of the bilateral shift $U$ to a doubly
invariant subspace $K \subset L^2(\mathbb{T}, \ell^2(J))$. -/
noncomputable def restrictedVecBilateralShift {J : Type*}
    {K : Submodule ℂ (VecL2Space J)} (hK : IsVecBilateralDoublyInvariant K) :
    K ≃L[ℂ] K :=
  ContinuousLinearEquiv.equivOfInverse
    (((vecBilateralShift J : VecL2Space J →L[ℂ] VecL2Space J).comp K.subtypeL).codRestrict K
      (fun x ↦ hK.mem_of_mem x.2))
    ((((vecBilateralShift J).symm : VecL2Space J →L[ℂ] VecL2Space J).comp K.subtypeL).codRestrict K
      (fun x ↦ hK.symm_mem x.2))
    (fun x ↦ Subtype.ext ((vecBilateralShift J).symm_apply_apply x.1))
    (fun x ↦ Subtype.ext ((vecBilateralShift J).apply_symm_apply x.1))

@[simp]
theorem coe_restrictedVecBilateralShift_apply {J : Type*}
    {K : Submodule ℂ (VecL2Space J)} (hK : IsVecBilateralDoublyInvariant K) (x : K) :
    (restrictedVecBilateralShift hK x : VecL2Space J) =
      vecBilateralShift J (x : VecL2Space J) := by rfl

@[simp]
theorem coe_restrictedVecBilateralShift_symm_apply {J : Type*}
    {K : Submodule ℂ (VecL2Space J)} (hK : IsVecBilateralDoublyInvariant K) (x : K) :
    ((restrictedVecBilateralShift hK).symm x : VecL2Space J) =
      (vecBilateralShift J).symm (x : VecL2Space J) := by rfl

@[simp]
theorem coe_clmZPow_restrictedVecBilateralShift_apply {J : Type*}
    {K : Submodule ℂ (VecL2Space J)} (hK : IsVecBilateralDoublyInvariant K)
    (n : ℤ) (x : K) :
    (clmZPow (restrictedVecBilateralShift hK) n x : VecL2Space J) =
      clmZPow (vecBilateralShift J) n (x : VecL2Space J) := by
  induction n using Int.induction_on generalizing x with
  | zero => simp
  | succ k ih =>
    rw [clmZPow_apply_add, ih, clmZPow_one, ContinuousLinearEquiv.coe_coe,
      coe_restrictedVecBilateralShift_apply, clmZPow_apply_add, clmZPow_one,
      ContinuousLinearEquiv.coe_coe]
  | pred k ih =>
    rw [show (-(k : ℤ) - 1) = (-(k : ℤ)) + (-1) by ring, clmZPow_apply_add, ih, clmZPow_neg_one,
      ContinuousLinearEquiv.coe_coe, coe_restrictedVecBilateralShift_symm_apply, clmZPow_apply_add,
      clmZPow_neg_one, ContinuousLinearEquiv.coe_coe]

theorem starProjection_clmZPow_vecBilateralShift {J : Type*}
    {K : Submodule ℂ (VecL2Space J)} (hK : IsVecBilateralDoublyInvariant K)
    [K.HasOrthogonalProjection] (n : ℤ) (x : VecL2Space J) :
    K.starProjection (clmZPow (vecBilateralShift J) n x) =
      clmZPow (vecBilateralShift J) n (K.starProjection x) := by
  conv_lhs => rw [show x = K.starProjection x + (x - K.starProjection x) from
    (add_sub_cancel _ _).symm, map_add, map_add]
  rw [K.starProjection_eq_self_iff.mpr (hK.clmZPow_mem n (K.starProjection_apply_mem x)),
    K.starProjection_apply_eq_zero_iff.mpr
      (hK.clmZPow_mem_orthogonal n (K.sub_starProjection_mem_orthogonal x)), add_zero]

theorem clmZPow_restrictedVecBilateralShift_orthogonalProjectionOnto {J : Type*}
    {K : Submodule ℂ (VecL2Space J)} (hK : IsVecBilateralDoublyInvariant K)
    [K.HasOrthogonalProjection] (n : ℤ) (x : VecL2Space J) :
    clmZPow (restrictedVecBilateralShift hK) n (K.orthogonalProjectionOnto x) =
      K.orthogonalProjectionOnto (clmZPow (vecBilateralShift J) n x) := by
  apply Subtype.ext
  rw [coe_clmZPow_restrictedVecBilateralShift_apply, ← Submodule.starProjection_apply,
    ← Submodule.starProjection_apply, starProjection_clmZPow_vecBilateralShift hK]

theorem bilateralOrbit_restrictedVecBilateralShift_isParsevalFrame {J : Type*} [DecidableEq J]
    {K : Submodule ℂ (VecL2Space J)} (hK : IsVecBilateralDoublyInvariant K)
    [K.HasOrthogonalProjection] :
    IsParsevalFrame ℂ (bilateralOrbit (restrictedVecBilateralShift hK)
      (fun j : J ↦ K.orthogonalProjectionOnto (vecL2StdBasis j))) := by
  have hb := (vecL2OrbitBasis J).isParsevalFrame
  rw [isParsevalFrame_iff, isHilbertFrame_iff] at hb ⊢
  refine ⟨hb.1, hb.2.1, fun x ↦ ?_⟩
  have hinner : ∀ p : ℤ × J,
      ⟪bilateralOrbit (restrictedVecBilateralShift hK)
          (fun j : J ↦ K.orthogonalProjectionOnto (vecL2StdBasis j)) p, x⟫_ℂ =
        ⟪vecL2OrbitBasis J p, (x : VecL2Space J)⟫_ℂ := by
    rintro ⟨n, j⟩
    rw [coe_vecL2OrbitBasis, bilateralOrbit_apply, bilateralOrbit_apply,
      clmZPow_restrictedVecBilateralShift_orthogonalProjectionOnto hK]
    change ⟪K.starProjection (clmZPow (vecBilateralShift J) n (vecL2StdBasis j)),
      (x : VecL2Space J)⟫_ℂ = _
    rw [K.inner_starProjection_left_eq_right, K.starProjection_eq_self_iff.mpr x.2]
  simp_rw [hinner]; exact hb.2.2 (x : VecL2Space J)

private lemma exists_isHilbertFrame_map_cle_iff {ι K H : Type*}
    [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (V : K ≃L[ℂ] H) (v : ι → K) :
    (∃ A B : ℝ, IsHilbertFrame ℂ (fun i ↦ V (v i)) A B) ↔
      (∃ A B : ℝ, IsHilbertFrame ℂ v A B) := by
  rw [isHilbertFrame_iff_synthesis_surjective, isHilbertFrame_iff_synthesis_surjective]
  have hhasSum : ∀ (c : lp (fun _ : ι ↦ ℂ) 2) (y : K),
      HasSum (fun i ↦ c i • V (v i)) (V y) ↔ HasSum (fun i ↦ c i • v i) y := fun c y ↦
    ⟨fun h ↦ by
      simpa only [ContinuousLinearEquiv.coe_coe, map_smul, V.symm_apply_apply] using
        V.symm.toContinuousLinearMap.hasSum h,
     fun h ↦ by
      simpa only [ContinuousLinearEquiv.coe_coe, map_smul] using V.toContinuousLinearMap.hasSum h⟩
  exact and_congr
    ⟨fun h c ↦ let ⟨x, hx⟩ := h c; ⟨V.symm x, (hhasSum c (V.symm x)).mp (by simpa using hx)⟩,
     fun h c ↦ let ⟨y, hy⟩ := h c; ⟨V y, (hhasSum c y).mpr hy⟩⟩
    ⟨fun h y ↦ let ⟨c, hc⟩ := h (V y); ⟨c, (hhasSum c y).mp hc⟩,
     fun h x ↦ let ⟨c, hc⟩ := h (V.symm x); ⟨c, by simpa using (hhasSum c (V.symm x)).mpr hc⟩⟩

/-- **Theorem 3.1 (`genedoubly`)**: For an invertible operator $T : H \simeqL[\mathbb{C}] H$ on a
Hilbert space $H$ and $f : J \to H$, $\{T^n f_j : n \in \mathbb{Z}, j \in J\}$ is a frame for $H$
iff there exist a doubly invariant subspace $K \subset L^2(\mathbb{T}, \ell^2(J))$ and an
invertible operator $V : K \simeqL[\mathbb{C}] H$ such that $V^{-1} T V = U|_K$ and
$V(P_K e_j) = f_j$ for all $j \in J$. -/
theorem bilateralOrbit_isHilbertFrame_iff {H J : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] [DecidableEq J]
    (T : H ≃L[ℂ] H) (f : J → H) :
    (∃ A B : ℝ, IsHilbertFrame ℂ (bilateralOrbit T f) A B) ↔
      ∃ (K : Submodule ℂ (VecL2Space J)) (hK : IsVecBilateralDoublyInvariant K),
        have : CompleteSpace K := hK.isClosed.completeSpace_coe
        ∃ V : K ≃L[ℂ] H,
          V.symm.toContinuousLinearMap ∘L (T : H →L[ℂ] H) ∘L V.toContinuousLinearMap =
            (restrictedVecBilateralShift hK : K →L[ℂ] K) ∧
          ∀ j : J, V (K.orthogonalProjectionOnto (vecL2StdBasis j)) = f j := by
  refine ⟨fun ⟨A, B, hf⟩ ↦ ?_, fun ⟨K, hK, V, hTV, hfj⟩ ↦ ?_⟩
  · have hb := hf.isBesselFamily
    let reprCLM : VecL2Space J →L[ℂ] lp (fun _ : ℤ × J ↦ ℂ) 2 :=
      (vecL2OrbitBasis J).repr.toLinearIsometry.toContinuousLinearMap
    let W : VecL2Space J →L[ℂ] H := hb.synthesisCLM.comp reprCLM
    have hW_basis : ∀ (n : ℤ) (j : J), W (vecL2OrbitBasis J (n, j)) = clmZPow T n (f j) := by
      intro n j
      change hb.synthesisCLM ((vecL2OrbitBasis J).repr (vecL2OrbitBasis J (n, j))) = _
      rw [HilbertBasis.repr_self, hb.synthesisCLM_single, one_smul, bilateralOrbit_apply]
    have hdense := Submodule.dense_iff_topologicalClosure_eq_top.mpr (vecL2OrbitBasis J).dense_span
    have hW_shift : W.comp (vecBilateralShift J : VecL2Space J →L[ℂ] VecL2Space J) =
        (T : H →L[ℂ] H).comp W := by
      refine ContinuousLinearMap.ext_on hdense ?_
      rintro _ ⟨⟨n, j⟩, rfl⟩; simp only [ContinuousLinearMap.comp_apply]
      have h1 : vecBilateralShift J (vecL2OrbitBasis J (n, j)) =
          vecL2OrbitBasis J (n + 1, j) := by
        rw [coe_vecL2OrbitBasis, bilateralOrbit_apply, bilateralOrbit_apply,
          add_comm n 1, clmZPow_apply_add, clmZPow_one]; rfl
      rw [ContinuousLinearEquiv.coe_coe, h1, hW_basis, hW_basis,
        add_comm n 1, clmZPow_apply_add, clmZPow_one]
    have hW_symm : W.comp ((vecBilateralShift J).symm : VecL2Space J →L[ℂ] VecL2Space J) =
        (T.symm : H →L[ℂ] H).comp W := by
      refine ContinuousLinearMap.ext_on hdense ?_
      rintro _ ⟨⟨n, j⟩, rfl⟩; simp only [ContinuousLinearMap.comp_apply]
      have h1 : (vecBilateralShift J).symm (vecL2OrbitBasis J (n, j)) =
          vecL2OrbitBasis J ((-1) + n, j) := by
        rw [coe_vecL2OrbitBasis, bilateralOrbit_apply, bilateralOrbit_apply,
          clmZPow_apply_add, clmZPow_neg_one]; rfl
      rw [ContinuousLinearEquiv.coe_coe, h1, hW_basis, hW_basis,
        clmZPow_apply_add, clmZPow_neg_one]
    let N : Submodule ℂ (VecL2Space J) := LinearMap.ker W.toLinearMap
    have : CompleteSpace N := W.isClosed_ker.completeSpace_coe
    have hN_inv : ∀ x ∈ N, vecBilateralShift J x ∈ N := fun x hx ↦ by
      change W (vecBilateralShift J x) = 0
      have h := DFunLike.congr_fun hW_shift x
      simp only [ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe] at h
      rw [h, show W x = 0 from hx, map_zero]
    have hN_symm : ∀ x ∈ N, (vecBilateralShift J).symm x ∈ N := fun x hx ↦ by
      change W ((vecBilateralShift J).symm x) = 0
      have h := DFunLike.congr_fun hW_symm x
      simp only [ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe] at h
      rw [h, show W x = 0 from hx, map_zero]
    let K : Submodule ℂ (VecL2Space J) := Nᗮ
    have hK : IsVecBilateralDoublyInvariant K :=
      isVecBilateralDoublyInvariant_iff.mpr
        ⟨Submodule.isClosed_orthogonal N,
          fun x hx ↦ (N.mem_orthogonal _).mpr fun y hy ↦ by
            rw [← inner_vecBilateralShift_symm_left]
            exact Submodule.inner_right_of_mem_orthogonal (hN_symm y hy) hx,
          fun y hy ↦ by
            rw [show Kᗮ = Nᗮᗮ from rfl, Submodule.orthogonal_orthogonal] at hy ⊢
            exact hN_inv y hy⟩
    have : CompleteSpace K := hK.isClosed.completeSpace_coe
    let V_to : K →L[ℂ] H := W.comp K.subtypeL
    have hW_adj_mem : ∀ z : H, W.adjoint z ∈ K := fun z ↦
      (N.mem_orthogonal _).mpr fun n hn ↦ by
        rw [ContinuousLinearMap.adjoint_inner_right, show W n = 0 from hn, inner_zero_left]
    let V_inv : H →L[ℂ] K :=
      (W.adjoint.comp (hf.frameEquiv.symm : H →L[ℂ] H)).codRestrict K
        (fun y ↦ hW_adj_mem (hf.frameEquiv.symm y))
    have hW_W_adj : ∀ z : H, W (W.adjoint z) = hb.frameCLM z := fun z ↦
      ext_inner_right ℂ fun u ↦ by
        have hrepr_adj : reprCLM.adjoint =
            (vecL2OrbitBasis J).repr.symm.toLinearIsometry.toContinuousLinearMap := by
          ext1 x; apply ext_inner_right ℂ; intro y; rw [ContinuousLinearMap.adjoint_inner_left]
          change ⟪x, (vecL2OrbitBasis J).repr y⟫_ℂ = ⟪(vecL2OrbitBasis J).repr.symm x, y⟫_ℂ
          rw [← (vecL2OrbitBasis J).repr.inner_map_map ((vecL2OrbitBasis J).repr.symm x) y,
            LinearIsometryEquiv.apply_symm_apply]
        calc ⟪W (W.adjoint z), u⟫_ℂ
            = ⟪W.adjoint z, W.adjoint u⟫_ℂ :=
              (ContinuousLinearMap.adjoint_inner_right W _ u).symm
          _ = ⟪reprCLM.adjoint (hb.analysisCLM z), reprCLM.adjoint (hb.analysisCLM u)⟫_ℂ := by
            simp [W, ContinuousLinearMap.adjoint_comp]
          _ = ⟪hb.analysisCLM z, hb.analysisCLM u⟫_ℂ := by
            rw [hrepr_adj]; exact (vecL2OrbitBasis J).repr.symm.inner_map_map _ _
          _ = ⟪hb.frameCLM z, u⟫_ℂ := (hb.inner_frameCLM_left z u).symm
    have hright : ∀ y : H, V_to (V_inv y) = y := fun y ↦ by
      change W (W.adjoint (hf.frameEquiv.symm y)) = y
      rw [hW_W_adj, hf.frameCLM_frameEquiv_symm]
    have hV_to_inj : Function.Injective V_to := fun x y hxy ↦ by
      rw [← sub_eq_zero] at hxy ⊢; rw [← map_sub] at hxy
      exact Subtype.ext (inner_self_eq_zero.mp
        (Submodule.inner_right_of_mem_orthogonal hxy (x - y).2))
    let V : K ≃L[ℂ] H :=
      ContinuousLinearEquiv.equivOfInverse V_to V_inv (fun x ↦ hV_to_inj (hright (V_to x))) hright
    refine ⟨K, hK, V, ?_, ?_⟩
    · ext1 x; apply V.injective
      change V ((V.symm.toContinuousLinearMap ∘L (T : H →L[ℂ] H) ∘L V.toContinuousLinearMap) x) =
        V (restrictedVecBilateralShift hK x)
      simp only [ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe, V.apply_symm_apply]
      exact (DFunLike.congr_fun hW_shift x.1).symm
    · intro j; change W (K.starProjection (vecL2StdBasis j)) = f j
      have hdiff : vecL2StdBasis j - K.starProjection (vecL2StdBasis j) ∈ N := by
        have hmem := K.sub_starProjection_mem_orthogonal (vecL2StdBasis j)
        rwa [show Kᗮ = Nᗮᗮ from rfl, Submodule.orthogonal_orthogonal] at hmem
      have hWdiff : W (vecL2StdBasis j - K.starProjection (vecL2StdBasis j)) = 0 := hdiff
      rw [map_sub, sub_eq_zero] at hWdiff
      rw [← hWdiff, show vecL2StdBasis j = vecL2OrbitBasis J (0, j) by
        rw [coe_vecL2OrbitBasis, bilateralOrbit_apply, clmZPow_zero, ContinuousLinearMap.id_apply],
        hW_basis, clmZPow_zero, ContinuousLinearMap.id_apply]
  · have : CompleteSpace K := hK.isClosed.completeSpace_coe
    have hconj : ∀ (n : ℤ) (x : K),
        V (clmZPow (restrictedVecBilateralShift hK) n x) = clmZPow T n (V x) := by
      have h1 : ∀ x : K, V (restrictedVecBilateralShift hK x) = T (V x) := fun x ↦ by
        have h := DFunLike.congr_fun hTV x
        simp only [ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe] at h
        rw [← h, V.apply_symm_apply]
      have h2 : ∀ x : K, V ((restrictedVecBilateralShift hK).symm x) = T.symm (V x) := fun x ↦
        T.injective (by rw [T.apply_symm_apply, ← h1, ContinuousLinearEquiv.apply_symm_apply])
      intro n x
      induction n using Int.induction_on generalizing x with
      | zero => simp
      | succ k ih =>
        rw [clmZPow_apply_add, ih, clmZPow_one, ContinuousLinearEquiv.coe_coe, h1,
          clmZPow_apply_add, clmZPow_one, ContinuousLinearEquiv.coe_coe]
      | pred k ih =>
        rw [show (-(k : ℤ) - 1) = (-(k : ℤ)) + (-1) by ring, clmZPow_apply_add, ih,
          clmZPow_neg_one, ContinuousLinearEquiv.coe_coe, h2, clmZPow_apply_add, clmZPow_neg_one,
          ContinuousLinearEquiv.coe_coe]
    have horbit : bilateralOrbit T f = fun p : ℤ × J ↦
        V (bilateralOrbit (restrictedVecBilateralShift hK)
          (fun j : J ↦ K.orthogonalProjectionOnto (vecL2StdBasis j)) p) := by
      ext1 ⟨n, j⟩; rw [bilateralOrbit_apply, bilateralOrbit_apply, hconj, hfj]
    rw [horbit, exists_isHilbertFrame_map_cle_iff V]
    exact ⟨1, 1,
      isParsevalFrame_iff.mp (bilateralOrbit_restrictedVecBilateralShift_isParsevalFrame hK)⟩

/-! ### Range Functions & Helson's Projection Representation for Doubly Invariant Subspaces -/

/-- Canonical embedding $L^\infty(\mathbb{T}) \to L^2(\mathbb{T})$ sending $a \mapsto M_a(1)$. -/
noncomputable def scalarLInftyToL2 (a : CircleLInfty) : CircleL2 :=
  MeasureTheory.Lp.multiplicationOperator a (fourierBasis (T := 1) 0)

theorem scalarLInftyToL2_def (a : CircleLInfty) :
    scalarLInftyToL2 a = MeasureTheory.Lp.multiplicationOperator a (fourierBasis (T := 1) 0) := by
  rfl

theorem scalarLInftyToL2_ae (a : CircleLInfty) :
    (scalarLInftyToL2 a : UnitAddCircle → ℂ) =ᵐ[AddCircle.haarAddCircle (T := 1)]
      (a : UnitAddCircle → ℂ) := by
  unfold scalarLInftyToL2
  filter_upwards [MeasureTheory.Lp.multiplicationOperator_ae a (fourierBasis (T := 1) 0),
    coeFn_fourierLp (T := 1) 2 0] with t hmul h0
  rw [hmul, coe_fourierBasis, h0, fourier_zero, smul_eq_mul, mul_one]

@[simp]
theorem scalarLInftyToL2_zero : scalarLInftyToL2 0 = 0 := by simp [scalarLInftyToL2]

@[simp]
theorem scalarLInftyToL2_add (a b : CircleLInfty) :
    scalarLInftyToL2 (a + b) = scalarLInftyToL2 a + scalarLInftyToL2 b := by
  simp [scalarLInftyToL2, add_apply]

@[simp]
theorem scalarLInftyToL2_smul (c : ℂ) (a : CircleLInfty) :
    scalarLInftyToL2 (c • a) = c • scalarLInftyToL2 a := by simp [scalarLInftyToL2]

@[simp]
theorem multiplicationOperator_scalarLInftyToL2 (a b : CircleLInfty) :
    MeasureTheory.Lp.multiplicationOperator a (scalarLInftyToL2 b) =
      scalarLInftyToL2 (a * b) := by
  change (MeasureTheory.Lp.multiplicationOperator a ∘L
    MeasureTheory.Lp.multiplicationOperator b) (fourierBasis (T := 1) 0) = _
  rw [MeasureTheory.Lp.multiplicationOperator_comp_multiplicationOperator]; rfl

@[simp]
theorem star_scalarLInftyToL2 (a : CircleLInfty) :
    star (scalarLInftyToL2 a) = scalarLInftyToL2 (star a) := by
  apply Lp.ext
  filter_upwards [Lp.coeFn_star (scalarLInftyToL2 a), scalarLInftyToL2_ae a,
    scalarLInftyToL2_ae (star a), Lp.coeFn_star a] with t h1 h2 h3 h4
  rw [h1, Pi.star_apply, h2, h3, h4, Pi.star_apply]

/-- Canonical embedding $(L^\infty)^m \to (L^2)^m$. -/
noncomputable def finLInftyToL2 {m : ℕ} (f : Fin m → CircleLInfty) : FinL2Space m :=
  ∑ i : Fin m, lp.single 2 i (scalarLInftyToL2 (f i))

@[simp]
theorem finLInftyToL2_apply {m : ℕ} (f : Fin m → CircleLInfty) (i : Fin m) :
    finLInftyToL2 f i = scalarLInftyToL2 (f i) := by
  change (lp.evalCLM ℂ (fun _ : Fin m ↦ CircleL2) 2 i) (finLInftyToL2 f) = _
  simp only [finLInftyToL2, map_sum, lp.evalCLM_apply]
  rw [Finset.sum_eq_single i (fun j _ hj ↦ lp.single_apply_ne 2 j _ hj.symm)
    (fun hi ↦ absurd (Finset.mem_univ i) hi)]
  exact lp.single_apply_self 2 i _

@[simp]
theorem finLInftyToL2_zero {m : ℕ} : finLInftyToL2 (0 : Fin m → CircleLInfty) = 0 :=
  lp.ext (funext fun i ↦ by
    rw [finLInftyToL2_apply, Pi.zero_apply, scalarLInftyToL2_zero, lp.coeFn_zero, Pi.zero_apply])

@[simp]
theorem finLInftyToL2_add {m : ℕ} (f g : Fin m → CircleLInfty) :
    finLInftyToL2 (f + g) = finLInftyToL2 f + finLInftyToL2 g :=
  lp.ext (funext fun i ↦ by
    change finLInftyToL2 (f + g) i = (finLInftyToL2 f + finLInftyToL2 g) i
    rw [finLInftyToL2_apply, Pi.add_apply, scalarLInftyToL2_add,
      lp.coeFn_add, Pi.add_apply, finLInftyToL2_apply, finLInftyToL2_apply])

@[simp]
theorem finLInftyToL2_smul {m : ℕ} (c : ℂ) (f : Fin m → CircleLInfty) :
    finLInftyToL2 (c • f) = c • finLInftyToL2 f :=
  lp.ext (funext fun i ↦ by
    change finLInftyToL2 (c • f) i = (c • finLInftyToL2 f) i
    rw [finLInftyToL2_apply, Pi.smul_apply, scalarLInftyToL2_smul,
      lp.coeFn_smul, Pi.smul_apply, finLInftyToL2_apply])

@[simp]
theorem matrixMulOp_finLInftyToL2 {m k : ℕ} (G : LInftyMatrix m k)
    (f : Fin k → CircleLInfty) :
    matrixMulOp G (finLInftyToL2 f) = finLInftyToL2 (G *ᵥ f) := by
  refine lp.ext (funext fun i ↦ ?_)
  rw [matrixMulOp_apply, finLInftyToL2_apply]
  simp only [Matrix.mulVec, dotProduct, finLInftyToL2_apply,
    multiplicationOperator_scalarLInftyToL2]
  unfold scalarLInftyToL2
  induction (Finset.univ : Finset (Fin k)) using Finset.induction_on with
  | empty => simp
  | @insert j s hj ih =>
    rw [Finset.sum_insert hj, Finset.sum_insert hj,
      MeasureTheory.Lp.multiplicationOperator_add, add_apply, ih]

@[simp]
theorem matrixMulOp_zero {m k : ℕ} : matrixMulOp (0 : LInftyMatrix m k) = 0 := by
  ext1 h; refine lp.ext (funext fun i ↦ ?_)
  change matrixMulOp 0 h i = (0 : FinL2Space m) i
  simp [matrixMulOp_apply]

@[simp]
theorem matrixMulOp_one {m : ℕ} :
    matrixMulOp (1 : LInftyMatrix m m) = ContinuousLinearMap.id ℂ (FinL2Space m) := by
  ext1 h; refine lp.ext (funext fun i ↦ ?_)
  rw [matrixMulOp_apply, ContinuousLinearMap.id_apply, Finset.sum_eq_single i]
  · rw [Matrix.one_apply_eq, ← map_one (algebraMap ℂ CircleLInfty),
      MeasureTheory.Lp.multiplicationOperator_algebraMap, one_smul, ContinuousLinearMap.id_apply]
  · intro j _ hji
    rw [Matrix.one_apply_ne (Ne.symm hji), MeasureTheory.Lp.multiplicationOperator_zero,
      zero_apply]
  · intro hi; exact absurd (Finset.mem_univ i) hi

@[simp]
theorem matrixMulOp_add {m k : ℕ} (A B : LInftyMatrix m k) :
    matrixMulOp (A + B) = matrixMulOp A + matrixMulOp B := by
  ext1 h; refine lp.ext (funext fun i ↦ ?_)
  change matrixMulOp (A + B) h i = (matrixMulOp A h + matrixMulOp B h) i
  rw [lp.coeFn_add, Pi.add_apply]
  simp [matrixMulOp_apply, Finset.sum_add_distrib]

@[simp]
theorem matrixMulOp_sub {m k : ℕ} (A B : LInftyMatrix m k) :
    matrixMulOp (A - B) = matrixMulOp A - matrixMulOp B := by
  ext1 h; refine lp.ext (funext fun i ↦ ?_)
  change matrixMulOp (A - B) h i = (matrixMulOp A h - matrixMulOp B h) i
  rw [lp.coeFn_sub, Pi.sub_apply, matrixMulOp_apply, matrixMulOp_apply,
    matrixMulOp_apply, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [Matrix.sub_apply,
    show A i j - B i j = A i j + (-1 : ℂ) • B i j by rw [neg_one_smul, sub_eq_add_neg],
    MeasureTheory.Lp.multiplicationOperator_add, MeasureTheory.Lp.multiplicationOperator_smul,
    add_apply, smul_apply, neg_one_smul, ← sub_eq_add_neg]

@[simp]
theorem matrixMulOp_comp {m k l : ℕ} (A : LInftyMatrix m k) (B : LInftyMatrix k l) :
    (matrixMulOp A).comp (matrixMulOp B) = matrixMulOp (A * B) := by
  ext1 h; refine lp.ext (funext fun i ↦ ?_)
  rw [ContinuousLinearMap.comp_apply, matrixMulOp_apply, matrixMulOp_apply]
  simp only [matrixMulOp_apply, Matrix.mul_apply, map_sum]; rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  have hsum : MeasureTheory.Lp.multiplicationOperator (∑ j : Fin k, A i j * B j r) (h r) =
      ∑ j : Fin k, MeasureTheory.Lp.multiplicationOperator (A i j * B j r) (h r) := by
    induction (Finset.univ : Finset (Fin k)) using Finset.induction_on with
    | empty => simp
    | @insert j s hj ih =>
      rw [Finset.sum_insert hj, Finset.sum_insert hj,
        MeasureTheory.Lp.multiplicationOperator_add, add_apply, ih]
  rw [hsum]
  exact Finset.sum_congr rfl fun j _ ↦ by
    rw [← MeasureTheory.Lp.multiplicationOperator_comp_multiplicationOperator,
      ContinuousLinearMap.comp_apply]

@[simp]
theorem adjoint_matrixMulOp {m k : ℕ} (G : LInftyMatrix m k) :
    (matrixMulOp G).adjoint = matrixMulOp (Gᴴ) := by
  apply ContinuousLinearMap.ext; intro x; apply ext_inner_right ℂ; intro y
  rw [ContinuousLinearMap.adjoint_inner_left, lp.inner_eq_tsum, lp.inner_eq_tsum,
    tsum_fintype, tsum_fintype]
  simp only [matrixMulOp_apply, Matrix.conjTranspose_apply, inner_sum, sum_inner]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun i _ ↦ ?_
  rw [← MeasureTheory.Lp.adjoint_multiplicationOperator (G i j),
    ContinuousLinearMap.adjoint_inner_left]

theorem matrixMulOpStar_eq_matrixMulOp_conjTranspose {m k : ℕ} (G : LInftyMatrix m k) :
    matrixMulOpStar G = matrixMulOp (Gᴴ) := by rw [matrixMulOpStar_def, adjoint_matrixMulOp]

theorem matrixMulOp_injective {m k : ℕ} :
    Function.Injective (matrixMulOp (m := m) (k := k)) := by
  intro A B hAB; refine Matrix.ext fun i j ↦ ?_
  have hop : MeasureTheory.Lp.multiplicationOperator (A i j - B i j) =
      (0 : CircleL2 →L[ℂ] CircleL2) := by
    ext1 f
    have h1 : (matrixMulOp A (lp.single 2 j f)) i = (matrixMulOp B (lp.single 2 j f)) i := by
      rw [hAB]
    simp only [matrixMulOp_apply] at h1
    rw [Finset.sum_eq_single j (fun r _ hr ↦ by rw [lp.single_apply_ne 2 j _ hr, map_zero])
        (fun hj ↦ absurd (Finset.mem_univ j) hj),
      Finset.sum_eq_single j (fun r _ hr ↦ by rw [lp.single_apply_ne 2 j _ hr, map_zero])
        (fun hj ↦ absurd (Finset.mem_univ j) hj), lp.single_apply_self] at h1
    rw [show A i j - B i j = A i j + (-1 : ℂ) • B i j by rw [neg_one_smul, sub_eq_add_neg],
      MeasureTheory.Lp.multiplicationOperator_add, MeasureTheory.Lp.multiplicationOperator_smul,
      add_apply, smul_apply, neg_one_smul, h1, add_neg_cancel, zero_apply]
  have hnorm : ‖A i j - B i j‖ = 0 := by
    rw [← MeasureTheory.Lp.norm_multiplicationOperator (E := ℂ) (A i j - B i j), hop, norm_zero]
  exact sub_eq_zero.mp (norm_eq_zero.mp hnorm)

theorem matrixMulOp_comp_finBilateralShift {m k : ℕ} (G : LInftyMatrix m k) :
    (matrixMulOp G).comp (finBilateralShift k : FinL2Space k →L[ℂ] FinL2Space k) =
      (finBilateralShift m : FinL2Space m →L[ℂ] FinL2Space m).comp (matrixMulOp G) := by
  ext1 h; refine lp.ext (funext fun i ↦ ?_)
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe,
    vecBilateralShift_apply, matrixMulOp_apply, map_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  change MeasureTheory.Lp.multiplicationOperator (G i j)
      ((scalarBilateralShift : CircleL2 →L[ℂ] CircleL2) (h j)) =
    (scalarBilateralShift : CircleL2 →L[ℂ] CircleL2)
      (MeasureTheory.Lp.multiplicationOperator (G i j) (h j))
  rw [coe_scalarBilateralShift]
  exact DFunLike.congr_fun
    (MeasureTheory.Lp.commute_multiplicationOperator (G i j) (fourierLp (T := 1) ∞ 1)).eq (h j)

/-- A bounded operator $W : (L^2)^k \toL[\mathbb{C}] (L^2)^m$ intertwines the bilateral shifts
$U_k$ and $U_m$ iff $W = M_G$ for a unique $G \in (L^\infty)^{m \times k}$. -/
theorem existsUnique_lInftyMatrix_mulOp_eq_of_commute {m k : ℕ}
    (W : FinL2Space k →L[ℂ] FinL2Space m) :
    W.comp (finBilateralShift k : FinL2Space k →L[ℂ] FinL2Space k) =
        (finBilateralShift m : FinL2Space m →L[ℂ] FinL2Space m).comp W ↔
      ∃! G : LInftyMatrix m k, W = matrixMulOp G := by
  refine ⟨fun hcomm ↦ ?_, fun ⟨G, hG, _⟩ ↦ hG ▸ matrixMulOp_comp_finBilateralShift G⟩
  have hentry : ∀ (i : Fin m) (j : Fin k), ∃ a : CircleLInfty,
      (lp.evalCLM ℂ (fun _ : Fin m ↦ CircleL2) 2 i).comp
        (W.comp (lp.singleContinuousLinearMap ℂ (fun _ : Fin k ↦ CircleL2) 2 j)) =
        MeasureTheory.Lp.multiplicationOperator a := by
    intro i j
    rw [← TauCeti.commute_multiplicationOperator_fourierLp_one_iff, commute_iff_eq]; ext1 f
    have h2 := congrArg (fun u : FinL2Space m ↦ u i) (DFunLike.congr_fun hcomm (lp.single 2 j f))
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe,
      vecBilateralShift_apply] at h2
    have hsingle : finBilateralShift k (lp.single 2 j f) =
        lp.single 2 j (scalarBilateralShift f) := by
      simpa only [clmZPow_one, ContinuousLinearEquiv.coe_coe] using
        clmZPow_vecBilateralShift_single (J := Fin k) 1 j f
    rw [hsingle] at h2
    simp only [mul_apply_eq_comp, ContinuousLinearMap.comp_apply,
      lp.evalCLM_apply, lp.singleContinuousLinearMap_apply, ← coe_scalarBilateralShift,
      ContinuousLinearEquiv.coe_coe]
    exact h2
  choose G hG using hentry
  have hW_eq : W = matrixMulOp (Matrix.of G) := by
    ext1 h; refine lp.ext (funext fun i ↦ ?_); rw [matrixMulOp_apply]
    have hsum_h : h = ∑ j : Fin k,
        lp.singleContinuousLinearMap ℂ (fun _ : Fin k ↦ CircleL2) 2 j (h j) := by
      refine lp.ext (funext fun r ↦ ?_)
      change h r = (lp.evalCLM ℂ (fun _ : Fin k ↦ CircleL2) 2 r) _
      simp only [map_sum, lp.evalCLM_apply, lp.singleContinuousLinearMap_apply]
      rw [Finset.sum_eq_single r (fun j _ hj ↦ lp.single_apply_ne 2 j _ hj.symm)
        (fun hr ↦ absurd (Finset.mem_univ r) hr)]
      exact (lp.single_apply_self (E := fun _ : Fin k ↦ CircleL2) 2 r (h r)).symm
    conv_lhs => rw [hsum_h]
    change (lp.evalCLM ℂ (fun _ : Fin m ↦ CircleL2) 2 i) (W _) = _
    simp only [map_sum]
    exact Finset.sum_congr rfl fun j _ ↦ by
      simpa only [ContinuousLinearMap.comp_apply, Matrix.of_apply] using
        DFunLike.congr_fun (hG i j) (h j)
  exact ⟨Matrix.of G, hW_eq, fun G' hG' ↦ matrixMulOp_injective (hG'.symm.trans hW_eq)⟩

/-- Sanitized pointwise projection matrix on $\mathbb{T}$ associated to
$\sigma \in (L^\infty)^{m \times m}$. -/
noncomputable def evalLInftyProjSanitized {m : ℕ} (σ : LInftyMatrix m m)
    (t : UnitAddCircle) : Matrix (Fin m) (Fin m) ℂ := by
  classical
  exact if evalLInftyMatrixCircle σ t * evalLInftyMatrixCircle σ t = evalLInftyMatrixCircle σ t ∧
    (evalLInftyMatrixCircle σ t)ᴴ = evalLInftyMatrixCircle σ t then
    evalLInftyMatrixCircle σ t else 0

theorem evalLInftyProjSanitized_of_proj {m : ℕ} (σ : LInftyMatrix m m) (t : UnitAddCircle)
    (h : evalLInftyMatrixCircle σ t * evalLInftyMatrixCircle σ t = evalLInftyMatrixCircle σ t ∧
      (evalLInftyMatrixCircle σ t)ᴴ = evalLInftyMatrixCircle σ t) :
    evalLInftyProjSanitized σ t = evalLInftyMatrixCircle σ t := by
  classical
  dsimp [evalLInftyProjSanitized]; simp only [h, and_self, ↓reduceIte]

theorem evalLInftyProjSanitized_isProj {m : ℕ} (σ : LInftyMatrix m m) (t : UnitAddCircle) :
    evalLInftyProjSanitized σ t * evalLInftyProjSanitized σ t = evalLInftyProjSanitized σ t ∧
      (evalLInftyProjSanitized σ t)ᴴ = evalLInftyProjSanitized σ t := by
  classical
  dsimp [evalLInftyProjSanitized]; split_ifs with h
  · exact h
  · exact ⟨mul_zero 0, Matrix.conjTranspose_zero⟩

theorem measurable_evalLInftyProjSanitized {m : ℕ} (σ : LInftyMatrix m m)
    (i j : Fin m) :
    Measurable fun t : UnitAddCircle ↦ evalLInftyProjSanitized σ t i j := by
  classical
  have hmeas_entry : ∀ a b : Fin m,
      Measurable fun t : UnitAddCircle ↦ evalLInftyMatrixCircle σ t a b := by
    intro a b
    simp only [evalLInftyMatrixCircle_apply]
    exact (Lp.stronglyMeasurable (σ a b)).measurable
  have hset : MeasurableSet {t : UnitAddCircle |
      evalLInftyMatrixCircle σ t * evalLInftyMatrixCircle σ t = evalLInftyMatrixCircle σ t ∧
      (evalLInftyMatrixCircle σ t)ᴴ = evalLInftyMatrixCircle σ t} := by
    have heq_set : {t : UnitAddCircle |
        evalLInftyMatrixCircle σ t * evalLInftyMatrixCircle σ t = evalLInftyMatrixCircle σ t ∧
        (evalLInftyMatrixCircle σ t)ᴴ = evalLInftyMatrixCircle σ t} =
      (⋂ a : Fin m, ⋂ b : Fin m,
        {t : UnitAddCircle |
          (∑ r : Fin m, evalLInftyMatrixCircle σ t a r * evalLInftyMatrixCircle σ t r b) =
            evalLInftyMatrixCircle σ t a b}) ∩
      (⋂ a : Fin m, ⋂ b : Fin m,
        {t : UnitAddCircle |
          star (evalLInftyMatrixCircle σ t b a) = evalLInftyMatrixCircle σ t a b}) := by
      ext t
      simp only [Set.mem_ofPred, Set.mem_inter_iff, Set.mem_iInter, ← Matrix.ext_iff,
        Matrix.mul_apply, Matrix.conjTranspose_apply]
    rw [heq_set]
    refine (MeasurableSet.iInter fun a ↦ MeasurableSet.iInter fun b ↦
      measurableSet_eq_fun (Finset.measurable_sum Finset.univ fun r _ ↦
        (hmeas_entry a r).mul (hmeas_entry r b)) (hmeas_entry a b)).inter
      (MeasurableSet.iInter fun a ↦ MeasurableSet.iInter fun b ↦
        measurableSet_eq_fun (continuous_star.measurable.comp (hmeas_entry b a))
          (hmeas_entry a b))
  have hite : (fun t : UnitAddCircle ↦ evalLInftyProjSanitized σ t i j) =
      fun t ↦ if t ∈ {t : UnitAddCircle |
        evalLInftyMatrixCircle σ t * evalLInftyMatrixCircle σ t = evalLInftyMatrixCircle σ t ∧
        (evalLInftyMatrixCircle σ t)ᴴ = evalLInftyMatrixCircle σ t} then
        evalLInftyMatrixCircle σ t i j else 0 := by
    ext t; dsimp [evalLInftyProjSanitized]; split_ifs <;> rfl
  rw [hite]; exact Measurable.ite hset (hmeas_entry i j) measurable_const

/-- The measurable range function $\mathcal{J}_\sigma(t) \subset \mathbb{C}^m$ induced by
$\sigma \in (L^\infty)^{m \times m}$. -/
noncomputable def rangeFunctionOfLInftyProj {m : ℕ} (σ : LInftyMatrix m m)
    (t : UnitAddCircle) : Submodule ℂ (EuclideanSpace ℂ (Fin m)) :=
  LinearMap.range (Matrix.toEuclideanLin (evalLInftyProjSanitized σ t))

theorem isMeasurableRangeFunction_rangeFunctionOfLInftyProj {m : ℕ}
    (σ : LInftyMatrix m m) :
    IsMeasurableRangeFunction (rangeFunctionOfLInftyProj σ) := by
  classical
  rw [isMeasurableRangeFunction_def]
  refine ⟨fun _ ↦ Submodule.isClosed_of_finiteDimensional _, fun a b ↦ ?_⟩
  have hproj : ∀ t : UnitAddCircle,
      (rangeFunctionOfLInftyProj σ t).topologicalClosure.starProjection a =
        Matrix.toEuclideanLin (evalLInftyProjSanitized σ t) a := by
    intro t; set P := evalLInftyProjSanitized σ t
    have hP : P * P = P ∧ Pᴴ = P := by
      dsimp [P, evalLInftyProjSanitized]; split_ifs with h
      · exact h
      · exact ⟨mul_zero 0, Matrix.conjTranspose_zero⟩
    have hclosed : (rangeFunctionOfLInftyProj σ t).topologicalClosure =
        rangeFunctionOfLInftyProj σ t :=
      (Submodule.isClosed_of_finiteDimensional _).submodule_topologicalClosure_eq
    have hmem : Matrix.toEuclideanLin P a ∈ (rangeFunctionOfLInftyProj σ t).topologicalClosure := by
      rw [hclosed]; exact ⟨a, rfl⟩
    have horth : a - Matrix.toEuclideanLin P a ∈
        (rangeFunctionOfLInftyProj σ t).topologicalClosureᗮ := by
      rw [hclosed, Submodule.mem_orthogonal]; rintro _ ⟨c, rfl⟩
      change ⟪WithLp.toLp 2 (P *ᵥ c.ofLp), a - WithLp.toLp 2 (P *ᵥ a.ofLp)⟫_ℂ = 0
      have h1 : ⟪WithLp.toLp 2 (P *ᵥ c.ofLp), a - WithLp.toLp 2 (P *ᵥ a.ofLp)⟫_ℂ =
          ⟪c, WithLp.toLp 2 (Pᴴ *ᵥ (a.ofLp - P *ᵥ a.ofLp))⟫_ℂ := by
        simp only [PiLp.inner_apply, RCLike.inner_apply, WithLp.ofLp_sub, Pi.sub_apply,
          Matrix.mulVec, dotProduct, Matrix.conjTranspose_apply, RCLike.star_def,
          map_sum, map_mul, Finset.sum_mul, Finset.mul_sum]
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
      rw [h1, Matrix.mulVec_sub, hP.2, Matrix.mulVec_mulVec, hP.1, sub_self,
        WithLp.toLp_zero, inner_zero_right]
    conv_lhs => rw [show a = Matrix.toEuclideanLin P a + (a - Matrix.toEuclideanLin P a) from
      (add_sub_cancel _ _).symm, map_add]
    rw [Submodule.starProjection_eq_self_iff.mpr hmem,
      ((rangeFunctionOfLInftyProj σ t).topologicalClosure).starProjection_apply_eq_zero_iff.mpr
        horth, add_zero]
  simp_rw [hproj]
  have hinner_eq : (fun t : UnitAddCircle ↦
      ⟪Matrix.toEuclideanLin (evalLInftyProjSanitized σ t) a, b⟫_ℂ) =
      fun t ↦ ∑ i : Fin m, star (∑ j : Fin m, evalLInftyProjSanitized σ t i j * a.ofLp j) *
        b.ofLp i := by
    ext t
    simp [PiLp.inner_apply, RCLike.inner_apply, Matrix.toEuclideanLin, Matrix.toLin'_apply,
      Matrix.mulVec, dotProduct, mul_comm]
  rw [hinner_eq]
  exact Finset.measurable_sum Finset.univ fun i _ ↦
    ((continuous_star.measurable.comp (Finset.measurable_sum Finset.univ fun j _ ↦
      (measurable_evalLInftyProjSanitized σ i j).mul measurable_const))).mul measurable_const

/-- If $\sigma \in (L^\infty)^{m \times m}$ is self-adjoint and idempotent ($\sigma^2 = \sigma$ and
$\sigma^* = \sigma$), then $\mathfrak{M} := \mathrm{Ran}\, M_\sigma$ is a closed doubly invariant
subspace of $(L^2)^m$ with orthogonal projection $P_{\mathfrak{M}} = M_\sigma$, and
$M_\sigma (L^\infty)^m = (L^\infty)^m \cap \mathfrak{M}$ is dense in $\mathfrak{M}$. -/
theorem isFinDoublyInvariant_range_matrixMulOp {m : ℕ} (σ : LInftyMatrix m m)
    (hidem : σ * σ = σ) (hsa : σᴴ = σ) :
    let M : Submodule ℂ (FinL2Space m) := LinearMap.range (matrixMulOp σ).toLinearMap
    IsFinDoublyInvariant M ∧
      (∀ x : FinL2Space m, x ∈ M ↔ matrixMulOp σ x = x) ∧
      (matrixMulOp σ '' Set.range finLInftyToL2 =
        Set.range finLInftyToL2 ∩ (M : Set (FinL2Space m))) ∧
      closure (Set.range finLInftyToL2 ∩ (M : Set (FinL2Space m))) =
        (M : Set (FinL2Space m)) := by
  intro M
  have hcomp : (matrixMulOp σ).comp (matrixMulOp σ) = matrixMulOp σ := by
    rw [matrixMulOp_comp, hidem]
  have hadj : (matrixMulOp σ).adjoint = matrixMulOp σ := by rw [adjoint_matrixMulOp, hsa]
  have hmem_iff : ∀ x : FinL2Space m, x ∈ M ↔ matrixMulOp σ x = x := fun x ↦
    ⟨by rintro ⟨y, rfl⟩; exact DFunLike.congr_fun hcomp y, fun hx ↦ ⟨x, hx⟩⟩
  have hker : M = LinearMap.ker
      (ContinuousLinearMap.id ℂ (FinL2Space m) - matrixMulOp σ).toLinearMap := by
    ext x; rw [hmem_iff, LinearMap.mem_ker]
    change matrixMulOp σ x = x ↔ x - matrixMulOp σ x = 0; rw [sub_eq_zero, eq_comm]
  have hclosed : IsClosed (M : Set (FinL2Space m)) :=
    hker ▸ (ContinuousLinearMap.id ℂ (FinL2Space m) - matrixMulOp σ).isClosed_ker
  have hinv : ∀ x ∈ M, finBilateralShift m x ∈ M := fun x hx ↦ by
    rw [hmem_iff] at hx ⊢
    have h := DFunLike.congr_fun (matrixMulOp_comp_finBilateralShift σ) x
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe] at h; rw [h, hx]
  have horth_iff : ∀ y : FinL2Space m, y ∈ Mᗮ ↔ matrixMulOp σ y = 0 := fun y ↦ by
    rw [Submodule.mem_orthogonal]
    refine ⟨fun hy ↦ ?_, fun hy x ⟨z, hz⟩ ↦ ?_⟩
    · have h0 := hy (matrixMulOp σ y) ⟨y, rfl⟩
      have h1 : ⟪matrixMulOp σ y, matrixMulOp σ y⟫_ℂ = ⟪matrixMulOp σ y, y⟫_ℂ := by
        rw [← ContinuousLinearMap.adjoint_inner_left, hadj, ← ContinuousLinearMap.comp_apply, hcomp]
      exact inner_self_eq_zero.mp (h1.trans h0)
    · subst hz; change ⟪matrixMulOp σ z, y⟫_ℂ = 0
      rw [← ContinuousLinearMap.adjoint_inner_right, hadj, hy, inner_zero_right]
  have horth_inv : ∀ y ∈ Mᗮ, finBilateralShift m y ∈ Mᗮ := fun y hy ↦ by
    rw [horth_iff] at hy ⊢
    have h := DFunLike.congr_fun (matrixMulOp_comp_finBilateralShift σ) y
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe] at h
    rw [h, hy, map_zero]
  have himg : matrixMulOp σ '' Set.range finLInftyToL2 =
      Set.range finLInftyToL2 ∩ (M : Set (FinL2Space m)) := by
    ext x
    exact ⟨by rintro ⟨_, ⟨f, rfl⟩, rfl⟩
              exact ⟨⟨σ *ᵥ f, (matrixMulOp_finLInftyToL2 σ f).symm⟩, ⟨finLInftyToL2 f, rfl⟩⟩,
      by rintro ⟨⟨f, rfl⟩, hxM⟩; exact ⟨finLInftyToL2 f, ⟨f, rfl⟩, (hmem_iff _).mp hxM⟩⟩
  have hdense_L2 : Dense (Set.range (finLInftyToL2 (m := m))) := by
    refine Dense.mono ?_
      (Submodule.dense_iff_topologicalClosure_eq_top.mpr (vecL2OrbitBasis (Fin m)).dense_span)
    rintro x hx
    refine Submodule.span_induction ?_ ⟨0, finLInftyToL2_zero⟩
      (fun u v _ _ ⟨fu, hfu⟩ ⟨fv, hfv⟩ ↦ ⟨fu + fv, by rw [finLInftyToL2_add, hfu, hfv]⟩)
      (fun c u _ ⟨fu, hfu⟩ ↦ ⟨c • fu, by rw [finLInftyToL2_smul, hfu]⟩) hx
    rintro _ ⟨⟨n, j⟩, rfl⟩
    refine ⟨Pi.single j (fourierLp (T := 1) ∞ n), ?_⟩
    rw [coe_vecL2OrbitBasis, bilateralOrbit_vecBilateralShift_stdBasis]
    refine lp.ext (funext fun i ↦ ?_); rw [finLInftyToL2_apply]
    by_cases hij : i = j
    · subst hij
      rw [Pi.single_eq_same, lp.single_apply_self, scalarLInftyToL2,
        MeasureTheory.Lp.multiplicationOperator_apply, TauCeti.fourierLp_smul_fourierBasis,
        add_zero]
    · rw [Pi.single_eq_of_ne hij, scalarLInftyToL2_zero, lp.single_apply_ne 2 j _ hij]
  have hclosure : closure (Set.range finLInftyToL2 ∩ (M : Set (FinL2Space m))) =
      (M : Set (FinL2Space m)) := by
    apply Subset.antisymm (hclosed.closure_subset_iff.mpr Set.inter_subset_right)
    intro x hxM; rw [← himg, Metric.mem_closure_iff]; intro ε hε
    by_cases hnorm : ‖matrixMulOp σ‖ = 0
    · have hx0 : x = 0 := by
        rw [← (hmem_iff x).mp hxM, norm_eq_zero.mp hnorm, zero_apply]
      exact ⟨0, ⟨0, ⟨0, finLInftyToL2_zero⟩, map_zero _⟩, by simpa [hx0] using hε⟩
    · have hpos : 0 < ‖matrixMulOp σ‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm hnorm)
      obtain ⟨y, hydist, hy_range⟩ :=
        Metric.dense_iff.mp hdense_L2 x (ε / ‖matrixMulOp σ‖) (div_pos hε hpos)
      refine ⟨matrixMulOp σ y, ⟨y, hy_range, rfl⟩, ?_⟩
      rw [dist_eq_norm, ← (hmem_iff x).mp hxM, ← map_sub]
      rw [Metric.mem_ball, dist_comm, dist_eq_norm] at hydist
      exact ((matrixMulOp σ).le_opNorm (x - y)).trans_lt
        ((mul_lt_mul_of_pos_left hydist hpos).trans_eq (mul_div_cancel₀ ε hnorm))
  exact ⟨isVecBilateralDoublyInvariant_iff.mpr ⟨hclosed, hinv, horth_inv⟩, hmem_iff, himg, hclosure⟩

theorem starProjection_eq_matrixMulOp_of_range {m : ℕ} (σ : LInftyMatrix m m)
    (hidem : σ * σ = σ) (hsa : σᴴ = σ)
    [(LinearMap.range (matrixMulOp σ).toLinearMap).HasOrthogonalProjection] :
    (LinearMap.range (matrixMulOp σ).toLinearMap).starProjection = matrixMulOp σ := by
  set M : Submodule ℂ (FinL2Space m) := LinearMap.range (matrixMulOp σ).toLinearMap
  obtain ⟨_, hmem_iff, _, _⟩ := isFinDoublyInvariant_range_matrixMulOp σ hidem hsa
  ext1 x; have h1 : matrixMulOp σ x ∈ M := ⟨x, rfl⟩
  have h2 : x - matrixMulOp σ x ∈ Mᗮ := (M.mem_orthogonal _).mpr fun y hy ↦ by
    calc ⟪y, x - matrixMulOp σ x⟫_ℂ
        = ⟪matrixMulOp σ y, x - matrixMulOp σ x⟫_ℂ := by rw [(hmem_iff y).mp hy]
      _ = ⟪y, (matrixMulOp σ).adjoint (x - matrixMulOp σ x)⟫_ℂ :=
        (ContinuousLinearMap.adjoint_inner_right _ _ _).symm
      _ = 0 := by
        rw [adjoint_matrixMulOp, hsa, map_sub, (hmem_iff (matrixMulOp σ x)).mp h1, sub_self,
          inner_zero_right]
  conv_lhs => rw [show x = matrixMulOp σ x + (x - matrixMulOp σ x) from (add_sub_cancel _ _).symm,
    map_add]
  rw [M.starProjection_eq_self_iff.mpr h1, M.starProjection_apply_eq_zero_iff.mpr h2, add_zero]

/-- Conversely, for every closed doubly invariant subspace $\mathfrak{M} \subset (L^2)^m$, there
exists a unique $\sigma \in (L^\infty)^{m \times m}$ such that $M_\sigma = P_{\mathfrak{M}}$, and
$\sigma$ is self-adjoint and idempotent. -/
theorem existsUnique_lInftyMatrix_mulOp_eq_orthogonalProjection {m : ℕ}
    (M : Submodule ℂ (FinL2Space m)) (hM : IsFinDoublyInvariant M)
    [M.HasOrthogonalProjection] :
    ∃! σ : LInftyMatrix m m,
      matrixMulOp σ = M.starProjection ∧ σ * σ = σ ∧ σᴴ = σ := by
  have hcomm : M.starProjection.comp (finBilateralShift m : FinL2Space m →L[ℂ] FinL2Space m) =
      (finBilateralShift m : FinL2Space m →L[ℂ] FinL2Space m).comp M.starProjection := by
    ext1 x
    simpa only [ContinuousLinearMap.comp_apply, clmZPow_one] using
      starProjection_clmZPow_vecBilateralShift hM 1 x
  obtain ⟨σ, hσ, huniq⟩ := (existsUnique_lInftyMatrix_mulOp_eq_of_commute M.starProjection).mp hcomm
  have hidem : σ * σ = σ := matrixMulOp_injective
    (by rw [← matrixMulOp_comp, ← hσ]; exact M.isIdempotentElem_starProjection.eq)
  have hsa : σᴴ = σ := matrixMulOp_injective (by
    rw [← adjoint_matrixMulOp, ← hσ]
    ext1 x; apply ext_inner_right ℂ; intro y
    rw [ContinuousLinearMap.adjoint_inner_left, M.inner_starProjection_left_eq_right])
  exact ⟨σ, ⟨hσ.symm, hidem, hsa⟩, fun σ' ⟨hσ', _, _⟩ ↦ huniq σ' hσ'.symm⟩

/-! ### Subsection 3.1: Multiplication Operators on Doubly Invariant Subspaces -/

/-- The densely defined multiplication operator
$M_{\vec{g}^*} \vec{h} = \sum_{i=1}^m h_i \overline{g_i} \in L^2(\mathbb{T})$ for
$\vec{g} \in (L^2)^m$ and $\vec{h} \in (L^\infty)^m$. -/
noncomputable def vecSymbolMulOpStar {m : ℕ} (g : FinL2Space m)
    (h : Fin m → CircleLInfty) : CircleL2 :=
  ∑ i : Fin m, MeasureTheory.Lp.multiplicationOperator (h i) (star (g i))

/-- The densely defined matrix multiplication operator
$M_{G^*} \vec{h} = (M_{\vec{g}_1^*} \vec{h}, \dots, M_{\vec{g}_k^*} \vec{h}) \in (L^2)^k$
for columns $\vec{g}_1, \dots, \vec{g}_k \in (L^2)^m$ and $\vec{h} \in (L^\infty)^m$. -/
noncomputable def colMatrixMulOpStar {m k : ℕ} (g : Fin k → FinL2Space m)
    (h : Fin m → CircleLInfty) : FinL2Space k :=
  ∑ j : Fin k, lp.single 2 j (vecSymbolMulOpStar (g j) h)

@[simp]
theorem colMatrixMulOpStar_apply {m k : ℕ} (g : Fin k → FinL2Space m)
    (h : Fin m → CircleLInfty) (j : Fin k) :
    colMatrixMulOpStar g h j = vecSymbolMulOpStar (g j) h := by
  change (lp.evalCLM ℂ (fun _ : Fin k ↦ CircleL2) 2 j) (colMatrixMulOpStar g h) = _
  simp only [colMatrixMulOpStar, map_sum, lp.evalCLM_apply]
  rw [Finset.sum_eq_single j (fun r _ hr ↦ lp.single_apply_ne 2 r _ hr.symm)
    (fun hj ↦ absurd (Finset.mem_univ j) hj)]
  exact lp.single_apply_self 2 j _

private lemma inner_star_circleL2 (u v : CircleL2) : ⟪star u, star v⟫_ℂ = ⟪v, u⟫_ℂ := by
  rw [L2.inner_def, L2.inner_def]; refine integral_congr_ae ?_
  filter_upwards [Lp.coeFn_star u, Lp.coeFn_star v] with t hu hv
  simp [hu, hv, RCLike.inner_apply, mul_comm]

private lemma star_multiplicationOperator_apply (a : CircleLInfty) (f : CircleL2) :
    star (MeasureTheory.Lp.multiplicationOperator a f) =
      MeasureTheory.Lp.multiplicationOperator (star a) (star f) := by
  apply Lp.ext
  filter_upwards [Lp.coeFn_star (MeasureTheory.Lp.multiplicationOperator a f),
    MeasureTheory.Lp.multiplicationOperator_ae a f,
    MeasureTheory.Lp.multiplicationOperator_ae (star a) (star f),
    Lp.coeFn_star a, Lp.coeFn_star f] with t h1 h2 h3 h4 h5
  rw [h1, Pi.star_apply, h2, h3, h4, h5, Pi.star_apply, Pi.star_apply,
    smul_eq_mul, smul_eq_mul, star_mul']

private lemma star_fourierBasis_zero :
    star (fourierBasis (T := 1) 0) = fourierBasis (T := 1) 0 := by
  apply Lp.ext
  filter_upwards [Lp.coeFn_star (fourierBasis (T := 1) 0),
    coeFn_fourierLp (T := 1) 2 0] with t h1 h2
  rw [h1, Pi.star_apply, coe_fourierBasis, h2, fourier_zero, star_one]

private lemma inner_clmZPow_scalarBilateralShift_scalarLInftyToL2
    (u : CircleL2) (a : CircleLInfty) (n : ℤ) :
    ⟪clmZPow scalarBilateralShift n u, scalarLInftyToL2 a⟫_ℂ =
      ⟪fourierBasis (T := 1) n, MeasureTheory.Lp.multiplicationOperator a (star u)⟫_ℂ := by
  calc ⟪clmZPow scalarBilateralShift n u, scalarLInftyToL2 a⟫_ℂ
      = ⟪star (MeasureTheory.Lp.multiplicationOperator a (fourierBasis (T := 1) 0)),
          star (MeasureTheory.Lp.multiplicationOperator (fourierLp (T := 1) ∞ n) u)⟫_ℂ := by
        rw [inner_star_circleL2, clmZPow_scalarBilateralShift]; rfl
    _ = ⟪MeasureTheory.Lp.multiplicationOperator (star a) (fourierBasis (T := 1) 0),
          MeasureTheory.Lp.multiplicationOperator (star (fourierLp (T := 1) ∞ n))
            (star u)⟫_ℂ := by
        rw [star_multiplicationOperator_apply, star_fourierBasis_zero,
          star_multiplicationOperator_apply]
    _ = ⟪fourierBasis (T := 1) 0,
          MeasureTheory.Lp.multiplicationOperator (star (fourierLp (T := 1) ∞ n))
            (MeasureTheory.Lp.multiplicationOperator a (star u))⟫_ℂ := by
        rw [← MeasureTheory.Lp.adjoint_multiplicationOperator a,
          ContinuousLinearMap.adjoint_inner_left, ← ContinuousLinearMap.comp_apply,
          ← mul_def, (MeasureTheory.Lp.commute_multiplicationOperator a _).eq,
          mul_def, ContinuousLinearMap.comp_apply]
    _ = ⟪fourierBasis (T := 1) n,
          MeasureTheory.Lp.multiplicationOperator a (star u)⟫_ℂ := by
        rw [← MeasureTheory.Lp.adjoint_multiplicationOperator (fourierLp (T := 1) ∞ n),
          ContinuousLinearMap.adjoint_inner_right,
          ← clmZPow_scalarBilateralShift, clmZPow_scalarBilateralShift_fourierBasis, add_zero]

/-- **Equation `(3.1)` (`bibess0`)**: for $\vec{g} \in (L^2)^m$, $\vec{h} \in (L^\infty)^m$, and
$n \in \mathbb{Z}$, $\langle U^n \vec{g}, \vec{h} \rangle_{(L^2)^m} =
\langle z^n, M_{\vec{g}^*} \vec{h} \rangle_{L^2(\mathbb{T})}$. -/
theorem inner_clmZPow_finBilateralShift_finLInftyToL2 {m : ℕ}
    (g : FinL2Space m) (h : Fin m → CircleLInfty) (n : ℤ) :
    ⟪clmZPow (finBilateralShift m) n g, finLInftyToL2 h⟫_ℂ =
      ⟪fourierBasis (T := 1) n, vecSymbolMulOpStar g h⟫_ℂ := by
  rw [lp.inner_eq_tsum, tsum_fintype, vecSymbolMulOpStar, inner_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [clmZPow_vecBilateralShift_apply, finLInftyToL2_apply,
    inner_clmZPow_scalarBilateralShift_scalarLInftyToL2]

theorem tsum_fourierBasis_inner_sq (u : CircleL2) :
    Summable (fun n : ℤ ↦ ‖⟪fourierBasis (T := 1) n, u⟫_ℂ‖ ^ 2) ∧
      (∑' n : ℤ, ‖⟪fourierBasis (T := 1) n, u⟫_ℂ‖ ^ 2) = ‖u‖ ^ 2 := by
  have hp := (isHilbertFrame_iff.mp (isParsevalFrame_iff.mp
    (fourierBasis (T := 1)).isParsevalFrame)).2.2 u
  exact ⟨hp.1, le_antisymm (by simpa using hp.2.2) (by simpa using hp.2.1)⟩

theorem tsum_norm_inner_clmZPow_finBilateralShift_sq {m : ℕ}
    (g : FinL2Space m) (h : Fin m → CircleLInfty) :
    Summable (fun n : ℤ ↦ ‖⟪clmZPow (finBilateralShift m) n g, finLInftyToL2 h⟫_ℂ‖ ^ 2) ∧
      (∑' n : ℤ, ‖⟪clmZPow (finBilateralShift m) n g, finLInftyToL2 h⟫_ℂ‖ ^ 2) =
        ‖vecSymbolMulOpStar g h‖ ^ 2 := by
  simp_rw [inner_clmZPow_finBilateralShift_finLInftyToL2]
  exact tsum_fourierBasis_inner_sq (vecSymbolMulOpStar g h)

theorem norm_finL2Space_sq {k : ℕ} (u : FinL2Space k) :
    ‖u‖ ^ 2 = ∑ j : Fin k, ‖u j‖ ^ 2 := by
  have h2 : ((2 : ℝ≥0∞).toReal : ℝ) = 2 := by norm_num
  have h := lp.norm_rpow_eq_tsum (p := 2) (by rw [h2]; positivity) u
  rw [h2, tsum_fintype] at h; simpa [Real.rpow_two] using h

/-- **Equation `(3.2)` (`bibess2-frame`)**: for columns $\vec{g}_1, \dots, \vec{g}_k \in (L^2)^m$
and $\vec{h} \in (L^\infty)^m$,
$\sum_{j=1}^k \sum_{n \in \mathbb{Z}} |\langle U^n \vec{g}_j, \vec{h} \rangle|^2 =
\sum_{j=1}^k \|M_{\vec{g}_j^*} \vec{h}\|_{L^2}^2 = \|M_{G^*} \vec{h}\|_{(L^2)^k}^2$. -/
theorem sum_tsum_norm_inner_clmZPow_finBilateralShift_sq {m k : ℕ}
    (g : Fin k → FinL2Space m) (h : Fin m → CircleLInfty) :
    (∑ j : Fin k, ∑' n : ℤ,
        ‖⟪clmZPow (finBilateralShift m) n (g j), finLInftyToL2 h⟫_ℂ‖ ^ 2) =
      (∑ j : Fin k, ‖vecSymbolMulOpStar (g j) h‖ ^ 2) ∧
    (∑ j : Fin k, ‖vecSymbolMulOpStar (g j) h‖ ^ 2) =
      ‖colMatrixMulOpStar g h‖ ^ 2 := by
  refine ⟨Finset.sum_congr rfl fun j _ ↦
    (tsum_norm_inner_clmZPow_finBilateralShift_sq (g j) h).2, ?_⟩
  rw [norm_finL2Space_sq]
  exact Finset.sum_congr rfl fun j _ ↦ by rw [colMatrixMulOpStar_apply]

/-- **Lemma 3.3 (`biDon`, part 1)**: if $\mathfrak{M} \subset (L^2)^m$ is doubly invariant and
$\vec{g} \in \mathfrak{M}^\perp$, then $M_{\vec{g}^*} \vec{h} = 0$ for all
$\vec{h} \in (L^\infty)^m \cap \mathfrak{M}$. -/
theorem vecSymbolMulOpStar_eq_zero_on_doublyInvariant_of_mem_orthogonal {m : ℕ}
    {M : Submodule ℂ (FinL2Space m)} (hM : IsFinDoublyInvariant M)
    {g : FinL2Space m} (hg : g ∈ Mᗮ) {h : Fin m → CircleLInfty}
    (hh : finLInftyToL2 h ∈ M) :
    vecSymbolMulOpStar g h = 0 := by
  have hsq := (tsum_norm_inner_clmZPow_finBilateralShift_sq g h).2
  have h0 : ∀ n : ℤ, ⟪clmZPow (finBilateralShift m) n g, finLInftyToL2 h⟫_ℂ = 0 := fun n ↦
    Submodule.inner_left_of_mem_orthogonal hh (hM.clmZPow_mem_orthogonal n hg)
  simp only [h0, norm_zero, zero_pow two_ne_zero, tsum_zero] at hsq
  exact norm_eq_zero.mp (sq_eq_zero_iff.mp hsq.symm)

private lemma vecSymbolMulOpStar_add {m : ℕ} (g₁ g₂ : FinL2Space m)
    (h : Fin m → CircleLInfty) :
    vecSymbolMulOpStar (g₁ + g₂) h = vecSymbolMulOpStar g₁ h + vecSymbolMulOpStar g₂ h := by
  unfold vecSymbolMulOpStar
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hadd : (g₁ + g₂) i = g₁ i + g₂ i := by rw [lp.coeFn_add, Pi.add_apply]
  rw [hadd, star_add, map_add]

private lemma vecSymbolMulOpStar_finLInftyToL2 {m : ℕ} (f h : Fin m → CircleLInfty) :
    vecSymbolMulOpStar (finLInftyToL2 f) h =
      (matrixMulOpStar (Matrix.of fun i (_ : Fin 1) ↦ f i) (finLInftyToL2 h)) 0 := by
  rw [matrixMulOpStar_eq_matrixMulOp_conjTranspose, matrixMulOp_apply]
  simp only [vecSymbolMulOpStar, finLInftyToL2_apply, star_scalarLInftyToL2,
    multiplicationOperator_scalarLInftyToL2, Matrix.conjTranspose_apply, Matrix.of_apply,
    mul_comm]

private lemma memLp_top_of_eLpNorm_star_le (u : CircleL2) {C : ℝ}
    (htop : eLpNorm (⇑(star u)) ∞ (AddCircle.haarAddCircle (T := 1)) ≤ ENNReal.ofReal C) :
    MemLp (⇑u) ∞ (AddCircle.haarAddCircle (T := 1)) := by
  have heq_enorm : (fun t ↦ ‖(⇑u) t‖ₑ) =ᵐ[AddCircle.haarAddCircle (T := 1)]
      fun t ↦ ‖(⇑(star u)) t‖ₑ := by
    filter_upwards [Lp.coeFn_star u] with t ht
    rw [ht, Pi.star_apply, ← ofReal_norm, ← ofReal_norm, norm_star]
  have heq_eLp : eLpNorm (⇑u) ∞ (AddCircle.haarAddCircle (T := 1)) =
      eLpNorm (⇑(star u)) ∞ (AddCircle.haarAddCircle (T := 1)) := by
    rw [eLpNorm_exponent_top (Lp.aestronglyMeasurable u),
      eLpNorm_exponent_top (Lp.aestronglyMeasurable (star u)),
      eLpNormEssSup_eq_essSup_eNorm, eLpNormEssSup_eq_essSup_eNorm]
    exact essSup_congr_ae heq_enorm
  rw [memLp_iff, heq_eLp]
  exact htop.trans_lt ENNReal.ofReal_lt_top

/-- **Lemma 3.3 (`biDon`, `bisarasony`)**: for a doubly invariant subspace
$\mathfrak{M} \subset (L^2)^m$ and $\vec{g} \in (L^2)^m$, $M_{\vec{g}^*}$ is bounded on
$(L^\infty)^m \cap \mathfrak{M}$ if and only if $\vec{g} \in (L^\infty)^m + \mathfrak{M}^\perp$. -/
theorem vecSymbolMulOpStar_bounded_on_doublyInvariant_iff {m : ℕ}
    {M : Submodule ℂ (FinL2Space m)} (hM : IsFinDoublyInvariant M)
    (g : FinL2Space m) :
    (∃ C ≥ 0, ∀ h : Fin m → CircleLInfty, finLInftyToL2 h ∈ M →
        ‖vecSymbolMulOpStar g h‖ ≤ C * ‖finLInftyToL2 h‖) ↔
      ∃ (f : Fin m → CircleLInfty) (g_orth : FinL2Space m),
        g_orth ∈ Mᗮ ∧ g = finLInftyToL2 f + g_orth := by
  have : CompleteSpace M := hM.isClosed.completeSpace_coe
  refine ⟨fun ⟨C, hC0, hC⟩ ↦ ?_, fun ⟨f, g_orth, hg_orth, hdecomp⟩ ↦ ?_⟩
  · obtain ⟨σ, ⟨hσ, _, _⟩, _⟩ := existsUnique_lInftyMatrix_mulOp_eq_orthogonalProjection M hM
    set g_par := M.starProjection g; set g_orth := g - M.starProjection g
    have hg_orth : g_orth ∈ Mᗮ := M.sub_starProjection_mem_orthogonal g
    have hg_sum : g = g_par + g_orth := (add_sub_cancel _ _).symm
    have hpar_bound : ∀ u : Fin m → CircleLInfty,
        ‖vecSymbolMulOpStar g_par u‖ ≤ C * ‖finLInftyToL2 u‖ := by
      intro u; let h : Fin m → CircleLInfty := σ *ᵥ u
      have hh_eq : finLInftyToL2 h = M.starProjection (finLInftyToL2 u) := by
        rw [← hσ, matrixMulOp_finLInftyToL2]
      have hh_mem : finLInftyToL2 h ∈ M := hh_eq ▸ M.starProjection_apply_mem (finLInftyToL2 u)
      have h_eq : vecSymbolMulOpStar g_par u = vecSymbolMulOpStar g h := by
        rw [hg_sum, vecSymbolMulOpStar_add,
          vecSymbolMulOpStar_eq_zero_on_doublyInvariant_of_mem_orthogonal hM hg_orth hh_mem,
          add_zero]
        apply (fourierBasis (T := 1)).repr.injective; refine lp.ext (funext fun n ↦ ?_)
        rw [HilbertBasis.repr_apply_apply, HilbertBasis.repr_apply_apply,
          ← inner_clmZPow_finBilateralShift_finLInftyToL2,
          ← inner_clmZPow_finBilateralShift_finLInftyToL2, hh_eq,
          ← M.inner_starProjection_left_eq_right,
          M.starProjection_eq_self_iff.mpr (hM.clmZPow_mem n (M.starProjection_apply_mem g))]
      rw [h_eq]
      exact (hC h hh_mem).trans (hh_eq.symm ▸
        mul_le_mul_of_nonneg_left (M.norm_starProjection_apply_le _) hC0)
    have hmem_inf : ∀ i : Fin m,
        MemLp (⇑(g_par i)) ∞ (AddCircle.haarAddCircle (T := 1)) := by
      intro i
      have htop : eLpNorm (⇑(star (g_par i))) ∞ (AddCircle.haarAddCircle (T := 1)) ≤
          ENNReal.ofReal C := by
        refine TauCeti.eLpNorm_top_le_of_forall_mem_span_fourier (p := 2) ENNReal.ofNat_ne_top
          (Lp.aestronglyMeasurable (star (g_par i))) fun q _ ↦ ?_
        let q_inf : CircleLInfty :=
          ContinuousMap.toLp ∞ (AddCircle.haarAddCircle (T := 1)) ℂ q
        let q_two : CircleL2 :=
          ContinuousMap.toLp 2 (AddCircle.haarAddCircle (T := 1)) ℂ q
        let u : Fin m → CircleLInfty := Pi.single i q_inf
        have hu_mul : vecSymbolMulOpStar g_par u =
            MeasureTheory.Lp.multiplicationOperator q_inf (star (g_par i)) := by
          unfold vecSymbolMulOpStar
          rw [Finset.sum_eq_single i (fun j _ hji ↦ by simp [u, Pi.single_eq_of_ne hji])
            (fun hi ↦ absurd (Finset.mem_univ i) hi)]; simp [u]
        have hu_ae : (vecSymbolMulOpStar g_par u : UnitAddCircle → ℂ) =ᵐ[
            AddCircle.haarAddCircle (T := 1)] ⇑(star (g_par i)) * ⇑q := by
          rw [hu_mul]
          filter_upwards [MeasureTheory.Lp.multiplicationOperator_ae q_inf (star (g_par i)),
            ContinuousMap.coeFn_toLp (E := ℂ) (p := ∞) (𝕜 := ℂ)
              (AddCircle.haarAddCircle (T := 1)) q] with t h1 h2
          rw [h1, h2, Pi.mul_apply, smul_eq_mul, mul_comm]
        have hu_l2 : finLInftyToL2 u = lp.single 2 i q_two := by
          refine lp.ext (funext fun j ↦ ?_); rw [finLInftyToL2_apply]; dsimp only [u]
          by_cases hji : j = i
          · subst hji; rw [Pi.single_eq_same, lp.single_apply_self]; apply Lp.ext
            exact (scalarLInftyToL2_ae q_inf).trans
              ((ContinuousMap.coeFn_toLp (E := ℂ) (p := ∞) (𝕜 := ℂ)
                (AddCircle.haarAddCircle (T := 1)) q).trans
              (ContinuousMap.coeFn_toLp (E := ℂ) (p := 2) (𝕜 := ℂ)
                (AddCircle.haarAddCircle (T := 1)) q).symm)
          · rw [Pi.single_eq_of_ne hji, scalarLInftyToL2_zero, lp.single_apply_ne 2 i _ hji]
        have hle := hpar_bound u
        have h2pos : (0 : ℝ≥0∞) < 2 := by norm_num
        rw [hu_l2, lp.norm_single h2pos] at hle
        rw [← eLpNorm_congr_ae hu_ae, ← Lp.eNorm_def,
          ← eLpNorm_congr_ae (ContinuousMap.coeFn_toLp (E := ℂ) (p := 2) (𝕜 := ℂ)
            (AddCircle.haarAddCircle (T := 1)) q), ← Lp.eNorm_def,
          ← ofReal_norm, ← ofReal_norm, ← ENNReal.ofReal_mul hC0]
        exact ENNReal.ofReal_le_ofReal hle
      exact memLp_top_of_eLpNorm_star_le (g_par i) htop
    let f : Fin m → CircleLInfty := fun i ↦ (hmem_inf i).toLp (g_par i)
    have hf_eq : finLInftyToL2 f = g_par := lp.ext (funext fun i ↦ by
      rw [finLInftyToL2_apply]; apply Lp.ext
      exact (scalarLInftyToL2_ae (f i)).trans ((hmem_inf i).coeFn_toLp))
    exact ⟨f, g_orth, hg_orth, by rw [hf_eq, ← hg_sum]⟩
  · let F : LInftyMatrix m 1 := Matrix.of fun i _ ↦ f i
    refine ⟨‖matrixMulOpStar F‖, norm_nonneg _, fun h hh ↦ ?_⟩
    rw [hdecomp, vecSymbolMulOpStar_add,
      vecSymbolMulOpStar_eq_zero_on_doublyInvariant_of_mem_orthogonal hM hg_orth hh, add_zero,
      vecSymbolMulOpStar_finLInftyToL2]
    have hle : ‖(matrixMulOpStar F (finLInftyToL2 h)) 0‖ ≤
        ‖matrixMulOpStar F (finLInftyToL2 h)‖ :=
      (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
        (by rw [norm_finL2Space_sq, Fintype.sum_unique]; rfl)
    exact hle.trans ((matrixMulOpStar F).le_opNorm (finLInftyToL2 h))

/-- Pointwise evaluation on $\mathbb{T}$ of a vector $u \in (L^2)^r$ in $\mathbb{C}^r$. -/
noncomputable def evalFinL2Circle {r : ℕ} (u : FinL2Space r)
    (t : UnitAddCircle) : EuclideanSpace ℂ (Fin r) :=
  WithLp.toLp 2 (fun i : Fin r ↦ (u i : UnitAddCircle → ℂ) t)

@[simp]
theorem evalFinL2Circle_apply {r : ℕ} (u : FinL2Space r) (t : UnitAddCircle) (i : Fin r) :
    (evalFinL2Circle u t).ofLp i = (u i : UnitAddCircle → ℂ) t := by
  rfl

theorem norm_evalFinL2Circle_sq {r : ℕ} (u : FinL2Space r) (t : UnitAddCircle) :
    ‖evalFinL2Circle u t‖ ^ 2 = ∑ i : Fin r, ‖(u i : UnitAddCircle → ℂ) t‖ ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq]; rfl

private lemma integrable_norm_circleL2_sq (v : CircleL2) :
    Integrable (fun t : UnitAddCircle ↦ ‖(v : UnitAddCircle → ℂ) t‖ ^ 2)
      (AddCircle.haarAddCircle (T := 1)) := by
  have h := (Lp.memLp v).integrable_norm_rpow two_ne_zero ENNReal.ofNat_ne_top
  exact h.congr (Filter.Eventually.of_forall fun t ↦ by
    dsimp only
    have h2 : ((2 : ℝ≥0∞).toReal : ℝ) = 2 := by norm_num
    rw [h2, Real.rpow_two])

theorem integrable_norm_evalFinL2Circle_sq {r : ℕ} (u : FinL2Space r) :
    Integrable (fun t : UnitAddCircle ↦ ‖evalFinL2Circle u t‖ ^ 2)
      (AddCircle.haarAddCircle (T := 1)) := by
  simp_rw [norm_evalFinL2Circle_sq]
  have hsum : ∀ s : Finset (Fin r),
      Integrable (fun t : UnitAddCircle ↦ ∑ i ∈ s, ‖(u i : UnitAddCircle → ℂ) t‖ ^ 2)
        (AddCircle.haarAddCircle (T := 1)) := fun s ↦ by
    induction s using Finset.induction_on with
    | empty => simp
    | @insert i s hi ih =>
      simp_rw [Finset.sum_insert hi]
      exact (integrable_norm_circleL2_sq (u i)).add ih
  exact hsum Finset.univ

theorem norm_finL2Space_sq_eq_integral {r : ℕ} (u : FinL2Space r) :
    ‖u‖ ^ 2 = ∫ t : UnitAddCircle, ‖evalFinL2Circle u t‖ ^ 2
      ∂AddCircle.haarAddCircle (T := 1) := by
  rw [norm_finL2Space_sq]
  simp_rw [← MeasureTheory.Lp.integral_norm_sq_eq_norm_sq, norm_evalFinL2Circle_sq]
  exact (integral_finsetSum Finset.univ fun i _ ↦ integrable_norm_circleL2_sq (u i)).symm

theorem ae_evalFinL2Circle_matrixMulOp {r m : ℕ} (G : LInftyMatrix r m)
    (u : FinL2Space m) :
    ∀ᵐ t ∂AddCircle.haarAddCircle (T := 1),
      evalFinL2Circle (matrixMulOp G u) t =
        Matrix.toEuclideanLin (evalLInftyMatrixCircle G t) (evalFinL2Circle u t) := by
  have row_ae : ∀ i : Fin r, ∀ᵐ t ∂AddCircle.haarAddCircle (T := 1),
      ((matrixMulOp G u) i : UnitAddCircle → ℂ) t =
        ∑ j : Fin m, (G i j : UnitAddCircle → ℂ) t * (u j : UnitAddCircle → ℂ) t := by
    intro i; rw [matrixMulOp_apply]
    have hsum : ∀ (s : Finset (Fin m)), ∀ᵐ t ∂AddCircle.haarAddCircle (T := 1),
        ((∑ j ∈ s, MeasureTheory.Lp.multiplicationOperator (G i j) (u j) : CircleL2) :
          UnitAddCircle → ℂ) t =
          ∑ j ∈ s, (G i j : UnitAddCircle → ℂ) t * (u j : UnitAddCircle → ℂ) t := by
      intro s; induction s using Finset.induction_on with
      | empty =>
        filter_upwards [Lp.coeFn_zero ℂ 2 (AddCircle.haarAddCircle (T := 1))] with t ht
        rw [Finset.sum_empty, Finset.sum_empty, ht, Pi.zero_apply]
      | @insert j s hj ih =>
        filter_upwards [ih,
          Lp.coeFn_add (MeasureTheory.Lp.multiplicationOperator (G i j) (u j))
            (∑ l ∈ s, MeasureTheory.Lp.multiplicationOperator (G i l) (u l)),
          MeasureTheory.Lp.multiplicationOperator_ae (G i j) (u j)] with t hih hadd hmul
        rw [Finset.sum_insert hj, Finset.sum_insert hj, hadd, Pi.add_apply, hmul, hih, smul_eq_mul]
    exact hsum Finset.univ
  filter_upwards [MeasureTheory.ae_all_iff.mpr row_ae] with t ht
  ext i
  rw [evalFinL2Circle, WithLp.ofLp_toLp, ht i]
  simp [Matrix.toEuclideanLin, Matrix.toLin'_apply, Matrix.mulVec, dotProduct, evalFinL2Circle]

theorem ae_evalLInftyMatrixCircle_conjTranspose {m k : ℕ} (F : LInftyMatrix m k) :
    ∀ᵐ t ∂AddCircle.haarAddCircle (T := 1),
      evalLInftyMatrixCircle (Fᴴ) t = (evalLInftyMatrixCircle F t)ᴴ :=
  (MeasureTheory.ae_all_iff.mpr fun j ↦
    MeasureTheory.ae_all_iff.mpr fun i ↦ Lp.coeFn_star (F i j)).mono fun _ ht ↦
    Matrix.ext fun j i ↦ by
      simp only [evalLInftyMatrixCircle_apply, Matrix.conjTranspose_apply, ht j i, Pi.star_apply]

theorem inner_matrixMulOp_mul_conjTranspose_self {m k : ℕ} (F : LInftyMatrix m k)
    (h : FinL2Space m) :
    RCLike.re ⟪matrixMulOp (F * Fᴴ) h, h⟫_ℂ = ‖matrixMulOpStar F h‖ ^ 2 := by
  rw [← matrixMulOp_comp, ContinuousLinearMap.comp_apply, ← adjoint_matrixMulOp,
    ← ContinuousLinearMap.adjoint_inner_right, ← matrixMulOpStar_def,
    inner_self_eq_norm_sq]

end Papers.arxiv_2203_01301
