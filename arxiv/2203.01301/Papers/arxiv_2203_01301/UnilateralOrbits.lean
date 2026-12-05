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

public import Papers.arxiv_2203_01301.Defs

/-!
# Section 2: Unilateral Orbits and Vector-Valued Model Space Representations

This module formalizes Section 2 (lines 235–330) of *Frames of iterations and vector-valued model
spaces* by Carlos Cabrelli, Ursula Molter, and Daniel Suárez (`arXiv:2203.01301v1`):

1. **Power-series norm identity `(2.1)` (`writes-as`) and orthonormal shift basis**:
   - `vecHardy_norm_sq_eq_tsum_taylorCoeff`: for every $g \in H^2(\mathbb{T}, \ell^2(J))$,
     $\sum_{n \ge 0} \|a_n\|_{\ell^2(J)}^2 < \infty$ and $\|g\|^2 = \sum_{n \ge 0} \|a_n\|^2$.
   - `vecHardyConstEmbedding` and `vecHardyStdBasis_isometry`: the constant-function isometric
     linear embedding $\ell^2(J) \hookrightarrow H^2(\mathbb{T}, \ell^2(J))$ sending standard
     basis vectors to `vecHardyStdBasis`.
   - `vecHardyOrbitBasis`: the unilateral shift orbit $\{S^n e_j : n \in \mathbb{N}, j \in J\}$
     forms a `HilbertBasis (ℕ × J) ℂ (VecHardySpace J)`.
2. **Coinvariant subspaces and compressed shift orbits**:
   - `isVecShiftCoinvariant_iff_adjoint_invariant`: a closed subspace $K$ is $S$-coinvariant iff
     $K$ is $S^*$-invariant.
   - `compressedVecShift_pow_starProjection`: $S_K^n (P_K x) = P_K (S^n x)$ for $S$-coinvariant $K$.
   - `unilateralOrbit_compressedVecShift_isParsevalFrame`: $\{S_K^n (P_K e_j)\}$ is a Parseval
     frame for any $S$-coinvariant subspace $K \subset H^2(\mathbb{T}, \ell^2(J))$.
3. **Proposition 2.2 (`prop`)**: `unilateralOrbit_isHilbertFrame_conj_iff`.
4. **Theorem 2.1 (`thebeginnig`)**: `unilateralOrbitSynthesisCLM`,
   `unilateralOrbitSynthesisCLM_shift_pow_stdBasis` (equation `(2.3)`),
   `comp_unilateralOrbitSynthesisCLM_eq`, `unilateralOrbitModelEquiv`, and
   `unilateralOrbit_isHilbertFrame_iff`.
5. **Corollary 2.3 (`coro1`)**: `unilateralOrbit_isHilbertFrame_iff_exists_modelSpace_orbit_frame`.
-/

public section

namespace Papers.arxiv_2203_01301

open MeasureTheory Complex TauCeti InnerProductSpace
open scoped ENNReal ComplexConjugate

/-! ### Power-Series Representation `(2.1)` and Orthonormal Shift Orbit Basis -/

/-- The constant-function continuous linear map $\mathbb{C} \toL[\mathbb{C}] H^2(\mathbb{T})$
sending $c \mapsto c \cdot e_0$. -/
private noncomputable def scalarHardyConstCLM : ℂ →L[ℂ] TauCeti.HardySpace :=
  (ContinuousLinearMap.id ℂ ℂ).smulRight (TauCeti.hardyBasis 0)

@[simp]
private lemma scalarHardyConstCLM_apply (c : ℂ) :
    scalarHardyConstCLM c = c • TauCeti.hardyBasis 0 := by rfl

private lemma norm_scalarHardyConstCLM_apply (c : ℂ) :
    ‖scalarHardyConstCLM c‖ = ‖c‖ := by
  rw [scalarHardyConstCLM_apply, norm_smul, TauCeti.hardyBasis.orthonormal.1 0, mul_one]

/-- The isometric linear embedding $\ell^2(J) \hookrightarrow H^2(\mathbb{T}, \ell^2(J))$ via
constant functions ($n = 0$ term in equation `(2.1)`). -/
noncomputable def vecHardyConstEmbedding (J : Type*) :
    lp (fun _ : J ↦ ℂ) 2 →ₗᵢ[ℂ] VecHardySpace J where
  toLinearMap := (lp.ampliation J 2 scalarHardyConstCLM).toLinearMap
  norm_map' c := by
    have h2 : (0 : ℝ) < (2 : ℝ≥0∞).toReal := by norm_num
    let g : VecHardySpace J := lp.ampliation J 2 scalarHardyConstCLM c
    change ‖g‖ = ‖c‖
    rw [← Real.rpow_left_injOn h2.ne' (norm_nonneg g) (norm_nonneg c)]
    dsimp only
    rw [lp.norm_rpow_eq_tsum h2 g, lp.norm_rpow_eq_tsum h2 c]
    refine tsum_congr fun j ↦ ?_
    change ‖lp.ampliation J 2 scalarHardyConstCLM c j‖ ^ (2 : ℝ≥0∞).toReal =
      ‖c j‖ ^ (2 : ℝ≥0∞).toReal
    rw [lp.ampliation_apply_apply, norm_scalarHardyConstCLM_apply]

@[simp]
theorem vecHardyConstEmbedding_apply {J : Type*} (c : lp (fun _ : J ↦ ℂ) 2) (j : J) :
    vecHardyConstEmbedding J c j = c j • TauCeti.hardyBasis 0 :=
  lp.ampliation_apply_apply scalarHardyConstCLM c j

@[simp]
theorem vecHardyConstEmbedding_single {J : Type*} [DecidableEq J] (j : J) :
    vecHardyConstEmbedding J (lp.single 2 j 1) = vecHardyStdBasis j := by
  ext1; ext1 k
  rw [vecHardyConstEmbedding_apply, vecHardyStdBasis_def]
  by_cases hkj : k = j
  · subst hkj
    rw [lp.single_apply_self, lp.single_apply_self, one_smul]
  · rw [lp.single_apply_ne (E := fun _ : J ↦ ℂ) 2 j (1 : ℂ) hkj,
      lp.single_apply_ne (E := fun _ : J ↦ TauCeti.HardySpace) 2 j (TauCeti.hardyBasis 0) hkj,
      zero_smul]

/-- Embedding $\ell^2(J) \hookrightarrow H^2(\mathbb{T}, \ell^2(J))$ via constant functions is a
linear isometry mapping `lp.single 2 j 1` to `vecHardyStdBasis j`. -/
theorem vecHardyStdBasis_isometry {J : Type*} [DecidableEq J] :
    (∀ c : lp (fun _ : J ↦ ℂ) 2, ‖vecHardyConstEmbedding J c‖ = ‖c‖) ∧
      ∀ j : J, vecHardyConstEmbedding J (lp.single 2 j 1) = vecHardyStdBasis j :=
  ⟨(vecHardyConstEmbedding J).norm_map, vecHardyConstEmbedding_single⟩

@[simp]
theorem norm_vecHardyStdBasis {J : Type*} [DecidableEq J] (j : J) :
    ‖vecHardyStdBasis j‖ = 1 := by
  rw [← vecHardyConstEmbedding_single, (vecHardyConstEmbedding J).norm_map,
    lp.norm_single (by norm_num : (0 : ℝ≥0∞) < 2), norm_one]

@[simp]
theorem vecUnilateralShift_pow_apply {J : Type*} (n : ℕ) (g : VecHardySpace J) (j : J) :
    ((vecUnilateralShift J ^ n) g) j = (TauCeti.hardyShift ^ n) (g j) := by
  induction n generalizing g with
  | zero => simp
  | succ m ih =>
    rw [pow_succ', mul_apply_eq_comp, vecUnilateralShift_apply, ih,
      pow_succ', mul_apply_eq_comp]

theorem hardyShift_pow_hardyBasis (n k : ℕ) :
    (TauCeti.hardyShift ^ n) (TauCeti.hardyBasis k) = TauCeti.hardyBasis (n + k) := by
  induction n generalizing k with
  | zero => simp
  | succ m ih =>
    rw [pow_succ', mul_apply_eq_comp, ih,
      TauCeti.hardyShift_hardyBasis, Nat.add_right_comm, Nat.add_assoc]

@[simp]
theorem vecUnilateralShift_pow_vecHardyStdBasis {J : Type*} [DecidableEq J] (n : ℕ) (j : J) :
    (vecUnilateralShift J ^ n) (vecHardyStdBasis j) = lp.single 2 j (TauCeti.hardyBasis n) := by
  ext1; ext1 k
  rw [vecUnilateralShift_pow_apply, vecHardyStdBasis_def]
  by_cases hkj : k = j
  · subst hkj
    rw [lp.single_apply_self, lp.single_apply_self, hardyShift_pow_hardyBasis, Nat.add_zero]
  · rw [lp.single_apply_ne (E := fun _ : J ↦ TauCeti.HardySpace) 2 j (TauCeti.hardyBasis 0) hkj,
      lp.single_apply_ne (E := fun _ : J ↦ TauCeti.HardySpace) 2 j (TauCeti.hardyBasis n) hkj,
      map_zero]

theorem inner_vecUnilateralShift_pow_vecHardyStdBasis {J : Type*} [DecidableEq J]
    (n : ℕ) (j : J) (g : VecHardySpace J) :
    ⟪(vecUnilateralShift J ^ n) (vecHardyStdBasis j), g⟫_ℂ = vecHardyTaylorCoeff g n j := by
  rw [vecUnilateralShift_pow_vecHardyStdBasis, lp.inner_single_left, vecHardyTaylorCoeff_apply,
    HilbertBasis.repr_apply_apply]

private lemma orthonormal_unilateralOrbit_vecUnilateralShift (J : Type*) [DecidableEq J] :
    Orthonormal ℂ (unilateralOrbit (vecUnilateralShift J) (vecHardyStdBasis (J := J))) := by
  refine ⟨fun ⟨n, j⟩ ↦ ?_, fun ⟨n₁, j₁⟩ ⟨n₂, j₂⟩ hne ↦ ?_⟩
  · rw [unilateralOrbit_apply, vecUnilateralShift_pow_vecHardyStdBasis,
      lp.norm_single (by norm_num : (0 : ℝ≥0∞) < 2)]
    exact TauCeti.hardyBasis.orthonormal.1 n
  · dsimp only
    rw [unilateralOrbit_apply, unilateralOrbit_apply, vecUnilateralShift_pow_vecHardyStdBasis,
      vecUnilateralShift_pow_vecHardyStdBasis, lp.inner_single_left]
    by_cases hj : j₁ = j₂
    · subst hj
      rw [lp.single_apply_self]
      exact TauCeti.hardyBasis.orthonormal.2 fun hn ↦ hne (Prod.ext hn rfl)
    · rw [lp.single_apply_ne (E := fun _ : J ↦ TauCeti.HardySpace) 2 j₂ (TauCeti.hardyBasis n₂) hj,
        inner_zero_right]

private lemma orthogonal_span_unilateralOrbit_vecUnilateralShift_eq_bot
    (J : Type*) [DecidableEq J] :
    (Submodule.span ℂ
      (Set.range (unilateralOrbit (vecUnilateralShift J) (vecHardyStdBasis (J := J)))))ᗮ = ⊥ := by
  rw [eq_bot_iff]
  intro g hg
  rw [Submodule.mem_bot]
  ext1; ext1 j
  apply TauCeti.hardyBasis.repr.injective
  ext1; ext1 n
  change TauCeti.hardyBasis.repr (g j) n = TauCeti.hardyBasis.repr (0 : TauCeti.HardySpace) n
  rw [map_zero, lp.coeFn_zero, Pi.zero_apply, ← vecHardyTaylorCoeff_apply,
    ← inner_vecUnilateralShift_pow_vecHardyStdBasis, ← unilateralOrbit_apply]
  exact (Submodule.mem_orthogonal _ g).mp hg _ (Submodule.subset_span ⟨(n, j), rfl⟩)

/-- The unilateral shift orbit $\{S^n e_j : n \in \mathbb{N}, j \in J\}$ forms an orthonormal
Hilbert basis of $H^2(\mathbb{T}, \ell^2(J))$. -/
noncomputable def vecHardyOrbitBasis (J : Type*) [DecidableEq J] :
    HilbertBasis (ℕ × J) ℂ (VecHardySpace J) :=
  HilbertBasis.mkOfOrthogonalEqBot
    (orthonormal_unilateralOrbit_vecUnilateralShift J)
    (orthogonal_span_unilateralOrbit_vecUnilateralShift_eq_bot J)

@[simp]
theorem coe_vecHardyOrbitBasis (J : Type*) [DecidableEq J] :
    ⇑(vecHardyOrbitBasis J) =
      unilateralOrbit (vecUnilateralShift J) (vecHardyStdBasis (J := J)) := by
  rw [vecHardyOrbitBasis, HilbertBasis.coe_mkOfOrthogonalEqBot]

@[simp]
theorem vecHardyOrbitBasis_apply {J : Type*} [DecidableEq J] (p : ℕ × J) :
    vecHardyOrbitBasis J p = (vecUnilateralShift J ^ p.1) (vecHardyStdBasis p.2) := by
  rw [coe_vecHardyOrbitBasis, unilateralOrbit_apply]

@[simp]
theorem vecHardyOrbitBasis_repr_apply {J : Type*} [DecidableEq J]
    (g : VecHardySpace J) (p : ℕ × J) :
    (vecHardyOrbitBasis J).repr g p = vecHardyTaylorCoeff g p.1 p.2 := by
  rw [HilbertBasis.repr_apply_apply, vecHardyOrbitBasis_apply,
    inner_vecUnilateralShift_pow_vecHardyStdBasis]

private lemma norm_vecHardyTaylorCoeff_sq {J : Type*} (g : VecHardySpace J) (n : ℕ) :
    ‖vecHardyTaylorCoeff g n‖ ^ 2 = ∑' j : J, ‖vecHardyTaylorCoeff g n j‖ ^ 2 := by
  have h := lp.norm_rpow_eq_tsum (p := 2) (by norm_num : (0 : ℝ) < (2 : ℝ≥0∞).toReal)
    (vecHardyTaylorCoeff g n)
  rw [ENNReal.toReal_ofNat, Real.rpow_two] at h
  simpa only [Real.rpow_two] using h

/-- **Equation `(2.1)` (`writes-as`)**: for any $g \in H^2(\mathbb{T}, \ell^2(J))$ with Taylor
coefficients $a_n = \mathrm{vecHardyTaylorCoeff}\, g\, n \in \ell^2(J)$, the series
$\sum_{n \ge 0} \|a_n\|_{\ell^2(J)}^2$ is summable and equals $\|g\|^2$. -/
theorem vecHardy_norm_sq_eq_tsum_taylorCoeff {J : Type*} (g : VecHardySpace J) :
    Summable (fun n : ℕ ↦ ‖vecHardyTaylorCoeff g n‖ ^ 2) ∧
      ‖g‖ ^ 2 = ∑' n : ℕ, ‖vecHardyTaylorCoeff g n‖ ^ 2 := by
  classical
  let c : lp (fun _ : ℕ × J ↦ ℂ) 2 := (vecHardyOrbitBasis J).repr g
  have hc_sum : Summable (fun p : ℕ × J ↦ ‖c p‖ ^ 2) := by
    simpa only [ENNReal.toReal_ofNat, Real.rpow_two] using
      (lp.memℓp c).summable (by norm_num : (0 : ℝ) < (2 : ℝ≥0∞).toReal)
  have hc_tsum : (∑' p : ℕ × J, ‖c p‖ ^ 2) = ‖g‖ ^ 2 := by
    have h := lp.norm_rpow_eq_tsum (p := 2) (by norm_num : (0 : ℝ) < (2 : ℝ≥0∞).toReal) c
    rw [ENNReal.toReal_ofNat, Real.rpow_two, LinearIsometryEquiv.norm_map] at h
    simpa only [Real.rpow_two] using h.symm
  have hc_eq : ∀ n j, ‖c (n, j)‖ ^ 2 = ‖vecHardyTaylorCoeff g n j‖ ^ 2 := fun n j ↦ by
    simp [c]
  have hprod := (summable_prod_of_nonneg (f := fun p : ℕ × J ↦ ‖c p‖ ^ 2)
    (fun _ ↦ sq_nonneg _)).mp hc_sum
  have hsum_n : Summable (fun n : ℕ ↦ ‖vecHardyTaylorCoeff g n‖ ^ 2) := by
    refine hprod.2.congr fun n ↦ ?_
    rw [norm_vecHardyTaylorCoeff_sq]
    exact tsum_congr fun j ↦ hc_eq n j
  refine ⟨hsum_n, ?_⟩
  rw [← hc_tsum, hc_sum.tsum_prod' hprod.1]
  refine tsum_congr fun n ↦ ?_
  rw [norm_vecHardyTaylorCoeff_sq]
  exact tsum_congr fun j ↦ hc_eq n j

/-- Summability of the Taylor-coefficient squared norms $\sum_{n \ge 0} \|a_n\|_{\ell^2(J)}^2$. -/
theorem summable_vecHardyTaylorCoeff_norm_sq {J : Type*} (g : VecHardySpace J) :
    Summable (fun n : ℕ ↦ ‖vecHardyTaylorCoeff g n‖ ^ 2) :=
  (vecHardy_norm_sq_eq_tsum_taylorCoeff g).1

/-! ### Coinvariant Subspaces and Compressed Shift Orbits -/

theorem IsVecShiftCoinvariant.isClosed {J : Type*} {K : Submodule ℂ (VecHardySpace J)}
    (hK : IsVecShiftCoinvariant K) : IsClosed (K : Set (VecHardySpace J)) :=
  (isVecShiftCoinvariant_iff.mp hK).1

theorem IsVecShiftCoinvariant.mem_orthogonal {J : Type*} {K : Submodule ℂ (VecHardySpace J)}
    (hK : IsVecShiftCoinvariant K) {x : VecHardySpace J} (hx : x ∈ Kᗮ) :
    vecUnilateralShift J x ∈ Kᗮ :=
  (isVecShiftCoinvariant_iff.mp hK).2 x hx

/-- A closed subspace $K \subset H^2(\mathbb{T}, \ell^2(J))$ is $S$-coinvariant iff $K$ is
$S^*$-invariant. -/
theorem isVecShiftCoinvariant_iff_adjoint_invariant {J : Type*}
    {K : Submodule ℂ (VecHardySpace J)} (hK : IsClosed (K : Set (VecHardySpace J))) :
    IsVecShiftCoinvariant K ↔
      ∀ x ∈ K, (vecUnilateralShift J).adjoint x ∈ K := by
  have : CompleteSpace K := hK.completeSpace_coe
  rw [isVecShiftCoinvariant_iff]
  refine ⟨fun ⟨_, hinv⟩ x hx ↦ ?_, fun hadj ↦ ⟨hK, fun y hy ↦ ?_⟩⟩
  · rw [← Submodule.orthogonal_orthogonal K, Submodule.mem_orthogonal]
    intro y hy
    rw [ContinuousLinearMap.adjoint_inner_right]
    exact inner_eq_zero_symm.mp ((Submodule.mem_orthogonal K _).mp (hinv y hy) x hx)
  · rw [Submodule.mem_orthogonal] at hy ⊢
    intro x hx
    rw [← ContinuousLinearMap.adjoint_inner_left]
    exact hy _ (hadj x hx)

private lemma starProjection_vecUnilateralShift_starProjection {J : Type*}
    {K : Submodule ℂ (VecHardySpace J)} [K.HasOrthogonalProjection]
    (hK : IsVecShiftCoinvariant K) (x : VecHardySpace J) :
    K.starProjection (vecUnilateralShift J (K.starProjection x)) =
      K.starProjection (vecUnilateralShift J x) := by
  have horth : vecUnilateralShift J (x - K.starProjection x) ∈ Kᗮ :=
    hK.mem_orthogonal (Submodule.sub_starProjection_mem_orthogonal x)
  have hzero : K.starProjection (vecUnilateralShift J (x - K.starProjection x)) = 0 :=
    (Submodule.starProjection_apply_eq_zero_iff K).mpr horth
  rw [map_sub, map_sub, sub_eq_zero] at hzero
  exact hzero.symm

/-- If $K \subset H^2(\mathbb{T}, \ell^2(J))$ is $S$-coinvariant, then
$S_K^n (P_K x) = P_K (S^n x)$ for all $n \in \mathbb{N}$ and
$x \in H^2(\mathbb{T}, \ell^2(J))$. -/
theorem compressedVecShift_pow_starProjection {J : Type*}
    {K : Submodule ℂ (VecHardySpace J)} [K.HasOrthogonalProjection]
    (hK : IsVecShiftCoinvariant K) (n : ℕ) (x : VecHardySpace J) :
    ((compressedVecShift K ^ n) (K.orthogonalProjectionOnto x) : VecHardySpace J) =
      K.starProjection ((vecUnilateralShift J ^ n) x) := by
  induction n with
  | zero => simp
  | succ m ih =>
    rw [pow_succ', mul_apply_eq_comp,
      coe_compressedVecShift_apply, ih,
      starProjection_vecUnilateralShift_starProjection hK, pow_succ',
      mul_apply_eq_comp]

/-- For an $S$-coinvariant subspace $K$ and $x \in K$, $S_K^n x = P_K (S^n x)$. -/
theorem coe_compressedVecShift_pow_apply {J : Type*}
    {K : Submodule ℂ (VecHardySpace J)} [K.HasOrthogonalProjection]
    (hK : IsVecShiftCoinvariant K) (n : ℕ) (x : K) :
    ((compressedVecShift K ^ n) x : VecHardySpace J) =
      K.starProjection ((vecUnilateralShift J ^ n) (x : VecHardySpace J)) := by
  have hx : K.orthogonalProjectionOnto (x : VecHardySpace J) = x := by
    apply Subtype.ext
    rw [Submodule.coe_orthogonalProjectionOnto_apply, Submodule.starProjection_eq_self_iff]
    exact x.property
  simpa only [hx] using compressedVecShift_pow_starProjection hK n (x : VecHardySpace J)

/-- For any $S$-coinvariant subspace $K \subset H^2(\mathbb{T}, \ell^2(J))$, the compressed shift
orbit $\{S_K^n (P_K e_j) : n \in \mathbb{N}, j \in J\}$ is a Parseval frame for $K$. -/
theorem unilateralOrbit_compressedVecShift_isParsevalFrame {J : Type*} [DecidableEq J]
    {K : Submodule ℂ (VecHardySpace J)} [K.HasOrthogonalProjection]
    (hK : IsVecShiftCoinvariant K) :
    IsParsevalFrame ℂ
      (unilateralOrbit (compressedVecShift K)
        (fun j : J ↦ K.orthogonalProjectionOnto (vecHardyStdBasis j))) := by
  have hbasis := (vecHardyOrbitBasis J).isParsevalFrame
  rw [isParsevalFrame_iff, isHilbertFrame_iff] at hbasis ⊢
  refine ⟨zero_lt_one, le_rfl, fun x ↦ ?_⟩
  have hinner : ∀ p : ℕ × J,
      ⟪unilateralOrbit (compressedVecShift K)
        (fun j : J ↦ K.orthogonalProjectionOnto (vecHardyStdBasis j)) p, x⟫_ℂ =
        ⟪vecHardyOrbitBasis J p, (x : VecHardySpace J)⟫_ℂ := fun ⟨n, j⟩ ↦ by
    rw [unilateralOrbit_apply, Submodule.coe_inner, compressedVecShift_pow_starProjection hK,
      vecHardyOrbitBasis_apply]
    have horth := (Submodule.mem_orthogonal K _).mp
      (Submodule.sub_starProjection_mem_orthogonal
        ((vecUnilateralShift J ^ n) (vecHardyStdBasis j))) (x : VecHardySpace J) x.property
    rw [inner_sub_right, sub_eq_zero] at horth
    exact (inner_conj_symm _ _).symm.trans ((congrArg (starRingEnd ℂ) horth).symm.trans
      (inner_conj_symm _ _))
  simp_rw [hinner]
  exact hbasis.2.2 (x : VecHardySpace J)

/-! ### Proposition 2.2 (`prop`): Similarity Invariance of Unilateral Orbit Frames -/

private lemma exists_isHilbertFrame_map_continuousLinearEquiv_iff
    {H₀ H ι : Type*} [NormedAddCommGroup H₀] [InnerProductSpace ℂ H₀] [CompleteSpace H₀]
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (V : H₀ ≃L[ℂ] H) (v : ι → H) :
    (∃ A B : ℝ, IsHilbertFrame ℂ (fun i ↦ V.symm (v i)) A B) ↔
      (∃ A B : ℝ, IsHilbertFrame ℂ v A B) := by
  rw [isHilbertFrame_iff_synthesis_surjective, isHilbertFrame_iff_synthesis_surjective]
  refine ⟨fun ⟨hsum, hsurj⟩ ↦ ⟨fun c ↦ ?_, fun x ↦ ?_⟩,
    fun ⟨hsum, hsurj⟩ ↦ ⟨fun c ↦ ?_, fun y ↦ ?_⟩⟩
  · obtain ⟨y, hy⟩ := hsum c
    refine ⟨V y, ?_⟩
    simpa [ContinuousLinearEquiv.apply_symm_apply] using hy.mapL (V : H₀ →L[ℂ] H)
  · obtain ⟨c, hc⟩ := hsurj (V.symm x)
    refine ⟨c, ?_⟩
    simpa [ContinuousLinearEquiv.apply_symm_apply] using hc.mapL (V : H₀ →L[ℂ] H)
  · obtain ⟨x, hx⟩ := hsum c
    exact ⟨V.symm x, by simpa using hx.mapL (V.symm : H →L[ℂ] H₀)⟩
  · obtain ⟨c, hc⟩ := hsurj (V y)
    refine ⟨c, ?_⟩
    simpa [ContinuousLinearEquiv.symm_apply_apply] using hc.mapL (V.symm : H →L[ℂ] H₀)

private lemma conj_continuousLinearEquiv_pow_apply
    {H₀ H : Type*} [NormedAddCommGroup H₀] [NormedSpace ℂ H₀]
    [NormedAddCommGroup H] [NormedSpace ℂ H]
    (V : H₀ ≃L[ℂ] H) (T : H →L[ℂ] H) (n : ℕ) (x : H₀) :
    ((V.symm.toContinuousLinearMap ∘L T ∘L V.toContinuousLinearMap) ^ n) x =
      V.symm ((T ^ n) (V x)) := by
  induction n with
  | zero => simp
  | succ m ih =>
    rw [pow_succ', mul_apply_eq_comp, ih,
      ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply,
      ContinuousLinearEquiv.coe_coe, ContinuousLinearEquiv.coe_coe,
      ContinuousLinearEquiv.apply_symm_apply, pow_succ', mul_apply_eq_comp]

/-- **Proposition 2.2 (`prop`)**: if $V : H_0 \simeqL[\mathbb{C}] H$ is an invertible bounded
linear operator, $T \in \mathcal{L}(H)$, and $f : J \to H$, then $\{T^n f_j\}$ is a frame for $H$
if and only if $\{(V^{-1} T V)^n (V^{-1} f_j)\}$ is a frame for $H_0$. -/
theorem unilateralOrbit_isHilbertFrame_conj_iff
    {H₀ H J : Type*} [NormedAddCommGroup H₀] [InnerProductSpace ℂ H₀] [CompleteSpace H₀]
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (V : H₀ ≃L[ℂ] H) (T : H →L[ℂ] H) (f : J → H) :
    (∃ A B : ℝ, IsHilbertFrame ℂ (unilateralOrbit T f) A B) ↔
      (∃ A B : ℝ, IsHilbertFrame ℂ
        (unilateralOrbit (V.symm.toContinuousLinearMap ∘L T ∘L V.toContinuousLinearMap)
          (fun j ↦ V.symm (f j))) A B) := by
  have horbit :
      unilateralOrbit (V.symm.toContinuousLinearMap ∘L T ∘L V.toContinuousLinearMap)
        (fun j ↦ V.symm (f j)) = fun p : ℕ × J ↦ V.symm (unilateralOrbit T f p) := by
    ext ⟨n, j⟩
    rw [unilateralOrbit_apply, conj_continuousLinearEquiv_pow_apply,
      ContinuousLinearEquiv.apply_symm_apply, unilateralOrbit_apply]
  rw [horbit, exists_isHilbertFrame_map_continuousLinearEquiv_iff]

/-! ### Theorem 2.1 (`thebeginnig`) and Corollary 2.3 (`coro1`) -/

/-- The bounded synthesis operator $W : H^2(\mathbb{T}, \ell^2(J)) \toL[\mathbb{C}] H$ associated
to a Bessel unilateral orbit $\{T^n f_j : n \in \mathbb{N}, j \in J\}$. -/
noncomputable def unilateralOrbitSynthesisCLM
    {H J : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    [DecidableEq J] {T : H →L[ℂ] H} {f : J → H} {B : ℝ}
    (hv : IsBesselFamily ℂ (unilateralOrbit T f) B) :
    VecHardySpace J →L[ℂ] H :=
  hv.synthesisCLM.comp (vecHardyOrbitBasis J).repr.toLinearIsometry.toContinuousLinearMap

/-- **Equation `(2.3)` (`w-del-shift`)**: $W(S^n e_j) = T^n f_j$ for all
$n \in \mathbb{N}$ and $j \in J$. -/
theorem unilateralOrbitSynthesisCLM_shift_pow_stdBasis
    {H J : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    [DecidableEq J] {T : H →L[ℂ] H} {f : J → H} {B : ℝ}
    (hv : IsBesselFamily ℂ (unilateralOrbit T f) B) (n : ℕ) (j : J) :
    unilateralOrbitSynthesisCLM hv ((vecUnilateralShift J ^ n) (vecHardyStdBasis j)) =
      (T ^ n) (f j) := by
  have hbasis : (vecUnilateralShift J ^ n) (vecHardyStdBasis j) = vecHardyOrbitBasis J (n, j) :=
    (vecHardyOrbitBasis_apply (n, j)).symm
  rw [hbasis]
  change hv.synthesisCLM ((vecHardyOrbitBasis J).repr (vecHardyOrbitBasis J (n, j))) =
    (T ^ n) (f j)
  rw [HilbertBasis.repr_self, hv.synthesisCLM_single, one_smul, unilateralOrbit_apply]

/-- Intertwining relation $T \circ W = W \circ S$ for the unilateral orbit synthesis
operator $W$. -/
theorem comp_unilateralOrbitSynthesisCLM_eq
    {H J : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    [DecidableEq J] {T : H →L[ℂ] H} {f : J → H} {B : ℝ}
    (hv : IsBesselFamily ℂ (unilateralOrbit T f) B) :
    T.comp (unilateralOrbitSynthesisCLM hv) =
      (unilateralOrbitSynthesisCLM hv).comp (vecUnilateralShift J) := by
  apply ContinuousLinearMap.ext
  intro g
  have hrepr := (vecHardyOrbitBasis J).hasSum_repr g
  have h1 := hrepr.mapL (T.comp (unilateralOrbitSynthesisCLM hv))
  have h2 := hrepr.mapL ((unilateralOrbitSynthesisCLM hv).comp (vecUnilateralShift J))
  have hbasis_eq : ∀ p : ℕ × J,
      (T.comp (unilateralOrbitSynthesisCLM hv)) (vecHardyOrbitBasis J p) =
        ((unilateralOrbitSynthesisCLM hv).comp (vecUnilateralShift J))
          (vecHardyOrbitBasis J p) := fun ⟨n, j⟩ ↦ by
    rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply,
      vecHardyOrbitBasis_apply, unilateralOrbitSynthesisCLM_shift_pow_stdBasis]
    have hshift :
        vecUnilateralShift J ((vecUnilateralShift J ^ n) (vecHardyStdBasis j)) =
          (vecUnilateralShift J ^ (n + 1)) (vecHardyStdBasis j) := by
      rw [pow_succ', mul_apply_eq_comp]
    rw [hshift, unilateralOrbitSynthesisCLM_shift_pow_stdBasis, pow_succ',
      mul_apply_eq_comp]
  have hterm :
      (fun p : ℕ × J ↦
        (T.comp (unilateralOrbitSynthesisCLM hv))
          ((vecHardyOrbitBasis J).repr g p • vecHardyOrbitBasis J p)) =
      (fun p : ℕ × J ↦
        ((unilateralOrbitSynthesisCLM hv).comp (vecUnilateralShift J))
          ((vecHardyOrbitBasis J).repr g p • vecHardyOrbitBasis J p)) := by
    ext p
    rw [ContinuousLinearMap.map_smul, ContinuousLinearMap.map_smul, hbasis_eq p]
  rw [hterm] at h1
  exact h1.unique h2

/-- The kernel $\ker W$ of the synthesis operator $W$ is $S$-invariant. -/
theorem vecUnilateralShift_mem_ker_unilateralOrbitSynthesisCLM
    {H J : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    [DecidableEq J] {T : H →L[ℂ] H} {f : J → H} {B : ℝ}
    (hv : IsBesselFamily ℂ (unilateralOrbit T f) B) {x : VecHardySpace J}
    (hx : x ∈ LinearMap.ker (unilateralOrbitSynthesisCLM hv).toLinearMap) :
    vecUnilateralShift J x ∈ LinearMap.ker (unilateralOrbitSynthesisCLM hv).toLinearMap := by
  change unilateralOrbitSynthesisCLM hv x = 0 at hx
  change ((unilateralOrbitSynthesisCLM hv).comp (vecUnilateralShift J)) x = 0
  rw [← comp_unilateralOrbitSynthesisCLM_eq, ContinuousLinearMap.comp_apply, hx, map_zero]

/-- The orthogonal complement $K := (\ker W)^\perp$ is $S$-coinvariant. -/
theorem isVecShiftCoinvariant_ker_orthogonal_unilateralOrbitSynthesisCLM
    {H J : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    [DecidableEq J] {T : H →L[ℂ] H} {f : J → H} {B : ℝ}
    (hv : IsBesselFamily ℂ (unilateralOrbit T f) B) :
    IsVecShiftCoinvariant (LinearMap.ker (unilateralOrbitSynthesisCLM hv).toLinearMap)ᗮ := by
  set N := LinearMap.ker (unilateralOrbitSynthesisCLM hv).toLinearMap
  have hN_closed : IsClosed (N : Set (VecHardySpace J)) :=
    ContinuousLinearMap.isClosed_ker (unilateralOrbitSynthesisCLM hv)
  have : CompleteSpace N := hN_closed.completeSpace_coe
  refine isVecShiftCoinvariant_iff.mpr ⟨Submodule.isClosed_orthogonal N, fun x hx ↦ ?_⟩
  rw [Submodule.orthogonal_orthogonal N] at hx ⊢
  exact vecUnilateralShift_mem_ker_unilateralOrbitSynthesisCLM hv hx

private lemma unilateralOrbitSynthesisCLM_starProjection_ker_orthogonal
    {H J : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    [DecidableEq J] {T : H →L[ℂ] H} {f : J → H} {B : ℝ}
    (hv : IsBesselFamily ℂ (unilateralOrbit T f) B) (g : VecHardySpace J) :
    let K := (LinearMap.ker (unilateralOrbitSynthesisCLM hv).toLinearMap)ᗮ
    have : CompleteSpace K := (Submodule.isClosed_orthogonal _).completeSpace_coe
    unilateralOrbitSynthesisCLM hv (K.starProjection g) = unilateralOrbitSynthesisCLM hv g := by
  intro K
  have : CompleteSpace K := (Submodule.isClosed_orthogonal _).completeSpace_coe
  set N := LinearMap.ker (unilateralOrbitSynthesisCLM hv).toLinearMap
  have hN_closed : IsClosed (N : Set (VecHardySpace J)) :=
    ContinuousLinearMap.isClosed_ker (unilateralOrbitSynthesisCLM hv)
  have : CompleteSpace N := hN_closed.completeSpace_coe
  have hdiff : g - K.starProjection g ∈ N := by
    rw [← Submodule.orthogonal_orthogonal N]
    exact Submodule.sub_starProjection_mem_orthogonal g
  have hzero : unilateralOrbitSynthesisCLM hv (g - K.starProjection g) = 0 := hdiff
  rw [map_sub, sub_eq_zero] at hzero
  exact hzero.symm

/-- For an $(A, B)$-Hilbert frame $\{T^n f_j\}$, the restriction $W|_K : K \simeqL[\mathbb{C}] H$
of the synthesis operator $W$ to $K := (\ker W)^\perp$ is a continuous linear equivalence. -/
noncomputable def unilateralOrbitModelEquiv
    {H J : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    [DecidableEq J] {T : H →L[ℂ] H} {f : J → H} {A B : ℝ}
    (hf : IsHilbertFrame ℂ (unilateralOrbit T f) A B) :
    (LinearMap.ker (unilateralOrbitSynthesisCLM hf.isBesselFamily).toLinearMap)ᗮ ≃L[ℂ] H := by
  set W := unilateralOrbitSynthesisCLM hf.isBesselFamily
  set N := LinearMap.ker W.toLinearMap
  set K := Nᗮ
  have : CompleteSpace K := (Submodule.isClosed_orthogonal N).completeSpace_coe
  refine ContinuousLinearEquiv.ofBijective (W.comp K.subtypeL) ?_ ?_
  · rw [Submodule.eq_bot_iff]
    intro x hx
    apply Subtype.ext
    have hmem : (x : VecHardySpace J) ∈ N ⊓ K := ⟨hx, x.property⟩
    rw [Submodule.inf_orthogonal_eq_bot, Submodule.mem_bot] at hmem
    exact hmem
  · rw [LinearMap.range_eq_top]
    intro y
    have hsurj :=
      hf.isBesselFamily.exists_isHilbertFrame_iff_surjective_synthesisCLM.mp ⟨A, B, hf⟩
    obtain ⟨c, hc⟩ := hsurj y
    let g : VecHardySpace J := (vecHardyOrbitBasis J).repr.symm c
    have hWg : W g = y := by
      change hf.isBesselFamily.synthesisCLM ((vecHardyOrbitBasis J).repr g) = y
      simpa [g] using hc
    refine ⟨K.orthogonalProjectionOnto g, ?_⟩
    change W (K.starProjection g) = y
    rw [unilateralOrbitSynthesisCLM_starProjection_ker_orthogonal, hWg]

@[simp]
theorem unilateralOrbitModelEquiv_apply
    {H J : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    [DecidableEq J] {T : H →L[ℂ] H} {f : J → H} {A B : ℝ}
    (hf : IsHilbertFrame ℂ (unilateralOrbit T f) A B)
    (x : (LinearMap.ker (unilateralOrbitSynthesisCLM hf.isBesselFamily).toLinearMap)ᗮ) :
    unilateralOrbitModelEquiv hf x =
      unilateralOrbitSynthesisCLM hf.isBesselFamily (x : VecHardySpace J) := by rfl

/-- The model equivalence $V = W|_K$ maps $P_K e_j$ to $f_j$ for every $j \in J$. -/
theorem unilateralOrbitModelEquiv_proj_stdBasis
    {H J : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    [DecidableEq J] {T : H →L[ℂ] H} {f : J → H} {A B : ℝ}
    (hf : IsHilbertFrame ℂ (unilateralOrbit T f) A B) (j : J) :
    let K := (LinearMap.ker (unilateralOrbitSynthesisCLM hf.isBesselFamily).toLinearMap)ᗮ
    have : CompleteSpace K := (Submodule.isClosed_orthogonal _).completeSpace_coe
    unilateralOrbitModelEquiv hf (K.orthogonalProjectionOnto (vecHardyStdBasis j)) = f j := by
  intro K
  have : CompleteSpace K := (Submodule.isClosed_orthogonal _).completeSpace_coe
  rw [unilateralOrbitModelEquiv_apply, Submodule.coe_orthogonalProjectionOnto_apply,
    unilateralOrbitSynthesisCLM_starProjection_ker_orthogonal]
  simpa using unilateralOrbitSynthesisCLM_shift_pow_stdBasis hf.isBesselFamily 0 j

/-- The commutative diagram $(W|_K)^{-1} T W|_K = S_K$ on $K := (\ker W)^\perp$. -/
theorem unilateralOrbitModelEquiv_conj
    {H J : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    [DecidableEq J] {T : H →L[ℂ] H} {f : J → H} {A B : ℝ}
    (hf : IsHilbertFrame ℂ (unilateralOrbit T f) A B) :
    let K := (LinearMap.ker (unilateralOrbitSynthesisCLM hf.isBesselFamily).toLinearMap)ᗮ
    have : CompleteSpace K := (Submodule.isClosed_orthogonal _).completeSpace_coe
    (unilateralOrbitModelEquiv hf).symm.toContinuousLinearMap ∘L T ∘L
      (unilateralOrbitModelEquiv hf).toContinuousLinearMap = compressedVecShift K := by
  intro K
  have : CompleteSpace K := (Submodule.isClosed_orthogonal _).completeSpace_coe
  apply ContinuousLinearMap.ext
  intro x
  apply (unilateralOrbitModelEquiv hf).injective
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe,
    ContinuousLinearEquiv.apply_symm_apply, unilateralOrbitModelEquiv_apply,
    coe_compressedVecShift_apply]
  rw [unilateralOrbitSynthesisCLM_starProjection_ker_orthogonal]
  exact DFunLike.congr_fun (comp_unilateralOrbitSynthesisCLM_eq hf.isBesselFamily)
    (x : VecHardySpace J)

/-- **Theorem 2.1 (`thebeginnig`)**: $\{T^n f_j : n \in \mathbb{N}, j \in J\}$ is a frame for $H$
if and only if there exist an $S$-coinvariant subspace $K \subset H^2(\mathbb{T}, \ell^2(J))$ and
an invertible bounded linear operator $V : K \simeqL[\mathbb{C}] H$ such that $V^{-1} T V = S_K$
and $V(P_K e_j) = f_j$ for all $j \in J$. -/
theorem unilateralOrbit_isHilbertFrame_iff
    {H J : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    [DecidableEq J] (T : H →L[ℂ] H) (f : J → H) :
    (∃ A B : ℝ, IsHilbertFrame ℂ (unilateralOrbit T f) A B) ↔
      ∃ (K : Submodule ℂ (VecHardySpace J)) (hK : IsVecShiftCoinvariant K)
        (V : K ≃L[ℂ] H),
        have : CompleteSpace K := hK.isClosed.completeSpace_coe
        V.symm.toContinuousLinearMap ∘L T ∘L V.toContinuousLinearMap =
          compressedVecShift K ∧
          ∀ j : J, V (K.orthogonalProjectionOnto (vecHardyStdBasis j)) = f j := by
  refine ⟨fun ⟨A, B, hf⟩ ↦ ?_, fun ⟨K, hK, V, hconj, hVj⟩ ↦ ?_⟩
  · refine ⟨(LinearMap.ker (unilateralOrbitSynthesisCLM hf.isBesselFamily).toLinearMap)ᗮ,
      isVecShiftCoinvariant_ker_orthogonal_unilateralOrbitSynthesisCLM hf.isBesselFamily,
      unilateralOrbitModelEquiv hf, unilateralOrbitModelEquiv_conj hf,
      unilateralOrbitModelEquiv_proj_stdBasis hf⟩
  · have : CompleteSpace K := hK.isClosed.completeSpace_coe
    rw [unilateralOrbit_isHilbertFrame_conj_iff (H₀ := K) V T f, hconj]
    have hsymm : (fun j : J ↦ V.symm (f j)) =
        fun j : J ↦ K.orthogonalProjectionOnto (vecHardyStdBasis j) := by
      ext j
      rw [← hVj j, ContinuousLinearEquiv.symm_apply_apply]
    rw [hsymm]
    exact ⟨1, 1, isParsevalFrame_iff.mp (unilateralOrbit_compressedVecShift_isParsevalFrame hK)⟩

/-- **Corollary 2.3 (`coro1`)**: $\{T^n f_j : n \in \mathbb{N}, j \in J\}$ is a frame for $H$ if
and only if there exist an $S$-coinvariant subspace $K \subset H^2(\mathbb{T}, \ell^2(J))$, a
family $\varphi : J \to K$, and an invertible operator $V : K \simeqL[\mathbb{C}] H$ such that
$\{S_K^n \varphi_j : n \in \mathbb{N}, j \in J\}$ is a frame for $K$, $V^{-1} T V = S_K$, and
$V(\varphi_j) = f_j$ for all $j \in J$. -/
theorem unilateralOrbit_isHilbertFrame_iff_exists_modelSpace_orbit_frame
    {H J : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (T : H →L[ℂ] H) (f : J → H) :
    (∃ A B : ℝ, IsHilbertFrame ℂ (unilateralOrbit T f) A B) ↔
      ∃ (K : Submodule ℂ (VecHardySpace J)) (hK : IsVecShiftCoinvariant K)
        (φ : J → K) (V : K ≃L[ℂ] H),
        have : CompleteSpace K := hK.isClosed.completeSpace_coe
        (∃ A B : ℝ, IsHilbertFrame ℂ (unilateralOrbit (compressedVecShift K) φ) A B) ∧
          V.symm.toContinuousLinearMap ∘L T ∘L V.toContinuousLinearMap =
            compressedVecShift K ∧
          ∀ j : J, V (φ j) = f j := by
  classical
  refine ⟨fun hframe ↦ ?_, fun ⟨K, hK, φ, V, hKframe, hconj, hVφ⟩ ↦ ?_⟩
  · obtain ⟨K, hK, V, hconj, hVj⟩ := (unilateralOrbit_isHilbertFrame_iff T f).mp hframe
    have : CompleteSpace K := hK.isClosed.completeSpace_coe
    refine ⟨K, hK, fun j ↦ K.orthogonalProjectionOnto (vecHardyStdBasis j), V,
      ⟨1, 1, isParsevalFrame_iff.mp (unilateralOrbit_compressedVecShift_isParsevalFrame hK)⟩,
      hconj, hVj⟩
  · have : CompleteSpace K := hK.isClosed.completeSpace_coe
    rw [unilateralOrbit_isHilbertFrame_conj_iff V T f, hconj]
    have hsymm : (fun j : J ↦ V.symm (f j)) = φ := by
      ext j
      rw [← hVφ j, ContinuousLinearEquiv.symm_apply_apply]
    rwa [hsymm]

end Papers.arxiv_2203_01301
