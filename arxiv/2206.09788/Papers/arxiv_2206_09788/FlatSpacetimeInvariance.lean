module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Marián Fecko, "Galilean and Carrollian
   Hodge star operators", arXiv:2206.09788 (v1), https://arxiv.org/abs/2206.09788, DOI:
   https://doi.org/10.1016/S0034-4877(24)00007-7. Original paper copyright (c) 2022 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2206_09788.SymmetryInvariance
public import Mathlib.Analysis.Complex.Trigonometric
import Papers.arxiv_2206_09788.FourHodgeFormulae
import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# Flat `(1 + n)`-Dimensional Minkowski, Galilei, and Carroll Spacetimes and Boost Invariance

Formalization of Sections 3.1–3.3 and 4.1 (, `\eqref{*gsquared}`,
`\eqref{tgalcarflat}`–`\eqref{rgalcarflat}`) of Fecko (2024): flat Galilei, Carroll, and Minkowski
spacetimes (`flatGalileanManifold`, `flatCarrollianManifold`, `flatMinkowskiHodgeStar`,
`flatMinkowskiHodgeStar_comp_self`) and Hodge-star invariance under translations, `SO(n)`
rotations, Galilean, Carrollian, and Lorentz boosts, with `(1 + 3)`-dimensional non-vacuity.
-/

public section
noncomputable section
namespace Papers.arxiv_2206_09788
open Bundle Module Set TauCeti
open scoped ContDiff Manifold Matrix Topology exteriorPower
section FlatSpacetimes

/-- Flat `(1 + n)`-dimensional spacetime `ℝ^{1+n}` modeled as `EuclideanSpace ℝ (Fin (n + 1))`. -/
abbrev FlatSpace (n : ℕ) := EuclideanSpace ℝ (Fin (n + 1))
/-- Smooth model with corners on `FlatSpace n`. -/
abbrev FlatModel (n : ℕ) := 𝓘(ℝ, FlatSpace n)
/-- Continuous linear automorphisms of `FlatSpace n`. -/
abbrev FlatCLE (n : ℕ) := FlatSpace n ≃L[ℝ] FlatSpace n
/-- Smooth self-diffeomorphisms of `FlatSpace n`. -/
abbrev FlatDiffeo (n : ℕ) := SelfDiffeo (FlatModel n) (FlatSpace n)

/-- Standard orientation on flat `(1 + n)`-dimensional spacetime. -/
@[expose] def flatOrientation (n : ℕ) :
    Manifold.Orientation (FlatModel n) (FlatSpace n) (Fin (n + 1)) :=
  Manifold.Orientation.model (I := FlatModel n)
    (EuclideanSpace.basisFun (Fin (n + 1)) ℝ).toBasis.orientation (by simp)
/-- Canonical coordinate basis `(∂_t, ∂_{x¹}, …, ∂_{xⁿ})` at `x` in flat spacetime. -/
@[expose] def flatBasis (n : ℕ) (x : FlatSpace n) :
    Basis (Fin (n + 1)) ℝ (TangentSpace (FlatModel n) x) :=
  (EuclideanSpace.basisFun (Fin (n + 1)) ℝ).toBasis
@[simp] theorem flatBasis_apply (n : ℕ) (x : FlatSpace n) (a : Fin (n + 1)) :
    flatBasis n x a = EuclideanSpace.single a 1 := EuclideanSpace.basisFun_apply (Fin (n + 1)) ℝ a
theorem flatBasis_orientation (n : ℕ) (x : FlatSpace n) :
    (flatBasis n x).orientation = (flatOrientation n).orientationAt x := by
  rw [flatOrientation, Manifold.Orientation.orientationAt_model]; rfl
/-- Smoothness of a constant trivialization-frame functional on flat spacetime. -/
lemma contMDiffAt_const_basisAt_model {n : ℕ} (F : Basis (Fin (n + 1)) ℝ (FlatSpace n) → ℝ)
    (x₀ : FlatSpace n) (b : Basis (Fin (n + 1)) ℝ (FlatSpace n)) :
    ContMDiffAt (FlatModel n) 𝓘(ℝ, ℝ) ∞ (fun y ↦ @dite ℝ
      (y ∈ (trivializationAt (FlatSpace n) (TangentSpace (FlatModel n)) x₀).baseSet)
      (Classical.propDecidable _)
      (fun hy ↦ F ((trivializationAt (FlatSpace n) (TangentSpace (FlatModel n)) x₀).basisAt b hy))
      (fun _ ↦ 0)) x₀ := by
  let e₀ := trivializationAt (FlatSpace n) (TangentSpace (FlatModel n)) x₀
  refine (contMDiffAt_const (c := F b)).congr_of_eventuallyEq ?_
  filter_upwards [e₀.open_baseSet.mem_nhds (FiberBundle.mem_baseSet_trivializationAt' x₀)]
    with y hy
  split_ifs with hy'
  · rw [show e₀.basisAt b hy' = b from by
      ext k; rw [TauCeti.Manifold.basisAt_apply, TangentBundle.symmL_model_space]; rfl]
  · exact absurd hy hy'
private lemma flat_basis_sum_delta {n : ℕ} (a b : Fin (n + 1)) :
    (∑ k : Fin n, (EuclideanSpace.single a (1 : ℝ)) k.succ *
      (EuclideanSpace.single b (1 : ℝ)) k.succ) = if a = b ∧ a ≠ 0 then 1 else 0 := by
  refine Fin.cases ?_ (fun i ↦ ?_) a <;> refine Fin.cases ?_ (fun j ↦ ?_) b <;>
    simp [EuclideanSpace.single, Fin.succ_ne_zero]
  by_cases hij : i = j; · subst hij; simp
  · simp [hij, Ne.symm hij]
/-- Clock one-form `ξ = dt` on flat `(1 + n)`-dimensional spacetime. -/
@[expose] def flatClockForm (n : ℕ) : SmoothForm (FlatModel n) (FlatSpace n) ℝ 1 :=
  SmoothForm.const (oneFormOfCovector (EuclideanSpace.proj (0 : Fin (n + 1))))
@[simp] theorem flatClockForm_apply (n : ℕ) (x : FlatSpace n)
    (v : Fin 1 → TangentSpace (FlatModel n) x) :
    (flatClockForm n).1 x v = EuclideanSpace.proj (0 : Fin (n + 1)) (v 0) := by
  rw [flatClockForm, SmoothForm.const_apply, oneFormOfCovector_apply]; rfl
/-- Flat spatial cometric `h(α, β) = ∑_{k=1}^n α(∂_{xᵏ}) β(∂_{xᵏ})`. -/
@[expose] def flatGalileanCometric (n : ℕ) :
    (FlatSpace n →L[ℝ] ℝ) →L[ℝ] (FlatSpace n →L[ℝ] ℝ) →L[ℝ] ℝ :=
  LinearMap.toContinuousLinearMap
    { toFun := fun α : FlatSpace n →L[ℝ] ℝ ↦ LinearMap.toContinuousLinearMap
        { toFun := fun β : FlatSpace n →L[ℝ] ℝ ↦
            ∑ k : Fin n, α (EuclideanSpace.single k.succ 1) * β (EuclideanSpace.single k.succ 1)
          map_add' := fun _ _ ↦ by simp [mul_add, Finset.sum_add_distrib]
          map_smul' := fun _ _ ↦ by simp [Finset.mul_sum, mul_left_comm] }
      map_add' := fun _ _ ↦ by ext; simp [add_mul, Finset.sum_add_distrib]
      map_smul' := fun _ _ ↦ by ext; simp [Finset.mul_sum, mul_assoc] }
@[simp] theorem flatGalileanCometric_apply (n : ℕ) (α β : FlatSpace n →L[ℝ] ℝ) :
    flatGalileanCometric n α β =
      ∑ k : Fin n, α (EuclideanSpace.single k.succ 1) * β (EuclideanSpace.single k.succ 1) := rfl
/-- Canonical flat `(1 + n)`-dimensional Galilei spacetime `(ℝ^{1+n}, dt, δ^{ij}, o_{std})`. -/
@[expose] def flatGalileanManifold (n : ℕ) :
    GalileanManifold (FlatModel n) (FlatSpace n) (flatOrientation n) where
  xi := flatClockForm n
  xi_ne_zero x h0 := by
    have h1 : (flatClockForm n).1 x ![EuclideanSpace.single 0 1] = 0 := by rw [h0]; rfl
    rw [flatClockForm_apply] at h1; simp [EuclideanSpace.proj, EuclideanSpace.single] at h1
  h _ := flatGalileanCometric n
  h_symm _ α β := by
    let α' : FlatSpace n →L[ℝ] ℝ := α; let β' : FlatSpace n →L[ℝ] ℝ := β
    change flatGalileanCometric n α' β' = flatGalileanCometric n β' α'
    rw [flatGalileanCometric_apply, flatGalileanCometric_apply]
    exact Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _
  h_smooth x₀ b i j := contMDiffAt_const_basisAt_model
    (fun bas ↦ flatGalileanCometric n (continuousDualBasis bas i) (continuousDualBasis bas j))
    x₀ b
  h_ker_xi x α := by
    let α' : FlatSpace n →L[ℝ] ℝ := α
    let ξx : TangentSpace (FlatModel n) x →L[ℝ] ℝ := covectorOfOneForm ((flatClockForm n).1 x)
    let ξx' : FlatSpace n →L[ℝ] ℝ := ξx
    change flatGalileanCometric n ξx' α' = 0; rw [flatGalileanCometric_apply]
    refine Finset.sum_eq_zero fun k _ ↦ ?_
    let ek : TangentSpace (FlatModel n) x := EuclideanSpace.single k.succ 1
    change ξx ek * α' (EuclideanSpace.single k.succ 1) = 0; dsimp only [ξx]
    rw [covectorOfOneForm_apply]
    change (flatClockForm n).1 x ![EuclideanSpace.single k.succ 1] * _ = 0
    rw [flatClockForm_apply]; simp [EuclideanSpace.proj, EuclideanSpace.single, Fin.succ_ne_zero]
  exists_adaptedBasis x := by
    refine ⟨flatBasis n x, flatBasis_orientation n x, fun a ↦ by
      rw [flatClockForm_apply, flatBasis_apply]
      simp [EuclideanSpace.proj, EuclideanSpace.single, eq_comm], fun a b ↦ ?_⟩
    have hdual (c : Fin (n + 1)) (k : Fin n) : continuousDualBasis (flatBasis n x) c
        (EuclideanSpace.single k.succ 1) = (EuclideanSpace.single c (1 : ℝ)) k.succ := by
      rw [← flatBasis_apply n x k.succ, continuousDualBasis_apply, Basis.repr_self,
        Finsupp.single_apply]; simp [EuclideanSpace.single, eq_comm]
    change ∑ k : Fin n, continuousDualBasis (flatBasis n x) a (EuclideanSpace.single k.succ 1) *
      continuousDualBasis (flatBasis n x) b (EuclideanSpace.single k.succ 1) = _
    simp_rw [hdual]; exact flat_basis_sum_delta a b
@[simp] theorem flatGalileanManifold_xi (n : ℕ) : (flatGalileanManifold n).xi = flatClockForm n :=
  rfl
@[simp] theorem flatGalileanManifold_h (n : ℕ) (x : FlatSpace n) :
    (flatGalileanManifold n).h x = flatGalileanCometric n := rfl
/-- `flatBasis n x` is Galilean-adapted on `flatGalileanManifold n`. -/
theorem flatBasis_galileanAdapted (n : ℕ) (x : FlatSpace n) :
    IsGalileanAdaptedBasisAt (flatGalileanManifold n).xi (flatGalileanManifold n).h
      (flatOrientation n) x (flatBasis n x) := by
  refine ⟨flatBasis_orientation n x, fun a ↦ by
    rw [flatGalileanManifold_xi, flatClockForm_apply, flatBasis_apply]
    simp [EuclideanSpace.proj, EuclideanSpace.single, eq_comm], fun a b ↦ ?_⟩
  have hdual (c : Fin (n + 1)) (k : Fin n) : continuousDualBasis (flatBasis n x) c
      (EuclideanSpace.single k.succ 1) = (EuclideanSpace.single c (1 : ℝ)) k.succ := by
    rw [← flatBasis_apply n x k.succ, continuousDualBasis_apply, Basis.repr_self,
      Finsupp.single_apply]; simp [EuclideanSpace.single, eq_comm]
  change ∑ k : Fin n, continuousDualBasis (flatBasis n x) a (EuclideanSpace.single k.succ 1) *
    continuousDualBasis (flatBasis n x) b (EuclideanSpace.single k.succ 1) = _
  simp_rw [hdual]; exact flat_basis_sum_delta a b

/-- Flat spatial metric `h̃(v, w) = ∑_{k=1}^n v^k w^k` on `EuclideanSpace ℝ (Fin (n + 1))`. -/
@[expose] def flatCarrollianMetric (n : ℕ) : FlatSpace n →L[ℝ] FlatSpace n →L[ℝ] ℝ :=
  LinearMap.toContinuousLinearMap
    { toFun := fun v : FlatSpace n ↦ LinearMap.toContinuousLinearMap
        { toFun := fun w : FlatSpace n ↦ ∑ k : Fin n, v k.succ * w k.succ
          map_add' := fun _ _ ↦ by simp [mul_add, Finset.sum_add_distrib]
          map_smul' := fun _ _ ↦ by simp [Finset.mul_sum, mul_left_comm] }
      map_add' := fun _ _ ↦ by ext; simp [add_mul, Finset.sum_add_distrib]
      map_smul' := fun _ _ ↦ by ext; simp [Finset.mul_sum, mul_assoc] }
@[simp] theorem flatCarrollianMetric_apply (n : ℕ) (v w : FlatSpace n) :
    flatCarrollianMetric n v w = ∑ k : Fin n, v k.succ * w k.succ := rfl

/-- Canonical flat `(1 + n)`-dimensional Carroll spacetime `(ℝ^{1+n}, ∂_t, δ_{ij}, o_{std})`. -/
@[expose] def flatCarrollianManifold (n : ℕ) :
    CarrollianManifold (FlatModel n) (FlatSpace n) (flatOrientation n) where
  xiTilde _ := EuclideanSpace.single (0 : Fin (n + 1)) 1
  xiTilde_smooth x := by
    refine contMDiffAt_totalSpace_iff.mpr ⟨contMDiffAt_id, ?_⟩
    let e₀ := trivializationAt (FlatSpace n) (TangentSpace (FlatModel n)) x
    refine (contMDiffAt_const
      (c := EuclideanSpace.single (0 : Fin (n + 1)) (1 : ℝ))).congr_of_eventuallyEq ?_
    filter_upwards [e₀.open_baseSet.mem_nhds (FiberBundle.mem_baseSet_trivializationAt' x)]
      with _ _; simp
  xiTilde_ne_zero _ h0 := by
    have h1 : (EuclideanSpace.single (0 : Fin (n + 1)) (1 : ℝ)) 0 = (0 : FlatSpace n) 0 :=
      congrFun (congrArg WithLp.ofLp h0) 0; simp [EuclideanSpace.single] at h1
  hTilde _ := flatCarrollianMetric n
  hTilde_symm _ v w := by
    let v' : FlatSpace n := v; let w' : FlatSpace n := w
    change flatCarrollianMetric n v' w' = flatCarrollianMetric n w' v'
    rw [flatCarrollianMetric_apply, flatCarrollianMetric_apply]
    exact Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _
  hTilde_smooth x₀ b i j :=
    contMDiffAt_const_basisAt_model (fun bas ↦ flatCarrollianMetric n (bas i) (bas j)) x₀ b
  hTilde_ker_xiTilde _ w := by
    let w' : FlatSpace n := w; change ∑ k : Fin n,
      (EuclideanSpace.single (0 : Fin (n + 1)) (1 : ℝ)) k.succ * w' k.succ = 0
    exact Finset.sum_eq_zero fun k _ ↦ by simp [EuclideanSpace.single, Fin.succ_ne_zero]
  exists_adaptedBasis x := by
    refine ⟨flatBasis n x, flatBasis_orientation n x, flatBasis_apply n x 0, fun a b ↦ ?_⟩
    change ∑ k : Fin n, EuclideanSpace.proj k.succ (flatBasis n x a) *
      EuclideanSpace.proj k.succ (flatBasis n x b) = if a = b ∧ a ≠ 0 then 1 else 0
    simp_rw [flatBasis_apply]; exact flat_basis_sum_delta a b
@[simp] theorem flatCarrollianManifold_xiTilde (n : ℕ) (x : FlatSpace n) :
    (flatCarrollianManifold n).xiTilde x = EuclideanSpace.single (0 : Fin (n + 1)) 1 := rfl
@[simp] theorem flatCarrollianManifold_hTilde (n : ℕ) (x : FlatSpace n) :
    (flatCarrollianManifold n).hTilde x = flatCarrollianMetric n := rfl
/-- `flatBasis n x` is Carrollian-adapted on `flatCarrollianManifold n`. -/
theorem flatBasis_carrollianAdapted (n : ℕ) (x : FlatSpace n) :
    IsCarrollianAdaptedBasisAt (flatCarrollianManifold n).xiTilde (flatCarrollianManifold n).hTilde
      (flatOrientation n) x (flatBasis n x) := by
  refine ⟨flatBasis_orientation n x, flatBasis_apply n x 0, fun a b ↦ ?_⟩
  change ∑ k : Fin n, EuclideanSpace.proj k.succ (flatBasis n x a) *
    EuclideanSpace.proj k.succ (flatBasis n x b) = if a = b ∧ a ≠ 0 then 1 else 0
  simp_rw [flatBasis_apply]; exact flat_basis_sum_delta a b

/-- Flat Minkowski cometric with signature `(+, -, ..., -)` on `FlatSpace n`. -/
def flatMinkowskiCometric (n : ℕ) : (FlatSpace n →L[ℝ] ℝ) →L[ℝ] (FlatSpace n →L[ℝ] ℝ) →L[ℝ] ℝ :=
  minkowskiCometricAt (flatBasis n 0 : Basis (Fin (n + 1)) ℝ (FlatSpace n))
theorem flatMinkowskiCometric_def (n : ℕ) : flatMinkowskiCometric n = minkowskiCometricAt
    (flatBasis n 0 : Basis (Fin (n + 1)) ℝ (FlatSpace n)) := flatMinkowskiCometric.eq_def n
@[simp] theorem flatMinkowskiCometric_apply (n : ℕ) (α β : FlatSpace n →L[ℝ] ℝ) :
    flatMinkowskiCometric n α β = α (EuclideanSpace.single 0 1) * β (EuclideanSpace.single 0 1) -
      ∑ k : Fin n, α (EuclideanSpace.single k.succ 1) * β (EuclideanSpace.single k.succ 1) := by
  let α' : TangentSpace (FlatModel n) (0 : FlatSpace n) →L[ℝ] ℝ := α
  let β' : TangentSpace (FlatModel n) (0 : FlatSpace n) →L[ℝ] ℝ := β
  rw [flatMinkowskiCometric_def]; change minkowskiCometricAt (flatBasis n 0) α' β' = _
  rw [minkowskiCometricAt_apply, Fin.sum_univ_succ]; simp only [↓reduceIte, flatBasis_apply,
    smul_eq_mul, one_mul, Fin.succ_ne_zero, neg_mul, Finset.sum_neg_distrib, sub_eq_add_neg]; rfl
/-- Canonical Minkowski volume form `ω = dt ∧ dx¹ ∧ ⋯ ∧ dxⁿ` on flat spacetime. -/
def flatMinkowskiVolumeForm (n : ℕ) : SmoothForm (FlatModel n) (FlatSpace n) ℝ (n + 1) :=
  SmoothForm.const (frameVolumeForm (flatBasis n 0) : FlatSpace n [⋀^Fin (n + 1)]→L[ℝ] ℝ)
theorem flatMinkowskiVolumeForm_def (n : ℕ) : flatMinkowskiVolumeForm n = SmoothForm.const
    (frameVolumeForm (flatBasis n 0) : FlatSpace n [⋀^Fin (n + 1)]→L[ℝ] ℝ) :=
  flatMinkowskiVolumeForm.eq_def n
theorem flatMinkowskiVolumeForm_apply_at (n : ℕ) (x : FlatSpace n) :
    (flatMinkowskiVolumeForm n).1 x = frameVolumeForm (flatBasis n x) := by
  ext v; rw [flatMinkowskiVolumeForm_def, SmoothForm.const_apply]; rfl
@[simp] theorem flatMinkowskiVolumeForm_apply (n : ℕ) (x : FlatSpace n)
    (v : Fin (n + 1) → TangentSpace (FlatModel n) x) :
    (flatMinkowskiVolumeForm n).1 x v = frameVolumeForm (flatBasis n x) v := by
  rw [flatMinkowskiVolumeForm_apply_at]
private abbrev flatMinkowskiCotensor (n : ℕ) (x : FlatSpace n) : (TangentSpace (FlatModel n) x
    →L[ℝ] ℝ) →L[ℝ] (TangentSpace (FlatModel n) x →L[ℝ] ℝ) →L[ℝ] ℝ := flatMinkowskiCometric n
private lemma flatMinkowskiCometric_smooth (n : ℕ) :
    IsSmoothCotensor (I := FlatModel n) n (flatMinkowskiCotensor n) := fun x₀ b i j ↦
  contMDiffAt_const_basisAt_model
    (fun bas ↦ flatMinkowskiCometric n (continuousDualBasis bas i) (continuousDualBasis bas j))
    x₀ b
/-- Smooth Minkowski Hodge star `*` on flat spacetime via `SmoothForm.hodgeRaiseLinear`. -/
def flatMinkowskiHodgeStar (n : ℕ) {p q : ℕ} (hpq : p + q = n + 1) : SmoothForm (FlatModel n)
    (FlatSpace n) ℝ p →ₗ[ℝ] SmoothForm (FlatModel n) (FlatSpace n) ℝ q :=
  SmoothForm.hodgeRaiseLinear (model_finrank_eq_of_orientation (flatOrientation n))
    (flatMinkowskiCotensor n) (flatMinkowskiCometric_smooth n) (flatMinkowskiVolumeForm n) hpq
private lemma flatMinkowskiHodgeStar_eq_hodgeRaise {n p q : ℕ} (hpq : p + q = n + 1)
    (α : SmoothForm (FlatModel n) (FlatSpace n) ℝ p) : flatMinkowskiHodgeStar n hpq α =
      SmoothForm.hodgeRaise (model_finrank_eq_of_orientation (flatOrientation n))
        (flatMinkowskiCotensor n) (flatMinkowskiCometric_smooth n)
        (flatMinkowskiVolumeForm n) hpq α := by
  rw [flatMinkowskiHodgeStar, SmoothForm.hodgeRaiseLinear_apply]
theorem flatMinkowskiHodgeStar_apply_at {n p q : ℕ} (hpq : p + q = n + 1)
    (α : SmoothForm (FlatModel n) (FlatSpace n) ℝ p) (x : FlatSpace n) :
    (flatMinkowskiHodgeStar n hpq α).1 x = minkowskiHodgeStarAt (flatBasis n x) hpq (α.1 x) := by
  rw [flatMinkowskiHodgeStar_eq_hodgeRaise, SmoothForm.hodgeRaise_apply_at,
    minkowskiHodgeStarAt_def, flatMinkowskiVolumeForm_apply_at]; rfl
/-- Smooth Minkowski Hodge star involution (`\eqref{*gsquared}`). -/
theorem flatMinkowskiHodgeStar_comp_self {n p q : ℕ} (hpq : p + q = n + 1)
    (hqp : q + p = n + 1 := add_comm p q ▸ hpq) (α : SmoothForm (FlatModel n) (FlatSpace n) ℝ p) :
    flatMinkowskiHodgeStar n hqp (flatMinkowskiHodgeStar n hpq α) =
      ((-1 : ℝ) ^ (n + p * (n + 1 - p))) • α := by
  ext x v; rw [flatMinkowskiHodgeStar_apply_at, flatMinkowskiHodgeStar_apply_at,
    minkowskiHodgeStarAt_comp_self (flatBasis n x) hpq hqp (α.1 x)]; rfl
private lemma flatMinkowskiHodgeStar_comm_of_preserves {n p q : ℕ} (f : FlatDiffeo n)
    (hpq : p + q = n + 1)
    (hH : ∀ x, pullbackCotensor (fun _ ↦ flatMinkowskiCometric n) f x = flatMinkowskiCometric n)
    (hω : pullbackForm f (flatMinkowskiVolumeForm n) = flatMinkowskiVolumeForm n)
    (α : SmoothForm (FlatModel n) (FlatSpace n) ℝ p) :
    pullbackForm f (flatMinkowskiHodgeStar n hpq α) =
      flatMinkowskiHodgeStar n hpq (pullbackForm f α) := by
  rw [flatMinkowskiHodgeStar_eq_hodgeRaise, flatMinkowskiHodgeStar_eq_hodgeRaise]
  exact SmoothForm.mpullback_hodgeRaise_of_structurePreserving _ _ _ _ hpq hH hω α

private def flatLinearDiffeomorph {n : ℕ} (L : FlatCLE n) : FlatDiffeo n where
  toEquiv := L.toLinearEquiv.toEquiv
  contMDiff_toFun := L.contDiff.contMDiff; contMDiff_invFun := L.symm.contDiff.contMDiff
private lemma mfderiv_flatLinearDiffeomorph {n : ℕ} (L : FlatCLE n) (x : FlatSpace n) :
    mfderiv (FlatModel n) (FlatModel n) (flatLinearDiffeomorph L) x =
      (L : FlatSpace n →L[ℝ] FlatSpace n) := by
  change mfderiv 𝓘(ℝ, _) 𝓘(ℝ, _) L x = _; rw [mfderiv_eq_fderiv, L.fderiv]; ext; rfl
private lemma flatLinearDiffeomorph_det_of_block {n : ℕ} (L : FlatCLE n)
    (h00 : L (EuclideanSpace.single 0 1) 0 = 1)
    (hblock : (∀ j : Fin n, L (EuclideanSpace.single j.succ 1) 0 = 0) ∨
      (∀ i : Fin n, L (EuclideanSpace.single 0 1) i.succ = 0))
    (hsub : (Matrix.of fun i j : Fin n ↦ L (EuclideanSpace.single j.succ 1) i.succ).det = 1) :
    LinearMap.det (L : FlatSpace n →ₗ[ℝ] FlatSpace n) = 1 := by
  let b := (EuclideanSpace.basisFun (Fin (n + 1)) ℝ).toBasis
  let M := LinearMap.toMatrix b b (L : FlatSpace n →ₗ[ℝ] FlatSpace n)
  have hM00 : M 0 0 = 1 := by simpa [M, LinearMap.toMatrix_apply, b] using h00
  have hMsub : (Matrix.of fun i j : Fin n ↦ M i.succ j.succ).det = 1 := by
    simpa [M, LinearMap.toMatrix_apply, b] using hsub
  rw [← LinearMap.det_toMatrix b]; change M.det = 1; rcases hblock with h0j | hi0
  · rw [Matrix.det_succ_row_zero, Finset.sum_eq_single (0 : Fin (n + 1))]
    · rw [hM00, show M.submatrix Fin.succ (Fin.succAbove 0) =
        Matrix.of fun i j : Fin n ↦ M i.succ j.succ by ext; simp, hMsub]; simp
    · exact fun j _ hj ↦ by obtain ⟨k, rfl⟩ := Fin.exists_succ_eq.mpr hj; simp [show
        M 0 k.succ = 0 by simpa [M, LinearMap.toMatrix_apply, b] using h0j k]
    · exact fun h0 ↦ absurd (Finset.mem_univ 0) h0
  · rw [Matrix.det_succ_column_zero, Finset.sum_eq_single (0 : Fin (n + 1))]
    · rw [hM00, show M.submatrix (Fin.succAbove 0) Fin.succ =
        Matrix.of fun i j : Fin n ↦ M i.succ j.succ by ext; simp, hMsub]; simp
    · exact fun i _ hi ↦ by obtain ⟨k, rfl⟩ := Fin.exists_succ_eq.mpr hi; simp [show
        M k.succ 0 = 0 by simpa [M, LinearMap.toMatrix_apply, b] using hi0 k]
    · exact fun h0 ↦ absurd (Finset.mem_univ 0) h0
private lemma flatLinearDiffeomorph_orientationPreserving_of_det {n : ℕ} (L : FlatCLE n)
    (hdet : LinearMap.det (L : FlatSpace n →ₗ[ℝ] FlatSpace n) = 1) :
    IsOrPres (flatOrientation n) (flatLinearDiffeomorph L) := fun x ↦
  Manifold.Orientation.isOrientationPreservingAt_of_det_pos (flatOrientation n) L
    (by rw [hdet]; exact zero_lt_one) x
private lemma flatLinearDiffeomorph_orPres_of_spatial_id {n : ℕ} (L : FlatCLE n)
    (h00 : L (EuclideanSpace.single 0 1) 0 = 1)
    (hblock : (∀ j : Fin n, L (EuclideanSpace.single j.succ 1) 0 = 0) ∨
      (∀ i : Fin n, L (EuclideanSpace.single 0 1) i.succ = 0))
    (hsp : ∀ i j : Fin n, L (EuclideanSpace.single j.succ 1) i.succ = if i = j then 1 else 0) :
    IsOrPres (flatOrientation n) (flatLinearDiffeomorph L) :=
  flatLinearDiffeomorph_orientationPreserving_of_det _ (flatLinearDiffeomorph_det_of_block _
    h00 hblock (by rw [show (Matrix.of fun i j : Fin n ↦ L (EuclideanSpace.single j.succ 1)
      i.succ) = 1 by ext i j; simp [hsp, Matrix.one_apply], Matrix.det_one]))
private lemma flatLinearDiffeomorph_pullback_volumeForm {n : ℕ} (L : FlatCLE n)
    (hdet : LinearMap.det (L : FlatSpace n →ₗ[ℝ] FlatSpace n) = 1) :
    pullbackForm (flatLinearDiffeomorph L) (flatMinkowskiVolumeForm n) =
      flatMinkowskiVolumeForm n := by
  ext x v; rw [pullbackForm_apply, mfderiv_flatLinearDiffeomorph, flatMinkowskiVolumeForm_apply,
    flatMinkowskiVolumeForm_apply, frameVolumeForm_apply, frameVolumeForm_apply]
  let b := (EuclideanSpace.basisFun (Fin (n + 1)) ℝ).toBasis
  let v' : Fin (n + 1) → FlatSpace n := v; let L' : FlatSpace n →ₗ[ℝ] FlatSpace n := L
  have hmat : b.toMatrix (fun k ↦ L' (v' k)) = LinearMap.toMatrix b b L' * b.toMatrix v' := by
    ext r c; simp only [Basis.toMatrix_apply, Matrix.mul_apply, LinearMap.toMatrix_apply]
    change (b.coord r) (L' (v' c)) = _; conv_lhs => rw [← b.sum_repr (v' c), map_sum, map_sum]
    simp only [map_smul, smul_eq_mul]; exact Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _
  change (b.toMatrix (fun k ↦ L' (v' k))).det = (b.toMatrix v').det
  rw [hmat, Matrix.det_mul, LinearMap.det_toMatrix, hdet, one_mul]
private lemma flatLinearDiffeomorph_galileanStructurePreserving {n : ℕ} (L : FlatCLE n)
    (hor : IsOrPres (flatOrientation n) (flatLinearDiffeomorph L))
    (ht : ∀ u : FlatSpace n, (L u) 0 = u 0)
    (hh : ∀ α β : FlatSpace n →L[ℝ] ℝ, flatGalileanCometric n
      (α.comp (L.symm : FlatSpace n →L[ℝ] FlatSpace n))
      (β.comp (L.symm : FlatSpace n →L[ℝ] FlatSpace n)) = flatGalileanCometric n α β) :
    IsGalileanStructurePreserving (flatGalileanManifold n) (flatLinearDiffeomorph L) :=
  (isGalileanStructurePreserving_iff _ _).mpr ⟨hor, by
    simp only [flatGalileanManifold_xi]; ext x v; rw [pullbackForm_apply,
      mfderiv_flatLinearDiffeomorph, flatClockForm_apply, flatClockForm_apply]; exact ht (v 0),
    fun _ α β ↦ by simp only [flatGalileanManifold_h]; rw [show (flatLinearDiffeomorph L).symm =
      flatLinearDiffeomorph L.symm from rfl, mfderiv_flatLinearDiffeomorph]; exact hh α β⟩
private lemma flatLinearDiffeomorph_carrollianStructurePreserving {n : ℕ} (L : FlatCLE n)
    (hxi : L (EuclideanSpace.single (0 : Fin (n + 1)) 1) = EuclideanSpace.single 0 1)
    (hh : ∀ u w : FlatSpace n, flatCarrollianMetric n (L u) (L w) = flatCarrollianMetric n u w) :
    IsCarrollianStructurePreserving (flatCarrollianManifold n) (flatLinearDiffeomorph L) :=
  ⟨fun _ ↦ by
      simp only [flatCarrollianManifold_xiTilde]; rw [mfderiv_flatLinearDiffeomorph]; exact hxi,
   fun _ _ _ ↦ by
      simp only [flatCarrollianManifold_hTilde]; rw [mfderiv_flatLinearDiffeomorph]; exact hh _ _⟩
private lemma flatLinearDiffeomorph_pullback_minkowskiCometric {n : ℕ} (L : FlatCLE n)
    (hH : ∀ α β : FlatSpace n →L[ℝ] ℝ, flatMinkowskiCometric n
      (α.comp (L.symm : FlatSpace n →L[ℝ] FlatSpace n))
      (β.comp (L.symm : FlatSpace n →L[ℝ] FlatSpace n)) = flatMinkowskiCometric n α β)
    (x : FlatSpace n) : pullbackCotensor (flatMinkowskiCotensor n)
      (flatLinearDiffeomorph L) x = flatMinkowskiCometric n := by
  ext α β; rw [pullbackCotensor_apply, show (flatLinearDiffeomorph L).symm =
    flatLinearDiffeomorph L.symm from rfl, mfderiv_flatLinearDiffeomorph]; exact hH α β
private def flatLinearMapToCLE {n : ℕ} (f g : FlatSpace n →ₗ[ℝ] FlatSpace n)
    (hfg : ∀ x, g (f x) = x) (hgf : ∀ x, f (g x) = x) : FlatCLE n where
  toFun := f; map_add' := f.map_add; map_smul' := f.map_smul; invFun := g
  left_inv := hfg; right_inv := hgf; continuous_toFun := f.continuous_of_finiteDimensional
  continuous_invFun := g.continuous_of_finiteDimensional
/-- Spacetime translation `x ↦ x + a` on flat `(1 + n)`-dimensional spacetime. -/
@[expose] def flatTranslation {n : ℕ} (a : FlatSpace n) : FlatDiffeo n where
  toEquiv := Equiv.addRight a; contMDiff_toFun := contMDiff_id.add contMDiff_const
  contMDiff_invFun := contMDiff_id.sub contMDiff_const
theorem mfderiv_flatTranslation {n : ℕ} (a x : FlatSpace n) : mfderiv (FlatModel n) (FlatModel n)
    (flatTranslation a) x = ContinuousLinearMap.id ℝ (FlatSpace n) := by
  change mfderiv 𝓘(ℝ, _) 𝓘(ℝ, _) (fun y ↦ id y + a) x = _
  rw [((hasFDerivAt_id x).add_const a).hasMFDerivAt.mfderiv]
theorem flatTranslation_orientationPreserving {n : ℕ} (a : FlatSpace n) :
    IsOrPres (flatOrientation n) (flatTranslation a) := fun x ↦
  (Manifold.Orientation.isOrientationPreservingAt_iff_of_coe_eq (flatOrientation n)
    (flatOrientation n) (flatTranslation a) x (ContinuousLinearEquiv.refl ℝ (FlatSpace n))
    (mfderiv_flatTranslation a x).symm).mpr <| by
      change _root_.Orientation.map (Fin (n + 1)) (LinearEquiv.refl ℝ (FlatSpace n)) _ = _
      rw [_root_.Orientation.map_refl]
      exact Manifold.Orientation.orientationAt_eq_orientationAt (flatOrientation n) x _
theorem flatTranslation_galileanStructurePreserving {n : ℕ} (a : FlatSpace n) :
    IsGalileanStructurePreserving (flatGalileanManifold n) (flatTranslation a) :=
  (isGalileanStructurePreserving_iff _ _).mpr ⟨flatTranslation_orientationPreserving a, by
    ext x v; rw [pullbackForm_apply, mfderiv_flatTranslation]
    simp only [flatGalileanManifold_xi, flatClockForm_apply]; rfl, fun _ _ _ ↦ by
    simp only [flatGalileanManifold_h]; rw [show (flatTranslation a).symm = flatTranslation (-a)
      from Diffeomorph.ext fun y ↦ sub_eq_add_neg y a, mfderiv_flatTranslation]; rfl⟩
theorem flatTranslation_carrollianStructurePreserving {n : ℕ} (a : FlatSpace n) :
    IsCarrollianStructurePreserving (flatCarrollianManifold n) (flatTranslation a) :=
  ⟨fun _ ↦ by simp only [flatCarrollianManifold_xiTilde]; rw [mfderiv_flatTranslation]; rfl,
   fun _ _ _ ↦ by simp only [flatCarrollianManifold_hTilde]; rw [mfderiv_flatTranslation]; rfl⟩
theorem flatTranslation_preserves_minkowskiCometric {n : ℕ} (a x : FlatSpace n) : pullbackCotensor
    (fun _ ↦ flatMinkowskiCometric n) (flatTranslation a) x = flatMinkowskiCometric n := by
  change pullbackCotensor (flatMinkowskiCotensor n) (flatTranslation a) x = flatMinkowskiCometric n
  ext α β; rw [pullbackCotensor_apply, show (flatTranslation a).symm = flatTranslation (-a) from
    Diffeomorph.ext fun y ↦ sub_eq_add_neg y a, mfderiv_flatTranslation]; rfl
theorem flatTranslation_preserves_minkowskiVolumeForm {n : ℕ} (a : FlatSpace n) :
    pullbackForm (flatTranslation a) (flatMinkowskiVolumeForm n) = flatMinkowskiVolumeForm n := by
  ext x v; rw [pullbackForm_apply, mfderiv_flatTranslation, flatMinkowskiVolumeForm_apply,
    flatMinkowskiVolumeForm_apply]; rfl
/-- Invariance of `flatGalileanManifold` Hodge star under translations (`\eqref{f^**=*f^*all}`). -/
theorem flatTranslation_comm_galileanHodgeStar {n p q : ℕ} (a : FlatSpace n) (hpq : p + q = n + 1)
    (α : SmoothForm (FlatModel n) (FlatSpace n) ℝ p) :
    pullbackForm (flatTranslation a) ((flatGalileanManifold n).hodgeStar hpq α) =
      (flatGalileanManifold n).hodgeStar hpq (pullbackForm (flatTranslation a) α) :=
  (flatGalileanManifold n).mpullback_hodgeStar_of_structurePreserving
    (flatTranslation_galileanStructurePreserving a) hpq α
/-- Invariance of `flatCarrollianManifold` Hodge star under translations. -/
theorem flatTranslation_comm_carrollianHodgeStar {n p q : ℕ} (a : FlatSpace n)
    (hpq : p + q = n + 1) (α : SmoothForm (FlatModel n) (FlatSpace n) ℝ p) :
    pullbackForm (flatTranslation a) ((flatCarrollianManifold n).hodgeStar hpq α) =
      (flatCarrollianManifold n).hodgeStar hpq (pullbackForm (flatTranslation a) α) :=
  (flatCarrollianManifold n).mpullback_hodgeStar_of_structurePreserving
    (flatTranslation_orientationPreserving a) (flatTranslation_carrollianStructurePreserving a)
    hpq α
/-- Invariance of `flatMinkowskiHodgeStar` under translations (`\eqref{f^**=*f^*all}`). -/
theorem flatTranslation_comm_minkowskiHodgeStar {n p q : ℕ} (a : FlatSpace n)
    (hpq : p + q = n + 1) (α : SmoothForm (FlatModel n) (FlatSpace n) ℝ p) :
    pullbackForm (flatTranslation a) (flatMinkowskiHodgeStar n hpq α) =
      flatMinkowskiHodgeStar n hpq (pullbackForm (flatTranslation a) α) :=
  flatMinkowskiHodgeStar_comm_of_preserves _ hpq (flatTranslation_preserves_minkowskiCometric a)
    (flatTranslation_preserves_minkowskiVolumeForm a) α

private def rotationLinearMap {n : ℕ} (R : Matrix (Fin n) (Fin n) ℝ) :
    FlatSpace n →ₗ[ℝ] FlatSpace n where
  toFun x := WithLp.toLp 2 (Fin.cases (x 0) fun i ↦ ∑ j : Fin n, R i j * x j.succ)
  map_add' _ _ := by refine PiLp.ext fun a ↦ Fin.cases ?_ (fun _ ↦ ?_) a <;>
    simp [mul_add, Finset.sum_add_distrib]
  map_smul' _ _ := by refine PiLp.ext fun a ↦ Fin.cases ?_ (fun _ ↦ ?_) a <;>
    simp [Finset.mul_sum, mul_left_comm]
private lemma orthogonal_transpose_mul_self {n : ℕ} {R : Matrix (Fin n) (Fin n) ℝ}
    (hR : R * Rᵀ = 1 ∧ R.det = 1) : Rᵀ * R = 1 := by
  rw [← Matrix.inv_eq_right_inv hR.1, Matrix.nonsing_inv_mul R (by rw [hR.2]; exact isUnit_one)]
private lemma orthogonal_mat_mul_sum {n : ℕ} (R : Matrix (Fin n) (Fin n) ℝ)
    (hRTR : Rᵀ * R = 1) (u w : Fin n → ℝ) :
    (∑ k : Fin n, (∑ j : Fin n, R k j * u j) * (∑ l : Fin n, R k l * w l)) =
      ∑ j : Fin n, u j * w j := by
  have h1 : (∑ k : Fin n, (∑ j : Fin n, R k j * u j) * (∑ l : Fin n, R k l * w l)) =
      ∑ l : Fin n, ∑ j : Fin n, (Rᵀ * R) l j * (u j * w l) := by
    simp only [Finset.sum_mul, Finset.mul_sum, Matrix.mul_apply, Matrix.transpose_apply]
    rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun _ _ ↦ ?_; rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
  simp [h1, hRTR, Matrix.one_apply]
private lemma rotationLinearMap_comp_transpose {n : ℕ} (R : Matrix (Fin n) (Fin n) ℝ)
    (hRTR : Rᵀ * R = 1) (x : FlatSpace n) : rotationLinearMap Rᵀ (rotationLinearMap R x) = x := by
  refine PiLp.ext fun a ↦ Fin.cases rfl (fun i ↦ ?_) a
  have h := orthogonal_mat_mul_sum R hRTR (fun j ↦ if j = i then 1 else 0) (fun k ↦ x k.succ)
  rw [show (∑ j : Fin n, (if j = i then (1 : ℝ) else 0) * x j.succ) = x i.succ by simp] at h
  simpa [rotationLinearMap, Matrix.transpose_apply] using h
private def rotationCLE {n : ℕ} (R : Matrix (Fin n) (Fin n) ℝ) (hR : R * Rᵀ = 1 ∧ R.det = 1) :
    FlatCLE n := flatLinearMapToCLE (rotationLinearMap R) (rotationLinearMap Rᵀ)
  (rotationLinearMap_comp_transpose R (orthogonal_transpose_mul_self hR)) (fun x ↦ by
    simpa [Matrix.transpose_transpose] using
      rotationLinearMap_comp_transpose Rᵀ (by simpa using hR.1) x)
private lemma flatRotation_det_eq_one {n : ℕ} (R : Matrix (Fin n) (Fin n) ℝ)
    (hR : R * Rᵀ = 1 ∧ R.det = 1) :
    LinearMap.det ((rotationCLE R hR : FlatSpace n →ₗ[ℝ] FlatSpace n)) = 1 :=
  flatLinearDiffeomorph_det_of_block (rotationCLE R hR)
    (by simp [rotationCLE, flatLinearMapToCLE, rotationLinearMap, EuclideanSpace.single])
    (Or.inl fun _ ↦ by simp [rotationCLE, flatLinearMapToCLE, rotationLinearMap,
      EuclideanSpace.single])
    (by rw [show (Matrix.of fun i j : Fin n ↦ (rotationCLE R hR) (EuclideanSpace.single j.succ 1)
          i.succ) = R by ext i j; simp [rotationCLE, flatLinearMapToCLE, rotationLinearMap,
          EuclideanSpace.single], hR.2])
/-- Spatial rotation `(t, r) ↦ (t, R r)` (`R ∈ SO(n)`) on flat `(1 + n)`-dimensional spacetime. -/
def flatRotation {n : ℕ} (R : Matrix (Fin n) (Fin n) ℝ) (hR : R * Rᵀ = 1 ∧ R.det = 1) :
    FlatDiffeo n := flatLinearDiffeomorph (rotationCLE R hR)
theorem flatRotation_orientationPreserving {n : ℕ} (R : Matrix (Fin n) (Fin n) ℝ)
    (hR : R * Rᵀ = 1 ∧ R.det = 1) : IsOrPres (flatOrientation n) (flatRotation R hR) :=
  flatLinearDiffeomorph_orientationPreserving_of_det _ (flatRotation_det_eq_one R hR)
private lemma rotationCLE_symm_comp_apply_succ {n : ℕ} (R : Matrix (Fin n) (Fin n) ℝ)
    (hR : R * Rᵀ = 1 ∧ R.det = 1) (γ : FlatSpace n →L[ℝ] ℝ) (k : Fin n) :
    (γ.comp ((rotationCLE R hR).symm : FlatSpace n →L[ℝ] FlatSpace n)) (EuclideanSpace.single
      k.succ 1) = ∑ j : Fin n, R k j * γ (EuclideanSpace.single j.succ 1) := by
  have hrot : (rotationCLE R hR).symm (EuclideanSpace.single k.succ 1) =
      ∑ j : Fin n, R k j • EuclideanSpace.single j.succ 1 := by
    change rotationLinearMap Rᵀ (EuclideanSpace.single k.succ 1) = _
    refine PiLp.ext fun a ↦ Fin.cases (by simp [rotationLinearMap, EuclideanSpace.single]) (fun _ ↦
      by simp [rotationLinearMap, EuclideanSpace.single, Matrix.transpose_apply, Pi.single_apply]) a
  rw [ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe, hrot, map_sum]
  exact Finset.sum_congr rfl fun j _ ↦ by rw [map_smul, smul_eq_mul]
theorem flatRotation_galileanStructurePreserving {n : ℕ} (R : Matrix (Fin n) (Fin n) ℝ)
    (hR : R * Rᵀ = 1 ∧ R.det = 1) : IsGalileanStructurePreserving (flatGalileanManifold n)
      (flatRotation R hR) := by
  refine flatLinearDiffeomorph_galileanStructurePreserving (rotationCLE R hR)
    (flatRotation_orientationPreserving R hR) (fun _ ↦ rfl) fun α β ↦ ?_
  simp only [flatGalileanCometric_apply, rotationCLE_symm_comp_apply_succ R hR]
  exact orthogonal_mat_mul_sum R (orthogonal_transpose_mul_self hR) _ _
theorem flatRotation_carrollianStructurePreserving {n : ℕ} (R : Matrix (Fin n) (Fin n) ℝ)
    (hR : R * Rᵀ = 1 ∧ R.det = 1) : IsCarrollianStructurePreserving (flatCarrollianManifold n)
      (flatRotation R hR) := by
  refine flatLinearDiffeomorph_carrollianStructurePreserving (rotationCLE R hR) ?_
    (fun u w ↦ orthogonal_mat_mul_sum R (orthogonal_transpose_mul_self hR) _ _)
  refine PiLp.ext fun a ↦ Fin.cases rfl (fun i ↦ ?_) a
  change ∑ j : Fin n, R i j * (EuclideanSpace.single (0 : Fin (n + 1)) (1 : ℝ)) j.succ = 0
  exact Finset.sum_eq_zero fun j _ ↦ by simp [EuclideanSpace.single, Fin.succ_ne_zero]
theorem flatRotation_preserves_minkowskiCometric {n : ℕ} (R : Matrix (Fin n) (Fin n) ℝ)
    (hR : R * Rᵀ = 1 ∧ R.det = 1) (x : FlatSpace n) : pullbackCotensor
      (fun _ ↦ flatMinkowskiCometric n) (flatRotation R hR) x = flatMinkowskiCometric n := by
  refine flatLinearDiffeomorph_pullback_minkowskiCometric (rotationCLE R hR) (fun α β ↦ ?_) x
  have h0 : (rotationCLE R hR).symm (EuclideanSpace.single (0 : Fin (n + 1)) 1) =
      EuclideanSpace.single (0 : Fin (n + 1)) 1 := by
    change rotationLinearMap Rᵀ (EuclideanSpace.single (0 : Fin (n + 1)) 1) = _
    refine PiLp.ext fun a ↦ Fin.cases rfl (fun _ ↦ by
      simp [rotationLinearMap, EuclideanSpace.single, Fin.succ_ne_zero]) a
  simp only [flatMinkowskiCometric_apply, rotationCLE_symm_comp_apply_succ R hR]
  rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearEquiv.coe_coe, h0, orthogonal_mat_mul_sum R (orthogonal_transpose_mul_self hR)]
theorem flatRotation_preserves_minkowskiVolumeForm {n : ℕ} (R : Matrix (Fin n) (Fin n) ℝ)
    (hR : R * Rᵀ = 1 ∧ R.det = 1) :
    pullbackForm (flatRotation R hR) (flatMinkowskiVolumeForm n) = flatMinkowskiVolumeForm n :=
  flatLinearDiffeomorph_pullback_volumeForm _ (flatRotation_det_eq_one R hR)
/-- Invariance of `flatGalileanManifold` Hodge star under `SO(n)` rotations. -/
theorem flatRotation_comm_galileanHodgeStar {n p q : ℕ} (R : Matrix (Fin n) (Fin n) ℝ)
    (hR : R * Rᵀ = 1 ∧ R.det = 1) (hpq : p + q = n + 1)
    (α : SmoothForm (FlatModel n) (FlatSpace n) ℝ p) :
    pullbackForm (flatRotation R hR) ((flatGalileanManifold n).hodgeStar hpq α) =
      (flatGalileanManifold n).hodgeStar hpq (pullbackForm (flatRotation R hR) α) :=
  (flatGalileanManifold n).mpullback_hodgeStar_of_structurePreserving
    (flatRotation_galileanStructurePreserving R hR) hpq α
/-- Invariance of `flatCarrollianManifold` Hodge star under `SO(n)` rotations. -/
theorem flatRotation_comm_carrollianHodgeStar {n p q : ℕ} (R : Matrix (Fin n) (Fin n) ℝ)
    (hR : R * Rᵀ = 1 ∧ R.det = 1) (hpq : p + q = n + 1)
    (α : SmoothForm (FlatModel n) (FlatSpace n) ℝ p) :
    pullbackForm (flatRotation R hR) ((flatCarrollianManifold n).hodgeStar hpq α) =
      (flatCarrollianManifold n).hodgeStar hpq (pullbackForm (flatRotation R hR) α) :=
  (flatCarrollianManifold n).mpullback_hodgeStar_of_structurePreserving
    (flatRotation_orientationPreserving R hR) (flatRotation_carrollianStructurePreserving R hR)
    hpq α
/-- Invariance of `flatMinkowskiHodgeStar` under `SO(n)` rotations (`\eqref{f^**=*f^*all}`). -/
theorem flatRotation_comm_minkowskiHodgeStar {n p q : ℕ} (R : Matrix (Fin n) (Fin n) ℝ)
    (hR : R * Rᵀ = 1 ∧ R.det = 1) (hpq : p + q = n + 1)
    (α : SmoothForm (FlatModel n) (FlatSpace n) ℝ p) :
    pullbackForm (flatRotation R hR) (flatMinkowskiHodgeStar n hpq α) =
      flatMinkowskiHodgeStar n hpq (pullbackForm (flatRotation R hR) α) :=
  flatMinkowskiHodgeStar_comm_of_preserves _ hpq (flatRotation_preserves_minkowskiCometric R hR)
    (flatRotation_preserves_minkowskiVolumeForm R hR) α

private def galileanBoostLinearMap {n : ℕ} (v : Fin n → ℝ) : FlatSpace n →ₗ[ℝ] FlatSpace n where
  toFun x := WithLp.toLp 2 (Fin.cases (x 0) fun i ↦ x i.succ + v i * x 0)
  map_add' _ _ := by refine PiLp.ext fun a ↦ Fin.cases ?_ (fun _ ↦ ?_) a <;> simp [mul_add]; ring
  map_smul' _ _ := by refine PiLp.ext fun a ↦ Fin.cases ?_ (fun _ ↦ ?_) a <;> simp; ring
private def galileanBoostCLE {n : ℕ} (v : Fin n → ℝ) : FlatCLE n :=
  flatLinearMapToCLE (galileanBoostLinearMap v) (galileanBoostLinearMap (-v))
    (fun _ ↦ PiLp.ext fun a ↦ Fin.cases rfl (fun _ ↦ by simp [galileanBoostLinearMap]) a)
    (fun _ ↦ PiLp.ext fun a ↦ Fin.cases rfl (fun _ ↦ by simp [galileanBoostLinearMap]) a)
/-- Galilean boost `(t, r) ↦ (t, r + v t)` (`\eqref{tgalcarflat}`) on flat Galilei spacetime. -/
def galileanBoost {n : ℕ} (v : Fin n → ℝ) : FlatDiffeo n :=
  flatLinearDiffeomorph (galileanBoostCLE v)
@[simp] theorem galileanBoost_apply_zero {n : ℕ} (v : Fin n → ℝ) (x : FlatSpace n) :
    (galileanBoost v x : FlatSpace n) 0 = x 0 := by simp [galileanBoost, flatLinearDiffeomorph,
  flatLinearMapToCLE, galileanBoostCLE, galileanBoostLinearMap]; rfl
@[simp] theorem galileanBoost_apply_succ {n : ℕ} (v : Fin n → ℝ) (x : FlatSpace n) (i : Fin n) :
    (galileanBoost v x : FlatSpace n) i.succ = x i.succ + v i * x 0 := by simp [galileanBoost,
  flatLinearDiffeomorph, flatLinearMapToCLE, galileanBoostCLE, galileanBoostLinearMap]; rfl
theorem galileanBoost_orientationPreserving {n : ℕ} (v : Fin n → ℝ) :
    IsOrPres (flatOrientation n) (galileanBoost v) := flatLinearDiffeomorph_orPres_of_spatial_id
  (galileanBoostCLE v) (by simp [galileanBoostCLE, flatLinearMapToCLE, galileanBoostLinearMap,
    EuclideanSpace.single]) (Or.inl fun _ ↦ by simp [galileanBoostCLE, flatLinearMapToCLE,
    galileanBoostLinearMap, EuclideanSpace.single]) (fun _ _ ↦ by simp [galileanBoostCLE,
    flatLinearMapToCLE, galileanBoostLinearMap, EuclideanSpace.single])
theorem galileanBoost_structurePreserving {n : ℕ} (v : Fin n → ℝ) :
    IsGalileanStructurePreserving (flatGalileanManifold n) (galileanBoost v) := by
  refine flatLinearDiffeomorph_galileanStructurePreserving (galileanBoostCLE v)
    (galileanBoost_orientationPreserving v) (fun _ ↦ rfl) fun α β ↦ ?_
  have hsp (k : Fin n) : (galileanBoostCLE v).symm (EuclideanSpace.single k.succ 1) =
      EuclideanSpace.single k.succ 1 := by
    change galileanBoostLinearMap (-v) (EuclideanSpace.single k.succ 1) = _
    refine PiLp.ext fun a ↦ Fin.cases ?_ (fun _ ↦ ?_) a <;>
      simp [galileanBoostLinearMap, EuclideanSpace.single]
  simp only [flatGalileanCometric_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearEquiv.coe_coe, hsp]
/-- Invariance of Galilean Hodge star under Galilean boosts (`\eqref{f^**=*f^*all}`). -/
theorem galileanBoost_comm_hodgeStar {n p q : ℕ} (v : Fin n → ℝ) (hpq : p + q = n + 1)
    (α : SmoothForm (FlatModel n) (FlatSpace n) ℝ p) :
    pullbackForm (galileanBoost v) ((flatGalileanManifold n).hodgeStar hpq α) =
      (flatGalileanManifold n).hodgeStar hpq (pullbackForm (galileanBoost v) α) :=
  (flatGalileanManifold n).mpullback_hodgeStar_of_structurePreserving
    (galileanBoost_structurePreserving v) hpq α

private def carrollianBoostLinearMap {n : ℕ} (v : Fin n → ℝ) : FlatSpace n →ₗ[ℝ] FlatSpace n where
  toFun x := WithLp.toLp 2 (Fin.cases (x 0 + ∑ i : Fin n, v i * x i.succ) fun i ↦ x i.succ)
  map_add' _ _ := by refine PiLp.ext fun a ↦ Fin.cases ?_ (fun _ ↦ ?_) a <;>
    simp [mul_add, Finset.sum_add_distrib]; ring
  map_smul' _ _ := by
    refine PiLp.ext fun a ↦ Fin.cases ?_ (fun _ ↦ by simp) a
    simp only [Fin.cases_zero, WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul, RingHom.id_apply,
      mul_add, Finset.mul_sum]; congr 1; exact Finset.sum_congr rfl fun _ _ ↦ by ring
private def carrollianBoostCLE {n : ℕ} (v : Fin n → ℝ) : FlatCLE n :=
  flatLinearMapToCLE (carrollianBoostLinearMap v) (carrollianBoostLinearMap (-v))
    (fun _ ↦ PiLp.ext fun a ↦ Fin.cases (by simp [carrollianBoostLinearMap]) (fun _ ↦ rfl) a)
    (fun _ ↦ PiLp.ext fun a ↦ Fin.cases (by simp [carrollianBoostLinearMap]) (fun _ ↦ rfl) a)
/-- Carrollian boost `(t, r) ↦ (t + v · r, r)` (`\eqref{rgalcarflat}`) on flat Carroll spacetime. -/
def carrollianBoost {n : ℕ} (v : Fin n → ℝ) : FlatDiffeo n :=
  flatLinearDiffeomorph (carrollianBoostCLE v)
@[simp] theorem carrollianBoost_apply_zero {n : ℕ} (v : Fin n → ℝ) (x : FlatSpace n) :
    (carrollianBoost v x : FlatSpace n) 0 = x 0 + ∑ i : Fin n, v i * x i.succ := by
  simp [carrollianBoost, flatLinearDiffeomorph, flatLinearMapToCLE, carrollianBoostCLE,
    carrollianBoostLinearMap]; rfl
@[simp] theorem carrollianBoost_apply_succ {n : ℕ} (v : Fin n → ℝ) (x : FlatSpace n) (i : Fin n) :
    (carrollianBoost v x : FlatSpace n) i.succ = x i.succ := by simp [carrollianBoost,
  flatLinearDiffeomorph, flatLinearMapToCLE, carrollianBoostCLE, carrollianBoostLinearMap]; rfl
theorem carrollianBoost_orientationPreserving {n : ℕ} (v : Fin n → ℝ) :
    IsOrPres (flatOrientation n) (carrollianBoost v) := flatLinearDiffeomorph_orPres_of_spatial_id
  (carrollianBoostCLE v) (by simp [carrollianBoostCLE, flatLinearMapToCLE,
    carrollianBoostLinearMap, EuclideanSpace.single]) (Or.inr fun _ ↦ by simp [carrollianBoostCLE,
    flatLinearMapToCLE, carrollianBoostLinearMap, EuclideanSpace.single]) (fun _ _ ↦ by simp
    [carrollianBoostCLE, flatLinearMapToCLE, carrollianBoostLinearMap, EuclideanSpace.single])
theorem carrollianBoost_structurePreserving {n : ℕ} (v : Fin n → ℝ) :
    IsCarrollianStructurePreserving (flatCarrollianManifold n) (carrollianBoost v) :=
  flatLinearDiffeomorph_carrollianStructurePreserving (carrollianBoostCLE v) (PiLp.ext fun a ↦
    Fin.cases (by simp [carrollianBoostCLE, flatLinearMapToCLE, carrollianBoostLinearMap,
      EuclideanSpace.single]) (fun _ ↦ rfl) a) (fun _ _ ↦ rfl)
/-- Invariance of Carrollian Hodge star under Carrollian boosts (`\eqref{f^**=*f^*all}`). -/
theorem carrollianBoost_comm_hodgeStar {n p q : ℕ} (v : Fin n → ℝ) (hpq : p + q = n + 1)
    (α : SmoothForm (FlatModel n) (FlatSpace n) ℝ p) :
    pullbackForm (carrollianBoost v) ((flatCarrollianManifold n).hodgeStar hpq α) =
      (flatCarrollianManifold n).hodgeStar hpq (pullbackForm (carrollianBoost v) α) :=
  (flatCarrollianManifold n).mpullback_hodgeStar_of_structurePreserving
    (carrollianBoost_orientationPreserving v) (carrollianBoost_structurePreserving v) hpq α
private def lorentzBoostLinearMap {n : ℕ} (i : Fin n) (η : ℝ) :
    FlatSpace n →ₗ[ℝ] FlatSpace n where
  toFun x := WithLp.toLp 2 (Fin.cases (Real.cosh η * x 0 + Real.sinh η * x i.succ)
    fun j ↦ if j = i then Real.sinh η * x 0 + Real.cosh η * x i.succ else x j.succ)
  map_add' _ _ := by refine PiLp.ext fun a ↦ Fin.cases (by simp; ring) (fun _ ↦ by
    simp only [Fin.cases_succ, WithLp.ofLp_add, Pi.add_apply]; split_ifs <;> ring) a
  map_smul' _ _ := by refine PiLp.ext fun a ↦ Fin.cases (by simp; ring) (fun _ ↦ by
    simp only [Fin.cases_succ, WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
    split_ifs <;> ring) a
private lemma lorentzBoostLinearMap_comp_neg {n : ℕ} (i : Fin n) (η : ℝ) (x : FlatSpace n) :
    lorentzBoostLinearMap i (-η) (lorentzBoostLinearMap i η x) = x := by
  have hid := Real.cosh_sq_sub_sinh_sq η; refine PiLp.ext fun a ↦ Fin.cases ?_ (fun j ↦ ?_) a
  · simp only [lorentzBoostLinearMap, LinearMap.coe_mk, AddHom.coe_mk, Fin.cases_zero,
      Fin.cases_succ, Real.cosh_neg, Real.sinh_neg, ↓reduceIte]; linear_combination (x 0) * hid
  · simp only [lorentzBoostLinearMap, LinearMap.coe_mk, AddHom.coe_mk, Fin.cases_zero,
      Fin.cases_succ, Real.cosh_neg, Real.sinh_neg]
    split_ifs with hji; · subst hji; linear_combination (x j.succ) * hid
    · rfl
private lemma lorentzBoostLinearMap_single_zero {n : ℕ} (i : Fin n) (η : ℝ) :
    lorentzBoostLinearMap i η (EuclideanSpace.single 0 1) =
      Real.cosh η • EuclideanSpace.single 0 1 + Real.sinh η • EuclideanSpace.single i.succ 1 := by
  refine PiLp.ext fun a ↦ Fin.cases (by simp [lorentzBoostLinearMap, EuclideanSpace.single])
    (fun j ↦ ?_) a; by_cases hji : j = i
  · subst hji; simp [lorentzBoostLinearMap, EuclideanSpace.single, Fin.succ_ne_zero]
  · simp [lorentzBoostLinearMap, hji, EuclideanSpace.single, Fin.succ_ne_zero]
private lemma lorentzBoostLinearMap_single_self {n : ℕ} (i : Fin n) (η : ℝ) :
    lorentzBoostLinearMap i η (EuclideanSpace.single i.succ 1) =
      Real.sinh η • EuclideanSpace.single 0 1 + Real.cosh η • EuclideanSpace.single i.succ 1 := by
  refine PiLp.ext fun a ↦ Fin.cases (by
    simp [lorentzBoostLinearMap, EuclideanSpace.single, Fin.succ_ne_zero]) (fun j ↦ ?_) a
  by_cases hji : j = i; · subst hji; simp [lorentzBoostLinearMap, EuclideanSpace.single]
  · simp [lorentzBoostLinearMap, hji, EuclideanSpace.single]
private lemma lorentzBoostLinearMap_single_ne {n : ℕ} {i k : Fin n} (hki : k ≠ i) (η : ℝ) :
    lorentzBoostLinearMap i η (EuclideanSpace.single k.succ 1) =
      EuclideanSpace.single k.succ 1 := by
  refine PiLp.ext fun a ↦ Fin.cases (by
    simp [lorentzBoostLinearMap, EuclideanSpace.single, Fin.succ_ne_zero, hki.symm])
    (fun j ↦ ?_) a
  by_cases hji : j = i; · subst hji; simp [lorentzBoostLinearMap, EuclideanSpace.single, hki.symm]
  · simp [lorentzBoostLinearMap, hji, EuclideanSpace.single]
private def lorentzBoostCLE {n : ℕ} (i : Fin n) (η : ℝ) : FlatCLE n :=
  flatLinearMapToCLE (lorentzBoostLinearMap i η) (lorentzBoostLinearMap i (-η))
    (lorentzBoostLinearMap_comp_neg i η)
    (fun x ↦ by simpa only [neg_neg] using lorentzBoostLinearMap_comp_neg i (-η) x)
private lemma lorentzBoostCLE_symm_apply {n : ℕ} (i : Fin n) (η : ℝ) (x : FlatSpace n) :
    (lorentzBoostCLE i η).symm x = lorentzBoostLinearMap i (-η) x := rfl
/-- Lorentz boost `(t, x_i) ↦ (cosh η · t + sinh η · x_i, sinh η · t + cosh η · x_i)` in the
`(0, i.succ)` plane by rapidity `η` on flat `(1 + n)`-dimensional Minkowski spacetime. -/
def lorentzBoost {n : ℕ} (i : Fin n) (η : ℝ) : FlatDiffeo n :=
  flatLinearDiffeomorph (lorentzBoostCLE i η)
@[simp] theorem lorentzBoost_apply_zero {n : ℕ} (i : Fin n) (η : ℝ) (x : FlatSpace n) :
    (lorentzBoost i η x : FlatSpace n) 0 = Real.cosh η * x 0 + Real.sinh η * x i.succ := by
  simp [lorentzBoost, flatLinearDiffeomorph, flatLinearMapToCLE, lorentzBoostCLE,
    lorentzBoostLinearMap]; rfl
@[simp] theorem lorentzBoost_apply_succ {n : ℕ} (i : Fin n) (η : ℝ) (x : FlatSpace n) (j : Fin n) :
    (lorentzBoost i η x : FlatSpace n) j.succ = if j = i then
      Real.sinh η * x 0 + Real.cosh η * x i.succ else x j.succ := by simp [lorentzBoost,
  flatLinearDiffeomorph, flatLinearMapToCLE, lorentzBoostCLE, lorentzBoostLinearMap]; rfl
private lemma lorentzBoost_det_eq_one {n : ℕ} (i : Fin n) (η : ℝ) :
    LinearMap.det ((lorentzBoostCLE i η : FlatSpace n →ₗ[ℝ] FlatSpace n)) = 1 := by
  let b := (EuclideanSpace.basisFun (Fin (n + 1)) ℝ).toBasis
  have hcomp : ((lorentzBoostCLE i η : FlatSpace n →ₗ[ℝ] FlatSpace n) ∘ b) =
      Function.update (Function.update b 0 (Real.cosh η • b 0 + Real.sinh η • b i.succ))
        i.succ (Real.sinh η • b 0 + Real.cosh η • b i.succ) := by
    refine funext fun j ↦ Fin.cases ?_ (fun k ↦ ?_) j
    · simp [Function.update_of_ne (Fin.succ_ne_zero i).symm, b, lorentzBoostCLE,
        flatLinearMapToCLE, EuclideanSpace.basisFun_apply, lorentzBoostLinearMap_single_zero]
    · by_cases hki : k = i
      · subst hki; simp [b, lorentzBoostCLE, flatLinearMapToCLE, EuclideanSpace.basisFun_apply,
          lorentzBoostLinearMap_single_self]
      · simp [Function.update_of_ne (mt Fin.succ_inj.mp hki), b, lorentzBoostCLE,
          flatLinearMapToCLE, EuclideanSpace.basisFun_apply, lorentzBoostLinearMap_single_ne hki]
  have hdet := b.det_comp (lorentzBoostCLE i η : FlatSpace n →ₗ[ℝ] FlatSpace n) b
  rw [b.det_self, mul_one, hcomp] at hdet; rw [← hdet]
  simp only [AlternatingMap.map_update_add, AlternatingMap.map_update_smul]
  have huc (y : FlatSpace n) : Function.update (Function.update b 0 (Real.cosh η • b 0 +
      Real.sinh η • b i.succ)) i.succ y = Function.update (Function.update b i.succ y) 0
      (Real.cosh η • b 0 + Real.sinh η • b i.succ) :=
    Function.update_comm (Fin.succ_ne_zero i).symm _ _ _
  rw [huc (b 0), huc (b i.succ)]
  simp only [AlternatingMap.map_update_add, AlternatingMap.map_update_smul]
  have hz1 : b.det (Function.update (Function.update b i.succ (b 0)) 0 (b 0)) = 0 :=
    b.det.map_update_update b (Fin.succ_ne_zero i) (b 0)
  have hz2 : b.det (Function.update (Function.update b i.succ (b i.succ)) 0 (b i.succ)) = 0 := by
    rw [Function.update_eq_self]; exact b.det.map_update_self b (Fin.succ_ne_zero i).symm
  have h1 : b.det (Function.update (Function.update b i.succ (b i.succ)) 0 (b 0)) = 1 := by
    rw [Function.update_eq_self, Function.update_eq_self, b.det_self]
  have h2 : b.det (Function.update (Function.update b i.succ (b 0)) 0 (b i.succ)) = -1 := by
    have hsw : Function.update (Function.update b i.succ (b 0)) 0 (b i.succ) =
        b ∘ Equiv.swap 0 i.succ := funext fun j ↦ by
      by_cases h0 : j = 0; · subst h0; simp
      by_cases hi : j = i.succ; · subst hi; rw [Function.update_of_ne (Fin.succ_ne_zero i)]; simp
      simp [Function.update_of_ne h0, Function.update_of_ne hi,
        Equiv.swap_apply_of_ne_of_ne h0 hi]
    rw [hsw, b.det.map_swap b (Fin.succ_ne_zero i).symm, b.det_self]
  rw [hz1, hz2, h1, h2]; simp only [smul_eq_mul, mul_zero, add_zero, zero_add, mul_one, mul_neg]
  linear_combination Real.cosh_sq_sub_sinh_sq η
theorem lorentzBoost_orientationPreserving {n : ℕ} (i : Fin n) (η : ℝ) :
    IsOrPres (flatOrientation n) (lorentzBoost i η) :=
  flatLinearDiffeomorph_orientationPreserving_of_det _ (lorentzBoost_det_eq_one i η)
theorem lorentzBoost_preserves_minkowskiVolumeForm {n : ℕ} (i : Fin n) (η : ℝ) :
    pullbackForm (lorentzBoost i η) (flatMinkowskiVolumeForm n) = flatMinkowskiVolumeForm n :=
  flatLinearDiffeomorph_pullback_volumeForm _ (lorentzBoost_det_eq_one i η)
theorem lorentzBoost_preserves_minkowskiCometric {n : ℕ} (i : Fin n) (η : ℝ) (x : FlatSpace n) :
    pullbackCotensor (fun _ ↦ flatMinkowskiCometric n) (lorentzBoost i η) x =
      flatMinkowskiCometric n := by
  refine flatLinearDiffeomorph_pullback_minkowskiCometric (lorentzBoostCLE i η) (fun α β ↦ ?_) x
  let e (a : Fin (n + 1)) : FlatSpace n := EuclideanSpace.single a 1
  let f : FlatSpace n →L[ℝ] FlatSpace n := (lorentzBoostCLE i η).symm
  have hs0 : f (e 0) = Real.cosh η • e 0 - Real.sinh η • e i.succ := by
    rw [show f (e 0) = lorentzBoostLinearMap i (-η) (e 0) from rfl,
      lorentzBoostLinearMap_single_zero, Real.cosh_neg, Real.sinh_neg, neg_smul, sub_eq_add_neg]
  have hsi : f (e i.succ) = -(Real.sinh η • e 0) + Real.cosh η • e i.succ := by
    rw [show f (e i.succ) = lorentzBoostLinearMap i (-η) (e i.succ) from rfl,
      lorentzBoostLinearMap_single_self, Real.cosh_neg, Real.sinh_neg, neg_smul]
  have hrest : (∑ k ∈ Finset.univ.erase i, (α.comp f) (e k.succ) * (β.comp f) (e k.succ)) =
      ∑ k ∈ Finset.univ.erase i, α (e k.succ) * β (e k.succ) := Finset.sum_congr rfl fun k hk ↦ by
    simp [f, e, lorentzBoostCLE_symm_apply,
      lorentzBoostLinearMap_single_ne (Finset.mem_erase.mp hk).1]
  rw [flatMinkowskiCometric_apply, flatMinkowskiCometric_apply]; change (α.comp f) (e 0) *
    (β.comp f) (e 0) - ∑ k : Fin n, (α.comp f) (e k.succ) * (β.comp f) (e k.succ) =
      α (e 0) * β (e 0) - ∑ k : Fin n, α (e k.succ) * β (e k.succ)
  rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i), ← Finset.add_sum_erase Finset.univ
    (fun k ↦ α (e k.succ) * β (e k.succ)) (Finset.mem_univ i), hrest]
  simp only [ContinuousLinearMap.comp_apply, hs0, hsi, map_sub, map_add, map_neg, map_smul,
    smul_eq_mul]
  linear_combination (α (e 0) * β (e 0) - α (e i.succ) * β (e i.succ)) * Real.cosh_sq_sub_sinh_sq η
/-- Invariance of `flatMinkowskiHodgeStar` under Lorentz boosts (`\eqref{f^**=*f^*all}`). -/
theorem lorentzBoost_comm_minkowskiHodgeStar {n p q : ℕ} (i : Fin n) (η : ℝ) (hpq : p + q = n + 1)
    (α : SmoothForm (FlatModel n) (FlatSpace n) ℝ p) :
    pullbackForm (lorentzBoost i η) (flatMinkowskiHodgeStar n hpq α) =
      flatMinkowskiHodgeStar n hpq (pullbackForm (lorentzBoost i η) α) :=
  flatMinkowskiHodgeStar_comm_of_preserves _ hpq (lorentzBoost_preserves_minkowskiCometric i η)
    (lorentzBoost_preserves_minkowskiVolumeForm i η) α
/-- Non-vacuity witness on `(1 + 3)`-dimensional Galilei and Carroll flat spacetimes. -/
theorem flatSpacetime_nonvacuity_three :
    let v : Fin 3 → ℝ := ![1, 0, 0]
    IsOrPres (flatOrientation 3) (galileanBoost v) ∧
    IsGalileanStructurePreserving (flatGalileanManifold 3) (galileanBoost v) ∧
    galileanBoost v ≠ Diffeomorph.refl _ _ ∞ ∧ IsOrPres (flatOrientation 3) (carrollianBoost v) ∧
    IsCarrollianStructurePreserving (flatCarrollianManifold 3) (carrollianBoost v) ∧
    carrollianBoost v ≠ Diffeomorph.refl _ _ ∞ := by
  refine ⟨galileanBoost_orientationPreserving _, galileanBoost_structurePreserving _, fun h ↦ ?_,
    carrollianBoost_orientationPreserving _, carrollianBoost_structurePreserving _, fun h ↦ ?_⟩
  · have hx := congrArg (fun φ ↦ (φ (EuclideanSpace.single (0 : Fin 4) 1) : FlatSpace 3)
      (Fin.succ (0 : Fin 3))) h
    rw [galileanBoost_apply_succ] at hx; simp [EuclideanSpace.single] at hx
  · have hx := congrArg (fun φ ↦ (φ (EuclideanSpace.single (1 : Fin 4) 1) : FlatSpace 3) 0) h
    rw [carrollianBoost_apply_zero] at hx; simp [EuclideanSpace.single, Fin.sum_univ_three] at hx
/-- Non-vacuity witness for Lorentz boosts on `(1 + 3)`-dimensional Minkowski spacetime. -/
theorem lorentzBoost_nonvacuity_three :
    let φ := lorentzBoost (n := 3) (0 : Fin 3) 1
    IsOrPres (flatOrientation 3) φ ∧
    (∀ x, pullbackCotensor (fun _ ↦ flatMinkowskiCometric 3) φ x = flatMinkowskiCometric 3) ∧
    pullbackForm φ (flatMinkowskiVolumeForm 3) = flatMinkowskiVolumeForm 3 ∧
    φ ≠ Diffeomorph.refl _ _ ∞ := by
  refine ⟨lorentzBoost_orientationPreserving _ _, lorentzBoost_preserves_minkowskiCometric _ _,
    lorentzBoost_preserves_minkowskiVolumeForm _ _, fun h ↦ ?_⟩
  have hx := congrArg (fun ψ ↦ (ψ (EuclideanSpace.single (0 : Fin 4) 1) : FlatSpace 3)
    (Fin.succ (0 : Fin 3))) h
  rw [lorentzBoost_apply_succ, Diffeomorph.coe_refl, id_eq] at hx
  simp only [EuclideanSpace.single, ↓reduceIte] at hx
  have h1 : Real.sinh 1 = 0 := by simpa [PiLp.single_apply, Fin.reduceEq] using hx
  have hpos : (0 : ℝ) < Real.sinh 1 := by
    rw [Real.sinh_eq]; linarith [Real.exp_lt_exp.mpr (by norm_num : (-1 : ℝ) < 1)]
  linarith
end FlatSpacetimes
end Papers.arxiv_2206_09788
