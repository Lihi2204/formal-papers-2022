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

public import Papers.arxiv_2206_09788.CarrollianManifolds
public import Papers.arxiv_2206_09788.HodgeLift

import Mathlib.Geometry.Manifold.Algebra.Structures

/-!
# Smooth Galilean and Carrollian Hodge Star Operators

This module uses the smooth Hodge lifts of `HodgeLift` to define the four Galilean and Carrollian
Hodge star operators of Section 2 and Appendix A.2 of Fecko (2024):

1. **Galilean Hodge stars**:
   - `GalileanManifold.hodgeStarHParam` and `GalileanManifold.hodgeStarH` (`λ = -1`,
     `\eqref{omegaabcdviahab}`, `\eqref{*onalphawithGalhab}`),
   - `GalileanManifold.hodgeStarKParam` and `GalileanManifold.hodgeStarK` (`λ = (-1)^n`,
     `\eqref{omegaabcdviakab1}`, `\eqref{*e^1e^n3}`),
   - `GalileanManifold.hodgeStar`: the canonical hybrid operator using `hodgeStarH` for
     `p < n + 1` and `hodgeStarK` for `p = n + 1`.
2. **Carrollian Hodge stars**:
   - `CarrollianManifold.hodgeStarHParam` and `CarrollianManifold.hodgeStarH`
     (`λ = -1`, `μ = (-1)^n`, `\eqref{omegaabcdviatildehab}`, `\eqref{*onalphawithCartildehab}`),
   - `CarrollianManifold.hodgeStarKParam` and `CarrollianManifold.hodgeStarK` (`λ = 1`,
     `\eqref{omegaabcdviatildekab1}`, `\eqref{*e^02}`),
   - `CarrollianManifold.hodgeStar`: the canonical hybrid operator using `hodgeStarK` for
     `p = 0` and `hodgeStarH` for `p > 0`.
-/

public section

noncomputable section

open Bundle Module Set TauCeti
open scoped ContDiff Manifold Topology

namespace Papers.arxiv_2206_09788

/-! ### 1. Dual Top-Form Inverse Identity on Oriented Manifolds -/

section DualTopFormSmooth

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]
  [FiniteDimensional ℝ E] [IsManifold I ∞ M]

private lemma volumeForm_mul_dualTopForm_eq_one {n : ℕ}
    (Ω : SmoothForm I M ℝ (n + 1))
    (ΩTilde : ∀ x : M, (TangentSpace I x →L[ℝ] ℝ) [⋀^Fin (n + 1)]→L[ℝ] ℝ)
    (hex : ∀ x : M, ∃ g : Basis (Fin (n + 1)) ℝ (TangentSpace I x),
      Ω.1 x = frameVolumeForm g ∧ ΩTilde x = frameDualTopForm g)
    (x : M) (e : Basis (Fin (n + 1)) ℝ (TangentSpace I x)) :
    Ω.1 x e * ΩTilde x (continuousDualBasis e) = 1 := by
  obtain ⟨g, hΩ, hΩT⟩ := hex x
  have h2 : ΩTilde x (continuousDualBasis e) =
      (e.toMatrix g).det * ΩTilde x (continuousDualBasis g) := by
    have hev := AlternatingMap.congr_fun
      (AlternatingMap.eq_smul_basis_det (continuousDualBasis g) (ΩTilde x).toAlternatingMap)
      (continuousDualBasis e)
    change ΩTilde x (continuousDualBasis e) =
      ΩTilde x (continuousDualBasis g) *
        (continuousDualBasis g).det (continuousDualBasis e) at hev
    rw [hev, Basis.det_apply, ← Matrix.det_transpose, mul_comm]
    congr 1; congr 1; ext i j
    rw [Matrix.transpose_apply, Basis.toMatrix_apply, continuousDualBasis_changeOfBasis g e i]
    simp [Basis.repr_self, Finsupp.single_apply, eq_comm]
  rw [hΩ, frameVolumeForm_apply, h2, hΩT, frameDualTopForm_apply_self, mul_one]
  have hmul := congrArg Matrix.det (g.toMatrix_mul_toMatrix_flip e)
  rwa [Matrix.det_mul, Matrix.det_one] at hmul

end DualTopFormSmooth

/-! ### 2. The Four Galilean and Carrollian Hodge Star Operators -/

section GalileanAndCarrollianHodge

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]
  [FiniteDimensional ℝ E] [IsManifold I ∞ M]

namespace GalileanManifold

variable {n : ℕ} {o : Manifold.Orientation I M (Fin (n + 1))}
  (G : GalileanManifold I M o)

/-- Scaled rank-`(0, 2)` tensor field `lam • (ξ ⊗ ξ)` on a Galilean manifold. -/
@[expose] def kField (lam : ℝ) (x : M) :
    TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ :=
  LinearMap.toContinuousLinearMap
    { toFun := fun u ↦ (lam * G.xi.1 x ![u]) • covectorOfOneForm (G.xi.1 x)
      map_add' := fun u₁ u₂ ↦ by
        have hadd : G.xi.1 x ![u₁ + u₂] = G.xi.1 x ![u₁] + G.xi.1 x ![u₂] := by
          rw [← covectorOfOneForm_apply, map_add,
            covectorOfOneForm_apply, covectorOfOneForm_apply]
        rw [hadd, mul_add, add_smul]
      map_smul' := fun c u ↦ by
        have hsmul : G.xi.1 x ![c • u] = c * G.xi.1 x ![u] := by
          rw [← covectorOfOneForm_apply, map_smul, smul_eq_mul, covectorOfOneForm_apply]
        rw [hsmul, RingHom.id_apply]
        ext v; simp only [smul_apply, smul_eq_mul]; ring }

@[simp]
theorem kField_apply (lam : ℝ) (x : M) (u v : TangentSpace I x) :
    G.kField lam x u v = lam * (G.xi.1 x ![u] * G.xi.1 x ![v]) := by
  simp only [kField, LinearMap.coe_toContinuousLinearMap', LinearMap.coe_mk, AddHom.coe_mk,
    smul_apply, covectorOfOneForm_apply, smul_eq_mul, mul_assoc]

private lemma kField_smooth (lam : ℝ) (x₀ : M) (b : Basis (Fin (n + 1)) ℝ E)
    (i j : Fin (n + 1)) :
    ContMDiffAt I 𝓘(ℝ, ℝ) ∞
      (fun y ↦ @dite ℝ (y ∈ (trivializationAt E (TangentSpace I) x₀).baseSet)
        (Classical.propDecidable _)
        (fun hy ↦ G.kField lam y
          ((trivializationAt E (TangentSpace I) x₀).basisAt b hy i)
          ((trivializationAt E (TangentSpace I) x₀).basisAt b hy j))
        (fun _ ↦ 0)) x₀ := by
  let e₀ := trivializationAt E (TangentSpace I) x₀
  have hx₀ : x₀ ∈ e₀.baseSet := FiberBundle.mem_baseSet_trivializationAt' x₀
  have hξ (idx : Fin (n + 1)) :=
    (isSmoothForm_iff_forall_contMDiffAt_trivializationAt_apply.mp G.xi.isSmoothForm)
      x₀ (fun _ : Fin 1 ↦ b idx)
  refine ((contMDiffAt_const (c := lam)).mul ((hξ i).mul (hξ j))).congr_of_eventuallyEq ?_
  filter_upwards [e₀.open_baseSet.mem_nhds hx₀] with y hy
  rw [Pi.mul_apply, Pi.mul_apply, dite_eq_left_of_eq_true (eq_true hy), G.kField_apply]
  have hbas (idx : Fin (n + 1)) :
      ![e₀.basisAt b hy idx] = e₀.symmL ℝ y ∘ (fun _ : Fin 1 ↦ b idx) := by
    ext k; fin_cases k; exact TauCeti.Manifold.basisAt_apply (e := e₀) (b := b) (hx := hy) idx
  rw [hbas i, hbas j]

/-- Parameterized Galilean Hodge star `*_{λ h, ω}` constructed by raising indices of the canonical
volume form `ω` with `λ • h` (`\eqref{omegaabcdviahab}`, `\eqref{*onalphawithlambdaGalhab}`). -/
def hodgeStarHParam (lam : ℝ) {p q : ℕ} (hpq : p + q = n + 1) :
    SmoothForm I M ℝ p →ₗ[ℝ] SmoothForm I M ℝ q :=
  SmoothForm.hodgeRaiseLinear (model_finrank_eq_of_orientation o)
    (fun x ↦ lam • G.h x)
    (fun x₀ b i j ↦
      ((contMDiffAt_const (c := lam)).mul (G.h_smooth x₀ b i j)).congr_of_eventuallyEq (by
        filter_upwards [(trivializationAt E (TangentSpace I) x₀).open_baseSet.mem_nhds
          (FiberBundle.mem_baseSet_trivializationAt' x₀)] with y hy
        rw [Pi.mul_apply, dite_eq_left_of_eq_true (eq_true hy),
          dite_eq_left_of_eq_true (eq_true hy), smul_apply, smul_apply, smul_eq_mul]))
    G.volumeForm hpq

/-- Canonical `h`-based Galilean Hodge star (`λ = -1`, `\eqref{fixlambdaandhij}`,
`\eqref{*onalphawithGalhab}`). -/
def hodgeStarH {p q : ℕ} (hpq : p + q = n + 1) :
    SmoothForm I M ℝ p →ₗ[ℝ] SmoothForm I M ℝ q :=
  G.hodgeStarHParam (-1) hpq

/-- Parameterized Galilean Hodge star `*_{λ k, ω̃}` constructed by lowering indices of the
canonical top-degree polyvector `ω̃` with `λ • k` where `k = ξ ⊗ ξ`
(`\eqref{omegaabcdviakab1}`). -/
def hodgeStarKParam (lam : ℝ) {p q : ℕ} (hpq : p + q = n + 1) :
    SmoothForm I M ℝ p →ₗ[ℝ] SmoothForm I M ℝ q :=
  SmoothForm.hodgeLowerLinear (model_finrank_eq_of_orientation o)
    (G.kField lam) (G.kField_smooth lam) G.dualTopFormAt
    (isSmoothForm_topPolyvector_of_volumeForm G.volumeForm G.dualTopFormAt
      (volumeForm_mul_dualTopForm_eq_one G.volumeForm G.dualTopFormAt fun x ↦ by
        obtain ⟨g, hg⟩ := G.exists_adaptedBasis x
        exact ⟨g, by rw [G.coe_volumeForm, G.volumeFormAt_eq_of_adapted hg],
          G.dualTopFormAt_eq_of_adapted hg⟩))
    hpq

/-- Canonical `k`-based Galilean Hodge star (`λ = (-1)^n`, `\eqref{*e^1e^n3}`). -/
def hodgeStarK {p q : ℕ} (hpq : p + q = n + 1) :
    SmoothForm I M ℝ p →ₗ[ℝ] SmoothForm I M ℝ q :=
  G.hodgeStarKParam ((-1 : ℝ) ^ n) hpq

/-- Canonical Galilean Hodge star operator `* : Ω^p(M) → Ω^{1 + n - p}(M)`, using `hodgeStarH`
for `p < n + 1` (`\eqref{starGalilei1}`) and `hodgeStarK` for `p = n + 1`
(`\eqref{*Galkabp=n+1_2}`). -/
def hodgeStar {p q : ℕ} (hpq : p + q = n + 1) :
    SmoothForm I M ℝ p →ₗ[ℝ] SmoothForm I M ℝ q :=
  if p = n + 1 then G.hodgeStarK hpq else G.hodgeStarH hpq

theorem hodgeStarHParam_apply_at (lam : ℝ) {p q : ℕ} (hpq : p + q = n + 1)
    (α : SmoothForm I M ℝ p) (x : M) :
    (G.hodgeStarHParam lam hpq α).1 x =
      hodgeRaiseAt (tangentSpace_finrank_eq (model_finrank_eq_of_orientation o) x)
        (lam • G.h x) (G.volumeFormAt x) hpq (α.1 x) := by
  rw [hodgeStarHParam.eq_def, SmoothForm.hodgeRaiseLinear_apply, SmoothForm.hodgeRaise_apply_at,
    G.coe_volumeForm]

theorem hodgeStarH_apply_at {p q : ℕ} (hpq : p + q = n + 1)
    (α : SmoothForm I M ℝ p) (x : M) :
    (G.hodgeStarH hpq α).1 x = (G.hodgeStarHParam (-1) hpq α).1 x :=
  congrArg (fun L : SmoothForm I M ℝ p →ₗ[ℝ] SmoothForm I M ℝ q ↦ (L α).1 x)
    (hodgeStarH.eq_def G hpq)

theorem hodgeStarKParam_apply_at (lam : ℝ) {p q : ℕ} (hpq : p + q = n + 1)
    (α : SmoothForm I M ℝ p) (x : M) :
    (G.hodgeStarKParam lam hpq α).1 x =
      hodgeLowerAt (tangentSpace_finrank_eq (model_finrank_eq_of_orientation o) x)
        (G.kField lam x) (G.dualTopFormAt x) hpq (α.1 x) := by
  rw [hodgeStarKParam.eq_def, SmoothForm.hodgeLowerLinear_apply, SmoothForm.hodgeLower_apply_at]

theorem hodgeStarK_apply_at {p q : ℕ} (hpq : p + q = n + 1)
    (α : SmoothForm I M ℝ p) (x : M) :
    (G.hodgeStarK hpq α).1 x = (G.hodgeStarKParam ((-1 : ℝ) ^ n) hpq α).1 x :=
  congrArg (fun L : SmoothForm I M ℝ p →ₗ[ℝ] SmoothForm I M ℝ q ↦ (L α).1 x)
    (hodgeStarK.eq_def G hpq)

theorem hodgeStar_eq_hodgeStarH {p q : ℕ} (hpq : p + q = n + 1) (hp : p ≠ n + 1) :
    G.hodgeStar hpq = G.hodgeStarH hpq := by
  rw [hodgeStar.eq_def]
  exact ite_eq_right_iff.mpr fun h ↦ absurd h hp

theorem hodgeStar_eq_hodgeStarK {p q : ℕ} (hpq : p + q = n + 1) (hp : p = n + 1) :
    G.hodgeStar hpq = G.hodgeStarK hpq := by
  rw [hodgeStar.eq_def]
  exact ite_eq_left_iff.mpr fun h ↦ absurd hp h

end GalileanManifold

namespace CarrollianManifold

variable {n : ℕ} {o : Manifold.Orientation I M (Fin (n + 1))}
  (C : CarrollianManifold I M o)

/-- Scaled rank-`(2, 0)` tensor field `lam • (ξ̃ ⊗ ξ̃)` on a Carrollian manifold. -/
@[expose] def kTildeField (lam : ℝ) (x : M) :
    (TangentSpace I x →L[ℝ] ℝ) →L[ℝ] (TangentSpace I x →L[ℝ] ℝ) →L[ℝ] ℝ :=
  let evXi : (TangentSpace I x →L[ℝ] ℝ) →L[ℝ] ℝ :=
    LinearMap.toContinuousLinearMap
      { toFun := fun θ ↦ θ (C.xiTilde x)
        map_add' := fun _ _ ↦ rfl
        map_smul' := fun _ _ ↦ rfl }
  LinearMap.toContinuousLinearMap
    { toFun := fun θ ↦ (lam * θ (C.xiTilde x)) • evXi
      map_add' := fun θ₁ θ₂ ↦ by simp only [add_apply, mul_add, add_smul]
      map_smul' := fun c θ ↦ by
        simp only [smul_apply, smul_eq_mul, RingHom.id_apply]
        ext φ; simp only [smul_apply, smul_eq_mul]; ring }

@[simp]
theorem kTildeField_apply (lam : ℝ) (x : M) (θ φ : TangentSpace I x →L[ℝ] ℝ) :
    C.kTildeField lam x θ φ = lam * (θ (C.xiTilde x) * φ (C.xiTilde x)) := by
  simp only [kTildeField, LinearMap.coe_toContinuousLinearMap', LinearMap.coe_mk, AddHom.coe_mk,
    smul_apply, smul_eq_mul, mul_assoc]

private lemma kTildeField_smooth (lam : ℝ) (x₀ : M) (b : Basis (Fin (n + 1)) ℝ E)
    (i j : Fin (n + 1)) :
    ContMDiffAt I 𝓘(ℝ, ℝ) ∞
      (fun y ↦ @dite ℝ (y ∈ (trivializationAt E (TangentSpace I) x₀).baseSet)
        (Classical.propDecidable _)
        (fun hy ↦ C.kTildeField lam y
          (continuousDualBasis ((trivializationAt E (TangentSpace I) x₀).basisAt b hy) i)
          (continuousDualBasis ((trivializationAt E (TangentSpace I) x₀).basisAt b hy) j))
        (fun _ ↦ 0)) x₀ := by
  let e₀ := trivializationAt E (TangentSpace I) x₀
  have hx₀ : x₀ ∈ e₀.baseSet := FiberBundle.mem_baseSet_trivializationAt' x₀
  have hcoord := ((contMDiffAt_totalSpace_iff
    (f := fun x ↦ TotalSpace.mk' E x (C.xiTilde x))).mp (C.xiTilde_smooth x₀)).2
  change ContMDiffAt I 𝓘(ℝ, E) ∞
    (fun x ↦ (e₀ (TotalSpace.mk' E x (C.xiTilde x))).2) x₀ at hcoord
  let lin (idx : Fin (n + 1)) : E →L[ℝ] ℝ :=
    (ContinuousLinearMap.proj (R := ℝ) (ι := Fin (n + 1)) (φ := fun _ ↦ ℝ) idx).comp
      b.equivFun.toContinuousLinearEquiv.toContinuousLinearMap
  have hcomp (idx : Fin (n + 1)) :
      ContMDiffAt I 𝓘(ℝ, ℝ) ∞
        (fun y ↦ lin idx (e₀ (TotalSpace.mk' E y (C.xiTilde y))).2) x₀ :=
    (lin idx).contDiff.contMDiff.contMDiffAt.comp x₀ hcoord
  refine ((contMDiffAt_const (c := lam)).mul ((hcomp i).mul (hcomp j))).congr_of_eventuallyEq ?_
  filter_upwards [e₀.open_baseSet.mem_nhds hx₀] with y hy
  rw [Pi.mul_apply, Pi.mul_apply, dite_eq_left_of_eq_true (eq_true hy), C.kTildeField_apply]
  have heval (idx : Fin (n + 1)) :
      continuousDualBasis (e₀.basisAt b hy) idx (C.xiTilde y) =
        lin idx (e₀ (TotalSpace.mk' E y (C.xiTilde y))).2 := by
    have hv_eq : C.xiTilde y =
        ∑ k, b.equivFun (e₀ (TotalSpace.mk' E y (C.xiTilde y))).2 k • e₀.basisAt b hy k := by
      have h1 : (e₀ (TotalSpace.mk' E y (C.xiTilde y))).2 =
          ∑ k, b.equivFun (e₀ (TotalSpace.mk' E y (C.xiTilde y))).2 k • b k :=
        (b.sum_repr (e₀ (TotalSpace.mk' E y (C.xiTilde y))).2).symm
      have h2 : e₀.symmL ℝ y (e₀ (TotalSpace.mk' E y (C.xiTilde y))).2 = C.xiTilde y := by
        rw [Trivialization.symmL_apply]
        · exact e₀.symm_apply_apply_mk hy (C.xiTilde y)
        · exact hy
      conv_lhs => rw [← h2, h1, map_sum]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [map_smul, TauCeti.Manifold.basisAt_apply (e := e₀) (b := b) (hx := hy) k]
    rw [continuousDualBasis_apply]
    conv_lhs => arg 1; arg 2; rw [hv_eq]
    rw [Basis.repr_sum_self]; rfl
  rw [heval i, heval j]

/-- Parameterized Carrollian Hodge star `*_{λ h̃, μ ω̃}` constructed by lowering indices of
`μ • ω̃` with `λ • h̃` (`\eqref{omegaabcdviatildehab}`, `\eqref{omega0ijklpropor}`). -/
def hodgeStarHParam (lam mu : ℝ) {p q : ℕ} (hpq : p + q = n + 1) :
    SmoothForm I M ℝ p →ₗ[ℝ] SmoothForm I M ℝ q :=
  SmoothForm.hodgeLowerLinear (model_finrank_eq_of_orientation o)
    (fun x ↦ lam • C.hTilde x)
    (fun x₀ b i j ↦
      ((contMDiffAt_const (c := lam)).mul (C.hTilde_smooth x₀ b i j)).congr_of_eventuallyEq (by
        filter_upwards [(trivializationAt E (TangentSpace I) x₀).open_baseSet.mem_nhds
          (FiberBundle.mem_baseSet_trivializationAt' x₀)] with y hy
        rw [Pi.mul_apply, dite_eq_left_of_eq_true (eq_true hy),
          dite_eq_left_of_eq_true (eq_true hy), smul_apply, smul_apply, smul_eq_mul]))
    (fun x ↦ mu • C.dualTopFormAt x)
    (fun x₀ b c ↦ by
      have hbase := isSmoothForm_topPolyvector_of_volumeForm C.volumeForm C.dualTopFormAt
        (volumeForm_mul_dualTopForm_eq_one C.volumeForm C.dualTopFormAt fun x ↦ by
          obtain ⟨g, hg⟩ := C.exists_adaptedBasis x
          exact ⟨g, by rw [C.coe_volumeForm, C.volumeFormAt_eq_of_adapted hg],
            C.dualTopFormAt_eq_of_adapted hg⟩) x₀ b c
      refine ((contMDiffAt_const (c := mu)).mul hbase).congr_of_eventuallyEq ?_
      filter_upwards [(trivializationAt E (TangentSpace I) x₀).open_baseSet.mem_nhds
        (FiberBundle.mem_baseSet_trivializationAt' x₀)] with y hy
      rw [Pi.mul_apply, dite_eq_left_of_eq_true (eq_true hy),
        dite_eq_left_of_eq_true (eq_true hy), ContinuousAlternatingMap.smul_apply, smul_eq_mul])
    hpq

/-- Canonical `h̃`-based Carrollian Hodge star (`λ = -1`, `μ = (-1)^n`,
`\eqref{needfulfill3}`, `\eqref{*onalphawithCartildehab}`). -/
def hodgeStarH {p q : ℕ} (hpq : p + q = n + 1) :
    SmoothForm I M ℝ p →ₗ[ℝ] SmoothForm I M ℝ q :=
  C.hodgeStarHParam (-1) ((-1 : ℝ) ^ n) hpq

/-- Parameterized Carrollian Hodge star `*_{λ k̃, ω}` constructed by raising indices of the
canonical volume form `ω` with `λ • k̃` where `k̃ = ξ̃ ⊗ ξ̃` (`\eqref{omegaabcdviatildekab1}`). -/
def hodgeStarKParam (lam : ℝ) {p q : ℕ} (hpq : p + q = n + 1) :
    SmoothForm I M ℝ p →ₗ[ℝ] SmoothForm I M ℝ q :=
  SmoothForm.hodgeRaiseLinear (model_finrank_eq_of_orientation o)
    (C.kTildeField lam) (C.kTildeField_smooth lam) C.volumeForm hpq

/-- Canonical `k̃`-based Carrollian Hodge star (`λ = 1`, `\eqref{*e^02}`). -/
def hodgeStarK {p q : ℕ} (hpq : p + q = n + 1) :
    SmoothForm I M ℝ p →ₗ[ℝ] SmoothForm I M ℝ q :=
  C.hodgeStarKParam 1 hpq

/-- Canonical Carrollian Hodge star operator `* : Ω^p(M) → Ω^{1 + n - p}(M)`, using `hodgeStarK`
for `p = 0` (`\eqref{*Cartildekabp=0_2}`) and `hodgeStarH` for `p > 0`
(`\eqref{starCarroll1}`). -/
def hodgeStar {p q : ℕ} (hpq : p + q = n + 1) :
    SmoothForm I M ℝ p →ₗ[ℝ] SmoothForm I M ℝ q :=
  if p = 0 then C.hodgeStarK hpq else C.hodgeStarH hpq

theorem hodgeStarHParam_apply_at (lam mu : ℝ) {p q : ℕ} (hpq : p + q = n + 1)
    (α : SmoothForm I M ℝ p) (x : M) :
    (C.hodgeStarHParam lam mu hpq α).1 x =
      hodgeLowerAt (tangentSpace_finrank_eq (model_finrank_eq_of_orientation o) x)
        (lam • C.hTilde x) (mu • C.dualTopFormAt x) hpq (α.1 x) := by
  rw [hodgeStarHParam.eq_def, SmoothForm.hodgeLowerLinear_apply, SmoothForm.hodgeLower_apply_at]

theorem hodgeStarH_apply_at {p q : ℕ} (hpq : p + q = n + 1)
    (α : SmoothForm I M ℝ p) (x : M) :
    (C.hodgeStarH hpq α).1 x = (C.hodgeStarHParam (-1) ((-1 : ℝ) ^ n) hpq α).1 x :=
  congrArg (fun L : SmoothForm I M ℝ p →ₗ[ℝ] SmoothForm I M ℝ q ↦ (L α).1 x)
    (hodgeStarH.eq_def C hpq)

theorem hodgeStarKParam_apply_at (lam : ℝ) {p q : ℕ} (hpq : p + q = n + 1)
    (α : SmoothForm I M ℝ p) (x : M) :
    (C.hodgeStarKParam lam hpq α).1 x =
      hodgeRaiseAt (tangentSpace_finrank_eq (model_finrank_eq_of_orientation o) x)
        (C.kTildeField lam x) (C.volumeFormAt x) hpq (α.1 x) := by
  rw [hodgeStarKParam.eq_def, SmoothForm.hodgeRaiseLinear_apply, SmoothForm.hodgeRaise_apply_at,
    C.coe_volumeForm]

theorem hodgeStarK_apply_at {p q : ℕ} (hpq : p + q = n + 1)
    (α : SmoothForm I M ℝ p) (x : M) :
    (C.hodgeStarK hpq α).1 x = (C.hodgeStarKParam 1 hpq α).1 x :=
  congrArg (fun L : SmoothForm I M ℝ p →ₗ[ℝ] SmoothForm I M ℝ q ↦ (L α).1 x)
    (hodgeStarK.eq_def C hpq)

theorem hodgeStar_eq_hodgeStarK {p q : ℕ} (hpq : p + q = n + 1) (hp : p = 0) :
    C.hodgeStar hpq = C.hodgeStarK hpq := by
  rw [hodgeStar.eq_def]
  exact ite_eq_left_iff.mpr fun h ↦ absurd hp h

theorem hodgeStar_eq_hodgeStarH {p q : ℕ} (hpq : p + q = n + 1) (hp : p ≠ 0) :
    C.hodgeStar hpq = C.hodgeStarH hpq := by
  rw [hodgeStar.eq_def]
  exact ite_eq_right_iff.mpr fun h ↦ absurd h hp

end CarrollianManifold

end GalileanAndCarrollianHodge

end Papers.arxiv_2206_09788
