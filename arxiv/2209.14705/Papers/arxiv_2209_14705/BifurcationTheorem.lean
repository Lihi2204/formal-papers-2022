module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nicola Vassena, "Structural conditions for
   saddle-node bifurcations in chemical reaction networks", arXiv:2209.14705,
   https://arxiv.org/abs/2209.14705v2, DOI: https://doi.org/10.1137/22M1527933. Original paper
   copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2209_14705.StableManifold
public import Papers.arxiv_2209_14705.SpectralContinuity

import PaperLib.Analysis.Bifurcation.LyapunovSchmidt
import PaperLib.Analysis.Bifurcation.ScalarNormalForm
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import TauCeti.Analysis.Calculus.SecondDerivative

/-!
# Saddle-Node Bifurcation Theorem

This module formalizes parts 1–3 of the saddle-node bifurcation theorem (`arXiv:2209.14705`) for
one-parameter ODEs $\dot{x} = g(x, \lambda)$ in $\mathbb{R}^M$ under standard Lean axioms,
building on `StableManifold` and `SpectralContinuity`.

## Main declarations

- `Papers.«arxiv-2209.14705».saddleNodeBifurcation`: given an equilibrium $(x_0, \lambda_0)$
  satisfying `(SN1)`, `(SN2)`, and `(SN3)`, establishes the smooth fold curve $(x(s), \lambda(s))$
  tangent to $(M \to \mathbb{R}) \times \{\lambda_0\}$, the exact count of local equilibria across
  the turning point determined by the sign of
  `-(w ⬝ᵥ D²_x g(x₀, λ₀)[v, v]) / (w ⬝ᵥ ∂_λ g(x₀, λ₀))`, and hyperbolicity of the two
  bifurcated branches with local stable manifold dimensions `κ` and `κ + 1`.
-/

public section

open Filter Metric NormedSpace Set Topology
open scoped ContDiff Matrix

namespace Papers.arxiv_2209_14705

section SaddleNodeBifurcation

private lemma continuousAt_finset_sum' {α ι : Type*} [TopologicalSpace α]
    (s : Finset ι) (f : ι → α → ℝ) {x₀ : α}
    (hf : ∀ i ∈ s, ContinuousAt (f i) x₀) :
    ContinuousAt (fun x ↦ ∑ i ∈ s, f i x) x₀ := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using continuousAt_const
  | @insert a s ha ih =>
    have heq : (fun x ↦ ∑ i ∈ insert a s, f i x) = fun x ↦ f a x + ∑ i ∈ s, f i x := by
      funext x; exact Finset.sum_insert ha
    rw [heq]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma continuousAt_finset_prod' {α ι : Type*} [TopologicalSpace α]
    (s : Finset ι) (f : ι → α → ℝ) {x₀ : α}
    (hf : ∀ i ∈ s, ContinuousAt (f i) x₀) :
    ContinuousAt (fun x ↦ ∏ i ∈ s, f i x) x₀ := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using continuousAt_const
  | @insert a s ha ih =>
    have heq : (fun x ↦ ∏ i ∈ insert a s, f i x) = fun x ↦ f a x * ∏ i ∈ s, f i x := by
      funext x; exact Finset.prod_insert ha
    rw [heq]
    exact (hf a (Finset.mem_insert_self a s)).mul
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma hasHyperbolicStableDim_congr {M : Type*} [Fintype M] [DecidableEq M]
    {g₁ g₂ : (M → ℝ) → ℝ → (M → ℝ)} {lam₁ lam₂ : ℝ} {x_eq : M → ℝ} {d : ℕ}
    (h : ∀ x, g₁ x lam₁ = g₂ x lam₂) :
    HasHyperbolicStableDim g₁ lam₁ x_eq d ↔ HasHyperbolicStableDim g₂ lam₂ x_eq d := by
  have heq : (fun x ↦ g₁ x lam₁) = fun x ↦ g₂ x lam₂ := funext h
  rw [hasHyperbolicStableDim_iff, hasHyperbolicStableDim_iff]
  refine and_congr (by simp only [spatialJacobian_def, heq])
    (exists_congr fun P ↦ exists_congr fun r₀ ↦ and_congr Iff.rfl (and_congr Iff.rfl
      (and_congr Iff.rfl (forall₂_congr fun r _ ↦ exists_congr fun ρ ↦ ?_))))
  rw [heq]

private lemma det_eq_mul_deriv_of_rankOne {M : Type*} [Fintype M] [DecidableEq M]
    {L₀ : (M → ℝ) →L[ℝ] (M → ℝ)} {v w : M → ℝ} {φ₀ ℓ₀ : (M → ℝ) →L[ℝ] ℝ}
    (hφ₀ : φ₀ v = 1) (hker : L₀.ker = Submodule.span ℝ {v})
    (hℓ₀ : ℓ₀ w = 1) (hrange : L₀.range = ℓ₀.ker)
    {L : ℝ → (M → ℝ) →L[ℝ] (M → ℝ)} (hL0 : L 0 = L₀) (hLc : ContinuousAt L 0)
    {u : ℝ → (M → ℝ)} {α : ℝ → ℝ} {ε : ℝ}
    (hu_dom : ∀ s, u s - v ∈ (Bifurcation.LyapunovSchmidtSplitting.ofRankOne
      L₀ v φ₀ hφ₀ hker w ℓ₀ hℓ₀ hrange).domCompl)
    (hprojR : ∀ s ∈ Ioo (-ε) ε,
      (Bifurcation.LyapunovSchmidtSplitting.ofRankOne
        L₀ v φ₀ hφ₀ hker w ℓ₀ hℓ₀ hrange).projRange (L s (u s)) = 0)
    (hα : ∀ s ∈ Ioo (-ε) ε, α s = ℓ₀ (L s (u s))) :
    ∃ (c₀ : ℝ) (d_dom : ℝ → ℝ), c₀ ≠ 0 ∧ d_dom 0 = 1 ∧ ContinuousAt d_dom 0 ∧
      ∀ s ∈ Ioo (-ε) ε,
        c₀ * (LinearMap.toMatrix (Pi.basisFun ℝ M) (Pi.basisFun ℝ M)
          (L s).toLinearMap).det = α s * d_dom s := by
  classical
  let S := Bifurcation.LyapunovSchmidtSplitting.ofRankOne L₀ v φ₀ hφ₀ hker w ℓ₀ hℓ₀ hrange
  let e_ker : ℝ ≃ₗ[ℝ] L₀.ker :=
    { toFun := fun c ↦ ⟨c • v, hker ▸ Submodule.mem_span_singleton.mpr ⟨c, rfl⟩⟩
      map_add' := fun a b ↦ Subtype.ext (add_smul a b v)
      map_smul' := fun a b ↦ Subtype.ext (by simp [smul_smul])
      invFun := fun y ↦ φ₀ y.1
      left_inv := fun c ↦ by simp [hφ₀]
      right_inv := fun y ↦ Subtype.ext <| by
        have hy2 : y.1 ∈ Submodule.span ℝ {v} := hker ▸ y.2
        obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp hy2
        simp [← hc, hφ₀] }
  let e_dom0 : (ℝ × S.domCompl) ≃ₗ[ℝ] (M → ℝ) :=
    (e_ker.prodCongr (LinearEquiv.refl ℝ S.domCompl)).trans S.domEquiv.toLinearEquiv
  have hcodom : S.codomCompl = Submodule.span ℝ {w} :=
    Bifurcation.LyapunovSchmidtSplitting.codomCompl_ofRankOne L₀ v φ₀ hφ₀ hker w ℓ₀ hℓ₀ hrange
  let e_coker : ℝ ≃ₗ[ℝ] S.codomCompl :=
    { toFun := fun c ↦ ⟨c • w, hcodom.symm ▸ Submodule.mem_span_singleton.mpr ⟨c, rfl⟩⟩
      map_add' := fun a b ↦ Subtype.ext (add_smul a b w)
      map_smul' := fun a b ↦ Subtype.ext (by simp [smul_smul])
      invFun := fun y ↦ ℓ₀ y.1
      left_inv := fun c ↦ by simp [hℓ₀]
      right_inv := fun y ↦ Subtype.ext <| by
        have hy2 : y.1 ∈ Submodule.span ℝ {w} := hcodom ▸ y.2
        obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp hy2
        simp [← hc, hℓ₀] }
  let e_codom : (ℝ × S.domCompl) ≃ₗ[ℝ] (M → ℝ) :=
    (e_coker.prodCongr S.equivRange.toLinearEquiv).trans S.codomEquiv.toLinearEquiv
  have he_codom_symm (y : M → ℝ) :
      e_codom.symm y = (ℓ₀ y, S.equivRange.symm (S.projRange y)) := by
    apply Prod.ext
    · change ℓ₀ (S.projCoker y : M → ℝ) = ℓ₀ y
      rw [Bifurcation.LyapunovSchmidtSplitting.coe_projCoker_ofRankOne,
        map_smul, hℓ₀, smul_eq_mul, mul_one]
    · simp [e_codom]
  let d_dom : ℕ := Module.finrank ℝ S.domCompl
  let b_dom : Module.Basis (Fin d_dom) ℝ S.domCompl := Module.finBasis ℝ S.domCompl
  let b_unit : Module.Basis Unit ℝ ℝ := Module.Basis.singleton Unit ℝ
  let b : Module.Basis (Unit ⊕ Fin d_dom) ℝ (ℝ × S.domCompl) := b_unit.prod b_dom
  let Shear (s : ℝ) : (ℝ × S.domCompl) →ₗ[ℝ] (ℝ × S.domCompl) :=
    { toFun := fun p ↦ (p.1, p.2 + p.1 • ⟨u s - v, hu_dom s⟩)
      map_add' := fun p q ↦ Prod.ext rfl (Subtype.ext (by simp [add_smul]; abel))
      map_smul' := fun r p ↦ Prod.ext rfl (by simp [smul_add, smul_smul]) }
  have hShear_mat (s : ℝ) : LinearMap.toMatrix b b (Shear s) =
      Matrix.fromBlocks (1 : Matrix Unit Unit ℝ) 0
        (Matrix.of fun i _ ↦ b_dom.repr ⟨u s - v, hu_dom s⟩ i)
        (1 : Matrix (Fin d_dom) (Fin d_dom) ℝ) := by
    ext i j
    cases i <;> cases j
    · simp [b, b_unit, Shear, LinearMap.toMatrix_apply, Module.Basis.prod_repr_inl]
    · simp [b, b_unit, Shear, LinearMap.toMatrix_apply, Module.Basis.prod_repr_inl]
    · simp [b, b_unit, Shear, LinearMap.toMatrix_apply, Module.Basis.prod_repr_inr]
    · simp [b, Shear, LinearMap.toMatrix_apply, Module.Basis.prod_repr_inr,
        show (⟨0, (Submodule.zero_mem S.domCompl)⟩ : S.domCompl) = 0 from rfl,
        Matrix.one_apply, Finsupp.single_apply, eq_comm]
  have hShear_det (s : ℝ) : LinearMap.det (Shear s) = 1 := by
    rw [← LinearMap.det_toMatrix b, hShear_mat s, Matrix.det_fromBlocks_zero₁₂,
      Matrix.det_one, Matrix.det_one, mul_one]
  let R_dom (s : ℝ) : S.domCompl →ₗ[ℝ] S.domCompl :=
    S.equivRange.symm.toLinearMap ∘ₗ S.projRange.toLinearMap ∘ₗ
      (L s).toLinearMap ∘ₗ S.domCompl.subtype
  let B_dom (s : ℝ) : Matrix (Fin d_dom) (Fin d_dom) ℝ :=
    LinearMap.toMatrix b_dom b_dom (R_dom s)
  have hB0 : B_dom 0 = 1 := by
    have hR0 : R_dom 0 = LinearMap.id := LinearMap.ext fun z ↦ Subtype.ext <| by
      change (S.equivRange.symm (S.projRange (L 0 z)) : M → ℝ) = z
      rw [hL0, S.projRange_apply_domCompl, S.equivRange.symm_apply_apply]
    rw [show B_dom 0 = LinearMap.toMatrix b_dom b_dom (R_dom 0) from rfl, hR0,
      LinearMap.toMatrix_id]
  have hB_cont : ContinuousAt (fun s ↦ (B_dom s).det) 0 := by
    have hentry : ∀ i j : Fin d_dom, ContinuousAt (fun s ↦ B_dom s i j) 0 := fun i j ↦ by
      have heq : (fun s ↦ B_dom s i j) =
          fun s ↦ b_dom.repr (S.equivRange.symm (S.projRange (L s (b_dom j : M → ℝ)))) i := by
        funext s; simp [B_dom, R_dom, LinearMap.toMatrix_apply]
      rw [heq]
      have h1 : ContinuousAt (fun s ↦ L s (b_dom j : M → ℝ)) 0 :=
        (ContinuousLinearMap.apply ℝ (M → ℝ) (b_dom j : M → ℝ)).continuous.continuousAt.comp hLc
      have h2 : ContinuousAt (fun s ↦ S.equivRange.symm (S.projRange (L s (b_dom j : M → ℝ))))
          0 := (S.equivRange.symm.continuous.comp S.projRange.continuous).continuousAt.comp h1
      have h3 : Continuous (fun z : S.domCompl ↦ b_dom.repr z i) :=
        (b_dom.coord i).continuous_of_finiteDimensional
      exact h3.continuousAt.comp h2
    rw [show (fun s ↦ (B_dom s).det) = fun s ↦ ∑ σ : Equiv.Perm (Fin d_dom),
        ((Equiv.Perm.sign σ : ℤ) : ℝ) * ∏ i : Fin d_dom, B_dom s (σ i) i by
      funext s; rw [Matrix.det_apply]; simp [Units.smul_def, zsmul_eq_mul]]
    refine continuousAt_finset_sum' _ _ fun σ _ ↦ continuousAt_const.mul ?_
    exact continuousAt_finset_prod' _ _ fun i _ ↦ hentry (σ i) i
  let C_eq : (ℝ × S.domCompl) ≃ₗ[ℝ] (ℝ × S.domCompl) := e_dom0.trans e_codom.symm
  have hc₀ : LinearMap.det C_eq.toLinearMap ≠ 0 := by
    intro hz
    have hid : C_eq.toLinearMap ∘ₗ C_eq.symm.toLinearMap = LinearMap.id := by ext x <;> simp
    have hdet := congrArg LinearMap.det hid
    rw [LinearMap.det_comp, hz, zero_mul, LinearMap.det_id] at hdet
    exact zero_ne_one hdet
  let T (s : ℝ) : (ℝ × S.domCompl) →ₗ[ℝ] (ℝ × S.domCompl) :=
    C_eq.toLinearMap ∘ₗ (e_dom0.symm.toLinearMap ∘ₗ (L s).toLinearMap ∘ₗ e_dom0.toLinearMap) ∘ₗ
      Shear s
  have hT_apply (s : ℝ) (p : ℝ × S.domCompl) :
      T s p = e_codom.symm (L s (e_dom0 (Shear s p))) := by
    simp [T, C_eq]
  have he_dom_inl (s : ℝ) : e_dom0 (Shear s (b (Sum.inl ()))) = u s := by
    have hs1 : (Shear s (b (Sum.inl ())) : ℝ × S.domCompl) = (1, ⟨u s - v, hu_dom s⟩) := by
      simp [b, b_unit, Shear]
    rw [hs1]
    change (1 : ℝ) • v + (u s - v) = u s
    simp
  have he_dom_inr (s : ℝ) (j : Fin d_dom) :
      e_dom0 (Shear s (b (Sum.inr j))) = (b_dom j : M → ℝ) := by
    have hs2 : (Shear s (b (Sum.inr j)) : ℝ × S.domCompl) = (0, b_dom j) := by
      simp [b, Shear]
    rw [hs2]
    change (0 : ℝ) • v + (b_dom j : M → ℝ) = (b_dom j : M → ℝ)
    simp
  refine ⟨LinearMap.det C_eq.toLinearMap, fun s ↦ (B_dom s).det, hc₀, by simp [hB0], hB_cont,
    fun s hs ↦ ?_⟩
  have hT_mat : LinearMap.toMatrix b b (T s) =
      Matrix.fromBlocks (Matrix.of fun _ _ ↦ α s)
        (Matrix.of fun _ j ↦ ℓ₀ (L s (b_dom j : M → ℝ))) 0 (B_dom s) := by
    ext i j
    cases i <;> cases j
    · simp only [LinearMap.toMatrix_apply, hT_apply, he_dom_inl, he_codom_symm]
      change (b_unit.prod b_dom).repr _ (Sum.inl _) = α s
      rw [b_unit.prod_repr_inl, Module.Basis.singleton_repr, hα s hs]
    · simp only [LinearMap.toMatrix_apply, hT_apply, he_dom_inr, he_codom_symm]
      change (b_unit.prod b_dom).repr _ (Sum.inl _) = ℓ₀ (L s (b_dom _ : M → ℝ))
      rw [b_unit.prod_repr_inl, Module.Basis.singleton_repr]
    · simp only [LinearMap.toMatrix_apply, hT_apply, he_dom_inl, he_codom_symm]
      change (b_unit.prod b_dom).repr _ (Sum.inr _) = 0
      rw [b_unit.prod_repr_inr, hprojR s hs, map_zero, map_zero]
      simp
    · simp only [LinearMap.toMatrix_apply, hT_apply, he_dom_inr, he_codom_symm]
      change (b_unit.prod b_dom).repr _ (Sum.inr _) = B_dom s _ _
      rw [b_unit.prod_repr_inr]
      simp [B_dom, R_dom, LinearMap.toMatrix_apply]
  have hT_det1 : LinearMap.det (T s) = α s * (B_dom s).det := by
    rw [← LinearMap.det_toMatrix b, hT_mat, Matrix.det_fromBlocks_zero₂₁, Matrix.det_unique]
    rfl
  have hT_det2 : LinearMap.det (T s) = LinearMap.det C_eq.toLinearMap *
      (LinearMap.toMatrix (Pi.basisFun ℝ M) (Pi.basisFun ℝ M) (L s).toLinearMap).det := by
    have hconj : LinearMap.det
        (e_dom0.symm.toLinearMap ∘ₗ (L s).toLinearMap ∘ₗ e_dom0.toLinearMap) =
        LinearMap.det (L s).toLinearMap := by
      simpa using LinearMap.det_conj (L s).toLinearMap e_dom0.symm
    rw [show T s = C_eq.toLinearMap ∘ₗ
        ((e_dom0.symm.toLinearMap ∘ₗ (L s).toLinearMap ∘ₗ e_dom0.toLinearMap) ∘ₗ
          Shear s) from rfl,
      LinearMap.det_comp, LinearMap.det_comp, hconj, hShear_det s, mul_one,
      LinearMap.det_toMatrix (Pi.basisFun ℝ M)]
  exact hT_det2.symm.trans hT_det1

private lemma exists_lyapunovSchmidt_scalar_branch {M : Type*} [Fintype M] [DecidableEq M]
    {g : (M → ℝ) → ℝ → (M → ℝ)} {Ω : Set ((M → ℝ) × ℝ)} {x₀ : M → ℝ} {lam₀ : ℝ}
    {k : ℕ∞} {κ : ℕ} {v w : M → ℝ}
    (hΩ : IsOpen Ω) (hmem : (x₀, lam₀) ∈ Ω) (hk : (2 : ℕ∞) ≤ k)
    (hg : ContDiffOn ℝ k (fun p : (M → ℝ) × ℝ ↦ g p.1 p.2) Ω)
    (heq : g x₀ lam₀ = 0)
    (hSN1 : IsSN1 (spatialJacobian g x₀ lam₀) κ v w)
    (hSN2 : IsSN2 g x₀ lam₀ w)
    (hSN3 : IsSN3 g x₀ lam₀ v w)
    (hturn_pos : 0 < -(w ⬝ᵥ fderiv ℝ (fun x ↦ fderiv ℝ (fun y ↦ g y lam₀) x) x₀ v v) /
      (w ⬝ᵥ deriv (fun lam ↦ g x₀ lam) lam₀)) :
    let F : ℝ × (M → ℝ) → (M → ℝ) := fun p ↦ g (x₀ + p.2) p.1
    let Ω_F : Set (ℝ × (M → ℝ)) := (fun p : ℝ × (M → ℝ) ↦ (x₀ + p.2, p.1)) ⁻¹' Ω
    have hΩ_F : IsOpen Ω_F :=
      hΩ.preimage ((continuous_const.add continuous_snd).prodMk continuous_fst)
    have hmem_F : (lam₀, (0 : M → ℝ)) ∈ Ω_F := by simpa [Ω_F] using hmem
    have hk0 : ((k : ℕ∞) : WithTop ℕ∞) ≠ 0 :=
      (two_pos.trans_le (WithTop.coe_le_coe.mpr hk)).ne'
    have hF : ContDiffOn ℝ k F Ω_F :=
      hg.comp ((contDiff_const.add contDiff_snd).prodMk contDiff_fst).contDiffOn fun _ h ↦ h
    let L₀ := spatialFDeriv (𝕜 := ℝ) F 0 lam₀
    ∃ (φ₀ ℓ₀ : (M → ℝ) →L[ℝ] ℝ) (hφ₀_v : φ₀ v = 1) (hker : L₀.ker = Submodule.span ℝ {v})
      (hℓ₀_w : ℓ₀ w = 1) (hrange : L₀.range = ℓ₀.ker),
      let S := Bifurcation.LyapunovSchmidtSplitting.ofRankOne
        L₀ v φ₀ hφ₀_v hker w ℓ₀ hℓ₀_w hrange
      let ιK : ℝ →L[ℝ] L₀.ker :=
        { toFun := fun s ↦ ⟨s • v, hker ▸ Submodule.mem_span_singleton.mpr ⟨s, rfl⟩⟩
          map_add' := fun a b ↦ Subtype.ext (add_smul a b v)
          map_smul' := fun a b ↦ Subtype.ext (by simp [smul_smul])
          cont := (continuous_id.smul continuous_const).subtype_mk _ }
      let ψ := S.complementMap hΩ_F hmem_F hF hk0
      ∃ (U_ls : Set (ℝ × L₀.ker)) (V_ls : Set S.domCompl) (fRed : ℝ × ℝ → ℝ)
        (ε₀ η_raw : ℝ) (lamCurve : ℝ → ℝ),
        L₀ = fderiv ℝ (fun x ↦ g x lam₀) x₀ ∧
        IsOpen U_ls ∧ (lam₀, (0 : L₀.ker)) ∈ U_ls ∧
        IsOpen V_ls ∧ (0 : S.domCompl) ∈ V_ls ∧
        ContDiffOn ℝ k ψ U_ls ∧
        (∀ p ∈ U_ls, (p.1, (0 : M → ℝ) + (p.2 : M → ℝ) + (ψ p : M → ℝ)) ∈ Ω_F ∧ ψ p ∈ V_ls) ∧
        (∀ p ∈ U_ls, ∀ z ∈ V_ls,
          (S.projRange (F (p.1, (0 : M → ℝ) + (p.2 : M → ℝ) + (z : M → ℝ))) = 0 ↔ z = ψ p) ∧
          (F (p.1, (0 : M → ℝ) + (p.2 : M → ℝ) + (z : M → ℝ)) = 0 ↔
            z = ψ p ∧ fRed (p.1, φ₀ (p.2 : M → ℝ)) = 0)) ∧
        ContDiffOn ℝ k fRed ((fun p : ℝ × ℝ ↦ (p.1, ιK p.2)) ⁻¹' U_ls) ∧
        (∀ lam s, fRed (lam, s) = ℓ₀ (g (x₀ + s • v + (ψ (lam, ιK s) : M → ℝ)) lam)) ∧
        deriv (fun lam ↦ fRed (lam, 0)) lam₀ ≠ 0 ∧
        0 < ε₀ ∧ 0 < η_raw ∧
        (∀ lam ∈ Ioo (lam₀ - η_raw) (lam₀ + η_raw), ∀ s ∈ Ioo (-ε₀) ε₀, (lam, ιK s) ∈ U_ls) ∧
        ContDiffOn ℝ k lamCurve (Ioo (-ε₀) ε₀) ∧
        lamCurve 0 = lam₀ ∧
        (∀ s ∈ Ioo (-ε₀) ε₀, lamCurve s ∈ Ioo (lam₀ - η_raw) (lam₀ + η_raw)) ∧
        (∀ lam ∈ Ioo (lam₀ - η_raw) (lam₀ + η_raw), ∀ s ∈ Ioo (-ε₀) ε₀,
          fRed (lam, s) = 0 ↔ lam = lamCurve s) ∧
        deriv lamCurve 0 = 0 ∧
        0 < deriv (deriv lamCurve) 0 ∧
        (∀ s ∈ Ioo (-ε₀) ε₀,
          deriv (fun y ↦ fRed (lamCurve s, y)) s =
            -deriv (fun μ ↦ fRed (μ, s)) (lamCurve s) * deriv lamCurve s) := by
  intro F Ω_F hΩ_F hmem_F hk0 hF L₀
  have hk2 : (2 : WithTop ℕ∞) ≤ k := WithTop.coe_le_coe.mpr hk
  have hk1 : (1 : WithTop ℕ∞) ≤ k := le_trans (by norm_num) hk2
  have hF₀ : F (lam₀, 0) = 0 := by simpa [F] using heq
  let vv : ℝ := v ⬝ᵥ v
  have hvv : vv ≠ 0 := fun h0 ↦ hSN1.2.1 (dotProduct_self_eq_zero.mp h0)
  let ww : ℝ := w ⬝ᵥ w
  have hww : ww ≠ 0 := fun h0 ↦ hSN1.2.2.2.1 (dotProduct_self_eq_zero.mp h0)
  let φ₀ : (M → ℝ) →L[ℝ] ℝ :=
    vv⁻¹ • ∑ m : M, v m • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : M ↦ ℝ) m
  have hφ₀_apply (y : M → ℝ) : φ₀ y = (v ⬝ᵥ y) / vv := by
    simp [φ₀, dotProduct, div_eq_inv_mul]
  have hφ₀_v : φ₀ v = 1 := by rw [hφ₀_apply, div_self hvv]
  let ℓ₀ : (M → ℝ) →L[ℝ] ℝ :=
    ww⁻¹ • ∑ m : M, w m • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : M ↦ ℝ) m
  have hℓ₀_apply (y : M → ℝ) : ℓ₀ y = (w ⬝ᵥ y) / ww := by
    simp [ℓ₀, dotProduct, div_eq_inv_mul]
  have hℓ₀_w : ℓ₀ w = 1 := by rw [hℓ₀_apply, div_self hww]
  have hg_slice : ContDiffAt ℝ 2 (fun x ↦ g x lam₀) x₀ :=
    ((hg.contDiffAt (hΩ.mem_nhds hmem)).of_le hk2).comp x₀
      (contDiffAt_id.prodMk contDiffAt_const)
  have hL₀_eq : L₀ = fderiv ℝ (fun x ↦ g x lam₀) x₀ := by
    apply ContinuousLinearMap.ext
    intro u
    rw [spatialFDeriv_apply]
    have h1 := ((hF.contDiffAt (hΩ_F.mem_nhds hmem_F)).differentiableAt hk0).hasFDerivAt.comp
      (0 : M → ℝ) (hasFDerivAt_prodMk_right lam₀ 0)
    have hg0 : HasFDerivAt (fun x ↦ g x lam₀) (fderiv ℝ (fun x ↦ g x lam₀) x₀)
        (x₀ + id (0 : M → ℝ)) := by
      simpa using (hg_slice.differentiableAt (by norm_num)).hasFDerivAt
    have h2 : HasFDerivAt (fun z ↦ F (lam₀, z))
        ((fderiv ℝ (fun x ↦ g x lam₀) x₀).comp (ContinuousLinearMap.id ℝ (M → ℝ))) 0 :=
      hg0.comp (0 : M → ℝ) ((hasFDerivAt_id (0 : M → ℝ)).const_add x₀)
    simpa [ContinuousLinearMap.comp_id] using DFunLike.congr_fun (h1.unique h2) u
  have hL₀_mulVec (u : M → ℝ) : L₀ u = spatialJacobian g x₀ lam₀ *ᵥ u := by
    rw [hL₀_eq, spatialJacobian_mulVec]
  have hker : L₀.ker = Submodule.span ℝ {v} := by
    refine Submodule.eq_of_le_of_finrank_eq ?_ ?_ |>.symm
    · rw [Submodule.span_singleton_le_iff_mem, LinearMap.mem_ker]
      exact (hL₀_mulVec v).trans hSN1.2.2.1
    · have hrank := hSN1.rank_add_one_eq_card
      have hbal := (spatialJacobian g x₀ lam₀).mulVecLin.finrank_range_add_finrank_ker
      rw [← Matrix.rank, Module.finrank_fintype_fun_eq_card] at hbal
      have hker_eq : LinearMap.ker (L₀ : (M → ℝ) →ₗ[ℝ] (M → ℝ)) =
          LinearMap.ker (spatialJacobian g x₀ lam₀).mulVecLin := by
        ext u; simp [LinearMap.mem_ker, hL₀_mulVec]
      rw [finrank_span_singleton hSN1.2.1, hker_eq]
      omega
  have hrange : L₀.range = ℓ₀.ker := by
    have hle : L₀.range ≤ ℓ₀.ker := by
      rintro _ ⟨u, rfl⟩
      rw [LinearMap.mem_ker, ContinuousLinearMap.coe_coe, hℓ₀_apply]
      change w ⬝ᵥ L₀ u / ww = 0
      rw [hL₀_mulVec, Matrix.dotProduct_mulVec, hSN1.2.2.2.2.1, zero_dotProduct, zero_div]
    refine Submodule.eq_of_le_of_finrank_eq hle ?_
    have hL₀_bal := (L₀ : (M → ℝ) →ₗ[ℝ] (M → ℝ)).finrank_range_add_finrank_ker
    have hker_dim : Module.finrank ℝ L₀.ker = 1 := by
      rw [hker, finrank_span_singleton hSN1.2.1]
    have hℓ₀_surj : (ℓ₀ : (M → ℝ) →ₗ[ℝ] ℝ).range = ⊤ := by
      rw [eq_top_iff]
      intro c _
      exact ⟨c • w, by simp [hℓ₀_w]⟩
    have hℓ₀_bal := (ℓ₀ : (M → ℝ) →ₗ[ℝ] ℝ).finrank_range_add_finrank_ker
    rw [hℓ₀_surj, finrank_top, Module.finrank_self] at hℓ₀_bal
    omega
  let S := Bifurcation.LyapunovSchmidtSplitting.ofRankOne L₀ v φ₀ hφ₀_v hker w ℓ₀ hℓ₀_w hrange
  let ιK : ℝ →L[ℝ] L₀.ker :=
    { toFun := fun s ↦ ⟨s • v, hker ▸ Submodule.mem_span_singleton.mpr ⟨s, rfl⟩⟩
      map_add' := fun a b ↦ Subtype.ext (add_smul a b v)
      map_smul' := fun a b ↦ Subtype.ext (by simp [smul_smul])
      cont := (continuous_id.smul continuous_const).subtype_mk _ }
  have hιK_d (s : ℝ) : HasDerivAt ιK (ιK 1) s := by
    simpa using (ιK.hasFDerivAt (x := s)).comp_hasDerivAt s (hasDerivAt_id s)
  obtain ⟨U_ls, V_ls, hU_ls, hmem_Uls, hV_ls, h0_Vls, hψ_cd, hΦ_cd, hmemUV, hUV⟩ :=
    S.exists_isOpen_contDiffOn_complementMap_reducedMap hΩ_F hmem_F hF hk0 hF₀
  let ψ := S.complementMap hΩ_F hmem_F hF hk0
  let Φ := S.reducedMap hΩ_F hmem_F hF hk0
  let fRed : ℝ × ℝ → ℝ := fun p ↦ ℓ₀ (Φ (p.1, ιK p.2) : M → ℝ)
  let Ω_red : Set (ℝ × ℝ) := (fun p : ℝ × ℝ ↦ (p.1, ιK p.2)) ⁻¹' U_ls
  have hΩ_red : IsOpen Ω_red :=
    hU_ls.preimage (continuous_fst.prodMk (ιK.continuous.comp continuous_snd))
  have hmem_red : (lam₀, (0 : ℝ)) ∈ Ω_red := by
    change (lam₀, ιK 0) ∈ U_ls
    rw [map_zero]
    exact hmem_Uls
  have hfRed_cd : ContDiffOn ℝ k fRed Ω_red :=
    (ℓ₀.comp S.codomCompl.subtypeL).contDiff.comp_contDiffOn
      (hΦ_cd.comp (contDiff_fst.prodMk (ιK.contDiff.comp contDiff_snd)).contDiffOn fun _ h ↦ h)
  have hfRed_eq (lam s : ℝ) :
      fRed (lam, s) = ℓ₀ (g (x₀ + s • v + (ψ (lam, ιK s) : M → ℝ)) lam) := by
    change ℓ₀ ((S.projCoker (F (lam, (0 : M → ℝ) + (ιK s : M → ℝ) + (ψ (lam, ιK s) : M → ℝ))) :
      S.codomCompl) : M → ℝ) = _
    rw [Bifurcation.LyapunovSchmidtSplitting.coe_projCoker_ofRankOne, map_smul, hℓ₀_w,
      smul_eq_mul, mul_one]
    simp [F, ιK, add_assoc]
  have hfRed_zero_iff (p : ℝ × L₀.ker) :
      Φ p = 0 ↔ fRed (p.1, φ₀ (p.2 : M → ℝ)) = 0 := by
    have hp2 : ιK (φ₀ (p.2 : M → ℝ)) = p.2 := Subtype.ext <| by
      obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp (hker.le p.2.2)
      change φ₀ (p.2 : M → ℝ) • v = p.2
      rw [← hc, map_smul, hφ₀_v, smul_eq_mul, mul_one]
    change Φ p = 0 ↔ ℓ₀ (Φ (p.1, ιK (φ₀ (p.2 : M → ℝ))) : M → ℝ) = 0
    rw [hp2, show Φ = S.reducedMap hΩ_F hmem_F hF hk0 from rfl, S.reducedMap_def]
    change S.projCoker (F (p.1, (0 : M → ℝ) + (p.2 : M → ℝ) + (ψ p : M → ℝ))) = 0 ↔
      ℓ₀ ((S.projCoker (F (p.1, (0 : M → ℝ) + (p.2 : M → ℝ) + (ψ p : M → ℝ))) :
        S.codomCompl) : M → ℝ) = 0
    rw [Bifurcation.LyapunovSchmidtSplitting.coe_projCoker_ofRankOne, map_smul, hℓ₀_w,
      smul_eq_mul, mul_one, Bifurcation.LyapunovSchmidtSplitting.projCoker_ofRankOne_eq_zero_iff]
  have hfRed0 : fRed (lam₀, 0) = 0 := by
    simp [fRed, show ιK 0 = 0 from map_zero ιK,
      show Φ = S.reducedMap hΩ_F hmem_F hF hk0 from rfl,
      S.reducedMap_base hΩ_F hmem_F hF hk0 hF₀]
  have hF_lam : fderiv ℝ F (lam₀, 0) (1, 0) = deriv (fun lam ↦ g x₀ lam) lam₀ := by
    have h1 := ((hF.contDiffAt (hΩ_F.mem_nhds hmem_F)).differentiableAt hk0).hasFDerivAt
    have h1c := h1.comp_hasDerivAt lam₀
      (HasDerivAt.prodMk (hasDerivAt_id lam₀) (hasDerivAt_const lam₀ (0 : M → ℝ)))
    have heq_f : (F ∘ fun lam ↦ (lam, (0 : M → ℝ))) = fun lam ↦ g x₀ lam := by
      funext lam; simp [F]
    rw [← heq_f]
    exact h1c.deriv.symm
  have hd_lam : deriv (fun lam ↦ fRed (lam, 0)) lam₀ =
      (w ⬝ᵥ deriv (fun lam ↦ g x₀ lam) lam₀) / ww := by
    have hΦ_at := (S.contDiffAt_reducedMap_base hΩ_F hmem_F hF hk0).differentiableAt hk0
    have hι0 : ιK 0 = 0 := map_zero ιK
    have h0_d : HasDerivAt (fun lam : ℝ ↦ (lam, (0 : L₀.ker)))
        ((1 : ℝ), (0 : L₀.ker)) lam₀ :=
      HasDerivAt.prodMk (hasDerivAt_id lam₀) (hasDerivAt_const lam₀ (0 : L₀.ker))
    have hΦ_d := hΦ_at.hasFDerivAt.comp_hasDerivAt lam₀ h0_d
    have hlin_d := (ℓ₀.comp S.codomCompl.subtypeL).hasFDerivAt.comp_hasDerivAt lam₀ hΦ_d
    have heq_f : ((ℓ₀.comp S.codomCompl.subtypeL) ∘ (S.reducedMap hΩ_F hmem_F hF hk0 ∘
        fun lam : ℝ ↦ (lam, (0 : L₀.ker)))) = fun lam ↦ fRed (lam, 0) := by
      funext lam
      change ℓ₀ (Φ (lam, 0) : M → ℝ) = ℓ₀ (Φ (lam, ιK 0) : M → ℝ)
      rw [hι0]
    have h1 : deriv (fun lam ↦ fRed (lam, 0)) lam₀ =
        ℓ₀ ((fderiv ℝ Φ (lam₀, 0) (1, 0) : S.codomCompl) : M → ℝ) := by
      rw [← heq_f]
      exact hlin_d.deriv
    rw [h1, show Φ = S.reducedMap hΩ_F hmem_F hF hk0 from rfl,
      S.fderiv_reducedMap_apply_inl hΩ_F hmem_F hF hk1 1,
      Bifurcation.LyapunovSchmidtSplitting.coe_projCoker_ofRankOne, map_smul, hℓ₀_w,
      smul_eq_mul, mul_one, hF_lam, hℓ₀_apply]
  have hγ0_C2 : ContDiffAt ℝ 2
      (fun s ↦ x₀ + s • v + (ψ (lam₀, ιK s) : M → ℝ)) 0 := by
    have hψ_at : ContDiffAt ℝ 2 (S.complementMap hΩ_F hmem_F hF hk0) (lam₀, ιK 0) := by
      simpa [map_zero] using (S.contDiffAt_complementMap_base hΩ_F hmem_F hF hk0).of_le hk2
    have hιK_at : ContDiffAt ℝ 2 ιK 0 := ιK.contDiff.contDiffAt
    have hpair : ContDiffAt ℝ 2 (fun s ↦ (lam₀, ιK s)) 0 := contDiffAt_const.prodMk hιK_at
    have hψ0 : ContDiffAt ℝ 2 (fun s ↦ (ψ (lam₀, ιK s) : M → ℝ)) 0 :=
      S.domCompl.subtypeL.contDiff.contDiffAt.comp 0 (hψ_at.comp (0 : ℝ) hpair)
    exact (contDiffAt_const.add (contDiffAt_id.smul contDiffAt_const)).add hψ0
  have hγ0_deriv := by
    have hψ_at := (S.contDiffAt_complementMap_base hΩ_F hmem_F hF hk0).differentiableAt hk0
    have hψ_at' : HasFDerivAt ψ (fderiv ℝ ψ (lam₀, 0)) (lam₀, ιK 0) := by
      simpa [map_zero] using hψ_at.hasFDerivAt
    have h1 := (S.domCompl.subtypeL.hasFDerivAt.comp (lam₀, ιK 0) hψ_at').comp_hasDerivAt (0 : ℝ)
      (HasDerivAt.prodMk (hasDerivAt_const (0 : ℝ) lam₀) (hιK_d 0))
    have h0_inr : fderiv ℝ ψ (lam₀, 0) (0, ιK 1) = 0 :=
      S.fderiv_complementMap_apply_inr hΩ_F hmem_F hF hk1 (ιK 1)
    have hsum := ((hasDerivAt_const (0 : ℝ) x₀).add ((hasDerivAt_id (0 : ℝ)).smul_const v)).add h1
    have hder :
        0 + (1 : ℝ) • v + (S.domCompl.subtypeL ∘SL fderiv ℝ ψ (lam₀, 0)) (0, ιK 1) = v := by
      simp [h0_inr]
    have heq : (((fun _ : ℝ ↦ x₀) + fun y ↦ id y • v) +
        (⇑S.domCompl.subtypeL ∘ ψ) ∘ fun x ↦ (lam₀, ιK x)) =
        fun s ↦ x₀ + s • v + (ψ (lam₀, ιK s) : M → ℝ) := rfl
    exact heq ▸ hsum.congr_deriv hder
  have hx0_red : deriv (fun s ↦ fRed (lam₀, s)) 0 = 0 := by
    have heq_f : (fun s ↦ fRed (lam₀, s)) =
        ⇑ℓ₀ ∘ (fun x ↦ g x lam₀) ∘ fun s ↦ x₀ + s • v + (ψ (lam₀, ιK s) : M → ℝ) :=
      funext (hfRed_eq lam₀)
    have h0 : x₀ + (0 : ℝ) • v + (ψ (lam₀, ιK 0) : M → ℝ) = x₀ := by
      simp [ψ, map_zero, S.complementMap_base]
    have hg_at : HasFDerivAt (fun x ↦ g x lam₀) (fderiv ℝ (fun x ↦ g x lam₀) x₀)
        (x₀ + (0 : ℝ) • v + (ψ (lam₀, ιK 0) : M → ℝ)) := by
      rw [h0]
      exact (hg_slice.differentiableAt (by norm_num)).hasFDerivAt
    have hd1 := hg_at.comp_hasDerivAt 0 hγ0_deriv
    have hd2 := ℓ₀.hasFDerivAt.comp_hasDerivAt 0 hd1
    rw [heq_f, hd2.deriv, ← hL₀_eq, hL₀_mulVec, hSN1.2.2.1, map_zero]
  have hxx_red : deriv (deriv (fun s ↦ fRed (lam₀, s))) 0 =
      (w ⬝ᵥ fderiv ℝ (fun x ↦ fderiv ℝ (fun y ↦ g y lam₀) x) x₀ v v) / ww := by
    let γ₀ : ℝ → (M → ℝ) := fun s ↦ x₀ + s • v + (ψ (lam₀, ιK s) : M → ℝ)
    let h_out : (M → ℝ) → ℝ := fun x ↦ ℓ₀ (g x lam₀)
    have hγ₀0 : γ₀ 0 = x₀ := by simp [γ₀, ψ, map_zero, S.complementMap_base]
    have h_out_C2 : ContDiffAt ℝ 2 h_out (γ₀ 0) :=
      hγ₀0 ▸ ℓ₀.contDiff.contDiffAt.comp x₀ hg_slice
    have hcomp := TauCeti.iteratedDeriv_two_comp h_out_C2 hγ0_C2
    have h_out_d1 : fderiv ℝ h_out (γ₀ 0) = 0 := by
      rw [hγ₀0]
      have hds := (hg_slice.differentiableAt (by norm_num)).hasFDerivAt
      have hd := (ℓ₀.hasFDerivAt.comp x₀ hds).fderiv
      change fderiv ℝ (⇑ℓ₀ ∘ fun x ↦ g x lam₀) x₀ = 0
      rw [hd]
      ext y
      simp only [ContinuousLinearMap.comp_apply, zero_apply, ← hL₀_eq]
      exact hℓ₀_apply _ ▸ by
        rw [hL₀_mulVec, Matrix.dotProduct_mulVec, hSN1.2.2.2.2.1, zero_dotProduct, zero_div]
    have h_out_d2 : fderiv ℝ (fderiv ℝ h_out) x₀ v v =
        ℓ₀ (fderiv ℝ (fderiv ℝ (fun x ↦ g x lam₀)) x₀ v v) := by
      have hc := TauCeti.fderiv_fderiv_comp_apply ℓ₀.contDiff.contDiffAt hg_slice v v
      have hℓ2 : fderiv ℝ (fderiv ℝ ℓ₀) (g x₀ lam₀) = 0 := by
        rw [show fderiv ℝ ℓ₀ = fun _ ↦ ℓ₀ from funext fun _ ↦ ℓ₀.fderiv, fderiv_const_apply]
      simpa [h_out, Function.comp_def, hℓ2, ℓ₀.fderiv] using hc
    rw [h_out_d1, zero_apply, add_zero, hγ₀0, hγ0_deriv.deriv, h_out_d2,
      hℓ₀_apply] at hcomp
    have heq_f : h_out ∘ γ₀ = fun s ↦ fRed (lam₀, s) := funext fun s ↦ (hfRed_eq lam₀ s).symm
    rw [heq_f, iteratedDeriv_succ, iteratedDeriv_one] at hcomp
    exact hcomp
  have hturn_eq :
      -deriv (deriv (fun s ↦ fRed (lam₀, s))) 0 / deriv (fun lam ↦ fRed (lam, 0)) lam₀ =
        -(w ⬝ᵥ fderiv ℝ (fun x ↦ fderiv ℝ (fun y ↦ g y lam₀) x) x₀ v v) /
          (w ⬝ᵥ deriv (fun lam ↦ g x₀ lam) lam₀) := by
    rw [hxx_red, hd_lam]
    field_simp
  have hd_lam_ne : deriv (fun lam ↦ fRed (lam, 0)) lam₀ ≠ 0 := by
    rw [hd_lam]
    exact div_ne_zero hSN2 hww
  have hxx_red_ne : deriv (deriv (fun s ↦ fRed (lam₀, s))) 0 ≠ 0 := by
    rw [hxx_red]
    exact div_ne_zero hSN3 hww
  obtain ⟨ε₀, hε₀, η_raw, hη_raw, hsub_red, lamCurve, hlamC_cd, hlamC0, hlamC_mem,
      hfRed_iff, hlamC_d1, hlamC_d2, _, hstab_eq⟩ :=
    Bifurcation.exists_saddleNode_branch hΩ_red hmem_red hk hfRed_cd hfRed0 hx0_red hd_lam_ne
      hxx_red_ne
  simp only [zero_sub, zero_add] at hsub_red hlamC_cd hlamC_mem hfRed_iff hstab_eq
  have hlamC_d2_pos : 0 < deriv (deriv lamCurve) 0 := by
    rw [hlamC_d2, hturn_eq]
    exact hturn_pos
  refine ⟨φ₀, ℓ₀, hφ₀_v, hker, hℓ₀_w, hrange, U_ls, V_ls, fRed, ε₀, η_raw, lamCurve, hL₀_eq,
    hU_ls, hmem_Uls, hV_ls, h0_Vls, hψ_cd, hmemUV,
    fun p hp z hz ↦ ⟨(hUV p hp z hz).1, (hUV p hp z hz).2.trans
      (and_congr_right fun _ ↦ hfRed_zero_iff p)⟩,
    hfRed_cd, hfRed_eq, hd_lam_ne, hε₀, hη_raw, fun lam hl s hs ↦ @hsub_red (lam, s) ⟨hl, hs⟩,
    hlamC_cd, hlamC0, hlamC_mem, hfRed_iff, hlamC_d1, hlamC_d2_pos, hstab_eq⟩

private theorem saddleNodeBifurcation_pos {M : Type*} [Fintype M] [DecidableEq M]
    {g : (M → ℝ) → ℝ → (M → ℝ)} {Ω : Set ((M → ℝ) × ℝ)} {x₀ : M → ℝ} {lam₀ : ℝ}
    {k : ℕ∞} {κ : ℕ} {v w : M → ℝ}
    (hΩ : IsOpen Ω) (hmem : (x₀, lam₀) ∈ Ω) (hk : (2 : ℕ∞) ≤ k)
    (hg : ContDiffOn ℝ k (fun p : (M → ℝ) × ℝ ↦ g p.1 p.2) Ω)
    (heq : g x₀ lam₀ = 0)
    (hSN1 : IsSN1 (spatialJacobian g x₀ lam₀) κ v w)
    (hSN2 : IsSN2 g x₀ lam₀ w)
    (hSN3 : IsSN3 g x₀ lam₀ v w)
    (hturn_pos : 0 < -(w ⬝ᵥ fderiv ℝ (fun x ↦ fderiv ℝ (fun y ↦ g y lam₀) x) x₀ v v) /
      (w ⬝ᵥ deriv (fun lam ↦ g x₀ lam) lam₀)) :
    ∃ (δ ε η η₀ : ℝ), 0 < δ ∧ 0 < ε ∧ 0 < η ∧ η₀ ∈ Ioo 0 η ∧
      ball x₀ δ ×ˢ Ioo (lam₀ - η) (lam₀ + η) ⊆ Ω ∧
      ∃ (xCurve : ℝ → (M → ℝ)) (lamCurve : ℝ → ℝ),
        ContDiffOn ℝ k xCurve (Ioo (-ε) ε) ∧
        ContDiffOn ℝ k lamCurve (Ioo (-ε) ε) ∧
        xCurve 0 = x₀ ∧ lamCurve 0 = lam₀ ∧
        deriv xCurve 0 = v ∧ deriv lamCurve 0 = 0 ∧
        0 < deriv (deriv lamCurve) 0 ∧
        (∀ s ∈ Ioo (-ε) ε, xCurve s ∈ ball x₀ δ ∧
          lamCurve s ∈ Ioo (lam₀ - η) (lam₀ + η) ∧ g (xCurve s) (lamCurve s) = 0) ∧
        (∀ x ∈ ball x₀ δ, ∀ lam ∈ Ioo (lam₀ - η₀) (lam₀ + η₀),
          g x lam = 0 ↔ ∃ s ∈ Ioo (-ε) ε, x = xCurve s ∧ lam = lamCurve s) ∧
        (∀ s₁ ∈ Ioo (-ε) ε, ∀ s₂ ∈ Ioo (-ε) ε, xCurve s₁ = xCurve s₂ → s₁ = s₂) ∧
        (∀ lam ∈ Ioo (lam₀ - η) lam₀, ∀ x ∈ ball x₀ δ, g x lam ≠ 0) ∧
        {x ∈ ball x₀ δ | g x lam₀ = 0} = {x₀} ∧
        ∀ lam ∈ Ioo lam₀ (lam₀ + η₀), ∃ s₁ ∈ Ioo (-ε) 0, ∃ s₂ ∈ Ioo 0 ε,
          lamCurve s₁ = lam ∧ lamCurve s₂ = lam ∧
          {x ∈ ball x₀ δ | g x lam = 0} = {xCurve s₁, xCurve s₂} ∧
          xCurve s₁ ≠ xCurve s₂ ∧
          ((HasHyperbolicStableDim g lam (xCurve s₁) κ ∧
            HasHyperbolicStableDim g lam (xCurve s₂) (κ + 1)) ∨
           (HasHyperbolicStableDim g lam (xCurve s₁) (κ + 1) ∧
            HasHyperbolicStableDim g lam (xCurve s₂) κ)) := by
  let F : ℝ × (M → ℝ) → (M → ℝ) := fun p ↦ g (x₀ + p.2) p.1
  let Ω_F : Set (ℝ × (M → ℝ)) := (fun p : ℝ × (M → ℝ) ↦ (x₀ + p.2, p.1)) ⁻¹' Ω
  have hΩ_F : IsOpen Ω_F :=
    hΩ.preimage ((continuous_const.add continuous_snd).prodMk continuous_fst)
  have hmem_F : (lam₀, (0 : M → ℝ)) ∈ Ω_F := by simpa [Ω_F] using hmem
  have hk2 : (2 : WithTop ℕ∞) ≤ k := WithTop.coe_le_coe.mpr hk
  have hk1 : (1 : WithTop ℕ∞) ≤ k := le_trans (by norm_num) hk2
  have hk0 : ((k : ℕ∞) : WithTop ℕ∞) ≠ 0 := (two_pos.trans_le hk2).ne'
  have hF : ContDiffOn ℝ k F Ω_F :=
    hg.comp ((contDiff_const.add contDiff_snd).prodMk contDiff_fst).contDiffOn fun _ h ↦ h
  let L₀ := spatialFDeriv (𝕜 := ℝ) F 0 lam₀
  obtain ⟨φ₀, ℓ₀, hφ₀_v, hker, hℓ₀_w, hrange, U_ls, V_ls, fRed, ε₀, η_raw, lamCurve,
      hL₀_eq, hU_ls, hmem_Uls, hV_ls, h0_Vls, hψ_cd, hmemUV, hUV, hfRed_cd, hfRed_eq,
      hd_lam_ne, hε₀, hη_raw, hsub_red, hlamC_cd, hlamC0, hlamC_mem, hfRed_iff,
      hlamC_d1, hlamC_d2_pos, hstab_eq⟩ :=
    exists_lyapunovSchmidt_scalar_branch hΩ hmem hk hg heq hSN1 hSN2 hSN3 hturn_pos
  let S := Bifurcation.LyapunovSchmidtSplitting.ofRankOne L₀ v φ₀ hφ₀_v hker w ℓ₀ hℓ₀_w hrange
  have hdom : S.domCompl = φ₀.ker :=
    Bifurcation.LyapunovSchmidtSplitting.domCompl_ofRankOne L₀ v φ₀ hφ₀_v hker w ℓ₀ hℓ₀_w hrange
  let ιK : ℝ →L[ℝ] L₀.ker :=
    { toFun := fun s ↦ ⟨s • v, hker ▸ Submodule.mem_span_singleton.mpr ⟨s, rfl⟩⟩
      map_add' := fun a b ↦ Subtype.ext (add_smul a b v)
      map_smul' := fun a b ↦ Subtype.ext (by simp [smul_smul])
      cont := (continuous_id.smul continuous_const).subtype_mk _ }
  have hιK_d (s : ℝ) : HasDerivAt ιK (ιK 1) s := by
    simpa using (ιK.hasFDerivAt (x := s)).comp_hasDerivAt s (hasDerivAt_id s)
  let ψ := S.complementMap hΩ_F hmem_F hF hk0
  let Ω_red : Set (ℝ × ℝ) := (fun p : ℝ × ℝ ↦ (p.1, ιK p.2)) ⁻¹' U_ls
  have hΩ_red : IsOpen Ω_red :=
    hU_ls.preimage (continuous_fst.prodMk (ιK.continuous.comp continuous_snd))
  have hmem_red : (lam₀, (0 : ℝ)) ∈ Ω_red := by
    change (lam₀, ιK 0) ∈ U_ls
    rw [map_zero]
    exact hmem_Uls
  have hlamC_C2 : ContDiffOn ℝ 2 lamCurve (Ioo (-ε₀) ε₀) := hlamC_cd.of_le hk2
  have hlamC_d1_C1 : ContDiffOn ℝ 1 (deriv lamCurve) (Ioo (-ε₀) ε₀) :=
    hlamC_C2.deriv_of_isOpen isOpen_Ioo (by norm_num)
  obtain ⟨δ_curv, hδ_curv, hball_curv⟩ := Metric.mem_nhds_iff.mp
    (((hlamC_d1_C1.continuousOn_deriv_of_isOpen isOpen_Ioo le_rfl).continuousAt
      (isOpen_Ioo.mem_nhds ⟨neg_lt_zero.mpr hε₀, hε₀⟩)).eventually (lt_mem_nhds hlamC_d2_pos))
  have hfRed_lam_cont :
      ContinuousAt (fun s ↦ deriv (fun lam ↦ fRed (lam, s)) (lamCurve s)) 0 := by
    have hf1 : ContinuousOn (fun p ↦ fderiv ℝ fRed p (1, 0)) Ω_red :=
      ((hfRed_cd.of_le hk2).continuousOn_fderiv_of_isOpen hΩ_red (by norm_num)).clm_apply
        continuousOn_const
    have hp_cont : ContinuousAt (fun s ↦ (lamCurve s, s)) 0 :=
      ((hlamC_C2.continuousOn.continuousAt
        (isOpen_Ioo.mem_nhds ⟨neg_lt_zero.mpr hε₀, hε₀⟩)).prodMk continuousAt_id)
    have hmem_red0 : (lamCurve 0, (0 : ℝ)) ∈ Ω_red := by simpa [hlamC0] using hmem_red
    have hcomp := ContinuousAt.comp (f := fun s ↦ (lamCurve s, s))
      (hf1.continuousAt (hΩ_red.mem_nhds hmem_red0)) hp_cont
    refine hcomp.congr ?_
    filter_upwards [hp_cont.preimage_mem_nhds (hΩ_red.mem_nhds hmem_red0)]
      with s hs
    have hd_at := ((hfRed_cd.contDiffAt (hΩ_red.mem_nhds hs)).differentiableAt hk0).hasFDerivAt
    exact (hd_at.comp_hasDerivAt (lamCurve s)
      (HasDerivAt.prodMk (hasDerivAt_id (lamCurve s))
        (hasDerivAt_const (lamCurve s) s))).deriv.symm
  have hf_mul_cont : ContinuousAt (fun s ↦ deriv (fun lam ↦ fRed (lam, 0)) lam₀ *
      deriv (fun lam ↦ fRed (lam, s)) (lamCurve s)) 0 :=
    continuousAt_const.mul hfRed_lam_cont
  have hf_mul_pos : 0 < deriv (fun lam ↦ fRed (lam, 0)) lam₀ *
      deriv (fun lam ↦ fRed (lam, 0)) (lamCurve 0) := by
    rw [hlamC0]; exact mul_self_pos.mpr hd_lam_ne
  obtain ⟨δ_lam, hδ_lam, hball_lam⟩ := Metric.mem_nhds_iff.mp
    (hf_mul_cont.eventually (lt_mem_nhds hf_mul_pos))
  let xCurve : ℝ → (M → ℝ) := fun s ↦ x₀ + s • v + (ψ (lamCurve s, ιK s) : M → ℝ)
  have hxCurve_mem_Uls {s : ℝ} (hs : s ∈ Ioo (-ε₀) ε₀) : (lamCurve s, ιK s) ∈ U_ls :=
    hsub_red (lamCurve s) (hlamC_mem s hs) s hs
  have hxCurve_in_Ω {s : ℝ} (hs : s ∈ Ioo (-ε₀) ε₀) : (xCurve s, lamCurve s) ∈ Ω := by
    simpa [xCurve, Ω_F, ιK, add_assoc] using (hmemUV _ (hxCurve_mem_Uls hs)).1
  let L : ℝ → (M → ℝ) →L[ℝ] (M → ℝ) := fun s ↦ fderiv ℝ (fun x ↦ g x (lamCurve s)) (xCurve s)
  let G : ℝ → Matrix M M ℝ := fun s ↦ spatialJacobian g (xCurve s) (lamCurve s)
  have hxCurve_cd : ContDiffOn ℝ k xCurve (Ioo (-ε₀) ε₀) := by
    have hp : ContDiffOn ℝ k (fun s ↦ (lamCurve s, ιK s)) (Ioo (-ε₀) ε₀) :=
      hlamC_cd.prodMk (ιK.contDiff.contDiffOn)
    exact (contDiffOn_const.add (contDiffOn_id.smul contDiffOn_const)).add
      (S.domCompl.subtypeL.contDiff.comp_contDiffOn
        (hψ_cd.comp hp fun s hs ↦ hxCurve_mem_Uls hs))
  have hxCurve_cont : ContinuousAt xCurve 0 :=
    hxCurve_cd.continuousOn.continuousAt (isOpen_Ioo.mem_nhds ⟨neg_lt_zero.mpr hε₀, hε₀⟩)
  have hlamCurve_cont : ContinuousAt lamCurve 0 :=
    hlamC_cd.continuousOn.continuousAt (isOpen_Ioo.mem_nhds ⟨neg_lt_zero.mpr hε₀, hε₀⟩)
  have hLc : ContinuousAt L 0 := by
    have hg_fderiv : ContinuousOn (fun p : (M → ℝ) × ℝ ↦
        (fderiv ℝ (fun q : (M → ℝ) × ℝ ↦ g q.1 q.2) p).comp
          (ContinuousLinearMap.inl ℝ (M → ℝ) ℝ)) Ω :=
      ((hg.of_le hk2).continuousOn_fderiv_of_isOpen hΩ (by norm_num)).clm_comp continuousOn_const
    have hp_cont : ContinuousAt (fun s ↦ (xCurve s, lamCurve s)) 0 :=
      hxCurve_cont.prodMk hlamCurve_cont
    have hx0_eq : xCurve 0 = x₀ := by
      simp [xCurve, ψ, show ιK 0 = 0 from map_zero ιK, hlamC0]
    have hmem0 : (xCurve 0, lamCurve 0) ∈ Ω := by rwa [hx0_eq, hlamC0]
    have hcomp := ContinuousAt.comp (f := fun s ↦ (xCurve s, lamCurve s))
      (hg_fderiv.continuousAt (hΩ.mem_nhds hmem0)) hp_cont
    refine hcomp.congr ?_
    filter_upwards [isOpen_Ioo.mem_nhds ⟨neg_lt_zero.mpr hε₀, hε₀⟩] with s hs
    have hdiff := ((hg.contDiffAt (hΩ.mem_nhds (hxCurve_in_Ω hs))).differentiableAt hk0).hasFDerivAt
    exact (hdiff.comp (xCurve s)
      (hasFDerivAt_prodMk_left (𝕜 := ℝ) (xCurve s) (lamCurve s))).fderiv.symm
  have hL0 : L 0 = L₀ := by
    dsimp only [L₀, F]
    rw [hL₀_eq]
    simp [L, xCurve, ψ, show ιK 0 = 0 from map_zero ιK, hlamC0]
  let u : ℝ → (M → ℝ) := fun s ↦ v + (fderiv ℝ ψ (lamCurve s, ιK s) (0, ιK 1) : M → ℝ)
  have hu_dom (s : ℝ) : u s - v ∈ S.domCompl := by
    simp [u]
  let α : ℝ → ℝ := fun s ↦ deriv (fun y ↦ fRed (lamCurve s, y)) s
  have hξ_deriv {s : ℝ} (hs : s ∈ Ioo (-ε₀) ε₀) := by
    have hψ_at := ((hψ_cd.contDiffAt (hU_ls.mem_nhds (hxCurve_mem_Uls hs))).differentiableAt
      hk0).hasFDerivAt
    have h1 := (S.domCompl.subtypeL.hasFDerivAt.comp (lamCurve s, ιK s) hψ_at).comp_hasDerivAt s
      (HasDerivAt.prodMk (hasDerivAt_const s (lamCurve s)) (hιK_d s))
    have hsum := ((hasDerivAt_const s x₀).add ((hasDerivAt_id s).smul_const v)).add h1
    have hder : 0 + (1 : ℝ) • v +
        (S.domCompl.subtypeL ∘SL fderiv ℝ ψ (lamCurve s, ιK s)) (0, ιK 1) = u s := by
      simp [u]
    have heq : (((fun _ : ℝ ↦ x₀) + fun y ↦ id y • v) +
        (⇑S.domCompl.subtypeL ∘ S.complementMap hΩ_F hmem_F hF hk0) ∘
          fun x ↦ (lamCurve s, ιK x)) =
        fun y ↦ x₀ + y • v + (ψ (lamCurve s, ιK y) : M → ℝ) := rfl
    exact heq ▸ hsum.congr_deriv hder
  have hprojR {s : ℝ} (hs : s ∈ Ioo (-ε₀) ε₀) : S.projRange (L s (u s)) = 0 := by
    have hg_s_diff : DifferentiableAt ℝ (fun x ↦ g x (lamCurve s)) (xCurve s) :=
      (((hg.contDiffAt (hΩ.mem_nhds (hxCurve_in_Ω hs))).comp (xCurve s)
        (contDiffAt_id.prodMk contDiffAt_const)).differentiableAt hk0)
    have hdiff_slice : HasFDerivAt (fun x ↦ g x (lamCurve s)) (L s)
        (x₀ + s • v + (ψ (lamCurve s, ιK s) : M → ℝ)) := hg_s_diff.hasFDerivAt
    have hcomp := (S.projRange.hasFDerivAt.comp (x₀ + s • v + (ψ (lamCurve s, ιK s) : M → ℝ))
      hdiff_slice).comp_hasDerivAt s (hξ_deriv hs)
    have hev : (fun y ↦ S.projRange (g (x₀ + y • v + (ψ (lamCurve s, ιK y) : M → ℝ))
        (lamCurve s))) =ᶠ[𝓝 s] fun _ ↦ (0 : L₀.range) := by
      have hp_cont : ContinuousAt (fun y ↦ (lamCurve s, ιK y)) s :=
        continuousAt_const.prodMk ιK.continuous.continuousAt
      filter_upwards [hp_cont.preimage_mem_nhds (hU_ls.mem_nhds (hxCurve_mem_Uls hs))] with y hy
      have h1 := (hUV (lamCurve s, ιK y) hy (ψ (lamCurve s, ιK y)) (hmemUV _ hy).2).1.mpr rfl
      change S.projRange (g (x₀ + ((0 : M → ℝ) + (y • v) +
        (ψ (lamCurve s, ιK y) : M → ℝ))) (lamCurve s)) = 0 at h1
      rwa [zero_add, ← add_assoc] at h1
    have h0 : deriv (fun y ↦ S.projRange (g (x₀ + y • v + (ψ (lamCurve s, ιK y) : M → ℝ))
        (lamCurve s))) s = S.projRange (L s (u s)) := hcomp.deriv
    rw [hev.deriv_eq, deriv_const] at h0
    exact h0.symm
  have hα_eq {s : ℝ} (hs : s ∈ Ioo (-ε₀) ε₀) : α s = ℓ₀ (L s (u s)) := by
    have hg_s_diff : DifferentiableAt ℝ (fun x ↦ g x (lamCurve s)) (xCurve s) :=
      (((hg.contDiffAt (hΩ.mem_nhds (hxCurve_in_Ω hs))).comp (xCurve s)
        (contDiffAt_id.prodMk contDiffAt_const)).differentiableAt hk0)
    have hdiff_slice : HasFDerivAt (fun x ↦ g x (lamCurve s)) (L s)
        (x₀ + s • v + (ψ (lamCurve s, ιK s) : M → ℝ)) := hg_s_diff.hasFDerivAt
    have hcomp := (ℓ₀.hasFDerivAt.comp (x₀ + s • v + (ψ (lamCurve s, ιK s) : M → ℝ))
      hdiff_slice).comp_hasDerivAt s (hξ_deriv hs)
    have heq_f : (fun y ↦ fRed (lamCurve s, y)) =
        ((⇑ℓ₀ ∘ fun x ↦ g x (lamCurve s)) ∘
          fun y ↦ x₀ + y • v + (ψ (lamCurve s, ιK y) : M → ℝ)) :=
      funext (hfRed_eq (lamCurve s))
    change deriv (fun y ↦ fRed (lamCurve s, y)) s = ℓ₀ (L s (u s))
    rw [heq_f]
    exact hcomp.deriv
  obtain ⟨c₀, d_dom, hc₀, hd_dom0, hd_dom_cont, hdet_eq⟩ :=
    det_eq_mul_deriv_of_rankOne hφ₀_v hker hℓ₀_w hrange hL0 hLc hu_dom
      (fun s hs ↦ hprojR hs) (fun s hs ↦ hα_eq hs)
  obtain ⟨δ_dom, hδ_dom, hball_dom⟩ := Metric.mem_nhds_iff.mp
    (hd_dom_cont.eventually (lt_mem_nhds (by simpa [hd_dom0] using zero_lt_one)))
  let ε₁ : ℝ := min (ε₀ / 2) (min (δ_curv / 2) (min (δ_lam / 2) (δ_dom / 2)))
  have hε₁_pos : 0 < ε₁ := lt_min (half_pos hε₀) (lt_min (half_pos hδ_curv)
    (lt_min (half_pos hδ_lam) (half_pos hδ_dom)))
  have hε₁_sub : Icc (-ε₁) ε₁ ⊆ Ioo (-ε₀) ε₀ := fun s hs ↦ by
    have h1 : ε₁ ≤ ε₀ / 2 := min_le_left _ _
    exact ⟨by linarith [hs.1, h1, half_lt_self hε₀],
      by linarith [hs.2, h1, half_lt_self hε₀]⟩
  have hcurv_pos : ∀ s ∈ Icc (-ε₁) ε₁, 0 < deriv (deriv lamCurve) s := fun s hs ↦
    hball_curv (by
      rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_lt]
      have h1 : ε₁ ≤ δ_curv / 2 := (min_le_right _ _).trans (min_le_left _ _)
      exact ⟨by linarith [hs.1, h1, half_lt_self hδ_curv],
        by linarith [hs.2, h1, half_lt_self hδ_curv]⟩)
  have hd_lamCurve_mono : StrictMonoOn (deriv lamCurve) (Icc (-ε₁) ε₁) :=
    strictMonoOn_of_deriv_pos (convex_Icc _ _)
      ((hlamC_d1_C1.continuousOn).mono hε₁_sub)
      fun s hs ↦ hcurv_pos s (interior_subset hs)
  have hlamCurve_anti : StrictAntiOn lamCurve (Icc (-ε₁) 0) :=
    strictAntiOn_of_deriv_neg (convex_Icc _ _)
      ((hlamC_cd.continuousOn).mono fun s hs ↦ hε₁_sub ⟨hs.1, hs.2.trans hε₁_pos.le⟩)
      fun s hs ↦ by
        rw [interior_Icc] at hs
        simpa [hlamC_d1] using hd_lamCurve_mono ⟨hs.1.le, hs.2.le.trans hε₁_pos.le⟩
          ⟨neg_nonpos.mpr hε₁_pos.le, hε₁_pos.le⟩ hs.2
  have hlamCurve_mono : StrictMonoOn lamCurve (Icc 0 ε₁) :=
    strictMonoOn_of_deriv_pos (convex_Icc _ _)
      ((hlamC_cd.continuousOn).mono fun s hs ↦
        hε₁_sub ⟨(neg_nonpos.mpr hε₁_pos.le).trans hs.1, hs.2⟩)
      fun s hs ↦ by
        rw [interior_Icc] at hs
        simpa [hlamC_d1] using hd_lamCurve_mono ⟨neg_nonpos.mpr hε₁_pos.le, hε₁_pos.le⟩
          ⟨(neg_nonpos.mpr hε₁_pos.le).trans hs.1.le, hs.2.le⟩ hs.1
  have hGc : ContinuousAt G 0 := by
    change ContinuousAt (fun s (i j : M) ↦ G s i j) 0
    rw [continuousAt_pi]
    intro i
    rw [continuousAt_pi]
    intro j
    have heq_ij : (fun s ↦ G s i j) = fun s ↦ L s (Pi.single j 1) i := by
      funext s; simp [G, L, spatialJacobian_apply]
    rw [heq_ij]
    exact (continuous_apply i).continuousAt.comp
      ((ContinuousLinearMap.apply ℝ (M → ℝ) (Pi.single j 1)).continuous.continuousAt.comp hLc)
  have hG0 : G 0 = spatialJacobian g x₀ lam₀ := by
    ext i j
    simp [G, xCurve, ψ, show ιK 0 = 0 from map_zero ιK, hlamC0, spatialJacobian_apply]
  have hdet_opp : ∀ s₁ ∈ Ioo (-ε₁) 0, ∀ s₂ ∈ Ioo 0 ε₁, (G s₁).det * (G s₂).det < 0 := by
    intro s₁ hs₁ s₂ hs₂
    have hs₁_in : s₁ ∈ Ioo (-ε₀) ε₀ := hε₁_sub ⟨hs₁.1.le, hs₁.2.le.trans hε₁_pos.le⟩
    have hs₂_in : s₂ ∈ Ioo (-ε₀) ε₀ :=
      hε₁_sub ⟨(neg_nonpos.mpr hε₁_pos.le).trans hs₂.1.le, hs₂.2.le⟩
    have hd1 : deriv lamCurve s₁ < 0 := by
      simpa [hlamC_d1] using hd_lamCurve_mono ⟨hs₁.1.le, hs₁.2.le.trans hε₁_pos.le⟩
        ⟨neg_nonpos.mpr hε₁_pos.le, hε₁_pos.le⟩ hs₁.2
    have hd2 : 0 < deriv lamCurve s₂ := by
      simpa [hlamC_d1] using hd_lamCurve_mono ⟨neg_nonpos.mpr hε₁_pos.le, hε₁_pos.le⟩
        ⟨(neg_nonpos.mpr hε₁_pos.le).trans hs₂.1.le, hs₂.2.le⟩ hs₂.1
    have hfl1 : 0 < deriv (fun lam ↦ fRed (lam, 0)) lam₀ *
        deriv (fun lam ↦ fRed (lam, s₁)) (lamCurve s₁) :=
      hball_lam (by
        rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_lt]
        have h1 : ε₁ ≤ δ_lam / 2 :=
          (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
        exact ⟨by linarith [hs₁.1, h1, half_lt_self hδ_lam],
          by linarith [hs₁.2, h1, half_lt_self hδ_lam]⟩)
    have hfl2 : 0 < deriv (fun lam ↦ fRed (lam, 0)) lam₀ *
        deriv (fun lam ↦ fRed (lam, s₂)) (lamCurve s₂) :=
      hball_lam (by
        rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_lt]
        have h1 : ε₁ ≤ δ_lam / 2 :=
          (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
        exact ⟨by linarith [hs₂.1, h1, half_lt_self hδ_lam],
          by linarith [hs₂.2, h1, half_lt_self hδ_lam]⟩)
    have hfl_mul : 0 < deriv (fun lam ↦ fRed (lam, s₁)) (lamCurve s₁) *
        deriv (fun lam ↦ fRed (lam, s₂)) (lamCurve s₂) := by
      have hsq : 0 < (deriv (fun lam ↦ fRed (lam, 0)) lam₀) ^ 2 := sq_pos_of_ne_zero hd_lam_ne
      have hprod : 0 < (deriv (fun lam ↦ fRed (lam, 0)) lam₀) ^ 2 *
          (deriv (fun lam ↦ fRed (lam, s₁)) (lamCurve s₁) *
            deriv (fun lam ↦ fRed (lam, s₂)) (lamCurve s₂)) := by
        rw [show (deriv (fun lam ↦ fRed (lam, 0)) lam₀) ^ 2 *
            (deriv (fun lam ↦ fRed (lam, s₁)) (lamCurve s₁) *
              deriv (fun lam ↦ fRed (lam, s₂)) (lamCurve s₂)) =
            (deriv (fun lam ↦ fRed (lam, 0)) lam₀ *
              deriv (fun lam ↦ fRed (lam, s₁)) (lamCurve s₁)) *
            (deriv (fun lam ↦ fRed (lam, 0)) lam₀ *
              deriv (fun lam ↦ fRed (lam, s₂)) (lamCurve s₂)) by ring]
        exact mul_pos hfl1 hfl2
      exact (mul_pos_iff.mp hprod).elim (fun h ↦ h.2) (fun h ↦ absurd h.1 hsq.not_gt)
    have hα_opp : α s₁ * α s₂ < 0 := by
      have ha1 : α s₁ = -deriv (fun lam ↦ fRed (lam, s₁)) (lamCurve s₁) * deriv lamCurve s₁ :=
        hstab_eq s₁ hs₁_in
      have ha2 : α s₂ = -deriv (fun lam ↦ fRed (lam, s₂)) (lamCurve s₂) * deriv lamCurve s₂ :=
        hstab_eq s₂ hs₂_in
      rw [ha1, ha2, show (-deriv (fun lam ↦ fRed (lam, s₁)) (lamCurve s₁) * deriv lamCurve s₁) *
          (-deriv (fun lam ↦ fRed (lam, s₂)) (lamCurve s₂) * deriv lamCurve s₂) =
          (deriv (fun lam ↦ fRed (lam, s₁)) (lamCurve s₁) *
            deriv (fun lam ↦ fRed (lam, s₂)) (lamCurve s₂)) *
          (deriv lamCurve s₁ * deriv lamCurve s₂) by ring]
      exact mul_neg_of_pos_of_neg hfl_mul (mul_neg_of_neg_of_pos hd1 hd2)
    have hdd1 : 0 < d_dom s₁ := hball_dom (by
      rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_lt]
      have h1 : ε₁ ≤ δ_dom / 2 :=
        (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))
      exact ⟨by linarith [hs₁.1, h1, half_lt_self hδ_dom],
        by linarith [hs₁.2, h1, half_lt_self hδ_dom]⟩)
    have hdd2 : 0 < d_dom s₂ := hball_dom (by
      rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_lt]
      have h1 : ε₁ ≤ δ_dom / 2 :=
        (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))
      exact ⟨by linarith [hs₂.1, h1, half_lt_self hδ_dom],
        by linarith [hs₂.2, h1, half_lt_self hδ_dom]⟩)
    have hmul_det : c₀ ^ 2 * ((G s₁).det * (G s₂).det) < 0 := by
      have hd_g1 : c₀ * (G s₁).det = α s₁ * d_dom s₁ := by
        simpa [G, L, spatialJacobian_def] using hdet_eq s₁ hs₁_in
      have hd_g2 : c₀ * (G s₂).det = α s₂ * d_dom s₂ := by
        simpa [G, L, spatialJacobian_def] using hdet_eq s₂ hs₂_in
      have hprod : (c₀ * (G s₁).det) * (c₀ * (G s₂).det) =
          (α s₁ * α s₂) * (d_dom s₁ * d_dom s₂) := by rw [hd_g1, hd_g2]; ring
      have hdd_pos : 0 < d_dom s₁ * d_dom s₂ := mul_pos hdd1 hdd2
      have hneg : (α s₁ * α s₂) * (d_dom s₁ * d_dom s₂) < 0 := mul_neg_of_neg_of_pos hα_opp hdd_pos
      linarith [show c₀ ^ 2 * ((G s₁).det * (G s₂).det) =
        (c₀ * (G s₁).det) * (c₀ * (G s₂).det) by ring]
    exact (mul_neg_iff.mp hmul_det).elim (fun h ↦ h.2) (fun h ↦ absurd h.1 (sq_nonneg c₀).not_gt)
  obtain ⟨ε₂, hε₂, hcross⟩ :=
    exists_critical_eigenvalue_crossing hGc (hG0 ▸ hSN1) hε₁_pos hdet_opp
  have hc_dom : ContinuousAt (fun x ↦ S.projDomCompl (x - x₀)) x₀ :=
    S.projDomCompl.continuous.continuousAt.comp (continuousAt_id.sub continuousAt_const)
  have hc_ker : ContinuousAt (fun q : (M → ℝ) × ℝ ↦ (q.2, S.projKer (q.1 - x₀))) (x₀, lam₀) :=
    continuousAt_snd.prodMk
      (S.projKer.continuous.continuousAt.comp (continuousAt_fst.sub continuousAt_const))
  have hc_phi : ContinuousAt (fun x ↦ φ₀ (x - x₀)) x₀ :=
    φ₀.continuous.continuousAt.comp (continuousAt_id.sub continuousAt_const)
  have hnhds_Ω : Ω ∈ 𝓝 (x₀, lam₀) := hΩ.mem_nhds hmem
  have hnhds_ker : (fun q : (M → ℝ) × ℝ ↦ (q.2, S.projKer (q.1 - x₀))) ⁻¹' U_ls ∈ 𝓝 (x₀, lam₀) :=
    hc_ker.preimage_mem_nhds (by simpa using hU_ls.mem_nhds hmem_Uls)
  have hnhds_dom : (fun x ↦ S.projDomCompl (x - x₀)) ⁻¹' V_ls ∈ 𝓝 x₀ :=
    hc_dom.preimage_mem_nhds (by simpa using hV_ls.mem_nhds h0_Vls)
  have hnhds_phi : (fun x ↦ φ₀ (x - x₀)) ⁻¹' Ioo (-ε₂) ε₂ ∈ 𝓝 x₀ :=
    hc_phi.preimage_mem_nhds (by simpa using isOpen_Ioo.mem_nhds ⟨neg_lt_zero.mpr hε₂.1, hε₂.1⟩)
  rw [nhds_prod_eq, Filter.mem_prod_iff] at hnhds_Ω hnhds_ker
  obtain ⟨A₁, hA₁, B₁, hB₁, hAB₁⟩ := hnhds_Ω
  obtain ⟨A₂, hA₂, B₂, hB₂, hAB₂⟩ := hnhds_ker
  obtain ⟨δ, hδ, hδ_sub⟩ := Metric.mem_nhds_iff.mp
    (Filter.inter_mem (Filter.inter_mem hA₁ hA₂) (Filter.inter_mem hnhds_dom hnhds_phi))
  obtain ⟨η, hη, hη_sub⟩ := Metric.mem_nhds_iff.mp
    (Filter.inter_mem (Filter.inter_mem hB₁ hB₂)
      (Ioo_mem_nhds (sub_lt_self lam₀ hη_raw) (lt_add_of_pos_right lam₀ hη_raw)))
  have hball_sub_Ω : ball x₀ δ ×ˢ Ioo (lam₀ - η) (lam₀ + η) ⊆ Ω := fun ⟨x, lam⟩ ⟨hx, hl⟩ ↦ by
    have hl_b : lam ∈ ball lam₀ η := by rwa [Real.ball_eq_Ioo]
    exact @hAB₁ (x, lam) ⟨(hδ_sub hx).1.1, (hη_sub hl_b).1.1⟩
  have hpre_x : ContinuousAt xCurve 0 := hxCurve_cont
  have hpre_l : ContinuousAt lamCurve 0 := hlamCurve_cont
  have hx0_eq : xCurve 0 = x₀ := by
    simp [xCurve, ψ, show ιK 0 = 0 from map_zero ιK, hlamC0]
  obtain ⟨ε_x, hε_x, hx_ball⟩ := Metric.mem_nhds_iff.mp
    (hpre_x.preimage_mem_nhds (by rw [hx0_eq]; exact ball_mem_nhds x₀ hδ))
  obtain ⟨ε_l, hε_l, hl_ball⟩ := Metric.mem_nhds_iff.mp
    (hpre_l.preimage_mem_nhds (by
      rw [hlamC0]; exact Ioo_mem_nhds (sub_lt_self lam₀ hη) (lt_add_of_pos_right lam₀ hη)))
  let ε : ℝ := min (ε₂ / 2) (min (ε_x / 2) (ε_l / 2))
  have hε_pos : 0 < ε := lt_min (half_pos hε₂.1) (lt_min (half_pos hε_x) (half_pos hε_l))
  have hε_lt_ε₂ : ε < ε₂ := (min_le_left _ _).trans_lt (half_lt_self hε₂.1)
  have hε_le_ε₁ : ε ≤ ε₁ := hε_lt_ε₂.le.trans hε₂.2.le
  have hε_sub_Icc : Icc (-ε) ε ⊆ Icc (-ε₁) ε₁ := fun s hs ↦
    ⟨by linarith [hs.1], by linarith [hs.2]⟩
  have hε_sub_ε₀ : Ioo (-ε) ε ⊆ Ioo (-ε₀) ε₀ :=
    fun s hs ↦ hε₁_sub (hε_sub_Icc (Ioo_subset_Icc_self hs))
  have hprojKer_eq (x : M → ℝ) : S.projKer (x - x₀) = ιK (φ₀ (x - x₀)) := by
    have h1 : (S.projKer (x - x₀) : M → ℝ) ∈ Submodule.span ℝ {v} :=
      hker ▸ (S.projKer (x - x₀)).2
    obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp h1
    have hc_eq : c = φ₀ (x - x₀) := by
      have hsum := congrArg φ₀ (S.projKer_add_projDomCompl (x - x₀))
      have hdom0 : φ₀ (S.projDomCompl (x - x₀) : M → ℝ) = 0 := by
        let z : M → ℝ := (S.projDomCompl (x - x₀) : M → ℝ)
        have hz : z ∈ (φ₀ : (M → ℝ) →ₗ[ℝ] ℝ).ker := by
          rw [← hdom]
          exact (S.projDomCompl (x - x₀)).2
        exact hz
      rw [map_add, hdom0, add_zero, ← hc, map_smul, hφ₀_v, smul_eq_mul, mul_one] at hsum
      exact hsum
    exact Subtype.ext (hc.symm.trans (congrArg (· • v) hc_eq))
  have hxCurve_in_ball {s : ℝ} (hs : s ∈ Icc (-ε) ε) : xCurve s ∈ ball x₀ δ :=
    hx_ball (by
      rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_lt]
      have h1 : ε ≤ ε_x / 2 := (min_le_right _ _).trans (min_le_left _ _)
      exact ⟨by linarith [hs.1, h1, half_lt_self hε_x],
        by linarith [hs.2, h1, half_lt_self hε_x]⟩)
  have hlamCurve_in_Ioo {s : ℝ} (hs : s ∈ Icc (-ε) ε) :
      lamCurve s ∈ Ioo (lam₀ - η) (lam₀ + η) :=
    hl_ball (by
      rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_lt]
      have h1 : ε ≤ ε_l / 2 := (min_le_right _ _).trans (min_le_right _ _)
      exact ⟨by linarith [hs.1, h1, half_lt_self hε_l],
        by linarith [hs.2, h1, half_lt_self hε_l]⟩)
  have hsol_iff {x : M → ℝ} {lam : ℝ} (hx : x ∈ ball x₀ δ)
      (hlam : lam ∈ Ioo (lam₀ - η) (lam₀ + η)) :
      g x lam = 0 ↔ ∃ s ∈ Ioo (-ε₂) ε₂, x = xCurve s ∧ lam = lamCurve s := by
    let s := φ₀ (x - x₀)
    have hs_ε₂ : s ∈ Ioo (-ε₂) ε₂ := (hδ_sub hx).2.2
    have hs_ε₀ : s ∈ Ioo (-ε₀) ε₀ :=
      hε₁_sub ⟨(neg_le_neg hε₂.2.le).trans hs_ε₂.1.le, hs_ε₂.2.le.trans hε₂.2.le⟩
    have hlam_b : lam ∈ ball lam₀ η := by rwa [Real.ball_eq_Ioo]
    have hU_mem : (lam, ιK s) ∈ U_ls := by
      rw [← hprojKer_eq x]
      exact @hAB₂ (x, lam) ⟨(hδ_sub hx).1.2, (hη_sub hlam_b).1.2⟩
    have hV_mem : S.projDomCompl (x - x₀) ∈ V_ls := (hδ_sub hx).2.1
    have hsum_x : x₀ + (ιK s : M → ℝ) + (S.projDomCompl (x - x₀) : M → ℝ) = x := by
      rw [← hprojKer_eq x, add_assoc, S.projKer_add_projDomCompl, add_sub_cancel]
    have hls := (hUV (lam, ιK s) hU_mem (S.projDomCompl (x - x₀)) hV_mem).2
    have hphi_ι : φ₀ (ιK s : M → ℝ) = s := by
      change φ₀ (s • v) = s
      rw [map_smul, hφ₀_v, smul_eq_mul, mul_one]
    change g (x₀ + ((0 : M → ℝ) + (ιK s : M → ℝ) + (S.projDomCompl (x - x₀) : M → ℝ))) lam = 0 ↔
      S.projDomCompl (x - x₀) = ψ (lam, ιK s) ∧ fRed (lam, φ₀ (ιK s : M → ℝ)) = 0 at hls
    rw [zero_add, ← add_assoc, hsum_x, hphi_ι, hfRed_iff lam (hη_sub hlam_b).2 s hs_ε₀] at hls
    constructor
    · intro hg0
      obtain ⟨hw_eq, rfl⟩ := hls.mp hg0
      refine ⟨s, hs_ε₂, ?_, rfl⟩
      have hx_eq : x₀ + (S.projKer (x - x₀) : M → ℝ) + (S.projDomCompl (x - x₀) : M → ℝ) = x := by
        rw [add_assoc, S.projKer_add_projDomCompl, add_sub_cancel]
      rw [← hx_eq, hprojKer_eq x, hw_eq]
      rfl
    · rintro ⟨s', _, rfl, rfl⟩
      have h1 : xCurve s' - x₀ = (ιK s' : M → ℝ) + (ψ (lamCurve s', ιK s') : M → ℝ) := by
        simp [xCurve, ιK, add_assoc]
      have hdom_eq : S.projDomCompl (xCurve s' - x₀) = ψ (lamCurve s', ιK s') := by
        rw [h1, map_add, S.projDomCompl_apply_ker, S.projDomCompl_apply_domCompl, zero_add]
      have hmem_dom : φ₀ (ψ (lamCurve s', ιK s') : M → ℝ) = 0 := by
        change (ψ (lamCurve s', ιK s') : M → ℝ) ∈ (φ₀ : (M → ℝ) →ₗ[ℝ] ℝ).ker
        rw [← hdom]
        exact (ψ _).2
      have hss' : s = s' := by
        change φ₀ (xCurve s' - x₀) = s'
        rw [h1, map_add, hmem_dom, add_zero,
          show (ιK s' : M → ℝ) = s' • v from rfl, map_smul, hφ₀_v, smul_eq_mul, mul_one]
      refine hls.mpr ⟨?_, congrArg lamCurve hss'.symm⟩
      rw [hss']
      exact hdom_eq
  have hgt_lam₀ {s : ℝ} (hs : s ∈ Ioo (-ε₂) ε₂) (hne : s ≠ 0) : lam₀ < lamCurve s := by
    have hs₁ : s ∈ Icc (-ε₁) ε₁ := ⟨by linarith [hs.1, hε₂.2], by linarith [hs.2, hε₂.2]⟩
    rcases lt_or_gt_of_ne hne with hlt | hgt'
    · simpa [hlamC0] using hlamCurve_anti ⟨hs₁.1, hlt.le⟩ ⟨neg_nonpos.mpr hε₁_pos.le, le_rfl⟩ hlt
    · simpa [hlamC0] using hlamCurve_mono ⟨le_rfl, hε₁_pos.le⟩ ⟨hgt'.le, hs₁.2⟩ hgt'
  have hxCurve_inj : ∀ s₁ ∈ Ioo (-ε) ε, ∀ s₂ ∈ Ioo (-ε) ε, xCurve s₁ = xCurve s₂ → s₁ = s₂ := by
    intro s₁ _ s₂ _ hx_eq
    have hphi (s : ℝ) : φ₀ (xCurve s - x₀) = s := by
      have hmem_dom : φ₀ (ψ (lamCurve s, ιK s) : M → ℝ) = 0 := by
        change (ψ (lamCurve s, ιK s) : M → ℝ) ∈ (φ₀ : (M → ℝ) →ₗ[ℝ] ℝ).ker
        rw [← hdom]
        exact (ψ _).2
      have h1 : xCurve s - x₀ = s • v + (ψ (lamCurve s, ιK s) : M → ℝ) := by
        simp [xCurve, add_assoc]
      rw [h1, map_add, hmem_dom, add_zero, map_smul, hφ₀_v, smul_eq_mul, mul_one]
    simpa [hphi s₁, hphi s₂] using congrArg (fun x ↦ φ₀ (x - x₀)) hx_eq
  let η₀ : ℝ := min (η / 2) (min (lamCurve (-ε) - lam₀) (lamCurve ε - lam₀))
  have hη₀_pos : 0 < η₀ := lt_min (half_pos hη)
    (lt_min (sub_pos.mpr (hgt_lam₀ ⟨neg_lt_neg hε_lt_ε₂, neg_lt_zero.mpr hε_pos |>.trans hε₂.1⟩
      (neg_ne_zero.mpr hε_pos.ne'))) (sub_pos.mpr (hgt_lam₀ ⟨(neg_lt_zero.mpr hε₂.1).trans hε_pos,
      hε_lt_ε₂⟩ hε_pos.ne')))
  have hη₀_lt : η₀ < η := (min_le_left _ _).trans_lt (half_lt_self hη)
  have hno_neg : ∀ lam ∈ Ioo (lam₀ - η) lam₀, ∀ x ∈ ball x₀ δ, g x lam ≠ 0 := by
    intro lam hlam x hx hg0
    obtain ⟨s, hs, -, rfl⟩ := (hsol_iff hx ⟨hlam.1, hlam.2.trans (lt_add_of_pos_right _ hη)⟩).mp hg0
    rcases eq_or_ne s 0 with rfl | hne
    · linarith [hlam.2, hlamC0]
    · linarith [hlam.2, hgt_lam₀ hs hne]
  have huniq0 : {x ∈ ball x₀ δ | g x lam₀ = 0} = {x₀} := by
    ext x
    simp only [mem_ofPred_eq, mem_singleton_iff]
    refine ⟨fun ⟨hx, hg0⟩ ↦ ?_, ?_⟩
    · obtain ⟨s, hs, hx_eq, hlam_eq⟩ :=
        (hsol_iff hx ⟨sub_lt_self _ hη, lt_add_of_pos_right _ hη⟩).mp hg0
      rcases eq_or_ne s 0 with rfl | hne
      · exact hx_eq.trans hx0_eq
      · exact absurd hlam_eq.symm (hgt_lam₀ hs hne).ne'
    · rintro rfl
      exact ⟨mem_ball_self hδ, heq⟩
  have htwo_pos : ∀ lam ∈ Ioo lam₀ (lam₀ + η₀), ∃ s₁ ∈ Ioo (-ε) 0, ∃ s₂ ∈ Ioo 0 ε,
      lamCurve s₁ = lam ∧ lamCurve s₂ = lam ∧
      {x ∈ ball x₀ δ | g x lam = 0} = {xCurve s₁, xCurve s₂} ∧ xCurve s₁ ≠ xCurve s₂ ∧
      ((HasHyperbolicStableDim g lam (xCurve s₁) κ ∧
        HasHyperbolicStableDim g lam (xCurve s₂) (κ + 1)) ∨
       (HasHyperbolicStableDim g lam (xCurve s₁) (κ + 1) ∧
        HasHyperbolicStableDim g lam (xCurve s₂) κ)) := by
    intro lam hlam
    have hlam_Ioo : lam ∈ Ioo (lam₀ - η) (lam₀ + η) :=
      ⟨(sub_lt_self lam₀ hη).trans hlam.1, hlam.2.trans (add_lt_add_right hη₀_lt lam₀)⟩
    have hcontL : ContinuousOn lamCurve (Icc (-ε) 0) :=
      (hlamC_cd.continuousOn).mono fun s hs ↦ hε₁_sub (hε_sub_Icc ⟨hs.1, hs.2.trans hε_pos.le⟩)
    have hcontR : ContinuousOn lamCurve (Icc 0 ε) :=
      (hlamC_cd.continuousOn).mono fun s hs ↦
        hε₁_sub (hε_sub_Icc ⟨(neg_nonpos.mpr hε_pos.le).trans hs.1, hs.2⟩)
    have hle_L : lam ≤ lamCurve (-ε) := by
      have h1 : η₀ ≤ lamCurve (-ε) - lam₀ := (min_le_right _ _).trans (min_le_left _ _)
      linarith [hlam.2]
    have hle_R : lam ≤ lamCurve ε := by
      have h1 : η₀ ≤ lamCurve ε - lam₀ := (min_le_right _ _).trans (min_le_right _ _)
      linarith [hlam.2]
    obtain ⟨s₁, hs₁_Icc, hs₁_eq⟩ := intermediate_value_Icc' (neg_nonpos.mpr hε_pos.le) hcontL
      ⟨hlamC0 ▸ hlam.1.le, hle_L⟩
    obtain ⟨s₂, hs₂_Icc, hs₂_eq⟩ := intermediate_value_Icc hε_pos.le hcontR
      ⟨hlamC0 ▸ hlam.1.le, hle_R⟩
    have hs₁_Ioo : s₁ ∈ Ioo (-ε) 0 := by
      have hmin1 : η₀ ≤ lamCurve (-ε) - lam₀ := (min_le_right _ _).trans (min_le_left _ _)
      refine ⟨lt_of_le_of_ne hs₁_Icc.1 fun h ↦ ?_, lt_of_le_of_ne hs₁_Icc.2 fun h ↦ ?_⟩
      · have hle : lamCurve (-ε) = lam := h ▸ hs₁_eq
        linarith [hlam.2]
      · have hle : lam₀ = lam := hlamC0 ▸ h ▸ hs₁_eq
        linarith [hlam.1]
    have hs₂_Ioo : s₂ ∈ Ioo 0 ε := by
      have hmin2 : η₀ ≤ lamCurve ε - lam₀ := (min_le_right _ _).trans (min_le_right _ _)
      refine ⟨lt_of_le_of_ne hs₂_Icc.1 fun h ↦ ?_, lt_of_le_of_ne hs₂_Icc.2 fun h ↦ ?_⟩
      · have hle : lam₀ = lam := hlamC0 ▸ h.symm ▸ hs₂_eq
        linarith [hlam.1]
      · have hle : lamCurve ε = lam := h ▸ hs₂_eq
        linarith [hlam.2]
    have hx₁ : xCurve s₁ ∈ ball x₀ δ :=
      hxCurve_in_ball (Ioo_subset_Icc_self ⟨hs₁_Ioo.1, hs₁_Ioo.2.trans hε_pos⟩)
    have hx₂ : xCurve s₂ ∈ ball x₀ δ :=
      hxCurve_in_ball (Ioo_subset_Icc_self ⟨(neg_lt_zero.mpr hε_pos).trans hs₂_Ioo.1, hs₂_Ioo.2⟩)
    have hg₁ : g (xCurve s₁) lam = 0 :=
      (hsol_iff hx₁ hlam_Ioo).mpr
        ⟨s₁, ⟨(neg_lt_neg hε_lt_ε₂).trans hs₁_Ioo.1, hs₁_Ioo.2.trans hε₂.1⟩, rfl, hs₁_eq.symm⟩
    have hg₂ : g (xCurve s₂) lam = 0 :=
      (hsol_iff hx₂ hlam_Ioo).mpr
        ⟨s₂, ⟨(neg_lt_zero.mpr hε₂.1).trans hs₂_Ioo.1, hs₂_Ioo.2.trans hε_lt_ε₂⟩, rfl, hs₂_eq.symm⟩
    have hset : {x ∈ ball x₀ δ | g x lam = 0} = {xCurve s₁, xCurve s₂} := by
      ext x
      simp only [mem_ofPred_eq, mem_insert_iff, mem_singleton_iff]
      refine ⟨fun ⟨hx, hg0⟩ ↦ ?_, ?_⟩
      · obtain ⟨s, hs, hx_eq, hlam_eq⟩ := (hsol_iff hx hlam_Ioo).mp hg0
        have hs_Icc : s ∈ Icc (-ε₁) ε₁ := ⟨by linarith [hs.1, hε₂.2], by linarith [hs.2, hε₂.2]⟩
        rcases lt_trichotomy s 0 with hlt | rfl | hgt'
        · exact Or.inl (hx_eq.trans (congrArg xCurve (hlamCurve_anti.injOn ⟨hs_Icc.1, hlt.le⟩
            ⟨(neg_le_neg hε_le_ε₁).trans hs₁_Icc.1, hs₁_Icc.2⟩ (hlam_eq.symm.trans hs₁_eq.symm))))
        · exact absurd (hlamC0 ▸ hlam_eq.symm) hlam.1.ne
        · exact Or.inr (hx_eq.trans (congrArg xCurve (hlamCurve_mono.injOn ⟨hgt'.le, hs_Icc.2⟩
            ⟨hs₂_Icc.1, hs₂_Icc.2.trans hε_le_ε₁⟩ (hlam_eq.symm.trans hs₂_eq.symm))))
      · rintro (hx_eq | hx_eq)
        · rw [hx_eq]; exact ⟨hx₁, hg₁⟩
        · rw [hx_eq]; exact ⟨hx₂, hg₂⟩
    have hx_ne : xCurve s₁ ≠ xCurve s₂ := fun h ↦ by
      have heq := hxCurve_inj s₁ ⟨hs₁_Ioo.1, hs₁_Ioo.2.trans hε_pos⟩
        s₂ ⟨(neg_lt_zero.mpr hε_pos).trans hs₂_Ioo.1, hs₂_Ioo.2⟩ h
      exact (heq ▸ hs₁_Ioo.2).not_gt hs₂_Ioo.1
    have hs₁_ε₂ : s₁ ∈ Ioo (-ε₂) 0 := ⟨(neg_lt_neg hε_lt_ε₂).trans hs₁_Ioo.1, hs₁_Ioo.2⟩
    have hs₂_ε₂ : s₂ ∈ Ioo 0 ε₂ := ⟨hs₂_Ioo.1, hs₂_Ioo.2.trans hε_lt_ε₂⟩
    obtain ⟨hG1_hyp, hG2_hyp, hdims⟩ := hcross s₁ hs₁_ε₂ s₂ hs₂_ε₂
    have hg_slice_cd : ContDiffOn ℝ 1 (fun x ↦ g x lam) (ball x₀ δ) :=
      (hg.of_le hk1).comp (contDiffOn_id.prodMk contDiffOn_const)
        fun x hx ↦ hball_sub_Ω ⟨hx, hlam_Ioo⟩
    have hG1_eq : G s₁ = spatialJacobian g (xCurve s₁) lam := by
      change spatialJacobian g (xCurve s₁) (lamCurve s₁) = spatialJacobian g (xCurve s₁) lam
      rw [hs₁_eq]
    have hG2_eq : G s₂ = spatialJacobian g (xCurve s₂) lam := by
      change spatialJacobian g (xCurve s₂) (lamCurve s₂) = spatialJacobian g (xCurve s₂) lam
      rw [hs₂_eq]
    have hG1_hyp' : (LinearMap.toMatrix (Pi.basisFun ℝ M) (Pi.basisFun ℝ M)
        (fderiv ℝ (fun x ↦ g x lam) (xCurve s₁)).toLinearMap).IsSpectrallyHyperbolic := by
      rw [← spatialJacobian_def, ← hG1_eq]
      exact hG1_hyp
    have hG2_hyp' : (LinearMap.toMatrix (Pi.basisFun ℝ M) (Pi.basisFun ℝ M)
        (fderiv ℝ (fun x ↦ g x lam) (xCurve s₂)).toLinearMap).IsSpectrallyHyperbolic := by
      rw [← spatialJacobian_def, ← hG2_eq]
      exact hG2_hyp
    have hd1 := exists_localStableManifold_dim isOpen_ball hx₁ hg_slice_cd hg₁ hG1_hyp'
    have hd2 := exists_localStableManifold_dim isOpen_ball hx₂ hg_slice_cd hg₂ hG2_hyp'
    have hhyp1 : ∀ d,
        ((G s₁).charpoly.map (algebraMap ℝ ℂ)).roots.countP (fun z : ℂ ↦ z.re < 0) = d →
        HasHyperbolicStableDim g lam (xCurve s₁) d := fun d hd ↦ by
      have hjac : (spatialJacobian g (xCurve s₁) lam).IsSpectrallyHyperbolic := hG1_eq ▸ hG1_hyp
      have hd_eq : (((LinearMap.toMatrix (Pi.basisFun ℝ M) (Pi.basisFun ℝ M)
          (fderiv ℝ (fun x ↦ g x lam) (xCurve s₁)).toLinearMap).charpoly.map
            (algebraMap ℝ ℂ)).roots.countP (fun z : ℂ ↦ z.re < 0)) = d := by
        rw [← spatialJacobian_def, ← hG1_eq]
        exact hd
      exact ⟨hjac, hd_eq ▸ hd1⟩
    have hhyp2 : ∀ d,
        ((G s₂).charpoly.map (algebraMap ℝ ℂ)).roots.countP (fun z : ℂ ↦ z.re < 0) = d →
        HasHyperbolicStableDim g lam (xCurve s₂) d := fun d hd ↦ by
      have hjac : (spatialJacobian g (xCurve s₂) lam).IsSpectrallyHyperbolic := hG2_eq ▸ hG2_hyp
      have hd_eq : (((LinearMap.toMatrix (Pi.basisFun ℝ M) (Pi.basisFun ℝ M)
          (fderiv ℝ (fun x ↦ g x lam) (xCurve s₂)).toLinearMap).charpoly.map
            (algebraMap ℝ ℂ)).roots.countP (fun z : ℂ ↦ z.re < 0)) = d := by
        rw [← spatialJacobian_def, ← hG2_eq]
        exact hd
      exact ⟨hjac, hd_eq ▸ hd2⟩
    refine ⟨s₁, hs₁_Ioo, s₂, hs₂_Ioo, hs₁_eq, hs₂_eq, hset, hx_ne, ?_⟩
    rcases hdims with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact Or.inl ⟨hhyp1 κ h1, hhyp2 (κ + 1) h2⟩
    · exact Or.inr ⟨hhyp1 (κ + 1) h1, hhyp2 κ h2⟩
  refine ⟨δ, ε, η, η₀, hδ, hε_pos, hη, ⟨hη₀_pos, hη₀_lt⟩, hball_sub_Ω, xCurve, lamCurve,
    hxCurve_cd.mono hε_sub_ε₀, hlamC_cd.mono hε_sub_ε₀,
    hx0_eq, hlamC0, ?_, hlamC_d1, hlamC_d2_pos,
    fun s hs ↦ ?_, fun x hx lam hlam ↦ ?_, hxCurve_inj, hno_neg, huniq0, htwo_pos⟩
  · have hlamC_at :=
      ((hlamC_cd.contDiffAt (isOpen_Ioo.mem_nhds ⟨neg_lt_zero.mpr hε₀, hε₀⟩)).differentiableAt
        hk0).hasDerivAt.congr_deriv hlamC_d1
    have hψ_at :=
      ((S.contDiffAt_complementMap_base hΩ_F hmem_F hF hk0).differentiableAt hk0).hasFDerivAt
    have hp_d := HasDerivAt.prodMk hlamC_at (hιK_d 0)
    have h0_p : (lamCurve 0, ιK 0) = (lam₀, (0 : L₀.ker)) := Prod.ext hlamC0 (map_zero ιK)
    have hψ_d := (h0_p ▸ hψ_at : HasFDerivAt ψ (fderiv ℝ ψ (lam₀, 0))
      (lamCurve 0, ιK 0)).comp_hasDerivAt (0 : ℝ) hp_d
    have h0_inr : fderiv ℝ ψ (lam₀, 0) (0, ιK 1) = 0 :=
      S.fderiv_complementMap_apply_inr hΩ_F hmem_F hF hk1 (ιK 1)
    have hψ_d0 := hψ_d.congr_deriv h0_inr
    have h1 := (S.domCompl.subtypeL.hasFDerivAt.comp_hasDerivAt (0 : ℝ) hψ_d0).congr_deriv
      (map_zero S.domCompl.subtypeL)
    have hsum := ((hasDerivAt_const (0 : ℝ) x₀).add ((hasDerivAt_id (0 : ℝ)).smul_const v)).add h1
    have hder : 0 + (1 : ℝ) • v + (0 : M → ℝ) = v := by rw [zero_add, one_smul, add_zero]
    have heq_x : (((fun _ : ℝ ↦ x₀) + fun y ↦ id y • v) +
        ⇑S.domCompl.subtypeL ∘ ψ ∘ fun s ↦ (lamCurve s, ιK s)) = xCurve := rfl
    exact (heq_x ▸ hsum.congr_deriv hder).deriv
  · have hs_Icc := Ioo_subset_Icc_self hs
    refine ⟨hxCurve_in_ball hs_Icc, hlamCurve_in_Ioo hs_Icc, ?_⟩
    exact (hsol_iff (hxCurve_in_ball hs_Icc) (hlamCurve_in_Ioo hs_Icc)).mpr
      ⟨s, ⟨(neg_lt_neg hε_lt_ε₂).trans hs.1, hs.2.trans hε_lt_ε₂⟩, rfl, rfl⟩
  · constructor
    · intro hg0
      rcases lt_trichotomy lam lam₀ with hlt | hlam_eq | hgt'
      · exact absurd hg0
          (hno_neg lam ⟨(sub_lt_sub_left hη₀_lt lam₀).trans hlam.1, hlt⟩ x hx)
      · rw [hlam_eq] at hg0
        have hx0 : x = x₀ := by
          have : x ∈ {x ∈ ball x₀ δ | g x lam₀ = 0} := ⟨hx, hg0⟩
          rw [huniq0, mem_singleton_iff] at this
          exact this
        exact ⟨0, ⟨neg_lt_zero.mpr hε_pos, hε_pos⟩,
          hx0.trans hx0_eq.symm, hlam_eq.trans hlamC0.symm⟩
      · obtain ⟨s₁, hs₁, s₂, hs₂, hl₁, hl₂, hset, -⟩ := htwo_pos lam ⟨hgt', hlam.2⟩
        have hmem_set : x = xCurve s₁ ∨ x = xCurve s₂ := by
          have : x ∈ ({xCurve s₁, xCurve s₂} : Set (M → ℝ)) := by rw [← hset]; exact ⟨hx, hg0⟩
          simpa using this
        rcases hmem_set with hx_eq | hx_eq
        · exact ⟨s₁, ⟨hs₁.1, hs₁.2.trans hε_pos⟩, hx_eq, hl₁.symm⟩
        · exact ⟨s₂, ⟨(neg_lt_zero.mpr hε_pos).trans hs₂.1, hs₂.2⟩, hx_eq, hl₂.symm⟩
    · rintro ⟨s, hs, hx_eq, hlam_eq⟩
      have hs_Icc := Ioo_subset_Icc_self hs
      rw [hx_eq, hlam_eq]
      exact (hsol_iff (hxCurve_in_ball hs_Icc) (hlamCurve_in_Ioo hs_Icc)).mpr
        ⟨s, ⟨(neg_lt_neg hε_lt_ε₂).trans hs.1, hs.2.trans hε_lt_ε₂⟩, rfl, rfl⟩

/-- **Saddle-node bifurcation theorem**: for a `C^k` (`k ≥ 2`) one-parameter ODE family
$\dot{x} = g(x, \lambda)$ in $\mathbb{R}^M$ with equilibrium $(x_0, \lambda_0) \in \Omega$
satisfying `(SN1)`, `(SN2)`, and `(SN3)`, there exists a `C^k` branch $(x(s), \lambda(s))$
passing through $(x_0, \lambda_0)$ at $s = 0$, tangent to $(M \to \mathbb{R}) \times \{\lambda_0\}$
with $x'(0) = v$, $\lambda'(0) = 0$, $\lambda''(0) \neq 0$, such that all local equilibria are
exhausted by the branch, and according to the sign of
`turnDir := -(w ⬝ᵥ D²_x g(x₀, λ₀)[v, v]) / (w ⬝ᵥ ∂_λ g(x₀, λ₀))`, one side of $\lambda_0$ has no
local equilibria while the other has two hyperbolic equilibria with local stable manifold dimensions
`κ` and `κ + 1`. -/
theorem saddleNodeBifurcation {M : Type*} [Fintype M] [DecidableEq M]
    {g : (M → ℝ) → ℝ → (M → ℝ)} {Ω : Set ((M → ℝ) × ℝ)} {x₀ : M → ℝ} {lam₀ : ℝ}
    {k : ℕ∞} {κ : ℕ} {v w : M → ℝ}
    (hΩ : IsOpen Ω) (hmem : (x₀, lam₀) ∈ Ω) (hk : (2 : ℕ∞) ≤ k)
    (hg : ContDiffOn ℝ k (fun p : (M → ℝ) × ℝ ↦ g p.1 p.2) Ω)
    (heq : g x₀ lam₀ = 0)
    (hSN1 : IsSN1 (spatialJacobian g x₀ lam₀) κ v w)
    (hSN2 : IsSN2 g x₀ lam₀ w)
    (hSN3 : IsSN3 g x₀ lam₀ v w) :
    let turnDir : ℝ :=
      -(w ⬝ᵥ fderiv ℝ (fun x ↦ fderiv ℝ (fun y ↦ g y lam₀) x) x₀ v v) /
        (w ⬝ᵥ deriv (fun lam ↦ g x₀ lam) lam₀)
    ∃ (δ ε η η₀ : ℝ), 0 < δ ∧ 0 < ε ∧ 0 < η ∧ η₀ ∈ Ioo 0 η ∧
      ball x₀ δ ×ˢ Ioo (lam₀ - η) (lam₀ + η) ⊆ Ω ∧
      ∃ (xCurve : ℝ → (M → ℝ)) (lamCurve : ℝ → ℝ),
        ContDiffOn ℝ k xCurve (Ioo (-ε) ε) ∧
        ContDiffOn ℝ k lamCurve (Ioo (-ε) ε) ∧
        xCurve 0 = x₀ ∧ lamCurve 0 = lam₀ ∧
        deriv xCurve 0 = v ∧ deriv lamCurve 0 = 0 ∧
        deriv (deriv lamCurve) 0 ≠ 0 ∧
        (∀ s ∈ Ioo (-ε) ε, xCurve s ∈ ball x₀ δ ∧
          lamCurve s ∈ Ioo (lam₀ - η) (lam₀ + η) ∧ g (xCurve s) (lamCurve s) = 0) ∧
        (∀ x ∈ ball x₀ δ, ∀ lam ∈ Ioo (lam₀ - η₀) (lam₀ + η₀),
          g x lam = 0 ↔ ∃ s ∈ Ioo (-ε) ε, x = xCurve s ∧ lam = lamCurve s) ∧
        (∀ s₁ ∈ Ioo (-ε) ε, ∀ s₂ ∈ Ioo (-ε) ε, xCurve s₁ = xCurve s₂ → s₁ = s₂) ∧
        {x ∈ ball x₀ δ | g x lam₀ = 0} = {x₀} ∧
        (0 < turnDir →
          0 < deriv (deriv lamCurve) 0 ∧
          (∀ lam ∈ Ioo (lam₀ - η) lam₀, ∀ x ∈ ball x₀ δ, g x lam ≠ 0) ∧
          (∀ lam ∈ Ioo lam₀ (lam₀ + η₀), ∃ s₁ ∈ Ioo (-ε) 0, ∃ s₂ ∈ Ioo 0 ε,
            lamCurve s₁ = lam ∧ lamCurve s₂ = lam ∧
            {x ∈ ball x₀ δ | g x lam = 0} = {xCurve s₁, xCurve s₂} ∧
            xCurve s₁ ≠ xCurve s₂ ∧
            ((HasHyperbolicStableDim g lam (xCurve s₁) κ ∧
              HasHyperbolicStableDim g lam (xCurve s₂) (κ + 1)) ∨
             (HasHyperbolicStableDim g lam (xCurve s₁) (κ + 1) ∧
              HasHyperbolicStableDim g lam (xCurve s₂) κ)))) ∧
        (turnDir < 0 →
          deriv (deriv lamCurve) 0 < 0 ∧
          (∀ lam ∈ Ioo lam₀ (lam₀ + η), ∀ x ∈ ball x₀ δ, g x lam ≠ 0) ∧
          (∀ lam ∈ Ioo (lam₀ - η₀) lam₀, ∃ s₁ ∈ Ioo (-ε) 0, ∃ s₂ ∈ Ioo 0 ε,
            lamCurve s₁ = lam ∧ lamCurve s₂ = lam ∧
            {x ∈ ball x₀ δ | g x lam = 0} = {xCurve s₁, xCurve s₂} ∧
            xCurve s₁ ≠ xCurve s₂ ∧
            ((HasHyperbolicStableDim g lam (xCurve s₁) κ ∧
              HasHyperbolicStableDim g lam (xCurve s₂) (κ + 1)) ∨
             (HasHyperbolicStableDim g lam (xCurve s₁) (κ + 1) ∧
              HasHyperbolicStableDim g lam (xCurve s₂) κ)))) := by
  intro turnDir
  have hturn_ne : turnDir ≠ 0 := by
    dsimp only [turnDir]
    exact div_ne_zero (neg_ne_zero.mpr hSN3) hSN2
  rcases lt_or_gt_of_ne hturn_ne with hturn_neg | hturn_pos
  · let g' : (M → ℝ) → ℝ → (M → ℝ) := fun x μ ↦ g x (2 * lam₀ - μ)
    let Ω' : Set ((M → ℝ) × ℝ) := (fun p : (M → ℝ) × ℝ ↦ (p.1, 2 * lam₀ - p.2)) ⁻¹' Ω
    have hΩ' : IsOpen Ω' :=
      hΩ.preimage (continuous_fst.prodMk (continuous_const.sub continuous_snd))
    have hlam0_eq : 2 * lam₀ - lam₀ = lam₀ := by ring
    have hmem' : (x₀, lam₀) ∈ Ω' := by
      change (x₀, 2 * lam₀ - lam₀) ∈ Ω
      rwa [hlam0_eq]
    have hg' : ContDiffOn ℝ k (fun p : (M → ℝ) × ℝ ↦ g' p.1 p.2) Ω' :=
      hg.comp (contDiff_fst.prodMk (contDiff_const.sub contDiff_snd)).contDiffOn fun _ h ↦ h
    have heq' : g' x₀ lam₀ = 0 := by
      change g x₀ (2 * lam₀ - lam₀) = 0
      rwa [hlam0_eq]
    have hg_slice_eq : (fun x ↦ g' x lam₀) = fun x ↦ g x lam₀ := by
      funext x; simp [g', hlam0_eq]
    have hSN1' : IsSN1 (spatialJacobian g' x₀ lam₀) κ v w := by
      simpa [spatialJacobian_def, hg_slice_eq] using hSN1
    have hderiv_g' : deriv (fun μ ↦ g' x₀ μ) lam₀ = -deriv (fun lam ↦ g x₀ lam) lam₀ := by
      have hk1 : (1 : WithTop ℕ∞) ≤ k := le_trans (by norm_num) (WithTop.coe_le_coe.mpr hk)
      have hlam_cd : ContDiffAt ℝ 1 (fun lam ↦ g x₀ lam) lam₀ :=
        ((hg.contDiffAt (hΩ.mem_nhds hmem)).of_le (le_trans (by norm_num)
          (WithTop.coe_le_coe.mpr hk))).comp lam₀ (contDiffAt_const.prodMk contDiffAt_id)
      have hd_g : HasDerivAt (fun lam ↦ g x₀ lam) (deriv (fun lam ↦ g x₀ lam) lam₀)
          (2 * lam₀ - lam₀) := by
        rw [hlam0_eq]
        exact (hlam_cd.differentiableAt (by norm_num)).hasDerivAt
      have hd_refl : HasDerivAt (fun μ : ℝ ↦ 2 * lam₀ - μ) (-1) lam₀ := by
        simpa [sub_eq_add_neg, add_comm] using (hasDerivAt_id lam₀).neg.const_add (2 * lam₀)
      have hc := hd_g.scomp lam₀ hd_refl
      have heq_fn : ((fun lam ↦ g x₀ lam) ∘ fun μ : ℝ ↦ 2 * lam₀ - μ) = fun μ ↦ g' x₀ μ := rfl
      rw [← heq_fn, hc.deriv, neg_one_smul]
    have hSN2' : IsSN2 g' x₀ lam₀ w := by
      rw [isSN2_iff, hderiv_g', dotProduct_neg, neg_ne_zero]
      exact hSN2
    have hSN3' : IsSN3 g' x₀ lam₀ v w := by
      simpa [isSN3_iff, hg_slice_eq] using hSN3
    have hturn_pos' : 0 < -(w ⬝ᵥ fderiv ℝ (fun x ↦ fderiv ℝ (fun y ↦ g' y lam₀) x) x₀ v v) /
        (w ⬝ᵥ deriv (fun μ ↦ g' x₀ μ) lam₀) := by
      rw [hg_slice_eq, hderiv_g', dotProduct_neg, div_neg, neg_pos]
      exact hturn_neg
    obtain ⟨δ, ε, η, η₀, hδ, hε, hη, hη₀, hsub, xCurve, μCurve, hx_cd, hμ_cd, hx0, hμ0,
        hxd1, hμd1, hμd2_pos, hcurve_mem, hsol_iff, hx_inj, hno_neg, huniq0, htwo_pos⟩ :=
      saddleNodeBifurcation_pos hΩ' hmem' hk hg' heq' hSN1' hSN2' hSN3' hturn_pos'
    let lamCurve : ℝ → ℝ := fun s ↦ 2 * lam₀ - μCurve s
    have hlam_d1_ev : deriv lamCurve =ᶠ[𝓝 0] fun s ↦ -deriv μCurve s :=
      Filter.Eventually.of_forall fun s ↦ by simp [lamCurve]
    have hlam_d1 : deriv lamCurve 0 = 0 := by
      rw [hlam_d1_ev.eq_of_nhds, hμd1, neg_zero]
    have hlam_d2 : deriv (deriv lamCurve) 0 = -deriv (deriv μCurve) 0 := by
      rw [hlam_d1_ev.deriv_eq]
      simp
    have hlam_d2_neg : deriv (deriv lamCurve) 0 < 0 := by
      rw [hlam_d2]; exact neg_lt_zero.mpr hμd2_pos
    have hsub_orig : ball x₀ δ ×ˢ Ioo (lam₀ - η) (lam₀ + η) ⊆ Ω := fun ⟨x, lam⟩ ⟨hx, hl⟩ ↦ by
      have hmem' : (x, 2 * lam₀ - lam) ∈ Ω' :=
        hsub ⟨hx, ⟨by linarith [hl.2], by linarith [hl.1]⟩⟩
      simpa [Ω', show 2 * lam₀ - (2 * lam₀ - lam) = lam by ring] using hmem'
    refine ⟨δ, ε, η, η₀, hδ, hε, hη, hη₀, hsub_orig, xCurve, lamCurve, hx_cd,
      contDiffOn_const.sub hμ_cd, hx0, by simp [lamCurve, hμ0, hlam0_eq], hxd1, hlam_d1,
      hlam_d2_neg.ne, fun s hs ↦ ?_, fun x hx lam hl ↦ ?_, hx_inj, ?_,
      fun h ↦ absurd h hturn_neg.not_gt, fun _ ↦ ⟨hlam_d2_neg, fun lam hl x hx ↦ ?_,
        fun lam hl ↦ ?_⟩⟩
    · obtain ⟨hxb, hμb, hg'0⟩ := hcurve_mem s hs
      refine ⟨hxb, ⟨by linarith [hμb.2], by linarith [hμb.1]⟩, ?_⟩
      simpa [g', lamCurve, show 2 * lam₀ - (2 * lam₀ - μCurve s) = μCurve s by ring] using hg'0
    · have hl' : 2 * lam₀ - lam ∈ Ioo (lam₀ - η₀) (lam₀ + η₀) :=
        ⟨by linarith [hl.2], by linarith [hl.1]⟩
      have heq_iff := hsol_iff x hx (2 * lam₀ - lam) hl'
      have hg_eq : g x lam = g' x (2 * lam₀ - lam) := by
        simp [g', show 2 * lam₀ - (2 * lam₀ - lam) = lam by ring]
      rw [hg_eq, heq_iff]
      refine exists_congr fun s ↦ and_congr_right fun _ ↦ and_congr_right fun _ ↦ ?_
      exact ⟨fun h ↦ by simp [lamCurve, ← h],
        fun h ↦ by linarith [show lam = 2 * lam₀ - μCurve s from h]⟩
    · simpa [g', hlam0_eq] using huniq0
    · have hl' : 2 * lam₀ - lam ∈ Ioo (lam₀ - η) lam₀ :=
        ⟨by linarith [hl.2], by linarith [hl.1]⟩
      simpa [g', show 2 * lam₀ - (2 * lam₀ - lam) = lam by ring] using hno_neg _ hl' x hx
    · have hl' : 2 * lam₀ - lam ∈ Ioo lam₀ (lam₀ + η₀) :=
        ⟨by linarith [hl.2], by linarith [hl.1]⟩
      obtain ⟨s₁, hs₁, s₂, hs₂, hμ₁, hμ₂, hset, hx_ne, hdims⟩ := htwo_pos (2 * lam₀ - lam) hl'
      have hcongr : ∀ x, g' x (2 * lam₀ - lam) = g x lam := fun x ↦ by
        simp [g', show 2 * lam₀ - (2 * lam₀ - lam) = lam by ring]
      have hl₁ : lamCurve s₁ = lam := by dsimp only [lamCurve]; linarith
      have hl₂ : lamCurve s₂ = lam := by dsimp only [lamCurve]; linarith
      have hset' : {x ∈ ball x₀ δ | g x lam = 0} = {xCurve s₁, xCurve s₂} := by
        simpa [g', show 2 * lam₀ - (2 * lam₀ - lam) = lam by ring] using hset
      refine ⟨s₁, hs₁, s₂, hs₂, hl₁, hl₂, hset', hx_ne, ?_⟩
      rcases hdims with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact Or.inl ⟨(hasHyperbolicStableDim_congr hcongr).mp h1,
          (hasHyperbolicStableDim_congr hcongr).mp h2⟩
      · exact Or.inr ⟨(hasHyperbolicStableDim_congr hcongr).mp h1,
          (hasHyperbolicStableDim_congr hcongr).mp h2⟩
  · obtain ⟨δ, ε, η, η₀, hδ, hε, hη, hη₀, hsub, xCurve, lamCurve, hx_cd, hlam_cd, hx0, hlam0,
        hxd1, hlamd1, hlamd2_pos, hcurve_mem, hsol_iff, hx_inj, hno_neg, huniq0, htwo_pos⟩ :=
      saddleNodeBifurcation_pos hΩ hmem hk hg heq hSN1 hSN2 hSN3 hturn_pos
    exact ⟨δ, ε, η, η₀, hδ, hε, hη, hη₀, hsub, xCurve, lamCurve, hx_cd, hlam_cd, hx0, hlam0,
      hxd1, hlamd1, hlamd2_pos.ne', hcurve_mem, hsol_iff, hx_inj, huniq0,
      fun _ ↦ ⟨hlamd2_pos, hno_neg, htwo_pos⟩, fun h ↦ absurd h (not_lt_of_gt hturn_pos)⟩

end SaddleNodeBifurcation

end Papers.arxiv_2209_14705
