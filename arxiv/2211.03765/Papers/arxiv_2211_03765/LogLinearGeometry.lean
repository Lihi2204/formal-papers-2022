module
/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Wayne A. Johnson, "Exponential Hilbert series
and hierarchical log-linear models", arXiv:2211.03765 (v1), https://arxiv.org/abs/2211.03765v1.
Original paper copyright (c) 2022 Wayne A. Johnson, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5 of
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original author is implied.
See README.md. -/

public import PaperLib.Geometry.Manifold.EmbeddedSubmanifold.Basic
public import Papers.arxiv_2211_03765.LogLinearModels

import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Geometry.Manifold.Instances.Real

/-!
# Smooth Embedded Submanifold Geometry of Discrete Log-Linear Models

This module formalizes the smooth (`C^∞`) embedded submanifold structure, dimension, and
codimension (degrees of freedom) of discrete log-linear models inside the relative interior of the
probability simplex, under standard Lean axioms.

Using a global smooth log-coordinate shear chart straightening the log-sum-exp normalization
hypersurface along the all-ones direction inside `A.realRowSpan`:

1. `logLinearModel A` is a `C^∞` embedded submanifold of `Ω → ℝ` of dimension `A.rank - 1`
   (`isEmbeddedSubmanifold_logLinearModel`), with `(A.rank - 1)`-dimensional intrinsic tangent
   subspace at every `p ∈ logLinearModel A` (`finrank_tangent_logLinearModel`).
2. `probSimplexInterior Ω` is a `C^∞` embedded submanifold of `Ω → ℝ` of dimension
   `Fintype.card Ω - 1` (`isEmbeddedSubmanifold_probSimplexInterior`,
   `finrank_tangent_probSimplexInterior`).
3. At every `p ∈ logLinearModel A`, the tangent subspace of `logLinearModel A` sits inside the
   tangent subspace of `probSimplexInterior Ω` with codimension (degrees of freedom)
   `Fintype.card Ω - A.rank` (`tangent_logLinearModel_le_tangent_probSimplexInterior`,
   `codim_tangent_logLinearModel`).
4. Specializing to `quadraticInteractionMatrix` gives a `1`-dimensional smooth embedded submanifold
   of `Fin 3 → ℝ` with `1`-dimensional tangent space and `1` degree of freedom inside
   `probSimplexInterior (Fin 3)`.

## Main declarations

- `Papers.arxiv_2211_03765.isEmbeddedSubmanifold_logLinearModel`,
  `Papers.arxiv_2211_03765.finrank_tangent_logLinearModel`,
  `Papers.arxiv_2211_03765.isEmbeddedSubmanifold_probSimplexInterior`,
  `Papers.arxiv_2211_03765.finrank_tangent_probSimplexInterior`,
  `Papers.arxiv_2211_03765.tangent_logLinearModel_le_tangent_probSimplexInterior`,
  `Papers.arxiv_2211_03765.codim_tangent_logLinearModel`.
- `Papers.arxiv_2211_03765.isEmbeddedSubmanifold_logLinearModel_quadraticInteractionMatrix`,
  `Papers.arxiv_2211_03765.finrank_tangent_logLinearModel_quadraticInteractionMatrix`,
  `Papers.arxiv_2211_03765.codim_tangent_logLinearModel_quadraticInteractionMatrix`.

## Source correspondence

- `arXiv:2211.03765v1`, Section 2 (model dimension $\mathrm{rank}(A) - 1$ and codimension /
  degrees of freedom $\#\Omega - \mathrm{rank}(A)$ in $\Delta_{\#\Omega - 1}$):
  `isEmbeddedSubmanifold_logLinearModel`, `finrank_tangent_logLinearModel`,
  `isEmbeddedSubmanifold_probSimplexInterior`, `finrank_tangent_probSimplexInterior`,
  `tangent_logLinearModel_le_tangent_probSimplexInterior`, `codim_tangent_logLinearModel`.
- `arXiv:2211.03765v1`, Section 1.1 (degree-two interaction example geometry):
  `isEmbeddedSubmanifold_logLinearModel_quadraticInteractionMatrix`,
  `finrank_tangent_logLinearModel_quadraticInteractionMatrix`,
  `codim_tangent_logLinearModel_quadraticInteractionMatrix`.

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2211_03765

open Function Module Set Topology
open scoped ContDiff Manifold

/-! ### Smooth embedded submanifold structure, dimension, and degrees of freedom -/

section Submanifold

variable {κ Ω : Type*}

private noncomputable def logSumExp [Fintype Ω] (u : Ω → ℝ) : ℝ :=
  Real.log (∑ x : Ω, Real.exp (u x))

private lemma contDiff_logSumExp [Fintype Ω] [Nonempty Ω] :
    ContDiff ℝ ⊤ (logSumExp (Ω := Ω)) := by
  have hsum : ContDiff ℝ ⊤ (fun u : Ω → ℝ ↦ ∑ x : Ω, Real.exp (u x)) :=
    ContDiff.sum fun x _ ↦ Real.contDiff_exp.comp (contDiff_apply ℝ (fun _ : Ω ↦ ℝ) x)
  exact hsum.log fun u ↦
    (Finset.sum_pos (fun x _ ↦ Real.exp_pos (u x)) Finset.univ_nonempty).ne'

private lemma logSumExp_add_smul_one [Fintype Ω] [Nonempty Ω] (u : Ω → ℝ) (c : ℝ) :
    logSumExp (u + c • (1 : Ω → ℝ)) = logSumExp u + c := by
  have hpos : 0 < ∑ x : Ω, Real.exp (u x) :=
    Finset.sum_pos (fun x _ ↦ Real.exp_pos (u x)) Finset.univ_nonempty
  have hsum : (∑ x : Ω, Real.exp ((u + c • (1 : Ω → ℝ)) x)) =
      (∑ x : Ω, Real.exp (u x)) * Real.exp c := by
    simp only [Pi.add_apply, Pi.smul_apply, Pi.one_apply, smul_eq_mul, mul_one, Real.exp_add,
      Finset.sum_mul]
  rw [logSumExp, logSumExp, hsum, Real.log_mul hpos.ne' (Real.exp_pos c).ne', Real.log_exp]

private noncomputable def posOrthantLogChart (Ω : Type*) [Fintype Ω] :
    OpenPartialHomeomorph (Ω → ℝ) (Ω → ℝ) where
  toFun p x := Real.log (p x)
  invFun u x := Real.exp (u x)
  source := {p : Ω → ℝ | ∀ x, 0 < p x}
  target := Set.univ
  map_source' _ _ := Set.mem_univ _
  map_target' u _ x := Real.exp_pos (u x)
  left_inv' p hp := funext fun x ↦ Real.exp_log (hp x)
  right_inv' u _ := funext fun x ↦ Real.log_exp (u x)
  open_source := by
    have heq : {p : Ω → ℝ | ∀ x, 0 < p x} = ⋂ x : Ω, {p : Ω → ℝ | 0 < p x} := by ext p; simp
    rw [heq]
    exact isOpen_iInter_of_finite fun x ↦ isOpen_lt continuous_const (continuous_apply x)
  open_target := isOpen_univ
  continuousOn_toFun :=
    continuousOn_pi.mpr fun x ↦
      ((continuous_apply x).continuousOn).log fun p hp ↦ (hp x).ne'
  continuousOn_invFun :=
    (continuous_pi fun x ↦ Real.continuous_exp.comp (continuous_apply x)).continuousOn

private lemma contDiffOn_posOrthantLogChart (Ω : Type*) [Fintype Ω] :
    ContDiffOn ℝ ⊤ (posOrthantLogChart Ω) (posOrthantLogChart Ω).source :=
  contDiffOn_pi.mpr fun x ↦
    ((contDiff_apply ℝ (fun _ : Ω ↦ ℝ) x).contDiffOn).log fun _ hp ↦ (hp x).ne'

private lemma contDiff_posOrthantLogChart_symm (Ω : Type*) [Fintype Ω] :
    ContDiff ℝ ⊤ (posOrthantLogChart Ω).symm :=
  contDiff_pi.mpr fun x ↦ Real.contDiff_exp.comp (contDiff_apply ℝ (fun _ : Ω ↦ ℝ) x)

/-- **Smooth embedded submanifold theorem for discrete log-linear models.** Let `Ω` be a nonempty
finite state space and `A : Matrix κ Ω ℤ` an integer design matrix with
`(1 : Ω → ℝ) ∈ A.realRowSpan`. Then `logLinearModel A` is a `C^∞` embedded submanifold of `Ω → ℝ`
of dimension `A.rank - 1`. -/
theorem isEmbeddedSubmanifold_logLinearModel [Finite κ] [Fintype Ω] [Nonempty Ω]
    {A : Matrix κ Ω ℤ} (h1 : (1 : Ω → ℝ) ∈ A.realRowSpan) :
    Manifold.IsEmbeddedSubmanifold 𝓘(ℝ, Ω → ℝ) ⊤ (A.rank - 1) (logLinearModel A) := by
  let V : Submodule ℝ (Ω → ℝ) := A.realRowSpan
  let v₁ : V := ⟨(1 : Ω → ℝ), h1⟩
  have hv₁ : v₁ ≠ 0 := by
    obtain ⟨x₀⟩ := ‹Nonempty Ω›
    intro h0
    exact one_ne_zero (congr_fun (congr_arg Subtype.val h0) x₀)
  let L : Submodule ℝ V := Submodule.span ℝ {v₁}
  obtain ⟨F, hLF⟩ := Submodule.exists_isCompl L
  obtain ⟨W, hVW⟩ := Submodule.exists_isCompl V
  let eL : ℝ ≃ₗ[ℝ] L := LinearEquiv.toSpanNonzeroSingleton ℝ V v₁ hv₁
  let eVF : (F × ℝ) ≃ₗ[ℝ] V :=
    (LinearEquiv.refl ℝ F).prodCongr eL ≪≫ₗ F.prodEquivOfIsCompl L hLF.symm
  let Φlin : (F × (ℝ × W)) ≃ₗ[ℝ] (Ω → ℝ) :=
    (LinearEquiv.prodAssoc ℝ F ℝ W).symm ≪≫ₗ
      (eVF.prodCongr (LinearEquiv.refl ℝ W)) ≪≫ₗ
      V.prodEquivOfIsCompl W hVW
  have hΦ_apply (f : F) (c : ℝ) (w : W) :
      Φlin (f, (c, w)) = ((f : V) : Ω → ℝ) + c • (1 : Ω → ℝ) + (w : Ω → ℝ) := by
    rfl
  have hF_dim : Module.finrank ℝ F = A.rank - 1 := by
    have hV_dim : Module.finrank ℝ V = A.rank := A.finrank_realRowSpan
    have hprod := eVF.finrank_eq
    rw [Module.finrank_prod, Module.finrank_self, hV_dim] at hprod
    omega
  have hFG_dim : Module.finrank ℝ F + Module.finrank ℝ (ℝ × W) = Module.finrank ℝ (Ω → ℝ) := by
    rw [← Module.finrank_prod]
    exact Φlin.finrank_eq
  let decompCLE : (Ω → ℝ) ≃L[ℝ] (F × (ℝ × W)) := Φlin.toContinuousLinearEquiv.symm
  let baseAdd : (F × (ℝ × W)) → (Ω → ℝ) :=
    fun q ↦ ((q.1 : V) : Ω → ℝ) + (q.2.2 : Ω → ℝ)
  have hbase_cd : ContDiff ℝ ⊤ baseAdd := by
    have hf : ContDiff ℝ ⊤ (fun q : F × (ℝ × W) ↦ ((q.1 : V) : Ω → ℝ)) :=
      (V.subtypeL.comp F.subtypeL).contDiff.comp contDiff_fst
    have hw : ContDiff ℝ ⊤ (fun q : F × (ℝ × W) ↦ (q.2.2 : Ω → ℝ)) :=
      W.subtypeL.contDiff.comp (contDiff_snd.comp contDiff_snd)
    exact hf.add hw
  let shearFun : (F × (ℝ × W)) → (F × (ℝ × W)) :=
    fun q ↦ (q.1, (q.2.1 + logSumExp (baseAdd q), q.2.2))
  let shearInv : (F × (ℝ × W)) → (F × (ℝ × W)) :=
    fun q ↦ (q.1, (q.2.1 - logSumExp (baseAdd q), q.2.2))
  have hshear_cd : ContDiff ℝ ⊤ shearFun :=
    contDiff_fst.prodMk
      (((contDiff_fst.comp contDiff_snd).add (contDiff_logSumExp.comp hbase_cd)).prodMk
        (contDiff_snd.comp contDiff_snd))
  have hshearInv_cd : ContDiff ℝ ⊤ shearInv :=
    contDiff_fst.prodMk
      (((contDiff_fst.comp contDiff_snd).sub (contDiff_logSumExp.comp hbase_cd)).prodMk
        (contDiff_snd.comp contDiff_snd))
  let S : (F × (ℝ × W)) ≃ₜ (F × (ℝ × W)) :=
    { toFun := shearFun
      invFun := shearInv
      left_inv := fun q ↦ by simp [shearFun, shearInv, baseAdd]
      right_inv := fun q ↦ by simp [shearFun, shearInv, baseAdd]
      continuous_toFun := hshear_cd.continuous
      continuous_invFun := hshearInv_cd.continuous }
  let e : OpenPartialHomeomorph (Ω → ℝ) (F × (ℝ × W)) :=
    ((posOrthantLogChart Ω).transHomeomorph decompCLE.toHomeomorph).transHomeomorph S
  have he_src : e.source = {p : Ω → ℝ | ∀ x, 0 < p x} := rfl
  have he_cd : ContDiffOn ℝ ⊤ e e.source := by
    have hcomp : (⇑e : (Ω → ℝ) → F × (ℝ × W)) =
        shearFun ∘ decompCLE ∘ posOrthantLogChart Ω := rfl
    rw [hcomp]
    exact (hshear_cd.comp decompCLE.contDiff).comp_contDiffOn (contDiffOn_posOrthantLogChart Ω)
  have hesymm_cd : ContDiff ℝ ⊤ e.symm := by
    have hcomp : (⇑e.symm : F × (ℝ × W) → (Ω → ℝ)) =
        (posOrthantLogChart Ω).symm ∘ decompCLE.symm ∘ shearInv := rfl
    rw [hcomp]
    exact (contDiff_posOrthantLogChart_symm Ω).comp (decompCLE.symm.contDiff.comp hshearInv_cd)
  have hslice : TauCeti.IsSliceChart e (Set.univ ×ˢ ({0} : Set (ℝ × W))) (logLinearModel A) := by
    refine TauCeti.isSliceChart_iff.mpr fun p hp ↦ ?_
    rw [he_src] at hp
    let u : Ω → ℝ := fun x ↦ Real.log (p x)
    let q : F × (ℝ × W) := decompCLE u
    have hΦq : Φlin q = u := Φlin.apply_symm_apply u
    have hu_eq : u = ((q.1 : V) : Ω → ℝ) + q.2.1 • (1 : Ω → ℝ) + (q.2.2 : Ω → ℝ) := by
      simpa only [hΦ_apply] using hΦq.symm
    have hlse_u : logSumExp u = q.2.1 + logSumExp (baseAdd q) := by
      have rearrange : u = baseAdd q + q.2.1 • (1 : Ω → ℝ) := by
        rw [hu_eq]
        dsimp only [baseAdd]
        abel
      rw [rearrange, logSumExp_add_smul_one, add_comm]
    have hexp_u : (∑ x : Ω, Real.exp (u x)) = ∑ x : Ω, p x :=
      Finset.sum_congr rfl fun x _ ↦ Real.exp_log (hp x)
    have hsum_pos : 0 < ∑ x : Ω, p x :=
      Finset.sum_pos (fun x _ ↦ hp x) Finset.univ_nonempty
    have hlse_zero_iff : logSumExp u = 0 ↔ ∑ x : Ω, p x = 1 := by
      rw [logSumExp, hexp_u, Real.log_eq_zero]
      refine ⟨fun h ↦ ?_, fun h ↦ Or.inr (Or.inl h)⟩
      rcases h with h0 | h1 | hm1
      · linarith
      · exact h1
      · linarith
    have hu_mem_iff : u ∈ V ↔ q.2.2 = 0 := by
      have hv_part : ((q.1 : V) : Ω → ℝ) + q.2.1 • (1 : Ω → ℝ) ∈ V :=
        Submodule.add_mem V (q.1 : V).2 (Submodule.smul_mem V _ h1)
      rw [hu_eq, V.add_mem_iff_right hv_part]
      refine ⟨fun hwV ↦ ?_, fun hw0 ↦ by simp [hw0]⟩
      have hw_inf : (q.2.2 : Ω → ℝ) ∈ V ⊓ W := ⟨hwV, q.2.2.2⟩
      rw [hVW.inf_eq_bot, Submodule.mem_bot] at hw_inf
      exact Subtype.ext hw_inf
    change p ∈ logLinearModel A ↔ shearFun q ∈ Set.univ ×ˢ ({0} : Set (ℝ × W))
    simp only [mem_logLinearModel_iff, mem_probSimplexInterior_iff, Set.mem_prod, Set.mem_univ,
      Set.mem_singleton_iff, true_and, shearFun, Prod.mk_eq_zero]
    rw [← hlse_u, hlse_zero_iff, ← hu_mem_iff]
    exact ⟨fun ⟨⟨_, hs⟩, hm⟩ ↦ ⟨hs, hm⟩, fun ⟨hs, hm⟩ ↦ ⟨⟨hp, hs⟩, hm⟩⟩
  rw [Manifold.isEmbeddedSubmanifold_iff_of_finrank hF_dim hFG_dim]
  intro y hy
  exact ⟨e, (mem_probSimplexInterior_iff.mp (mem_logLinearModel_iff.mp hy).1).1, hslice,
    contMDiffOn_iff_contDiffOn.mpr he_cd,
    contMDiffOn_iff_contDiffOn.mpr hesymm_cd.contDiffOn⟩

/-- At every distribution `p ∈ logLinearModel A` (with `[Nonempty Ω]` and
`(1 : Ω → ℝ) ∈ A.realRowSpan`), the intrinsic tangent subspace has dimension `A.rank - 1`. -/
theorem finrank_tangent_logLinearModel [Finite κ] [Fintype Ω] [Nonempty Ω]
    {A : Matrix κ Ω ℤ} (h1 : (1 : Ω → ℝ) ∈ A.realRowSpan) {p : Ω → ℝ}
    (hp : p ∈ logLinearModel A) :
    Module.finrank ℝ (Manifold.submanifoldTangentSubspace 𝓘(ℝ, Ω → ℝ) (logLinearModel A) p) =
      A.rank - 1 :=
  (isEmbeddedSubmanifold_logLinearModel h1).finrank_submanifoldTangentSubspace (by simp) hp

/-- On any nonempty finite state space `Ω`, `probSimplexInterior Ω` is a `C^∞` embedded submanifold
of `Ω → ℝ` of dimension `Fintype.card Ω - 1`. -/
theorem isEmbeddedSubmanifold_probSimplexInterior [Fintype Ω] [Nonempty Ω] :
    Manifold.IsEmbeddedSubmanifold 𝓘(ℝ, Ω → ℝ) ⊤ (Fintype.card Ω - 1) (probSimplexInterior Ω) := by
  classical
  have h1 : (1 : Ω → ℝ) ∈ (1 : Matrix Ω Ω ℤ).realRowSpan :=
    Matrix.mem_realRowSpan_iff_exists_vecMul.mpr ⟨1, by simp⟩
  have hmodel : logLinearModel (1 : Matrix Ω Ω ℤ) = probSimplexInterior Ω := by
    ext p
    simp only [mem_logLinearModel_iff, and_iff_left_iff_imp]
    intro _
    exact Matrix.mem_realRowSpan_iff_exists_vecMul.mpr ⟨fun x ↦ Real.log (p x), by simp⟩
  have hsub := isEmbeddedSubmanifold_logLinearModel h1
  rwa [hmodel, Matrix.rank_one] at hsub

/-- At every distribution `p ∈ probSimplexInterior Ω` (`[Nonempty Ω]`), the intrinsic tangent
subspace of `probSimplexInterior Ω` has dimension `Fintype.card Ω - 1`. -/
theorem finrank_tangent_probSimplexInterior [Fintype Ω] [Nonempty Ω] {p : Ω → ℝ}
    (hp : p ∈ probSimplexInterior Ω) :
    Module.finrank ℝ
        (Manifold.submanifoldTangentSubspace 𝓘(ℝ, Ω → ℝ) (probSimplexInterior Ω) p) =
      Fintype.card Ω - 1 :=
  isEmbeddedSubmanifold_probSimplexInterior.finrank_submanifoldTangentSubspace (by simp) hp

/-- At any point `p`, the intrinsic tangent subspace of `logLinearModel A` is contained in the
intrinsic tangent subspace of `probSimplexInterior Ω`. -/
theorem tangent_logLinearModel_le_tangent_probSimplexInterior [Fintype Ω] (A : Matrix κ Ω ℤ)
    (p : Ω → ℝ) :
    Manifold.submanifoldTangentSubspace 𝓘(ℝ, Ω → ℝ) (logLinearModel A) p ≤
      Manifold.submanifoldTangentSubspace 𝓘(ℝ, Ω → ℝ) (probSimplexInterior Ω) p :=
  Manifold.submanifoldTangentSubspace_mono (logLinearModel_subset_probSimplexInterior A) p

/-- **Codimension / degrees-of-freedom formula for discrete log-linear models.** For `[Nonempty Ω]`,
`(1 : Ω → ℝ) ∈ A.realRowSpan`, and any `p ∈ logLinearModel A`, the codimension of the model tangent
space inside the ambient simplex tangent space equals `Fintype.card Ω - A.rank`. -/
theorem codim_tangent_logLinearModel [Finite κ] [Fintype Ω] [Nonempty Ω]
    {A : Matrix κ Ω ℤ} (h1 : (1 : Ω → ℝ) ∈ A.realRowSpan) {p : Ω → ℝ}
    (hp : p ∈ logLinearModel A) :
    Module.finrank ℝ
        (Manifold.submanifoldTangentSubspace 𝓘(ℝ, Ω → ℝ) (probSimplexInterior Ω) p) -
      Module.finrank ℝ
        (Manifold.submanifoldTangentSubspace 𝓘(ℝ, Ω → ℝ) (logLinearModel A) p) =
      Fintype.card Ω - A.rank := by
  obtain ⟨h1_le, hle_card⟩ := Matrix.rank_bounds_of_one_mem_realRowSpan h1
  rw [finrank_tangent_probSimplexInterior (logLinearModel_subset_probSimplexInterior A hp),
    finrank_tangent_logLinearModel h1 hp]
  omega

end Submanifold

/-! ### Degree-two interaction example geometry -/

section QuadraticInteractionGeometry

/-- The log-linear model associated to `quadraticInteractionMatrix` is a `1`-dimensional smooth
embedded submanifold of `Fin 3 → ℝ`. -/
theorem isEmbeddedSubmanifold_logLinearModel_quadraticInteractionMatrix :
    Manifold.IsEmbeddedSubmanifold 𝓘(ℝ, Fin 3 → ℝ) ⊤ 1
      (logLinearModel quadraticInteractionMatrix) := by
  have h := isEmbeddedSubmanifold_logLinearModel one_mem_realRowSpan_quadraticInteractionMatrix
  rwa [rank_quadraticInteractionMatrix] at h

/-- Every distribution in `logLinearModel quadraticInteractionMatrix` has `1`-dimensional intrinsic
tangent subspace. -/
theorem finrank_tangent_logLinearModel_quadraticInteractionMatrix {p : Fin 3 → ℝ}
    (hp : p ∈ logLinearModel quadraticInteractionMatrix) :
    Module.finrank ℝ
        (Manifold.submanifoldTangentSubspace 𝓘(ℝ, Fin 3 → ℝ)
          (logLinearModel quadraticInteractionMatrix) p) = 1 := by
  simpa [rank_quadraticInteractionMatrix] using
    finrank_tangent_logLinearModel one_mem_realRowSpan_quadraticInteractionMatrix hp

/-- Every distribution in `logLinearModel quadraticInteractionMatrix` has `1` degree of freedom
(codimension `1` inside `probSimplexInterior (Fin 3)`). -/
theorem codim_tangent_logLinearModel_quadraticInteractionMatrix {p : Fin 3 → ℝ}
    (hp : p ∈ logLinearModel quadraticInteractionMatrix) :
    Module.finrank ℝ
        (Manifold.submanifoldTangentSubspace 𝓘(ℝ, Fin 3 → ℝ) (probSimplexInterior (Fin 3)) p) -
      Module.finrank ℝ
        (Manifold.submanifoldTangentSubspace 𝓘(ℝ, Fin 3 → ℝ)
          (logLinearModel quadraticInteractionMatrix) p) = 1 := by
  simpa [rank_quadraticInteractionMatrix] using
    codim_tangent_logLinearModel one_mem_realRowSpan_quadraticInteractionMatrix hp

end QuadraticInteractionGeometry

end Papers.arxiv_2211_03765
