module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: M. H. B. M. Shariff, "On the Smallest
   Number of Functions Representing Isotropic Functions of Scalars, Vectors and Tensors",
   arXiv:2207.09617 (v1), https://arxiv.org/abs/2207.09617. Original paper copyright (c) 2022
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2207_09617.Defs
public import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.InnerProductSpace.NormPow
import PaperLib.Analysis.Matrix.SimpleEigenvaluePerturbationExt

/-!
# Potential Vectors and Tensors, Transverse Isotropy, and Counterexamples

Formalization of Sections 5–6 and Appendix B of Shariff (`arXiv:2207.09617v1`):
- Section 5.1 & Appendix B: spectral representation of the gradient
  $\partial W / \partial \mathbf{a}$ of a scalar-valued isotropic function with respect to a
  nonzero vector $\mathbf{a}$.
- Section 5.2: spectral representation of the symmetric tensor gradient
  $\partial W / \partial \mathbf{V}$ derived by differentiating $W(\mathbf{V}) = \hat{W}(\lambda_i,
  \mathbf{v}_i)$ along spectral perturbation curves of a symmetric tensor $\mathbf{V}$ with
  simple eigenvalues.
- Section 5.3: singular value spectral representation of the tensor gradient
  $\partial W / \partial \mathbf{F}$ derived by differentiating $W(\mathbf{F}) = \hat{W}(\lambda_i,
  \mathbf{v}_i, \mathbf{u}_i)$ along SVD perturbation curves of a tensor $\mathbf{F}$ with
  distinct singular values.
- Section 6: chain-rule derivation of the second Piola–Kirchhoff stress tensor
  $\mathbf{S} = \partial W / \partial \mathbf{E} = 2\,\partial W / \partial \mathbf{C}$ for
  transversely isotropic hyperelasticity (with the corrected factor of $2$ on the $I_5$ term),
  spectral expansion of all six generators $\{\mathbf{I}, \mathbf{L}, \mathbf{C}, \mathbf{C}^2,
  \mathbf{C}\mathbf{L} + \mathbf{L}\mathbf{C}, \mathbf{C}^2\mathbf{L} + \mathbf{L}\mathbf{C}^2\}$,
  and explicit counterexamples refuting the claim at the end of Section 6 that every
  non-potential isotropic vector or symmetric tensor can be represented as a gradient potential.

## Main declarations

- `vector_potential_spectral_formula`: Section 5.1 & Appendix B spectral formula for
  $\partial W / \partial \mathbf{a}$.
- `isotropic_gradient_isIsotropicVector`: $O(3)$-equivariance of the partial gradient
  $\partial W / \partial \mathbf{a}_1$ of an $O(3)$-invariant differentiable scalar function
  $W(\mathbf{H}_t, \mathbf{A}_r, \mathbf{a}_s)$.
- `symTensor_potential_spectral_formula`: Section 5.2 spectral derivative formula for
  $\partial W / \partial \mathbf{V}$ (with perturbation curves derived via IFT from simple
  eigenvalues).
- `nonsymTensor_potential_spectral_formula`: Section 5.3 SVD derivative formula for
  $\partial W / \partial \mathbf{F}$ (with SVD perturbation curves derived via IFT from distinct
  squared singular values).
- `hyperelasticSecondPiolaKirchhoff_hasFDerivAt`: Section 6 chain-rule derivation of
  $\mathbf{S} = 2\,\partial W / \partial \mathbf{C}$ for $W(\mathbf{C}, \mathbf{L}) =
  \hat{W}(I_1, \dots, I_5)$.
- `transverse_isotropic_generators_in_spectral_basis`: expansion of all six tensors
  $\{\mathbf{I}, \mathbf{C}, \mathbf{C}^2, \mathbf{L}, \mathbf{C}\mathbf{L} + \mathbf{L}\mathbf{C},
  \mathbf{C}^2\mathbf{L} + \mathbf{L}\mathbf{C}^2\}$ in the symmetric spectral basis.
- `erratum_nonpotential_vector_counterexample`: smooth $O(3)$-isotropic vector field
  $g(\mathbf{a}_1, \mathbf{a}_2) = \|\mathbf{a}_1\|^2 \mathbf{a}_2$ with no $C^2$ potential.
- `erratum_nonpotential_tensor_counterexample`: smooth $O(3)$-isotropic symmetric tensor
  $\mathbf{C}^2\mathbf{L} + \mathbf{L}\mathbf{C}^2$ outside the span of hyperelastic stresses
  and unrealized as $2\,\partial W / \partial \mathbf{C}$ for any differentiable
  $\hat{W}(I_1, \dots, I_5)$.

## Source correspondence

- `main.tex`, Section 5 (lines 544–578), Appendix B (lines 647–670), Section 6 (lines 579–608).

## Formalization Notes

- `erratum_nonpotential_vector_counterexample` and `erratum_nonpotential_tensor_counterexample`
  disprove the statement at `main.tex:606-607`; see `README.md#formalization-notes`.
-/

public section

namespace Papers.arxiv_2207_09617

open scoped Matrix RealInnerProductSpace

/-! ### 1. Section 5.1 & Appendix B: Vector Potential Spectral Formula -/

private lemma hasFDerivAt_norm_sq_vec3 (a : Vec3) :
    HasFDerivAt (fun x : Vec3 ↦ ‖x‖ ^ 2) ((2 : ℝ) • innerSL ℝ a) a := by
  have h1 := hasFDerivAt_norm_rpow a (by norm_num : (1 : ℝ) < 2)
  have hfn : (fun x : Vec3 ↦ ‖x‖ ^ (2 : ℝ)) = (fun x : Vec3 ↦ ‖x‖ ^ 2) := by
    ext x
    exact Real.rpow_two ‖x‖
  rw [hfn] at h1
  convert h1 using 1
  ext h
  simp [smul_eq_mul]

private lemma hasFDerivAt_norm_vec3 {a : Vec3} (ha : a ≠ 0) :
    HasFDerivAt (fun x : Vec3 ↦ ‖x‖) (‖a‖⁻¹ • innerSL ℝ a) a := by
  have hnorm_pos : 0 < ‖a‖ := norm_pos_iff.2 ha
  have hsq_pos : 0 < ‖a‖ ^ 2 := sq_pos_of_pos hnorm_pos
  have hsq := hasFDerivAt_norm_sq_vec3 a
  have hsqrt : HasDerivAt Real.sqrt (1 / (2 * Real.sqrt (‖a‖ ^ 2))) (‖a‖ ^ 2) :=
    Real.hasDerivAt_sqrt hsq_pos.ne'
  have hcomp : HasFDerivAt (fun x : Vec3 ↦ Real.sqrt (‖x‖ ^ 2))
      ((1 / (2 * Real.sqrt (‖a‖ ^ 2))) • ((2 : ℝ) • innerSL ℝ a)) a :=
    hsqrt.comp_hasFDerivAt a hsq
  have heq : (fun x : Vec3 ↦ Real.sqrt (‖x‖ ^ 2)) = (fun x : Vec3 ↦ ‖x‖) := by
    ext x
    exact Real.sqrt_sq (norm_nonneg x)
  rw [heq] at hcomp
  convert hcomp using 1
  ext h
  rw [Real.sqrt_sq (norm_nonneg a)]
  simp only [smul_apply, innerSL_apply_apply, smul_eq_mul]
  field_simp [hnorm_pos.ne']

private lemma hasFDerivAt_unitVec {a : Vec3} (ha : a ≠ 0) :
    HasFDerivAt (fun x : Vec3 ↦ ‖x‖⁻¹ • x)
      (‖a‖⁻¹ • (ContinuousLinearMap.id ℝ Vec3 -
        (innerSL ℝ (‖a‖⁻¹ • a)).smulRight (‖a‖⁻¹ • a))) a := by
  have hnorm_pos : 0 < ‖a‖ := norm_pos_iff.2 ha
  have hn : HasFDerivAt (fun x : Vec3 ↦ ‖x‖) (‖a‖⁻¹ • innerSL ℝ a) a := hasFDerivAt_norm_vec3 ha
  have hinv : HasFDerivAt (fun x : Vec3 ↦ ‖x‖⁻¹)
      (-(‖a‖ ^ 2)⁻¹ • (‖a‖⁻¹ • innerSL ℝ a)) a :=
    (hasDerivAt_inv hnorm_pos.ne').comp_hasFDerivAt a hn
  have hsmul := hinv.smul (hasFDerivAt_id a)
  convert hsmul using 1
  · rfl
  · apply ContinuousLinearMap.ext
    intro h
    simp only [map_smul, smul_apply, sub_apply, ContinuousLinearMap.id_apply,
      ContinuousLinearMap.smulRight_apply, innerSL_apply_apply, smul_eq_mul, neg_smul,
      id_eq, add_apply, neg_apply]
    rw [← sub_eq_add_neg]
    module

/-- **Section 5.1 & Appendix B** (`main.tex:552-560, 650-670`):
for a nonzero vector $\mathbf{a} \in \mathbb{E}^3$ with $\lambda = \|\mathbf{a}\| > 0$ and
orthonormal basis $\{v_0, v_1, v_2\}$ having $v_0 = \lambda^{-1}\mathbf{a}$, if
$W(\mathbf{x}) = W_s(\|\mathbf{x}\|, \|\mathbf{x}\|^{-1}\mathbf{x})$ near $\mathbf{a}$ for a
differentiable function $W_s : \mathbb{R} \times \mathbb{E}^3 \to \mathbb{R}$ with radial
derivative $d_\lambda$ and angular gradient $g_v$, then the gradient $g_a$ of $W$ at $\mathbf{a}$
satisfies
$$g_a = d_\lambda v_0 + \lambda^{-1}(g_v - \langle g_v, v_0 \rangle v_0)
     = d_\lambda v_0 + (\lambda^{-1}\langle g_v, v_1 \rangle) v_1 +
       (\lambda^{-1}\langle g_v, v_2 \rangle) v_2.$$ -/
theorem vector_potential_spectral_formula
    {W : Vec3 → ℝ} {Ws : ℝ × Vec3 → ℝ}
    {a g_a g_v : Vec3} {d_lam : ℝ}
    (ha : a ≠ 0)
    (v : OrthonormalBasis (Fin 3) ℝ Vec3)
    (hv0 : v 0 = ‖a‖⁻¹ • a)
    (hW_eq : ∀ᶠ x in nhds a, W x = Ws (‖x‖, ‖x‖⁻¹ • x))
    (hW : HasFDerivAt W (innerSL ℝ g_a) a)
    (hWs : HasFDerivAt Ws
      ((d_lam • ContinuousLinearMap.fst ℝ ℝ Vec3) +
        (innerSL ℝ g_v).comp (ContinuousLinearMap.snd ℝ ℝ Vec3))
      (‖a‖, ‖a‖⁻¹ • a)) :
    g_a = d_lam • v 0 + ‖a‖⁻¹ • (g_v - ⟪g_v, v 0⟫ • v 0) ∧
    g_a = d_lam • v 0 + (‖a‖⁻¹ * ⟪g_v, v 1⟫) • v 1 + (‖a‖⁻¹ * ⟪g_v, v 2⟫) • v 2 := by
  have hnorm : HasFDerivAt (fun x : Vec3 ↦ ‖x‖) (‖a‖⁻¹ • innerSL ℝ a) a := hasFDerivAt_norm_vec3 ha
  have hunit := hasFDerivAt_unitVec ha
  have hpair := hnorm.prodMk hunit
  have hcomp := hWs.comp a hpair
  have hW_eq' : (fun x : Vec3 ↦ Ws (‖x‖, ‖x‖⁻¹ • x)) =ᶠ[nhds a] W :=
    hW_eq.mono fun _ hx ↦ hx.symm
  have hW' : HasFDerivAt (fun x : Vec3 ↦ Ws (‖x‖, ‖x‖⁻¹ • x)) (innerSL ℝ g_a) a :=
    hW.congr_of_eventuallyEq hW_eq'
  have hderiv_eq := hW'.unique hcomp
  have hg_eq : g_a = d_lam • v 0 + ‖a‖⁻¹ • (g_v - ⟪g_v, v 0⟫ • v 0) := by
    apply ext_inner_right ℝ
    intro h
    have happ := congr_arg (fun L : Vec3 →L[ℝ] ℝ ↦ L h) hderiv_eq
    simp only [innerSL_apply_apply, ContinuousLinearMap.comp_apply,
      add_apply, smul_apply, sub_apply, ContinuousLinearMap.coe_id', id_eq,
      ContinuousLinearMap.smulRight_apply, ContinuousLinearMap.coe_fst',
      ContinuousLinearMap.coe_snd', ContinuousLinearMap.prod_apply, smul_eq_mul] at happ
    rw [happ, hv0]
    simp only [inner_add_left, inner_smul_left, inner_sub_left,
      inner_smul_right, inner_sub_right, RCLike.conj_to_real]
    ring
  refine ⟨hg_eq, ?_⟩
  have hdecomp : g_v = ⟪g_v, v 0⟫ • v 0 + ⟪g_v, v 1⟫ • v 1 + ⟪g_v, v 2⟫ • v 2 := by
    have hsum := vec_eq_sum_vecComp v g_v
    rw [Fin.sum_univ_three] at hsum
    simpa only [vecComp_def, add_assoc] using hsum
  have hsub_eq : g_v - ⟪g_v, v 0⟫ • v 0 = ⟪g_v, v 1⟫ • v 1 + ⟪g_v, v 2⟫ • v 2 := by
    calc
      g_v - ⟪g_v, v 0⟫ • v 0
        = (⟪g_v, v 0⟫ • v 0 + ⟪g_v, v 1⟫ • v 1 + ⟪g_v, v 2⟫ • v 2) - ⟪g_v, v 0⟫ • v 0 := by
          rw [← hdecomp]
      _ = ⟪g_v, v 1⟫ • v 1 + ⟪g_v, v 2⟫ • v 2 := by abel
  calc
    g_a = d_lam • v 0 + ‖a‖⁻¹ • (g_v - ⟪g_v, v 0⟫ • v 0) := hg_eq
    _ = d_lam • v 0 + ‖a‖⁻¹ • (⟪g_v, v 1⟫ • v 1 + ⟪g_v, v 2⟫ • v 2) := by rw [hsub_eq]
    _ = d_lam • v 0 + (‖a‖⁻¹ * ⟪g_v, v 1⟫) • v 1 + (‖a‖⁻¹ * ⟪g_v, v 2⟫) • v 2 := by
        rw [smul_add, smul_smul, smul_smul, add_assoc]

private lemma isotropic_gradient_isIsotropicVector_aux {M N P : ℕ}
    {D : (Fin N → Tensor3) → Prop}
    (hD : ∀ Q A, D A → D (fun r ↦ orthActTensor Q (A r)))
    {W : (Fin M → Tensor3) → (Fin N → Tensor3) → (Fin (P + 1) → Vec3) → ℝ}
    {gradW : (Fin M → Tensor3) → (Fin N → Tensor3) → (Fin (P + 1) → Vec3) → Vec3}
    (hiso : ∀ (Q : Orth3) (H : Fin M → Tensor3) (A : Fin N → Tensor3) (a : Fin (P + 1) → Vec3),
      D A → W (fun t ↦ orthActTensor Q (H t)) (fun r ↦ orthActTensor Q (A r))
        (fun s ↦ orthActVec Q (a s)) = W H A a)
    (hW : ∀ (H : Fin M → Tensor3) (A : Fin N → Tensor3) (a : Fin (P + 1) → Vec3),
      D A → HasFDerivAt (fun x : Vec3 ↦ W H A (Function.update a 0 x))
        (innerSL ℝ (gradW H A a)) (a 0)) :
    ∀ (Q : Orth3) (H : Fin M → Tensor3) (A : Fin N → Tensor3) (a : Fin (P + 1) → Vec3),
      D A → gradW (fun t ↦ orthActTensor Q (H t)) (fun r ↦ orthActTensor Q (A r))
        (fun s ↦ orthActVec Q (a s)) = orthActVec Q (gradW H A a) := by
  intro Q H A a hA
  let QH : Fin M → Tensor3 := fun t ↦ orthActTensor Q (H t)
  let QA : Fin N → Tensor3 := fun r ↦ orthActTensor Q (A r)
  let Qa : Fin (P + 1) → Vec3 := fun s ↦ orthActVec Q (a s)
  have hQA : D QA := hD Q A hA
  let L : Vec3 →L[ℝ] Vec3 := (orthActLIE Q).toContinuousLinearEquiv.toContinuousLinearMap
  have hL_apply : ∀ x : Vec3, L x = orthActVec Q x := fun x ↦ orthActLIE_apply Q x
  have hW_atL : HasFDerivAt (fun x : Vec3 ↦ W QH QA (Function.update Qa 0 x))
      (innerSL ℝ (gradW QH QA Qa)) (L (a 0)) := by
    simpa only [hL_apply] using hW QH QA Qa hQA
  have hcomp : HasFDerivAt
      ((fun x : Vec3 ↦ W QH QA (Function.update Qa 0 x)) ∘ L)
      ((innerSL ℝ (gradW QH QA Qa)).comp L) (a 0) :=
    hW_atL.comp (a 0) L.hasFDerivAt
  have hfun : ((fun x : Vec3 ↦ W QH QA (Function.update Qa 0 x)) ∘ L) =
      (fun x : Vec3 ↦ W H A (Function.update a 0 x)) := by
    ext x
    have hupd : Function.update Qa 0 (L x) =
        fun s ↦ orthActVec Q (Function.update a 0 x s) := by
      ext s i
      by_cases hs : s = 0
      · subst hs; simp [hL_apply]
      · simp [Qa, hs]
    change W QH QA (Function.update Qa 0 (L x)) = W H A (Function.update a 0 x)
    rw [hupd]
    exact hiso Q H A (Function.update a 0 x) hA
  rw [hfun] at hcomp
  have huniq := (hW H A a hA).unique hcomp
  apply ext_inner_right ℝ
  intro y
  let h : Vec3 := (orthActLIE Q).symm y
  have hy : orthActVec Q h = y := by
    simpa only [orthActLIE_apply] using (orthActLIE Q).apply_symm_apply y
  have happ := congr_arg (fun F : Vec3 →L[ℝ] ℝ ↦ F h) huniq
  simp only [innerSL_apply_apply, ContinuousLinearMap.comp_apply] at happ
  rw [hL_apply h, hy] at happ
  rw [← hy, inner_orthActVec Q (gradW H A a) h, hy]
  exact happ.symm

/-- **Section 5.1** (`main.tex:552-560`): if a scalar function
$W(\mathbf{H}_t, \mathbf{A}_r, \mathbf{a}_s)$ is $O(3)$-invariant on symmetric $\mathbf{A}_r$
and has partial gradient $\mathbf{g} = \partial W / \partial \mathbf{a}_1$ with respect to its
first vector argument $\mathbf{a}_1$, then $\mathbf{g}$ is $O(3)$-equivariant on symmetric
$\mathbf{A}_r$. -/
theorem isotropic_gradient_isIsotropicVector_sym {M N P : ℕ}
    {W : (Fin M → Tensor3) → (Fin N → Tensor3) → (Fin (P + 1) → Vec3) → ℝ}
    {gradW : (Fin M → Tensor3) → (Fin N → Tensor3) → (Fin (P + 1) → Vec3) → Vec3}
    (hiso : ∀ (Q : Orth3) (H : Fin M → Tensor3) (A : Fin N → Tensor3) (a : Fin (P + 1) → Vec3),
      (∀ r : Fin N, IsSymTensor (A r)) →
      W (fun t ↦ orthActTensor Q (H t)) (fun r ↦ orthActTensor Q (A r))
        (fun s ↦ orthActVec Q (a s)) = W H A a)
    (hW : ∀ (H : Fin M → Tensor3) (A : Fin N → Tensor3) (a : Fin (P + 1) → Vec3),
      (∀ r : Fin N, IsSymTensor (A r)) →
      HasFDerivAt (fun x : Vec3 ↦ W H A (Function.update a 0 x))
        (innerSL ℝ (gradW H A a)) (a 0)) :
    ∀ (Q : Orth3) (H : Fin M → Tensor3) (A : Fin N → Tensor3) (a : Fin (P + 1) → Vec3),
      (∀ r : Fin N, IsSymTensor (A r)) →
      gradW (fun t ↦ orthActTensor Q (H t)) (fun r ↦ orthActTensor Q (A r))
        (fun s ↦ orthActVec Q (a s)) = orthActVec Q (gradW H A a) :=
  isotropic_gradient_isIsotropicVector_aux (fun Q _ hA r ↦ (hA r).conj_orth Q) hiso hW

/-- **Section 5.1** (`main.tex:552-560`): if a scalar function
$W(\mathbf{H}_t, \mathbf{A}_r, \mathbf{a}_s)$ is $O(3)$-isotropic (`IsIsotropicScalar W`) and
has partial gradient $\mathbf{g} = \partial W / \partial \mathbf{a}_1$ with respect to its first
vector argument $\mathbf{a}_1$, then $\mathbf{g}$ is a vector-valued isotropic function
(`IsIsotropicVector gradW`). -/
theorem isotropic_gradient_isIsotropicVector {M N P : ℕ}
    {W : (Fin M → Tensor3) → (Fin N → Tensor3) → (Fin (P + 1) → Vec3) → ℝ}
    {gradW : (Fin M → Tensor3) → (Fin N → Tensor3) → (Fin (P + 1) → Vec3) → Vec3}
    (hiso : IsIsotropicScalar W)
    (hW : ∀ (H : Fin M → Tensor3) (A : Fin N → Tensor3) (a : Fin (P + 1) → Vec3),
      HasFDerivAt (fun x : Vec3 ↦ W H A (Function.update a 0 x))
        (innerSL ℝ (gradW H A a)) (a 0)) :
    IsIsotropicVector gradW := fun Q H A a ↦
  isotropic_gradient_isIsotropicVector_aux (D := fun _ ↦ True) (fun _ _ _ ↦ trivial)
    (fun Q' H' A' a' _ ↦ hiso Q' H' A' a') (fun H' A' a' _ ↦ hW H' A' a') Q H A a trivial

/-! ### 2. Section 5.2: Symmetric Tensor Potential Spectral Formula -/

/-- The continuous linear functional $\mathbf{H} \mapsto \mathbf{G} : \mathbf{H}$ on
$\mathrm{Lin}$. -/
@[expose] noncomputable def tensorInnerCLM (G : Tensor3) : (Fin 3 → Fin 3 → ℝ) →L[ℝ] ℝ :=
  LinearMap.toContinuousLinearMap
    { toFun := fun H : Fin 3 → Fin 3 → ℝ ↦ tensorInner G H
      map_add' := fun A B ↦ tensorInner_add_right G A B
      map_smul' := fun c A ↦ by
        let B : Tensor3 := A
        exact (tensorInner_smul_right c G B).trans (by rfl) }

@[simp]
theorem tensorInnerCLM_apply (G H : Tensor3) : tensorInnerCLM G H = tensorInner G H := rfl

private lemma tensorInner_dyad_dyad (x y w z : Vec3) :
    tensorInner (dyad x y) (dyad w z) = ⟪w, x⟫ * ⟪z, y⟫ := by
  simp only [tensorInner_apply, dyad_apply, PiLp.inner_apply, RCLike.inner_apply, conj_trivial]
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  ring

private lemma orthonormal_deriv_orth
    {v_t : ℝ → Fin 3 → Vec3} {v v' : Fin 3 → Vec3}
    (hv0 : ∀ i, v_t 0 i = v i)
    (hdv : ∀ i, HasDerivAt (fun t ↦ v_t t i) (v' i) 0)
    (horth : ∀ᶠ t in nhds (0 : ℝ), Orthonormal ℝ (v_t t)) :
    (∀ i : Fin 3, ⟪v' i, v i⟫ = 0) ∧
    (∀ i j : Fin 3, i ≠ j → ⟪v' i, v j⟫ + ⟪v i, v' j⟫ = 0) := by
  refine ⟨fun i ↦ ?_, fun i j hij ↦ ?_⟩
  · have hnorm1 : (fun t ↦ ⟪v_t t i, v_t t i⟫) =ᶠ[nhds (0 : ℝ)] fun _ ↦ (1 : ℝ) :=
      horth.mono fun t ht ↦ by
        dsimp only
        rw [real_inner_self_eq_norm_sq, ht.1 i, one_pow]
    have hd1 : HasDerivAt (fun t ↦ ⟪v_t t i, v_t t i⟫) (⟪v_t 0 i, v' i⟫ + ⟪v' i, v_t 0 i⟫) 0 :=
      (hdv i).inner ℝ (hdv i)
    have hd2 : HasDerivAt (fun _ : ℝ ↦ (1 : ℝ)) 0 0 := hasDerivAt_const (0 : ℝ) (1 : ℝ)
    have heq := (hd1.congr_of_eventuallyEq hnorm1.symm).unique hd2
    rw [hv0 i, real_inner_comm (v i) (v' i)] at heq
    have h0 : ⟪v i, v' i⟫ = 0 := add_self_eq_zero.1 heq
    rwa [real_inner_comm] at h0
  · have horth0 : (fun t ↦ ⟪v_t t i, v_t t j⟫) =ᶠ[nhds (0 : ℝ)] fun _ ↦ (0 : ℝ) :=
      horth.mono fun t ht ↦ ht.2 hij
    have hd1 : HasDerivAt (fun t ↦ ⟪v_t t i, v_t t j⟫) (⟪v_t 0 i, v' j⟫ + ⟪v' i, v_t 0 j⟫) 0 :=
      (hdv i).inner ℝ (hdv j)
    have hd2 : HasDerivAt (fun _ : ℝ ↦ (0 : ℝ)) 0 0 := hasDerivAt_const (0 : ℝ) (0 : ℝ)
    have heq := (hd1.congr_of_eventuallyEq horth0.symm).unique hd2
    rw [hv0 i, hv0 j] at heq
    linarith

private lemma spectral_curve_deriv_eq
    {lam_t : ℝ → Fin 3 → ℝ} {v_t u_t : ℝ → Fin 3 → Vec3}
    {lam lam' : Fin 3 → ℝ} {v v' u u' : Fin 3 → Vec3}
    {F E : Tensor3}
    (hlam0 : ∀ i, lam_t 0 i = lam i)
    (hv0 : ∀ i, v_t 0 i = v i)
    (hu0 : ∀ i, u_t 0 i = u i)
    (hdlam : ∀ i, HasDerivAt (fun t ↦ lam_t t i) (lam' i) 0)
    (hdv : ∀ i, HasDerivAt (fun t ↦ v_t t i) (v' i) 0)
    (hdu : ∀ i, HasDerivAt (fun t ↦ u_t t i) (u' i) 0)
    (hcurve : ∀ᶠ t in nhds (0 : ℝ),
      ∑ i : Fin 3, lam_t t i • dyad (v_t t i) (u_t t i) = F + t • E) :
    E = ∑ i : Fin 3, lam' i • dyad (v i) (u i) +
        ∑ i : Fin 3, lam i • (dyad (v' i) (u i) + dyad (v i) (u' i)) := by
  ext a b
  have hcomp : ∀ {f_t : ℝ → Fin 3 → Vec3} {f' : Fin 3 → Vec3},
      (∀ i, HasDerivAt (fun t ↦ f_t t i) (f' i) 0) →
      ∀ i (c : Fin 3), HasDerivAt (fun t ↦ (f_t t i).ofLp c) ((f' i).ofLp c) 0 := by
    intro f_t f' hdf i c
    let evalC : Vec3 →L[ℝ] ℝ :=
      { toFun := fun x ↦ x.ofLp c, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
    exact evalC.hasFDerivAt.comp_hasDerivAt 0 (hdf i)
  have hterm : ∀ i : Fin 3,
      HasDerivAt
        (fun t ↦ lam_t t i * ((v_t t i).ofLp a * (u_t t i).ofLp b))
        (lam' i * ((v i).ofLp a * (u i).ofLp b) +
          lam i * ((v' i).ofLp a * (u i).ofLp b + (v i).ofLp a * (u' i).ofLp b)) 0 := by
    intro i
    have hprod := (hcomp hdv i a).mul (hcomp hdu i b)
    have hfull := (hdlam i).mul hprod
    convert hfull using 1
    simp [hlam0, hv0, hu0]
  have hsum_d :
      HasDerivAt
        (fun t ↦ ∑ i : Fin 3, lam_t t i * ((v_t t i).ofLp a * (u_t t i).ofLp b))
        (∑ i : Fin 3, (lam' i * ((v i).ofLp a * (u i).ofLp b) +
          lam i * ((v' i).ofLp a * (u i).ofLp b + (v i).ofLp a * (u' i).ofLp b))) 0 :=
    HasDerivAt.sum (u := Finset.univ) fun i _ ↦ hterm i
  have hrhs_d : HasDerivAt (fun t : ℝ ↦ F a b + t * E a b) (E a b) 0 := by
    have ha := (hasDerivAt_const (0 : ℝ) (F a b)).add ((hasDerivAt_id (0 : ℝ)).mul_const (E a b))
    convert ha using 1
    · ext t; simp
    · simp
  have hev :
      (fun t ↦ ∑ i : Fin 3, lam_t t i * ((v_t t i).ofLp a * (u_t t i).ofLp b))
        =ᶠ[nhds (0 : ℝ)] (fun t : ℝ ↦ F a b + t * E a b) :=
    hcurve.mono fun t ht ↦ by
      have hab := congr_fun (congr_fun ht a) b
      simpa only [Matrix.sum_apply, Matrix.smul_apply, dyad_apply, smul_eq_mul,
        Matrix.add_apply] using hab
  have heq := (hsum_d.congr_of_eventuallyEq hev.symm).unique hrhs_d
  rw [Finset.sum_add_distrib] at heq
  symm
  simpa only [Matrix.add_apply, Matrix.sum_apply, Matrix.smul_apply, dyad_apply,
    smul_eq_mul] using heq

private lemma sum_dyad_eq_one_of_orthonormal {e : Fin 3 → Vec3} (he : Orthonormal ℝ e) :
    ∑ i : Fin 3, dyad (e i) (e i) = 1 := by
  let U : Tensor3 := Matrix.of fun a i ↦ (e i).ofLp a
  have hUtU : Uᵀ * U = 1 := by
    ext i j
    simp only [U, Matrix.mul_apply, Matrix.transpose_apply, Matrix.of_apply, Matrix.one_apply]
    have hij : ∑ a : Fin 3, (e i).ofLp a * (e j).ofLp a = ⟪e i, e j⟫ := by
      simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial]
      refine Finset.sum_congr rfl fun a _ ↦ mul_comm _ _
    rw [hij, (orthonormal_iff_ite.1 he) i j]
  have hUUt : U * Uᵀ = 1 :=
    (Matrix.mem_orthogonalGroup_iff (n := Fin 3) (R := ℝ)).1
      ((Matrix.mem_orthogonalGroup_iff' (n := Fin 3) (R := ℝ)).2 hUtU)
  ext a b
  have hab := congr_fun (congr_fun hUUt a) b
  simpa only [U, Matrix.mul_apply, Matrix.transpose_apply, Matrix.of_apply, Matrix.sum_apply,
    dyad_apply] using hab

private lemma hasDerivAt_pi3 {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : ℝ → Fin 3 → E} {f' : Fin 3 → E} (h : ∀ i, HasDerivAt (fun t ↦ f t i) (f' i) 0) :
    HasDerivAt f f' 0 := by
  convert (hasFDerivAt_pi.2 fun i ↦ (h i).hasFDerivAt).hasDerivAt using 1
  ext i; simp

private lemma hasDerivAt_tensor_line {W : Tensor3 → ℝ} {G V H : Tensor3}
    (hW : HasFDerivAt W (tensorInnerCLM G) V) :
    HasDerivAt (fun t : ℝ ↦ W (V + t • H)) (tensorInner G H) 0 := by
  let V0 : Fin 3 → Fin 3 → ℝ := V
  let H0 : Fin 3 → Fin 3 → ℝ := H
  let W0 : (Fin 3 → Fin 3 → ℝ) → ℝ := W
  have hline : HasDerivAt (fun t : ℝ ↦ V0 + t • H0) H0 0 := by
    convert (hasDerivAt_const (0 : ℝ) V0).add ((hasDerivAt_id (0 : ℝ)).smul_const H0) using 1 <;>
      ext <;> simp
  have hW0 : HasFDerivAt W0 (tensorInnerCLM G) (V0 + (0 : ℝ) • H0) := by
    have heq0 : V0 + (0 : ℝ) • H0 = V0 := by ext a b; simp
    rw [heq0]; exact hW
  exact hW0.comp_hasDerivAt 0 hline

private lemma eq_of_tensorInner_sub_eq_zero {A B : Tensor3}
    (h : tensorInner (A - B) (A - B) = 0) : A = B := by
  rw [tensorInner_apply] at h
  have hrow : ∀ i ∈ (Finset.univ : Finset (Fin 3)),
      ∑ j : Fin 3, (A - B) i j * (A - B) i j = 0 :=
    (Finset.sum_eq_zero_iff_of_nonneg fun i _ ↦ Finset.sum_nonneg fun j _ ↦
      mul_self_nonneg _).1 h
  ext i j
  have hcol : ∀ k ∈ (Finset.univ : Finset (Fin 3)),
      (A - B) i k * (A - B) i k = 0 :=
    (Finset.sum_eq_zero_iff_of_nonneg fun k _ ↦ mul_self_nonneg _).1 (hrow i (Finset.mem_univ i))
  exact sub_eq_zero.1 (mul_self_eq_zero.1 (hcol j (Finset.mem_univ j)))

private lemma sym_inner_mulVec {B : Tensor3} (hB : IsSymTensor B) (x y : Vec3) :
    ⟪x, WithLp.toLp 2 (B *ᵥ y.ofLp)⟫ = ⟪WithLp.toLp 2 (B *ᵥ x.ofLp), y⟫ := by
  simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, Matrix.mulVec, dotProduct,
    Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ ?_
  have hBab : B b a = B a b := by
    simpa [Matrix.transpose_apply] using (congr_fun (congr_fun hB.transpose_eq b) a).symm
  rw [hBab]; ring

private lemma inner_eq_zero_of_sym_mulVec {B : Tensor3} (hB : IsSymTensor B)
    {x y : Vec3} {a b : ℝ} (hx : B *ᵥ x.ofLp = a • x.ofLp)
    (hy : B *ᵥ y.ofLp = b • y.ofLp) (hne : a ≠ b) : ⟪x, y⟫ = 0 := by
  have h1 : a * ⟪x, y⟫ = b * ⟪x, y⟫ := by
    calc a * ⟪x, y⟫
        = ⟪a • x, y⟫ := by rw [inner_smul_left, RCLike.conj_to_real]
      _ = ⟪WithLp.toLp 2 (B *ᵥ x.ofLp), y⟫ := by congr 1; ext k; simp [hx]
      _ = ⟪x, WithLp.toLp 2 (B *ᵥ y.ofLp)⟫ := (sym_inner_mulVec hB x y).symm
      _ = ⟪x, b • y⟫ := by congr 1; ext k; simp [hy]
      _ = b * ⟪x, y⟫ := by rw [inner_smul_right]
  exact (mul_eq_zero.1 (by linarith : (a - b) * ⟪x, y⟫ = 0)).resolve_left (sub_ne_zero.2 hne)

private lemma exists_sym_eigenframe_perturbation
    {A : ℝ → Tensor3} (hA_sym : ∀ t : ℝ, IsSymTensor (A t))
    (hA_smooth : ∀ r s : Fin 3, ContDiffAt ℝ 1 (fun t ↦ A t r s) 0)
    (v : OrthonormalBasis (Fin 3) ℝ Vec3) (lam : Fin 3 → ℝ)
    (hv : IsEigenframe (A 0) v lam) (hsep : ∀ i j : Fin 3, i ≠ j → lam i ≠ lam j) :
    ∃ (lam_t : ℝ → Fin 3 → ℝ) (v_t : ℝ → Fin 3 → Vec3)
      (lam' : Fin 3 → ℝ) (v' : Fin 3 → Vec3),
      (∀ i, lam_t 0 i = lam i) ∧
      (∀ i, v_t 0 i = v i) ∧
      (∀ i, HasDerivAt (fun t ↦ lam_t t i) (lam' i) 0) ∧
      (∀ i, HasDerivAt (fun t ↦ v_t t i) (v' i) 0) ∧
      (∀ᶠ t in nhds (0 : ℝ), Orthonormal ℝ (v_t t)) ∧
      (∀ᶠ t in nhds (0 : ℝ),
        ∀ i : Fin 3, (A t) *ᵥ (v_t t i).ofLp = lam_t t i • (v_t t i).ofLp) := by
  have hA0 : (A 0).IsHermitian := hA_sym 0
  let e : OrthonormalBasis (Fin 3) ℝ Vec3 := hA0.eigenvectorBasis
  let ev : Fin 3 → ℝ := hA0.eigenvalues
  have he_eig : ∀ j : Fin 3, (A 0) *ᵥ (e j).ofLp = ev j • (e j).ofLp :=
    fun j ↦ hA0.mulVec_eigenvectorBasis j
  have hmatch_j : ∀ i : Fin 3, ∃ j : Fin 3, ev j = lam i := by
    intro i
    have hex : ∃ j : Fin 3, ⟪v i, e j⟫ ≠ 0 := by
      by_contra hall
      push Not at hall
      have h0 : v i = 0 := by
        rw [vec_eq_sum_vecComp e (v i)]
        simp [vecComp_def, hall]
      have hn := v.orthonormal.1 i
      simp [h0] at hn
    obtain ⟨j, hj⟩ := hex
    refine ⟨j, ?_⟩
    by_contra hne
    exact hj (inner_eq_zero_of_sym_mulVec (hA_sym 0) (hv i) (he_eig j) (Ne.symm hne))
  choose σ hσ using hmatch_j
  have hσ_inj : Function.Injective σ := fun i₁ i₂ heq ↦ by
    by_contra hne
    exact hsep i₁ i₂ hne ((hσ i₁).symm.trans (congrArg ev heq |>.trans (hσ i₂)))
  have hev_inj : Function.Injective ev := fun j₁ j₂ heq ↦ by
    obtain ⟨i₁, rfl⟩ := Finite.injective_iff_surjective.1 hσ_inj j₁
    obtain ⟨i₂, rfl⟩ := Finite.injective_iff_surjective.1 hσ_inj j₂
    by_contra hne
    exact hsep i₁ i₂ (fun h ↦ hne (congrArg σ h)) ((hσ i₁).symm.trans (heq.trans (hσ i₂)))
  have halign : ∀ i : Fin 3, ∃ c : ℝ, c ^ 2 = 1 ∧ v i = c • e (σ i) := by
    intro i
    have hcoeff : ∀ k : Fin 3, k ≠ σ i → vecComp e (v i) k = 0 := fun k hkne ↦ by
      have hne_ev : lam i ≠ ev k := fun h ↦ hkne (hev_inj ((hσ i).trans h)).symm
      simpa [vecComp_def] using inner_eq_zero_of_sym_mulVec (hA_sym 0) (hv i) (he_eig k) hne_ev
    have hvi_eq : v i = vecComp e (v i) (σ i) • e (σ i) := by
      conv_lhs => rw [vec_eq_sum_vecComp e (v i)]
      rw [Finset.sum_eq_single (σ i)]
      · intro k _ hk; rw [hcoeff k hk, zero_smul]
      · intro hmem; exact False.elim (hmem (Finset.mem_univ _))
    refine ⟨vecComp e (v i) (σ i), ?_, hvi_eq⟩
    have hn := v.orthonormal.1 i
    rw [hvi_eq, norm_smul, Real.norm_eq_abs, e.orthonormal.1 (σ i), mul_one] at hn
    rw [← sq_abs, hn, one_pow]
  choose c hc_sq hc_eq using halign
  have hbranch : ∀ i : Fin 3,
      ∃ (u : ℝ → Vec3) (μ : ℝ → ℝ),
        ContDiffAt ℝ 1 u 0 ∧ ContDiffAt ℝ 1 μ 0 ∧ u 0 = e (σ i) ∧ μ 0 = ev (σ i) ∧
        (∀ᶠ t in nhds (0 : ℝ), (A t).toEuclideanLin (u t) = μ t • u t) ∧
        (∀ᶠ t in nhds (0 : ℝ), ‖u t‖ = 1) :=
    fun i ↦ hA0.exists_contDiffAt_eigenpair (k := 1) le_rfl hA_smooth (i := σ i)
      (fun k hk ↦ hev_inj.ne hk)
  choose u_br μ_br hu_cd hμ_cd hu0 hμ0 hu_eig hu_norm using hbranch
  let lam_t : ℝ → Fin 3 → ℝ := fun t i ↦ μ_br i t
  let v_t : ℝ → Fin 3 → Vec3 := fun t i ↦ c i • u_br i t
  have heig_ev : ∀ᶠ t in nhds (0 : ℝ),
      ∀ i : Fin 3, (A t) *ᵥ (v_t t i).ofLp = lam_t t i • (v_t t i).ofLp := by
    rw [Filter.eventually_all]
    intro i
    exact (hu_eig i).mono fun t ht ↦ by
      have hlin : (A t).toEuclideanLin (u_br i t) = WithLp.toLp 2 ((A t) *ᵥ (u_br i t).ofLp) := by
        ext a; simp [Matrix.toLpLin_apply]
      rw [hlin] at ht
      have hof : (A t) *ᵥ (u_br i t).ofLp = μ_br i t • (u_br i t).ofLp :=
        congrArg WithLp.ofLp ht
      dsimp [v_t, lam_t]
      change (A t) *ᵥ (c i • (u_br i t).ofLp) = μ_br i t • (c i • (u_br i t).ofLp)
      rw [Matrix.mulVec_smul, hof, smul_comm]
  refine ⟨lam_t, v_t, fun i ↦ deriv (fun t ↦ lam_t t i) 0, fun i ↦ deriv (fun t ↦ v_t t i) 0,
    fun i ↦ by dsimp [lam_t]; rw [hμ0 i, hσ i],
    fun i ↦ by dsimp [v_t]; rw [hu0 i, ← hc_eq i],
    fun i ↦ ((hμ_cd i).differentiableAt one_ne_zero).hasDerivAt,
    fun i ↦ (((hu_cd i).differentiableAt one_ne_zero).const_smul (c i)).hasDerivAt,
    ?_, heig_ev⟩
  have hnorm_ev : ∀ᶠ t in nhds (0 : ℝ), ∀ i : Fin 3, ‖v_t t i‖ = 1 := by
    rw [Filter.eventually_all]
    intro i
    exact (hu_norm i).mono fun t ht ↦ by
      dsimp [v_t]
      rw [norm_smul, Real.norm_eq_abs, ht, mul_one, ← sq_eq_sq₀ (abs_nonneg _) zero_le_one,
        sq_abs, hc_sq i, one_pow]
  have hsep_all : ∀ᶠ t in nhds (0 : ℝ), ∀ i j : Fin 3, i ≠ j → lam_t t i ≠ lam_t t j := by
    rw [Filter.eventually_all]; intro i; rw [Filter.eventually_all]; intro j
    by_cases hij : i = j
    · exact Filter.Eventually.of_forall fun _ h ↦ absurd hij h
    · have hcont : ContinuousAt (fun t ↦ lam_t t i - lam_t t j) 0 :=
        (hμ_cd i).continuousAt.sub (hμ_cd j).continuousAt
      have hne0 : lam_t 0 i - lam_t 0 j ≠ 0 := by
        dsimp [lam_t]; rw [hμ0 i, hμ0 j, hσ i, hσ j]; exact sub_ne_zero.2 (hsep i j hij)
      exact (hcont.eventually_ne hne0).mono fun t ht _ ↦ sub_ne_zero.1 ht
  refine (hnorm_ev.and (heig_ev.and hsep_all)).mono fun t ⟨hn, heig, hs⟩ ↦ ?_
  rw [orthonormal_iff_ite]
  intro i j
  by_cases hij : i = j
  · subst hij; simp [hn i]
  · simp only [hij, ↓reduceIte]
    exact inner_eq_zero_of_sym_mulVec (hA_sym t) (heig i) (heig j) (hs i j hij)

/-- **Section 5.2** (`main.tex:562-567`):
let $W : \mathrm{Lin} \to \mathbb{R}$ be differentiable at a symmetric tensor
$\mathbf{V} = \sum_{i=1}^3 \lambda_i v_i \otimes v_i$ with simple eigenvalues
($\lambda_i \ne \lambda_j$ for $i \ne j$) and symmetric gradient
$\mathbf{G} = \partial W / \partial \mathbf{V} \in \mathrm{Sym}$. If
$W(\sum_{i=1}^3 \tilde{\lambda}_i \tilde{v}_i \otimes \tilde{v}_i) =
  \hat{W}(\tilde{\lambda}, \tilde{v})$
on orthonormal frames with partial derivatives $d_\lambda(i) = \partial \hat{W}/\partial \lambda_i$
and $d_v(i) = \partial \hat{W}/\partial v_i$, then
$$\mathbf{G} = \sum_{i=1}^3 d_\lambda(i) (v_i \otimes v_i) +
  \sum_{i < j} \frac{1}{2(\lambda_i - \lambda_j)}
    (d_v(i) \cdot v_j - d_v(j) \cdot v_i)(v_i \otimes v_j + v_j \otimes v_i).$$ -/
theorem symTensor_potential_spectral_formula
    {W : Tensor3 → ℝ} {What : (Fin 3 → ℝ) → (Fin 3 → Vec3) → ℝ}
    {V G : Tensor3} (hG : IsSymTensor G)
    (v : OrthonormalBasis (Fin 3) ℝ Vec3)
    (lam : Fin 3 → ℝ) (hv : IsEigenframe V v lam)
    (hsep : ∀ i j : Fin 3, i ≠ j → lam i ≠ lam j)
    (d_lam : Fin 3 → ℝ) (d_v : Fin 3 → Vec3)
    (hW : HasFDerivAt W (tensorInnerCLM G) V)
    (hWhat : HasFDerivAt (fun p : (Fin 3 → ℝ) × (Fin 3 → Vec3) ↦ What p.1 p.2)
      ((∑ i : Fin 3, d_lam i • ContinuousLinearMap.proj i).comp
          (ContinuousLinearMap.fst ℝ (Fin 3 → ℝ) (Fin 3 → Vec3)) +
        (∑ i : Fin 3, (innerSL ℝ (d_v i)).comp (ContinuousLinearMap.proj i)).comp
          (ContinuousLinearMap.snd ℝ (Fin 3 → ℝ) (Fin 3 → Vec3)))
      (lam, fun i ↦ v i))
    (hW_rep : ∀ (l : Fin 3 → ℝ) (e : Fin 3 → Vec3), Orthonormal ℝ e →
      W (∑ i : Fin 3, l i • dyad (e i) (e i)) = What l e) :
    G =
      ∑ i : Fin 3, d_lam i • dyad (v i) (v i) +
      ((⟪d_v 0, v 1⟫ - ⟪d_v 1, v 0⟫) / (2 * (lam 0 - lam 1))) •
        (dyad (v 0) (v 1) + dyad (v 1) (v 0)) +
      ((⟪d_v 0, v 2⟫ - ⟪d_v 2, v 0⟫) / (2 * (lam 0 - lam 2))) •
        (dyad (v 0) (v 2) + dyad (v 2) (v 0)) +
      ((⟪d_v 1, v 2⟫ - ⟪d_v 2, v 1⟫) / (2 * (lam 1 - lam 2))) •
        (dyad (v 1) (v 2) + dyad (v 2) (v 1)) := by
  have hV_sym : IsSymTensor V := by
    rw [hv.spectral_decomp, isSymTensor_iff_transpose, Matrix.transpose_sum]
    exact Finset.sum_congr rfl fun i _ ↦ by rw [Matrix.transpose_smul, dyad_transpose]
  have hfirst : ∀ (H : Tensor3), IsSymTensor H →
      tensorInner G H =
        ∑ i : Fin 3, d_lam i * tensorInner H (dyad (v i) (v i)) +
        ∑ i : Fin 3, ∑ j : Fin 3,
          (if i = j then (0 : ℝ) else
            (⟪d_v i, v j⟫ / (lam i - lam j)) * tensorInner H (dyad (v i) (v j))) := by
    intro H hH
    have hA_sym : ∀ t : ℝ, IsSymTensor (V + t • H) := fun t ↦ hV_sym.add (hH.smul t)
    have hA_smooth : ∀ r s : Fin 3, ContDiffAt ℝ 1 (fun t : ℝ ↦ (V + t • H) r s) 0 := fun r s ↦
      (contDiffAt_const.add (contDiffAt_id.mul contDiffAt_const) :
        ContDiffAt ℝ 1 (fun t : ℝ ↦ V r s + t * H r s) 0)
    obtain ⟨lam_t, v_t, lam', v', hlam0, hv0, hdlam, hdv, horth, heig_ev⟩ :=
      exists_sym_eigenframe_perturbation hA_sym hA_smooth v lam (by simpa using hv) hsep
    have hvt : ∀ᶠ t in nhds (0 : ℝ),
        ∑ i : Fin 3, lam_t t i • dyad (v_t t i) (v_t t i) = V + t • H := by
      refine (horth.and heig_ev).mono fun t ⟨ho, heig⟩ ↦ ?_
      have h1 : ∑ i : Fin 3, dyad (v_t t i) (v_t t i) = 1 := sum_dyad_eq_one_of_orthonormal ho
      calc
        ∑ i : Fin 3, lam_t t i • dyad (v_t t i) (v_t t i)
          = ∑ i : Fin 3, (V + t • H) * dyad (v_t t i) (v_t t i) := by
              refine Finset.sum_congr rfl fun i _ ↦ ?_
              ext a b
              have hmul : ((V + t • H) * dyad (v_t t i) (v_t t i)) a b =
                  ((V + t • H) *ᵥ (v_t t i).ofLp) a * (v_t t i).ofLp b := by
                rw [Matrix.mul_apply, Matrix.mulVec, dotProduct, Finset.sum_mul]
                exact Finset.sum_congr rfl fun x _ ↦ by rw [dyad_apply, mul_assoc]
              rw [hmul, heig i]
              simp [dyad_apply, mul_assoc]
        _ = (V + t • H) * ∑ i : Fin 3, dyad (v_t t i) (v_t t i) := (Matrix.mul_sum _ _ _).symm
        _ = V + t • H := by rw [h1, Matrix.mul_one]
    obtain ⟨hv_diag, hv_skew⟩ := orthonormal_deriv_orth hv0 hdv horth
    have hH_eq : H = ∑ i : Fin 3, lam' i • dyad (v i) (v i) +
        ∑ i : Fin 3, lam i • (dyad (v' i) (v i) + dyad (v i) (v' i)) :=
      spectral_curve_deriv_eq hlam0 hv0 hv0 hdlam hdv hdv hvt
    have hlam'_eq : ∀ p : Fin 3, lam' p = tensorInner H (dyad (v p) (v p)) := by
      intro p
      have h : tensorInner H (dyad (v p) (v p)) =
          lam' p + lam p * (⟪v p, v' p⟫ * 2) := by
        rw [hH_eq]
        simp only [tensorInner_add_left, Fin.sum_univ_three, tensorInner_smul_left,
          tensorInner_dyad_dyad, Fin.isValue]
        fin_cases p <;> simp [-mul_eq_mul_left_iff, v.inner_eq_ite] <;> ring
      have hvp0 : ⟪v p, v' p⟫ = 0 := by rw [real_inner_comm]; exact hv_diag p
      rw [hvp0, zero_mul, mul_zero, add_zero] at h
      exact h.symm
    have hv'_eq : ∀ p q : Fin 3, p ≠ q →
        ⟪v' p, v q⟫ = tensorInner H (dyad (v p) (v q)) / (lam p - lam q) := by
      intro p q hpq
      have hden : lam p - lam q ≠ 0 := sub_ne_zero.2 (hsep p q hpq)
      have hproj : tensorInner H (dyad (v p) (v q)) = (lam p - lam q) * ⟪v' p, v q⟫ := by
        have hraw : tensorInner H (dyad (v p) (v q)) =
            lam p * ⟪v p, v p⟫ * ⟪v q, v' p⟫ + lam q * ⟪v p, v' q⟫ * ⟪v q, v q⟫ := by
          rw [hH_eq]
          simp only [tensorInner_add_left, Fin.sum_univ_three, tensorInner_smul_left,
            tensorInner_dyad_dyad, Fin.isValue]
          fin_cases p <;> fin_cases q <;> first | exact absurd rfl hpq |
            (norm_num [v.inner_eq_ite]; first | done | exact add_comm _ _)
        have hor := v.orthonormal
        have hnorm_p : ⟪v p, v p⟫ = 1 := by rw [real_inner_self_eq_norm_sq, hor.1 p, one_pow]
        have hnorm_q : ⟪v q, v q⟫ = 1 := by rw [real_inner_self_eq_norm_sq, hor.1 q, one_pow]
        have hskew2 : ⟪v p, v' q⟫ = -⟪v' p, v q⟫ := by have hs := hv_skew p q hpq; linarith
        rw [hraw, hnorm_p, hnorm_q, hskew2, real_inner_comm (v q) (v' p)]
        ring
      rw [hproj, mul_div_cancel_left₀ _ hden]
    have hW_d := hasDerivAt_tensor_line (H := H) hW
    have hpair_d : HasDerivAt (fun t : ℝ ↦ (lam_t t, v_t t)) (lam', v') 0 :=
      (hasDerivAt_pi3 hdlam).prodMk (hasDerivAt_pi3 hdv)
    have hWhat0 : (lam_t 0, v_t 0) = (lam, fun i ↦ v i) :=
      Prod.ext (funext hlam0) (funext hv0)
    have hWhat_d :
        HasDerivAt (fun t : ℝ ↦ What (lam_t t) (v_t t))
          (∑ i : Fin 3, d_lam i * lam' i + ∑ i : Fin 3, ⟪d_v i, v' i⟫) 0 := by
      rw [← hWhat0] at hWhat
      have hc := hWhat.comp_hasDerivAt 0 hpair_d
      have hval :
          ((∑ i : Fin 3, d_lam i • ContinuousLinearMap.proj i).comp
              (ContinuousLinearMap.fst ℝ (Fin 3 → ℝ) (Fin 3 → Vec3)) +
            (∑ i : Fin 3, (innerSL ℝ (d_v i)).comp (ContinuousLinearMap.proj i)).comp
              (ContinuousLinearMap.snd ℝ (Fin 3 → ℝ) (Fin 3 → Vec3))) (lam', v') =
          ∑ i : Fin 3, d_lam i * lam' i + ∑ i : Fin 3, ⟪d_v i, v' i⟫ := by
        simp [ContinuousLinearMap.comp_apply, sum_apply, smul_apply,
          ContinuousLinearMap.proj_apply, innerSL_apply_apply, smul_eq_mul]
      exact hval ▸ hc
    have hev : (fun t : ℝ ↦ W (V + t • H)) =ᶠ[nhds (0 : ℝ)]
        (fun t ↦ What (lam_t t) (v_t t)) :=
      (horth.and hvt).mono fun t ⟨ho, hsum⟩ ↦ by
        dsimp only; rw [← hsum, hW_rep (lam_t t) (v_t t) ho]
    have hchain := (hW_d.congr_of_eventuallyEq hev.symm).unique hWhat_d
    rw [hchain]
    congr 1
    · exact Finset.sum_congr rfl fun i _ ↦ by rw [hlam'_eq i]
    · refine Finset.sum_congr rfl fun i _ ↦ ?_
      have hv_exp : v' i = ∑ j : Fin 3, ⟪v' i, v j⟫ • v j := by
        simpa only [vecComp_def] using vec_eq_sum_vecComp v (v' i)
      conv_lhs => rw [hv_exp]
      rw [inner_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [inner_smul_right]
      by_cases hij : i = j
      · subst hij; simp [hv_diag i]
      · rw [ite_eq_right_iff.2 (fun h ↦ absurd h hij), hv'_eq i j hij]; ring
  let Grhs : Tensor3 :=
    ∑ i : Fin 3, d_lam i • dyad (v i) (v i) +
    ((⟪d_v 0, v 1⟫ - ⟪d_v 1, v 0⟫) / (2 * (lam 0 - lam 1))) •
      (dyad (v 0) (v 1) + dyad (v 1) (v 0)) +
    ((⟪d_v 0, v 2⟫ - ⟪d_v 2, v 0⟫) / (2 * (lam 0 - lam 2))) •
      (dyad (v 0) (v 2) + dyad (v 2) (v 0)) +
    ((⟪d_v 1, v 2⟫ - ⟪d_v 2, v 1⟫) / (2 * (lam 1 - lam 2))) •
      (dyad (v 1) (v 2) + dyad (v 2) (v 1))
  have hGrhs_sym : IsSymTensor Grhs := by
    refine (((IsSymTensor.add ?_ ?_).add ?_).add ?_)
    · rw [isSymTensor_iff_transpose, Matrix.transpose_sum]
      exact Finset.sum_congr rfl fun i _ ↦ by
        rw [Matrix.transpose_smul, (isSymTensor_dyad_self (v i)).transpose_eq]
    · exact (isSymTensor_dyad_add (v 0) (v 1)).smul _
    · exact (isSymTensor_dyad_add (v 0) (v 2)).smul _
    · exact (isSymTensor_dyad_add (v 1) (v 2)).smul _
  have hinner_eq : ∀ (H : Tensor3), IsSymTensor H → tensorInner G H = tensorInner Grhs H := by
    intro H hH
    rw [hfirst H hH]
    have h01 : lam 0 - lam 1 ≠ 0 := sub_ne_zero.2 (hsep 0 1 (by decide))
    have h02 : lam 0 - lam 2 ≠ 0 := sub_ne_zero.2 (hsep 0 2 (by decide))
    have h12 : lam 1 - lam 2 ≠ 0 := sub_ne_zero.2 (hsep 1 2 (by decide))
    have h10 : lam 1 - lam 0 = -(lam 0 - lam 1) := by ring
    have h20 : lam 2 - lam 0 = -(lam 0 - lam 2) := by ring
    have h21 : lam 2 - lam 1 = -(lam 1 - lam 2) := by ring
    have hsym_dyad : ∀ i j : Fin 3,
        tensorInner H (dyad (v j) (v i)) = tensorInner H (dyad (v i) (v j)) := fun i j ↦ by
      rw [tensorInner_dyad_right, tensorInner_dyad_right]
      exact tensorComp_symm hH v i j
    simp only [Grhs, tensorInner_add_left, tensorInner_smul_left, Fin.sum_univ_three]
    rw [tensorInner_comm (dyad (v 0) (v 0)) H, tensorInner_comm (dyad (v 1) (v 1)) H,
      tensorInner_comm (dyad (v 2) (v 2)) H, tensorInner_comm (dyad (v 0) (v 1)) H,
      tensorInner_comm (dyad (v 1) (v 0)) H, tensorInner_comm (dyad (v 0) (v 2)) H,
      tensorInner_comm (dyad (v 2) (v 0)) H, tensorInner_comm (dyad (v 1) (v 2)) H,
      tensorInner_comm (dyad (v 2) (v 1)) H]
    simp only [↓reduceIte, Fin.reduceEq]
    rw [hsym_dyad 0 1, hsym_dyad 0 2, hsym_dyad 1 2, h10, h20, h21]
    field_simp [h01, h02, h12]
    ring
  have hdiff_sym : IsSymTensor (G - Grhs) := by
    rw [isSymTensor_iff_transpose, Matrix.transpose_sub, hG.transpose_eq, hGrhs_sym.transpose_eq]
  apply eq_of_tensorInner_sub_eq_zero
  have h1 := hinner_eq (G - Grhs) hdiff_sym
  have hsub : G - Grhs = G + (-1 : ℝ) • Grhs := by module
  rw [hsub] at h1 ⊢
  rw [tensorInner_add_left, tensorInner_smul_left]
  linarith

/-! ### 3. Section 5.3: Non-Symmetric Tensor Potential SVD Formula -/

private lemma dyad_self_mul_mat_mul_dyad_self (x y : Vec3) (M : Tensor3) :
    dyad x x * M * dyad y y = ⟪x, WithLp.toLp 2 (M *ᵥ y.ofLp)⟫ • dyad x y := by
  ext a b
  simp only [Matrix.mul_apply, dyad_apply, Matrix.smul_apply, smul_eq_mul, PiLp.inner_apply,
    RCLike.inner_apply, conj_trivial, Matrix.mulVec, dotProduct, Finset.sum_mul]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun p _ ↦ Finset.sum_congr rfl fun q _ ↦ by ring

private lemma exists_svd_perturbation
    {F E : Tensor3} (v u : OrthonormalBasis (Fin 3) ℝ Vec3) (lam : Fin 3 → ℝ)
    (hF : F = ∑ i : Fin 3, lam i • dyad (v i) (u i))
    (hsep : ∀ i j : Fin 3, i ≠ j → lam i ^ 2 ≠ lam j ^ 2) :
    ∃ (lam_t : ℝ → Fin 3 → ℝ) (v_t u_t : ℝ → Fin 3 → Vec3)
      (lam' : Fin 3 → ℝ) (v' u' : Fin 3 → Vec3),
      (∀ i, lam_t 0 i = lam i) ∧
      (∀ i, v_t 0 i = v i) ∧
      (∀ i, u_t 0 i = u i) ∧
      (∀ i, HasDerivAt (fun t ↦ lam_t t i) (lam' i) 0) ∧
      (∀ i, HasDerivAt (fun t ↦ v_t t i) (v' i) 0) ∧
      (∀ i, HasDerivAt (fun t ↦ u_t t i) (u' i) 0) ∧
      (∀ᶠ t in nhds (0 : ℝ), Orthonormal ℝ (v_t t)) ∧
      (∀ᶠ t in nhds (0 : ℝ), Orthonormal ℝ (u_t t)) ∧
      (∀ᶠ t in nhds (0 : ℝ),
        ∑ i : Fin 3, lam_t t i • dyad (v_t t i) (u_t t i) = F + t • E) := by
  let M : ℝ → Tensor3 := fun t ↦ F + t • E
  let A₁ : ℝ → Tensor3 := fun t ↦ M t * (M t)ᵀ
  let A₂ : ℝ → Tensor3 := fun t ↦ (M t)ᵀ * M t
  have hA₁_sym : ∀ t : ℝ, IsSymTensor (A₁ t) := fun t ↦ by
    rw [isSymTensor_iff_transpose]; simp [A₁, Matrix.transpose_mul]
  have hA₂_sym : ∀ t : ℝ, IsSymTensor (A₂ t) := fun t ↦ by
    rw [isSymTensor_iff_transpose]; simp [A₂, Matrix.transpose_mul]
  have hM_cd (r s : Fin 3) : ContDiffAt ℝ 1 (fun t ↦ M t r s) 0 :=
    (contDiffAt_const.add (contDiffAt_id.mul contDiffAt_const) :
      ContDiffAt ℝ 1 (fun t ↦ F r s + t * E r s) 0)
  have hA₁_cd (r s : Fin 3) : ContDiffAt ℝ 1 (fun t ↦ A₁ t r s) 0 := by
    have heq : (fun t ↦ A₁ t r s) = fun t ↦ ∑ k : Fin 3, M t r k * M t s k := by
      ext t; simp [A₁, Matrix.mul_apply, Matrix.transpose_apply]
    rw [heq]; exact ContDiffAt.sum fun k _ ↦ (hM_cd r k).mul (hM_cd s k)
  have hA₂_cd (r s : Fin 3) : ContDiffAt ℝ 1 (fun t ↦ A₂ t r s) 0 := by
    have heq : (fun t ↦ A₂ t r s) = fun t ↦ ∑ k : Fin 3, M t k r * M t k s := by
      ext t; simp [A₂, Matrix.mul_apply, Matrix.transpose_apply]
    rw [heq]; exact ContDiffAt.sum fun k _ ↦ (hM_cd k r).mul (hM_cd k s)
  have hFu (i : Fin 3) : F *ᵥ (u i).ofLp = lam i • (v i).ofLp := by
    ext a
    rw [hF, Matrix.mulVec, dotProduct]
    simp_rw [Matrix.sum_apply, Matrix.smul_apply, dyad_apply, smul_eq_mul, Finset.sum_mul]
    rw [Finset.sum_comm]
    have hterm (k : Fin 3) :
        (∑ x : Fin 3, lam k * ((v k).ofLp a * (u k).ofLp x) * (u i).ofLp x) =
          lam k * (v k).ofLp a * ⟪u k, u i⟫ := by
      simp_rw [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, Finset.mul_sum]
      exact Finset.sum_congr rfl fun x _ ↦ by ring
    simp_rw [hterm, u.inner_eq_ite]; simp [mul_ite]
  have hFTv (i : Fin 3) : Fᵀ *ᵥ (v i).ofLp = lam i • (u i).ofLp := by
    ext a
    rw [hF, Matrix.mulVec, dotProduct]
    simp_rw [Matrix.transpose_apply, Matrix.sum_apply, Matrix.smul_apply, dyad_apply, smul_eq_mul,
      Finset.sum_mul]
    rw [Finset.sum_comm]
    have hterm (k : Fin 3) :
        (∑ x : Fin 3, lam k * ((v k).ofLp x * (u k).ofLp a) * (v i).ofLp x) =
          lam k * (u k).ofLp a * ⟪v k, v i⟫ := by
      simp_rw [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, Finset.mul_sum]
      exact Finset.sum_congr rfl fun x _ ↦ by ring
    simp_rw [hterm, v.inner_eq_ite]; simp [mul_ite]
  have hM0 : M 0 = F := by simp [M]
  have hA₁_0 : IsEigenframe (A₁ 0) v (fun i ↦ lam i ^ 2) := fun i ↦ by
    dsimp only [A₁]
    rw [hM0, ← Matrix.mulVec_mulVec, hFTv i, Matrix.mulVec_smul, hFu i, smul_smul, sq]
  have hA₂_0 : IsEigenframe (A₂ 0) u (fun i ↦ lam i ^ 2) := fun i ↦ by
    dsimp only [A₂]
    rw [hM0, ← Matrix.mulVec_mulVec, hFu i, Matrix.mulVec_smul, hFTv i, smul_smul, sq]
  obtain ⟨μ_t, v_t, _, v', hμ0, hv0, hdμ, hdv, horth_v, heig_v⟩ :=
    exists_sym_eigenframe_perturbation hA₁_sym hA₁_cd v (fun i ↦ lam i ^ 2) hA₁_0 hsep
  obtain ⟨ν_t, u_t, _, u', hν0, hu0, hdν, hdu, horth_u, heig_u⟩ :=
    exists_sym_eigenframe_perturbation hA₂_sym hA₂_cd u (fun i ↦ lam i ^ 2) hA₂_0 hsep
  let lam_t : ℝ → Fin 3 → ℝ := fun t i ↦ ⟪v_t t i, WithLp.toLp 2 (M t *ᵥ (u_t t i).ofLp)⟫
  have hlam_d : ∀ i : Fin 3, ∃ l' : ℝ, HasDerivAt (fun t ↦ lam_t t i) l' 0 := fun i ↦ by
    let evalC (c : Fin 3) : Vec3 →L[ℝ] ℝ :=
      { toFun := fun x ↦ x.ofLp c, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
    have hvd (a : Fin 3) : HasDerivAt (fun t ↦ (v_t t i).ofLp a) ((v' i).ofLp a) 0 :=
      (evalC a).hasFDerivAt.comp_hasDerivAt 0 (hdv i)
    have hud (b : Fin 3) : HasDerivAt (fun t ↦ (u_t t i).ofLp b) ((u' i).ofLp b) 0 :=
      (evalC b).hasFDerivAt.comp_hasDerivAt 0 (hdu i)
    have hMd (a b : Fin 3) : HasDerivAt (fun t ↦ M t a b) (E a b) 0 := by
      convert (hasDerivAt_const (0 : ℝ) (F a b)).add
        ((hasDerivAt_id (0 : ℝ)).mul_const (E a b)) using 1
      · ext t; simp [M]
      · simp
    have heq : (fun t ↦ lam_t t i) =
        ∑ a ∈ (Finset.univ : Finset (Fin 3)),
          (∑ b ∈ (Finset.univ : Finset (Fin 3)),
            (fun t ↦ M t a b) * (fun t ↦ (u_t t i).ofLp b)) *
          (fun t ↦ (v_t t i).ofLp a) := by
      ext t; simp [lam_t, PiLp.inner_apply, RCLike.inner_apply, Matrix.mulVec, dotProduct]
    rw [heq]
    exact ⟨_, HasDerivAt.sum (u := Finset.univ)
      (A := fun a t ↦ (∑ b : Fin 3, M t a b * (u_t t i).ofLp b) * (v_t t i).ofLp a)
      fun a _ ↦ (HasDerivAt.sum (u := Finset.univ)
        (A := fun b t ↦ M t a b * (u_t t i).ofLp b)
        fun b _ ↦ (hMd a b).mul (hud b)).mul (hvd a)⟩
  choose lam' hdlam using hlam_d
  have hsep_μν : ∀ᶠ t in nhds (0 : ℝ), ∀ i j : Fin 3, i ≠ j → μ_t t i ≠ ν_t t j := by
    rw [Filter.eventually_all]; intro i; rw [Filter.eventually_all]; intro j
    by_cases hij : i = j
    · exact Filter.Eventually.of_forall fun _ h ↦ absurd hij h
    · have hcont : ContinuousAt (fun t ↦ μ_t t i - ν_t t j) 0 :=
        (hdμ i).continuousAt.sub (hdν j).continuousAt
      have hne0 : μ_t 0 i - ν_t 0 j ≠ 0 := by
        rw [hμ0 i, hν0 j]; exact sub_ne_zero.2 (hsep i j hij)
      exact (hcont.eventually_ne hne0).mono fun t ht _ ↦ sub_ne_zero.1 ht
  have hrecon : ∀ᶠ t in nhds (0 : ℝ),
      ∑ i : Fin 3, lam_t t i • dyad (v_t t i) (u_t t i) = F + t • E := by
    filter_upwards [horth_v, horth_u, heig_v, heig_u, hsep_μν] with t hov hou hev heu hs
    have hoff : ∀ i j : Fin 3, i ≠ j →
        ⟪v_t t i, WithLp.toLp 2 (M t *ᵥ (u_t t j).ofLp)⟫ = 0 := fun i j hij ↦ by
      have hcalc : μ_t t i * ⟪v_t t i, WithLp.toLp 2 (M t *ᵥ (u_t t j).ofLp)⟫ =
          ν_t t j * ⟪v_t t i, WithLp.toLp 2 (M t *ᵥ (u_t t j).ofLp)⟫ := by
        calc μ_t t i * ⟪v_t t i, WithLp.toLp 2 (M t *ᵥ (u_t t j).ofLp)⟫
            = ⟪μ_t t i • v_t t i, WithLp.toLp 2 (M t *ᵥ (u_t t j).ofLp)⟫ := by
                rw [inner_smul_left, RCLike.conj_to_real]
          _ = ⟪WithLp.toLp 2 (A₁ t *ᵥ (v_t t i).ofLp),
                WithLp.toLp 2 (M t *ᵥ (u_t t j).ofLp)⟫ := by
                congr 1; ext a; simp [hev i]
          _ = ⟪v_t t i, WithLp.toLp 2 ((A₁ t) *ᵥ (M t *ᵥ (u_t t j).ofLp))⟫ :=
                (sym_inner_mulVec (hA₁_sym t) _ _).symm
          _ = ⟪v_t t i, WithLp.toLp 2 (M t *ᵥ (A₂ t *ᵥ (u_t t j).ofLp))⟫ := by
                congr 2; ext a; simp [A₁, A₂, Matrix.mulVec_mulVec, Matrix.mul_assoc]
          _ = ν_t t j * ⟪v_t t i, WithLp.toLp 2 (M t *ᵥ (u_t t j).ofLp)⟫ := by
                have hsm : WithLp.toLp 2 (ν_t t j • M t *ᵥ (u_t t j).ofLp) =
                    ν_t t j • WithLp.toLp 2 (M t *ᵥ (u_t t j).ofLp) := rfl
                rw [heu j, Matrix.mulVec_smul, hsm, inner_smul_right]
      exact (mul_eq_zero.1 (by linarith : (μ_t t i - ν_t t j) * _ = 0)).resolve_left
        (sub_ne_zero.2 (hs i j hij))
    have h1v := sum_dyad_eq_one_of_orthonormal hov
    have h1u := sum_dyad_eq_one_of_orthonormal hou
    calc ∑ i : Fin 3, lam_t t i • dyad (v_t t i) (u_t t i)
        = ∑ i : Fin 3, ∑ j : Fin 3,
            ⟪v_t t i, WithLp.toLp 2 (M t *ᵥ (u_t t j).ofLp)⟫ • dyad (v_t t i) (u_t t j) := by
              refine Finset.sum_congr rfl fun i _ ↦ ?_
              rw [Finset.sum_eq_single i]
              · intro j _ hji; rw [hoff i j (Ne.symm hji), zero_smul]
              · intro hmem; exact False.elim (hmem (Finset.mem_univ _))
      _ = ∑ i : Fin 3, ∑ j : Fin 3,
            dyad (v_t t i) (v_t t i) * M t * dyad (u_t t j) (u_t t j) := by
            simp_rw [dyad_self_mul_mat_mul_dyad_self]
      _ = (∑ i : Fin 3, dyad (v_t t i) (v_t t i)) * M t *
            (∑ j : Fin 3, dyad (u_t t j) (u_t t j)) := by
            simp_rw [Matrix.sum_mul, Matrix.mul_sum]
      _ = F + t • E := by rw [h1v, h1u, Matrix.one_mul, Matrix.mul_one]
  refine ⟨lam_t, v_t, u_t, lam', v', u', fun i ↦ ?_, hv0, hu0, hdlam, hdv, hdu, horth_v,
    horth_u, hrecon⟩
  dsimp [lam_t]; rw [hv0 i, hu0 i, hM0, hFu i]
  change ⟪v i, lam i • v i⟫ = lam i
  rw [inner_smul_right, real_inner_self_eq_norm_sq, v.orthonormal.1 i, one_pow, mul_one]

/-- **Section 5.3** (`main.tex:568-578`):
let $W : \mathrm{Lin} \to \mathbb{R}$ be differentiable at a tensor
$\mathbf{F} = \sum_{i=1}^3 \lambda_i v_i \otimes u_i$ with distinct squared singular values
($\lambda_i^2 \ne \lambda_j^2$ for $i \ne j$) and gradient
$\mathbf{H} = \partial W / \partial \mathbf{F}$. If
$W(\sum_{i=1}^3 \tilde{\lambda}_i \tilde{v}_i \otimes \tilde{u}_i) =
  \hat{W}(\tilde{\lambda}, \tilde{v}, \tilde{u})$
on orthonormal frames with partial derivatives $d_\lambda(i)$, $d_v(i)$, and $d_u(i)$, then
$$\mathbf{H} = \sum_{i=1}^3 d_\lambda(i)(v_i \otimes u_i) +
  \sum_{i \ne j} \frac{\lambda_i(d_u(i)\cdot u_j - d_u(j)\cdot u_i) +
    \lambda_j(d_v(i)\cdot v_j - d_v(j)\cdot v_i)}{\lambda_i^2 - \lambda_j^2}(v_i \otimes u_j).$$ -/
theorem nonsymTensor_potential_spectral_formula
    {W : Tensor3 → ℝ} {What : (Fin 3 → ℝ) → (Fin 3 → Vec3) → (Fin 3 → Vec3) → ℝ}
    {F H : Tensor3}
    (v u : OrthonormalBasis (Fin 3) ℝ Vec3)
    (lam : Fin 3 → ℝ) (hF : F = ∑ i : Fin 3, lam i • dyad (v i) (u i))
    (hsep : ∀ i j : Fin 3, i ≠ j → lam i ^ 2 ≠ lam j ^ 2)
    (d_lam : Fin 3 → ℝ) (d_v d_u : Fin 3 → Vec3)
    (hW : HasFDerivAt W (tensorInnerCLM H) F)
    (hWhat : HasFDerivAt
      (fun p : ((Fin 3 → ℝ) × (Fin 3 → Vec3)) × (Fin 3 → Vec3) ↦ What p.1.1 p.1.2 p.2)
      (((∑ i : Fin 3, d_lam i • ContinuousLinearMap.proj i).comp
            (ContinuousLinearMap.fst ℝ (Fin 3 → ℝ) (Fin 3 → Vec3)) +
          (∑ i : Fin 3, (innerSL ℝ (d_v i)).comp (ContinuousLinearMap.proj i)).comp
            (ContinuousLinearMap.snd ℝ (Fin 3 → ℝ) (Fin 3 → Vec3))).comp
          (ContinuousLinearMap.fst ℝ ((Fin 3 → ℝ) × (Fin 3 → Vec3)) (Fin 3 → Vec3)) +
        (∑ i : Fin 3, (innerSL ℝ (d_u i)).comp (ContinuousLinearMap.proj i)).comp
          (ContinuousLinearMap.snd ℝ ((Fin 3 → ℝ) × (Fin 3 → Vec3)) (Fin 3 → Vec3)))
      ((lam, fun i ↦ v i), fun i ↦ u i))
    (hW_rep : ∀ (l : Fin 3 → ℝ) (e₁ e₂ : Fin 3 → Vec3),
      Orthonormal ℝ e₁ → Orthonormal ℝ e₂ →
      W (∑ i : Fin 3, l i • dyad (e₁ i) (e₂ i)) = What l e₁ e₂) :
    H =
      ∑ i : Fin 3, d_lam i • dyad (v i) (u i) +
      ∑ i : Fin 3, ∑ j : Fin 3,
        (if i = j then (0 : ℝ) else
          ((lam i * (⟪d_u i, u j⟫ - ⟪d_u j, u i⟫) +
            lam j * (⟪d_v i, v j⟫ - ⟪d_v j, v i⟫)) / (lam i ^ 2 - lam j ^ 2))) •
          dyad (v i) (u j) := by
  have hfirst : ∀ E : Tensor3,
      tensorInner H E =
        ∑ i : Fin 3, d_lam i * tensorInner E (dyad (v i) (u i)) +
        ∑ i : Fin 3, ∑ j : Fin 3,
          (if i = j then (0 : ℝ) else
            (⟪d_v i, v j⟫ * (lam i * tensorInner E (dyad (v j) (u i)) +
              lam j * tensorInner E (dyad (v i) (u j))) +
             ⟪d_u i, u j⟫ * (lam i * tensorInner E (dyad (v i) (u j)) +
              lam j * tensorInner E (dyad (v j) (u i)))) / (lam i ^ 2 - lam j ^ 2)) := by
    intro E
    obtain ⟨lam_t, v_t, u_t, lam', v', u', hlam0, hv0, hu0, hdlam, hdv, hdu,
      horth_v, horth_u, hft⟩ := exists_svd_perturbation v u lam hF hsep
    obtain ⟨hv_diag, hv_skew⟩ := orthonormal_deriv_orth hv0 hdv horth_v
    obtain ⟨hu_diag, hu_skew⟩ := orthonormal_deriv_orth hu0 hdu horth_u
    have hE_eq : E = ∑ i : Fin 3, lam' i • dyad (v i) (u i) +
        ∑ i : Fin 3, lam i • (dyad (v' i) (u i) + dyad (v i) (u' i)) :=
      spectral_curve_deriv_eq hlam0 hv0 hu0 hdlam hdv hdu hft
    have hlam'_eq : ∀ p : Fin 3, lam' p = tensorInner E (dyad (v p) (u p)) := by
      intro p
      have h : tensorInner E (dyad (v p) (u p)) =
          lam' p + lam p * (⟪v p, v' p⟫ + ⟪u p, u' p⟫) := by
        rw [hE_eq]
        simp only [tensorInner_add_left, Fin.sum_univ_three, tensorInner_smul_left,
          tensorInner_dyad_dyad, Fin.isValue]
        fin_cases p <;> simp [v.inner_eq_ite, u.inner_eq_ite]
      have hvp0 : ⟪v p, v' p⟫ = 0 := by rw [real_inner_comm]; exact hv_diag p
      have hup0 : ⟪u p, u' p⟫ = 0 := by rw [real_inner_comm]; exact hu_diag p
      rw [hvp0, hup0, add_zero, mul_zero, add_zero] at h
      exact h.symm
    have hvu'_eq : ∀ p q : Fin 3, p ≠ q →
        ⟪v' p, v q⟫ =
          (lam p * tensorInner E (dyad (v q) (u p)) +
            lam q * tensorInner E (dyad (v p) (u q))) / (lam p ^ 2 - lam q ^ 2) ∧
        ⟪u' p, u q⟫ =
          (lam p * tensorInner E (dyad (v p) (u q)) +
            lam q * tensorInner E (dyad (v q) (u p))) / (lam p ^ 2 - lam q ^ 2) := by
      intro p q hpq
      have hden : lam p ^ 2 - lam q ^ 2 ≠ 0 := sub_ne_zero.2 (hsep p q hpq)
      have hv_sk := hv_skew p q hpq
      have hu_sk := hu_skew p q hpq
      have hp1 : tensorInner E (dyad (v p) (u q)) =
          lam q * ⟪v' q, v p⟫ + lam p * ⟪u' p, u q⟫ := by
        rw [hE_eq]
        simp only [tensorInner_add_left, Fin.sum_univ_three, tensorInner_smul_left,
          tensorInner_dyad_dyad, Fin.isValue]
        fin_cases p <;> fin_cases q <;> first | exact absurd rfl hpq |
          (norm_num [v.inner_eq_ite, u.inner_eq_ite]; simp only [real_inner_comm];
            first | done | exact add_comm _ _)
      have hp2 : tensorInner E (dyad (v q) (u p)) =
          lam p * ⟪v' p, v q⟫ + lam q * ⟪u' q, u p⟫ := by
        rw [hE_eq]
        simp only [tensorInner_add_left, Fin.sum_univ_three, tensorInner_smul_left,
          tensorInner_dyad_dyad, Fin.isValue]
        fin_cases p <;> fin_cases q <;> first | exact absurd rfl hpq |
          (norm_num [v.inner_eq_ite, u.inner_eq_ite]; simp only [real_inner_comm];
            first | done | exact add_comm _ _)
      rw [real_inner_comm (v p) (v' q)] at hp1
      rw [real_inner_comm (u p) (u' q)] at hp2
      have hv_neg : ⟪v p, v' q⟫ = -⟪v' p, v q⟫ := by linarith
      have hu_neg : ⟪u p, u' q⟫ = -⟪u' p, u q⟫ := by linarith
      rw [hv_neg] at hp1
      rw [hu_neg] at hp2
      have hlin1 : tensorInner E (dyad (v p) (u q)) =
          -lam q * ⟪v' p, v q⟫ + lam p * ⟪u' p, u q⟫ := by
        simp only [mul_neg, neg_mul] at hp1 ⊢
        linarith
      have hlin2 : tensorInner E (dyad (v q) (u p)) =
          lam p * ⟪v' p, v q⟫ - lam q * ⟪u' p, u q⟫ := by
        simp only [mul_neg, sub_eq_add_neg] at hp2 ⊢
        linarith
      refine ⟨?_, ?_⟩
      · rw [hlin1, hlin2]; field_simp [hden]; ring
      · rw [hlin1, hlin2]; field_simp [hden]; ring
    have hW_d := hasDerivAt_tensor_line (H := E) hW
    have htriple_d :
        HasDerivAt (fun t : ℝ ↦ ((lam_t t, v_t t), u_t t)) ((lam', v'), u') 0 :=
      ((hasDerivAt_pi3 hdlam).prodMk (hasDerivAt_pi3 hdv)).prodMk (hasDerivAt_pi3 hdu)
    have hWhat0 : ((lam_t 0, v_t 0), u_t 0) = ((lam, fun i ↦ v i), fun i ↦ u i) :=
      Prod.ext (Prod.ext (funext hlam0) (funext hv0)) (funext hu0)
    have hWhat_d :
        HasDerivAt (fun t : ℝ ↦ What (lam_t t) (v_t t) (u_t t))
          (∑ i : Fin 3, d_lam i * lam' i + ∑ i : Fin 3, ⟪d_v i, v' i⟫ +
            ∑ i : Fin 3, ⟪d_u i, u' i⟫) 0 := by
      rw [← hWhat0] at hWhat
      have hc := hWhat.comp_hasDerivAt 0 htriple_d
      have hval :
          (((∑ i : Fin 3, d_lam i • ContinuousLinearMap.proj i).comp
                (ContinuousLinearMap.fst ℝ (Fin 3 → ℝ) (Fin 3 → Vec3)) +
              (∑ i : Fin 3, (innerSL ℝ (d_v i)).comp (ContinuousLinearMap.proj i)).comp
                (ContinuousLinearMap.snd ℝ (Fin 3 → ℝ) (Fin 3 → Vec3))).comp
              (ContinuousLinearMap.fst ℝ ((Fin 3 → ℝ) × (Fin 3 → Vec3)) (Fin 3 → Vec3)) +
            (∑ i : Fin 3, (innerSL ℝ (d_u i)).comp (ContinuousLinearMap.proj i)).comp
              (ContinuousLinearMap.snd ℝ ((Fin 3 → ℝ) × (Fin 3 → Vec3)) (Fin 3 → Vec3)))
            ((lam', v'), u') =
          ∑ i : Fin 3, d_lam i * lam' i + ∑ i : Fin 3, ⟪d_v i, v' i⟫ +
            ∑ i : Fin 3, ⟪d_u i, u' i⟫ := by
        simp [ContinuousLinearMap.comp_apply, sum_apply, smul_apply,
          ContinuousLinearMap.proj_apply, innerSL_apply_apply, smul_eq_mul]
      exact hval ▸ hc
    have hev : (fun t : ℝ ↦ W (F + t • E)) =ᶠ[nhds (0 : ℝ)]
        (fun t : ℝ ↦ What (lam_t t) (v_t t) (u_t t)) :=
      (horth_v.and (horth_u.and hft)).mono fun t ⟨hov, hou, hsum⟩ ↦ by
        dsimp only; rw [← hsum, hW_rep (lam_t t) (v_t t) (u_t t) hov hou]
    have hchain := (hW_d.congr_of_eventuallyEq hev.symm).unique hWhat_d
    rw [hchain, add_assoc]
    congr 1
    · exact Finset.sum_congr rfl fun i _ ↦ by rw [hlam'_eq i]
    · rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      have hv_exp : v' i = ∑ j : Fin 3, ⟪v' i, v j⟫ • v j := by
        simpa only [vecComp_def] using vec_eq_sum_vecComp v (v' i)
      have hu_exp : u' i = ∑ j : Fin 3, ⟪u' i, u j⟫ • u j := by
        simpa only [vecComp_def] using vec_eq_sum_vecComp u (u' i)
      conv_lhs => arg 1; rw [hv_exp]
      conv_lhs => arg 2; rw [hu_exp]
      rw [inner_sum, inner_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [inner_smul_right, inner_smul_right]
      by_cases hij : i = j
      · subst hij; simp [hv_diag i, hu_diag i]
      · obtain ⟨hvp, hup⟩ := hvu'_eq i j hij
        rw [ite_eq_right_iff.2 (fun h ↦ absurd h hij), hvp, hup]; ring
  let Hrhs : Tensor3 :=
    ∑ i : Fin 3, d_lam i • dyad (v i) (u i) +
    ∑ i : Fin 3, ∑ j : Fin 3,
      (if i = j then (0 : ℝ) else
        ((lam i * (⟪d_u i, u j⟫ - ⟪d_u j, u i⟫) +
          lam j * (⟪d_v i, v j⟫ - ⟪d_v j, v i⟫)) / (lam i ^ 2 - lam j ^ 2))) •
        dyad (v i) (u j)
  have hinner_eq : ∀ E : Tensor3, tensorInner H E = tensorInner Hrhs E := by
    intro E
    rw [hfirst E]
    simp only [Hrhs, tensorInner_add_left, Fin.sum_univ_three, tensorInner_smul_left]
    congr 1
    · rw [tensorInner_comm (dyad (v 0) (u 0)) E, tensorInner_comm (dyad (v 1) (u 1)) E,
        tensorInner_comm (dyad (v 2) (u 2)) E]
    · simp only [↓reduceIte, Fin.reduceEq, add_zero, zero_add]
      have h01 : lam 0 ^ 2 - lam 1 ^ 2 ≠ 0 := sub_ne_zero.2 (hsep 0 1 (by decide))
      have h02 : lam 0 ^ 2 - lam 2 ^ 2 ≠ 0 := sub_ne_zero.2 (hsep 0 2 (by decide))
      have h12 : lam 1 ^ 2 - lam 2 ^ 2 ≠ 0 := sub_ne_zero.2 (hsep 1 2 (by decide))
      have h10 : lam 1 ^ 2 - lam 0 ^ 2 = -(lam 0 ^ 2 - lam 1 ^ 2) := by ring
      have h20 : lam 2 ^ 2 - lam 0 ^ 2 = -(lam 0 ^ 2 - lam 2 ^ 2) := by ring
      have h21 : lam 2 ^ 2 - lam 1 ^ 2 = -(lam 1 ^ 2 - lam 2 ^ 2) := by ring
      rw [tensorInner_comm (dyad (v 0) (u 1)) E, tensorInner_comm (dyad (v 0) (u 2)) E,
        tensorInner_comm (dyad (v 1) (u 0)) E, tensorInner_comm (dyad (v 1) (u 2)) E,
        tensorInner_comm (dyad (v 2) (u 0)) E, tensorInner_comm (dyad (v 2) (u 1)) E,
        h10, h20, h21]
      field_simp [h01, h02, h12]; ring
  apply eq_of_tensorInner_sub_eq_zero
  have h1 := hinner_eq (H - Hrhs)
  have hsub : H - Hrhs = H + (-1 : ℝ) • Hrhs := by module
  rw [hsub] at h1 ⊢
  rw [tensorInner_add_left, tensorInner_smul_left]
  linarith

/-! ### 4. Section 6: Transversely Isotropic Hyperelasticity & Counterexamples -/

/-- The five classical invariants $I_1, \dots, I_5$ of a right Cauchy–Green tensor $\mathbf{C}$
and structural tensor $\mathbf{L} = \mathbf{a} \otimes \mathbf{a}$ (`main.tex:591`). -/
@[expose] def transverseIsotropicInvariants (C L : Tensor3) : Fin 5 → ℝ
  | 0 => C.trace
  | 1 => (C * C).trace
  | 2 => (C * C * C).trace
  | 3 => (C * L).trace
  | 4 => (C * C * L).trace

@[simp]
theorem transverseIsotropicInvariants_apply (C L : Tensor3) :
    transverseIsotropicInvariants C L =
      ![C.trace, (C * C).trace, (C * C * C).trace, (C * L).trace, (C * C * L).trace] := by
  ext k; fin_cases k <;> rfl

/-- **Section 6** (`main.tex:592-594`, corrected factor of $2$ on $I_5$):
the second Piola–Kirchhoff stress tensor $\mathbf{S} = 2\,\partial W / \partial \mathbf{C}$ for
a transversely isotropic hyperelastic energy $W(\mathbf{C}, \mathbf{L}) = \hat{W}(I_1,\dots,I_5)$
with $\mathbf{C}, \mathbf{L} \in \mathrm{Sym}$ is a linear combination of the five generators
$\{\mathbf{I}, \mathbf{C}, \mathbf{C}^2, \mathbf{L}, \mathbf{C}\mathbf{L} + \mathbf{L}\mathbf{C}\}$
and has zero coefficient along $\mathbf{C}^2\mathbf{L} + \mathbf{L}\mathbf{C}^2$. -/
@[expose] def hyperelasticSecondPiolaKirchhoff (dW : Fin 5 → ℝ) (C L : Tensor3) : Tensor3 :=
  (2 * dW 0) • (1 : Tensor3) + (4 * dW 1) • C + (6 * dW 2) • (C * C) +
  (2 * dW 3) • L + (2 * dW 4) • (C * L + L * C)

theorem hyperelasticSecondPiolaKirchhoff_def (dW : Fin 5 → ℝ) (C L : Tensor3) :
    hyperelasticSecondPiolaKirchhoff dW C L =
      (2 * dW 0) • (1 : Tensor3) + (4 * dW 1) • C + (6 * dW 2) • (C * C) +
      (2 * dW 3) • L + (2 * dW 4) • (C * L + L * C) := rfl

/-- **Section 6 chain rule** (`main.tex:591-594`):
for symmetric tensors $\mathbf{C}, \mathbf{L} \in \mathrm{Sym}$ and a differentiable potential
$W(\mathbf{C}) = \hat{W}(I_1(\mathbf{C}, \mathbf{L}), \dots, I_5(\mathbf{C}, \mathbf{L}))$,
the second Piola–Kirchhoff stress $\mathbf{S} = \partial W / \partial \mathbf{E} =
2\,\partial W / \partial \mathbf{C}$ agrees on every symmetric variation
$\mathbf{H} \in \mathrm{Sym}$ with `hyperelasticSecondPiolaKirchhoff dW C L`. -/
theorem hyperelasticSecondPiolaKirchhoff_hasFDerivAt
    {What : (Fin 5 → ℝ) → ℝ} {dW : Fin 5 → ℝ}
    {C L : Tensor3}
    (hWhat : HasFDerivAt What
      (∑ k : Fin 5, dW k • (ContinuousLinearMap.proj k : (Fin 5 → ℝ) →L[ℝ] ℝ))
      (transverseIsotropicInvariants C L)) :
    DifferentiableAt ℝ
      (fun X : Fin 3 → Fin 3 → ℝ ↦ What (transverseIsotropicInvariants X L)) C ∧
    (∀ H : Tensor3,
      fderiv ℝ (fun X : Fin 3 → Fin 3 → ℝ ↦ What (transverseIsotropicInvariants X L)) C H =
        dW 0 * H.trace +
        dW 1 * (C * H + H * C).trace +
        dW 2 * ((C * H + H * C) * C + C * C * H).trace +
        dW 3 * (H * L).trace +
        dW 4 * ((C * H + H * C) * L).trace) ∧
    (∀ H : Tensor3, IsSymTensor H →
      2 * fderiv ℝ (fun X : Fin 3 → Fin 3 → ℝ ↦ What (transverseIsotropicInvariants X L)) C H =
        tensorInner (hyperelasticSecondPiolaKirchhoff dW C L) H) := by
  let coordCLM (a b : Fin 3) : (Fin 3 → Fin 3 → ℝ) →L[ℝ] ℝ :=
    (ContinuousLinearMap.proj b : (Fin 3 → ℝ) →L[ℝ] ℝ).comp
      (ContinuousLinearMap.proj a : (Fin 3 → Fin 3 → ℝ) →L[ℝ] (Fin 3 → ℝ))
  have hc (a b : Fin 3) : HasFDerivAt (fun X : Fin 3 → Fin 3 → ℝ ↦ X a b) (coordCLM a b) C :=
    (coordCLM a b).hasFDerivAt
  let d0 : (Fin 3 → Fin 3 → ℝ) →L[ℝ] ℝ := ∑ a : Fin 3, coordCLM a a
  let d1 : (Fin 3 → Fin 3 → ℝ) →L[ℝ] ℝ :=
    ∑ a : Fin 3, ∑ b : Fin 3, (C a b • coordCLM b a + C b a • coordCLM a b)
  let d2 : (Fin 3 → Fin 3 → ℝ) →L[ℝ] ℝ :=
    ∑ a : Fin 3, ∑ b : Fin 3, ∑ c : Fin 3,
      ((C a b * C b c) • coordCLM c a + C c a • (C a b • coordCLM b c + C b c • coordCLM a b))
  let d3 : (Fin 3 → Fin 3 → ℝ) →L[ℝ] ℝ := ∑ a : Fin 3, ∑ b : Fin 3, L b a • coordCLM a b
  let d4 : (Fin 3 → Fin 3 → ℝ) →L[ℝ] ℝ :=
    ∑ a : Fin 3, ∑ b : Fin 3, ∑ c : Fin 3, L c a • (C a b • coordCLM b c + C b c • coordCLM a b)
  have hsum_eq {k : Fin 5} {A : Fin 3 → (Fin 3 → Fin 3 → ℝ) → ℝ} {d : (Fin 3 → Fin 3 → ℝ) →L[ℝ] ℝ}
      (hs : HasFDerivAt (∑ a : Fin 3, A a) d C)
      (heq : ∀ X : Tensor3, (∑ a : Fin 3, A a X) = transverseIsotropicInvariants X L k) :
      HasFDerivAt (fun X : Fin 3 → Fin 3 → ℝ ↦ transverseIsotropicInvariants X L k) d C := by
    rwa [show (∑ a : Fin 3, A a) = _ from funext fun X ↦ heq X] at hs
  have h0 := hsum_eq (k := 0) (d := d0) (HasFDerivAt.sum (u := Finset.univ)
    (A := fun (a : Fin 3) (X : Fin 3 → Fin 3 → ℝ) ↦ X a a) fun a _ ↦ hc a a) fun X ↦ by
    simp [transverseIsotropicInvariants, Matrix.trace, Matrix.diag]
  have h1 := hsum_eq (k := 1) (d := d1) (HasFDerivAt.sum (u := Finset.univ)
    (A := fun (a : Fin 3) (X : Fin 3 → Fin 3 → ℝ) ↦ ∑ b : Fin 3, X a b * X b a) fun a _ ↦
      HasFDerivAt.sum (u := Finset.univ)
        (A := fun (b : Fin 3) (X : Fin 3 → Fin 3 → ℝ) ↦ X a b * X b a)
        fun b _ ↦ (hc a b).mul (hc b a)) fun X ↦ by
    simp [transverseIsotropicInvariants, Matrix.trace, Matrix.diag, Matrix.mul_apply]
  have h2 := hsum_eq (k := 2) (d := d2) (HasFDerivAt.sum (u := Finset.univ)
    (A := fun (a : Fin 3) (X : Fin 3 → Fin 3 → ℝ) ↦
      ∑ b : Fin 3, ∑ c : Fin 3, X a b * X b c * X c a)
    fun a _ ↦ HasFDerivAt.sum (u := Finset.univ)
      (A := fun (b : Fin 3) (X : Fin 3 → Fin 3 → ℝ) ↦ ∑ c : Fin 3, X a b * X b c * X c a)
      fun b _ ↦ HasFDerivAt.sum (u := Finset.univ)
        (A := fun (c : Fin 3) (X : Fin 3 → Fin 3 → ℝ) ↦ X a b * X b c * X c a)
        fun c _ ↦ ((hc a b).mul (hc b c)).mul (hc c a)) fun X ↦ by
    simp [transverseIsotropicInvariants, Matrix.trace, Matrix.diag, Matrix.mul_apply,
      Fin.sum_univ_three]; ring
  have h3 := hsum_eq (k := 3) (d := d3) (HasFDerivAt.sum (u := Finset.univ)
    (A := fun (a : Fin 3) (X : Fin 3 → Fin 3 → ℝ) ↦ ∑ b : Fin 3, X a b * L b a) fun a _ ↦
      HasFDerivAt.sum (u := Finset.univ)
        (A := fun (b : Fin 3) (X : Fin 3 → Fin 3 → ℝ) ↦ X a b * L b a)
        fun b _ ↦ (hc a b).mul_const (L b a)) fun X ↦ by
    simp [transverseIsotropicInvariants, Matrix.trace, Matrix.diag, Matrix.mul_apply]
  have h4 := hsum_eq (k := 4) (d := d4) (HasFDerivAt.sum (u := Finset.univ)
    (A := fun (a : Fin 3) (X : Fin 3 → Fin 3 → ℝ) ↦
      ∑ b : Fin 3, ∑ c : Fin 3, (X a b * X b c) * L c a)
    fun a _ ↦ HasFDerivAt.sum (u := Finset.univ)
      (A := fun (b : Fin 3) (X : Fin 3 → Fin 3 → ℝ) ↦ ∑ c : Fin 3, (X a b * X b c) * L c a)
      fun b _ ↦ HasFDerivAt.sum (u := Finset.univ)
        (A := fun (c : Fin 3) (X : Fin 3 → Fin 3 → ℝ) ↦ (X a b * X b c) * L c a)
        fun c _ ↦ ((hc a b).mul (hc b c)).mul_const (L c a)) fun X ↦ by
    simp [transverseIsotropicInvariants, Matrix.trace, Matrix.diag, Matrix.mul_apply,
      Fin.sum_univ_three]; ring
  have hinv_d : HasFDerivAt (fun X : Fin 3 → Fin 3 → ℝ ↦ transverseIsotropicInvariants X L)
      (ContinuousLinearMap.pi (![d0, d1, d2, d3, d4] : Fin 5 → (Fin 3 → Fin 3 → ℝ) →L[ℝ] ℝ)) C :=
    hasFDerivAt_pi.2 fun k ↦ by fin_cases k <;> assumption
  have hcomp : HasFDerivAt (fun X : Fin 3 → Fin 3 → ℝ ↦ What (transverseIsotropicInvariants X L))
      ((∑ k : Fin 5, dW k • (ContinuousLinearMap.proj k : (Fin 5 → ℝ) →L[ℝ] ℝ)).comp
        (ContinuousLinearMap.pi (![d0, d1, d2, d3, d4] : Fin 5 → (Fin 3 → Fin 3 → ℝ) →L[ℝ] ℝ))) C :=
    HasFDerivAt.comp (E := Fin 3 → Fin 3 → ℝ) (C : Fin 3 → Fin 3 → ℝ) hWhat hinv_d
  have hfd_eval : ∀ H : Tensor3,
      fderiv ℝ (fun X : Fin 3 → Fin 3 → ℝ ↦ What (transverseIsotropicInvariants X L)) C H =
        dW 0 * H.trace + dW 1 * (C * H + H * C).trace +
        dW 2 * ((C * H + H * C) * C + C * C * H).trace +
        dW 3 * (H * L).trace + dW 4 * ((C * H + H * C) * L).trace := fun H ↦ by
    let H0 : Fin 3 → Fin 3 → ℝ := H
    change fderiv ℝ (fun X : Fin 3 → Fin 3 → ℝ ↦ What (transverseIsotropicInvariants X L)) C H0 = _
    rw [hcomp.fderiv]
    simp [d0, d1, d2, d3, d4, coordCLM, Fin.sum_univ_five, Fin.sum_univ_three,
      Matrix.trace, Matrix.diag, Matrix.add_apply, Matrix.mul_apply, smul_eq_mul]; ring
  refine ⟨hcomp.differentiableAt, hfd_eval, fun H hH ↦ ?_⟩
  rw [hfd_eval H]
  simp only [hyperelasticSecondPiolaKirchhoff, tensorInner_def, hH.transpose_eq,
    mul_add, add_mul, Matrix.smul_mul, Matrix.one_mul, Matrix.trace_add, Matrix.trace_smul,
    smul_eq_mul, Matrix.mul_assoc]
  rw [Matrix.trace_mul_comm H C, Matrix.trace_mul_comm L H,
    show (C * (H * C)).trace = (C * (C * H)).trace by
      rw [← Matrix.mul_assoc, Matrix.trace_mul_comm (C * H) C],
    show (H * (C * C)).trace = (C * (C * H)).trace by
      rw [Matrix.trace_mul_comm H (C * C), Matrix.mul_assoc],
    show (C * (H * L)).trace = (L * (C * H)).trace by
      rw [← Matrix.mul_assoc, Matrix.trace_mul_comm (C * H) L],
    show (H * (C * L)).trace = (C * (L * H)).trace by
      rw [Matrix.trace_mul_comm H (C * L), Matrix.mul_assoc]]
  ring

private lemma mul_dyad_left_eq {C : Tensor3} {v : OrthonormalBasis (Fin 3) ℝ Vec3}
    {lam : Fin 3 → ℝ} (hC : IsEigenframe C v lam) (i j : Fin 3) :
    C * dyad (v i) (v j) = lam i • dyad (v i) (v j) := by
  ext a b
  have hmul : (C * dyad (v i) (v j)) a b = (C *ᵥ (v i).ofLp) a * (v j).ofLp b := by
    rw [Matrix.mul_apply, Matrix.mulVec, dotProduct, Finset.sum_mul]
    exact Finset.sum_congr rfl fun x _ ↦ by rw [dyad_apply, mul_assoc]
  rw [Matrix.smul_apply, smul_eq_mul, hmul, hC i]
  simp only [Pi.smul_apply, smul_eq_mul, dyad_apply]; ring

private lemma mul_dyad_right_eq {C : Tensor3} {v : OrthonormalBasis (Fin 3) ℝ Vec3}
    {lam : Fin 3 → ℝ} (hC : IsEigenframe C v lam) (hCsym : IsSymTensor C) (i j : Fin 3) :
    dyad (v i) (v j) * C = lam j • dyad (v i) (v j) := by
  have hT := congrArg Matrix.transpose (mul_dyad_left_eq hC j i)
  rwa [Matrix.transpose_mul, hCsym.transpose_eq, dyad_transpose, Matrix.transpose_smul,
    dyad_transpose] at hT

private lemma sym_comm_dyad_expansion
    (v : OrthonormalBasis (Fin 3) ℝ Vec3) (f : Fin 3 → ℝ) (M L : Tensor3)
    (hL_exp : L = ∑ i : Fin 3, tensorComp v L i i • dyad (v i) (v i) +
      tensorComp v L 0 1 • (dyad (v 0) (v 1) + dyad (v 1) (v 0)) +
      tensorComp v L 0 2 • (dyad (v 0) (v 2) + dyad (v 2) (v 0)) +
      tensorComp v L 1 2 • (dyad (v 1) (v 2) + dyad (v 2) (v 1)))
    (hterm : ∀ i j : Fin 3, M * dyad (v i) (v j) + dyad (v i) (v j) * M =
      (f i + f j) • dyad (v i) (v j)) :
    M * L + L * M =
      ∑ i : Fin 3, (2 * f i * tensorComp v L i i) • dyad (v i) (v i) +
      ((f 0 + f 1) * tensorComp v L 0 1) • (dyad (v 0) (v 1) + dyad (v 1) (v 0)) +
      ((f 0 + f 2) * tensorComp v L 0 2) • (dyad (v 0) (v 2) + dyad (v 2) (v 0)) +
      ((f 1 + f 2) * tensorComp v L 1 2) • (dyad (v 1) (v 2) + dyad (v 2) (v 1)) := by
  conv_lhs => rw [hL_exp]
  simp only [Fin.sum_univ_three, mul_add, add_mul, Matrix.mul_smul, Matrix.smul_mul]
  calc
    _ = tensorComp v L 0 0 • (M * dyad (v 0) (v 0) + dyad (v 0) (v 0) * M) +
        tensorComp v L 1 1 • (M * dyad (v 1) (v 1) + dyad (v 1) (v 1) * M) +
        tensorComp v L 2 2 • (M * dyad (v 2) (v 2) + dyad (v 2) (v 2) * M) +
        tensorComp v L 0 1 • ((M * dyad (v 0) (v 1) + dyad (v 0) (v 1) * M) +
          (M * dyad (v 1) (v 0) + dyad (v 1) (v 0) * M)) +
        tensorComp v L 0 2 • ((M * dyad (v 0) (v 2) + dyad (v 0) (v 2) * M) +
          (M * dyad (v 2) (v 0) + dyad (v 2) (v 0) * M)) +
        tensorComp v L 1 2 • ((M * dyad (v 1) (v 2) + dyad (v 1) (v 2) * M) +
          (M * dyad (v 2) (v 1) + dyad (v 2) (v 1) * M)) := by module
    _ = _ := by
        rw [hterm 0 0, hterm 1 1, hterm 2 2, hterm 0 1, hterm 1 0, hterm 0 2, hterm 2 0,
          hterm 1 2, hterm 2 1]
        module

/-- Every generator in the transversely isotropic stress representation
(`main.tex:600-605`), including $\mathbf{C}\mathbf{L} + \mathbf{L}\mathbf{C}$ and
$\mathbf{C}^2\mathbf{L} + \mathbf{L}\mathbf{C}^2$, belongs to the 6-dimensional symmetric spectral
basis $\{v_i \otimes v_i, v_i \otimes v_j + v_j \otimes v_i\}$ of $\mathbf{C}$. -/
theorem transverse_isotropic_generators_in_spectral_basis
    (v : OrthonormalBasis (Fin 3) ℝ Vec3) (lam : Fin 3 → ℝ)
    {C L : Tensor3} (hC : IsEigenframe C v lam) (hCsym : IsSymTensor C) (hL : IsSymTensor L) :
    (1 : Tensor3) = ∑ i : Fin 3, dyad (v i) (v i) ∧
    C = ∑ i : Fin 3, lam i • dyad (v i) (v i) ∧
    C * C = ∑ i : Fin 3, (lam i ^ 2) • dyad (v i) (v i) ∧
    L = ∑ i : Fin 3, tensorComp v L i i • dyad (v i) (v i) +
        tensorComp v L 0 1 • (dyad (v 0) (v 1) + dyad (v 1) (v 0)) +
        tensorComp v L 0 2 • (dyad (v 0) (v 2) + dyad (v 2) (v 0)) +
        tensorComp v L 1 2 • (dyad (v 1) (v 2) + dyad (v 2) (v 1)) ∧
    C * L + L * C =
      ∑ i : Fin 3, (2 * lam i * tensorComp v L i i) • dyad (v i) (v i) +
      ((lam 0 + lam 1) * tensorComp v L 0 1) • (dyad (v 0) (v 1) + dyad (v 1) (v 0)) +
      ((lam 0 + lam 2) * tensorComp v L 0 2) • (dyad (v 0) (v 2) + dyad (v 2) (v 0)) +
      ((lam 1 + lam 2) * tensorComp v L 1 2) • (dyad (v 1) (v 2) + dyad (v 2) (v 1)) ∧
    C * C * L + L * (C * C) =
      ∑ i : Fin 3, (2 * lam i ^ 2 * tensorComp v L i i) • dyad (v i) (v i) +
      ((lam 0 ^ 2 + lam 1 ^ 2) * tensorComp v L 0 1) • (dyad (v 0) (v 1) + dyad (v 1) (v 0)) +
      ((lam 0 ^ 2 + lam 2 ^ 2) * tensorComp v L 0 2) • (dyad (v 0) (v 2) + dyad (v 2) (v 0)) +
      ((lam 1 ^ 2 + lam 2 ^ 2) * tensorComp v L 1 2) • (dyad (v 1) (v 2) + dyad (v 2) (v 1)) := by
  have hCC : C * C = ∑ i : Fin 3, (lam i ^ 2) • dyad (v i) (v i) := by
    calc
      C * C = C * ∑ i : Fin 3, lam i • dyad (v i) (v i) := by rw [← hC.spectral_decomp]
      _ = ∑ i : Fin 3, lam i • (C * dyad (v i) (v i)) := by
          rw [Matrix.mul_sum]; exact Finset.sum_congr rfl fun i _ ↦ Matrix.mul_smul _ _ _
      _ = ∑ i : Fin 3, (lam i ^ 2) • dyad (v i) (v i) := Finset.sum_congr rfl fun i _ ↦ by
          rw [mul_dyad_left_eq hC i i, smul_smul, sq]
  have hL_exp : L = ∑ i : Fin 3, tensorComp v L i i • dyad (v i) (v i) +
      tensorComp v L 0 1 • (dyad (v 0) (v 1) + dyad (v 1) (v 0)) +
      tensorComp v L 0 2 • (dyad (v 0) (v 2) + dyad (v 2) (v 0)) +
      tensorComp v L 1 2 • (dyad (v 1) (v 2) + dyad (v 2) (v 1)) := by
    have hLsum := tensor_eq_sum_tensorComp v L
    simp only [Fin.sum_univ_three, tensorComp_symm hL v 1 0, tensorComp_symm hL v 2 0,
      tensorComp_symm hL v 2 1] at hLsum ⊢
    conv_lhs => rw [hLsum]
    module
  have hCL_term : ∀ i j : Fin 3,
      C * dyad (v i) (v j) + dyad (v i) (v j) * C = (lam i + lam j) • dyad (v i) (v j) :=
    fun i j ↦ by rw [mul_dyad_left_eq hC i j, mul_dyad_right_eq hC hCsym i j, add_smul]
  have hCCL_term : ∀ i j : Fin 3,
      C * C * dyad (v i) (v j) + dyad (v i) (v j) * (C * C) =
        (lam i ^ 2 + lam j ^ 2) • dyad (v i) (v j) := fun i j ↦ by
    rw [Matrix.mul_assoc, mul_dyad_left_eq hC i j, Matrix.mul_smul, mul_dyad_left_eq hC i j,
      ← Matrix.mul_assoc, mul_dyad_right_eq hC hCsym i j, Matrix.smul_mul,
      mul_dyad_right_eq hC hCsym i j, smul_smul, smul_smul, ← sq, ← sq, add_smul]
  exact ⟨(sum_orthonormalBasis_dyad v).symm, hC.spectral_decomp, hCC, hL_exp,
    sym_comm_dyad_expansion v lam C L hL_exp hCL_term,
    sym_comm_dyad_expansion v (fun i ↦ lam i ^ 2) (C * C) L hL_exp hCCL_term⟩

/-- **Counterexample 1 to Section 6 (`main.tex:606-607`)**:
the smooth vector field $g(\mathbf{a}_1, \mathbf{a}_2) = \|\mathbf{a}_1\|^2 \mathbf{a}_2$ is
$O(3)$-isotropic (`IsIsotropicVector`), yet there does not exist any scalar function
$W : \mathbb{E}^3 \times \mathbb{E}^3 \to \mathbb{R}$ that is twice continuously differentiable in
$\mathbf{a}_1$ and satisfies
$\nabla_{\mathbf{a}_1} W(\mathbf{a}_1, \mathbf{a}_2) = g(\mathbf{a}_1, \mathbf{a}_2)$
everywhere. -/
theorem erratum_nonpotential_vector_counterexample :
    let g : (Fin 0 → Tensor3) → (Fin 0 → Tensor3) → (Fin 2 → Vec3) → Vec3 :=
      fun _ _ a ↦ ‖a 0‖ ^ 2 • a 1
    IsIsotropicVector g ∧
    ¬ ∃ W : Vec3 → Vec3 → ℝ,
      (∀ a₂ : Vec3, ContDiff ℝ 2 (fun a₁ : Vec3 ↦ W a₁ a₂)) ∧
      (∀ a₁ a₂ : Vec3, HasFDerivAt (fun x : Vec3 ↦ W x a₂)
        (innerSL ℝ (g Fin.elim0 Fin.elim0 ![a₁, a₂])) a₁) := by
  intro g
  refine ⟨fun Q H A a ↦ by simp only [g, norm_orthActVec, orthActVec_smul], ?_⟩
  rintro ⟨W, hC2, hgrad⟩
  let e₀ : Vec3 := EuclideanSpace.single 0 1
  let e₁ : Vec3 := EuclideanSpace.single 1 1
  have h2grad : HasFDerivAt (fderiv ℝ (fun x : Vec3 ↦ W x e₁))
      (((2 : ℝ) • innerSL ℝ e₀).smulRight (innerSL ℝ e₁)) e₀ := by
    have hfn : fderiv ℝ (fun x : Vec3 ↦ W x e₁) = fun x : Vec3 ↦ (‖x‖ ^ 2) • innerSL ℝ e₁ := by
      ext x h; rw [show fderiv ℝ (fun y : Vec3 ↦ W y e₁) x = innerSL ℝ (‖x‖ ^ 2 • e₁) by
        simpa [g] using (hgrad x e₁).fderiv]
      simp [innerSL_apply_apply]
    rw [hfn]; exact (hasFDerivAt_norm_sq_vec3 e₀).smul_const (innerSL ℝ e₁)
  have hclairaut := ((hC2 e₁).contDiffAt (x := e₀)).isSymmSndFDerivAt (by simp) |>.eq e₀ e₁
  rw [h2grad.fderiv] at hclairaut
  simp only [ContinuousLinearMap.smulRight_apply, FunLike.coe_smul, Pi.smul_apply,
    innerSL_apply_apply, smul_eq_mul, e₀, e₁, EuclideanSpace.inner_single_right] at hclairaut
  norm_num [EuclideanSpace.single] at hclairaut

/-- **Counterexample 2 to Section 6 (`main.tex:606-607`)**:
for $\mathbf{C} = \mathrm{diag}(1, 2, 3)$ and $\mathbf{L} = \mathbf{a} \otimes \mathbf{a}$ with
unit preferred direction $\mathbf{a} = (1/3, 2/3, 2/3)$ ($\|\mathbf{a}\| = 1$), the smooth
$O(3)$-isotropic symmetric tensor function $\mathbf{S}(\mathbf{C}, \mathbf{L}) =
\mathbf{C}^2\mathbf{L} + \mathbf{L}\mathbf{C}^2$ does not belong to
$\mathrm{span}\{\mathbf{I}, \mathbf{C}, \mathbf{C}^2, \mathbf{L},
\mathbf{C}\mathbf{L} + \mathbf{L}\mathbf{C}\}$, and for every differentiable transversely
isotropic potential $W(\mathbf{C}, \mathbf{L}) = \hat{W}(I_1, \dots, I_5)$ there exists a
symmetric strain variation $\mathbf{H} \in \mathrm{Sym}$ on which
$2\,\partial W / \partial \mathbf{C}[\mathbf{H}] \ne
\mathbf{S}(\mathbf{C}, \mathbf{L}) : \mathbf{H}$. -/
theorem erratum_nonpotential_tensor_counterexample :
    let S : (Fin 0 → Tensor3) → (Fin 2 → Tensor3) → (Fin 0 → Vec3) → Tensor3 :=
      fun _ A _ ↦ A 0 * A 0 * A 1 + A 1 * (A 0 * A 0)
    let C₀ : Tensor3 := Matrix.diagonal ![1, 2, 3]
    let a₀ : Vec3 := WithLp.toLp 2 ![(1 / 3 : ℝ), (2 / 3 : ℝ), (2 / 3 : ℝ)]
    let L₀ : Tensor3 := dyad a₀ a₀
    ‖a₀‖ = 1 ∧
    IsIsotropicTensor S ∧
    (∀ dW : Fin 5 → ℝ,
      hyperelasticSecondPiolaKirchhoff dW C₀ L₀ ≠ S Fin.elim0 ![C₀, L₀] Fin.elim0) ∧
    (∀ (What : (Fin 5 → ℝ) → ℝ) (dW : Fin 5 → ℝ),
      HasFDerivAt What
        (∑ k : Fin 5, dW k • (ContinuousLinearMap.proj k : (Fin 5 → ℝ) →L[ℝ] ℝ))
        (transverseIsotropicInvariants C₀ L₀) →
      ∃ H : Tensor3, IsSymTensor H ∧
        2 * fderiv ℝ (fun X : Fin 3 → Fin 3 → ℝ ↦
            What (transverseIsotropicInvariants X L₀)) C₀ H ≠
          tensorInner (S Fin.elim0 ![C₀, L₀] Fin.elim0) H) := by
  intro S C₀ a₀ L₀
  have ha₀ : ‖a₀‖ = 1 := by
    rw [← sq_eq_sq₀ (norm_nonneg a₀) zero_le_one, ← real_inner_self_eq_norm_sq,
      EuclideanSpace.inner_eq_star_dotProduct, dotProduct]
    norm_num [a₀, Fin.sum_univ_three]
  have hS_ne : ∀ dW : Fin 5 → ℝ,
      hyperelasticSecondPiolaKirchhoff dW C₀ L₀ ≠ S Fin.elim0 ![C₀, L₀] Fin.elim0 := by
    intro dW heq
    have h01 := congr_fun (congr_fun heq 0) 1
    have h02 := congr_fun (congr_fun heq 0) 2
    have h12 := congr_fun (congr_fun heq 1) 2
    dsimp only [hyperelasticSecondPiolaKirchhoff, S, C₀, L₀, a₀] at h01 h02 h12
    simp only [dyad_apply, Matrix.add_apply, Matrix.smul_apply, Matrix.mul_apply,
      Matrix.diagonal_apply, Matrix.one_apply, smul_eq_mul, Fin.sum_univ_three,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
      Matrix.tail_cons, Fin.isValue, Fin.zero_eq_one_iff, Fin.one_eq_zero_iff,
      Fin.reduceEq, ↓reduceIte] at h01 h02 h12
    norm_num at h01 h02 h12
    linarith
  refine ⟨ha₀, ?_, hS_ne, ?_⟩
  · intro Q H A a
    have hQ : Q.1ᵀ * Q.1 = 1 := (Matrix.mem_orthogonalGroup_iff' (n := Fin 3) (R := ℝ)).1 Q.2
    have hQQ (X : Tensor3) : Q.1ᵀ * (Q.1 * X) = X := by rw [← Matrix.mul_assoc, hQ, Matrix.one_mul]
    simp only [S, orthActTensor_def, Matrix.mul_assoc, hQQ, Matrix.mul_add, Matrix.add_mul]
  · intro What dW hWhat
    have hC₀ : IsSymTensor C₀ := by rw [isSymTensor_iff_transpose]; simp [C₀]
    have hL₀ : IsSymTensor L₀ := isSymTensor_dyad_self a₀
    have hchain := (hyperelasticSecondPiolaKirchhoff_hasFDerivAt hWhat).2.2
    let S₀ := S Fin.elim0 ![C₀, L₀] Fin.elim0
    let G₀ := hyperelasticSecondPiolaKirchhoff dW C₀ L₀
    have hne : G₀ ≠ S₀ := hS_ne dW
    have hex : ∃ i j : Fin 3, G₀ i j ≠ S₀ i j := by
      by_contra hall; push Not at hall; exact hne (Matrix.ext fun i j ↦ hall i j)
    obtain ⟨i, j, hij⟩ := hex
    let H : Tensor3 := dyad (EuclideanSpace.single i 1) (EuclideanSpace.single j 1) +
      dyad (EuclideanSpace.single j 1) (EuclideanSpace.single i 1)
    have hH : IsSymTensor H := isSymTensor_dyad_add _ _
    have hS₀_sym : IsSymTensor S₀ := by
      rw [isSymTensor_iff_transpose]
      simp [S₀, S, Matrix.mul_assoc, hC₀.transpose_eq, hL₀.transpose_eq]; abel
    have hG₀_sym : IsSymTensor G₀ := by
      dsimp only [G₀, hyperelasticSecondPiolaKirchhoff]
      refine ((((isSymTensor_one.smul _).add (hC₀.smul _)).add ?_).add (hL₀.smul _)).add ?_
      · rw [isSymTensor_iff_transpose, Matrix.transpose_smul, Matrix.transpose_mul,
          hC₀.transpose_eq]
      · rw [isSymTensor_iff_transpose, Matrix.transpose_smul, Matrix.transpose_add,
          Matrix.transpose_mul, Matrix.transpose_mul, hC₀.transpose_eq, hL₀.transpose_eq, add_comm]
    refine ⟨H, hH, ?_⟩
    rw [hchain H hH]
    intro heq
    have hinner_diff : tensorInner (G₀ - S₀) H = 0 := by
      rw [tensorInner_def, Matrix.sub_mul, Matrix.trace_sub, ← tensorInner_def, ← tensorInner_def]
      linarith
    have hcalc : tensorInner (G₀ - S₀) H = 2 * (G₀ i j - S₀ i j) := by
      have hsym_diff : (G₀ - S₀) j i = (G₀ - S₀) i j := by
        have ht := congr_fun (congr_fun (by
          rw [Matrix.transpose_sub, hG₀_sym.transpose_eq, hS₀_sym.transpose_eq] :
          (G₀ - S₀)ᵀ = G₀ - S₀) i) j
        simpa only [Matrix.transpose_apply] using ht
      fin_cases i <;> fin_cases j <;>
        (simp [H, tensorInner_apply, dyad_apply, Fin.sum_univ_three] at *
         linarith)
    rw [hcalc] at hinner_diff
    exact hij (sub_eq_zero.1 (by linarith))

end Papers.arxiv_2207_09617
