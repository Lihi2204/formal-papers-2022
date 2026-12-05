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
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.InnerProductSpace.NormPow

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
- `isotropic_gradient_isIsotropicVector`: $O(3)$-equivariance of the gradient of an
  $O(3)$-invariant differentiable scalar function on $\mathbb{E}^3$.
- `symTensor_potential_spectral_formula`: Section 5.2 spectral derivative formula for
  $\partial W / \partial \mathbf{V}$.
- `nonsymTensor_potential_spectral_formula`: Section 5.3 SVD derivative formula for
  $\partial W / \partial \mathbf{F}$.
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

- `main.tex`, Section 5 (, lines 544–578),
  Appendix B (–, lines 647–670), Section 6
  (–, lines 579–608).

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

/-- **Section 5.1 & Appendix B** (, `main.tex:552-560, 650-670`):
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

/-- If a differentiable scalar function $W : \mathbb{E}^3 \to \mathbb{R}$ is $O(3)$-invariant
($W(Q \mathbf{a}) = W(\mathbf{a})$), then its gradient field $\nabla W$ is $O(3)$-equivariant
($\nabla W(Q \mathbf{a}) = Q \nabla W(\mathbf{a})$). -/
theorem isotropic_gradient_isIsotropicVector
    {W : Vec3 → ℝ} {gradW : Vec3 → Vec3}
    (hiso : ∀ (Q : Orth3) (a : Vec3), W (orthActVec Q a) = W a)
    (hW : ∀ a : Vec3, HasFDerivAt W (innerSL ℝ (gradW a)) a) :
    ∀ (Q : Orth3) (a : Vec3), gradW (orthActVec Q a) = orthActVec Q (gradW a) := by
  intro Q a
  let L : Vec3 →L[ℝ] Vec3 := (orthActLIE Q).toContinuousLinearEquiv.toContinuousLinearMap
  have hcomp : HasFDerivAt (fun x : Vec3 ↦ W (orthActVec Q x))
      ((innerSL ℝ (gradW (orthActVec Q a))).comp L) a :=
    (hW (orthActVec Q a)).comp a L.hasFDerivAt
  have hfun : (fun x : Vec3 ↦ W (orthActVec Q x)) = W := funext (hiso Q)
  rw [hfun] at hcomp
  have huniq := (hW a).unique hcomp
  apply ext_inner_right ℝ
  intro y
  let h : Vec3 := (orthActLIE Q).symm y
  have hy : orthActVec Q h = y := (orthActLIE Q).apply_symm_apply y
  have happ := congr_arg (fun F : Vec3 →L[ℝ] ℝ ↦ F h) huniq
  simp only [innerSL_apply_apply, ContinuousLinearMap.comp_apply] at happ
  have hL : L h = orthActVec Q h := rfl
  rw [hL, hy] at happ
  rw [← hy, inner_orthActVec Q (gradW a) h, hy]
  exact happ.symm

/-! ### 2. Section 5.2: Symmetric Tensor Potential Spectral Formula -/

/-- The continuous linear functional $\mathbf{H} \mapsto \mathbf{G} : \mathbf{H}$ on
$\mathrm{Lin}$. -/
noncomputable def tensorInnerCLM (G : Tensor3) : (Fin 3 → Fin 3 → ℝ) →L[ℝ] ℝ :=
  LinearMap.toContinuousLinearMap
    { toFun := fun H : Fin 3 → Fin 3 → ℝ ↦ tensorInner G H
      map_add' := fun A B ↦ tensorInner_add_right G A B
      map_smul' := fun c A ↦ by
        let B : Tensor3 := A
        exact (tensorInner_smul_right c G B).trans (by rfl) }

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
  have hcomp_v : ∀ i (c : Fin 3),
      HasDerivAt (fun t ↦ (v_t t i).ofLp c) ((v' i).ofLp c) 0 := by
    intro i c
    let evalC : Vec3 →L[ℝ] ℝ :=
      { toFun := fun x ↦ x.ofLp c
        map_add' := fun _ _ ↦ rfl
        map_smul' := fun _ _ ↦ rfl }
    exact evalC.hasFDerivAt.comp_hasDerivAt 0 (hdv i)
  have hcomp_u : ∀ i (c : Fin 3),
      HasDerivAt (fun t ↦ (u_t t i).ofLp c) ((u' i).ofLp c) 0 := by
    intro i c
    let evalC : Vec3 →L[ℝ] ℝ :=
      { toFun := fun x ↦ x.ofLp c
        map_add' := fun _ _ ↦ rfl
        map_smul' := fun _ _ ↦ rfl }
    exact evalC.hasFDerivAt.comp_hasDerivAt 0 (hdu i)
  have hterm : ∀ i : Fin 3,
      HasDerivAt
        (fun t ↦ lam_t t i * ((v_t t i).ofLp a * (u_t t i).ofLp b))
        (lam' i * ((v i).ofLp a * (u i).ofLp b) +
          lam i * ((v' i).ofLp a * (u i).ofLp b + (v i).ofLp a * (u' i).ofLp b)) 0 := by
    intro i
    have hprod := (hcomp_v i a).mul (hcomp_u i b)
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

/-- **Section 5.2** (, `main.tex:562-567`):
let $W : \mathrm{Lin} \to \mathbb{R}$ be differentiable at a symmetric tensor
$\mathbf{V} = \sum_{i=1}^3 \lambda_i v_i \otimes v_i$ with simple eigenvalues
($\lambda_i \ne \lambda_j$ for $i \ne j$) and symmetric gradient
$\mathbf{G} = \partial W / \partial \mathbf{V} \in \mathrm{Sym}$. If
$W(\sum_{i=1}^3 \tilde{\lambda}_i \tilde{v}_i \otimes \tilde{v}_i) =
  \hat{W}(\tilde{\lambda}, \tilde{v})$
on orthonormal frames with partial derivatives $d_\lambda(i) = \partial \hat{W}/\partial \lambda_i$
and $d_v(i) = \partial \hat{W}/\partial v_i$, and every symmetric perturbation
$\mathbf{V} + t\mathbf{H}$ admits differentiable spectral curves $(\lambda(t), v(t))$ through
$(\lambda, v)$, then
$$\mathbf{G} = \sum_{i=1}^3 d_\lambda(i) (v_i \otimes v_i) +
  \sum_{i < j} \frac{1}{2(\lambda_i - \lambda_j)}
    (d_v(i) \cdot v_j - d_v(j) \cdot v_i)(v_i \otimes v_j + v_j \otimes v_i).$$ -/
theorem symTensor_potential_spectral_formula
    {W : Tensor3 → ℝ} {What : (Fin 3 → ℝ) → (Fin 3 → Vec3) → ℝ}
    {V G : Tensor3} (hG : IsSymTensor G)
    (v : OrthonormalBasis (Fin 3) ℝ Vec3)
    (lam : Fin 3 → ℝ) (hsep : ∀ i j : Fin 3, i ≠ j → lam i ≠ lam j)
    (d_lam : Fin 3 → ℝ) (d_v : Fin 3 → Vec3)
    (hW : HasFDerivAt W (tensorInnerCLM G) V)
    (hWhat : HasFDerivAt (fun p : (Fin 3 → ℝ) × (Fin 3 → Vec3) ↦ What p.1 p.2)
      ((∑ i : Fin 3, d_lam i • ContinuousLinearMap.proj i).comp
          (ContinuousLinearMap.fst ℝ (Fin 3 → ℝ) (Fin 3 → Vec3)) +
        (∑ i : Fin 3, (innerSL ℝ (d_v i)).comp (ContinuousLinearMap.proj i)).comp
          (ContinuousLinearMap.snd ℝ (Fin 3 → ℝ) (Fin 3 → Vec3)))
      (lam, fun i ↦ v i))
    (hW_rep : ∀ (l : Fin 3 → ℝ) (e : Fin 3 → Vec3), Orthonormal ℝ e →
      W (∑ i : Fin 3, l i • dyad (e i) (e i)) = What l e)
    (hcurve : ∀ (H : Tensor3), IsSymTensor H →
      ∃ (lam_t : ℝ → Fin 3 → ℝ) (v_t : ℝ → Fin 3 → Vec3)
        (lam' : Fin 3 → ℝ) (v' : Fin 3 → Vec3),
        (∀ i, lam_t 0 i = lam i) ∧
        (∀ i, v_t 0 i = v i) ∧
        (∀ i, HasDerivAt (fun t ↦ lam_t t i) (lam' i) 0) ∧
        (∀ i, HasDerivAt (fun t ↦ v_t t i) (v' i) 0) ∧
        (∀ᶠ t in nhds (0 : ℝ), Orthonormal ℝ (v_t t)) ∧
        (∀ᶠ t in nhds (0 : ℝ),
          ∑ i : Fin 3, lam_t t i • dyad (v_t t i) (v_t t i) = V + t • H)) :
    G =
      ∑ i : Fin 3, d_lam i • dyad (v i) (v i) +
      ((⟪d_v 0, v 1⟫ - ⟪d_v 1, v 0⟫) / (2 * (lam 0 - lam 1))) •
        (dyad (v 0) (v 1) + dyad (v 1) (v 0)) +
      ((⟪d_v 0, v 2⟫ - ⟪d_v 2, v 0⟫) / (2 * (lam 0 - lam 2))) •
        (dyad (v 0) (v 2) + dyad (v 2) (v 0)) +
      ((⟪d_v 1, v 2⟫ - ⟪d_v 2, v 1⟫) / (2 * (lam 1 - lam 2))) •
        (dyad (v 1) (v 2) + dyad (v 2) (v 1)) := by
  have hfirst : ∀ (H : Tensor3), IsSymTensor H →
      tensorInner G H =
        ∑ i : Fin 3, d_lam i * tensorInner H (dyad (v i) (v i)) +
        ∑ i : Fin 3, ∑ j : Fin 3,
          (if i = j then (0 : ℝ) else
            (⟪d_v i, v j⟫ / (lam i - lam j)) * tensorInner H (dyad (v i) (v j))) := by
    intro H hH
    obtain ⟨lam_t, v_t, lam', v', hlam0, hv0, hdlam, hdv, horth, hvt⟩ := hcurve H hH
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
        fin_cases p <;> (norm_num [v.inner_eq_ite]; ring; left; trivial)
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
        have hnorm_p : ⟪v p, v p⟫ = 1 := by
          rw [real_inner_self_eq_norm_sq, hor.1 p, one_pow]
        have hnorm_q : ⟪v q, v q⟫ = 1 := by
          rw [real_inner_self_eq_norm_sq, hor.1 q, one_pow]
        have hskew2 : ⟪v p, v' q⟫ = -⟪v' p, v q⟫ := by
          have hs := hv_skew p q hpq
          linarith
        rw [hraw, hnorm_p, hnorm_q, hskew2]
        have hqp : ⟪v q, v' p⟫ = ⟪v' p, v q⟫ := real_inner_comm _ _
        rw [hqp]
        ring
      rw [hproj, mul_div_cancel_left₀ _ hden]
    let V0 : Fin 3 → Fin 3 → ℝ := V
    let H0 : Fin 3 → Fin 3 → ℝ := H
    let W0 : (Fin 3 → Fin 3 → ℝ) → ℝ := W
    let lineCLM : ℝ →L[ℝ] (Fin 3 → Fin 3 → ℝ) :=
      LinearMap.toContinuousLinearMap
        { toFun := fun t : ℝ ↦ t • H0
          map_add' := fun a b ↦ add_smul a b H0
          map_smul' := fun r a ↦ (smul_smul r a H0).symm }
    have hline : HasDerivAt (fun t : ℝ ↦ V0 + t • H0) H0 0 := by
      have h1 : HasDerivAt (fun t : ℝ ↦ t • H0) H0 0 := by
        have h1' : HasDerivAt (fun t : ℝ ↦ lineCLM t) (lineCLM 1) 0 :=
          lineCLM.hasFDerivAt.hasDerivAt
        change HasDerivAt (fun t : ℝ ↦ t • H0) ((1 : ℝ) • H0) 0 at h1'
        rwa [one_smul] at h1'
      have h2 := (hasDerivAt_const (0 : ℝ) V0).add h1
      rwa [zero_add] at h2
    have hW0 : HasFDerivAt W0 (tensorInnerCLM G) (V0 + (0 : ℝ) • H0) := by
      have heq0 : V0 + (0 : ℝ) • H0 = V0 := by
        simp [zero_smul, add_zero]
      rw [heq0]
      exact hW
    have hW_d : HasDerivAt (W0 ∘ fun t : ℝ ↦ V0 + t • H0) (tensorInnerCLM G H0) 0 :=
      hW0.comp_hasDerivAt 0 hline
    have hpair_d : HasDerivAt (fun t : ℝ ↦ (lam_t t, v_t t)) (lam', v') 0 := by
      have hd1 : HasDerivAt lam_t lam' 0 := by
        convert (hasFDerivAt_pi.2 fun i ↦ (hdlam i).hasFDerivAt).hasDerivAt using 1
        ext i; simp
      have hd2 : HasDerivAt v_t v' 0 := by
        convert (hasFDerivAt_pi.2 fun i ↦ (hdv i).hasFDerivAt).hasDerivAt using 1
        ext i; simp
      exact hd1.prodMk hd2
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
              (ContinuousLinearMap.snd ℝ (Fin 3 → ℝ) (Fin 3 → Vec3)))
            (lam', v') =
          ∑ i : Fin 3, d_lam i * lam' i + ∑ i : Fin 3, ⟪d_v i, v' i⟫ := by
        simp [ContinuousLinearMap.comp_apply, sum_apply, smul_apply,
          ContinuousLinearMap.proj_apply, innerSL_apply_apply, smul_eq_mul]
      exact hval ▸ hc
    have hev : (W0 ∘ fun t : ℝ ↦ V0 + t • H0) =ᶠ[nhds (0 : ℝ)]
        (fun t : ℝ ↦ What (lam_t t) (v_t t)) :=
      (horth.and hvt).mono fun t ⟨ho, hsum⟩ ↦ by
        change W (V + t • H) = What (lam_t t) (v_t t)
        rw [← hsum, hW_rep (lam_t t) (v_t t) ho]
    have hchain := (hW_d.congr_of_eventuallyEq hev.symm).unique hWhat_d
    change tensorInner G H = _ at hchain
    rw [hchain]
    congr 1
    · refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [hlam'_eq i]
    · refine Finset.sum_congr rfl fun i _ ↦ ?_
      have hv_exp : v' i = ∑ j : Fin 3, ⟪v' i, v j⟫ • v j := by
        simpa only [vecComp_def] using vec_eq_sum_vecComp v (v' i)
      conv_lhs => rw [hv_exp]
      rw [inner_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [inner_smul_right]
      by_cases hij : i = j
      · subst hij
        simp [hv_diag i]
      · rw [ite_eq_right_iff.2 (fun h ↦ absurd h hij), hv'_eq i j hij]
        ring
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
      refine Finset.sum_congr rfl fun i _ ↦ ?_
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
        tensorInner H (dyad (v j) (v i)) = tensorInner H (dyad (v i) (v j)) := by
      intro i j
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
  have hzero_inner : tensorInner (G - Grhs) (G - Grhs) = 0 := by
    have h1 := hinner_eq (G - Grhs) hdiff_sym
    have hsub : G - Grhs = G + (-1 : ℝ) • Grhs := by module
    rw [hsub] at h1 ⊢
    rw [tensorInner_add_left, tensorInner_smul_left]
    linarith
  rw [tensorInner_apply] at hzero_inner
  have hrow : ∀ i ∈ (Finset.univ : Finset (Fin 3)),
      ∑ j : Fin 3, (G - Grhs) i j * (G - Grhs) i j = 0 :=
    (Finset.sum_eq_zero_iff_of_nonneg fun i _ ↦ Finset.sum_nonneg fun j _ ↦
      mul_self_nonneg _).1 hzero_inner
  ext i j
  have hcol : ∀ k ∈ (Finset.univ : Finset (Fin 3)),
      (G - Grhs) i k * (G - Grhs) i k = 0 :=
    (Finset.sum_eq_zero_iff_of_nonneg fun k _ ↦ mul_self_nonneg _).1 (hrow i (Finset.mem_univ i))
  exact sub_eq_zero.1 (mul_self_eq_zero.1 (hcol j (Finset.mem_univ j)))

/-! ### 3. Section 5.3: Non-Symmetric Tensor Potential SVD Formula -/

/-- **Section 5.3** (`main.tex:568-578`):
let $W : \mathrm{Lin} \to \mathbb{R}$ be differentiable at a tensor
$\mathbf{F} = \sum_{i=1}^3 \lambda_i v_i \otimes u_i$ with distinct squared singular values
($\lambda_i^2 \ne \lambda_j^2$ for $i \ne j$) and gradient
$\mathbf{H} = \partial W / \partial \mathbf{F}$. If
$W(\sum_{i=1}^3 \tilde{\lambda}_i \tilde{v}_i \otimes \tilde{u}_i) =
  \hat{W}(\tilde{\lambda}, \tilde{v}, \tilde{u})$
on orthonormal frames with partial derivatives $d_\lambda(i)$, $d_v(i)$, and $d_u(i)$, and every
perturbation $\mathbf{F} + t\mathbf{E}$ admits differentiable SVD curves $(\lambda(t), v(t), u(t))$
through $(\lambda, v, u)$, then
$$\mathbf{H} = \sum_{i=1}^3 d_\lambda(i)(v_i \otimes u_i) +
  \sum_{i \ne j} \frac{\lambda_i(d_u(i)\cdot u_j - d_u(j)\cdot u_i) +
    \lambda_j(d_v(i)\cdot v_j - d_v(j)\cdot v_i)}{\lambda_i^2 - \lambda_j^2}(v_i \otimes u_j).$$ -/
theorem nonsymTensor_potential_spectral_formula
    {W : Tensor3 → ℝ} {What : (Fin 3 → ℝ) → (Fin 3 → Vec3) → (Fin 3 → Vec3) → ℝ}
    {F H : Tensor3}
    (v u : OrthonormalBasis (Fin 3) ℝ Vec3)
    (lam : Fin 3 → ℝ) (hsep : ∀ i j : Fin 3, i ≠ j → lam i ^ 2 ≠ lam j ^ 2)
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
      W (∑ i : Fin 3, l i • dyad (e₁ i) (e₂ i)) = What l e₁ e₂)
    (hcurve : ∀ E : Tensor3,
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
          ∑ i : Fin 3, lam_t t i • dyad (v_t t i) (u_t t i) = F + t • E)) :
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
      horth_v, horth_u, hft⟩ := hcurve E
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
      · rw [hlin1, hlin2]
        field_simp [hden]
        ring
      · rw [hlin1, hlin2]
        field_simp [hden]
        ring
    let F0 : Fin 3 → Fin 3 → ℝ := F
    let E0 : Fin 3 → Fin 3 → ℝ := E
    let W0 : (Fin 3 → Fin 3 → ℝ) → ℝ := W
    let lineCLM : ℝ →L[ℝ] (Fin 3 → Fin 3 → ℝ) :=
      LinearMap.toContinuousLinearMap
        { toFun := fun t : ℝ ↦ t • E0
          map_add' := fun a b ↦ add_smul a b E0
          map_smul' := fun r a ↦ (smul_smul r a E0).symm }
    have hline : HasDerivAt (fun t : ℝ ↦ F0 + t • E0) E0 0 := by
      have h1 : HasDerivAt (fun t : ℝ ↦ t • E0) E0 0 := by
        have h1' : HasDerivAt (fun t : ℝ ↦ lineCLM t) (lineCLM 1) 0 :=
          lineCLM.hasFDerivAt.hasDerivAt
        change HasDerivAt (fun t : ℝ ↦ t • E0) ((1 : ℝ) • E0) 0 at h1'
        rwa [one_smul] at h1'
      have h2 := (hasDerivAt_const (0 : ℝ) F0).add h1
      rwa [zero_add] at h2
    have hW0 : HasFDerivAt W0 (tensorInnerCLM H) (F0 + (0 : ℝ) • E0) := by
      have heq0 : F0 + (0 : ℝ) • E0 = F0 := by
        simp [zero_smul, add_zero]
      rw [heq0]
      exact hW
    have hW_d : HasDerivAt (W0 ∘ fun t : ℝ ↦ F0 + t • E0) (tensorInnerCLM H E0) 0 :=
      hW0.comp_hasDerivAt 0 hline
    have htriple_d :
        HasDerivAt (fun t : ℝ ↦ ((lam_t t, v_t t), u_t t)) ((lam', v'), u') 0 := by
      have hd1 : HasDerivAt lam_t lam' 0 := by
        convert (hasFDerivAt_pi.2 fun i ↦ (hdlam i).hasFDerivAt).hasDerivAt using 1
        ext i; simp
      have hd2 : HasDerivAt v_t v' 0 := by
        convert (hasFDerivAt_pi.2 fun i ↦ (hdv i).hasFDerivAt).hasDerivAt using 1
        ext i; simp
      have hd3 : HasDerivAt u_t u' 0 := by
        convert (hasFDerivAt_pi.2 fun i ↦ (hdu i).hasFDerivAt).hasDerivAt using 1
        ext i; simp
      exact (hd1.prodMk hd2).prodMk hd3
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
    have hev : (W0 ∘ fun t : ℝ ↦ F0 + t • E0) =ᶠ[nhds (0 : ℝ)]
        (fun t : ℝ ↦ What (lam_t t) (v_t t) (u_t t)) :=
      (horth_v.and (horth_u.and hft)).mono fun t ⟨hov, hou, hsum⟩ ↦ by
        change W (F + t • E) = What (lam_t t) (v_t t) (u_t t)
        rw [← hsum, hW_rep (lam_t t) (v_t t) (u_t t) hov hou]
    have hchain := (hW_d.congr_of_eventuallyEq hev.symm).unique hWhat_d
    change tensorInner H E = _ at hchain
    rw [hchain, add_assoc]
    congr 1
    · refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [hlam'_eq i]
    · rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      have hv_exp : v' i = ∑ j : Fin 3, ⟪v' i, v j⟫ • v j := by
        simpa only [vecComp_def] using vec_eq_sum_vecComp v (v' i)
      have hu_exp : u' i = ∑ j : Fin 3, ⟪u' i, u j⟫ • u j := by
        simpa only [vecComp_def] using vec_eq_sum_vecComp u (u' i)
      conv_lhs =>
        arg 1
        rw [hv_exp]
      conv_lhs =>
        arg 2
        rw [hu_exp]
      rw [inner_sum, inner_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [inner_smul_right, inner_smul_right]
      by_cases hij : i = j
      · subst hij
        simp [hv_diag i, hu_diag i]
      · obtain ⟨hvp, hup⟩ := hvu'_eq i j hij
        rw [ite_eq_right_iff.2 (fun h ↦ absurd h hij), hvp, hup]
        ring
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
    · rw [tensorInner_comm (dyad (v 0) (u 0)) E,
        tensorInner_comm (dyad (v 1) (u 1)) E,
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
      field_simp [h01, h02, h12]
      ring
  have hzero_inner : tensorInner (H - Hrhs) (H - Hrhs) = 0 := by
    have h1 := hinner_eq (H - Hrhs)
    have hsub : H - Hrhs = H + (-1 : ℝ) • Hrhs := by module
    rw [hsub] at h1 ⊢
    rw [tensorInner_add_left, tensorInner_smul_left]
    linarith
  rw [tensorInner_apply] at hzero_inner
  have hrow : ∀ i ∈ (Finset.univ : Finset (Fin 3)),
      ∑ j : Fin 3, (H - Hrhs) i j * (H - Hrhs) i j = 0 :=
    (Finset.sum_eq_zero_iff_of_nonneg fun i _ ↦ Finset.sum_nonneg fun j _ ↦
      mul_self_nonneg _).1 hzero_inner
  ext i j
  have hcol : ∀ k ∈ (Finset.univ : Finset (Fin 3)),
      (H - Hrhs) i k * (H - Hrhs) i k = 0 :=
    (Finset.sum_eq_zero_iff_of_nonneg fun k _ ↦ mul_self_nonneg _).1 (hrow i (Finset.mem_univ i))
  exact sub_eq_zero.1 (mul_self_eq_zero.1 (hcol j (Finset.mem_univ j)))

/-! ### 4. Section 6: Transversely Isotropic Hyperelasticity & Counterexamples -/

/-- The five classical invariants $I_1, \dots, I_5$ of a right Cauchy–Green tensor $\mathbf{C}$
and structural tensor $\mathbf{L} = \mathbf{a} \otimes \mathbf{a}$ (,
`main.tex:591`). -/
def transverseIsotropicInvariants (C L : Tensor3) : Fin 5 → ℝ
  | 0 => C.trace
  | 1 => (C * C).trace
  | 2 => (C * C * C).trace
  | 3 => (C * L).trace
  | 4 => (C * C * L).trace

/-- **Section 6** (, `main.tex:592-594`, corrected factor of $2$ on $I_5$):
the second Piola–Kirchhoff stress tensor $\mathbf{S} = 2\,\partial W / \partial \mathbf{C}$ for
a transversely isotropic hyperelastic energy $W(\mathbf{C}, \mathbf{L}) = \hat{W}(I_1,\dots,I_5)$
with $\mathbf{C}, \mathbf{L} \in \mathrm{Sym}$ is a linear combination of the five generators
$\{\mathbf{I}, \mathbf{C}, \mathbf{C}^2, \mathbf{L}, \mathbf{C}\mathbf{L} + \mathbf{L}\mathbf{C}\}$
and has zero coefficient along $\mathbf{C}^2\mathbf{L} + \mathbf{L}\mathbf{C}^2$. -/
def hyperelasticSecondPiolaKirchhoff (dW : Fin 5 → ℝ) (C L : Tensor3) : Tensor3 :=
  (2 * dW 0) • (1 : Tensor3) +
  (4 * dW 1) • C +
  (6 * dW 2) • (C * C) +
  (2 * dW 3) • L +
  (2 * dW 4) • (C * L + L * C)

/-- **Section 6 chain rule** (, `main.tex:591-594`):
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
  have h0 : HasFDerivAt (fun X : Fin 3 → Fin 3 → ℝ ↦ transverseIsotropicInvariants X L 0) d0 C := by
    have hs := HasFDerivAt.sum (u := Finset.univ)
      (A := fun (a : Fin 3) (X : Fin 3 → Fin 3 → ℝ) ↦ X a a) fun a _ ↦ hc a a
    have heq : (fun X : Fin 3 → Fin 3 → ℝ ↦ transverseIsotropicInvariants X L 0) =
        ∑ a : Fin 3, fun X : Fin 3 → Fin 3 → ℝ ↦ X a a := by
      ext X
      simp [transverseIsotropicInvariants, Matrix.trace, Matrix.diag]
    have hdeq : d0 = ∑ a : Fin 3, coordCLM a a := rfl
    exact heq ▸ hdeq ▸ hs
  have htr2 : ∀ A : Tensor3, (A * A).trace = ∑ a : Fin 3, ∑ b : Fin 3, A a b * A b a := by
    intro A
    simp [Matrix.trace, Matrix.diag, Matrix.mul_apply, Fin.sum_univ_three]
  have htr3 : ∀ A : Tensor3,
      (A * A * A).trace = ∑ a : Fin 3, ∑ b : Fin 3, ∑ c : Fin 3, A a b * A b c * A c a := by
    intro A
    simp [Matrix.trace, Matrix.diag, Matrix.mul_apply, Fin.sum_univ_three]
    ring
  have htrL : ∀ A : Tensor3, (A * L).trace = ∑ a : Fin 3, ∑ b : Fin 3, A a b * L b a := by
    intro A
    simp [Matrix.trace, Matrix.diag, Matrix.mul_apply, Fin.sum_univ_three]
  have htr2L : ∀ A : Tensor3,
      (A * A * L).trace = ∑ a : Fin 3, ∑ b : Fin 3, ∑ c : Fin 3, (A a b * A b c) * L c a := by
    intro A
    simp [Matrix.trace, Matrix.diag, Matrix.mul_apply, Fin.sum_univ_three]
    ring
  have h1 : HasFDerivAt (fun X : Fin 3 → Fin 3 → ℝ ↦ transverseIsotropicInvariants X L 1) d1 C := by
    have hs := HasFDerivAt.sum (u := Finset.univ)
      (A := fun (a : Fin 3) (X : Fin 3 → Fin 3 → ℝ) ↦ ∑ b : Fin 3, X a b * X b a) fun a _ ↦
        HasFDerivAt.sum (u := Finset.univ)
          (A := fun (b : Fin 3) (X : Fin 3 → Fin 3 → ℝ) ↦ X a b * X b a)
          fun b _ ↦ (hc a b).mul (hc b a)
    have heq : (fun X : Fin 3 → Fin 3 → ℝ ↦ transverseIsotropicInvariants X L 1) =
        ∑ a : Fin 3, fun X : Fin 3 → Fin 3 → ℝ ↦ ∑ b : Fin 3, X a b * X b a := by
      ext X
      dsimp only [transverseIsotropicInvariants, Matrix.cons_val_one, Matrix.cons_val_zero,
        Matrix.head_cons, Matrix.tail_cons]
      rw [Finset.sum_apply]
      exact htr2 X
    have hdeq : d1 = ∑ a : Fin 3, ∑ b : Fin 3,
        ((fun X : Fin 3 → Fin 3 → ℝ ↦ X a b) C • coordCLM b a +
          (fun X : Fin 3 → Fin 3 → ℝ ↦ X b a) C • coordCLM a b) :=
      rfl
    exact heq ▸ hdeq ▸ hs
  have h2 : HasFDerivAt (fun X : Fin 3 → Fin 3 → ℝ ↦ transverseIsotropicInvariants X L 2) d2 C := by
    have hs := HasFDerivAt.sum (u := Finset.univ)
      (A := fun (a : Fin 3) (X : Fin 3 → Fin 3 → ℝ) ↦
        ∑ b : Fin 3, ∑ c : Fin 3, X a b * X b c * X c a)
      fun a _ ↦ HasFDerivAt.sum (u := Finset.univ)
        (A := fun (b : Fin 3) (X : Fin 3 → Fin 3 → ℝ) ↦ ∑ c : Fin 3, X a b * X b c * X c a)
        fun b _ ↦ HasFDerivAt.sum (u := Finset.univ)
          (A := fun (c : Fin 3) (X : Fin 3 → Fin 3 → ℝ) ↦ X a b * X b c * X c a)
          fun c _ ↦ ((hc a b).mul (hc b c)).mul (hc c a)
    have heq : (fun X : Fin 3 → Fin 3 → ℝ ↦ transverseIsotropicInvariants X L 2) =
        ∑ a : Fin 3, fun X : Fin 3 → Fin 3 → ℝ ↦
          ∑ b : Fin 3, ∑ c : Fin 3, X a b * X b c * X c a := by
      ext X
      dsimp only [transverseIsotropicInvariants, Matrix.cons_val_two, Matrix.cons_val_one,
        Matrix.cons_val_zero, Matrix.head_cons, Matrix.tail_cons]
      rw [Finset.sum_apply]
      exact htr3 X
    have hdeq : d2 = ∑ a : Fin 3, ∑ b : Fin 3, ∑ c : Fin 3,
        (((fun X : Fin 3 → Fin 3 → ℝ ↦ X a b) * fun X : Fin 3 → Fin 3 → ℝ ↦ X b c) C •
            coordCLM c a +
          (fun X : Fin 3 → Fin 3 → ℝ ↦ X c a) C •
            ((fun X : Fin 3 → Fin 3 → ℝ ↦ X a b) C • coordCLM b c +
              (fun X : Fin 3 → Fin 3 → ℝ ↦ X b c) C • coordCLM a b)) := rfl
    exact heq ▸ hdeq ▸ hs
  have h3 : HasFDerivAt (fun X : Fin 3 → Fin 3 → ℝ ↦ transverseIsotropicInvariants X L 3) d3 C := by
    have hs := HasFDerivAt.sum (u := Finset.univ)
      (A := fun (a : Fin 3) (X : Fin 3 → Fin 3 → ℝ) ↦ ∑ b : Fin 3, X a b * L b a) fun a _ ↦
        HasFDerivAt.sum (u := Finset.univ)
          (A := fun (b : Fin 3) (X : Fin 3 → Fin 3 → ℝ) ↦ X a b * L b a)
          fun b _ ↦ (hc a b).mul_const (L b a)
    have heq : (fun X : Fin 3 → Fin 3 → ℝ ↦ transverseIsotropicInvariants X L 3) =
        ∑ a : Fin 3, fun X : Fin 3 → Fin 3 → ℝ ↦ ∑ b : Fin 3, X a b * L b a := by
      ext X
      dsimp only [transverseIsotropicInvariants, Matrix.cons_val_three, Matrix.cons_val_two,
        Matrix.cons_val_one, Matrix.cons_val_zero, Matrix.head_cons, Matrix.tail_cons]
      rw [Finset.sum_apply]
      exact htrL X
    have hdeq : d3 = ∑ a : Fin 3, ∑ b : Fin 3, L b a • coordCLM a b := rfl
    exact heq ▸ hdeq ▸ hs
  have h4 : HasFDerivAt (fun X : Fin 3 → Fin 3 → ℝ ↦ transverseIsotropicInvariants X L 4) d4 C := by
    have hs := HasFDerivAt.sum (u := Finset.univ)
      (A := fun (a : Fin 3) (X : Fin 3 → Fin 3 → ℝ) ↦
        ∑ b : Fin 3, ∑ c : Fin 3, (X a b * X b c) * L c a)
      fun a _ ↦ HasFDerivAt.sum (u := Finset.univ)
        (A := fun (b : Fin 3) (X : Fin 3 → Fin 3 → ℝ) ↦ ∑ c : Fin 3, (X a b * X b c) * L c a)
        fun b _ ↦ HasFDerivAt.sum (u := Finset.univ)
          (A := fun (c : Fin 3) (X : Fin 3 → Fin 3 → ℝ) ↦ (X a b * X b c) * L c a)
          fun c _ ↦ ((hc a b).mul (hc b c)).mul_const (L c a)
    have heq : (fun X : Fin 3 → Fin 3 → ℝ ↦ transverseIsotropicInvariants X L 4) =
        ∑ a : Fin 3, fun X : Fin 3 → Fin 3 → ℝ ↦
          ∑ b : Fin 3, ∑ c : Fin 3, (X a b * X b c) * L c a := by
      ext X
      dsimp only [transverseIsotropicInvariants, Matrix.cons_val_four, Matrix.cons_val_three,
        Matrix.cons_val_two, Matrix.cons_val_one, Matrix.cons_val_zero, Matrix.head_cons,
        Matrix.tail_cons]
      rw [Finset.sum_apply]
      exact htr2L X
    have hdeq : d4 = ∑ a : Fin 3, ∑ b : Fin 3, ∑ c : Fin 3,
        L c a • ((fun X : Fin 3 → Fin 3 → ℝ ↦ X a b) C • coordCLM b c +
          (fun X : Fin 3 → Fin 3 → ℝ ↦ X b c) C • coordCLM a b) := rfl
    exact heq ▸ hdeq ▸ hs
  have hinv_d : HasFDerivAt (fun X : Fin 3 → Fin 3 → ℝ ↦ transverseIsotropicInvariants X L)
      (ContinuousLinearMap.pi (![d0, d1, d2, d3, d4] : Fin 5 → (Fin 3 → Fin 3 → ℝ) →L[ℝ] ℝ)) C :=
    hasFDerivAt_pi.2 fun (k : Fin 5) ↦ by
      fin_cases k
      · exact h0
      · exact h1
      · exact h2
      · exact h3
      · exact h4
  have hcomp : HasFDerivAt (fun X : Fin 3 → Fin 3 → ℝ ↦ What (transverseIsotropicInvariants X L))
      ((∑ k : Fin 5, dW k • (ContinuousLinearMap.proj k : (Fin 5 → ℝ) →L[ℝ] ℝ)).comp
        (ContinuousLinearMap.pi (![d0, d1, d2, d3, d4] : Fin 5 → (Fin 3 → Fin 3 → ℝ) →L[ℝ] ℝ)))
      C :=
    HasFDerivAt.comp (E := Fin 3 → Fin 3 → ℝ) (C : Fin 3 → Fin 3 → ℝ) hWhat hinv_d
  have hfd_eval : ∀ H : Tensor3,
      fderiv ℝ (fun X : Fin 3 → Fin 3 → ℝ ↦ What (transverseIsotropicInvariants X L)) C H =
        dW 0 * H.trace +
        dW 1 * (C * H + H * C).trace +
        dW 2 * ((C * H + H * C) * C + C * C * H).trace +
        dW 3 * (H * L).trace +
        dW 4 * ((C * H + H * C) * L).trace := by
    intro H
    let H0 : Fin 3 → Fin 3 → ℝ := H
    have hd0_H : d0 H0 = ∑ a : Fin 3, H a a := rfl
    have hd1_H : d1 H0 = ∑ a : Fin 3, ∑ b : Fin 3, (C a b * H b a + C b a * H a b) := rfl
    have hd2_H : d2 H0 = ∑ a : Fin 3, ∑ b : Fin 3, ∑ c : Fin 3,
        ((C a b * C b c) * H c a + C c a * (C a b * H b c + C b c * H a b)) := rfl
    have hd3_H : d3 H0 = ∑ a : Fin 3, ∑ b : Fin 3, L b a * H a b := rfl
    have hd4_H : d4 H0 = ∑ a : Fin 3, ∑ b : Fin 3, ∑ c : Fin 3,
        L c a * (C a b * H b c + C b c * H a b) := rfl
    have hcomp_H :
        ((∑ k : Fin 5, dW k • (ContinuousLinearMap.proj k : (Fin 5 → ℝ) →L[ℝ] ℝ)).comp
            (ContinuousLinearMap.pi
              (![d0, d1, d2, d3, d4] : Fin 5 → (Fin 3 → Fin 3 → ℝ) →L[ℝ] ℝ)))
          H0 =
        dW 0 * d0 H0 + dW 1 * d1 H0 + dW 2 * d2 H0 + dW 3 * d3 H0 + dW 4 * d4 H0 := by
      simp [Fin.sum_univ_five, smul_apply, add_apply]
    change fderiv ℝ (fun X : Fin 3 → Fin 3 → ℝ ↦ What (transverseIsotropicInvariants X L)) C H0 = _
    rw [hcomp.fderiv, hcomp_H, hd0_H, hd1_H, hd2_H, hd3_H, hd4_H]
    simp [Matrix.trace, Matrix.diag, Matrix.add_apply, Matrix.mul_apply,
      Fin.sum_univ_three]
    ring
  refine ⟨hcomp.differentiableAt, hfd_eval, fun H hH ↦ ?_⟩
  rw [hfd_eval H]
  simp only [hyperelasticSecondPiolaKirchhoff, tensorInner_def, hH.transpose_eq,
    mul_add, add_mul, Matrix.smul_mul, Matrix.one_mul, Matrix.trace_add, Matrix.trace_smul,
    smul_eq_mul, Matrix.mul_assoc]
  have hCH : (H * C).trace = (C * H).trace := Matrix.trace_mul_comm H C
  have hCHC : (C * (H * C)).trace = (C * (C * H)).trace := by
    rw [← Matrix.mul_assoc, Matrix.trace_mul_comm (C * H) C]
  have hHCC : (H * (C * C)).trace = (C * (C * H)).trace := by
    rw [Matrix.trace_mul_comm H (C * C), Matrix.mul_assoc]
  have hHL : (L * H).trace = (H * L).trace := Matrix.trace_mul_comm L H
  have hCHL : (C * (H * L)).trace = (L * (C * H)).trace := by
    rw [← Matrix.mul_assoc, Matrix.trace_mul_comm (C * H) L]
  have hHCL : (H * (C * L)).trace = (C * (L * H)).trace := by
    rw [Matrix.trace_mul_comm H (C * L), Matrix.mul_assoc]
  rw [hCH, hCHC, hHCC, hHL, hCHL, hHCL]
  ring

private lemma mul_dyad_left_eq {C : Tensor3} {v : OrthonormalBasis (Fin 3) ℝ Vec3}
    {lam : Fin 3 → ℝ} (hC : IsEigenframe C v lam) (i j : Fin 3) :
    C * dyad (v i) (v j) = lam i • dyad (v i) (v j) := by
  ext a b
  have hmul : (C * dyad (v i) (v j)) a b = (C *ᵥ (v i).ofLp) a * (v j).ofLp b := by
    rw [Matrix.mul_apply, Matrix.mulVec, dotProduct, Finset.sum_mul]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    rw [dyad_apply, mul_assoc]
  rw [Matrix.smul_apply, smul_eq_mul, hmul, hC i]
  simp only [Pi.smul_apply, smul_eq_mul, dyad_apply]
  ring

private lemma mul_dyad_right_eq {C : Tensor3} {v : OrthonormalBasis (Fin 3) ℝ Vec3}
    {lam : Fin 3 → ℝ} (hC : IsEigenframe C v lam) (hCsym : IsSymTensor C) (i j : Fin 3) :
    dyad (v i) (v j) * C = lam j • dyad (v i) (v j) := by
  have hL := mul_dyad_left_eq hC j i
  have hT := congrArg Matrix.transpose hL
  rw [Matrix.transpose_mul, hCsym.transpose_eq, dyad_transpose, Matrix.transpose_smul,
    dyad_transpose] at hT
  exact hT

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
    have hCd := hC.spectral_decomp
    calc
      C * C = C * ∑ i : Fin 3, lam i • dyad (v i) (v i) := by rw [← hCd]
      _ = ∑ i : Fin 3, lam i • (C * dyad (v i) (v i)) := by
          rw [Matrix.mul_sum]
          refine Finset.sum_congr rfl fun i _ ↦ Matrix.mul_smul _ _ _
      _ = ∑ i : Fin 3, (lam i ^ 2) • dyad (v i) (v i) := by
          refine Finset.sum_congr rfl fun i _ ↦ ?_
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
      C * dyad (v i) (v j) + dyad (v i) (v j) * C = (lam i + lam j) • dyad (v i) (v j) := by
    intro i j
    rw [mul_dyad_left_eq hC i j, mul_dyad_right_eq hC hCsym i j, add_smul]
  have hCCL_term : ∀ i j : Fin 3,
      C * C * dyad (v i) (v j) + dyad (v i) (v j) * (C * C) =
        (lam i ^ 2 + lam j ^ 2) • dyad (v i) (v j) := by
    intro i j
    have hL2 : C * C * dyad (v i) (v j) = (lam i ^ 2) • dyad (v i) (v j) := by
      rw [Matrix.mul_assoc, mul_dyad_left_eq hC i j, Matrix.mul_smul,
        mul_dyad_left_eq hC i j, smul_smul, sq]
    have hR2 : dyad (v i) (v j) * (C * C) = (lam j ^ 2) • dyad (v i) (v j) := by
      rw [← Matrix.mul_assoc, mul_dyad_right_eq hC hCsym i j, Matrix.smul_mul,
        mul_dyad_right_eq hC hCsym i j, smul_smul, sq]
    rw [hL2, hR2, add_smul]
  refine ⟨(sum_orthonormalBasis_dyad v).symm, hC.spectral_decomp, hCC, hL_exp, ?_, ?_⟩
  · conv_lhs => rw [hL_exp]
    simp only [Fin.sum_univ_three, mul_add, add_mul, Matrix.mul_smul, Matrix.smul_mul]
    have h00 := hCL_term 0 0; have h11 := hCL_term 1 1; have h22 := hCL_term 2 2
    have h01 := hCL_term 0 1; have h10 := hCL_term 1 0
    have h02 := hCL_term 0 2; have h20 := hCL_term 2 0
    have h12 := hCL_term 1 2; have h21 := hCL_term 2 1
    calc
      _ = tensorComp v L 0 0 • (C * dyad (v 0) (v 0) + dyad (v 0) (v 0) * C) +
          tensorComp v L 1 1 • (C * dyad (v 1) (v 1) + dyad (v 1) (v 1) * C) +
          tensorComp v L 2 2 • (C * dyad (v 2) (v 2) + dyad (v 2) (v 2) * C) +
          tensorComp v L 0 1 • ((C * dyad (v 0) (v 1) + dyad (v 0) (v 1) * C) +
            (C * dyad (v 1) (v 0) + dyad (v 1) (v 0) * C)) +
          tensorComp v L 0 2 • ((C * dyad (v 0) (v 2) + dyad (v 0) (v 2) * C) +
            (C * dyad (v 2) (v 0) + dyad (v 2) (v 0) * C)) +
          tensorComp v L 1 2 • ((C * dyad (v 1) (v 2) + dyad (v 1) (v 2) * C) +
            (C * dyad (v 2) (v 1) + dyad (v 2) (v 1) * C)) := by module
      _ = _ := by
          rw [h00, h11, h22, h01, h10, h02, h20, h12, h21]
          module
  · conv_lhs => rw [hL_exp]
    simp only [Fin.sum_univ_three, mul_add, add_mul, Matrix.mul_smul, Matrix.smul_mul]
    have h00 := hCCL_term 0 0; have h11 := hCCL_term 1 1; have h22 := hCCL_term 2 2
    have h01 := hCCL_term 0 1; have h10 := hCCL_term 1 0
    have h02 := hCCL_term 0 2; have h20 := hCCL_term 2 0
    have h12 := hCCL_term 1 2; have h21 := hCCL_term 2 1
    calc
      _ = tensorComp v L 0 0 • (C * C * dyad (v 0) (v 0) + dyad (v 0) (v 0) * (C * C)) +
          tensorComp v L 1 1 • (C * C * dyad (v 1) (v 1) + dyad (v 1) (v 1) * (C * C)) +
          tensorComp v L 2 2 • (C * C * dyad (v 2) (v 2) + dyad (v 2) (v 2) * (C * C)) +
          tensorComp v L 0 1 • ((C * C * dyad (v 0) (v 1) + dyad (v 0) (v 1) * (C * C)) +
            (C * C * dyad (v 1) (v 0) + dyad (v 1) (v 0) * (C * C))) +
          tensorComp v L 0 2 • ((C * C * dyad (v 0) (v 2) + dyad (v 0) (v 2) * (C * C)) +
            (C * C * dyad (v 2) (v 0) + dyad (v 2) (v 0) * (C * C))) +
          tensorComp v L 1 2 • ((C * C * dyad (v 1) (v 2) + dyad (v 1) (v 2) * (C * C)) +
            (C * C * dyad (v 2) (v 1) + dyad (v 2) (v 1) * (C * C))) := by module
      _ = _ := by
          rw [h00, h11, h22, h01, h10, h02, h20, h12, h21]
          module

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
  refine ⟨?_, ?_⟩
  · intro Q H A a
    simp only [g, norm_orthActVec, orthActVec_smul]
  · rintro ⟨W, hC2, hgrad⟩
    let e₀ : Vec3 := EuclideanSpace.single 0 1
    let e₁ : Vec3 := EuclideanSpace.single 1 1
    have hgrad_eq : ∀ a₁ : Vec3,
        fderiv ℝ (fun x : Vec3 ↦ W x e₁) a₁ = innerSL ℝ (‖a₁‖ ^ 2 • e₁) := by
      intro a₁
      simpa [g] using (hgrad a₁ e₁).fderiv
    have h2grad : HasFDerivAt (fderiv ℝ (fun x : Vec3 ↦ W x e₁))
        (((2 : ℝ) • innerSL ℝ e₀).smulRight (innerSL ℝ e₁)) e₀ := by
      have hfn : fderiv ℝ (fun x : Vec3 ↦ W x e₁) =
          fun x : Vec3 ↦ (‖x‖ ^ 2) • innerSL ℝ e₁ := by
        ext x h
        rw [hgrad_eq x]
        simp [innerSL_apply_apply]
      rw [hfn]
      exact (hasFDerivAt_norm_sq_vec3 e₀).smul_const (innerSL ℝ e₁)
    have hsymm := ((hC2 e₁).contDiffAt (x := e₀)).isSymmSndFDerivAt (by simp)
    have hclairaut := hsymm.eq e₀ e₁
    rw [h2grad.fderiv] at hclairaut
    simp only [ContinuousLinearMap.smulRight_apply, FunLike.coe_smul,
      Pi.smul_apply, innerSL_apply_apply, smul_eq_mul, e₀, e₁,
      EuclideanSpace.inner_single_right] at hclairaut
    norm_num [EuclideanSpace.single] at hclairaut

/-- **Counterexample 2 to Section 6 (`main.tex:606-607`)**:
for $\mathbf{C} = \mathrm{diag}(1, 2, 3)$ and $\mathbf{L} = \mathbf{a} \otimes \mathbf{a}$ with
$\mathbf{a} = (1, 1, 1)$, the smooth $O(3)$-isotropic symmetric tensor function
$\mathbf{S}(\mathbf{C}, \mathbf{L}) = \mathbf{C}^2\mathbf{L} + \mathbf{L}\mathbf{C}^2$ does not
belong to $\mathrm{span}\{\mathbf{I}, \mathbf{C}, \mathbf{C}^2, \mathbf{L},
\mathbf{C}\mathbf{L} + \mathbf{L}\mathbf{C}\}$, and for every differentiable transversely
isotropic potential $W(\mathbf{C}, \mathbf{L}) = \hat{W}(I_1, \dots, I_5)$ there exists a
symmetric strain variation $\mathbf{H} \in \mathrm{Sym}$ on which
$2\,\partial W / \partial \mathbf{C}[\mathbf{H}] \ne
\mathbf{S}(\mathbf{C}, \mathbf{L}) : \mathbf{H}$. -/
theorem erratum_nonpotential_tensor_counterexample :
    let S : (Fin 0 → Tensor3) → (Fin 2 → Tensor3) → (Fin 0 → Vec3) → Tensor3 :=
      fun _ A _ ↦ A 0 * A 0 * A 1 + A 1 * (A 0 * A 0)
    let C₀ : Tensor3 := Matrix.diagonal ![1, 2, 3]
    let a₀ : Vec3 := WithLp.toLp 2 ![1, 1, 1]
    let L₀ : Tensor3 := dyad a₀ a₀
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
  refine ⟨?_, hS_ne, ?_⟩
  · intro Q H A a
    have hQ : Q.1ᵀ * Q.1 = 1 :=
      (Matrix.mem_orthogonalGroup_iff' (n := Fin 3) (R := ℝ)).1 Q.2
    simp only [S, orthActTensor_def, Matrix.mul_assoc]
    have h1 : Q.1 * (A 0 * (Q.1ᵀ * (Q.1 * (A 0 * (Q.1ᵀ * (Q.1 * (A 1 * Q.1ᵀ))))))) =
        Q.1 * (A 0 * (A 0 * (A 1 * Q.1ᵀ))) := by
      calc
        Q.1 * (A 0 * (Q.1ᵀ * (Q.1 * (A 0 * (Q.1ᵀ * (Q.1 * (A 1 * Q.1ᵀ)))))))
          = Q.1 * (A 0 * ((Q.1ᵀ * Q.1) * (A 0 * ((Q.1ᵀ * Q.1) * (A 1 * Q.1ᵀ))))) := by
            simp only [Matrix.mul_assoc]
        _ = Q.1 * (A 0 * (A 0 * (A 1 * Q.1ᵀ))) := by
            rw [hQ]
            simp only [Matrix.one_mul]
    have h2 : Q.1 * (A 1 * (Q.1ᵀ * (Q.1 * (A 0 * (Q.1ᵀ * (Q.1 * (A 0 * Q.1ᵀ))))))) =
        Q.1 * (A 1 * (A 0 * (A 0 * Q.1ᵀ))) := by
      calc
        Q.1 * (A 1 * (Q.1ᵀ * (Q.1 * (A 0 * (Q.1ᵀ * (Q.1 * (A 0 * Q.1ᵀ)))))))
          = Q.1 * (A 1 * ((Q.1ᵀ * Q.1) * (A 0 * ((Q.1ᵀ * Q.1) * (A 0 * Q.1ᵀ))))) := by
            simp only [Matrix.mul_assoc]
        _ = Q.1 * (A 1 * (A 0 * (A 0 * Q.1ᵀ))) := by
            rw [hQ]
            simp only [Matrix.one_mul]
    rw [h1, h2]
    simp only [Matrix.mul_assoc, mul_add, add_mul]
  · intro What dW hWhat
    have hC₀ : IsSymTensor C₀ := by
      rw [isSymTensor_iff_transpose]
      ext a b
      simp only [C₀, Matrix.transpose_apply, Matrix.diagonal_apply]
      split_ifs with h₁ h₂ h₃
      · subst h₁; rfl
      · exact absurd h₁.symm h₂
      · exact absurd h₃.symm h₁
      · rfl
    have hL₀ : IsSymTensor L₀ := isSymTensor_dyad_self a₀
    have hchain := (hyperelasticSecondPiolaKirchhoff_hasFDerivAt hWhat).2.2
    let S₀ := S Fin.elim0 ![C₀, L₀] Fin.elim0
    let G₀ := hyperelasticSecondPiolaKirchhoff dW C₀ L₀
    have hne : G₀ ≠ S₀ := hS_ne dW
    have hex : ∃ i j : Fin 3, G₀ i j ≠ S₀ i j := by
      by_contra hall
      push Not at hall
      exact hne (Matrix.ext fun i j ↦ hall i j)
    obtain ⟨i, j, hij⟩ := hex
    let H : Tensor3 := dyad (EuclideanSpace.single i 1) (EuclideanSpace.single j 1) +
      dyad (EuclideanSpace.single j 1) (EuclideanSpace.single i 1)
    have hH : IsSymTensor H := isSymTensor_dyad_add _ _
    have hS₀_sym : IsSymTensor S₀ := by
      rw [isSymTensor_iff_transpose]
      dsimp only [S₀, S]
      simp only [Matrix.transpose_add, Matrix.transpose_mul, Matrix.mul_assoc,
        Matrix.cons_val_zero, Matrix.cons_val_one]
      rw [hC₀.transpose_eq, hL₀.transpose_eq]
      abel
    have hG₀_sym : IsSymTensor G₀ := by
      dsimp only [G₀, hyperelasticSecondPiolaKirchhoff]
      refine ((((isSymTensor_one.smul _).add (hC₀.smul _)).add ?_).add (hL₀.smul _)).add ?_
      · rw [isSymTensor_iff_transpose, Matrix.transpose_smul, Matrix.transpose_mul,
          hC₀.transpose_eq]
      · rw [isSymTensor_iff_transpose, Matrix.transpose_smul, Matrix.transpose_add,
          Matrix.transpose_mul, Matrix.transpose_mul, hC₀.transpose_eq, hL₀.transpose_eq,
          add_comm]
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
