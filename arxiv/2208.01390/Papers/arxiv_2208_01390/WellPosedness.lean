module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xue-Cheng Tai, Ragnar Winther, Xiaodi
   Zhang, Weiying Zheng, "A Uniform Preconditioner for a Newton Algorithm for Total Variation
   Minimization and Minimum-Surface Problems", arXiv:2208.01390,
   https://arxiv.org/abs/2208.01390, DOI: https://doi.org/10.1137/22m1512776. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2208_01390.FiniteElement
public import PaperLib.NumericalAnalysis.FiniteElement.SaddlePoint.Brezzi
public import Mathlib.Analysis.InnerProductSpace.ProdL2

/-!
# Well-Posedness of the Linearized Discrete Saddle-Point System

Section 4 (`\label{sec:wellposed}`, `ROF20211230.tex`, lines 408--525) of
Tai--Winther--Zhang--Zheng (`arXiv:2208.01390v1`), under standard Lean axioms.

## Source correspondence

* `\eqref{eq:inner}`--`\eqref{eq:nrom}` (lines 421--434): `EllipticWeight`,
  `newtonEllipticWeight`, `picardEllipticWeight`, `WeightedFluxSpace`, `WeightedPotentialSpace`,
  `WeightedMultiplierSpace`, `WeightedPrimalSpace`, `WeightedDiscreteSpace`,
  `NewtonWeightedSpace`, `inner_weightedDiscreteSpace_eq`, `norm_sq_weightedDiscreteSpace_eq`.
* Boundedness (`\label{lem:bound}`, lines 438--450): `weightedSaddleOp_apply_le`,
  `norm_weightedSaddleOp_le`, `discreteSaddleOp_apply_le`.
* Kernel $Z_h$ and coercivity (`\label{lem:cor}`, lines 452--484): `discreteKernelSubspace`,
  `mem_discreteKernelSubspace_iff_gradient_eq`, `weightedPrimalForm_coercive_on_kernel`,
  `weightedSaddleOp_coercive_on_kernel`, `discreteSaddleOp_coercive_on_kernel`.
* Inf--sup (`\label{lem:inf-sup}`, lines 485--505): `weightedConstraintForm_infSup`,
  `weightedSaddleOp_infSup_sSup`, `discreteSaddleOp_infSup_sSup`.
* Well-posedness (`\label{thm:wellposed}`, lines 508--515) & `\eqref{eq:A_cons}` (lines 517--525):
  `weightedSaddleEquiv`, `discreteSaddleEquiv`, `existsUnique_solvesDiscreteNewtonStep`,
  `saddleUpperBound`, `saddleLowerBound`, `norm_weightedSaddleEquiv_le`,
  `norm_weightedSaddleEquiv_symm_le`, `norm_discreteSaddleEquiv_le`,
  `norm_discreteSaddleEquiv_symm_le`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2208_01390

open MeasureTheory TopologicalSpace Set
open scoped ENNReal InnerProductSpace RealInnerProductSpace

section EllipticWeight

local notation "Euc(" d ")" => EuclideanSpace ℝ (Fin d)

/-- Symmetric uniformly elliptic piecewise-constant operator weight on $\mathbb{R}^d$. -/
structure EllipticWeight {d : ℕ} (Ω : Opens (Euc(d)))
    (mesh : Finset (Affine.Simplex ℝ (Euc(d)) d)) where
  /-- Pointwise symmetric positive-definite linear operator field on $\mathbb{R}^d$. -/
  op : Euc(d) → (Euc(d) →L[ℝ] Euc(d))
  /-- Pointwise inverse operator field on $\mathbb{R}^d$. -/
  invOp : Euc(d) → (Euc(d) →L[ℝ] Euc(d))
  /-- Uniform lower ellipticity constant on $\Omega$. -/
  cLow : ℝ
  /-- Uniform upper spectral bound on $\Omega$. -/
  cHigh : ℝ
  /-- Strict positivity of `cLow`. -/
  cLow_pos : 0 < cLow
  /-- Strict positivity of `cHigh`. -/
  cHigh_pos : 0 < cHigh
  /-- Pointwise Euclidean symmetry of `op`. -/
  symm : ∀ x u v, ⟪op x u, v⟫_ℝ = ⟪u, op x v⟫_ℝ
  /-- Pointwise left inverse `invOp x (op x u) = u`. -/
  inv_left : ∀ x u, invOp x (op x u) = u
  /-- Pointwise right inverse `op x (invOp x u) = u`. -/
  inv_right : ∀ x u, op x (invOp x u) = u
  /-- Almost-everywhere uniform quadratic bounds on $\Omega$. -/
  quad_bounds_ae : ∀ᵐ x ∂(volume.restrict (Ω : Set (Euc(d)))), ∀ ξ,
    cLow * ‖ξ‖ ^ 2 ≤ ⟪op x ξ, ξ⟫_ℝ ∧ ⟪op x ξ, ξ⟫_ℝ ≤ cHigh * ‖ξ‖ ^ 2
  /-- Almost-everywhere strong measurability of `x ↦ op x (p x)` on $\mathbf{L}^2(\Omega)$. -/
  aestronglyMeasurable_op : ∀ p : Lp (Euc(d)) 2 (volume.restrict (Ω : Set (Euc(d)))),
    AEStronglyMeasurable (fun x ↦ op x (p x)) (volume.restrict (Ω : Set (Euc(d))))
  /-- Almost-everywhere strong measurability of `x ↦ invOp x (p x)` on $\mathbf{L}^2(\Omega)$. -/
  aestronglyMeasurable_invOp : ∀ p : Lp (Euc(d)) 2 (volume.restrict (Ω : Set (Euc(d)))),
    AEStronglyMeasurable (fun x ↦ invOp x (p x)) (volume.restrict (Ω : Set (Euc(d))))
  /-- Elementwise a.e. constancy of `invOp` on each simplex interior intersected with $\Omega$. -/
  piecewiseConst_invOp : ∀ T ∈ mesh, ∃ A : Euc(d) →L[ℝ] Euc(d),
    ∀ᵐ x ∂(volume.restrict (T.interior ∩ (Ω : Set (Euc(d))))), invOp x = A

end EllipticWeight

variable {d : ℕ} {Ω : Opens (EuclideanSpace ℝ (Fin d))}
  {mesh : Finset (Affine.Simplex ℝ (EuclideanSpace ℝ (Fin d)) d)}

local notation "Euc" => EuclideanSpace ℝ (Fin d)
local notation "ΩSet" => (Ω : Set (EuclideanSpace ℝ (Fin d)))
local notation "μΩ" => volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))
local notation "VecSub" => piecewiseConstVecSubspace Ω mesh
local notation "P1Sub" => lagrangeP1Subspace Ω mesh
local notation "MultSub" => multiplierFESubspace Ω mesh
local notation "EW" => EllipticWeight Ω mesh

section EllipticWeight

private lemma quad_nonneg_disc {I Bsq c : ℝ} (hI : 0 ≤ I)
    (hq : ∀ t : ℝ, 0 ≤ t ^ 2 * I - 2 * t * c + Bsq) : c ^ 2 ≤ I * Bsq := by
  by_cases hI0 : I = 0
  · by_contra hlt
    have hc : c ≠ 0 := fun h0 ↦ hlt (by rw [hI0, h0]; norm_num)
    have ht := hq ((Bsq + 1) / (2 * c))
    rw [hI0, mul_zero, zero_sub,
      show 2 * ((Bsq + 1) / (2 * c)) * c = Bsq + 1 by field_simp [hc]] at ht
    linarith only [ht]
  · have hs : I * ((c / I) ^ 2 * I - 2 * (c / I) * c + Bsq) = I * Bsq - c ^ 2 := by
      field_simp [hI0]; ring
    linarith only [mul_nonneg (hq (c / I)) hI, hs]

private lemma inner_op_comb (M : EW) (x : Euc) (t s : ℝ) (a b : Euc) :
    ⟪M.op x (t • a + s • b), t • a + s • b⟫_ℝ =
      t ^ 2 * ⟪M.op x a, a⟫_ℝ + 2 * t * s * ⟪M.op x a, b⟫_ℝ + s ^ 2 * ⟪M.op x b, b⟫_ℝ := by
  simp only [map_add, map_smul, inner_add_left, inner_add_right, real_inner_smul_left,
    real_inner_smul_right, M.symm x b a, real_inner_comm b (M.op x a)]; ring

private lemma lp_add_ae {E : Type*} [NormedAddCommGroup E] {f f₁ f₂ : Lp E 2 μΩ}
    (h : f = f₁ + f₂) : ∀ᵐ x ∂μΩ, f x = f₁ x + f₂ x :=
  (Lp.coeFn_add f₁ f₂).mono fun x hx ↦
    (congrArg (fun p : Lp E 2 μΩ ↦ p x) h).trans (hx.trans (Pi.add_apply _ _ x))

private lemma lp_smul_ae {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f g : Lp E 2 μΩ} {c : ℝ} (h : f = c • g) : ∀ᵐ x ∂μΩ, f x = c • g x :=
  (Lp.coeFn_smul c g).mono fun x hx ↦
    (congrArg (fun p : Lp E 2 μΩ ↦ p x) h).trans (hx.trans (Pi.smul_apply _ _ x))

/-- Pointwise symmetry of `M.invOp` with respect to the Euclidean inner product. -/
theorem EllipticWeight.invOp_symm (M : EW) (x u v : Euc) :
    ⟪M.invOp x u, v⟫_ℝ = ⟪u, M.invOp x v⟫_ℝ := by
  rw [← M.inv_right x v, ← M.symm x, M.inv_right, M.inv_right]

/-- Almost-everywhere operator norm bound `‖M.op x ξ‖ ≤ M.cHigh * ‖ξ‖` on $\Omega$. -/
theorem EllipticWeight.norm_op_le_ae (M : EW) : ∀ᵐ x ∂μΩ, ∀ ξ, ‖M.op x ξ‖ ≤ M.cHigh * ‖ξ‖ := by
  filter_upwards [M.quad_bounds_ae] with x hx ξ
  by_cases hξ : ‖ξ‖ = 0; · rw [norm_eq_zero.mp hξ, map_zero, norm_zero, mul_zero]
  by_cases hAξ : ‖M.op x ξ‖ = 0; · rw [hAξ]; exact mul_nonneg M.cHigh_pos.le (norm_nonneg ξ)
  let u := ‖ξ‖⁻¹ • ξ; let v := ‖M.op x ξ‖⁻¹ • M.op x ξ
  have h1 {y : Euc} (hy : ‖y‖ ≠ 0) : ‖‖y‖⁻¹ • y‖ = 1 := by
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (norm_nonneg y)), inv_mul_cancel₀ hy]
  have hexp := inner_op_comb M x 1 (-1) u v
  rw [show (1 : ℝ) • u + (-1 : ℝ) • v = u - v by rw [one_smul, neg_one_smul, sub_eq_add_neg]]
    at hexp
  have hcr : ⟪M.op x u, v⟫_ℝ = ‖ξ‖⁻¹ * ‖M.op x ξ‖ := by
    dsimp only [u, v]; rw [map_smul, real_inner_smul_left, real_inner_smul_right,
      real_inner_self_eq_norm_sq]; field_simp [hAξ]
  exact ((inv_mul_le_iff₀ (lt_of_le_of_ne (norm_nonneg ξ) (Ne.symm hξ))).mp
    (by linarith only [(mul_nonneg M.cLow_pos.le (sq_nonneg ‖u - v‖)).trans (hx (u - v)).1,
      hexp, hcr, (by simpa [u, h1 hξ] using (hx u).2 : ⟪M.op x u, u⟫_ℝ ≤ M.cHigh),
      (by simpa [v, h1 hAξ] using (hx v).2 : ⟪M.op x v, v⟫_ℝ ≤ M.cHigh)])).trans_eq (mul_comm _ _)

/-- Almost-everywhere inverse operator norm bound `‖M.invOp x η‖ ≤ M.cLow⁻¹ * ‖η‖` on $\Omega$. -/
theorem EllipticWeight.norm_invOp_le_ae (M : EW) :
    ∀ᵐ x ∂μΩ, ∀ η, ‖M.invOp x η‖ ≤ M.cLow⁻¹ * ‖η‖ := by
  filter_upwards [M.quad_bounds_ae] with x hx η
  let ξ := M.invOp x η
  by_cases hξ : ‖ξ‖ = 0
  · exact (congrArg norm (rfl : M.invOp x η = ξ)).trans_le
      (by rw [hξ]; exact mul_nonneg (inv_nonneg.mpr M.cLow_pos.le) (norm_nonneg η))
  · have hlo : M.cLow * ‖ξ‖ ^ 2 ≤ ‖η‖ * ‖ξ‖ := (hx ξ).1.trans
      ((by dsimp only [ξ]; rw [M.inv_right] : ⟪M.op x ξ, ξ⟫_ℝ = ⟪η, ξ⟫_ℝ).trans_le
        (real_inner_le_norm η ξ))
    exact (le_inv_mul_iff₀ M.cLow_pos).mpr
      (by nlinarith only [hlo, lt_of_le_of_ne (norm_nonneg ξ) (Ne.symm hξ)])

/-- Almost-everywhere uniform quadratic bounds for `M.invOp` on $\Omega$. -/
theorem EllipticWeight.invOp_quad_bounds_ae (M : EW) :
    ∀ᵐ x ∂μΩ, ∀ η, M.cHigh⁻¹ * ‖η‖ ^ 2 ≤ ⟪M.invOp x η, η⟫_ℝ ∧
      ⟪M.invOp x η, η⟫_ℝ ≤ M.cLow⁻¹ * ‖η‖ ^ 2 := by
  filter_upwards [M.quad_bounds_ae, M.norm_invOp_le_ae] with x hx hnorm η
  let ξ := M.invOp x η
  have hnn (w : Euc) : 0 ≤ ⟪M.op x w, w⟫_ℝ := (mul_nonneg M.cLow_pos.le (sq_nonneg ‖w‖)).trans
    (hx w).1
  have hid_ξ : ⟪M.op x ξ, ξ⟫_ℝ = ⟪M.invOp x η, η⟫_ℝ := by
    dsimp only [ξ]; rw [M.inv_right, real_inner_comm]
  refine ⟨?_, (real_inner_le_norm _ _).trans
    ((mul_le_mul_of_nonneg_right (hnorm η) (norm_nonneg η)).trans_eq (by ring))⟩
  by_cases hη : ‖η‖ = 0; · rw [norm_eq_zero.mp hη, map_zero, inner_zero_left, norm_zero]; norm_num
  have hcs := quad_nonneg_disc (hnn η) (c := ⟪M.op x η, ξ⟫_ℝ) (Bsq := ⟪M.op x ξ, ξ⟫_ℝ) fun t ↦
    by have h1 := hnn (t • η + (-1 : ℝ) • ξ); rw [inner_op_comb M x t (-1) η ξ] at h1
       linarith only [h1]
  have hlhs : ⟪M.op x η, ξ⟫_ℝ = ‖η‖ ^ 2 := by
    dsimp only [ξ]; rw [M.symm, M.inv_right, real_inner_self_eq_norm_sq]
  rw [hlhs, hid_ξ] at hcs
  have h1 := hcs.trans (mul_le_mul_of_nonneg_right (hx η).2 (by rw [← hid_ξ]; exact hnn ξ))
  exact (inv_mul_le_iff₀ M.cHigh_pos).mpr (by nlinarith only [h1, sq_pos_of_ne_zero hη])

private lemma memLp_op_apply (M : EW) (p : Lp Euc 2 μΩ) : MemLp (fun x ↦ M.op x (p x)) 2 μΩ :=
  MemLp.mono' (((Lp.memLp p).norm).const_mul M.cHigh) (M.aestronglyMeasurable_op p)
    (M.norm_op_le_ae.mono fun x hx ↦ hx (p x))
private lemma memLp_invOp_apply (M : EW) (p : Lp Euc 2 μΩ) :
    MemLp (fun x ↦ M.invOp x (p x)) 2 μΩ :=
  MemLp.mono' (((Lp.memLp p).norm).const_mul M.cLow⁻¹) (M.aestronglyMeasurable_invOp p)
    (M.norm_invOp_le_ae.mono fun x hx ↦ hx (p x))

/-- Linear endomorphism of $\mathbf{V}_h$ lifting pointwise multiplication by `M.invOp x`. -/
noncomputable def EllipticWeight.invVecMap (M : EW) : VecSub →ₗ[ℝ] VecSub where
  toFun q := ⟨(memLp_invOp_apply M q.1).toLp (fun x ↦ M.invOp x (q.1 x)),
    mem_piecewiseConstVecSubspace_iff.mpr fun T hT ↦ by
      obtain ⟨c, hc⟩ := (mem_piecewiseConstVecSubspace_iff.mp q.2) T hT
      obtain ⟨A, hA⟩ := M.piecewiseConst_invOp T hT
      have hcoe := ae_mono (Measure.restrict_mono (Set.inter_subset_right (s := T.interior)
        (t := ΩSet)) le_rfl) (MemLp.coeFn_toLp (memLp_invOp_apply M q.1))
      exact ⟨A c, by filter_upwards [hcoe, hc, hA] with x hx hxc hxA; rw [hx, hxA, hxc]⟩⟩
  map_add' q₁ q₂ := Subtype.ext <| Lp.ext_iff.mpr <| by
    filter_upwards [MemLp.coeFn_toLp (memLp_invOp_apply M (q₁ + q₂).1),
      Lp.coeFn_add ((memLp_invOp_apply M q₁.1).toLp _) ((memLp_invOp_apply M q₂.1).toLp _),
      MemLp.coeFn_toLp (memLp_invOp_apply M q₁.1), MemLp.coeFn_toLp (memLp_invOp_apply M q₂.1),
      lp_add_ae (Submodule.coe_add q₁ q₂)] with x hx12 hadd hx1 hx2 hq
    exact hx12.trans ((congrArg (M.invOp x) hq).trans ((map_add (M.invOp x) _ _).trans
      ((congrArg₂ (· + ·) hx1.symm hx2.symm).trans (hadd.trans (Pi.add_apply _ _ x)).symm)))
  map_smul' c q := Subtype.ext <| Lp.ext_iff.mpr <| by
    filter_upwards [MemLp.coeFn_toLp (memLp_invOp_apply M (c • q).1),
      Lp.coeFn_smul c ((memLp_invOp_apply M q.1).toLp _),
      MemLp.coeFn_toLp (memLp_invOp_apply M q.1),
      lp_smul_ae (Submodule.coe_smul c q)] with x hxc hsm hx hq
    exact hxc.trans ((congrArg (M.invOp x) hq).trans ((map_smul (M.invOp x) c _).trans
      ((congrArg (fun v : Euc ↦ c • v) hx.symm).trans (hsm.trans (Pi.smul_apply _ _ _)).symm)))

/-- Almost-everywhere evaluation formula for `EllipticWeight.invVecMap`. -/
theorem EllipticWeight.invVecMap_coe_ae (M : EW) (q : VecSub) :
    ∀ᵐ x ∂μΩ, (M.invVecMap q).1 x = M.invOp x (q.1 x) :=
  MemLp.coeFn_toLp (memLp_invOp_apply M q.1)

/-- Concrete `EllipticWeight` instantiated at the Newton Jacobian matrix $H(\mathbf{r})$. -/
noncomputable def newtonEllipticWeight [NeZero d] (hmesh : IsConformingSimplexMesh Ω mesh)
    {β : ℝ} (hβ : 0 < β) (r : VecSub) : EW where
  op x := newtonMatrix β (r.1 x)
  invOp x := newtonMatrixInv β (r.1 x)
  cLow := β / Real.sqrt ((meshInverseConst mesh * ‖r.1‖) ^ 2 + β) ^ 3
  cHigh := 1 / Real.sqrt β
  cLow_pos := div_pos hβ (pow_pos (Real.sqrt_pos.mpr (by positivity)) 3)
  cHigh_pos := div_pos zero_lt_one (Real.sqrt_pos.mpr hβ)
  symm x := newtonMatrix_symm β (r.1 x)
  inv_left x := newtonMatrixInv_newtonMatrix hβ (r.1 x)
  inv_right x := newtonMatrix_newtonMatrixInv hβ (r.1 x)
  quad_bounds_ae := newtonMatrix_uniform_elliptic_of_mem_piecewiseConstVecSubspace hmesh hβ r.2
  aestronglyMeasurable_op p :=
    have hr := (lipschitzWith_regNorm hβ.le).continuous.comp continuous_fst
    ((hr.inv₀ fun rw : Euc × Euc ↦ regNorm_ne_zero hβ rw.1).smul (continuous_snd.sub
      (((hr.pow 2).inv₀ fun rw ↦ pow_ne_zero 2 (regNorm_ne_zero hβ rw.1)).smul
        ((continuous_fst.inner (𝕜 := ℝ) continuous_snd).smul continuous_fst)))
      |>.congr fun rw ↦ (newtonMatrix_apply β rw.1 rw.2).symm).comp_aestronglyMeasurable
      ((Lp.aestronglyMeasurable r.1).prodMk (Lp.aestronglyMeasurable p))
  aestronglyMeasurable_invOp p :=
    ((((lipschitzWith_regNorm hβ.le).continuous.comp continuous_fst).smul
      (continuous_snd.add ((continuous_const (y := β⁻¹)).smul
        ((continuous_fst.inner (𝕜 := ℝ) continuous_snd).smul continuous_fst))))
      |>.congr fun rw ↦ (newtonMatrixInv_apply β rw.1 rw.2).symm).comp_aestronglyMeasurable
      ((Lp.aestronglyMeasurable r.1).prodMk (Lp.aestronglyMeasurable p))
  piecewiseConst_invOp T hT := by
    obtain ⟨c, hc⟩ := (mem_piecewiseConstVecSubspace_iff.mp r.2) T hT
    exact ⟨newtonMatrixInv β c, hc.mono fun _ hx ↦ congrArg (newtonMatrixInv β) hx⟩

/-- Evaluation of `newtonEllipticWeight.op` at `x`. -/
@[simp] theorem newtonEllipticWeight_op [NeZero d] (hmesh : IsConformingSimplexMesh Ω mesh)
    {β : ℝ} (hβ : 0 < β) (r : VecSub) (x : Euc) :
    (newtonEllipticWeight hmesh hβ r).op x = newtonMatrix β (r.1 x) := by rfl
/-- Evaluation of `newtonEllipticWeight.invOp` at `x`. -/
@[simp] theorem newtonEllipticWeight_invOp [NeZero d] (hmesh : IsConformingSimplexMesh Ω mesh)
    {β : ℝ} (hβ : 0 < β) (r : VecSub) (x : Euc) :
    (newtonEllipticWeight hmesh hβ r).invOp x = newtonMatrixInv β (r.1 x) := by rfl

/-- Concrete `EllipticWeight` instantiated at the isotropic Picard operator. -/
noncomputable def picardEllipticWeight [NeZero d] (hmesh : IsConformingSimplexMesh Ω mesh)
    {β : ℝ} (hβ : 0 < β) (r : VecSub) : EW where
  op x := picardScalar β (r.1 x) • ContinuousLinearMap.id ℝ Euc
  invOp x := regNorm β (r.1 x) • ContinuousLinearMap.id ℝ Euc
  cLow := 1 / Real.sqrt ((meshInverseConst mesh * ‖r.1‖) ^ 2 + β)
  cHigh := 1 / Real.sqrt β
  cLow_pos := div_pos zero_lt_one (Real.sqrt_pos.mpr (by positivity))
  cHigh_pos := div_pos zero_lt_one (Real.sqrt_pos.mpr hβ)
  symm x u v := by simp [real_inner_smul_left, real_inner_smul_right]
  inv_left x u := by simp [picardScalar_def, smul_smul, inv_mul_cancel₀ (regNorm_ne_zero hβ _)]
  inv_right x u := by simp [picardScalar_def, smul_smul, mul_inv_cancel₀ (regNorm_ne_zero hβ _)]
  quad_bounds_ae := by
    have hR := mul_nonneg (meshInverseConst_nonneg mesh) (norm_nonneg r.1)
    filter_upwards [ae_norm_le_meshInverseConst_mul_norm hmesh r.2] with x hx ξ
    have hlo : 1 / Real.sqrt ((meshInverseConst mesh * ‖r.1‖) ^ 2 + β) ≤
        picardScalar β (r.1 x) := by
      rw [picardScalar_def, one_div]
      exact inv_anti₀ (regNorm_pos hβ _) ((regNorm_def β _).symm ▸ Real.sqrt_le_sqrt
        (add_le_add_left (sq_le_sq' (by linarith only [norm_nonneg (r.1 x), hR]) hx) β))
    simp only [smul_apply, ContinuousLinearMap.id_apply, real_inner_smul_left,
      real_inner_self_eq_norm_sq]
    exact ⟨mul_le_mul_of_nonneg_right hlo (sq_nonneg ‖ξ‖),
      mul_le_mul_of_nonneg_right (picardScalar_le_inv_sqrt hβ (r.1 x)) (sq_nonneg ‖ξ‖)⟩
  aestronglyMeasurable_op p :=
    ((((lipschitzWith_regNorm hβ.le).continuous.inv₀ (regNorm_ne_zero hβ)).congr fun v ↦
      (picardScalar_def β v).symm).comp_aestronglyMeasurable (Lp.aestronglyMeasurable r.1)).smul
      (Lp.aestronglyMeasurable p)
  aestronglyMeasurable_invOp p :=
    ((lipschitzWith_regNorm hβ.le).continuous.comp_aestronglyMeasurable
      (Lp.aestronglyMeasurable r.1)).smul (Lp.aestronglyMeasurable p)
  piecewiseConst_invOp T hT := by
    obtain ⟨c, hc⟩ := (mem_piecewiseConstVecSubspace_iff.mp r.2) T hT
    exact ⟨regNorm β c • ContinuousLinearMap.id ℝ Euc, hc.mono fun _ hx ↦ by rw [hx]⟩

/-- Evaluation of `picardEllipticWeight.op` at `x`. -/
@[simp] theorem picardEllipticWeight_op [NeZero d] (hmesh : IsConformingSimplexMesh Ω mesh)
    {β : ℝ} (hβ : 0 < β) (r : VecSub) (x : Euc) :
    (picardEllipticWeight hmesh hβ r).op x =
      picardScalar β (r.1 x) • ContinuousLinearMap.id ℝ Euc := by rfl
/-- Evaluation of `picardEllipticWeight.invOp` at `x`. -/
@[simp] theorem picardEllipticWeight_invOp [NeZero d] (hmesh : IsConformingSimplexMesh Ω mesh)
    {β : ℝ} (hβ : 0 < β) (r : VecSub) (x : Euc) :
    (picardEllipticWeight hmesh hβ r).invOp x =
      regNorm β (r.1 x) • ContinuousLinearMap.id ℝ Euc := by rfl

end EllipticWeight

section WeightedSpaces

private lemma integrable_weighted_vec {B : Euc → Euc →L[ℝ] Euc}
    (hmem : ∀ p : Lp Euc 2 μΩ, MemLp (fun x ↦ B x (p x)) 2 μΩ) (c : ℝ) (p q : Lp Euc 2 μΩ) :
    Integrable (fun x ↦ c * ⟪B x (p x), q x⟫_ℝ) μΩ :=
  ((L2.integrable_inner (𝕜 := ℝ) ((hmem p).toLp _) q).const_mul c).congr
    ((MemLp.coeFn_toLp (hmem p)).mono fun x hx ↦ congrArg (fun v ↦ c * ⟪v, q x⟫_ℝ) hx)

private lemma integral_weighted_add {B : Euc → Euc →L[ℝ] Euc}
    (hmem : ∀ p : Lp Euc 2 μΩ, MemLp (fun x ↦ B x (p x)) 2 μΩ) (c : ℝ)
    {f₁₂ f₁ f₂ : Lp Euc 2 μΩ} (h : ∀ᵐ x ∂μΩ, f₁₂ x = f₁ x + f₂ x) (g : Lp Euc 2 μΩ) :
    (∫ x in ΩSet, c * ⟪B x (f₁₂ x), g x⟫_ℝ) =
      (∫ x in ΩSet, c * ⟪B x (f₁ x), g x⟫_ℝ) + (∫ x in ΩSet, c * ⟪B x (f₂ x), g x⟫_ℝ) :=
  (integral_congr_ae (h.mono fun x hx ↦ by rw [hx, map_add, inner_add_left, mul_add])).trans
    (integral_add (integrable_weighted_vec hmem c f₁ g) (integrable_weighted_vec hmem c f₂ g))

private lemma integral_weighted_smul {B : Euc → Euc →L[ℝ] Euc} (c r : ℝ)
    {f_r f : Lp Euc 2 μΩ} (h : ∀ᵐ x ∂μΩ, f_r x = r • f x) (g : Lp Euc 2 μΩ) :
    (∫ x in ΩSet, c * ⟪B x (f_r x), g x⟫_ℝ) = r * ∫ x in ΩSet, c * ⟪B x (f x), g x⟫_ℝ :=
  (integral_congr_ae (h.mono fun x hx ↦ by
    rw [hx, map_smul, real_inner_smul_left]; ring)).trans (integral_const_mul r _)

private lemma integral_weighted_lower {B : Euc → Euc →L[ℝ] Euc}
    (hmem : ∀ p : Lp Euc 2 μΩ, MemLp (fun x ↦ B x (p x)) 2 μΩ) {c γ : ℝ} (hc : 0 < c)
    (hlo : ∀ᵐ x ∂μΩ, ∀ ξ, γ * ‖ξ‖ ^ 2 ≤ ⟪B x ξ, ξ⟫_ℝ) (g : Lp Euc 2 μΩ) :
    (c * γ) * ‖g‖ ^ 2 ≤ ∫ x in ΩSet, c * ⟪B x (g x), g x⟫_ℝ := by
  rw [← Lp.integral_norm_sq_eq_norm_sq g, ← integral_const_mul]
  exact integral_mono_ae ((((Lp.memLp g).norm).integrable_sq).const_mul (c * γ))
    (integrable_weighted_vec hmem c g g)
    (hlo.mono fun x hx ↦ (mul_assoc c γ _).trans_le (mul_le_mul_of_nonneg_left (hx (g x)) hc.le))

private lemma weighted_op_integral_nonneg (M : EW) {α : ℝ} (hα : 0 < α) (g : Lp Euc 2 μΩ) :
    0 ≤ ∫ x in ΩSet, α * ⟪M.op x (g x), g x⟫_ℝ :=
  (mul_nonneg (mul_pos hα M.cLow_pos).le (sq_nonneg _)).trans (integral_weighted_lower
    (memLp_op_apply M) hα (M.quad_bounds_ae.mono fun _ hx ξ ↦ (hx ξ).1) g)

@[instance_reducible]
private noncomputable def mkVecInnerCore {E : Type} [AddCommGroup E] [Module ℝ E]
    (e : E ≃ₗ[ℝ] VecSub) {B : Euc → Euc →L[ℝ] Euc}
    (hmem : ∀ p : Lp Euc 2 μΩ, MemLp (fun x ↦ B x (p x)) 2 μΩ)
    (hsymm : ∀ x u v, ⟪B x u, v⟫_ℝ = ⟪u, B x v⟫_ℝ) {c γ : ℝ} (hc : 0 < c) (hγ : 0 < γ)
    (hlo : ∀ᵐ x ∂μΩ, ∀ ξ, γ * ‖ξ‖ ^ 2 ≤ ⟪B x ξ, ξ⟫_ℝ) : InnerProductSpace.Core ℝ E where
  inner p q := ∫ x in ΩSet, c * ⟪B x ((e p).1 x), (e q).1 x⟫_ℝ
  conj_inner_symm p q := setIntegral_congr_fun Ω.isOpen.measurableSet fun x _ ↦
    congrArg (c * ·) ((hsymm x ((e q).1 x) ((e p).1 x)).trans (real_inner_comm _ _))
  re_inner_nonneg p := (mul_nonneg (mul_pos hc hγ).le (sq_nonneg _)).trans
    (integral_weighted_lower hmem hc hlo (e p).1)
  add_left p q r :=
    integral_weighted_add hmem c (lp_add_ae (congrArg Subtype.val (e.map_add p q))) _
  smul_left p q r := by
    simp only [RCLike.conj_to_real]
    exact integral_weighted_smul c r (lp_smul_ae (congrArg Subtype.val (e.map_smul r p))) _
  definite p hp := e.injective ((Subtype.ext (norm_eq_zero.mp (sq_eq_zero_iff.mp (le_antisymm
    (nonpos_of_mul_nonpos_right ((integral_weighted_lower hmem hc hlo (e p).1).trans_eq hp)
      (mul_pos hc hγ)) (sq_nonneg _))))).trans (map_zero e).symm)

private lemma w1p_val_add (u v : P1Sub) :
    TauCeti.W1p.value (u + v).1 = TauCeti.W1p.value u.1 + TauCeti.W1p.value v.1 := by
  simp only [← TauCeti.W1p.valueL_apply]; exact map_add _ u.1 v.1
private lemma w1p_val_smul (c : ℝ) (u : P1Sub) :
    TauCeti.W1p.value (c • u).1 = c • TauCeti.W1p.value u.1 := by
  simp only [← TauCeti.W1p.valueL_apply]; exact map_smul _ c u.1
private lemma w1p_grad_add (u v : P1Sub) :
    TauCeti.W1p.gradient (u + v).1 = TauCeti.W1p.gradient u.1 + TauCeti.W1p.gradient v.1 := by
  simp only [← TauCeti.W1p.gradientL_apply]; exact map_add _ u.1 v.1
private lemma w1p_grad_smul (c : ℝ) (u : P1Sub) :
    TauCeti.W1p.gradient (c • u).1 = c • TauCeti.W1p.gradient u.1 := by
  simp only [← TauCeti.W1p.gradientL_apply]; exact map_smul _ c u.1

/-- Weighted discrete flux space $\mathbf{V}_h$. -/
@[ext] structure WeightedFluxSpace (M : EW) {α : ℝ} (hα : 0 < α) where
  /-- Underlying piecewise constant flux field in $\mathbf{V}_h$. -/
  val : VecSub
/-- Additive group structure on `WeightedFluxSpace`. -/
noncomputable instance instAddCommGroupWeightedFluxSpace (M : EW) {α : ℝ} (hα : 0 < α) :
    AddCommGroup (WeightedFluxSpace M hα) :=
  (⟨WeightedFluxSpace.val, WeightedFluxSpace.mk, fun _ ↦ rfl, fun _ ↦ rfl⟩ :
    WeightedFluxSpace M hα ≃ VecSub).addCommGroup
/-- Real module structure on `WeightedFluxSpace`. -/
noncomputable instance instModuleWeightedFluxSpace (M : EW) {α : ℝ} (hα : 0 < α) :
    Module ℝ (WeightedFluxSpace M hα) :=
  ({ toFun := WeightedFluxSpace.val, invFun := WeightedFluxSpace.mk, left_inv := fun _ ↦ rfl,
     right_inv := fun _ ↦ rfl, map_add' := fun _ _ ↦ rfl } :
    WeightedFluxSpace M hα ≃+ VecSub).module ℝ
/-- Canonical linear equivalence `WeightedFluxSpace M hα ≃ₗ[ℝ] piecewiseConstVecSubspace Ω mesh`.
-/
noncomputable def weightedFluxLinearEquiv (M : EW) {α : ℝ} (hα : 0 < α) :
    WeightedFluxSpace M hα ≃ₗ[ℝ] VecSub :=
  { toFun := WeightedFluxSpace.val, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl,
    invFun := WeightedFluxSpace.mk, left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl }
/-- Inner-product core on `WeightedFluxSpace M hα`. -/
@[instance_reducible] noncomputable def weightedFluxCore (M : EW) {α : ℝ} (hα : 0 < α) :
    InnerProductSpace.Core ℝ (WeightedFluxSpace M hα) :=
  mkVecInnerCore (weightedFluxLinearEquiv M hα) (memLp_op_apply M) M.symm hα M.cLow_pos
    (M.quad_bounds_ae.mono fun _ hx ξ ↦ (hx ξ).1)
/-- Operator-weighted normed group structure on `WeightedFluxSpace`. -/
noncomputable instance instNormedAddCommGroupWeightedFluxSpace (M : EW) {α : ℝ} (hα : 0 < α) :
    NormedAddCommGroup (WeightedFluxSpace M hα) :=
  @InnerProductSpace.Core.toNormedAddCommGroup ℝ _ _ _ _ (weightedFluxCore M hα)
/-- Operator-weighted real inner product space structure on `WeightedFluxSpace`. -/
noncomputable instance instInnerProductSpaceWeightedFluxSpace (M : EW) {α : ℝ} (hα : 0 < α) :
    InnerProductSpace ℝ (WeightedFluxSpace M hα) :=
  InnerProductSpace.ofCore (weightedFluxCore M hα).toCore
/-- Normed real vector space structure on `WeightedFluxSpace`. -/
noncomputable instance instNormedSpaceWeightedFluxSpace (M : EW) {α : ℝ} (hα : 0 < α) :
    NormedSpace ℝ (WeightedFluxSpace M hα) :=
  InnerProductSpace.Core.toNormedSpace (c := (weightedFluxCore M hα).toCore)
/-- Inner-product formula on `WeightedFluxSpace`. -/
theorem WeightedFluxSpace.inner_eq (M : EW) {α : ℝ} (hα : 0 < α)
    (p q : WeightedFluxSpace M hα) :
    ⟪p, q⟫_ℝ = ∫ x in ΩSet, α * ⟪M.op x (p.val.1 x), q.val.1 x⟫_ℝ := by rfl

/-- Weighted discrete potential space $U_h$. -/
@[ext] structure WeightedPotentialSpace (M : EW) {α : ℝ} (hα : 0 < α) where
  /-- Underlying continuous piecewise affine potential in $U_h$. -/
  val : P1Sub
/-- Additive group structure on `WeightedPotentialSpace`. -/
noncomputable instance instAddCommGroupWeightedPotentialSpace (M : EW) {α : ℝ} (hα : 0 < α) :
    AddCommGroup (WeightedPotentialSpace M hα) :=
  (⟨WeightedPotentialSpace.val, WeightedPotentialSpace.mk, fun _ ↦ rfl, fun _ ↦ rfl⟩ :
    WeightedPotentialSpace M hα ≃ P1Sub).addCommGroup
/-- Real module structure on `WeightedPotentialSpace`. -/
noncomputable instance instModuleWeightedPotentialSpace (M : EW) {α : ℝ} (hα : 0 < α) :
    Module ℝ (WeightedPotentialSpace M hα) :=
  ({ toFun := WeightedPotentialSpace.val, invFun := WeightedPotentialSpace.mk,
     left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl, map_add' := fun _ _ ↦ rfl } :
    WeightedPotentialSpace M hα ≃+ P1Sub).module ℝ
/-- Canonical linear equivalence `WeightedPotentialSpace M hα ≃ₗ[ℝ] lagrangeP1Subspace Ω mesh`.
-/
noncomputable def weightedPotentialLinearEquiv (M : EW) {α : ℝ} (hα : 0 < α) :
    WeightedPotentialSpace M hα ≃ₗ[ℝ] P1Sub :=
  { toFun := WeightedPotentialSpace.val, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl,
    invFun := WeightedPotentialSpace.mk, left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl }
/-- Inner-product core on `WeightedPotentialSpace M hα`. -/
@[instance_reducible] noncomputable def weightedPotentialCore (M : EW) {α : ℝ} (hα : 0 < α) :
    InnerProductSpace.Core ℝ (WeightedPotentialSpace M hα) where
  inner u v := ⟪TauCeti.W1p.value u.val.1, TauCeti.W1p.value v.val.1⟫_ℝ +
    ∫ x in ΩSet, α * ⟪M.op x (TauCeti.W1p.gradient u.val.1 x), TauCeti.W1p.gradient v.val.1 x⟫_ℝ
  conj_inner_symm u v := by
    simp only [RCLike.conj_to_real]
    exact congrArg₂ (· + ·) (real_inner_comm _ _) (setIntegral_congr_fun Ω.isOpen.measurableSet
      fun x _ ↦ congrArg (α * ·) ((M.symm x _ _).trans (real_inner_comm _ _)))
  re_inner_nonneg u := add_nonneg real_inner_self_nonneg
    (weighted_op_integral_nonneg M hα (TauCeti.W1p.gradient u.val.1))
  add_left u v w := (congrArg₂ (· + ·) ((congrArg (⟪·, TauCeti.W1p.value w.val.1⟫_ℝ)
    (w1p_val_add u.val v.val)).trans (inner_add_left _ _ _)) (integral_weighted_add
      (memLp_op_apply M) α (lp_add_ae (w1p_grad_add u.val v.val)) _)).trans
    (add_add_add_comm _ _ _ _)
  smul_left u v c := by
    simp only [RCLike.conj_to_real]
    exact (congrArg₂ (· + ·) ((congrArg (⟪·, TauCeti.W1p.value v.val.1⟫_ℝ)
      (w1p_val_smul c u.val)).trans (real_inner_smul_left _ _ c))
      (integral_weighted_smul α c (lp_smul_ae (w1p_grad_smul c u.val)) _)).trans
      (mul_add c _ _).symm
  definite u hu := WeightedPotentialSpace.ext (Subtype.ext (TauCeti.W1p.ext_value
    ((inner_self_eq_zero.mp ((add_eq_zero_iff_of_nonneg real_inner_self_nonneg
      (weighted_op_integral_nonneg M hα (TauCeti.W1p.gradient u.val.1))).mp hu).1).trans
      ((TauCeti.W1p.valueL_apply (0 : TauCeti.W1p volume Ω 2)).symm.trans
        (ContinuousLinearMap.map_zero _)).symm)))
/-- Operator-weighted normed group structure on `WeightedPotentialSpace`. -/
noncomputable instance instNormedAddCommGroupWeightedPotentialSpace (M : EW) {α : ℝ}
    (hα : 0 < α) : NormedAddCommGroup (WeightedPotentialSpace M hα) :=
  @InnerProductSpace.Core.toNormedAddCommGroup ℝ _ _ _ _ (weightedPotentialCore M hα)
/-- Operator-weighted real inner product space structure on `WeightedPotentialSpace`. -/
noncomputable instance instInnerProductSpaceWeightedPotentialSpace (M : EW) {α : ℝ}
    (hα : 0 < α) : InnerProductSpace ℝ (WeightedPotentialSpace M hα) :=
  InnerProductSpace.ofCore (weightedPotentialCore M hα).toCore
/-- Normed real vector space structure on `WeightedPotentialSpace`. -/
noncomputable instance instNormedSpaceWeightedPotentialSpace (M : EW) {α : ℝ} (hα : 0 < α) :
    NormedSpace ℝ (WeightedPotentialSpace M hα) :=
  InnerProductSpace.Core.toNormedSpace (c := (weightedPotentialCore M hα).toCore)
/-- Inner-product formula on `WeightedPotentialSpace`. -/
theorem WeightedPotentialSpace.inner_eq (M : EW) {α : ℝ} (hα : 0 < α)
    (u v : WeightedPotentialSpace M hα) :
    ⟪u, v⟫_ℝ = ⟪TauCeti.W1p.value u.val.1, TauCeti.W1p.value v.val.1⟫_ℝ +
      ∫ x in ΩSet, α * ⟪M.op x (TauCeti.W1p.gradient u.val.1 x),
        TauCeti.W1p.gradient v.val.1 x⟫_ℝ := by rfl

/-- Weighted discrete multiplier space $\mathbf{W}_h$. -/
@[ext] structure WeightedMultiplierSpace (M : EW) {α : ℝ} (hα : 0 < α) where
  /-- Underlying piecewise constant multiplier field in $\mathbf{W}_h$. -/
  val : MultSub
/-- Additive group structure on `WeightedMultiplierSpace`. -/
noncomputable instance instAddCommGroupWeightedMultiplierSpace (M : EW) {α : ℝ} (hα : 0 < α) :
    AddCommGroup (WeightedMultiplierSpace M hα) :=
  (⟨WeightedMultiplierSpace.val, WeightedMultiplierSpace.mk, fun _ ↦ rfl, fun _ ↦ rfl⟩ :
    WeightedMultiplierSpace M hα ≃ MultSub).addCommGroup
/-- Real module structure on `WeightedMultiplierSpace`. -/
noncomputable instance instModuleWeightedMultiplierSpace (M : EW) {α : ℝ} (hα : 0 < α) :
    Module ℝ (WeightedMultiplierSpace M hα) :=
  ({ toFun := WeightedMultiplierSpace.val, invFun := WeightedMultiplierSpace.mk,
     left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl, map_add' := fun _ _ ↦ rfl } :
    WeightedMultiplierSpace M hα ≃+ MultSub).module ℝ
/-- Canonical linear equivalence `WeightedMultiplierSpace M hα ≃ₗ[ℝ] multiplierFESubspace Ω mesh`.
-/
noncomputable def weightedMultiplierLinearEquiv (M : EW) {α : ℝ} (hα : 0 < α) :
    WeightedMultiplierSpace M hα ≃ₗ[ℝ] MultSub :=
  { toFun := WeightedMultiplierSpace.val, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl,
    invFun := WeightedMultiplierSpace.mk, left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl }
/-- Inner-product core on `WeightedMultiplierSpace M hα`. -/
@[instance_reducible] noncomputable def weightedMultiplierCore (M : EW) {α : ℝ} (hα : 0 < α) :
    InnerProductSpace.Core ℝ (WeightedMultiplierSpace M hα) :=
  mkVecInnerCore (weightedMultiplierLinearEquiv M hα) (memLp_invOp_apply M) M.invOp_symm
    (inv_pos.mpr hα) (inv_pos.mpr M.cHigh_pos) (M.invOp_quad_bounds_ae.mono fun _ hx η ↦ (hx η).1)
/-- Inverse-operator-weighted normed group structure on `WeightedMultiplierSpace`. -/
noncomputable instance instNormedAddCommGroupWeightedMultiplierSpace (M : EW) {α : ℝ}
    (hα : 0 < α) : NormedAddCommGroup (WeightedMultiplierSpace M hα) :=
  @InnerProductSpace.Core.toNormedAddCommGroup ℝ _ _ _ _ (weightedMultiplierCore M hα)
/-- Inverse-operator-weighted real inner product space structure on `WeightedMultiplierSpace`. -/
noncomputable instance instInnerProductSpaceWeightedMultiplierSpace (M : EW) {α : ℝ}
    (hα : 0 < α) : InnerProductSpace ℝ (WeightedMultiplierSpace M hα) :=
  InnerProductSpace.ofCore (weightedMultiplierCore M hα).toCore
/-- Normed real vector space structure on `WeightedMultiplierSpace`. -/
noncomputable instance instNormedSpaceWeightedMultiplierSpace (M : EW) {α : ℝ} (hα : 0 < α) :
    NormedSpace ℝ (WeightedMultiplierSpace M hα) :=
  InnerProductSpace.Core.toNormedSpace (c := (weightedMultiplierCore M hα).toCore)
/-- Inner-product formula on `WeightedMultiplierSpace`. -/
theorem WeightedMultiplierSpace.inner_eq (M : EW) {α : ℝ} (hα : 0 < α)
    (lam mu : WeightedMultiplierSpace M hα) :
    ⟪lam, mu⟫_ℝ = ∫ x in ΩSet, α⁻¹ * ⟪M.invOp x (lam.val.1 x), mu.val.1 x⟫_ℝ := by rfl

end WeightedSpaces

local notation "WFlux" => WeightedFluxSpace
local notation "WPot" => WeightedPotentialSpace
local notation "WMult" => WeightedMultiplierSpace

/-- Weighted primal finite element space $\mathbf{V}_h \times U_h$. -/
abbrev WeightedPrimalSpace (M : EW) {α : ℝ} (hα : 0 < α) : Type :=
  WithLp 2 (WFlux M hα × WPot M hα)
local notation "WPrimal" => WeightedPrimalSpace
/-- Full operator-weighted discrete saddle-point space $X_r$. -/
abbrev WeightedDiscreteSpace (M : EW) {α : ℝ} (hα : 0 < α) : Type :=
  WithLp 2 (WPrimal M hα × WMult M hα)
local notation "WDisc" => WeightedDiscreteSpace
/-- Newton-weighted discrete saddle-point space $X_r$ associated with $H(\mathbf{r})$. -/
abbrev NewtonWeightedSpace [NeZero d] (hmesh : IsConformingSimplexMesh Ω mesh) {α β : ℝ}
    (hα : 0 < α) (hβ : 0 < β) (r : VecSub) : Type := WDisc (newtonEllipticWeight hmesh hβ r) hα
local notation "newW" => newtonEllipticWeight
local notation "NewSp" => NewtonWeightedSpace

section WeightedSpaces

/-- Canonical linear equivalence `WeightedDiscreteSpace M hα ≃ₗ[ℝ] V_h × U_h × W_h`. -/
@[expose] noncomputable def weightedDiscreteLinearEquiv (M : EW) {α : ℝ} (hα : 0 < α) :
    WDisc M hα ≃ₗ[ℝ] VecSub × P1Sub × MultSub where
  toFun x := (x.fst.fst.val, x.fst.snd.val, x.snd.val)
  map_add' _ _ := rfl; map_smul' _ _ := rfl
  invFun t := WithLp.toLp 2 (WithLp.toLp 2 (⟨t.1⟩, ⟨t.2.1⟩), ⟨t.2.2⟩)
  left_inv _ := rfl; right_inv _ := rfl

/-- Evaluation formula for `weightedDiscreteLinearEquiv`. -/
@[simp] theorem weightedDiscreteLinearEquiv_apply (M : EW) {α : ℝ} (hα : 0 < α) (x : WDisc M hα) :
    weightedDiscreteLinearEquiv M hα x = (x.fst.fst.val, x.fst.snd.val, x.snd.val) := by rfl

/-- Evaluation formula for `(weightedDiscreteLinearEquiv M hα).symm`. -/
@[simp] theorem weightedDiscreteLinearEquiv_symm_apply (M : EW) {α : ℝ} (hα : 0 < α)
    (t : VecSub × P1Sub × MultSub) :
    (weightedDiscreteLinearEquiv M hα).symm t =
      WithLp.toLp 2 (WithLp.toLp 2 (⟨t.1⟩, ⟨t.2.1⟩), ⟨t.2.2⟩) := by rfl

/-- Explicit weighted inner-product identity on `WeightedDiscreteSpace M hα`. -/
theorem inner_weightedDiscreteSpace_eq (M : EW) {α : ℝ} (hα : 0 < α) (x y : WDisc M hα) :
    ⟪x, y⟫_ℝ =
      (∫ z in ΩSet, α * ⟪M.op z (x.fst.fst.val.1 z), y.fst.fst.val.1 z⟫_ℝ) +
        ⟪TauCeti.W1p.value x.fst.snd.val.1, TauCeti.W1p.value y.fst.snd.val.1⟫_ℝ +
        (∫ z in ΩSet, α * ⟪M.op z (TauCeti.W1p.gradient x.fst.snd.val.1 z),
          TauCeti.W1p.gradient y.fst.snd.val.1 z⟫_ℝ) +
        (∫ z in ΩSet, α⁻¹ * ⟪M.invOp z (x.snd.val.1 z), y.snd.val.1 z⟫_ℝ) :=
  (WithLp.prod_inner_apply (𝕜 := ℝ) x y).trans ((congrArg₂ (· + ·)
    ((WithLp.prod_inner_apply (𝕜 := ℝ) x.fst y.fst).trans (congrArg₂ (· + ·)
      (WeightedFluxSpace.inner_eq M hα x.fst.fst y.fst.fst)
      (WeightedPotentialSpace.inner_eq M hα x.fst.snd y.fst.snd)))
    (WeightedMultiplierSpace.inner_eq M hα x.snd y.snd)).trans (by ring))

/-- Explicit squared weighted norm identity on `WeightedDiscreteSpace M hα`. -/
theorem norm_sq_weightedDiscreteSpace_eq (M : EW) {α : ℝ} (hα : 0 < α) (x : WDisc M hα) :
    ‖x‖ ^ 2 =
      (∫ z in ΩSet, α * ⟪M.op z (x.fst.fst.val.1 z), x.fst.fst.val.1 z⟫_ℝ) +
        ‖TauCeti.W1p.value x.fst.snd.val.1‖ ^ 2 +
        (∫ z in ΩSet, α * ⟪M.op z (TauCeti.W1p.gradient x.fst.snd.val.1 z),
          TauCeti.W1p.gradient x.fst.snd.val.1 z⟫_ℝ) +
        (∫ z in ΩSet, α⁻¹ * ⟪M.invOp z (x.snd.val.1 z), x.snd.val.1 z⟫_ℝ) :=
  (real_inner_self_eq_norm_sq x).symm.trans ((inner_weightedDiscreteSpace_eq M hα x x).trans
    (congrArg (· + _) (congrArg (· + _)
      (congrArg (_ + ·) (real_inner_self_eq_norm_sq (TauCeti.W1p.value x.fst.snd.val.1))))))

/-- Finite-dimensionality of `WeightedFluxSpace` on a conforming simplex mesh. -/
theorem finiteDimensional_weightedFluxSpace [NeZero d] (M : EW)
    (hmesh : IsConformingSimplexMesh Ω mesh) {α : ℝ} (hα : 0 < α) :
    FiniteDimensional ℝ (WFlux M hα) :=
  have := finiteDimensional_piecewiseConstVecSubspace hmesh
  Module.Finite.equiv (weightedFluxLinearEquiv M hα).symm
/-- Finite-dimensionality of `WeightedPotentialSpace` on a conforming simplex mesh. -/
theorem finiteDimensional_weightedPotentialSpace [NeZero d] (M : EW)
    (hmesh : IsConformingSimplexMesh Ω mesh) {α : ℝ} (hα : 0 < α) :
    FiniteDimensional ℝ (WPot M hα) :=
  have := finiteDimensional_lagrangeP1Subspace hmesh
  Module.Finite.equiv (weightedPotentialLinearEquiv M hα).symm
/-- Finite-dimensionality of `WeightedMultiplierSpace` on a conforming simplex mesh. -/
theorem finiteDimensional_weightedMultiplierSpace [NeZero d] (M : EW)
    (hmesh : IsConformingSimplexMesh Ω mesh) {α : ℝ} (hα : 0 < α) :
    FiniteDimensional ℝ (WMult M hα) :=
  have := finiteDimensional_piecewiseConstVecSubspace hmesh
  Module.Finite.equiv (weightedMultiplierLinearEquiv M hα).symm
/-- Finite-dimensionality of `WeightedPrimalSpace` on a conforming simplex mesh. -/
theorem finiteDimensional_weightedPrimalSpace [NeZero d] (M : EW)
    (hmesh : IsConformingSimplexMesh Ω mesh) {α : ℝ} (hα : 0 < α) :
    FiniteDimensional ℝ (WPrimal M hα) :=
  have := finiteDimensional_weightedFluxSpace M hmesh hα
  have := finiteDimensional_weightedPotentialSpace M hmesh hα
  Module.Finite.equiv (WithLp.linearEquiv 2 ℝ _).symm
/-- Finite-dimensionality of `WeightedDiscreteSpace` on a conforming simplex mesh. -/
theorem finiteDimensional_weightedDiscreteSpace [NeZero d] (M : EW)
    (hmesh : IsConformingSimplexMesh Ω mesh) {α : ℝ} (hα : 0 < α) :
    FiniteDimensional ℝ (WDisc M hα) :=
  have := finiteDimensional_weightedPrimalSpace M hmesh hα
  have := finiteDimensional_weightedMultiplierSpace M hmesh hα
  Module.Finite.equiv (WithLp.linearEquiv 2 ℝ _).symm

/-- Nontriviality of `WeightedPrimalSpace` on a conforming simplex mesh in $\mathbb{R}^d$. -/
theorem nontrivial_weightedPrimalSpace [NeZero d] (M : EW)
    (hmesh : IsConformingSimplexMesh Ω mesh) {α : ℝ} (hα : 0 < α) : Nontrivial (WPrimal M hα) :=
  let ⟨q₀, q₁, hne⟩ := nontrivial_piecewiseConstVecSubspace hmesh
  ⟨⟨WithLp.toLp 2 (⟨q₀⟩, 0), WithLp.toLp 2 (⟨q₁⟩, 0),
    fun h ↦ hne (congrArg (fun x : WPrimal M hα ↦ x.fst.val) h)⟩⟩
/-- Nontriviality of `WeightedDiscreteSpace` on a conforming simplex mesh in $\mathbb{R}^d$. -/
theorem nontrivial_weightedDiscreteSpace [NeZero d] (M : EW)
    (hmesh : IsConformingSimplexMesh Ω mesh) {α : ℝ} (hα : 0 < α) : Nontrivial (WDisc M hα) :=
  let ⟨u₀, u₁, hne⟩ := nontrivial_weightedPrimalSpace M hmesh hα
  ⟨⟨WithLp.toLp 2 (u₀, 0), WithLp.toLp 2 (u₁, 0),
    fun h ↦ hne (congrArg (fun x : WDisc M hα ↦ x.fst) h)⟩⟩

end WeightedSpaces

section WellPosedness

private lemma prod_norm_sq_eq {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] (x : WithLp 2 (E × F)) :
    ‖x‖ ^ 2 = ‖x.fst‖ ^ 2 + ‖x.snd‖ ^ 2 :=
  (real_inner_self_eq_norm_sq x).symm.trans ((WithLp.prod_inner_apply (𝕜 := ℝ) x x).trans
    (congrArg₂ (· + ·) (real_inner_self_eq_norm_sq x.fst) (real_inner_self_eq_norm_sq x.snd)))

private lemma norm_toLp_zero {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] (u : E) (v : F) :
    ‖(WithLp.toLp 2 (u, (0 : F)))‖ = ‖u‖ ∧ ‖(WithLp.toLp 2 ((0 : E), v))‖ = ‖v‖ :=
  ⟨(sq_eq_sq₀ (norm_nonneg _) (norm_nonneg u)).mp ((prod_norm_sq_eq _).trans (by simp)),
   (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg v)).mp ((prod_norm_sq_eq _).trans (by simp))⟩

private lemma abs_l2_inner_le_weighted_mul (M : EW) {α : ℝ} (hα : 0 < α)
    (g : Lp Euc 2 μΩ) (mu : WMult M hα) :
    |⟪g, mu.val.1⟫_ℝ| ≤ Real.sqrt (∫ x in ΩSet, α * ⟪M.op x (g x), g x⟫_ℝ) * ‖mu‖ := by
  let I := ∫ x in ΩSet, α * ⟪M.op x (g x), g x⟫_ℝ
  have hI : 0 ≤ I := weighted_op_integral_nonneg M hα g
  have hmu_sq : ‖mu‖ ^ 2 = ∫ x in ΩSet, α⁻¹ * ⟪M.invOp x (mu.val.1 x), mu.val.1 x⟫_ℝ :=
    (real_inner_self_eq_norm_sq mu).symm.trans (WeightedMultiplierSpace.inner_eq M hα mu mu)
  refine le_of_sq_le_sq ?_ (mul_nonneg (Real.sqrt_nonneg I) (norm_nonneg mu))
  rw [sq_abs, mul_pow, Real.sq_sqrt hI]; refine quad_nonneg_disc hI fun t ↦ ?_
  have hg := (integrable_weighted_vec (memLp_op_apply M) α g g).const_mul (t ^ 2)
  have hc := (L2.integrable_inner (𝕜 := ℝ) g mu.val.1).const_mul (2 * t)
  have hm := integrable_weighted_vec (memLp_invOp_apply M) α⁻¹ mu.val.1 mu.val.1
  have hint : t ^ 2 * I - 2 * t * ⟪g, mu.val.1⟫_ℝ + ‖mu‖ ^ 2 = ∫ x in ΩSet,
      (t ^ 2 * (α * ⟪M.op x (g x), g x⟫_ℝ) - 2 * t * ⟪g x, mu.val.1 x⟫_ℝ +
        α⁻¹ * ⟪M.invOp x (mu.val.1 x), mu.val.1 x⟫_ℝ) := by
    change t ^ 2 * I - 2 * t * (∫ x in ΩSet, ⟪g x, mu.val.1 x⟫_ℝ) + ‖mu‖ ^ 2 = _
    rw [hmu_sq, ← integral_const_mul, ← integral_const_mul,
      ← integral_sub (f := fun x ↦ t ^ 2 * (α * ⟪M.op x (g x), g x⟫_ℝ))
        (g := fun x ↦ 2 * t * ⟪g x, mu.val.1 x⟫_ℝ) hg hc,
      ← integral_add (f := fun x ↦ t ^ 2 * (α * ⟪M.op x (g x), g x⟫_ℝ) -
        2 * t * ⟪g x, mu.val.1 x⟫_ℝ) (hg.sub hc) hm]
  rw [hint]; refine integral_nonneg_of_ae ?_; filter_upwards [M.quad_bounds_ae] with x hx
  have hnn := mul_nonneg (inv_nonneg.mpr hα.le) ((mul_nonneg M.cLow_pos.le (sq_nonneg _)).trans
    (hx ((t * α) • g x + (-1 : ℝ) • M.invOp x (mu.val.1 x))).1)
  have hexp := inner_op_comb M x (t * α) (-1) (g x) (M.invOp x (mu.val.1 x))
  rw [show ⟪M.op x (g x), M.invOp x (mu.val.1 x)⟫_ℝ = ⟪g x, mu.val.1 x⟫_ℝ by
      rw [M.symm x, M.inv_right x],
    show ⟪M.op x (M.invOp x (mu.val.1 x)), M.invOp x (mu.val.1 x)⟫_ℝ =
      ⟪M.invOp x (mu.val.1 x), mu.val.1 x⟫_ℝ by rw [M.inv_right x, real_inner_comm]] at hexp
  have hid : α⁻¹ * ((t * α) ^ 2 * ⟪M.op x (g x), g x⟫_ℝ + 2 * (t * α) * (-1) * ⟪g x, mu.val.1 x⟫_ℝ
      + (-1) ^ 2 * ⟪M.invOp x (mu.val.1 x), mu.val.1 x⟫_ℝ) = t ^ 2 * (α * ⟪M.op x (g x), g x⟫_ℝ)
      - 2 * t * ⟪g x, mu.val.1 x⟫_ℝ + α⁻¹ * ⟪M.invOp x (mu.val.1 x), mu.val.1 x⟫_ℝ := by
    field_simp [hα.ne']; ring
  rw [← hid]; exact hnn.trans_eq (congrArg (α⁻¹ * ·) hexp)

private lemma weightedPrimalForm_bound (M : EW) {α : ℝ} (hα : 0 < α) (vu qw : WPrimal M hα) :
    ‖⟪vu.fst, qw.fst⟫_ℝ + ⟪TauCeti.W1p.value vu.snd.val.1, TauCeti.W1p.value qw.snd.val.1⟫_ℝ‖
      ≤ 1 * ‖vu‖ * ‖qw‖ := by
  rw [Real.norm_eq_abs, one_mul]
  have hval (u : WPot M hα) : ‖TauCeti.W1p.value u.val.1‖ ≤ ‖u‖ := le_of_sq_le_sq
    (by linarith only [
      (real_inner_self_eq_norm_sq u).symm.trans (WeightedPotentialSpace.inner_eq M hα u u),
      (real_inner_self_eq_norm_sq (TauCeti.W1p.value u.val.1)).symm,
      weighted_op_integral_nonneg M hα (TauCeti.W1p.gradient u.val.1)]) (norm_nonneg u)
  have hcs : ‖vu.fst‖ * ‖qw.fst‖ + ‖vu.snd‖ * ‖qw.snd‖ ≤ ‖vu‖ * ‖qw‖ := le_of_sq_le_sq (by
    rw [mul_pow, prod_norm_sq_eq vu, prod_norm_sq_eq qw]
    nlinarith only [sq_nonneg (‖vu.fst‖ * ‖qw.snd‖ - ‖vu.snd‖ * ‖qw.fst‖)]) (by positivity)
  exact (abs_add_le _ _).trans ((add_le_add (abs_real_inner_le_norm vu.fst qw.fst)
    ((abs_real_inner_le_norm _ _).trans (mul_le_mul (hval vu.snd) (hval qw.snd)
      (norm_nonneg _) (norm_nonneg _)))).trans hcs)

/-- Continuous primal bilinear form $a(\cdot, \cdot)$ on `WeightedPrimalSpace M hα`. -/
noncomputable def weightedPrimalForm (M : EW) {α : ℝ} (hα : 0 < α) :
    WPrimal M hα →L[ℝ] WPrimal M hα →L[ℝ] ℝ :=
  LinearMap.mkContinuous₂ (LinearMap.mk₂ ℝ
    (fun vu qw ↦ ⟪vu.fst, qw.fst⟫_ℝ +
      ⟪TauCeti.W1p.value vu.snd.val.1, TauCeti.W1p.value qw.snd.val.1⟫_ℝ)
    (fun v₁ v₂ qw ↦ (congrArg₂ (· + ·) (inner_add_left _ _ _) ((congrArg
      (⟪·, TauCeti.W1p.value qw.snd.val.1⟫_ℝ) (w1p_val_add v₁.snd.val v₂.snd.val)).trans
      (inner_add_left _ _ _))).trans (add_add_add_comm _ _ _ _))
    (fun c vu qw ↦ (congrArg₂ (· + ·) (real_inner_smul_left _ _ c) ((congrArg
      (⟪·, TauCeti.W1p.value qw.snd.val.1⟫_ℝ) (w1p_val_smul c vu.snd.val)).trans
      (real_inner_smul_left _ _ c))).trans (mul_add c _ _).symm)
    (fun vu q₁ q₂ ↦ (congrArg₂ (· + ·) (inner_add_right _ _ _) ((congrArg
      (⟪TauCeti.W1p.value vu.snd.val.1, ·⟫_ℝ) (w1p_val_add q₁.snd.val q₂.snd.val)).trans
      (inner_add_right _ _ _))).trans (add_add_add_comm _ _ _ _))
    (fun c vu qw ↦ (congrArg₂ (· + ·) (real_inner_smul_right _ _ c) ((congrArg
      (⟪TauCeti.W1p.value vu.snd.val.1, ·⟫_ℝ) (w1p_val_smul c qw.snd.val)).trans
      (real_inner_smul_right _ _ c))).trans (mul_add c _ _).symm))
    1 (weightedPrimalForm_bound M hα)

/-- Evaluation formula for `weightedPrimalForm`. -/
@[simp] theorem weightedPrimalForm_apply (M : EW) {α : ℝ} (hα : 0 < α) (vu qw : WPrimal M hα) :
    weightedPrimalForm M hα vu qw =
      ⟪vu.fst, qw.fst⟫_ℝ + ⟪TauCeti.W1p.value vu.snd.val.1, TauCeti.W1p.value qw.snd.val.1⟫_ℝ :=
  by rfl

/-- Operator norm bound `‖weightedPrimalForm M hα‖ ≤ 1`. -/
theorem norm_weightedPrimalForm_le (M : EW) {α : ℝ} (hα : 0 < α) :
    ‖weightedPrimalForm M hα‖ ≤ 1 :=
  ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun vu ↦ ContinuousLinearMap.opNorm_le_bound _
    (by positivity) fun qw ↦ by
      rw [weightedPrimalForm_apply]; exact weightedPrimalForm_bound M hα vu qw

private lemma weightedConstraintForm_bound (M : EW) {α : ℝ} (hα : 0 < α)
    (vu : WPrimal M hα) (mu : WMult M hα) :
    ‖-⟪vu.fst.val.1, mu.val.1⟫_ℝ + ⟪TauCeti.W1p.gradient vu.snd.val.1, mu.val.1⟫_ℝ‖ ≤
      Real.sqrt 2 * ‖vu‖ * ‖mu‖ := by
  rw [Real.norm_eq_abs]
  have hp1 := abs_l2_inner_le_weighted_mul M hα vu.fst.val.1 mu
  rw [← WeightedFluxSpace.inner_eq M hα vu.fst vu.fst, real_inner_self_eq_norm_sq,
    Real.sqrt_sq (norm_nonneg vu.fst)] at hp1
  have hgrad_le : (∫ x in ΩSet, α * ⟪M.op x (TauCeti.W1p.gradient vu.snd.val.1 x),
      TauCeti.W1p.gradient vu.snd.val.1 x⟫_ℝ) ≤ ‖vu.snd‖ ^ 2 := by
    linarith only [(real_inner_self_eq_norm_sq vu.snd).symm.trans
      (WeightedPotentialSpace.inner_eq M hα vu.snd vu.snd),
      @real_inner_self_nonneg _ _ _ (TauCeti.W1p.value vu.snd.val.1)]
  have hg1 := (abs_l2_inner_le_weighted_mul M hα (TauCeti.W1p.gradient vu.snd.val.1) mu).trans
    (mul_le_mul_of_nonneg_right ((Real.sqrt_le_sqrt hgrad_le).trans_eq
      (Real.sqrt_sq (norm_nonneg vu.snd))) (norm_nonneg mu))
  have hsum : ‖vu.fst‖ + ‖vu.snd‖ ≤ Real.sqrt 2 * ‖vu‖ := le_of_sq_le_sq (by
    rw [mul_pow, Real.sq_sqrt zero_le_two, prod_norm_sq_eq vu]
    nlinarith only [sq_nonneg (‖vu.fst‖ - ‖vu.snd‖)]) (by positivity)
  have htri := abs_add_le (-⟪vu.fst.val.1, mu.val.1⟫_ℝ)
    ⟪TauCeti.W1p.gradient vu.snd.val.1, mu.val.1⟫_ℝ
  rw [abs_neg] at htri
  exact htri.trans ((add_le_add hp1 hg1).trans ((add_mul _ _ _).symm.trans_le
    (mul_le_mul_of_nonneg_right hsum (norm_nonneg mu))))

/-- Continuous constraint bilinear form $b((\mathbf{p}, u), \boldsymbol{\mu}) =
-\langle \mathbf{p}, \boldsymbol{\mu} \rangle_{L^2(\Omega)} +
\langle \nabla u, \boldsymbol{\mu} \rangle_{L^2(\Omega)}$. -/
noncomputable def weightedConstraintForm (M : EW) {α : ℝ} (hα : 0 < α) :
    WPrimal M hα →L[ℝ] WMult M hα →L[ℝ] ℝ :=
  LinearMap.mkContinuous₂ (LinearMap.mk₂ ℝ
    (fun vu mu ↦ -⟪vu.fst.val.1, mu.val.1⟫_ℝ + ⟪TauCeti.W1p.gradient vu.snd.val.1, mu.val.1⟫_ℝ)
    (fun v₁ v₂ m ↦ (congrArg₂ (· + ·) (congrArg (-·) ((congrArg (⟪·, m.val.1⟫_ℝ)
      (Submodule.coe_add v₁.fst.val v₂.fst.val)).trans (inner_add_left _ _ _)))
      ((congrArg (⟪·, m.val.1⟫_ℝ) (w1p_grad_add v₁.snd.val v₂.snd.val)).trans
        (inner_add_left _ _ _))).trans (by ring))
    (fun c v m ↦ (congrArg₂ (· + ·) (congrArg (-·) ((congrArg (⟪·, m.val.1⟫_ℝ)
      (Submodule.coe_smul c v.fst.val)).trans (real_inner_smul_left _ _ c)))
      ((congrArg (⟪·, m.val.1⟫_ℝ) (w1p_grad_smul c v.snd.val)).trans
        (real_inner_smul_left _ _ c))).trans (by simp [smul_eq_mul]; ring))
    (fun vu m₁ m₂ ↦ (congrArg₂ (· + ·) (congrArg (-·) ((congrArg (⟪vu.fst.val.1, ·⟫_ℝ)
      (Submodule.coe_add m₁.val m₂.val)).trans (inner_add_right _ _ _))) ((congrArg
      (⟪TauCeti.W1p.gradient vu.snd.val.1, ·⟫_ℝ) (Submodule.coe_add m₁.val m₂.val)).trans
      (inner_add_right _ _ _))).trans (by ring))
    (fun c vu m ↦ (congrArg₂ (· + ·) (congrArg (-·) ((congrArg (⟪vu.fst.val.1, ·⟫_ℝ)
      (Submodule.coe_smul c m.val)).trans (real_inner_smul_right _ _ c)))
      ((congrArg (⟪TauCeti.W1p.gradient vu.snd.val.1, ·⟫_ℝ) (Submodule.coe_smul c m.val)).trans
        (real_inner_smul_right _ _ c))).trans (by simp [smul_eq_mul]; ring)))
    (Real.sqrt 2) (weightedConstraintForm_bound M hα)

/-- Evaluation formula for `weightedConstraintForm`. -/
@[simp] theorem weightedConstraintForm_apply (M : EW) {α : ℝ} (hα : 0 < α)
    (vu : WPrimal M hα) (mu : WMult M hα) :
    weightedConstraintForm M hα vu mu =
      -⟪vu.fst.val.1, mu.val.1⟫_ℝ + ⟪TauCeti.W1p.gradient vu.snd.val.1, mu.val.1⟫_ℝ := by rfl

private lemma weightedSaddleOp_bound (M : EW) {α : ℝ} (hα : 0 < α) (x y : WDisc M hα) :
    ‖weightedPrimalForm M hα x.fst y.fst + weightedConstraintForm M hα y.fst x.snd +
        weightedConstraintForm M hα x.fst y.snd‖ ≤ 2 * ‖x‖ * ‖y‖ := by
  rw [Real.norm_eq_abs]
  have ha : |weightedPrimalForm M hα x.fst y.fst| ≤ ‖x.fst‖ * ‖y.fst‖ := by
    rw [weightedPrimalForm_apply]
    simpa only [one_mul, Real.norm_eq_abs] using weightedPrimalForm_bound M hα x.fst y.fst
  have hb1 : |weightedConstraintForm M hα y.fst x.snd| ≤ Real.sqrt 2 * ‖y.fst‖ * ‖x.snd‖ := by
    rw [weightedConstraintForm_apply]
    exact (Real.norm_eq_abs _).symm.trans_le (weightedConstraintForm_bound M hα y.fst x.snd)
  have hb2 : |weightedConstraintForm M hα x.fst y.snd| ≤ Real.sqrt 2 * ‖x.fst‖ * ‖y.snd‖ := by
    rw [weightedConstraintForm_apply]
    exact (Real.norm_eq_abs _).symm.trans_le (weightedConstraintForm_bound M hα x.fst y.snd)
  refine ((abs_add_le _ _).trans (add_le_add ((abs_add_le _ _).trans (add_le_add ha hb1))
    hb2)).trans (le_of_sq_le_sq ?_ (by positivity))
  have hsos : 0 ≤ 4 * (‖x.fst‖ ^ 2 + ‖x.snd‖ ^ 2) * (‖y.fst‖ ^ 2 + ‖y.snd‖ ^ 2) -
      (‖x.fst‖ * ‖y.fst‖ + Real.sqrt 2 * ‖y.fst‖ * ‖x.snd‖ +
        Real.sqrt 2 * ‖x.fst‖ * ‖y.snd‖) ^ 2 := by
    have hnn : 0 ≤ (Real.sqrt 2 * (‖x.fst‖ * ‖y.fst‖) -
        (‖x.fst‖ * ‖y.snd‖ + ‖y.fst‖ * ‖x.snd‖)) ^ 2 + (‖x.fst‖ * ‖y.snd‖ - ‖y.fst‖ * ‖x.snd‖) ^ 2
        + (2 * (‖x.snd‖ * ‖y.snd‖) - ‖x.fst‖ * ‖y.fst‖) ^ 2 := by positivity
    have hs2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt zero_le_two
    linear_combination hnn +
      (‖x.fst‖ ^ 2 * ‖y.fst‖ ^ 2 + (‖x.fst‖ * ‖y.snd‖ + ‖y.fst‖ * ‖x.snd‖) ^ 2) * hs2
  rw [← prod_norm_sq_eq x, ← prod_norm_sq_eq y] at hsos; linarith only [hsos]

/-- Linearized saddle-point operator $\mathcal{A}_h$ mapping `WeightedDiscreteSpace M hα` into
its continuous dual `StrongDual ℝ (WeightedDiscreteSpace M hα)`. -/
noncomputable def weightedSaddleOp (M : EW) {α : ℝ} (hα : 0 < α) :
    WDisc M hα →L[ℝ] StrongDual ℝ (WDisc M hα) :=
  let fst := WithLp.fstL 2 ℝ (WPrimal M hα) (WMult M hα)
  let snd := WithLp.sndL 2 ℝ (WPrimal M hα) (WMult M hα)
  let raw := (weightedPrimalForm M hα).bilinearComp fst fst +
    (weightedConstraintForm M hα).flip.bilinearComp snd fst +
    (weightedConstraintForm M hα).bilinearComp fst snd
  LinearMap.mkContinuous₂ ((ContinuousLinearMap.coeLM ℝ).comp raw.toLinearMap) 2 fun x y ↦ by
    change ‖weightedPrimalForm M hα x.fst y.fst + weightedConstraintForm M hα y.fst x.snd +
      weightedConstraintForm M hα x.fst y.snd‖ ≤ 2 * ‖x‖ * ‖y‖
    exact weightedSaddleOp_bound M hα x y

/-- Evaluation formula for `weightedSaddleOp`. -/
@[simp] theorem weightedSaddleOp_apply (M : EW) {α : ℝ} (hα : 0 < α) (x y : WDisc M hα) :
    weightedSaddleOp M hα x y = weightedPrimalForm M hα x.fst y.fst +
      weightedConstraintForm M hα y.fst x.snd + weightedConstraintForm M hα x.fst y.snd := by rfl

/-- Symmetry of `weightedSaddleOp M hα`. -/
theorem weightedSaddleOp_symm (M : EW) {α : ℝ} (hα : 0 < α) (x y : WDisc M hα) :
    weightedSaddleOp M hα x y = weightedSaddleOp M hα y x := by
  linarith only [real_inner_comm x.fst.fst y.fst.fst,
    real_inner_comm (TauCeti.W1p.value x.fst.snd.val.1) (TauCeti.W1p.value y.fst.snd.val.1),
    weightedSaddleOp_apply M hα x y, weightedSaddleOp_apply M hα y x,
    weightedPrimalForm_apply M hα x.fst y.fst, weightedPrimalForm_apply M hα y.fst x.fst]

/-- Uniform boundedness of $\mathcal{A}_h$ with continuity constant $c_0 = 2$. -/
theorem weightedSaddleOp_apply_le (M : EW) {α : ℝ} (hα : 0 < α) (x y : WDisc M hα) :
    |weightedSaddleOp M hα x y| ≤ 2 * ‖x‖ * ‖y‖ :=
  (Real.norm_eq_abs _).symm.trans_le
    ((congrArg norm (weightedSaddleOp_apply M hα x y)).trans_le (weightedSaddleOp_bound M hα x y))

/-- Operator norm bound `‖weightedSaddleOp M hα‖ ≤ 2`. -/
theorem norm_weightedSaddleOp_le (M : EW) {α : ℝ} (hα : 0 < α) : ‖weightedSaddleOp M hα‖ ≤ 2 :=
  ContinuousLinearMap.opNorm_le_bound _ zero_le_two fun x ↦ ContinuousLinearMap.opNorm_le_bound _
    (mul_nonneg zero_le_two (norm_nonneg x)) fun y ↦
      (Real.norm_eq_abs _).trans_le (weightedSaddleOp_apply_le M hα x y)

/-- Agreement of `weightedSaddleOp` at `newtonEllipticWeight hmesh hβ r` with
`discreteSaddleForm`. -/
theorem weightedSaddleOp_eq_discreteSaddleForm [NeZero d]
    (hmesh : IsConformingSimplexMesh Ω mesh) {α β : ℝ} (hα : 0 < α) (hβ : 0 < β)
    (r : VecSub) (x y : NewSp hmesh hα hβ r) :
    weightedSaddleOp (newW hmesh hβ r) hα x y = discreteSaddleForm Ω mesh α β r
      (weightedDiscreteLinearEquiv (newW hmesh hβ r) hα x)
      (weightedDiscreteLinearEquiv (newW hmesh hβ r) hα y) := by
  let M := newW hmesh hβ r
  have hint : (∫ z in ΩSet, α * ⟪M.op z (x.fst.fst.val.1 z), y.fst.fst.val.1 z⟫_ℝ) =
      ∫ z in ΩSet, ⟪α • newtonMatrix β (r.1 z) (x.fst.fst.val.1 z), y.fst.fst.val.1 z⟫_ℝ :=
    setIntegral_congr_fun Ω.isOpen.measurableSet fun z _ ↦ (real_inner_smul_left _ _ α).symm
  have hcw1 := weightedConstraintForm_apply M hα y.fst x.snd
  have hcw2 := weightedConstraintForm_apply M hα x.fst y.snd
  have hR := (discreteSaddleForm_def Ω mesh α β r (weightedDiscreteLinearEquiv M hα x)
      (weightedDiscreteLinearEquiv M hα y)).trans (by
    change (∫ z in ΩSet, ⟪α • newtonMatrix β (r.1 z) (x.fst.fst.val.1 z), y.fst.fst.val.1 z⟫_ℝ) -
      ⟪x.snd.val.1, y.fst.fst.val.1⟫_ℝ +
      ⟪TauCeti.W1p.value x.fst.snd.val.1, TauCeti.W1p.value y.fst.snd.val.1⟫_ℝ +
      ⟪x.snd.val.1, TauCeti.W1p.gradient y.fst.snd.val.1⟫_ℝ - ⟪x.fst.fst.val.1, y.snd.val.1⟫_ℝ +
      ⟪TauCeti.W1p.gradient x.fst.snd.val.1, y.snd.val.1⟫_ℝ = _
    exact congrArg (fun I : ℝ ↦ I - ⟪x.snd.val.1, y.fst.fst.val.1⟫_ℝ +
      ⟪TauCeti.W1p.value x.fst.snd.val.1, TauCeti.W1p.value y.fst.snd.val.1⟫_ℝ +
      ⟪x.snd.val.1, TauCeti.W1p.gradient y.fst.snd.val.1⟫_ℝ - ⟪x.fst.fst.val.1, y.snd.val.1⟫_ℝ +
      ⟪TauCeti.W1p.gradient x.fst.snd.val.1, y.snd.val.1⟫_ℝ) hint.symm)
  change weightedSaddleOp M hα x y = discreteSaddleForm Ω mesh α β r
    (weightedDiscreteLinearEquiv M hα x) (weightedDiscreteLinearEquiv M hα y)
  linarith only [weightedSaddleOp_apply M hα x y, weightedPrimalForm_apply M hα x.fst y.fst,
    WeightedFluxSpace.inner_eq M hα x.fst.fst y.fst.fst, hcw1, hcw2, hR,
    congrArg (-·) (real_inner_comm y.fst.fst.val.1 x.snd.val.1),
    real_inner_comm (TauCeti.W1p.gradient y.fst.snd.val.1) x.snd.val.1]

/-- Discrete constraint kernel $Z_h = \ker b \subset \mathbf{V}_h \times U_h$. -/
noncomputable def discreteKernelSubspace (M : EW) {α : ℝ} (hα : 0 < α) :
    Submodule ℝ (WPrimal M hα) := (weightedConstraintForm M hα).ker

/-- Characterization $Z_h = \{ (\mathbf{p}_h, u_h) \in \mathbf{V}_h \times U_h \mid
\mathbf{p}_h = \nabla u_h \}$ on a conforming simplex mesh. -/
theorem mem_discreteKernelSubspace_iff_gradient_eq (M : EW)
    (hmesh : IsConformingSimplexMesh Ω mesh) {α : ℝ} (hα : 0 < α) (vu : WPrimal M hα) :
    vu ∈ discreteKernelSubspace M hα ↔ vu.fst.val.1 = TauCeti.W1p.gradient vu.snd.val.1 := by
  rw [discreteKernelSubspace, LinearMap.mem_ker]
  refine ⟨fun hker ↦ ?_, fun hgrad ↦ by ext mu; simp [hgrad]⟩
  let mu₀ : WMult M hα := ⟨⟨TauCeti.W1p.gradient vu.snd.val.1 - vu.fst.val.1,
    sub_mem (gradient_mem_piecewiseConstVecSubspace hmesh vu.snd.val.2) vu.fst.val.2⟩⟩
  have hev : weightedConstraintForm M hα vu mu₀ = 0 :=
    congrArg (fun f : WMult M hα →L[ℝ] ℝ ↦ f mu₀) hker
  rw [weightedConstraintForm_apply, neg_add_eq_sub, ← inner_sub_left] at hev
  exact (sub_eq_zero.mp (inner_self_eq_zero.mp hev)).symm

/-- Coercivity of the primal bilinear form on $Z_h$ with constant $c_1 = 1/2$. -/
theorem weightedPrimalForm_coercive_on_kernel (M : EW)
    (hmesh : IsConformingSimplexMesh Ω mesh) {α : ℝ} (hα : 0 < α)
    (vu : WPrimal M hα) (hvu : vu ∈ discreteKernelSubspace M hα) :
    (1 / 2 : ℝ) * ‖vu‖ ^ 2 ≤ weightedPrimalForm M hα vu vu := by
  have hp := (mem_discreteKernelSubspace_iff_gradient_eq M hmesh hα vu).mp hvu
  have hint_eq := (congrArg (fun g : Lp Euc 2 μΩ ↦
      ∫ x in ΩSet, α * ⟪M.op x (g x), g x⟫_ℝ) hp.symm).trans
    (WeightedFluxSpace.inner_eq M hα vu.fst vu.fst).symm
  linarith only [prod_norm_sq_eq vu, (real_inner_self_eq_norm_sq vu.fst).symm,
    (real_inner_self_eq_norm_sq vu.snd).symm.trans (WeightedPotentialSpace.inner_eq M hα vu.snd
      vu.snd), hint_eq, @real_inner_self_nonneg _ _ _ (TauCeti.W1p.value vu.snd.val.1),
    weightedPrimalForm_apply M hα vu vu]

/-- Coercivity of $\mathcal{A}_h$ on $Z_h \times \{0\}$ with constant $c_1 = 1/2$. -/
theorem weightedSaddleOp_coercive_on_kernel (M : EW)
    (hmesh : IsConformingSimplexMesh Ω mesh) {α : ℝ} (hα : 0 < α)
    (vu : WPrimal M hα) (hvu : vu ∈ discreteKernelSubspace M hα) :
    (1 / 2 : ℝ) * ‖(WithLp.toLp 2 (vu, (0 : WMult M hα)) : WDisc M hα)‖ ^ 2 ≤
      weightedSaddleOp M hα (WithLp.toLp 2 (vu, 0)) (WithLp.toLp 2 (vu, 0)) := by
  have hop : weightedSaddleOp M hα (WithLp.toLp 2 (vu, (0 : WMult M hα)))
      (WithLp.toLp 2 (vu, 0)) = weightedPrimalForm M hα vu vu := by
    rw [weightedSaddleOp_apply]; change weightedPrimalForm M hα vu vu +
      weightedConstraintForm M hα vu 0 + weightedConstraintForm M hα vu 0 = _
    rw [map_zero, add_zero, add_zero]
  rw [(norm_toLp_zero vu (0 : WMult M hα)).1, hop]
  exact weightedPrimalForm_coercive_on_kernel M hmesh hα vu hvu

private lemma infSup_test_flux_props (M : EW) {α : ℝ} (hα : 0 < α) (lam : WMult M hα) :
    let vu : WPrimal M hα := WithLp.toLp 2 (⟨-(α⁻¹ • M.invVecMap lam.val)⟩, 0)
    weightedConstraintForm M hα vu lam = ‖lam‖ ^ 2 ∧ ‖vu‖ = ‖lam‖ := by
  let q_h : WFlux M hα := ⟨-(α⁻¹ • M.invVecMap lam.val)⟩
  let vu : WPrimal M hα := WithLp.toLp 2 (q_h, 0)
  have h0_grad : TauCeti.W1p.gradient (0 : TauCeti.W1p volume Ω 2) = 0 :=
    (TauCeti.W1p.gradientL_apply _).symm.trans (ContinuousLinearMap.map_zero _)
  have hq_ae : ∀ᵐ x ∂μΩ, q_h.val.1 x = -(α⁻¹ • M.invOp x (lam.val.1 x)) := by
    filter_upwards [Lp.coeFn_neg (α⁻¹ • (M.invVecMap lam.val).1),
      Lp.coeFn_smul α⁻¹ (M.invVecMap lam.val).1, M.invVecMap_coe_ae lam.val] with x hn hs hi
    rw [(congrArg (fun f : Lp Euc 2 μΩ ↦ f x) (rfl : q_h.val.1 = _)).trans hn,
      Pi.neg_apply, hs, Pi.smul_apply, hi]
  have hform : weightedConstraintForm M hα vu lam = ‖lam‖ ^ 2 := by
    have hgrad0 : ⟪TauCeti.W1p.gradient vu.snd.val.1, lam.val.1⟫_ℝ = 0 := by
      have hz : vu.snd.val.1 = (0 : TauCeti.W1p volume Ω 2) := rfl
      rw [hz, h0_grad, inner_zero_left]
    rw [weightedConstraintForm_apply, hgrad0, add_zero, ← real_inner_self_eq_norm_sq lam,
      WeightedMultiplierSpace.inner_eq]
    change -(∫ x in ΩSet, ⟪q_h.val.1 x, lam.val.1 x⟫_ℝ) = _
    rw [← integral_neg]; refine integral_congr_ae ?_; filter_upwards [hq_ae] with x hx
    rw [hx, inner_neg_left, neg_neg, real_inner_smul_left]
  have hq_norm_sq : ‖q_h‖ ^ 2 = ‖lam‖ ^ 2 := by
    rw [← real_inner_self_eq_norm_sq q_h, WeightedFluxSpace.inner_eq,
      ← real_inner_self_eq_norm_sq lam, WeightedMultiplierSpace.inner_eq]
    refine integral_congr_ae ?_; filter_upwards [hq_ae] with x hx
    rw [hx, map_neg, map_smul, inner_neg_left, inner_neg_right, neg_neg, real_inner_smul_left,
      real_inner_smul_right, M.inv_right x (lam.val.1 x), M.invOp_symm x]; field_simp [hα.ne']
  exact ⟨hform, (norm_toLp_zero q_h (0 : WPot M hα)).1.trans
    ((sq_eq_sq₀ (norm_nonneg q_h) (norm_nonneg lam)).mp hq_norm_sq)⟩

/-- Ladyzhenskaya--Babu\v{s}ka--Brezzi inf--sup condition for `weightedConstraintForm M hα` with
constant $c_2 = 1$. -/
theorem weightedConstraintForm_infSup (M : EW) {α : ℝ} (hα : 0 < α) :
    (weightedConstraintForm M hα).flip.SatisfiesInfSupWith 1 := by
  rw [ContinuousLinearMap.satisfiesInfSupWith_iff]
  refine ⟨zero_lt_one, fun lam ↦ ?_⟩; rw [one_mul]
  by_cases hlam : ‖lam‖ = 0; · rw [hlam]; exact norm_nonneg _
  obtain ⟨hform, hvu_norm⟩ := infSup_test_flux_props M hα lam
  let vu : WPrimal M hα := WithLp.toLp 2 (⟨-(α⁻¹ • M.invVecMap lam.val)⟩, 0)
  have h1 : ‖lam‖ ^ 2 ≤ ‖(weightedConstraintForm M hα).flip lam‖ * ‖lam‖ :=
    hform.symm.trans_le ((le_abs_self _).trans
      ((((weightedConstraintForm M hα).flip lam).le_opNorm vu).trans_eq (by rw [hvu_norm])))
  nlinarith only [h1, lt_of_le_of_ne (norm_nonneg lam) (Ne.symm hlam)]

/-- Supremum quotient inf--sup inequality for $\mathcal{A}_h$ with constant $c_2 = 1$. -/
theorem weightedSaddleOp_infSup_sSup [NeZero d] (M : EW)
    (hmesh : IsConformingSimplexMesh Ω mesh) {α : ℝ} (hα : 0 < α) (lam : WMult M hα) :
    1 * ‖(WithLp.toLp 2 ((0 : WPrimal M hα), lam) : WDisc M hα)‖ ≤
      sSup ((fun vu : WPrimal M hα ↦
        weightedSaddleOp M hα (WithLp.toLp 2 (0, lam)) (WithLp.toLp 2 (vu, 0)) /
          ‖(WithLp.toLp 2 (vu, 0) : WDisc M hα)‖) '' {vu : WPrimal M hα | vu ≠ 0}) := by
  have hb_eq (vu : WPrimal M hα) : weightedSaddleOp M hα (WithLp.toLp 2 ((0 : WPrimal M hα), lam))
      (WithLp.toLp 2 (vu, 0)) = weightedConstraintForm M hα vu lam := by
    rw [weightedSaddleOp_apply]; change weightedPrimalForm M hα 0 vu +
      weightedConstraintForm M hα vu lam + weightedConstraintForm M hα 0 0 = _
    rw [map_zero, zero_apply, zero_add, map_zero, add_zero]
  have hbdd : BddAbove ((fun vu : WPrimal M hα ↦
      weightedSaddleOp M hα (WithLp.toLp 2 (0, lam)) (WithLp.toLp 2 (vu, 0)) /
        ‖(WithLp.toLp 2 (vu, 0) : WDisc M hα)‖) '' {vu : WPrimal M hα | vu ≠ 0}) := by
    refine ⟨Real.sqrt 2 * ‖lam‖, ?_⟩; rintro _ ⟨vu, hvu_ne, rfl⟩
    dsimp only; rw [hb_eq, (norm_toLp_zero vu (0 : WMult M hα)).1, div_le_iff₀
      (norm_pos_iff.mpr hvu_ne)]
    have h2 : weightedConstraintForm M hα vu lam ≤ Real.sqrt 2 * ‖vu‖ * ‖lam‖ := by
      rw [weightedConstraintForm_apply]
      exact (le_abs_self _).trans ((Real.norm_eq_abs _).symm.trans_le
        (weightedConstraintForm_bound M hα vu lam))
    linarith only [h2, show Real.sqrt 2 * ‖vu‖ * ‖lam‖ = Real.sqrt 2 * ‖lam‖ * ‖vu‖ by ring]
  rw [(norm_toLp_zero (0 : WPrimal M hα) lam).2, one_mul]
  by_cases hlam : lam = 0
  · subst hlam; rw [norm_zero]; have := nontrivial_weightedPrimalSpace M hmesh hα
    obtain ⟨vu₀, hvu₀⟩ := exists_ne (0 : WPrimal M hα)
    refine le_csSup hbdd ⟨vu₀, hvu₀, ?_⟩; dsimp only; rw [hb_eq, map_zero, zero_div]
  · obtain ⟨hform, htest_norm⟩ := infSup_test_flux_props M hα lam
    let vu_test : WPrimal M hα := WithLp.toLp 2 (⟨-(α⁻¹ • M.invVecMap lam.val)⟩, 0)
    have htest_ne : vu_test ≠ 0 := fun h0 ↦ hlam (norm_eq_zero.mp (by
      rw [← htest_norm]; change ‖vu_test‖ = 0; rw [h0, norm_zero]))
    refine le_csSup hbdd ⟨vu_test, htest_ne, ?_⟩; dsimp only
    rw [hb_eq, (norm_toLp_zero vu_test (0 : WMult M hα)).1]
    change weightedConstraintForm M hα vu_test lam / ‖vu_test‖ = ‖lam‖
    rw [hform, htest_norm, sq, mul_div_cancel_right₀ _ (norm_ne_zero_iff.mpr hlam)]

/-- Uniform upper operator-norm bound $C(c_0) = c_0$ for $\mathcal{A}_h$. -/
def saddleUpperBound (c₀ : ℝ) : ℝ := c₀
/-- Uniform lower Babu\v{s}ka--Brezzi stability constant $c(c_0, c_1, c_2) > 0$. -/
noncomputable def saddleLowerBound (c₀ c₁ c₂ : ℝ) : ℝ :=
  ((1 / c₁ + (1 / c₂) * (1 + c₀ / c₁)) +
    ((1 / c₂) * (1 + c₀ / c₁) + (c₀ / c₂ ^ 2) * (1 + c₀ / c₁)))⁻¹
/-- Positivity of `saddleLowerBound c₀ c₁ c₂` whenever `0 < c₀`, `0 < c₁`, and `0 < c₂`. -/
theorem saddleLowerBound_pos {c₀ c₁ c₂ : ℝ} (hc₀ : 0 < c₀) (hc₁ : 0 < c₁) (hc₂ : 0 < c₂) :
    0 < saddleLowerBound c₀ c₁ c₂ := by dsimp only [saddleLowerBound]; positivity
/-- Definitional formula for `saddleUpperBound`. -/
theorem saddleUpperBound_def (c₀ : ℝ) : saddleUpperBound c₀ = c₀ := by rfl
/-- Definitional formula for `saddleLowerBound`. -/
theorem saddleLowerBound_def (c₀ c₁ c₂ : ℝ) :
    saddleLowerBound c₀ c₁ c₂ = ((1 / c₁ + (1 / c₂) * (1 + c₀ / c₁)) +
      ((1 / c₂) * (1 + c₀ / c₁) + (c₀ / c₂ ^ 2) * (1 + c₀ / c₁)))⁻¹ := by rfl

private noncomputable def discretePrimalInjL (M : EW) {α : ℝ} (hα : 0 < α) :
    WPrimal M hα →L[ℝ] WDisc M hα :=
  LinearMap.mkContinuous ((WithLp.prodContinuousLinearEquiv 2 ℝ (WPrimal M hα)
    (WMult M hα)).symm.toContinuousLinearMap.comp (ContinuousLinearMap.inl ℝ _ _)).toLinearMap 1
    fun vu ↦ le_of_eq ((norm_toLp_zero vu (0 : WMult M hα)).1.trans (one_mul _).symm)
private noncomputable def discreteMultiplierInjL (M : EW) {α : ℝ} (hα : 0 < α) :
    WMult M hα →L[ℝ] WDisc M hα :=
  LinearMap.mkContinuous ((WithLp.prodContinuousLinearEquiv 2 ℝ (WPrimal M hα)
    (WMult M hα)).symm.toContinuousLinearMap.comp (ContinuousLinearMap.inr ℝ _ _)).toLinearMap 1
    fun lam ↦ le_of_eq ((norm_toLp_zero (0 : WPrimal M hα) lam).2.trans (one_mul _).symm)

private lemma complete_weighted_factors [NeZero d] (M : EW)
    (hmesh : IsConformingSimplexMesh Ω mesh) {α : ℝ} (hα : 0 < α) :
    CompleteSpace (WPrimal M hα) ∧ CompleteSpace (WMult M hα) :=
  have := finiteDimensional_weightedPrimalSpace M hmesh hα
  have := finiteDimensional_weightedMultiplierSpace M hmesh hα
  ⟨FiniteDimensional.completeSpace ℝ _, FiniteDimensional.completeSpace ℝ _⟩

private lemma brezziSolution_weighted_norm_le (M : EW)
    (hmesh : IsConformingSimplexMesh Ω mesh) {α : ℝ} (hα : 0 < α)
    [CompleteSpace (WPrimal M hα)] [CompleteSpace (WMult M hα)] (ℓ : StrongDual ℝ (WDisc M hα)) :
    ‖(WithLp.toLp 2 (ContinuousLinearMap.brezziSolution (weightedPrimalForm M hα)
      (weightedConstraintForm M hα) one_half_pos
      (weightedPrimalForm_coercive_on_kernel M hmesh hα) (weightedConstraintForm_infSup M hα)
      (ℓ.comp (discretePrimalInjL M hα)) (ℓ.comp (discreteMultiplierInjL M hα))) :
      WDisc M hα)‖ ≤ (saddleLowerBound 2 (1 / 2) 1)⁻¹ * ‖ℓ‖ := by
  let a := weightedPrimalForm M hα; let b := weightedConstraintForm M hα
  let ha := weightedPrimalForm_coercive_on_kernel M hmesh hα
  let hb := weightedConstraintForm_infSup M hα
  let inl := discretePrimalInjL M hα; let inr := discreteMultiplierInjL M hα
  let sol : WDisc M hα := WithLp.toLp 2
    (ContinuousLinearMap.brezziSolution a b one_half_pos ha hb (ℓ.comp inl) (ℓ.comp inr))
  have hfl : ‖ℓ.comp inl‖ ≤ ‖ℓ‖ := (ℓ.opNorm_comp_le inl).trans
    ((mul_le_mul_of_nonneg_left (LinearMap.mkContinuous_norm_le _ zero_le_one _)
      (norm_nonneg ℓ)).trans_eq (mul_one _))
  have hgl : ‖ℓ.comp inr‖ ≤ ‖ℓ‖ := (ℓ.opNorm_comp_le inr).trans
    ((mul_le_mul_of_nonneg_left (LinearMap.mkContinuous_norm_le _ zero_le_one _)
      (norm_nonneg ℓ)).trans_eq (mul_one _))
  have ha_le : ‖a‖ ≤ 1 := norm_weightedPrimalForm_le M hα
  have hp := (congrArg norm (ContinuousLinearMap.brezziSolution_fst a b one_half_pos ha hb
    (ℓ.comp inl) (ℓ.comp inr))).trans_le
    (ContinuousLinearMap.norm_brezziPrimal_le a b one_half_pos ha hb _ _)
  have hm := (congrArg norm (ContinuousLinearMap.brezziSolution_snd a b one_half_pos ha hb
    (ℓ.comp inl) (ℓ.comp inr))).trans_le
    (ContinuousLinearMap.norm_brezziMultiplier_le a b one_half_pos ha hb _ _)
  have hsol_le : ‖sol‖ ≤ ‖sol.fst‖ + ‖sol.snd‖ := le_of_sq_le_sq
    ((prod_norm_sq_eq sol).trans_le (by
      nlinarith only [mul_nonneg (norm_nonneg sol.fst) (norm_nonneg sol.snd)])) (by positivity)
  have hc3 : 1 / (1 : ℝ) * (1 + ‖a‖ / (1 / 2)) ≤ 3 := by linarith only [ha_le]
  have hc3a : ‖a‖ / (1 : ℝ) ^ 2 * (1 + ‖a‖ / (1 / 2)) ≤ 3 := by
    rw [one_pow, div_one]; exact (mul_le_mul ha_le (by linarith only [ha_le])
      (by positivity) zero_le_one).trans_eq (one_mul _)
  have hfst : ‖sol.fst‖ ≤ 2 * ‖ℓ‖ + 3 * ‖ℓ‖ := hp.trans (add_le_add
    (by rw [one_div_one_div]; exact mul_le_mul_of_nonneg_left hfl zero_le_two)
    (mul_le_mul hc3 hgl (norm_nonneg _) zero_le_three))
  have hsnd : ‖sol.snd‖ ≤ 3 * ‖ℓ‖ + 3 * ‖ℓ‖ := hm.trans (add_le_add
    (mul_le_mul hc3 hfl (norm_nonneg _) zero_le_three)
    (mul_le_mul hc3a hgl (norm_nonneg _) zero_le_three))
  change ‖sol‖ ≤ (saddleLowerBound 2 (1 / 2) 1)⁻¹ * ‖ℓ‖
  rw [show (saddleLowerBound 2 (1 / 2) 1)⁻¹ = (22 : ℝ) by norm_num [saddleLowerBound]]
  linarith only [hsol_le, hfst, hsnd, norm_nonneg ℓ]

/-- Babu\v{s}ka--Brezzi topological linear isomorphism $\mathcal{A}_h : X_r \simeq X_r^*$ on a
conforming simplex mesh. -/
noncomputable def weightedSaddleEquiv [NeZero d] (M : EW)
    (hmesh : IsConformingSimplexMesh Ω mesh) {α : ℝ} (hα : 0 < α) :
    WDisc M hα ≃L[ℝ] StrongDual ℝ (WDisc M hα) :=
  have ⟨_, _⟩ := complete_weighted_factors M hmesh hα
  let a := weightedPrimalForm M hα; let b := weightedConstraintForm M hα
  let ha := weightedPrimalForm_coercive_on_kernel M hmesh hα
  let hb := weightedConstraintForm_infSup M hα
  let inl := discretePrimalInjL M hα; let inr := discreteMultiplierInjL M hα
  let sol (ℓ : StrongDual ℝ (WDisc M hα)) : WDisc M hα := WithLp.toLp 2
    (ContinuousLinearMap.brezziSolution a b one_half_pos ha hb (ℓ.comp inl) (ℓ.comp inr))
  have hright (ℓ : StrongDual ℝ (WDisc M hα)) : weightedSaddleOp M hα (sol ℓ) = ℓ := by
    ext y
    have hy : y = inl y.fst + inr y.snd :=
      WithLp.ofLp_injective 2 (Prod.ext (add_zero y.fst).symm (zero_add y.snd).symm)
    have hlhs := weightedSaddleOp_apply M hα (sol ℓ) y
    rw [show (sol ℓ).fst = _ from ContinuousLinearMap.brezziSolution_fst _ _ _ _ _ _ _,
      show (sol ℓ).snd = _ from ContinuousLinearMap.brezziSolution_snd _ _ _ _ _ _ _] at hlhs
    exact hlhs.trans ((congrArg₂ (· + ·) (ContinuousLinearMap.brezziPrimal_eq a b one_half_pos
      ha hb _ _ y.fst) (ContinuousLinearMap.brezziConstraint_eq a b one_half_pos ha hb _ _
        y.snd)).trans ((congrArg ℓ hy).trans (map_add ℓ (inl y.fst) (inr y.snd))).symm)
  have hleft (x : WDisc M hα) : sol (weightedSaddleOp M hα x) = x :=
    congrArg (WithLp.toLp 2) (ContinuousLinearMap.eq_brezziSolution one_half_pos ha hb
      (f := (weightedSaddleOp M hα x).comp inl) (g := (weightedSaddleOp M hα x).comp inr)
      (up := (x.fst, x.snd))
      (fun vu ↦ by change _ = weightedSaddleOp M hα x (inl vu); rw [weightedSaddleOp_apply]
                   change _ = a x.fst vu + b vu x.snd + b x.fst 0; rw [map_zero, add_zero])
      (fun lam ↦ by change _ = weightedSaddleOp M hα x (inr lam); rw [weightedSaddleOp_apply]
                    change _ = a x.fst 0 + b 0 x.snd + b x.fst lam
                    rw [map_zero, map_zero, zero_apply, zero_add, zero_add])).symm
  ContinuousLinearEquiv.equivOfInverse (weightedSaddleOp M hα) (LinearMap.mkContinuous
    { toFun := sol
      map_add' := fun ℓ₁ ℓ₂ ↦ (Function.LeftInverse.injective hleft) (by
        rw [map_add, hright, hright, hright])
      map_smul' := fun c ℓ ↦ (Function.LeftInverse.injective hleft) (by
        rw [map_smul, hright, hright]; rfl) }
    (saddleLowerBound 2 (1 / 2) 1)⁻¹ (brezziSolution_weighted_norm_le M hmesh hα)) hleft hright

/-- Evaluation of `weightedSaddleEquiv` agrees with `weightedSaddleOp`. -/
@[simp] theorem weightedSaddleEquiv_apply [NeZero d] (M : EW)
    (hmesh : IsConformingSimplexMesh Ω mesh) {α : ℝ} (hα : 0 < α) (x : WDisc M hα) :
    weightedSaddleEquiv M hmesh hα x = weightedSaddleOp M hα x := by rfl

/-- Uniform operator norm bound `‖weightedSaddleEquiv M hmesh hα‖ ≤ saddleUpperBound 2`. -/
theorem norm_weightedSaddleEquiv_le [NeZero d] (M : EW)
    (hmesh : IsConformingSimplexMesh Ω mesh) {α : ℝ} (hα : 0 < α) :
    ‖(weightedSaddleEquiv M hmesh hα : WDisc M hα →L[ℝ] StrongDual ℝ (WDisc M hα))‖ ≤
      saddleUpperBound 2 := norm_weightedSaddleOp_le M hα

/-- Uniform inverse-operator norm bound
`‖(weightedSaddleEquiv M hmesh hα).symm‖ ≤ (saddleLowerBound 2 (1 / 2) 1)⁻¹`. -/
theorem norm_weightedSaddleEquiv_symm_le [NeZero d] (M : EW)
    (hmesh : IsConformingSimplexMesh Ω mesh) {α : ℝ} (hα : 0 < α) :
    ‖((weightedSaddleEquiv M hmesh hα).symm : StrongDual ℝ (WDisc M hα) →L[ℝ] WDisc M hα)‖ ≤
      (saddleLowerBound 2 (1 / 2) 1)⁻¹ :=
  have ⟨_, _⟩ := complete_weighted_factors M hmesh hα
  ((weightedSaddleEquiv M hmesh hα).symm : StrongDual ℝ (WDisc M hα) →L[ℝ] WDisc M hα)
    |>.opNorm_le_bound (inv_nonneg.mpr (saddleLowerBound_pos (by norm_num) one_half_pos
      zero_lt_one).le) (brezziSolution_weighted_norm_le M hmesh hα)

/-- Linearized Newton saddle-point operator $\mathcal{A}_h(\mathbf{r}) : X_r \to X_r^*$. -/
@[expose] noncomputable def discreteSaddleOp [NeZero d] (hmesh : IsConformingSimplexMesh Ω mesh)
    {α β : ℝ} (hα : 0 < α) (hβ : 0 < β) (r : VecSub) :
    NewSp hmesh hα hβ r →L[ℝ] StrongDual ℝ (NewSp hmesh hα hβ r) :=
  weightedSaddleOp (newW hmesh hβ r) hα
/-- Evaluation of `discreteSaddleOp` agrees with `weightedSaddleOp` at `newtonEllipticWeight`. -/
@[simp] theorem discreteSaddleOp_apply [NeZero d] (hmesh : IsConformingSimplexMesh Ω mesh)
    {α β : ℝ} (hα : 0 < α) (hβ : 0 < β) (r : VecSub) (x y : NewSp hmesh hα hβ r) :
    discreteSaddleOp hmesh hα hβ r x y = weightedSaddleOp (newW hmesh hβ r) hα x y := by rfl
/-- Uniform boundedness of $\mathcal{A}_h(\mathbf{r})$ with continuity constant $c_0 = 2$. -/
theorem discreteSaddleOp_apply_le [NeZero d] (hmesh : IsConformingSimplexMesh Ω mesh)
    {α β : ℝ} (hα : 0 < α) (hβ : 0 < β) (r : VecSub) (x y : NewSp hmesh hα hβ r) :
    |discreteSaddleOp hmesh hα hβ r x y| ≤ 2 * ‖x‖ * ‖y‖ :=
  weightedSaddleOp_apply_le (newW hmesh hβ r) hα x y
/-- Coercivity of $\mathcal{A}_h(\mathbf{r})$ on $Z_h \times \{0\}$ with constant $c_1 = 1/2$. -/
theorem discreteSaddleOp_coercive_on_kernel [NeZero d] (hmesh : IsConformingSimplexMesh Ω mesh)
    {α β : ℝ} (hα : 0 < α) (hβ : 0 < β) (r : VecSub) (vu : WPrimal (newW hmesh hβ r) hα)
    (hvu : vu ∈ discreteKernelSubspace (newW hmesh hβ r) hα) :
    (1 / 2 : ℝ) * ‖(WithLp.toLp 2 (vu, 0) : NewSp hmesh hα hβ r)‖ ^ 2 ≤
      discreteSaddleOp hmesh hα hβ r (WithLp.toLp 2 (vu, 0)) (WithLp.toLp 2 (vu, 0)) :=
  weightedSaddleOp_coercive_on_kernel (newW hmesh hβ r) hmesh hα vu hvu
/-- Supremum quotient inf--sup condition for $\mathcal{A}_h(\mathbf{r})$ with constant $c_2 = 1$.
-/
theorem discreteSaddleOp_infSup_sSup [NeZero d] (hmesh : IsConformingSimplexMesh Ω mesh)
    {α β : ℝ} (hα : 0 < α) (hβ : 0 < β) (r : VecSub) (lam : WMult (newW hmesh hβ r) hα) :
    1 * ‖(WithLp.toLp 2 (0, lam) : NewSp hmesh hα hβ r)‖ ≤
      sSup ((fun vu : WPrimal (newW hmesh hβ r) hα ↦
        discreteSaddleOp hmesh hα hβ r (WithLp.toLp 2 (0, lam)) (WithLp.toLp 2 (vu, 0)) /
          ‖(WithLp.toLp 2 (vu, 0) : NewSp hmesh hα hβ r)‖) ''
        {vu : WPrimal (newW hmesh hβ r) hα | vu ≠ 0}) :=
  weightedSaddleOp_infSup_sSup (newW hmesh hβ r) hmesh hα lam
/-- Topological linear isomorphism $\mathcal{A}_h(\mathbf{r}) : X_r \simeq X_r^*$. -/
@[expose] noncomputable def discreteSaddleEquiv [NeZero d] (hmesh : IsConformingSimplexMesh Ω mesh)
    {α β : ℝ} (hα : 0 < α) (hβ : 0 < β) (r : VecSub) :
    NewSp hmesh hα hβ r ≃L[ℝ] StrongDual ℝ (NewSp hmesh hα hβ r) :=
  weightedSaddleEquiv (newW hmesh hβ r) hmesh hα
/-- Evaluation of `discreteSaddleEquiv` agrees with `discreteSaddleOp`. -/
@[simp] theorem discreteSaddleEquiv_apply [NeZero d] (hmesh : IsConformingSimplexMesh Ω mesh)
    {α β : ℝ} (hα : 0 < α) (hβ : 0 < β) (r : VecSub) (x : NewSp hmesh hα hβ r) :
    discreteSaddleEquiv hmesh hα hβ r x = discreteSaddleOp hmesh hα hβ r x := by rfl
/-- Uniform operator norm bound `‖discreteSaddleEquiv hmesh hα hβ r‖ ≤ saddleUpperBound 2`. -/
theorem norm_discreteSaddleEquiv_le [NeZero d] (hmesh : IsConformingSimplexMesh Ω mesh)
    {α β : ℝ} (hα : 0 < α) (hβ : 0 < β) (r : VecSub) :
    ‖(discreteSaddleEquiv hmesh hα hβ r : NewSp hmesh hα hβ r →L[ℝ]
        StrongDual ℝ (NewSp hmesh hα hβ r))‖ ≤ saddleUpperBound 2 :=
  norm_weightedSaddleEquiv_le (newW hmesh hβ r) hmesh hα
/-- Uniform inverse-operator norm bound
`‖(discreteSaddleEquiv hmesh hα hβ r).symm‖ ≤ (saddleLowerBound 2 (1 / 2) 1)⁻¹`. -/
theorem norm_discreteSaddleEquiv_symm_le [NeZero d] (hmesh : IsConformingSimplexMesh Ω mesh)
    {α β : ℝ} (hα : 0 < α) (hβ : 0 < β) (r : VecSub) :
    ‖((discreteSaddleEquiv hmesh hα hβ r).symm : StrongDual ℝ (NewSp hmesh hα hβ r) →L[ℝ]
        NewSp hmesh hα hβ r)‖ ≤ (saddleLowerBound 2 (1 / 2) 1)⁻¹ :=
  norm_weightedSaddleEquiv_symm_le (newW hmesh hβ r) hmesh hα

private noncomputable def discreteNewtonRhsLM [IsFiniteMeasure μΩ] (α β : ℝ) (hβ : 0 < β)
    (f : Lp ℝ 2 μΩ) (x_n : VecSub × P1Sub × MultSub) : (VecSub × P1Sub × MultSub) →ₗ[ℝ] ℝ where
  toFun := discreteNewtonRhs Ω mesh α β hβ f x_n
  map_add' y₁ y₂ :=
    have h1 : discreteResidualP Ω mesh α β hβ x_n.1 x_n.2.2 (y₁ + y₂).1 =
        discreteResidualP Ω mesh α β hβ x_n.1 x_n.2.2 y₁.1 +
          discreteResidualP Ω mesh α β hβ x_n.1 x_n.2.2 y₂.1 := by
      simp only [discreteResidualP_def]
      exact (congrArg (⟪-regFluxLp Ω α β hβ x_n.1.1 + x_n.2.2.1, ·⟫_ℝ)
        (Submodule.coe_add y₁.1 y₂.1)).trans (inner_add_right _ _ _)
    have h2 : discreteResidualU Ω mesh f x_n.2.1 x_n.2.2 (y₁ + y₂).2.1 =
        discreteResidualU Ω mesh f x_n.2.1 x_n.2.2 y₁.2.1 +
          discreteResidualU Ω mesh f x_n.2.1 x_n.2.2 y₂.2.1 := by
      simp only [discreteResidualU_def]
      exact (congrArg₂ (· - ·)
        ((congrArg (⟪f - TauCeti.W1p.value x_n.2.1.1, ·⟫_ℝ) (w1p_val_add y₁.2.1 y₂.2.1)).trans
          (inner_add_right _ _ _))
        ((congrArg (⟪x_n.2.2.1, ·⟫_ℝ) (w1p_grad_add y₁.2.1 y₂.2.1)).trans
          (inner_add_right _ _ _))).trans (sub_add_sub_comm _ _ _ _).symm
    have h3 : discreteResidualLam Ω mesh x_n.1 x_n.2.1 (y₁ + y₂).2.2 =
        discreteResidualLam Ω mesh x_n.1 x_n.2.1 y₁.2.2 +
          discreteResidualLam Ω mesh x_n.1 x_n.2.1 y₂.2.2 := by
      simp only [discreteResidualLam_def]
      exact (congrArg (⟪x_n.1.1 - TauCeti.W1p.gradient x_n.2.1.1, ·⟫_ℝ)
        (Submodule.coe_add y₁.2.2 y₂.2.2)).trans (inner_add_right _ _ _)
    (discreteNewtonRhs_def Ω mesh α β hβ f x_n (y₁ + y₂)).trans
      ((congrArg₂ (· + ·) (congrArg₂ (· + ·) h1 h2) h3).trans
        ((add_add_add_comm _ _ _ _ |>.trans (by ring)).trans
          (congrArg₂ (· + ·) (discreteNewtonRhs_def Ω mesh α β hβ f x_n y₁).symm
            (discreteNewtonRhs_def Ω mesh α β hβ f x_n y₂).symm)))
  map_smul' c y :=
    have h1 : discreteResidualP Ω mesh α β hβ x_n.1 x_n.2.2 (c • y).1 =
        c * discreteResidualP Ω mesh α β hβ x_n.1 x_n.2.2 y.1 := by
      simp only [discreteResidualP_def]
      exact (congrArg (⟪-regFluxLp Ω α β hβ x_n.1.1 + x_n.2.2.1, ·⟫_ℝ)
        (Submodule.coe_smul c y.1)).trans (real_inner_smul_right _ _ c)
    have h2 : discreteResidualU Ω mesh f x_n.2.1 x_n.2.2 (c • y).2.1 =
        c * discreteResidualU Ω mesh f x_n.2.1 x_n.2.2 y.2.1 := by
      simp only [discreteResidualU_def]
      exact (congrArg₂ (· - ·)
        ((congrArg (⟪f - TauCeti.W1p.value x_n.2.1.1, ·⟫_ℝ) (w1p_val_smul c y.2.1)).trans
          (real_inner_smul_right _ _ c))
        ((congrArg (⟪x_n.2.2.1, ·⟫_ℝ) (w1p_grad_smul c y.2.1)).trans
          (real_inner_smul_right _ _ c))).trans (mul_sub _ _ _).symm
    have h3 : discreteResidualLam Ω mesh x_n.1 x_n.2.1 (c • y).2.2 =
        c * discreteResidualLam Ω mesh x_n.1 x_n.2.1 y.2.2 := by
      simp only [discreteResidualLam_def]
      exact (congrArg (⟪x_n.1.1 - TauCeti.W1p.gradient x_n.2.1.1, ·⟫_ℝ)
        (Submodule.coe_smul c y.2.2)).trans (real_inner_smul_right _ _ c)
    (discreteNewtonRhs_def Ω mesh α β hβ f x_n (c • y)).trans
      ((congrArg₂ (· + ·) (congrArg₂ (· + ·) h1 h2) h3).trans
        ((by ring : _ = c * _).trans
          (congrArg (c * ·) (discreteNewtonRhs_def Ω mesh α β hβ f x_n y).symm)))

/-- Well-posedness of each discrete Newton iteration: for any iterate
$x_h^n = (\mathbf{p}_h^n, u_h^n, \boldsymbol{\lambda}_h^n) \in X_h$, the linearized discrete
system admits a unique solution $\delta x_h^n \in X_h$. -/
theorem existsUnique_solvesDiscreteNewtonStep [NeZero d]
    (hmesh : IsConformingSimplexMesh Ω mesh) [IsFiniteMeasure μΩ]
    {α β : ℝ} (hα : 0 < α) (hβ : 0 < β) (f : Lp ℝ 2 μΩ) (x_n : VecSub × P1Sub × MultSub) :
    ∃! dx_n : VecSub × P1Sub × MultSub, SolvesDiscreteNewtonStep Ω mesh α β hβ f x_n dx_n := by
  let M := newW hmesh hβ x_n.1; let e := weightedDiscreteLinearEquiv M hα
  have := finiteDimensional_weightedDiscreteSpace M hmesh hα
  let ℓ : StrongDual ℝ (WDisc M hα) :=
    ((discreteNewtonRhsLM α β hβ f x_n).comp e.toLinearMap).toContinuousLinearMap
  let eqv := weightedSaddleEquiv M hmesh hα
  refine ⟨e (eqv.symm ℓ), ?_, ?_⟩
  · dsimp only; rw [solvesDiscreteNewtonStep_iff]; intro y_h
    have h1 := (congrArg (fun φ : StrongDual ℝ (WDisc M hα) ↦ φ (e.symm y_h))
      (weightedSaddleEquiv_apply M hmesh hα (eqv.symm ℓ))).trans
      (weightedSaddleOp_eq_discreteSaddleForm hmesh hα hβ x_n.1 (eqv.symm ℓ) (e.symm y_h))
    have hev := congrArg (fun φ : StrongDual ℝ (WDisc M hα) ↦ φ (e.symm y_h))
      (eqv.apply_symm_apply ℓ)
    exact (congrArg (discreteSaddleForm Ω mesh α β x_n.1 (e (eqv.symm ℓ)))
      (e.apply_symm_apply y_h).symm).trans ((h1.symm.trans hev).trans
      (congrArg (discreteNewtonRhs Ω mesh α β hβ f x_n) (e.apply_symm_apply y_h)))
  · intro dx' hdx'; rw [solvesDiscreteNewtonStep_iff] at hdx'
    refine e.symm_apply_eq.mp (eqv.injective ((ContinuousLinearMap.ext fun y ↦ ?_).trans
      (eqv.apply_symm_apply ℓ).symm))
    exact ((congrArg (fun φ : StrongDual ℝ (WDisc M hα) ↦ φ y)
      (weightedSaddleEquiv_apply M hmesh hα (e.symm dx'))).trans
      (weightedSaddleOp_eq_discreteSaddleForm hmesh hα hβ x_n.1 (e.symm dx') y)).trans
      ((congrArg (fun z ↦ discreteSaddleForm Ω mesh α β x_n.1 z (e y))
        (e.apply_symm_apply dx')).trans (hdx' (e y)))

end WellPosedness

end Papers.arxiv_2208_01390
