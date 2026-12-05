module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Huibin Chang, Li Yang, Stefano Marchesini, "Fast Iterative Algorithms for Blind Phase Retrieval: A
survey", arXiv:2211.06619 (v1), https://arxiv.org/abs/2211.06619. Original paper copyright (c)
2022 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original authors is implied. See README.md. -/

public import Papers.arxiv_2211_06619.BilinearOperators
public import Papers.arxiv_2211_06619.FROGConvolutionalAndCoded
public import Papers.arxiv_2211_06619.MetricsAndProximal

import Mathlib.Analysis.InnerProductSpace.Calculus

/-!
# Alternating Projection, Douglas–Rachford, RAAR, and PIE Algorithms for BPR

Formalization of Sections 3.1 and 3.2 of Chang, Yang, and Marchesini (`arXiv:2211.06619v1`):

1. **Real inner-product and Fréchet derivative helpers**: `norm_sub_complex_sq`,
   `norm_add_complex_sq`, and `hasFDerivAt_half_norm_map_sub_sq`.
2. **Section 3.1: Alternating Projection (AP), DR, and RAAR**:
   `modulusConstraintSet`, `bilinearConstraintSet`, `ptychoExitWaveSet`, `modulusProj` with metric
   projection optimality (`isMinOn_modulusProj`, `eq_modulusProj_of_norm_sub_le`),
   `tikhonovEquiv`, `isMinOn_tikhonovSubsolver`, `tikhonovLSObj_unreg_iff_norm_le`, `ptychoLSObj`
   and closed-form subsolvers (`isMinOn_ptychoSubsolverW`, `isMinOn_ptychoSubsolverU`,
   `isMinOn_ptychoSubsolverU_zero`), `apStepLiteral`, `apStepStandard`,
   `erratum_ap_step2_literal_counterexample`, `drStep`, and `raarStep`.
3. **Section 3.2: ePIE and rPIE Algorithms**:
   `frameLSObj`, exact partial derivatives (`hasFDerivAt_frameLSObj_w`, `hasFDerivAt_frameLSObj_u`),
   `patchCLM_vecConj`, `ePIEStep`, `rPIEStep`, `rPIEStep_one_eq_ePIEStep`,
   `rPIE_denominators_pos`, `cdi_epie_vs_ap`, and the 3-frame overlapping ptychography witness
   `alternatingProjection_witness`.

## Main declarations

- `Papers.arxiv_2211_06619.norm_sub_complex_sq`, `Papers.arxiv_2211_06619.norm_add_complex_sq`,
  `Papers.arxiv_2211_06619.hasFDerivAt_half_norm_map_sub_sq`.
- `Papers.arxiv_2211_06619.modulusConstraintSet`,
  `Papers.arxiv_2211_06619.bilinearConstraintSet`, `Papers.arxiv_2211_06619.ptychoExitWaveSet`,
  `Papers.arxiv_2211_06619.modulusProj`, `Papers.arxiv_2211_06619.isMinOn_modulusProj`,
  `Papers.arxiv_2211_06619.ptychoLSObj`, `Papers.arxiv_2211_06619.tikhonovEquiv`,
  `Papers.arxiv_2211_06619.isMinOn_tikhonovSubsolver`,
  `Papers.arxiv_2211_06619.tikhonovLSObj_unreg_iff_norm_le`,
  `Papers.arxiv_2211_06619.isMinOn_ptychoSubsolverW`,
  `Papers.arxiv_2211_06619.isMinOn_ptychoSubsolverU`, `Papers.arxiv_2211_06619.apStepLiteral`,
  `Papers.arxiv_2211_06619.apStepStandard`,
  `Papers.arxiv_2211_06619.erratum_ap_step2_literal_counterexample`,
  `Papers.arxiv_2211_06619.drStep`, `Papers.arxiv_2211_06619.raarStep`.
- `Papers.arxiv_2211_06619.frameLSObj`, `Papers.arxiv_2211_06619.hasFDerivAt_frameLSObj_w`,
  `Papers.arxiv_2211_06619.hasFDerivAt_frameLSObj_u`, `Papers.arxiv_2211_06619.ePIEStep`,
  `Papers.arxiv_2211_06619.rPIEStep`, `Papers.arxiv_2211_06619.rPIEStep_one_eq_ePIEStep`,
  `Papers.arxiv_2211_06619.cdi_epie_vs_ap`,
  `Papers.arxiv_2211_06619.alternatingProjection_witness`.

## Source correspondence

`main_arxiv.tex` (`arXiv:2211.06619v1`), Sections 3.1–3.2:
- `\label{eqX}`, `\label{eq:subsolverAP-general}`: `modulusConstraintSet`,
  `bilinearConstraintSet`, `ptychoExitWaveSet`, `modulusProj`, `isMinOn_modulusProj`,
  `ptychoLSObj`, `tikhonovEquiv`, `isMinOn_tikhonovSubsolver`, `tikhonovLSObj_unreg_iff_norm_le`,
  `isMinOn_ptychoSubsolverW`, `isMinOn_ptychoSubsolverU`, `apStepLiteral`, `apStepStandard`,
  `erratum_ap_step2_literal_counterexample`, `drStep`, `raarStep`.
- `\label{eq:ePIE}`, `\label{eq:rPIE}`: `frameLSObj`, `hasFDerivAt_frameLSObj_w`,
  `hasFDerivAt_frameLSObj_u`, `patchCLM_vecConj`, `ePIEStep`, `rPIEStep`,
  `rPIEStep_one_eq_ePIEStep`, `cdi_epie_vs_ap`.

## Formalization Notes

* **AP Step 2 argument (Section 3.1, `main_arxiv.tex`, line 425)**: prints
  `\Psi^{k+1} = \widehat{\mathcal P}_1(\Psi^k)` (independent of `\widehat\Psi^k`) instead of
  `\widehat{\mathcal P}_1(\widehat\Psi^k)`. On the 3-frame `ZMod 2`/`ZMod 4` ptychography witness
  (`ptychoOp (ZMod.unitaryDFT 2) witnessPatch probeWitness sampleWitness`), `apStepLiteral` ignores
  `\widehat\Psi^k` and fails to minimize distance to `\widehat\Psi^k` over `modulusConstraintSet`
  (`erratum_ap_step2_literal_counterexample`), whereas `apStepStandard` attains the projection
  minimum (`isMinOn_modulusProj`).
-/

public section

noncomputable section

open scoped BigOperators InnerProductSpace Matrix NNReal

namespace Papers.arxiv_2211_06619

/-- Real inner-product expansion for `‖a - b‖ ^ 2` on a complex inner product space. -/
lemma norm_sub_complex_sq {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    (a b : E) : ‖a - b‖ ^ 2 = ‖a‖ ^ 2 - 2 * (⟪a, b⟫_ℂ).re + ‖b‖ ^ 2 := by
  simpa only [RCLike.re_to_complex] using norm_sub_sq (𝕜 := ℂ) a b

/-- Real inner-product expansion for `‖a + b‖ ^ 2` on a complex inner product space. -/
lemma norm_add_complex_sq {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    (a b : E) : ‖a + b‖ ^ 2 = ‖a‖ ^ 2 + 2 * (⟪a, b⟫_ℂ).re + ‖b‖ ^ 2 := by
  simpa only [RCLike.re_to_complex] using norm_add_sq (𝕜 := ℂ) a b

/-- Real Fréchet derivative of `x' ↦ (1 / 2) * ‖y - L x'‖ ^ 2` for a `ℂ`-linear map `L`. -/
lemma hasFDerivAt_half_norm_map_sub_sq {E G : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℂ E] [CompleteSpace E] [NormedAddCommGroup G] [InnerProductSpace ℂ G]
    [CompleteSpace G] (L : E →L[ℂ] G) (y : G) (x : E) :
    HasFDerivAt (fun x' : E ↦ (1 / 2 : ℝ) * ‖y - L x'‖ ^ 2)
      (@innerSL ℝ E _ _ (InnerProductSpace.rclikeToReal ℂ E) (L.adjoint (L x - y))) x := by
  let _ : InnerProductSpace ℝ E := InnerProductSpace.rclikeToReal ℂ E
  let _ : InnerProductSpace ℝ G := InnerProductSpace.rclikeToReal ℂ G
  have haff : HasFDerivAt (fun x' : E ↦ L x' - y) (L.restrictScalars ℝ) x := by
    simpa using (L.restrictScalars ℝ).hasFDerivAt.sub_const y
  have hsq : HasFDerivAt (fun z : G ↦ (1 / 2 : ℝ) * ‖z‖ ^ 2) (innerSL ℝ (L x - y)) (L x - y) := by
    convert (hasStrictFDerivAt_norm_sq (L x - y)).hasFDerivAt.const_mul (1 / 2 : ℝ) using 1
    ext v; simp only [smul_apply, innerSL_apply_apply, smul_eq_mul]; ring
  have hcomp := hsq.comp x haff
  rw [show (fun x' : E ↦ (1 / 2 : ℝ) * ‖y - L x'‖ ^ 2) =
      (fun z : G ↦ (1 / 2 : ℝ) * ‖z‖ ^ 2) ∘ (fun x' : E ↦ L x' - y) by ext; simp [norm_sub_rev]]
  convert hcomp using 1
  ext v
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.coe_restrictScalars',
    innerSL_apply_apply]
  exact congrArg Complex.re (ContinuousLinearMap.adjoint_inner_left L v (L x - y))

/-! ### 1. Section 3.1: Alternating Projection (AP), DR, and RAAR -/

section ConstraintSetsAndModulusProj
variable {ι α β : Type*}

/-- Far-field modulus constraint set $\widehat{\mathscr X}_1 = \{\Psi : \forall t,\,
\|\Psi(t)\| = \sqrt{f(t)}\}$. -/
def modulusConstraintSet (f : ι → ℝ) : Set (EuclideanSpace ℂ ι) :=
  {Ψ | ∀ t, ‖Ψ t‖ = Real.sqrt (f t)}

theorem modulusConstraintSet_def (f : ι → ℝ) :
    modulusConstraintSet f = {Ψ | ∀ t, ‖Ψ t‖ = Real.sqrt (f t)} := by rfl

@[simp, grind =] theorem mem_modulusConstraintSet_iff {f : ι → ℝ} {Ψ : EuclideanSpace ℂ ι} :
    Ψ ∈ modulusConstraintSet f ↔ ∀ t, ‖Ψ t‖ = Real.sqrt (f t) := Iff.rfl

/-- General bilinear range constraint set $X = \{\Psi : \exists w, u,\, \mathcal A(w, u) =
\Psi\}$. -/
def bilinearConstraintSet (A : EuclideanSpace ℂ α → EuclideanSpace ℂ β → EuclideanSpace ℂ ι) :
    Set (EuclideanSpace ℂ ι) :=
  {Ψ | ∃ w u, A w u = Ψ}

theorem bilinearConstraintSet_def
    (A : EuclideanSpace ℂ α → EuclideanSpace ℂ β → EuclideanSpace ℂ ι) :
    bilinearConstraintSet A = {Ψ | ∃ w u, A w u = Ψ} := by rfl

@[simp, grind =] theorem mem_bilinearConstraintSet_iff
    {A : EuclideanSpace ℂ α → EuclideanSpace ℂ β → EuclideanSpace ℂ ι} {Ψ : EuclideanSpace ℂ ι} :
    Ψ ∈ bilinearConstraintSet A ↔ ∃ w u, A w u = Ψ := Iff.rfl

/-- Ptychographic exit-wave constraint set $\widehat{\mathscr X}_2$ in inverse-DFT form
$w \circ \mathcal S_j u = \mathcal F^{-1} \Psi_j$. -/
def ptychoExitWaveSet {ιJ : Type*} [Fintype α] [Fintype β]
    (F : EuclideanSpace ℂ α ≃ₗᵢ[ℂ] EuclideanSpace ℂ α) (σ : ιJ → α → β) :
    Set (EuclideanSpace ℂ (ιJ × α)) :=
  {Ψ | ∃ w u, ∀ j, hadamard w (patchCLM (σ j) u) = F.symm (frameOf Ψ j)}

/-- Unitarity of `F` identifies `ptychoExitWaveSet F σ` with
`bilinearConstraintSet (ptychoOp F σ)`. -/
theorem ptychoExitWaveSet_eq_bilinearConstraintSet {ιJ : Type*} [Fintype α] [Fintype β]
    (F : EuclideanSpace ℂ α ≃ₗᵢ[ℂ] EuclideanSpace ℂ α) (σ : ιJ → α → β) :
    ptychoExitWaveSet F σ = bilinearConstraintSet (ptychoOp F σ) := by
  ext Ψ
  simp only [ptychoExitWaveSet, Set.mem_ofPred_eq, mem_bilinearConstraintSet_iff]
  refine exists_congr fun w ↦ exists_congr fun u ↦ ⟨fun h ↦ ?_, fun h j ↦ ?_⟩
  · ext ⟨j, t⟩
    rw [ptychoOp_def, stackFrames_apply, ptychoFrame_def]
    have hj := congrArg F (h j)
    rw [LinearIsometryEquiv.apply_symm_apply] at hj
    rw [← frameOf_apply Ψ j t]
    exact congrFun (congrArg WithLp.ofLp hj) t
  · rw [← h, frameOf_ptychoOp, ptychoFrame_def, LinearIsometryEquiv.symm_apply_apply]

/-- Closed-form modulus projection $\widehat{\mathcal P}_1(\Psi)(t) = \sqrt{f(t)}\,\mathrm{sign}
(\Psi(t))$ with unit-modulus fallback `c` at zeros. -/
def modulusProj (f : ι → ℝ) (c : ℂ) (Ψ : EuclideanSpace ℂ ι) : EuclideanSpace ℂ ι :=
  WithLp.toLp 2 fun t ↦ (Real.sqrt (f t) : ℂ) * unitPhase c (Ψ t)

theorem modulusProj_def (f : ι → ℝ) (c : ℂ) (Ψ : EuclideanSpace ℂ ι) :
    modulusProj f c Ψ = WithLp.toLp 2 fun t ↦ (Real.sqrt (f t) : ℂ) * unitPhase c (Ψ t) := by rfl

@[simp, grind =] theorem modulusProj_apply (f : ι → ℝ) (c : ℂ) (Ψ : EuclideanSpace ℂ ι) (t : ι) :
    modulusProj f c Ψ t = (Real.sqrt (f t) : ℂ) * unitPhase c (Ψ t) := by rfl

/-- `modulusProj f c Ψ` belongs to `modulusConstraintSet f` whenever `‖c‖ = 1`. -/
theorem modulusProj_mem {f : ι → ℝ} {c : ℂ} (hc : ‖c‖ = 1) (Ψ : EuclideanSpace ℂ ι) :
    modulusProj f c Ψ ∈ modulusConstraintSet f := fun t ↦
  norm_mul_unitPhase hc (Real.sqrt_nonneg (f t)) (Ψ t)

/-- If `Ψ ∈ modulusConstraintSet f`, then `modulusProj f c Ψ = Ψ`. -/
theorem modulusProj_eq_self_of_mem {f : ι → ℝ} {Ψ : EuclideanSpace ℂ ι}
    (hΨ : Ψ ∈ modulusConstraintSet f) (c : ℂ) : modulusProj f c Ψ = Ψ := by
  ext t; rw [modulusProj_apply, ← hΨ t, norm_mul_unitPhase_eq_self]

/-- Exact identity `‖modulusProj f c Ψ - Ψ‖ ^ 2 = 2 * agmObj f Ψ`. -/
theorem norm_modulusProj_sub_sq_eq_two_mul_agmObj [Fintype ι] {c : ℂ} (hc : ‖c‖ = 1)
    (f : ι → ℝ) (Ψ : EuclideanSpace ℂ ι) :
    ‖modulusProj f c Ψ - Ψ‖ ^ 2 = 2 * agmObj f Ψ := by
  rw [EuclideanSpace.norm_sq_eq, agmObj_eq_sum]; ring_nf
  refine Finset.sum_congr rfl fun t _ ↦ ?_
  rw [PiLp.sub_apply, modulusProj_apply, norm_mul_unitPhase_sub_sq hc (Real.sqrt_nonneg _) (Ψ t)]
  ring

/-- **Metric-projection optimality of `modulusProj`**: for `‖c‖ = 1`, `modulusProj f c Ψ` minimizes
`Ψhat ↦ ‖Ψhat - Ψ‖ ^ 2` over `modulusConstraintSet f`. -/
theorem isMinOn_modulusProj [Fintype ι] {f : ι → ℝ} {c : ℂ} (hc : ‖c‖ = 1)
    (Ψ : EuclideanSpace ℂ ι) :
    IsMinOn (fun Ψhat ↦ ‖Ψhat - Ψ‖ ^ 2) (modulusConstraintSet f) (modulusProj f c Ψ) := by
  intro Ψhat hΨhat
  change ‖modulusProj f c Ψ - Ψ‖ ^ 2 ≤ ‖Ψhat - Ψ‖ ^ 2
  rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
  refine Finset.sum_le_sum fun t _ ↦ ?_
  rw [PiLp.sub_apply, PiLp.sub_apply, modulusProj_apply,
    norm_mul_unitPhase_sub_sq hc (Real.sqrt_nonneg _) (Ψ t), ← hΨhat t]
  exact norm_sub_ge_norm_sub_norm (Ψhat t) (Ψ t)

/-- **Uniqueness of `modulusProj`** when `Ψ t ≠ 0 ∨ f t ≤ 0` at every coordinate `t`. -/
theorem eq_modulusProj_of_norm_sub_le [Fintype ι] {f : ι → ℝ} {c : ℂ} (hc : ‖c‖ = 1)
    {Ψ Ψhat : EuclideanSpace ℂ ι} (hΨ : ∀ t, Ψ t ≠ 0 ∨ f t ≤ 0)
    (hmem : Ψhat ∈ modulusConstraintSet f) (hle : ‖Ψhat - Ψ‖ ≤ ‖modulusProj f c Ψ - Ψ‖) :
    Ψhat = modulusProj f c Ψ := by
  have hsq : ‖Ψhat - Ψ‖ ^ 2 ≤ ‖modulusProj f c Ψ - Ψ‖ ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hle 2
  have hge : ‖modulusProj f c Ψ - Ψ‖ ^ 2 ≤ ‖Ψhat - Ψ‖ ^ 2 := isMinOn_modulusProj hc Ψ hmem
  have hsum : ∑ t : ι, (‖Ψhat t - Ψ t‖ ^ 2 - (Real.sqrt (f t) - ‖Ψ t‖) ^ 2) = 0 := by
    have heq : ‖Ψhat - Ψ‖ ^ 2 - ‖modulusProj f c Ψ - Ψ‖ ^ 2 = 0 := by linarith
    rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, ← Finset.sum_sub_distrib] at heq
    refine (Finset.sum_congr rfl fun t _ ↦ ?_).symm.trans heq
    rw [PiLp.sub_apply, PiLp.sub_apply, modulusProj_apply,
      norm_mul_unitPhase_sub_sq hc (Real.sqrt_nonneg _) (Ψ t)]
  have hnn : ∀ t ∈ Finset.univ, 0 ≤ ‖Ψhat t - Ψ t‖ ^ 2 - (Real.sqrt (f t) - ‖Ψ t‖) ^ 2 :=
    fun t _ ↦ by rw [← hmem t]; exact sub_nonneg.mpr (norm_sub_ge_norm_sub_norm (Ψhat t) (Ψ t))
  have hall := (Finset.sum_eq_zero_iff_of_nonneg hnn).mp hsum
  ext t
  have ht := hall t (Finset.mem_univ t)
  rcases hΨ t with hne | hle0
  · by_contra hdiff
    have hgt := norm_sub_gt_norm_sub_norm (c := c) hne (by rw [hmem t]; exact hdiff)
    rw [hmem t] at hgt; linarith
  · have hsqrt0 : Real.sqrt (f t) = 0 := Real.sqrt_eq_zero_of_nonpos hle0
    rw [norm_eq_zero.mp ((hmem t).trans hsqrt0), modulusProj_apply, hsqrt0, Complex.ofReal_zero,
      zero_mul]

end ConstraintSetsAndModulusProj

section TikhonovAndBilinearLS
variable {ι γ : Type*} [Fintype ι] [Fintype γ]

/-- General Tikhonov-regularized least-squares objective
$\frac{1}{2}\|\Psi - L x\|^2 + \frac{\bar\alpha}{2}\|x\|^2$. -/
def tikhonovLSObj (L : EuclideanSpace ℂ γ →L[ℂ] EuclideanSpace ℂ ι) (αBar : ℝ)
    (Ψ : EuclideanSpace ℂ ι) (x : EuclideanSpace ℂ γ) : ℝ :=
  (1 / 2 : ℝ) * ‖Ψ - L x‖ ^ 2 + (αBar / 2) * ‖x‖ ^ 2

theorem tikhonovLSObj_def (L : EuclideanSpace ℂ γ →L[ℂ] EuclideanSpace ℂ ι) (αBar : ℝ)
    (Ψ : EuclideanSpace ℂ ι) (x : EuclideanSpace ℂ γ) :
    tikhonovLSObj L αBar Ψ x = (1 / 2 : ℝ) * ‖Ψ - L x‖ ^ 2 + (αBar / 2) * ‖x‖ ^ 2 := by rfl

/-- Equivalence between minimizing the unregularized objective `tikhonovLSObj L 0 Ψ` and
minimizing `‖Ψ - L x‖`. -/
theorem tikhonovLSObj_unreg_iff_norm_le (L : EuclideanSpace ℂ γ →L[ℂ] EuclideanSpace ℂ ι)
    (Ψ : EuclideanSpace ℂ ι) (x y : EuclideanSpace ℂ γ) :
    tikhonovLSObj L 0 Ψ x ≤ tikhonovLSObj L 0 Ψ y ↔ ‖Ψ - L x‖ ≤ ‖Ψ - L y‖ := by
  simp only [tikhonovLSObj_def, zero_div, zero_mul, add_zero,
    ← sq_le_sq₀ (norm_nonneg (Ψ - L x)) (norm_nonneg (Ψ - L y))]
  constructor <;> intro h <;> linarith

/-- Damped normal operator $L^* L + \bar\alpha I$ on `EuclideanSpace ℂ γ`. -/
def tikhonovNormalCLM (L : EuclideanSpace ℂ γ →L[ℂ] EuclideanSpace ℂ ι) (αBar : ℝ) :
    EuclideanSpace ℂ γ →L[ℂ] EuclideanSpace ℂ γ :=
  L.adjoint.comp L + (αBar : ℂ) • ContinuousLinearMap.id ℂ (EuclideanSpace ℂ γ)

@[simp, grind =] theorem tikhonovNormalCLM_apply
    (L : EuclideanSpace ℂ γ →L[ℂ] EuclideanSpace ℂ ι) (αBar : ℝ) (x : EuclideanSpace ℂ γ) :
    tikhonovNormalCLM L αBar x = L.adjoint (L x) + (αBar : ℂ) • x := by rfl

/-- Coercive real-inner-product identity for `tikhonovNormalCLM`. -/
theorem re_inner_tikhonovNormalCLM (L : EuclideanSpace ℂ γ →L[ℂ] EuclideanSpace ℂ ι) (αBar : ℝ)
    (x : EuclideanSpace ℂ γ) :
    (⟪x, tikhonovNormalCLM L αBar x⟫_ℂ).re = ‖L x‖ ^ 2 + αBar * ‖x‖ ^ 2 := by
  rw [tikhonovNormalCLM_apply, inner_add_right, ContinuousLinearMap.adjoint_inner_right,
    inner_smul_right, inner_self_eq_norm_sq_to_K, inner_self_eq_norm_sq_to_K]
  simp only [Complex.coe_algebraMap, Complex.add_re, Complex.mul_re, Complex.ofReal_re,
    Complex.ofReal_im, mul_zero, sub_zero, ← Complex.ofReal_pow]

/-- Bijectivity of `tikhonovNormalCLM L αBar` for every `αBar > 0`. -/
theorem tikhonovNormalCLM_bijective (L : EuclideanSpace ℂ γ →L[ℂ] EuclideanSpace ℂ ι)
    {αBar : ℝ} (hα : 0 < αBar) : Function.Bijective (tikhonovNormalCLM L αBar) := by
  have hinj : Function.Injective (tikhonovNormalCLM L αBar).toLinearMap := by
    rw [injective_iff_map_eq_zero]; intro x hx; by_contra hne
    have hre := re_inner_tikhonovNormalCLM L αBar x
    change (⟪x, (tikhonovNormalCLM L αBar).toLinearMap x⟫_ℂ).re = _ at hre
    rw [hx, inner_zero_right, Complex.zero_re] at hre
    linarith [add_pos_of_nonneg_of_pos (sq_nonneg ‖L x‖)
      (mul_pos hα (sq_pos_of_pos (norm_pos_iff.mpr hne)))]
  exact ⟨hinj, LinearMap.injective_iff_surjective.mp hinj⟩

/-- Linear equivalence $(L^* L + \bar\alpha I) : \mathbb C^\gamma \simeq_{\mathbb C}
\mathbb C^\gamma$ for `αBar > 0`. -/
def tikhonovEquiv (L : EuclideanSpace ℂ γ →L[ℂ] EuclideanSpace ℂ ι) {αBar : ℝ} (hα : 0 < αBar) :
    EuclideanSpace ℂ γ ≃ₗ[ℂ] EuclideanSpace ℂ γ :=
  LinearEquiv.ofBijective (tikhonovNormalCLM L αBar).toLinearMap (tikhonovNormalCLM_bijective L hα)

@[simp, grind =] theorem tikhonovEquiv_apply (L : EuclideanSpace ℂ γ →L[ℂ] EuclideanSpace ℂ ι)
    {αBar : ℝ} (hα : 0 < αBar) (x : EuclideanSpace ℂ γ) :
    tikhonovEquiv L hα x = tikhonovNormalCLM L αBar x := by rfl

/-- Exact quadratic-excess identity around any solution `xStar` of the normal equation
`tikhonovNormalCLM L αBar xStar = L.adjoint Ψ`. -/
theorem tikhonovLSObj_sub_of_normal_eq (L : EuclideanSpace ℂ γ →L[ℂ] EuclideanSpace ℂ ι)
    (αBar : ℝ) (Ψ : EuclideanSpace ℂ ι) {xStar : EuclideanSpace ℂ γ}
    (hnorm : tikhonovNormalCLM L αBar xStar = L.adjoint Ψ) (x : EuclideanSpace ℂ γ) :
    tikhonovLSObj L αBar Ψ x - tikhonovLSObj L αBar Ψ xStar =
      (1 / 2 : ℝ) * ‖L (x - xStar)‖ ^ 2 + (αBar / 2) * ‖x - xStar‖ ^ 2 := by
  set d := x - xStar
  have hx : x = xStar + d := by simp [d]
  have h1 : ‖Ψ - L x‖ ^ 2 - ‖Ψ - L xStar‖ ^ 2 =
      -2 * (⟪Ψ - L xStar, L d⟫_ℂ).re + ‖L d‖ ^ 2 := by
    rw [show Ψ - L x = (Ψ - L xStar) - L d by rw [hx, map_add]; abel, norm_sub_complex_sq]; ring
  have h2 : ‖x‖ ^ 2 - ‖xStar‖ ^ 2 = 2 * (⟪xStar, d⟫_ℂ).re + ‖d‖ ^ 2 := by
    rw [hx, norm_add_complex_sq]; ring
  have hadj : (⟪Ψ - L xStar, L d⟫_ℂ).re = αBar * (⟪xStar, d⟫_ℂ).re := by
    rw [← ContinuousLinearMap.adjoint_inner_left, map_sub,
      show L.adjoint Ψ - L.adjoint (L xStar) = (αBar : ℂ) • xStar by
        rw [← hnorm, tikhonovNormalCLM_apply]; abel,
      inner_smul_left, Complex.conj_ofReal, Complex.re_ofReal_mul]
  rw [hadj] at h1
  rw [tikhonovLSObj_def, tikhonovLSObj_def]
  calc (1 / 2 : ℝ) * ‖Ψ - L x‖ ^ 2 + (αBar / 2) * ‖x‖ ^ 2 -
        ((1 / 2 : ℝ) * ‖Ψ - L xStar‖ ^ 2 + (αBar / 2) * ‖xStar‖ ^ 2)
      = (1 / 2 : ℝ) * (‖Ψ - L x‖ ^ 2 - ‖Ψ - L xStar‖ ^ 2) +
          (αBar / 2) * (‖x‖ ^ 2 - ‖xStar‖ ^ 2) := by ring
    _ = (1 / 2 : ℝ) * (-2 * (αBar * (⟪xStar, d⟫_ℂ).re) + ‖L d‖ ^ 2) +
          (αBar / 2) * (2 * (⟪xStar, d⟫_ℂ).re + ‖d‖ ^ 2) := by rw [h1, h2]
    _ = (1 / 2 : ℝ) * ‖L d‖ ^ 2 + (αBar / 2) * ‖d‖ ^ 2 := by ring

/-- **Global optimality and uniqueness of `(tikhonovEquiv L hα).symm (L.adjoint Ψ)`** for
`\label{eq:subsolverAP-general}` (`αBar > 0`). -/
theorem isMinOn_tikhonovSubsolver (L : EuclideanSpace ℂ γ →L[ℂ] EuclideanSpace ℂ ι)
    {αBar : ℝ} (hα : 0 < αBar) (Ψ : EuclideanSpace ℂ ι) :
    let xStar := (tikhonovEquiv L hα).symm (L.adjoint Ψ)
    IsMinOn (tikhonovLSObj L αBar Ψ) Set.univ xStar ∧
      ∀ x, tikhonovLSObj L αBar Ψ x ≤ tikhonovLSObj L αBar Ψ xStar → x = xStar := by
  intro xStar
  have hnorm : tikhonovNormalCLM L αBar xStar = L.adjoint Ψ :=
    (tikhonovEquiv L hα).apply_symm_apply (L.adjoint Ψ)
  refine ⟨fun x _ ↦ ?_, fun x hle ↦ ?_⟩
  · change tikhonovLSObj L αBar Ψ xStar ≤ tikhonovLSObj L αBar Ψ x
    have hdiff := tikhonovLSObj_sub_of_normal_eq L αBar Ψ hnorm x
    linarith [sq_nonneg ‖L (x - xStar)‖, mul_nonneg hα.le (sq_nonneg ‖x - xStar‖)]
  · have hdiff := tikhonovLSObj_sub_of_normal_eq L αBar Ψ hnorm x
    have hsq0 : ‖x - xStar‖ ^ 2 ≤ 0 := by nlinarith [sq_nonneg ‖L (x - xStar)‖]
    exact sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp (le_antisymm hsq0 (sq_nonneg _))))

end TikhonovAndBilinearLS

section PtychoAPAndDR
variable {ιJ α β : Type*} [Fintype ιJ] [Fintype α] [Fintype β]

/-- Ptychographic alternating-minimization objective
$F(w, u, \Psi) = \frac{1}{2}\sum_j \|\mathcal F^{-1}\Psi_j - w \circ \mathcal S_j u\|^2$. -/
def ptychoLSObj (F : EuclideanSpace ℂ α ≃ₗᵢ[ℂ] EuclideanSpace ℂ α) (σ : ιJ → α → β)
    (w : EuclideanSpace ℂ α) (u : EuclideanSpace ℂ β) (Ψ : EuclideanSpace ℂ (ιJ × α)) : ℝ :=
  (1 / 2 : ℝ) * ∑ j : ιJ, ‖F.symm (frameOf Ψ j) - hadamard w (patchCLM (σ j) u)‖ ^ 2

theorem ptychoLSObj_def (F : EuclideanSpace ℂ α ≃ₗᵢ[ℂ] EuclideanSpace ℂ α) (σ : ιJ → α → β)
    (w : EuclideanSpace ℂ α) (u : EuclideanSpace ℂ β) (Ψ : EuclideanSpace ℂ (ιJ × α)) :
    ptychoLSObj F σ w u Ψ =
      (1 / 2 : ℝ) * ∑ j : ιJ, ‖F.symm (frameOf Ψ j) - hadamard w (patchCLM (σ j) u)‖ ^ 2 := by rfl

/-- By unitarity of `F`, `ptychoLSObj F σ w u Ψ = (1 / 2) * ‖Ψ - ptychoOp F σ w u‖ ^ 2`. -/
theorem ptychoLSObj_eq_half_norm_sub_sq (F : EuclideanSpace ℂ α ≃ₗᵢ[ℂ] EuclideanSpace ℂ α)
    (σ : ιJ → α → β) (w : EuclideanSpace ℂ α) (u : EuclideanSpace ℂ β)
    (Ψ : EuclideanSpace ℂ (ιJ × α)) :
    ptychoLSObj F σ w u Ψ = (1 / 2 : ℝ) * ‖Ψ - ptychoOp F σ w u‖ ^ 2 := by
  rw [ptychoLSObj_def, EuclideanSpace.norm_sq_eq, Fintype.sum_prod_type]
  congr 1; refine Finset.sum_congr rfl fun j _ ↦ ?_
  have hiso : ‖F.symm (frameOf Ψ j) - hadamard w (patchCLM (σ j) u)‖ =
      ‖frameOf Ψ j - ptychoFrame F σ j w u‖ := by
    rw [← F.norm_map (F.symm (frameOf Ψ j) - hadamard w (patchCLM (σ j) u)), map_sub,
      LinearIsometryEquiv.apply_symm_apply, ptychoFrame_def]
  rw [hiso, EuclideanSpace.norm_sq_eq]
  exact Finset.sum_congr rfl fun t _ ↦ by simp [ptychoOp_def]

/-- Closed-form pointwise probe subsolver (`\label{eq:subsolverAP}`, line 407). -/
def ptychoSubsolverW (F : EuclideanSpace ℂ α ≃ₗᵢ[ℂ] EuclideanSpace ℂ α) (σ : ιJ → α → β)
    (αBar₁ : ℝ) (u : EuclideanSpace ℂ β) (Ψ : EuclideanSpace ℂ (ιJ × α)) : EuclideanSpace ℂ α :=
  WithLp.toLp 2 fun t ↦
    ((ptychoAu F σ u).adjoint Ψ t) / (((∑ j : ιJ, vecNormSq u (σ j t)) + αBar₁ : ℝ) : ℂ)

@[simp, grind =] theorem ptychoSubsolverW_apply (F : EuclideanSpace ℂ α ≃ₗᵢ[ℂ] EuclideanSpace ℂ α)
    (σ : ιJ → α → β) (αBar₁ : ℝ) (u : EuclideanSpace ℂ β) (Ψ : EuclideanSpace ℂ (ιJ × α)) (t : α) :
    ptychoSubsolverW F σ αBar₁ u Ψ t =
      ((ptychoAu F σ u).adjoint Ψ t) / (((∑ j : ιJ, vecNormSq u (σ j t)) + αBar₁ : ℝ) : ℂ) := by
  rfl

/-- Closed-form pointwise sample subsolver (`\label{eq:subsolverAP}`, line 410). -/
def ptychoSubsolverU (F : EuclideanSpace ℂ α ≃ₗᵢ[ℂ] EuclideanSpace ℂ α) (σ : ιJ → α → β)
    (αBar₂ : ℝ) (w : EuclideanSpace ℂ α) (Ψ : EuclideanSpace ℂ (ιJ × α)) : EuclideanSpace ℂ β :=
  WithLp.toLp 2 fun k ↦
    ((ptychoAw F σ w).adjoint Ψ k) /
      (((∑ j : ιJ, realPatchAdj (σ j) (vecNormSq w) k) + αBar₂ : ℝ) : ℂ)

@[simp, grind =] theorem ptychoSubsolverU_apply (F : EuclideanSpace ℂ α ≃ₗᵢ[ℂ] EuclideanSpace ℂ α)
    (σ : ιJ → α → β) (αBar₂ : ℝ) (w : EuclideanSpace ℂ α) (Ψ : EuclideanSpace ℂ (ιJ × α)) (k : β) :
    ptychoSubsolverU F σ αBar₂ w Ψ k =
      ((ptychoAw F σ w).adjoint Ψ k) /
        (((∑ j : ιJ, realPatchAdj (σ j) (vecNormSq w) k) + αBar₂ : ℝ) : ℂ) := by rfl

/-- Pointwise `ptychoSubsolverW` coincides with `(tikhonovEquiv (ptychoAu F σ u) hα).symm (...)`
and uniquely minimizes `w ↦ ptychoLSObj F σ w u Ψ + (αBar₁ / 2) * ‖w‖ ^ 2`. -/
theorem isMinOn_ptychoSubsolverW (F : EuclideanSpace ℂ α ≃ₗᵢ[ℂ] EuclideanSpace ℂ α)
    (σ : ιJ → α → β) {αBar₁ : ℝ} (hα : 0 < αBar₁) (u : EuclideanSpace ℂ β)
    (Ψ : EuclideanSpace ℂ (ιJ × α)) :
    ptychoSubsolverW F σ αBar₁ u Ψ =
        (tikhonovEquiv (ptychoAu F σ u) hα).symm ((ptychoAu F σ u).adjoint Ψ) ∧
      IsMinOn (fun w ↦ ptychoLSObj F σ w u Ψ + (αBar₁ / 2) * ‖w‖ ^ 2) Set.univ
        (ptychoSubsolverW F σ αBar₁ u Ψ) ∧
      ∀ w, ptychoLSObj F σ w u Ψ + (αBar₁ / 2) * ‖w‖ ^ 2 ≤
        ptychoLSObj F σ (ptychoSubsolverW F σ αBar₁ u Ψ) u Ψ +
          (αBar₁ / 2) * ‖ptychoSubsolverW F σ αBar₁ u Ψ‖ ^ 2 →
        w = ptychoSubsolverW F σ αBar₁ u Ψ := by
  have heq : ptychoSubsolverW F σ αBar₁ u Ψ =
      (tikhonovEquiv (ptychoAu F σ u) hα).symm ((ptychoAu F σ u).adjoint Ψ) := by
    apply (tikhonovEquiv (ptychoAu F σ u) hα).injective
    rw [LinearEquiv.apply_symm_apply, tikhonovEquiv_apply, tikhonovNormalCLM_apply, ptychoAu_normal]
    ext t
    have hden : (∑ j : ιJ, vecNormSq u (σ j t)) + αBar₁ > 0 :=
      add_pos_of_nonneg_of_pos (Finset.sum_nonneg fun j _ ↦ vecNormSq_nonneg u (σ j t)) hα
    have hdenC : (((∑ j : ιJ, vecNormSq u (σ j t)) + αBar₁ : ℝ) : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.mpr hden.ne'
    simp only [PiLp.add_apply, PiLp.smul_apply, realMulVec_apply, ptychoSubsolverW_apply,
      smul_eq_mul]
    rw [← add_mul, ← Complex.ofReal_add, mul_div_cancel₀ _ hdenC]
  have hfn : ∀ w, ptychoLSObj F σ w u Ψ + (αBar₁ / 2) * ‖w‖ ^ 2 =
      tikhonovLSObj (ptychoAu F σ u) αBar₁ Ψ w := fun w ↦ by
    rw [ptychoLSObj_eq_half_norm_sub_sq, tikhonovLSObj_def, ptychoAu_apply]
  have hmin := isMinOn_tikhonovSubsolver (ptychoAu F σ u) hα Ψ
  refine ⟨heq, fun w _ ↦ ?_, fun w hle ↦ ?_⟩
  · change ptychoLSObj F σ _ u Ψ + _ ≤ ptychoLSObj F σ w u Ψ + _
    rw [heq, hfn, hfn]; exact hmin.1 (Set.mem_univ w)
  · rw [heq, hfn, hfn] at hle; exact (hmin.2 w hle).trans heq.symm

/-- Pointwise `ptychoSubsolverU` coincides with `(tikhonovEquiv (ptychoAw F σ w) hα).symm (...)`
and uniquely minimizes `u ↦ ptychoLSObj F σ w u Ψ + (αBar₂ / 2) * ‖u‖ ^ 2`. -/
theorem isMinOn_ptychoSubsolverU (F : EuclideanSpace ℂ α ≃ₗᵢ[ℂ] EuclideanSpace ℂ α)
    (σ : ιJ → α → β) {αBar₂ : ℝ} (hα : 0 < αBar₂) (w : EuclideanSpace ℂ α)
    (Ψ : EuclideanSpace ℂ (ιJ × α)) :
    ptychoSubsolverU F σ αBar₂ w Ψ =
        (tikhonovEquiv (ptychoAw F σ w) hα).symm ((ptychoAw F σ w).adjoint Ψ) ∧
      IsMinOn (fun u ↦ ptychoLSObj F σ w u Ψ + (αBar₂ / 2) * ‖u‖ ^ 2) Set.univ
        (ptychoSubsolverU F σ αBar₂ w Ψ) ∧
      ∀ u, ptychoLSObj F σ w u Ψ + (αBar₂ / 2) * ‖u‖ ^ 2 ≤
        ptychoLSObj F σ w (ptychoSubsolverU F σ αBar₂ w Ψ) Ψ +
          (αBar₂ / 2) * ‖ptychoSubsolverU F σ αBar₂ w Ψ‖ ^ 2 →
        u = ptychoSubsolverU F σ αBar₂ w Ψ := by
  have heq : ptychoSubsolverU F σ αBar₂ w Ψ =
      (tikhonovEquiv (ptychoAw F σ w) hα).symm ((ptychoAw F σ w).adjoint Ψ) := by
    apply (tikhonovEquiv (ptychoAw F σ w) hα).injective
    rw [LinearEquiv.apply_symm_apply, tikhonovEquiv_apply, tikhonovNormalCLM_apply, ptychoAw_normal]
    ext k
    have hnn : ∀ j : ιJ, 0 ≤ realPatchAdj (σ j) (vecNormSq w) k := fun j ↦ by
      classical rw [realPatchAdj_apply]; exact Finset.sum_nonneg fun t _ ↦ vecNormSq_nonneg w t
    have hden : (∑ j : ιJ, realPatchAdj (σ j) (vecNormSq w) k) + αBar₂ > 0 :=
      add_pos_of_nonneg_of_pos (Finset.sum_nonneg fun j _ ↦ hnn j) hα
    have hdenC : (((∑ j : ιJ, realPatchAdj (σ j) (vecNormSq w) k) + αBar₂ : ℝ) : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.mpr hden.ne'
    simp only [PiLp.add_apply, PiLp.smul_apply, realMulVec_apply, ptychoSubsolverU_apply,
      smul_eq_mul]
    rw [← add_mul, ← Complex.ofReal_add, mul_div_cancel₀ _ hdenC]
  have hfn : ∀ u, ptychoLSObj F σ w u Ψ + (αBar₂ / 2) * ‖u‖ ^ 2 =
      tikhonovLSObj (ptychoAw F σ w) αBar₂ Ψ u := fun u ↦ by
    rw [ptychoLSObj_eq_half_norm_sub_sq, tikhonovLSObj_def, ptychoAw_apply]
  have hmin := isMinOn_tikhonovSubsolver (ptychoAw F σ w) hα Ψ
  refine ⟨heq, fun u _ ↦ ?_, fun u hle ↦ ?_⟩
  · change ptychoLSObj F σ w _ Ψ + _ ≤ ptychoLSObj F σ w u Ψ + _
    rw [heq, hfn, hfn]; exact hmin.1 (Set.mem_univ u)
  · rw [heq, hfn, hfn] at hle; exact (hmin.2 u hle).trans heq.symm

/-- Unregularized (`αBar₂ = 0`) optimality of `ptychoSubsolverU F σ 0 w Ψ` for `ptychoLSObj`
under positive overlap illumination. -/
theorem isMinOn_ptychoSubsolverU_zero (F : EuclideanSpace ℂ α ≃ₗᵢ[ℂ] EuclideanSpace ℂ α)
    (σ : ιJ → α → β) {w : EuclideanSpace ℂ α}
    (hpos : ∀ k, 0 < ∑ j : ιJ, realPatchAdj (σ j) (vecNormSq w) k)
    (Ψ : EuclideanSpace ℂ (ιJ × α)) :
    IsMinOn (fun u ↦ ptychoLSObj F σ w u Ψ) Set.univ (ptychoSubsolverU F σ 0 w Ψ) ∧
      ∀ u, ptychoLSObj F σ w u Ψ ≤ ptychoLSObj F σ w (ptychoSubsolverU F σ 0 w Ψ) Ψ →
        u = ptychoSubsolverU F σ 0 w Ψ := by
  set uStar := ptychoSubsolverU F σ 0 w Ψ
  have hnorm : tikhonovNormalCLM (ptychoAw F σ w) 0 uStar = (ptychoAw F σ w).adjoint Ψ := by
    rw [tikhonovNormalCLM_apply, Complex.ofReal_zero, zero_smul, add_zero, ptychoAw_normal]
    ext k; simp only [realMulVec_apply, uStar, ptychoSubsolverU_apply, add_zero]
    exact mul_div_cancel₀ _ (Complex.ofReal_ne_zero.mpr (hpos k).ne')
  have hdiff_all : ∀ u, ptychoLSObj F σ w u Ψ - ptychoLSObj F σ w uStar Ψ =
      (1 / 2 : ℝ) * ‖ptychoAw F σ w (u - uStar)‖ ^ 2 := fun u ↦ by
    have h := tikhonovLSObj_sub_of_normal_eq (ptychoAw F σ w) 0 Ψ hnorm u
    simpa [tikhonovLSObj_def, ptychoLSObj_eq_half_norm_sub_sq, ptychoAw_apply] using h
  refine ⟨fun u _ ↦ ?_, fun u hle ↦ ?_⟩
  · change ptychoLSObj F σ w uStar Ψ ≤ ptychoLSObj F σ w u Ψ
    linarith [hdiff_all u, sq_nonneg ‖ptychoAw F σ w (u - uStar)‖]
  · have h0 : ‖ptychoAw F σ w (u - uStar)‖ ^ 2 ≤ 0 := by linarith [hdiff_all u]
    have hAw0 : ptychoAw F σ w (u - uStar) = 0 :=
      norm_eq_zero.mp (sq_eq_zero_iff.mp (le_antisymm h0 (sq_nonneg _)))
    have hn := congrArg (ptychoAw F σ w).adjoint hAw0
    rw [map_zero, ptychoAw_normal] at hn
    ext k
    have hk := congrFun (congrArg WithLp.ofLp hn) k
    simp only [realMulVec_apply, PiLp.zero_apply, mul_eq_zero,
      Complex.ofReal_eq_zero.not.mpr (hpos k).ne', false_or, PiLp.sub_apply] at hk
    exact sub_eq_zero.mp hk

/-- Literal AP Step 2 update $\Psi^{k+1} = \widehat{\mathcal P}_1(\Psi^k)$ printed on line 425 of
`main_arxiv.tex` (independent of $\widehat\Psi^k$). -/
def apStepLiteral {ι : Type*} (f : ι → ℝ) (c : ℂ) (Ψ _Ψhat : EuclideanSpace ℂ ι) :
    EuclideanSpace ℂ ι :=
  modulusProj f c Ψ

theorem apStepLiteral_def {ι : Type*} (f : ι → ℝ) (c : ℂ) (Ψ Ψhat : EuclideanSpace ℂ ι) :
    apStepLiteral f c Ψ Ψhat = modulusProj f c Ψ := by rfl

/-- Standard AP Step 2 update $\Psi^{k+1} = \widehat{\mathcal P}_1(\widehat\Psi^k)$. -/
def apStepStandard {ι : Type*} (f : ι → ℝ) (c : ℂ) (Ψhat : EuclideanSpace ℂ ι) :
    EuclideanSpace ℂ ι :=
  modulusProj f c Ψhat

theorem apStepStandard_def {ι : Type*} (f : ι → ℝ) (c : ℂ) (Ψhat : EuclideanSpace ℂ ι) :
    apStepStandard f c Ψhat = modulusProj f c Ψhat := by rfl

/-- `apStepLiteral f c Ψ Ψhat` ignores `Ψhat` completely. -/
theorem apStepLiteral_indep_and_idempotent {ι : Type*} {f : ι → ℝ} {c : ℂ}
    {Ψ : EuclideanSpace ℂ ι} (hΨ : Ψ ∈ modulusConstraintSet f) (Ψhat₁ Ψhat₂ : EuclideanSpace ℂ ι) :
    apStepLiteral f c Ψ Ψhat₁ = apStepLiteral f c Ψ Ψhat₂ ∧ apStepLiteral f c Ψ Ψhat₁ = Ψ :=
  ⟨rfl, modulusProj_eq_self_of_mem hΨ c⟩

/-- **Erratum counterexample for AP Step 2 (Section 3.1, `main_arxiv.tex`, line 425)**:
on the 3-frame ptychographic witness `Ψhat = ptychoOp (ZMod.unitaryDFT 2) witnessPatch probeWitness
sampleWitness` and feasible iterate `Ψk = modulusProj f 1 0 ∈ modulusConstraintSet f` (`f = 1`),
`apStepLiteral f 1 Ψk Ψhat = Ψk` ignores `Ψhat` and fails to minimize `X ↦ ‖X - Ψhat‖ ^ 2` over
`modulusConstraintSet f`, whereas `apStepStandard f 1 Ψhat` attains strictly smaller distance. -/
theorem erratum_ap_step2_literal_counterexample :
    let f : Fin 3 × ZMod 2 → ℝ := fun _ ↦ 1
    let Ψhat : EuclideanSpace ℂ (Fin 3 × ZMod 2) :=
      ptychoOp (ZMod.unitaryDFT 2) witnessPatch probeWitness sampleWitness
    let Ψk : EuclideanSpace ℂ (Fin 3 × ZMod 2) := modulusProj f 1 0
    Ψk ∈ modulusConstraintSet f ∧
      apStepLiteral f 1 Ψk Ψhat = Ψk ∧
      apStepLiteral f 1 Ψk Ψhat ≠ apStepStandard f 1 Ψhat ∧
      ‖apStepStandard f 1 Ψhat - Ψhat‖ ^ 2 < ‖apStepLiteral f 1 Ψk Ψhat - Ψhat‖ ^ 2 ∧
      ¬ IsMinOn (fun X ↦ ‖X - Ψhat‖ ^ 2) (modulusConstraintSet f) (apStepLiteral f 1 Ψk Ψhat) := by
  intro f Ψhat Ψk
  have hΨk_mem : Ψk ∈ modulusConstraintSet f := modulusProj_mem norm_one 0
  have hlit_eq : apStepLiteral f 1 Ψk Ψhat = Ψk := modulusProj_eq_self_of_mem hΨk_mem 1
  have hΨk_val : ∀ p, Ψk p = 1 := fun p ↦ by
    simp [Ψk, modulusProj_apply, f]
  have hΨhat_00 : Ψhat (0, 0) = ((Real.sqrt 2 : ℂ)⁻¹) * (3 + 2 * Complex.I) := by
    have h0 : frameOf Ψhat 0 0 = Ψhat (0, 0) := frameOf_apply Ψhat 0 0
    rw [← h0, show Ψhat = ptychoOp (ZMod.unitaryDFT 2) witnessPatch probeWitness sampleWitness
      from rfl, frameOf_ptychoOp, ptychoFrame_def, ZMod.unitaryDFT_apply, WithLp.ofLp_toLp,
      ZMod.dft_apply]
    have huniv : (Finset.univ : Finset (ZMod 2)) = {0, 1} := by decide
    have h01 : (0 : ZMod 2) ≠ 1 := by decide
    have hp00 : witnessPatch 0 0 = 0 := by rw [witnessPatch_def]; decide
    have hp01 : witnessPatch 0 1 = 1 := by rw [witnessPatch_def]; decide
    rw [Nat.cast_ofNat, huniv, Finset.sum_insert (by simp [h01]), Finset.sum_singleton]
    simp only [mul_zero, neg_zero, AddChar.map_zero_eq_one, one_smul, hadamard_apply,
      patchCLM_apply, hp00, hp01, probeWitness_apply, sampleWitness_apply, ↓reduceIte,
      h01.symm, (by decide : (1 : ZMod 4) ≠ 0)]
    ring
  have hsqrt2_pos : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
  have him_pos : 0 < (Ψhat (0, 0)).im := by
    rw [hΨhat_00]
    have hinv : ((Real.sqrt 2 : ℂ)⁻¹) = (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) := by push_cast; rfl
    rw [hinv, Complex.im_ofReal_mul]
    simp
  have hne0 : Ψhat (0, 0) ≠ 0 := fun h0 ↦ by
    rw [h0, Complex.zero_im] at him_pos; exact lt_irrefl _ him_pos
  have hnot_align : Ψk (0, 0) ≠ (‖Ψk (0, 0)‖ : ℂ) * unitPhase 1 (Ψhat (0, 0)) := by
    intro heq
    rw [hΨk_val (0, 0), norm_one, Complex.ofReal_one, one_mul, unitPhase_of_ne_zero 1 hne0] at heq
    have hnz : (‖Ψhat (0, 0)‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hne0)
    have hreal : Ψhat (0, 0) = (‖Ψhat (0, 0)‖ : ℂ) := by
      have hmul := congrArg (· * (‖Ψhat (0, 0)‖ : ℂ)) heq
      simpa [div_mul_cancel₀ _ hnz] using hmul.symm
    rw [hreal, Complex.ofReal_im] at him_pos
    exact lt_irrefl _ him_pos
  have hlt00 : ‖apStepStandard f 1 Ψhat (0, 0) - Ψhat (0, 0)‖ ^ 2 <
      ‖Ψk (0, 0) - Ψhat (0, 0)‖ ^ 2 := by
    rw [apStepStandard_def, modulusProj_apply, show f (0, 0) = 1 from rfl, Real.sqrt_one,
      norm_mul_unitPhase_sub_sq norm_one zero_le_one,
      show (1 : ℝ) = ‖Ψk (0, 0)‖ from by rw [hΨk_val (0, 0), norm_one]]
    exact norm_sub_gt_norm_sub_norm hne0 hnot_align
  have hle_all : ∀ p ∈ (Finset.univ : Finset (Fin 3 × ZMod 2)),
      ‖apStepStandard f 1 Ψhat p - Ψhat p‖ ^ 2 ≤ ‖Ψk p - Ψhat p‖ ^ 2 := fun p _ ↦ by
    rw [apStepStandard_def, modulusProj_apply, show f p = 1 from rfl, Real.sqrt_one,
      norm_mul_unitPhase_sub_sq norm_one zero_le_one,
      show (1 : ℝ) = ‖Ψk p‖ from by rw [hΨk_val p, norm_one]]
    exact norm_sub_ge_norm_sub_norm (Ψk p) (Ψhat p)
  have hlt_norm :
      ‖apStepStandard f 1 Ψhat - Ψhat‖ ^ 2 < ‖apStepLiteral f 1 Ψk Ψhat - Ψhat‖ ^ 2 := by
    rw [hlit_eq, EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
    exact Finset.sum_lt_sum hle_all ⟨(0, 0), Finset.mem_univ _, hlt00⟩
  have hne : apStepLiteral f 1 Ψk Ψhat ≠ apStepStandard f 1 Ψhat := fun heq ↦ by
    rw [heq] at hlt_norm; exact lt_irrefl _ hlt_norm
  have hnotmin :
      ¬ IsMinOn (fun X ↦ ‖X - Ψhat‖ ^ 2) (modulusConstraintSet f) (apStepLiteral f 1 Ψk Ψhat) := by
    intro hmin
    have hmem_std : apStepStandard f 1 Ψhat ∈ modulusConstraintSet f :=
      modulusProj_mem norm_one Ψhat
    have hle := hmin hmem_std
    change ‖apStepLiteral f 1 Ψk Ψhat - Ψhat‖ ^ 2 ≤ ‖apStepStandard f 1 Ψhat - Ψhat‖ ^ 2 at hle
    linarith
  exact ⟨hΨk_mem, hlit_eq, hne, hlt_norm, hnotmin⟩

/-- Douglas–Rachford (DR) update $\Psi + \widehat{\mathcal P}_1(2\widehat\Psi - \Psi) -
\widehat\Psi$. -/
def drStep {ι : Type*} (f : ι → ℝ) (c : ℂ) (Ψ Ψhat : EuclideanSpace ℂ ι) : EuclideanSpace ℂ ι :=
  Ψ + modulusProj f c ((2 : ℂ) • Ψhat - Ψ) - Ψhat

theorem drStep_def {ι : Type*} (f : ι → ℝ) (c : ℂ) (Ψ Ψhat : EuclideanSpace ℂ ι) :
    drStep f c Ψ Ψhat = Ψ + modulusProj f c ((2 : ℂ) • Ψhat - Ψ) - Ψhat := by rfl

/-- Relaxed Averaged Alternating Reflections (RAAR) update (line 448 of `main_arxiv.tex`). -/
def raarStep {ι : Type*} (δ : ℝ) (f : ι → ℝ) (c : ℂ) (Ψ Ψhat : EuclideanSpace ℂ ι) :
    EuclideanSpace ℂ ι :=
  (δ : ℂ) • (Ψ + modulusProj f c ((2 : ℂ) • Ψhat - Ψ) - Ψhat) + ((1 - δ : ℝ) : ℂ) • Ψhat

/-- `raarStep` is the `(δ, 1 - δ)` convex combination of `drStep` and `Ψhat`. -/
theorem raarStep_eq_convex_comb {ι : Type*} (δ : ℝ) (f : ι → ℝ) (c : ℂ)
    (Ψ Ψhat : EuclideanSpace ℂ ι) :
    raarStep δ f c Ψ Ψhat = (δ : ℂ) • drStep f c Ψ Ψhat + ((1 - δ : ℝ) : ℂ) • Ψhat := by rfl

/-- At `δ = 1`, `raarStep` reduces to `drStep`. -/
@[simp] theorem raarStep_one_eq_drStep {ι : Type*} (f : ι → ℝ) (c : ℂ)
    (Ψ Ψhat : EuclideanSpace ℂ ι) :
    raarStep 1 f c Ψ Ψhat = drStep f c Ψ Ψhat := by
  rw [raarStep_eq_convex_comb]; simp

/-- Fixed-point consistency of `drStep` and `raarStep` on `modulusConstraintSet f`. -/
theorem drStep_and_raarStep_fixed_of_mem {ι : Type*} (δ : ℝ) {f : ι → ℝ} (c : ℂ)
    {Ψ : EuclideanSpace ℂ ι} (hΨ : Ψ ∈ modulusConstraintSet f) :
    drStep f c Ψ Ψ = Ψ ∧ raarStep δ f c Ψ Ψ = Ψ := by
  have hdr : drStep f c Ψ Ψ = Ψ := by
    rw [drStep_def, show (2 : ℂ) • Ψ - Ψ = Ψ by module, modulusProj_eq_self_of_mem hΨ c]; abel
  refine ⟨hdr, ?_⟩
  rw [raarStep_eq_convex_comb, hdr, ← add_smul]
  have h1 : (δ : ℂ) + ((1 - δ : ℝ) : ℂ) = 1 := by push_cast; ring
  rw [h1, one_smul]

end PtychoAPAndDR

/-! ### 2. Section 3.2: ePIE and rPIE Algorithms -/

section ePIEAndrPIE
variable {ιJ α β : Type*} [Fintype α] [Fintype β]

/-- Patch extraction commutes with complex conjugation:
$\mathcal S_\sigma(\mathrm{conj}(u)) = \mathrm{conj}(\mathcal S_\sigma u)$ (line 496 note). -/
theorem patchCLM_vecConj (σ : α → β) (u : EuclideanSpace ℂ β) :
    patchCLM σ (vecConj u) = vecConj (patchCLM σ u) := by ext t; simp

/-- Single-frame ptychographic least-squares objective
$F_j(w, u, \Psi_j) = \frac{1}{2}\|\mathcal F^{-1}\Psi_j - w \circ \mathcal S_j u\|^2$. -/
def frameLSObj (F : EuclideanSpace ℂ α ≃ₗᵢ[ℂ] EuclideanSpace ℂ α) (σ : ιJ → α → β) (j : ιJ)
    (w : EuclideanSpace ℂ α) (u : EuclideanSpace ℂ β) (Ψj : EuclideanSpace ℂ α) : ℝ :=
  (1 / 2 : ℝ) * ‖F.symm Ψj - hadamard w (patchCLM (σ j) u)‖ ^ 2

theorem frameLSObj_def (F : EuclideanSpace ℂ α ≃ₗᵢ[ℂ] EuclideanSpace ℂ α) (σ : ιJ → α → β)
    (j : ιJ) (w : EuclideanSpace ℂ α) (u : EuclideanSpace ℂ β) (Ψj : EuclideanSpace ℂ α) :
    frameLSObj F σ j w u Ψj =
      (1 / 2 : ℝ) * ‖F.symm Ψj - hadamard w (patchCLM (σ j) u)‖ ^ 2 := by rfl

/-- Exact real Fréchet partial derivative of `frameLSObj` with respect to `w`. -/
theorem hasFDerivAt_frameLSObj_w (F : EuclideanSpace ℂ α ≃ₗᵢ[ℂ] EuclideanSpace ℂ α)
    (σ : ιJ → α → β) (j : ιJ) (w : EuclideanSpace ℂ α) (u : EuclideanSpace ℂ β)
    (Ψj : EuclideanSpace ℂ α) :
    HasFDerivAt (fun w' ↦ frameLSObj F σ j w' u Ψj)
      (@innerSL ℝ _ _ _ (InnerProductSpace.rclikeToReal ℂ _)
        (hadamard (vecConj (patchCLM (σ j) u))
          (hadamard w (patchCLM (σ j) u) - F.symm Ψj))) w := by
  have h := hasFDerivAt_half_norm_map_sub_sq (hadamardCLM (patchCLM (σ j) u)) (F.symm Ψj) w
  rw [hadamardCLM_adjoint, hadamardCLM_apply, hadamardCLM_apply, hadamard_comm _ w] at h
  refine h.congr_of_eventuallyEq (Filter.Eventually.of_forall fun w' ↦ ?_)
  simp [frameLSObj_def, hadamard_comm w']

/-- Exact real Fréchet partial derivative of `frameLSObj` with respect to `u`. -/
theorem hasFDerivAt_frameLSObj_u (F : EuclideanSpace ℂ α ≃ₗᵢ[ℂ] EuclideanSpace ℂ α)
    (σ : ιJ → α → β) (j : ιJ) (w : EuclideanSpace ℂ α) (u : EuclideanSpace ℂ β)
    (Ψj : EuclideanSpace ℂ α) :
    HasFDerivAt (fun u' ↦ frameLSObj F σ j w u' Ψj)
      (@innerSL ℝ _ _ _ (InnerProductSpace.rclikeToReal ℂ _)
        (patchAdjCLM (σ j)
          (hadamard (vecConj w) (hadamard w (patchCLM (σ j) u) - F.symm Ψj)))) u := by
  have h := hasFDerivAt_half_norm_map_sub_sq
    ((hadamardCLM w).comp (patchCLM (σ j))) (F.symm Ψj) u
  rw [ContinuousLinearMap.adjoint_comp, hadamardCLM_adjoint, patchCLM_adjoint,
    ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply, hadamardCLM_apply,
    hadamardCLM_apply] at h
  refine h.congr_of_eventuallyEq (Filter.Eventually.of_forall fun u' ↦ ?_)
  simp [frameLSObj_def]

/-- Parallel `ePIE` update `(w^{k+1}, u^{k+1})` at frame `j` (`\label{eq:ePIE}`, lines 493–500). -/
def ePIEStep (F : EuclideanSpace ℂ α ≃ₗᵢ[ℂ] EuclideanSpace ℂ α) (σ : ιJ → α → β)
    (f : ιJ → α → ℝ) (c : ℂ) (d₁ d₂ : ℝ) (j : ιJ)
    (w : EuclideanSpace ℂ α) (u : EuclideanSpace ℂ β) :
    EuclideanSpace ℂ α × EuclideanSpace ℂ β :=
  let ψ := ptychoFrame F σ j w u
  let Δ := F.symm (ψ - modulusProj (f j) c ψ)
  (w - ((d₂ / lInfNorm (patchCLM (σ j) u) ^ 2 : ℝ) : ℂ) •
      hadamard (patchCLM (σ j) (vecConj u)) Δ,
   u - ((d₁ / lInfNorm (patchAdjCLM (σ j) w) ^ 2 : ℝ) : ℂ) •
      patchAdjCLM (σ j) (hadamard (vecConj w) Δ))

theorem ePIEStep_def (F : EuclideanSpace ℂ α ≃ₗᵢ[ℂ] EuclideanSpace ℂ α) (σ : ιJ → α → β)
    (f : ιJ → α → ℝ) (c : ℂ) (d₁ d₂ : ℝ) (j : ιJ)
    (w : EuclideanSpace ℂ α) (u : EuclideanSpace ℂ β) :
    ePIEStep F σ f c d₁ d₂ j w u =
      let ψ := ptychoFrame F σ j w u
      let Δ := F.symm (ψ - modulusProj (f j) c ψ)
      (w - ((d₂ / lInfNorm (patchCLM (σ j) u) ^ 2 : ℝ) : ℂ) •
          hadamard (patchCLM (σ j) (vecConj u)) Δ,
       u - ((d₁ / lInfNorm (patchAdjCLM (σ j) w) ^ 2 : ℝ) : ℂ) •
          patchAdjCLM (σ j) (hadamard (vecConj w) Δ)) := by rfl

/-- `ePIEStep` is a parallel scalar-step gradient-descent update on `frameLSObj` at the projected
frame `Ψj = modulusProj (f j) c (ptychoFrame F σ j w u)`. -/
theorem ePIEStep_eq_grad_step (F : EuclideanSpace ℂ α ≃ₗᵢ[ℂ] EuclideanSpace ℂ α)
    (σ : ιJ → α → β) (f : ιJ → α → ℝ) (c : ℂ) (d₁ d₂ : ℝ) (j : ιJ)
    (w : EuclideanSpace ℂ α) (u : EuclideanSpace ℂ β) :
    let Ψj := modulusProj (f j) c (ptychoFrame F σ j w u)
    ePIEStep F σ f c d₁ d₂ j w u =
      (w - ((d₂ / lInfNorm (patchCLM (σ j) u) ^ 2 : ℝ) : ℂ) •
          hadamard (vecConj (patchCLM (σ j) u)) (hadamard w (patchCLM (σ j) u) - F.symm Ψj),
       u - ((d₁ / lInfNorm (patchAdjCLM (σ j) w) ^ 2 : ℝ) : ℂ) •
          patchAdjCLM (σ j)
            (hadamard (vecConj w) (hadamard w (patchCLM (σ j) u) - F.symm Ψj))) := by
  intro Ψj
  have hΔ : F.symm (ptychoFrame F σ j w u - Ψj) = hadamard w (patchCLM (σ j) u) - F.symm Ψj := by
    rw [map_sub, ptychoFrame_def, LinearIsometryEquiv.symm_apply_apply]
  rw [ePIEStep_def, patchCLM_vecConj]; dsimp only; rw [hΔ]

/-- Parallel `rPIE` update `(w^{k+1}, u^{k+1})` at frame `j` (`\label{eq:rPIE}`, lines 508–516). -/
def rPIEStep (F : EuclideanSpace ℂ α ≃ₗᵢ[ℂ] EuclideanSpace ℂ α) (σ : ιJ → α → β)
    (f : ιJ → α → ℝ) (c : ℂ) (δ : ℝ) (j : ιJ)
    (w : EuclideanSpace ℂ α) (u : EuclideanSpace ℂ β) :
    EuclideanSpace ℂ α × EuclideanSpace ℂ β :=
  let ψ := ptychoFrame F σ j w u
  let Δ := F.symm (ψ - modulusProj (f j) c ψ)
  let gW := hadamard (patchCLM (σ j) (vecConj u)) Δ
  let gU := patchAdjCLM (σ j) (hadamard (vecConj w) Δ)
  (WithLp.toLp 2 fun t ↦ w t -
      gW t / ((δ * lInfNorm (patchCLM (σ j) u) ^ 2 + (1 - δ) * vecNormSq u (σ j t) : ℝ) : ℂ),
   WithLp.toLp 2 fun k ↦ u k -
      gU k / ((δ * lInfNorm (patchAdjCLM (σ j) w) ^ 2 +
        (1 - δ) * realPatchAdj (σ j) (vecNormSq w) k : ℝ) : ℂ))

theorem rPIEStep_def (F : EuclideanSpace ℂ α ≃ₗᵢ[ℂ] EuclideanSpace ℂ α) (σ : ιJ → α → β)
    (f : ιJ → α → ℝ) (c : ℂ) (δ : ℝ) (j : ιJ)
    (w : EuclideanSpace ℂ α) (u : EuclideanSpace ℂ β) :
    rPIEStep F σ f c δ j w u =
      let ψ := ptychoFrame F σ j w u
      let Δ := F.symm (ψ - modulusProj (f j) c ψ)
      let gW := hadamard (patchCLM (σ j) (vecConj u)) Δ
      let gU := patchAdjCLM (σ j) (hadamard (vecConj w) Δ)
      (WithLp.toLp 2 fun t ↦ w t - gW t / ((δ * lInfNorm (patchCLM (σ j) u) ^ 2 +
          (1 - δ) * vecNormSq u (σ j t) : ℝ) : ℂ),
       WithLp.toLp 2 fun k ↦ u k - gU k / ((δ * lInfNorm (patchAdjCLM (σ j) w) ^ 2 +
          (1 - δ) * realPatchAdj (σ j) (vecNormSq w) k : ℝ) : ℂ)) := by rfl

/-- At `δ = 1`, `rPIEStep` reduces identically to `ePIEStep` with default stepsizes `d₁ = d₂ = 1`.
-/
@[simp] theorem rPIEStep_one_eq_ePIEStep (F : EuclideanSpace ℂ α ≃ₗᵢ[ℂ] EuclideanSpace ℂ α)
    (σ : ιJ → α → β) (f : ιJ → α → ℝ) (c : ℂ) (j : ιJ)
    (w : EuclideanSpace ℂ α) (u : EuclideanSpace ℂ β) :
    rPIEStep F σ f c 1 j w u = ePIEStep F σ f c 1 1 j w u := by
  ext t <;> simp [rPIEStep_def, ePIEStep_def, div_eq_inv_mul, mul_comm]

private lemma lInfNorm_pos_of_ne_zero {ι : Type*} [Fintype ι] {x : EuclideanSpace ℂ ι}
    (hx : x ≠ 0) : 0 < lInfNorm x := by
  have hex : ∃ t : ι, x t ≠ 0 := by
    by_contra! hall; exact hx (by ext t; exact hall t)
  rcases hex with ⟨t, ht⟩
  exact lt_of_lt_of_le (norm_pos_iff.mpr ht) (norm_apply_le_lInfNorm x t)

/-- Strictly positive `rPIE` denominators whenever `δ ∈ (0, 1)` and the extracted patch / adjoint
probe are nonzero. -/
theorem rPIE_denominators_pos {δ : ℝ} (hδ : δ ∈ Set.Ioo 0 1) (σ : ιJ → α → β) (j : ιJ)
    {w : EuclideanSpace ℂ α} {u : EuclideanSpace ℂ β}
    (hu : patchCLM (σ j) u ≠ 0) (hw : patchAdjCLM (σ j) w ≠ 0) :
    (∀ t, 0 < δ * lInfNorm (patchCLM (σ j) u) ^ 2 + (1 - δ) * vecNormSq u (σ j t)) ∧
      ∀ k, 0 < δ * lInfNorm (patchAdjCLM (σ j) w) ^ 2 +
        (1 - δ) * realPatchAdj (σ j) (vecNormSq w) k := by
  have hδ0 := hδ.1; have hδ1 : 0 < 1 - δ := sub_pos.mpr hδ.2
  have hpu := lInfNorm_pos_of_ne_zero hu; have hpw := lInfNorm_pos_of_ne_zero hw
  refine ⟨fun t ↦ add_pos_of_pos_of_nonneg (by positivity)
    (mul_nonneg hδ1.le (vecNormSq_nonneg u _)), fun k ↦ ?_⟩
  have hnn : 0 ≤ realPatchAdj (σ j) (vecNormSq w) k := by
    classical rw [realPatchAdj_apply]; exact Finset.sum_nonneg fun t _ ↦ vecNormSq_nonneg w t
  exact add_pos_of_pos_of_nonneg (by positivity) (mul_nonneg hδ1.le hnn)

/-- **CDI (`J = 1`) comparison of `ePIE` (`d₁ = d₂ = 1`) and unregularized `AP`** (line 526). -/
theorem cdi_epie_vs_ap (F : EuclideanSpace ℂ α ≃ₗᵢ[ℂ] EuclideanSpace ℂ α)
    (f : Unit → α → ℝ) (c : ℂ) (w u : EuclideanSpace ℂ α) (t : α)
    (ht : ‖u t‖ = lInfNorm u) (hpos : 0 < lInfNorm u) :
    (ePIEStep F (fun _ ↦ id) f c 1 1 () w u).1 t =
      ptychoSubsolverW F (fun _ : Unit ↦ id) 0 u
        (stackFrames fun _ : Unit ↦
          modulusProj (f ()) c (ptychoFrame F (fun _ : Unit ↦ id) () w u)) t := by
  set Ψj := modulusProj (f ()) c (ptychoFrame F (fun _ ↦ id) () w u)
  rw [ePIEStep_eq_grad_step, ptychoSubsolverW_apply, ptychoAu_adjoint]
  simp only [Finset.univ_unique, PUnit.default_eq_unit, Finset.sum_singleton, patchCLM_id,
    frameOf_stackFrames, PiLp.sub_apply, PiLp.smul_apply, hadamard_apply, vecConj_apply,
    smul_eq_mul, add_zero, vecNormSq_apply, id_eq, ht]
  have hden : (lInfNorm u : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hpos.ne'
  have hmul : star (u t) * u t = ((lInfNorm u ^ 2 : ℝ) : ℂ) := by
    rw [Complex.star_def, mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq, ht]
  push_cast; field_simp [hden]
  calc w t * ((lInfNorm u : ℂ) ^ 2) - star (u t) * (w t * u t - (F.symm Ψj) t)
    _ = w t * ((lInfNorm u : ℂ) ^ 2 - star (u t) * u t) + star (u t) * (F.symm Ψj) t := by ring
    _ = star (u t) * (F.symm Ψj) t := by
        rw [← Complex.ofReal_pow, hmul, sub_self, mul_zero, zero_add]

end ePIEAndrPIE

section Witness

/-- Non-degenerate 3-frame overlapping ptychography witness on `ZMod 2` / `ZMod 4`
(`ZMod.unitaryDFT 2`, `witnessPatch`, `probeWitness`, `sampleWitness`): jointly verifies
`isMinOn_modulusProj`, `isMinOn_ptychoSubsolverW`, `isMinOn_ptychoSubsolverU`,
`rPIEStep_one_eq_ePIEStep`, and `rPIE_denominators_pos`. -/
theorem alternatingProjection_witness :
    let F := ZMod.unitaryDFT 2
    let f : Fin 3 → ZMod 2 → ℝ := fun _ _ ↦ 1
    let fFlat : Fin 3 × ZMod 2 → ℝ := fun _ ↦ 1
    let Ψ : EuclideanSpace ℂ (Fin 3 × ZMod 2) :=
      ptychoOp F witnessPatch probeWitness sampleWitness
    IsMinOn (fun Ψhat ↦ ‖Ψhat - Ψ‖ ^ 2) (modulusConstraintSet fFlat)
        (modulusProj fFlat 1 Ψ) ∧
      IsMinOn
        (fun w ↦ ptychoLSObj F witnessPatch w sampleWitness Ψ + (1 / 2 : ℝ) * ‖w‖ ^ 2)
        Set.univ (ptychoSubsolverW F witnessPatch 1 sampleWitness Ψ) ∧
      IsMinOn
        (fun u ↦ ptychoLSObj F witnessPatch probeWitness u Ψ + (1 / 2 : ℝ) * ‖u‖ ^ 2)
        Set.univ (ptychoSubsolverU F witnessPatch 1 probeWitness Ψ) ∧
      rPIEStep F witnessPatch f 1 1 0 probeWitness sampleWitness =
        ePIEStep F witnessPatch f 1 1 1 0 probeWitness sampleWitness ∧
      patchCLM (witnessPatch 0) sampleWitness ≠ 0 ∧
      patchAdjCLM (witnessPatch 0) probeWitness ≠ 0 ∧
      (∀ t : ZMod 2,
        0 < (1 / 2 : ℝ) * lInfNorm (patchCLM (witnessPatch 0) sampleWitness) ^ 2 +
          (1 - 1 / 2 : ℝ) * vecNormSq sampleWitness (witnessPatch 0 t)) ∧
      (∀ k : ZMod 4,
        0 < (1 / 2 : ℝ) * lInfNorm (patchAdjCLM (witnessPatch 0) probeWitness) ^ 2 +
          (1 - 1 / 2 : ℝ) * realPatchAdj (witnessPatch 0) (vecNormSq probeWitness) k) := by
  intro F f fFlat Ψ
  have hpu_ne : patchCLM (witnessPatch 0) sampleWitness ≠ 0 := by
    intro h0
    have hval := congrFun (congrArg WithLp.ofLp h0) (0 : ZMod 2)
    have hp0 : witnessPatch 0 (0 : ZMod 2) = (0 : ZMod 4) := by rw [witnessPatch_def]; decide
    simp only [patchCLM_apply, hp0, sampleWitness_apply, ↓reduceIte, WithLp.ofLp_zero,
      Pi.zero_apply] at hval
    exact one_ne_zero hval
  have hpw_ne : patchAdjCLM (witnessPatch 0) probeWitness ≠ 0 := by
    intro h0
    have hval := congrFun (congrArg WithLp.ofLp h0) (witnessPatch 0 (0 : ZMod 2))
    rw [patchAdjCLM_apply_of_injective (witnessPatch_injective 0) probeWitness 0] at hval
    simp only [probeWitness_apply, ↓reduceIte, WithLp.ofLp_zero, Pi.zero_apply] at hval
    exact one_ne_zero hval
  have hden :=
    rPIE_denominators_pos (by constructor <;> norm_num : (1 / 2 : ℝ) ∈ Set.Ioo 0 1)
      witnessPatch (0 : Fin 3) hpu_ne hpw_ne
  exact ⟨isMinOn_modulusProj norm_one Ψ,
    (isMinOn_ptychoSubsolverW F witnessPatch zero_lt_one sampleWitness Ψ).2.1,
    (isMinOn_ptychoSubsolverU F witnessPatch zero_lt_one probeWitness Ψ).2.1,
    rPIEStep_one_eq_ePIEStep F witnessPatch f 1 0 probeWitness sampleWitness,
    hpu_ne, hpw_ne, hden.1, hden.2⟩

end Witness

end Papers.arxiv_2211_06619

end
