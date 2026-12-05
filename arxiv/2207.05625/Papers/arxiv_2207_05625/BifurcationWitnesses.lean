module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: A.C. Alvarez, J. Bruining, D. Marchesin,
   "Nonlinear wave interactions in geochemical modeling", arXiv:2207.05625 (arXiv:2207.05625v1),
   https://arxiv.org/abs/2207.05625, DOI: https://doi.org/10.1016/j.jde.2022.12.034. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2207_05625.BifurcationLoci
public import Papers.arxiv_2207_05625.CoincidenceLoci

import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-!
# Section 4 Bifurcation Counterexample and Intended-Domain Witnesses

Intended-domain $m = 1$ (`StateSpace 1`) counterexample and concrete geometric witnesses for the
coincidence locus, saturation inflection locus, and chemical characteristic speed gradient from
Section 4 (`\section{Bifurcation loci}`, `Surfacecomplexx1.tex`,
lines 593–676) of A. C. Alvarez, J. Bruining, and D. Marchesin, *Nonlinear wave interactions in
geochemical modeling* (`arXiv:2207.05625v1`), proved under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2207_05625.exists_fderiv_chemicalSpeed_ne_zero_at_coincidence`: smooth
  intended-domain $m = 1$ counterexample at physical porosity $\varphi = 1 / 2 \in (0, 1)$ and
  positive Darcy velocity $u = 1$ showing that at an interior coincidence state
  $(s, y) = (3 / 4, 0) \in \Gamma_\Lambda$ ($\lambda_s = \lambda_\Lambda = 48 / 25$,
  $\Lambda = 9 / 2 > 1$) of a compositional S-shaped quadratic Brooks–Corey flow with
  $D_y f(s, y) \neq 0$, a genuine chemical right eigenvector $r_\Lambda$ satisfies
  $D \lambda_\Lambda(s, y, u)(r_\Lambda) = -6 / 25 \neq 0$.
- `Papers.arxiv_2207_05625.exists_coincidenceLocus_two_branch_witness`: positive and negative
  $m = 1$ witnesses verifying topological disconnection (`SeparatedNhds` and `¬ IsPreconnected`)
  of the two-branch coincidence locus for a strictly composition-dependent S-shaped flow, together
  with explicit interior membership and non-membership checks on `coincidenceLocus` and
  `saturationInflectionLocus` for `ConservationLaw.cubicBuckleyLeverett`.
- `Papers.arxiv_2207_05625.exists_chemicalSpeed_barrier_witness`: physical-porosity
  ($\varphi = 1 / 2 \in (0, 1)$, $u = 1 > 0$) compositional S-shaped flow witness on the fixed-point
  barrier $\mathcal{C}_s = \{f(s, y) = s\}$ at $(s, y) = (1 / 2, 0)$ with $D_y f(s, y) \neq 0$,
  verifying $D \lambda_\Lambda(s, y, u)(r_\Lambda) = 0$ via `fderiv_chemicalSpeed_eq_zero_on_cs`.

## Source correspondence

- Lemma  and Section 4.1 (`Surfacecomplexx1.tex`, lines 601–628):
  `exists_coincidenceLocus_two_branch_witness`.
- Section 4.2 (`\eqref{is}`, Proposition , `\eqref{fint}`, and
  $\mathcal{C}_s$, `Surfacecomplexx1.tex`, lines 634–676):
  `exists_fderiv_chemicalSpeed_ne_zero_at_coincidence`,
  `exists_coincidenceLocus_two_branch_witness`,
  `exists_chemicalSpeed_barrier_witness`.

## Formalization Notes

- Erratum 3 (`Surfacecomplexx1.tex`, Proposition , `\eqref{fint}`,
  lines 645–675): the source claims that $(\lambda_s - \lambda_{\Lambda_i})$ factors
  unconditionally out of $\nabla \lambda_{\Lambda_i} \cdot \vec{r}_{\Lambda_i}$, classifying the
  coincidence locus $\Gamma_{\Lambda_i} = \{\lambda_s = \lambda_{\Lambda_i}\}$ as part of the
  chemical inflection locus. When $\partial_y f \neq 0$ (permitted by the compositional flow
  assumptions whenever phase viscosity depends on composition $y$), this factorization fails:
  `exists_fderiv_chemicalSpeed_ne_zero_at_coincidence` constructs a smooth $m = 1$ coincidence
  eigenstate with $\lambda_s = \lambda_\Lambda = 48 / 25$ and
  $D \lambda_\Lambda(s, y, u)(r_\Lambda) = -6 / 25 \neq 0$, whereas
  `exists_chemicalSpeed_barrier_witness` confirms on the same physical model at
  $(s, y) = (1 / 2, 0)$ that the fixed-point barrier $\mathcal{C}_s = \{f(s, y) = s\}$ genuinely
  annihilates $D \lambda_\Lambda \cdot r_\Lambda$ even when $D_y f(s, y) \neq 0$.
-/

public noncomputable section

namespace Papers.arxiv_2207_05625

open Matrix Set

private lemma sum_fin_three (g : Fin 3 → ℝ) :
    ∑ j : Fin 3, g j = g 0 + (∑ k : Fin 1, g k.succ.castSucc) + g (Fin.last 2) := by
  rw [Fin.sum_univ_succ, Fin.sum_univ_castSucc]
  simp_rw [Fin.succ_castSucc, Fin.succ_last, add_assoc]

private lemma fderiv_mul_exp_coord_zero (a c : ℝ) :
    fderiv ℝ (fun z : EuclideanSpace ℝ (Fin 1) ↦ a * Real.exp (c * z.ofLp 0)) 0
        (EuclideanSpace.single 0 1) = a * c := by
  let p₀ : EuclideanSpace ℝ (Fin 1) →L[ℝ] ℝ := EuclideanSpace.proj (0 : Fin 1)
  have h : HasFDerivAt (fun z ↦ a * Real.exp (c * p₀ z))
      (a • (Real.exp (c * p₀ 0) • (c • p₀))) 0 :=
    ((p₀.hasFDerivAt (x := 0)).const_mul c).exp.const_mul a
  change fderiv ℝ (fun z ↦ a * Real.exp (c * p₀ z)) 0 (EuclideanSpace.single 0 1) = a * c
  rw [h.fderiv]; simp [p₀]

private lemma fderiv_exp_coord_zero (c : ℝ) :
    fderiv ℝ (fun z : EuclideanSpace ℝ (Fin 1) ↦ Real.exp (c * z.ofLp 0)) 0
        (EuclideanSpace.single 0 1) = c := by
  simpa using fderiv_mul_exp_coord_zero 1 c

private lemma quadraticRatio_denom_pos {M : ℝ} (hM : 0 < M) (s : ℝ) :
    0 < s ^ 2 + M * (1 - s) ^ 2 := by
  by_cases hs : s = 0
  · subst hs; positivity
  · exact add_pos_of_pos_of_nonneg (sq_pos_of_ne_zero hs) (mul_nonneg hM.le (sq_nonneg _))

private lemma hasDerivAt_quadraticRatio_denom (M s : ℝ) :
    HasDerivAt (fun t ↦ t ^ 2 + M * (1 - t) ^ 2) (2 * s - 2 * M * (1 - s)) s := by
  have h1ms : HasDerivAt (fun t ↦ (1 - t) ^ 2) (2 * (1 - s) * (-1)) s := by
    simpa using (((hasDerivAt_const s (1 : ℝ)).fun_sub (hasDerivAt_id' s)).fun_pow 2)
  exact ((hasDerivAt_pow 2 s).fun_add (h1ms.const_mul M)).congr_deriv (by ring)

private lemma hasDerivAt_quadraticRatio {M : ℝ} (hM : 0 < M) (s : ℝ) :
    HasDerivAt (fun t ↦ t ^ 2 / (t ^ 2 + M * (1 - t) ^ 2))
      (2 * M * s * (1 - s) / (s ^ 2 + M * (1 - s) ^ 2) ^ 2) s := by
  have hne : s ^ 2 + M * (1 - s) ^ 2 ≠ 0 := (quadraticRatio_denom_pos hM s).ne'
  refine ((hasDerivAt_pow 2 s).fun_div (hasDerivAt_quadraticRatio_denom M s) hne).congr_deriv ?_
  field_simp; ring

private lemma deriv2_quadraticRatio {M : ℝ} (hM : 0 < M) (s : ℝ) :
    deriv (deriv (fun t ↦ t ^ 2 / (t ^ 2 + M * (1 - t) ^ 2))) s =
      2 * M * ((1 + M) * s ^ 2 * (2 * s - 3) + M) / (s ^ 2 + M * (1 - s) ^ 2) ^ 3 := by
  have hderiv_eq : deriv (fun t ↦ t ^ 2 / (t ^ 2 + M * (1 - t) ^ 2)) =
      fun t ↦ 2 * M * t * (1 - t) / (t ^ 2 + M * (1 - t) ^ 2) ^ 2 :=
    funext fun t ↦ (hasDerivAt_quadraticRatio hM t).deriv
  have hne : s ^ 2 + M * (1 - s) ^ 2 ≠ 0 := (quadraticRatio_denom_pos hM s).ne'
  have hD2 : HasDerivAt (fun t ↦ (t ^ 2 + M * (1 - t) ^ 2) ^ 2)
      (2 * (s ^ 2 + M * (1 - s) ^ 2) * (2 * s - 2 * M * (1 - s))) s := by
    simpa using (hasDerivAt_quadraticRatio_denom M s).fun_pow 2
  have hnum : HasDerivAt (fun t ↦ 2 * M * t * (1 - t)) (2 * M * (1 - 2 * s)) s := by
    rw [show (fun t ↦ 2 * M * t * (1 - t)) = fun t ↦ 2 * M * t - 2 * M * t ^ 2 by ext t; ring]
    exact (((hasDerivAt_id' s).const_mul (2 * M)).fun_sub
      ((hasDerivAt_pow 2 s).const_mul (2 * M))).congr_deriv (by ring)
  rw [hderiv_eq, (hnum.fun_div hD2 (pow_ne_zero 2 hne)).deriv]
  field_simp; ring

private def ceRw (z : EuclideanSpace ℝ (Fin 1)) : Fin 3 → ℝ :=
  stateVec (2 * Real.exp (-(1 / 2 : ℝ) * z.ofLp 0))
    (fun k ↦ Real.exp (6 * z.ofLp k)) (Real.exp (5 * z.ofLp 0))

private def ceRo (z : EuclideanSpace ℝ (Fin 1)) : Fin 3 → ℝ :=
  stateVec (Real.exp (-2 * z.ofLp 0))
    (fun k ↦ Real.exp (7 * z.ofLp k)) (2 * Real.exp ((5 / 2 : ℝ) * z.ofLp 0))

private def ceFlow (t : ℝ) (z : EuclideanSpace ℝ (Fin 1)) : ℝ :=
  ConservationLaw.quadraticBrooksCoreyFlow 1 (Real.exp (z.ofLp 0)) t

private lemma ce_densities_pos (z : EuclideanSpace ℝ (Fin 1)) (j : Fin 3) :
    0 < ceRw z j ∧ 0 < ceRo z j := by
  refine Fin.cases ?_ (Fin.lastCases ?_ fun _ ↦ ?_) j
  · simp only [ceRw, ceRo, stateVec_zero]
    exact ⟨mul_pos zero_lt_two (Real.exp_pos _), Real.exp_pos _⟩
  · simp only [ceRw, ceRo, Fin.succ_last, stateVec_last]
    exact ⟨Real.exp_pos _, mul_pos zero_lt_two (Real.exp_pos _)⟩
  · simp only [ceRw, ceRo, stateVec_castSucc_succ]
    exact ⟨Real.exp_pos _, Real.exp_pos _⟩

private lemma ce_densities_differentiable (j : Fin 3) :
    Differentiable ℝ (fun z ↦ ceRw z j) ∧ Differentiable ℝ (fun z ↦ ceRo z j) := by
  let p₀ : EuclideanSpace ℝ (Fin 1) →L[ℝ] ℝ := EuclideanSpace.proj (0 : Fin 1)
  let d := fun c : ℝ ↦ (p₀.differentiable.const_mul c).exp
  refine Fin.cases ?_ (Fin.lastCases ?_ fun k ↦ ?_) j
  · simp only [ceRw, ceRo, stateVec_zero]; exact ⟨(d _).const_mul _, d _⟩
  · simp only [ceRw, ceRo, Fin.succ_last, stateVec_last]; exact ⟨d _, (d _).const_mul _⟩
  · rw [Subsingleton.elim k 0]
    simp only [ceRw, ceRo, stateVec_castSucc_succ]; exact ⟨d _, d _⟩

private lemma ceFlow_deriv_s_at_zero (s : ℝ) :
    deriv (fun t ↦ ceFlow t 0) s = 2 * s * (1 - s) / (s ^ 2 + (1 - s) ^ 2) ^ 2 := by
  have h0 : (fun t ↦ ceFlow t 0) = fun t ↦ t ^ 2 / (t ^ 2 + 1 * (1 - t) ^ 2) := by
    ext t; simp [ceFlow, ConservationLaw.quadraticBrooksCoreyFlow_def]
  rw [h0, (hasDerivAt_quadraticRatio zero_lt_one s).deriv]; ring

private lemma ceFlow_fderiv_y_at_zero (s : ℝ) (hs : s ^ 2 + (1 - s) ^ 2 ≠ 0) :
    fderiv ℝ (ceFlow s) 0 (EuclideanSpace.single 0 1) =
      s ^ 2 * (1 - s) ^ 2 / (s ^ 2 + (1 - s) ^ 2) ^ 2 := by
  let p₀ : EuclideanSpace ℝ (Fin 1) →L[ℝ] ℝ := EuclideanSpace.proj (0 : Fin 1)
  have hd1 := (((Real.hasDerivAt_exp (0 : ℝ)).fun_inv (Real.exp_pos 0).ne').const_mul
    ((1 - s) ^ 2)).const_add (s ^ 2)
  have hd2 := (hd1.fun_inv (by simpa using hs)).const_mul (s ^ 2)
  have hf := hd2.comp_hasFDerivAt (0 : EuclideanSpace ℝ (Fin 1)) (p₀.hasFDerivAt (x := 0))
  have heq : (fun y ↦ s ^ 2 * (s ^ 2 + (1 - s) ^ 2 * (Real.exp y)⁻¹)⁻¹) ∘ p₀ = ceFlow s := by
    ext z; simp [ceFlow, ConservationLaw.quadraticBrooksCoreyFlow_def, div_eq_mul_inv, p₀]
  rw [← heq, hf.fderiv]; simp [p₀]; field_simp

private lemma ceFlow_differentiable : Differentiable ℝ (Function.uncurry ceFlow) := by
  let ps : ℝ × EuclideanSpace ℝ (Fin 1) →L[ℝ] ℝ := ContinuousLinearMap.fst ℝ ℝ _
  let py : ℝ × EuclideanSpace ℝ (Fin 1) →L[ℝ] ℝ :=
    (EuclideanSpace.proj (0 : Fin 1)).comp (ContinuousLinearMap.snd ℝ ℝ _)
  have heq : Function.uncurry ceFlow = fun q ↦
      ps q ^ 2 * (ps q ^ 2 + (1 - ps q) ^ 2 * (Real.exp (py q))⁻¹)⁻¹ := by
    ext ⟨t, z⟩
    simp [ceFlow, ConservationLaw.quadraticBrooksCoreyFlow_def, div_eq_mul_inv, ps, py]
  have hden : ∀ q, ps q ^ 2 + (1 - ps q) ^ 2 * (Real.exp (py q))⁻¹ ≠ 0 := fun q ↦ by
    by_cases hq : ps q = 0
    · simp [hq]
    · exact ne_of_gt (add_pos_of_pos_of_nonneg (by positivity)
        (mul_nonneg (sq_nonneg _) (inv_nonneg.2 (Real.exp_pos _).le)))
  rw [heq]
  exact (ps.differentiable.pow 2).mul (((ps.differentiable.pow 2).add
    ((((differentiable_const 1).sub ps.differentiable).pow 2).mul
      (py.differentiable.exp.fun_inv fun _ ↦ (Real.exp_pos _).ne'))).fun_inv hden)

private lemma ce_chemMat :
    chemMatA (1 / 2) ceRw ceRo 0 0 0 = 9 ∧ chemMatB (1 / 2) ceRw ceRo 0 0 0 = 2 := by
  refine ⟨?_, ?_⟩
  · simp only [chemMatA_apply, elimVarsigma_def, elimVarrho_def, elimNu_def, rhoJump_def,
      ceRw, ceRo, stateVec_zero, stateVec_middle, stateVec_last, PiLp.zero_apply, mul_zero,
      Real.exp_zero, fderiv_mul_exp_coord_zero, fderiv_exp_coord_zero]; norm_num
  · simp only [chemMatB_apply, elimVarsigma_def, elimVartheta_def, elimVarrho_def, elimGamma_def,
      elimNu_def, rhoJump_def, ceRw, ceRo, stateVec_zero, stateVec_middle, stateVec_last,
      PiLp.zero_apply, mul_zero, Real.exp_zero, fderiv_mul_exp_coord_zero, fderiv_exp_coord_zero]
    norm_num

private lemma ce_pivots_ne_zero :
    rhoJump ceRw ceRo 0 0 ≠ 0 ∧ elimNu ceRw ceRo 0 (Fin.last 2) ≠ 0 ∧
      chemMatB (1 / 2) ceRw ceRo 0 ≠ 0 := by
  refine ⟨?_, ?_, fun hB ↦ ?_⟩
  · rw [rhoJump_def]
    simp only [ceRw, ceRo, stateVec_zero, PiLp.zero_apply, mul_zero, Real.exp_zero]; norm_num
  · rw [elimNu_def]
    simp only [ceRw, ceRo, stateVec_zero, stateVec_last, PiLp.zero_apply, mul_zero, Real.exp_zero]
    norm_num
  · have h := congrFun (congrFun hB 0) 0
    rw [ce_chemMat.2] at h; norm_num at h

private lemma ce_chemPencil_mulVec_one :
    (chemMatA (1 / 2) ceRw ceRo 0 - (9 / 2 : ℝ) • chemMatB (1 / 2) ceRw ceRo 0) *ᵥ
      (fun _ : Fin 1 ↦ (1 : ℝ)) = 0 := by
  obtain ⟨hA, hB⟩ := ce_chemMat
  ext l
  rw [Subsingleton.elim l 0, Pi.zero_apply, mulVec, dotProduct, Fin.sum_univ_one]
  simp only [Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, hA, hB]; norm_num

private lemma continuous_deriv2_compQuadraticWitness :
    Continuous (fun p : ℝ × EuclideanSpace ℝ (Fin 1) ↦
      deriv (deriv (fun t ↦
        ConservationLaw.quadraticBrooksCoreyFlow 1 (1 + (p.2 0) ^ 2) t)) p.1) := by
  let py : ℝ × EuclideanSpace ℝ (Fin 1) →L[ℝ] ℝ :=
    (EuclideanSpace.proj (0 : Fin 1)).comp (ContinuousLinearMap.snd ℝ ℝ _)
  let M : ℝ × EuclideanSpace ℝ (Fin 1) → ℝ := fun p ↦ (1 + (py p) ^ 2)⁻¹
  have hM_pos : ∀ p, 0 < M p := fun p ↦ inv_pos.2 (by positivity)
  have hM_cont : Continuous M :=
    Continuous.inv₀ (f := fun p ↦ 1 + (py p) ^ 2) (continuous_const.add (py.continuous.pow 2))
      fun p ↦ (add_pos_of_pos_of_nonneg zero_lt_one (sq_nonneg (py p))).ne'
  have heq : (fun p : ℝ × EuclideanSpace ℝ (Fin 1) ↦
        deriv (deriv (fun t ↦
          ConservationLaw.quadraticBrooksCoreyFlow 1 (1 + (p.2 0) ^ 2) t)) p.1) =
      fun p ↦ 2 * M p * ((1 + M p) * p.1 ^ 2 * (2 * p.1 - 3) + M p) /
        (p.1 ^ 2 + M p * (1 - p.1) ^ 2) ^ 3 := by
    ext ⟨s, y⟩
    have hslice : (fun t ↦ ConservationLaw.quadraticBrooksCoreyFlow 1 (1 + (y 0) ^ 2) t) =
        fun t ↦ t ^ 2 / (t ^ 2 + M (s, y) * (1 - t) ^ 2) := by
      ext t; simp [ConservationLaw.quadraticBrooksCoreyFlow_def, M, py, div_eq_mul_inv, mul_comm]
    rw [hslice, deriv2_quadraticRatio (hM_pos (s, y)) s]
  rw [heq]
  have hnum : Continuous fun p : ℝ × EuclideanSpace ℝ (Fin 1) ↦
      2 * M p * ((1 + M p) * p.1 ^ 2 * (2 * p.1 - 3) + M p) :=
    (continuous_const.mul hM_cont).mul
      ((((continuous_const.add hM_cont).mul (continuous_fst.pow 2)).mul
        ((continuous_const.mul continuous_fst).sub continuous_const)).add hM_cont)
  have hden : Continuous fun p : ℝ × EuclideanSpace ℝ (Fin 1) ↦
      (p.1 ^ 2 + M p * (1 - p.1) ^ 2) ^ 3 :=
    ((continuous_fst.pow 2).add
      (hM_cont.mul ((continuous_const.sub continuous_fst).pow 2))).pow 3
  exact hnum.div hden fun p ↦ pow_ne_zero 3 (quadraticRatio_denom_pos (hM_pos p) p.1).ne'

/-- Smooth intended-domain $m = 1$ counterexample refuting an unconditional
$(\lambda_s - \lambda_\Lambda)$ factorization of the chemical characteristic speed directional
derivative when $D_y f(s, y) \neq 0$: on `StateSpace 1` with physical porosity
$\varphi = 1 / 2 \in (0, 1)$, positive Darcy velocity $u = 1 > 0$, stationary rock adsorption
$\rho_r = 0$, differentiable strictly positive phase densities, a differentiable compositional
S-shaped quadratic Brooks–Corey flow $f$ with $D_y f(s, y) \neq 0$, and a nondegenerate chemical
matrix pencil ($\mathcal{B}(y) \neq 0$) admitting external eigenvalue $\Lambda = 9 / 2 > 1$, the
state $(s, y) = (3 / 4, 0)$ lies in `coincidenceLocus f Λ` with
$\lambda_s = \lambda_\Lambda = 48 / 25$, while the genuine chemical right eigenvector
$r = (0, v, -1 / 10)$ satisfies $(A - \lambda_\Lambda B) r = 0$ and
$D \lambda_\Lambda(s, y, u)(r) = -6 / 25 \neq 0$. -/
theorem exists_fderiv_chemicalSpeed_ne_zero_at_coincidence :
    ∃ (φ : ℝ) (rw ro rr : EuclideanSpace ℝ (Fin 1) → Fin 3 → ℝ)
      (f Λ : ℝ → EuclideanSpace ℝ (Fin 1) → ℝ) (sStar : EuclideanSpace ℝ (Fin 1) → ℝ)
      (s : ℝ) (y : EuclideanSpace ℝ (Fin 1)) (u : ℝ) (v : Fin 1 → ℝ) (r : StateSpace 1),
      (0 < φ ∧ φ < 1) ∧ 0 < u ∧
      IsParamSShapedFlow f sStar ∧
      Differentiable ℝ (Function.uncurry f) ∧
      fderiv ℝ (f s) y ≠ 0 ∧
      (Λ s y < 0 ∨ 1 < Λ s y) ∧
      Differentiable ℝ (Function.uncurry Λ) ∧
      (∀ z j, 0 < rw z j ∧ 0 < ro z j) ∧
      (∀ j, Differentiable ℝ (fun z ↦ rw z j) ∧ Differentiable ℝ (fun z ↦ ro z j)) ∧
      (s, y) ∈ coincidenceLocus f Λ ∧
      saturationSpeed φ f s y u = 48 / 25 ∧
      saturationSpeed φ f s y u = chemicalSpeed φ f s y u (Λ s y) ∧
      (∀ j, rr y j = 0 ∧ fderiv ℝ (fun z ↦ rr z j) y = 0) ∧
      (∀ z j, rr z j = 0) ∧
      rhoJump rw ro y 0 ≠ 0 ∧ elimNu rw ro y (Fin.last 2) ≠ 0 ∧
      v ≠ 0 ∧ r.2.1 = WithLp.toLp 2 v ∧
      chemMatB φ rw ro y ≠ 0 ∧
      (chemMatA φ rw ro y - Λ s y • chemMatB φ rw ro y) *ᵥ v = 0 ∧
      pencilMatrix φ rw ro rr f s y u (chemicalSpeed φ f s y u (Λ s y)) *ᵥ
        stateVec r.1 r.2.1 r.2.2 = 0 ∧
      fderiv ℝ (fun p : StateSpace 1 ↦ chemicalSpeed φ f p.1 p.2.1 p.2.2 (Λ p.1 p.2.1))
        (s, y, u) r = -6 / 25 ∧
      fderiv ℝ (fun p : StateSpace 1 ↦ chemicalSpeed φ f p.1 p.2.1 p.2.2 (Λ p.1 p.2.1))
        (s, y, u) r ≠ 0 := by
  obtain ⟨sStar, hsStar, _⟩ :=
    existsUnique_isParamSShapedFlow_quadraticBrooksCoreyFlow
      (m := 1) (μw := fun _ ↦ (1 : ℝ)) (μo := fun z ↦ Real.exp (z.ofLp 0))
      (fun _ ↦ zero_lt_one) (fun z ↦ Real.exp_pos (z.ofLp 0))
  have hf_sy : ceFlow (3 / 4) 0 = 9 / 10 := by
    simp only [ceFlow, ConservationLaw.quadraticBrooksCoreyFlow_def, PiLp.zero_apply, Real.exp_zero]
    norm_num
  have hdf_s : deriv (fun t ↦ ceFlow t 0) (3 / 4) = 24 / 25 := by
    rw [ceFlow_deriv_s_at_zero]; norm_num
  have hdf_y : fderiv ℝ (ceFlow (3 / 4)) 0 (EuclideanSpace.single 0 1) = 9 / 100 := by
    rw [ceFlow_fderiv_y_at_zero (3 / 4) (by norm_num)]; norm_num
  have hfy_ne : fderiv ℝ (ceFlow (3 / 4)) 0 ≠ 0 := fun h0 ↦ by
    have h1 := hdf_y; rw [h0, zero_apply] at h1; norm_num at h1
  have hres : coincidenceResidual ceFlow (fun _ _ ↦ 9 / 2) (3 / 4) 0 = 0 := by
    rw [coincidenceResidual_def, hdf_s, hf_sy]; norm_num
  obtain ⟨hρ, hν, hB_ne⟩ := ce_pivots_ne_zero
  let v : Fin 1 → ℝ := fun _ ↦ 1
  have hfderiv_val :
      fderiv ℝ (fun p : StateSpace 1 ↦
          chemicalSpeed (1 / 2) ceFlow p.1 p.2.1 p.2.2 ((fun _ _ ↦ (9 / 2 : ℝ)) p.1 p.2.1))
        (3 / 4, 0, 1) (0, WithLp.toLp 2 v, -1 / 10) = -6 / 25 := by
    have hfderiv := fderiv_chemicalSpeed_apply (1 / 2) (f := ceFlow) (Λ := fun _ _ ↦ (9 / 2 : ℝ))
      1 (by norm_num) (ceFlow_differentiable (3 / 4, 0)) (differentiableAt_const (9 / 2 : ℝ))
      0 v (-1 / 10)
    rw [hfderiv, dotProduct, sum_fin_three, Fin.sum_univ_one]
    simp only [chemicalSpeedGrad_middle, chemicalSpeedGrad_last, stateVec_zero, stateVec_middle,
      stateVec_last, hdf_y, hf_sy, v, fderiv_const_apply, zero_apply]
    norm_num
  refine ⟨1 / 2, ceRw, ceRo, 0, ceFlow, fun _ _ ↦ 9 / 2, sStar, 3 / 4, 0, 1, v,
    (0, WithLp.toLp 2 v, -1 / 10), ⟨by norm_num, by norm_num⟩, zero_lt_one, hsStar,
    ceFlow_differentiable, hfy_ne, Or.inr (by norm_num), differentiable_const _,
    ce_densities_pos, ce_densities_differentiable,
    mem_coincidenceLocus_iff.mpr ⟨⟨by norm_num, by norm_num⟩, by norm_num, hres⟩,
    by rw [saturationSpeed_def, hdf_s]; norm_num,
    (saturationSpeed_eq_chemicalSpeed_iff (by norm_num) one_ne_zero ceFlow _ _ _).2 hres,
    fun _ ↦ ⟨rfl, by simp⟩, fun _ _ ↦ rfl, hρ, hν,
    fun hv ↦ by have h0 := congrFun hv 0; norm_num [v] at h0, rfl, hB_ne,
    ce_chemPencil_mulVec_one, ?_, hfderiv_val, by rw [hfderiv_val]; norm_num⟩
  ext j
  rw [mulVec, dotProduct, sum_fin_three, Fin.sum_univ_one]
  simp only [pencilMatrix_middle, pencilMatrix_last, xi2_def, xi3_def, chemicalSpeed_def,
    fluxBaseMap_def, rhoJump_def, hdf_y, hf_sy, stateVec_zero, stateVec_middle, stateVec_last,
    mul_zero, v]
  refine Fin.cases ?_ (Fin.lastCases ?_ fun k ↦ ?_) j
  · simp only [ceRw, ceRo, stateVec_zero, PiLp.zero_apply, mul_zero, Real.exp_zero,
      fderiv_mul_exp_coord_zero, fderiv_exp_coord_zero]; norm_num
  · simp only [ceRw, ceRo, Fin.succ_last, stateVec_last, PiLp.zero_apply, mul_zero,
      Real.exp_zero, fderiv_exp_coord_zero, fderiv_mul_exp_coord_zero]; norm_num
  · rw [Subsingleton.elim k 0]
    simp only [ceRw, ceRo, stateVec_castSucc_succ, PiLp.zero_apply, mul_zero, Real.exp_zero,
      fderiv_exp_coord_zero]; norm_num

/-- Intended-domain $m = 1$ positive and negative witnesses for `coincidenceLocus` and
`saturationInflectionLocus`:
(1) for the strictly composition-dependent quadratic Brooks–Corey flow on `EuclideanSpace ℝ (Fin 1)`
at external eigenvalue $\Lambda = -1$, `coincidenceLocus` equals the union of two nonempty,
disjoint, neighborhood-separated (`SeparatedNhds`) lower and upper branch loci and is topologically
disconnected (`¬ IsPreconnected`);
(2) for `ConservationLaw.cubicBuckleyLeverett` on `EuclideanSpace ℝ (Fin 1)`, $(1 / 6, 0)$ lies in
`coincidenceLocus` at $\Lambda = -7 / 18 < 0$ whereas $(1 / 2, 0)$ does not, and $(1 / 2, 0)$ lies
in `saturationInflectionLocus` whereas $(1 / 4, 0)$ does not. -/
theorem exists_coincidenceLocus_two_branch_witness :
    (∃ (f : ℝ → EuclideanSpace ℝ (Fin 1) → ℝ) (sStar : EuclideanSpace ℝ (Fin 1) → ℝ)
        (hf : IsParamSShapedFlow f sStar),
      let hΛ : ∀ _ : EuclideanSpace ℝ (Fin 1), (-1 : ℝ) < 0 ∨ 1 < (-1 : ℝ) :=
        fun _ ↦ Or.inl (by norm_num)
      f (1 / 2) 0 ≠ f (1 / 2) (EuclideanSpace.single 0 1) ∧
      coincidenceLocus f (fun _ _ ↦ -1) =
        coincidenceLeftLocus hf (U := univ) (fun y _ ↦ hΛ y) ∪
          coincidenceRightLocus hf (U := univ) (fun y _ ↦ hΛ y) ∧
      Disjoint (coincidenceLeftLocus hf (U := univ) (fun y _ ↦ hΛ y))
        (coincidenceRightLocus hf (U := univ) (fun y _ ↦ hΛ y)) ∧
      (coincidenceLeftLocus hf (U := univ) (fun y _ ↦ hΛ y)).Nonempty ∧
      (coincidenceRightLocus hf (U := univ) (fun y _ ↦ hΛ y)).Nonempty ∧
      SeparatedNhds (coincidenceLeftLocus hf (U := univ) (fun y _ ↦ hΛ y))
        (coincidenceRightLocus hf (U := univ) (fun y _ ↦ hΛ y)) ∧
      ¬ IsPreconnected (coincidenceLocus f (fun _ _ ↦ -1))) ∧
    ((1 / 6 : ℝ), (0 : EuclideanSpace ℝ (Fin 1))) ∈
      coincidenceLocus (fun s _ ↦ ConservationLaw.cubicBuckleyLeverett s)
        (fun _ _ ↦ (-7 / 18 : ℝ)) ∧
    ((1 / 2 : ℝ), (0 : EuclideanSpace ℝ (Fin 1))) ∉
      coincidenceLocus (fun s _ ↦ ConservationLaw.cubicBuckleyLeverett s)
        (fun _ _ ↦ (-7 / 18 : ℝ)) ∧
    ((1 / 2 : ℝ), (0 : EuclideanSpace ℝ (Fin 1))) ∈
      saturationInflectionLocus
        (fun s (_ : EuclideanSpace ℝ (Fin 1)) ↦ ConservationLaw.cubicBuckleyLeverett s) ∧
    ((1 / 4 : ℝ), (0 : EuclideanSpace ℝ (Fin 1))) ∉
      saturationInflectionLocus
        (fun s (_ : EuclideanSpace ℝ (Fin 1)) ↦ ConservationLaw.cubicBuckleyLeverett s) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · obtain ⟨sStar, hf⟩ := exists_isParamSShapedFlow_compQuadraticWitness
    let hΛ : ∀ _ : EuclideanSpace ℝ (Fin 1), (-1 : ℝ) < 0 ∨ 1 < (-1 : ℝ) :=
      fun _ ↦ Or.inl (by norm_num)
    have hsep : SeparatedNhds (coincidenceLeftLocus hf (U := univ) (fun y _ ↦ hΛ y))
        (coincidenceRightLocus hf (U := univ) (fun y _ ↦ hΛ y)) :=
      separatedNhds_coincidenceLeftLocus_coincidenceRightLocus_of_continuousOn_deriv2
        hf (fun y _ ↦ hΛ y) isOpen_univ continuous_deriv2_compQuadraticWitness.continuousOn
    have huniv : coincidenceLocus
          (fun s (y : EuclideanSpace ℝ (Fin 1)) ↦
            ConservationLaw.quadraticBrooksCoreyFlow 1 (1 + (y 0) ^ 2) s)
          (fun _ _ ↦ -1) =
        coincidenceLeftLocus hf (U := univ) (fun y _ ↦ hΛ y) ∪
          coincidenceRightLocus hf (U := univ) (fun y _ ↦ hΛ y) := by
      simpa [univ_prod_univ] using
        coincidenceLocus_inter_eq_union hf (U := univ) (Λ := fun _ ↦ -1) (fun y _ ↦ hΛ y)
    have hdisc : ¬ IsPreconnected
        (coincidenceLocus
          (fun s (y : EuclideanSpace ℝ (Fin 1)) ↦
            ConservationLaw.quadraticBrooksCoreyFlow 1 (1 + (y 0) ^ 2) s)
          (fun _ _ ↦ -1)) := by
      simpa [univ_prod_univ] using
        not_isPreconnected_coincidenceLocus_inter hf (U := univ) (Λ := fun _ ↦ -1)
          (fun y _ ↦ hΛ y) univ_nonempty hsep
    exact ⟨_, sStar, hf, compQuadraticWitness_ne_at_half, huniv,
      disjoint_coincidenceLeftLocus_coincidenceRightLocus hf _,
      ⟨(coincidenceLeftBranch hf 0 (hΛ 0), 0),
        (mem_coincidenceLeftLocus_iff hf _).mpr ⟨mem_univ 0, rfl⟩⟩,
      ⟨(coincidenceRightBranch hf 0 (hΛ 0), 0),
        (mem_coincidenceRightLocus_iff hf _).mpr ⟨mem_univ 0, rfl⟩⟩, hsep, hdisc⟩
  · rw [mem_coincidenceLocus_iff, coincidenceResidual_def,
      ConservationLaw.deriv_cubicBuckleyLeverett, ConservationLaw.cubicBuckleyLeverett_def]
    norm_num
  · rw [mem_coincidenceLocus_iff, coincidenceResidual_def,
      ConservationLaw.deriv_cubicBuckleyLeverett, ConservationLaw.cubicBuckleyLeverett_def]
    norm_num
  · rw [mem_saturationInflectionLocus_iff, ConservationLaw.deriv2_cubicBuckleyLeverett]; norm_num
  · rw [mem_saturationInflectionLocus_iff, ConservationLaw.deriv2_cubicBuckleyLeverett]; norm_num

/-- Physical-porosity $m = 1$ witness for the repaired fixed-point barrier theorem
`fderiv_chemicalSpeed_eq_zero_on_cs`: at porosity $\varphi = 1 / 2 \in (0, 1)$, Darcy velocity
$u = 1 > 0$, interior saturation $s = 1 / 2 \in (0, 1)$, composition $y = 0$, stationary rock
adsorption $\rho_r = 0$, smooth strictly positive phase densities, and compositional S-shaped
quadratic Brooks–Corey flow $f$ satisfying $f(s, y) = s$ and $D_y f(s, y) \neq 0$, the nondegenerate
chemical pencil ($\mathcal{B}(y) \neq 0$) admits external eigenvalue $\Lambda = 9 / 2 > 1$ and a
nontrivial lifted right eigenvector $r$ satisfying $(A - \lambda_\Lambda B) r = 0$ and
$D \lambda_\Lambda(s, y, u)(r) = 0$. -/
theorem exists_chemicalSpeed_barrier_witness :
    ∃ (φ : ℝ) (rw ro rr : EuclideanSpace ℝ (Fin 1) → Fin 3 → ℝ)
      (f Λ : ℝ → EuclideanSpace ℝ (Fin 1) → ℝ) (sStar : EuclideanSpace ℝ (Fin 1) → ℝ)
      (s : ℝ) (y : EuclideanSpace ℝ (Fin 1)) (u : ℝ) (v : Fin 1 → ℝ) (r : StateSpace 1),
      (0 < φ ∧ φ < 1) ∧ 0 < u ∧
      IsParamSShapedFlow f sStar ∧
      Differentiable ℝ (Function.uncurry f) ∧
      s ∈ Ioo 0 1 ∧ (Λ s y < 0 ∨ 1 < Λ s y) ∧
      Differentiable ℝ (Function.uncurry Λ) ∧
      f s y = s ∧ fderiv ℝ (f s) y ≠ 0 ∧
      (∀ z j, 0 < rw z j ∧ 0 < ro z j) ∧
      (∀ j, Differentiable ℝ (fun z ↦ rw z j) ∧ Differentiable ℝ (fun z ↦ ro z j)) ∧
      (∀ z j, rr z j = 0) ∧ (∀ j, fderiv ℝ (fun z ↦ rr z j) y = 0) ∧
      rhoJump rw ro y 0 ≠ 0 ∧ elimNu rw ro y (Fin.last 2) ≠ 0 ∧
      chemMatB φ rw ro y ≠ 0 ∧
      v ≠ 0 ∧ r.2.1 = WithLp.toLp 2 v ∧ stateVec r.1 r.2.1 r.2.2 ≠ 0 ∧
      (chemMatA φ rw ro y - Λ s y • chemMatB φ rw ro y) *ᵥ v = 0 ∧
      pencilMatrix φ rw ro rr f s y u (chemicalSpeed φ f s y u (Λ s y)) *ᵥ
        stateVec r.1 r.2.1 r.2.2 = 0 ∧
      fderiv ℝ (fun p : StateSpace 1 ↦ chemicalSpeed φ f p.1 p.2.1 p.2.2 (Λ p.1 p.2.1))
        (s, y, u) r = 0 := by
  obtain ⟨sStar, hsStar, _⟩ :=
    existsUnique_isParamSShapedFlow_quadraticBrooksCoreyFlow
      (m := 1) (μw := fun _ ↦ (1 : ℝ)) (μo := fun z ↦ Real.exp (z.ofLp 0))
      (fun _ ↦ zero_lt_one) (fun z ↦ Real.exp_pos (z.ofLp 0))
  let φ : ℝ := 1 / 2
  let rr : EuclideanSpace ℝ (Fin 1) → Fin 3 → ℝ := 0
  let Λ : ℝ → EuclideanSpace ℝ (Fin 1) → ℝ := fun _ _ ↦ 9 / 2
  let s : ℝ := 1 / 2
  let y : EuclideanSpace ℝ (Fin 1) := 0
  let u : ℝ := 1
  let v : Fin 1 → ℝ := fun _ ↦ 1
  let rVec :=
    rightLiftMatrix φ ceRw ceRo rr ceFlow s y u (chemicalSpeed φ ceFlow s y u (Λ s y)) *ᵥ v
  let r : StateSpace 1 := (rVec 0, WithLp.toLp 2 v, rVec (Fin.last 2))
  have hrVec_eq : stateVec r.1 r.2.1 r.2.2 = rVec := by
    conv_rhs => rw [eq_stateVec rVec]
    congr 1; ext k; dsimp only [r, rVec]; rw [rightLiftMatrix_mulVec, stateVec_middle]
  have hfs : ceFlow s y = s := by
    simp only [ceFlow, ConservationLaw.quadraticBrooksCoreyFlow_def, s, y, PiLp.zero_apply,
      Real.exp_zero]
    norm_num
  have hdf_s : deriv (fun t ↦ ceFlow t y) s = 2 := by
    dsimp only [y, s]; rw [ceFlow_deriv_s_at_zero]; norm_num
  have hdf_y : fderiv ℝ (ceFlow s) y (EuclideanSpace.single 0 1) = 1 / 4 := by
    dsimp only [y, s]; rw [ceFlow_fderiv_y_at_zero (1 / 2) (by norm_num)]; norm_num
  have hfy_ne : fderiv ℝ (ceFlow s) y ≠ 0 := fun h0 ↦ by
    have h1 := hdf_y; rw [h0, zero_apply] at h1; norm_num at h1
  obtain ⟨hρ, hν, hB_ne⟩ := ce_pivots_ne_zero
  have hξ : xi1 φ ceFlow s y u (chemicalSpeed φ ceFlow s y u (Λ s y)) ≠ 0 := by
    rw [xi1_def, chemicalSpeed_def, hdf_s, hfs]; norm_num [φ, s, u, Λ]
  have hred : reducedBlockMatrix φ ceRw ceRo rr ceFlow s y u
      (chemicalSpeed φ ceFlow s y u (Λ s y)) *ᵥ v = 0 := by
    ext l
    rw [Subsingleton.elim l 0, Pi.zero_apply, mulVec, dotProduct, Fin.sum_univ_one,
      reducedBlockMatrix_apply,
      xi2_chemicalSpeed ceFlow y u (by norm_num [φ]) (by norm_num [s, Λ]),
      xi3_chemicalSpeed ceFlow y u (by norm_num [φ]) (by norm_num [s, Λ]),
      elimTau_eq_zero_of_fderiv_eq_zero φ ceRw ceRo (fun j ↦ by simp [rr]), hfs]
    ring
  have hpencil : pencilMatrix φ ceRw ceRo rr ceFlow s y u
      (chemicalSpeed φ ceFlow s y u (Λ s y)) *ᵥ stateVec r.1 r.2.1 r.2.2 = 0 := by
    rw [hrVec_eq]; exact pencilMatrix_mulVec_rightLiftMatrix_eq_zero hρ hν hξ hred
  have hv_ne : v ≠ 0 := fun hv ↦ by have h0 := congrFun hv 0; norm_num [v] at h0
  refine ⟨φ, ceRw, ceRo, rr, ceFlow, Λ, sStar, s, y, u, v, r,
    ⟨by norm_num [φ], by norm_num [φ]⟩, by norm_num [u], hsStar, ceFlow_differentiable,
    ⟨by norm_num [s], by norm_num [s]⟩, Or.inr (by norm_num [Λ]), differentiable_const _,
    hfs, hfy_ne, ce_densities_pos, ce_densities_differentiable,
    fun _ _ ↦ rfl, fun j ↦ by simp [rr], hρ, hν, hB_ne, hv_ne, rfl,
    by rw [hrVec_eq]; exact rightLiftMatrix_mulVec_ne_zero φ ceRw ceRo rr ceFlow s y u _ hv_ne,
    ce_chemPencil_mulVec_one, hpencil,
    fderiv_chemicalSpeed_eq_zero_on_cs (by norm_num [φ]) (by norm_num [u]) (by norm_num [s, Λ])
      hfs (fun j ↦ by simp [rr]) hν (ceFlow_differentiable (s, y))
      (differentiableAt_const (9 / 2 : ℝ)) hpencil⟩

end Papers.arxiv_2207_05625
