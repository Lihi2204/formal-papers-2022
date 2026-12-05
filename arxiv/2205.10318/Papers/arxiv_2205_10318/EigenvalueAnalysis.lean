module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Joseph Ryan, "When action is not least for
   systems with action-dependent Lagrangians", arXiv:2205.10318,
   https://arxiv.org/abs/2205.10318, DOI: https://doi.org/10.1063/5.0099612. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2205_10318.Defs

import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.Analysis.Calculus.Bilinear
import TauCeti.Analysis.Calculus.SecondDerivative
import TauCeti.Analysis.InnerProductSpace.Dual

/-!
# Eigenvalue Analysis of the Herglotz Second Variation (Section IV and Appendix A)

Formalization of Section IV and Appendix A of
Joseph Ryan, *"When action is not least for systems with action-dependent Lagrangians"*
(`arXiv:2205.10318`), proved under standard Lean axioms.

## Main declarations

* Reduced second variation:
  `paperSecondVar_eq_exp_mul_reducedSecondVar`, `paperSecondVar_pos_iff`,
  `paperSecondVar_eq_zero_iff`, `paperSecondVar_neg_iff`, `paperSecondVar_nonneg_iff`,
  `paperReducedSecondVar_eq_integral`.
* Appendix A & operator form: `appendixA_P_ibp`,
  `appendixA_Q_ibp_exact`, `appendixA_Q_ibp_symm`, `herglotzQ_flip_eq_self_1D`,
  `magnetic2DLagrangian`, `magnetic2DVariation`, `appendixA_magnetic2D_Q_counterexample`,
  `paperReducedSecondVar_eq_integral_inner_jacobiOp`, `integral_inner_herglotzJacobiOp_symm`.
* Basis matrix & eigenvalue criteria: `herglotzActionMatrix`,
  `herglotzJacobiOp_add`, `herglotzJacobiOp_smul`, `herglotzActionMatrix_symm`,
  `paperReducedSecondVar_basis_expansion`, `herglotzActionMatrix_diagonal`,
  `paperReducedSecondVar_eigenmode_expansion`, `paperSecondVar_pos_of_pos_eigenvalues`,
  `paperSecondVar_eq_zero_of_zero_eigenmode`, `paperSecondVar_neg_of_neg_eigenmode`.
* 1D specialization: `herglotzP_potentialDamping_Icc`,
  `herglotzQ_potentialDamping_Icc`, `herglotzR_potentialDamping_Icc`,
  `paperReducedSecondVar_potentialDamping_eq_sturmQuadForm`,
  `herglotzJacobiOp_potentialDamping_1D`, `herglotzJacobiOp_potentialDamping_eigenvalue_iff`.

## Source correspondence

Read against `aiptemplate.tex` (`arXiv:2205.10318`), lines 469–562
(Section IV) and lines 764–811 (Appendix A).

## Formalization notes

In Appendix A (`\label{eq:Q_beforeintegration}`, lines 777–786), splitting
`2 Q_{ij} y_i \dot{y}_j = Q_{ij} y_i \dot{y}_j + Q_{ji} y_j \dot{y}_i` assumes `Q_{ij} = Q_{ji}`.
For `d ≥ 2`, integrating only the second term leaves `(Q_{ij} - Q_{ji}) y_i \dot{y}_j`, omitted in
`\label{eq:Q_beforeintegration}` and `\label{eq:d2A=ver3}` (lines 784, 802) yet canceling in
`\label{eq:d2A=Lambda}` (`Variational.herglotzJacobiOp`, lines 495, 810).
`appendixA_magnetic2D_Q_counterexample` gives a `C^∞` 2D magnetic Lagrangian on `[0, 1]` where
the LHS of `\label{eq:Q_beforeintegration}` is `-16 / 3 ≠ 0` while its un-repaired RHS is `0`.
-/

public section

noncomputable section

namespace Papers.arxiv_2205_10318

open ContinuousLinearMap Filter Function InnerProductSpace MeasureTheory Metric Set TauCeti
  Variational
open scoped ContDiff Gradient Interval InnerProductSpace Topology

/-! ### 1. Reduced Second Variation Sign Equivalence -/

section ReducedSignEquivalence

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

/-- Exponential scaling relation `f'(tf) = exp(∫_0^{tf} B) * δ²𝒜(tf)`
(`\label{eq:d2A_def}`, lines 469–473). -/
theorem paperSecondVar_eq_exp_mul_reducedSecondVar (L : ℝ × E × E × ℝ → ℝ) (x : ℝ → E)
    (S₀ : ℝ → ℝ) (y : ℝ → E) (tf : ℝ) :
    paperSecondVar L x S₀ y tf =
      Real.exp (∫ s in (0 : ℝ)..tf,
          herglotzDerivS L (s, x s, derivWithin x (Icc 0 tf) s, S₀ s)) *
        paperReducedSecondVar L x S₀ y tf := by
  rw [paperSecondVar_apply, paperReducedSecondVar_apply, herglotzReducedSecondVar_def,
    ← mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, one_mul]

/-- Positivity equivalence between `paperSecondVar` and `paperReducedSecondVar`. -/
theorem paperSecondVar_pos_iff (L : ℝ × E × E × ℝ → ℝ) (x : ℝ → E) (S₀ : ℝ → ℝ) (y : ℝ → E)
    (tf : ℝ) : 0 < paperSecondVar L x S₀ y tf ↔ 0 < paperReducedSecondVar L x S₀ y tf := by
  rw [paperSecondVar_eq_exp_mul_reducedSecondVar]; exact mul_pos_iff_of_pos_left (Real.exp_pos _)

/-- Zero equivalence between `paperSecondVar` and `paperReducedSecondVar`. -/
theorem paperSecondVar_eq_zero_iff (L : ℝ × E × E × ℝ → ℝ) (x : ℝ → E) (S₀ : ℝ → ℝ) (y : ℝ → E)
    (tf : ℝ) : paperSecondVar L x S₀ y tf = 0 ↔ paperReducedSecondVar L x S₀ y tf = 0 := by
  rw [paperSecondVar_eq_exp_mul_reducedSecondVar, mul_eq_zero, or_iff_right (Real.exp_pos _).ne']

/-- Negativity equivalence between `paperSecondVar` and `paperReducedSecondVar`. -/
theorem paperSecondVar_neg_iff (L : ℝ × E × E × ℝ → ℝ) (x : ℝ → E) (S₀ : ℝ → ℝ) (y : ℝ → E)
    (tf : ℝ) : paperSecondVar L x S₀ y tf < 0 ↔ paperReducedSecondVar L x S₀ y tf < 0 := by
  rw [paperSecondVar_eq_exp_mul_reducedSecondVar]
  exact ⟨fun h ↦ (mul_neg_iff.1 h).elim And.right fun h' ↦ ((Real.exp_pos _).not_gt h'.1).elim,
    fun h ↦ mul_neg_of_pos_of_neg (Real.exp_pos _) h⟩

/-- Nonnegativity equivalence between `paperSecondVar` and `paperReducedSecondVar`. -/
theorem paperSecondVar_nonneg_iff (L : ℝ × E × E × ℝ → ℝ) (x : ℝ → E) (S₀ : ℝ → ℝ) (y : ℝ → E)
    (tf : ℝ) : 0 ≤ paperSecondVar L x S₀ y tf ↔ 0 ≤ paperReducedSecondVar L x S₀ y tf := by
  rw [paperSecondVar_eq_exp_mul_reducedSecondVar]; exact mul_nonneg_iff_of_pos_left (Real.exp_pos _)

/-- Integral formula for `paperReducedSecondVar` (`\label{eq:d2A=}`, lines 476–480). -/
theorem paperReducedSecondVar_eq_integral (L : ℝ × E × E × ℝ → ℝ) (x : ℝ → E) (S₀ : ℝ → ℝ)
    (y : ℝ → E) (tf : ℝ) :
    paperReducedSecondVar L x S₀ y tf =
      ∫ τ in (0 : ℝ)..tf,
        herglotzSecondaryLagrangian L (τ, x τ, derivWithin x (Icc 0 tf) τ, S₀ τ)
          (y τ) (derivWithin y (Icc 0 tf) τ) *
        Real.exp (-(∫ s in (0 : ℝ)..τ,
          herglotzDerivS L (s, x s, derivWithin x (Icc 0 tf) s, S₀ s))) := by
  rw [paperReducedSecondVar_apply, herglotzReducedSecondVar_eq_integral]

end ReducedSignEquivalence

/-! ### 2. Appendix A Integration-by-Parts Identities, Operator Form & 2D Counterexample -/

section AppendixA

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

private lemma hasDerivWithinAt_prim {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    [CompleteSpace F] {tf : ℝ} {f : ℝ → F} (hf : ContinuousOn f (Icc 0 tf)) {t : ℝ}
    (ht : t ∈ Icc 0 tf) : HasDerivWithinAt (fun x ↦ ∫ s in (0 : ℝ)..x, f s) (f t) (Icc 0 tf) t :=
  have : Fact (t ∈ Icc 0 tf) := ⟨ht⟩
  intervalIntegral.integral_hasDerivWithinAt_right
    ((hf.mono (Icc_subset_Icc_right ht.2)).intervalIntegrable_of_Icc ht.1)
    (hf.stronglyMeasurableAtFilter_nhdsWithin measurableSet_Icc t) (hf t ht)

private lemma contDiffOn_prim {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
    {tf : ℝ} (htf : 0 < tf) {f : ℝ → F} (hf : ContinuousOn f (Icc 0 tf)) :
    ContDiffOn ℝ 1 (fun x ↦ ∫ s in (0 : ℝ)..x, f s) (Icc 0 tf) :=
  (contDiffOn_one_iff_derivWithin (uniqueDiffOn_Icc htf)).2
    ⟨fun _ ht ↦ (hasDerivWithinAt_prim hf ht).differentiableWithinAt,
      hf.congr fun _ ht ↦ (hasDerivWithinAt_prim hf ht).derivWithin (uniqueDiffOn_Icc htf _ ht)⟩

omit [CompleteSpace E] in
private lemma integral_inner_derivWithin_eq_sub_zero {a b : ℝ} (hab : a < b) {F η : ℝ → E}
    (hF : ContDiffOn ℝ 1 F (Icc a b)) (hη : ContDiffOn ℝ 1 η (Icc a b)) :
    (∫ t in a..b, ⟪derivWithin F (Icc a b) t, η t⟫_ℝ) =
      ⟪F b, η b⟫_ℝ - ⟪F a, η a⟫_ℝ - ∫ t in a..b, ⟪F t, derivWithin η (Icc a b) t⟫_ℝ := by
  have hu := uniqueDiffOn_Icc hab
  have hi₁ : IntervalIntegrable (fun t ↦ ⟪derivWithin F (Icc a b) t, η t⟫_ℝ) volume a b :=
    ((hF.continuousOn_derivWithin hu le_rfl).inner hη.continuousOn).intervalIntegrable_of_Icc
      hab.le
  have hi₂ : IntervalIntegrable (fun t ↦ ⟪F t, derivWithin η (Icc a b) t⟫_ℝ) volume a b :=
    (hF.continuousOn.inner (hη.continuousOn_derivWithin hu le_rfl)).intervalIntegrable_of_Icc
      hab.le
  have hsum := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hab.le
    (hF.continuousOn.inner hη.continuousOn) (fun t ht ↦ by
      simpa only [add_comm] using (((hF.differentiableOn one_ne_zero t
        (Ioo_subset_Icc_self ht)).hasDerivWithinAt.inner ℝ ((hη.differentiableOn one_ne_zero t
        (Ioo_subset_Icc_self ht)).hasDerivWithinAt)).hasDerivAt (Icc_mem_nhds ht.1 ht.2)))
    (hi₁.add hi₂)
  rw [intervalIntegral.integral_add hi₁ hi₂] at hsum; linarith

omit [CompleteSpace E] in
private lemma contDiffOn_jet4_zero {tf : ℝ} (htf : 0 < tf) {x : ℝ → E} {S₀ : ℝ → ℝ}
    (hx : ContDiffOn ℝ 2 x (Icc 0 tf)) (hS₀ : ContDiffOn ℝ 1 S₀ (Icc 0 tf)) :
    ContDiffOn ℝ 1 (fun t ↦ (t, x t, derivWithin x (Icc 0 tf) t, S₀ t)) (Icc 0 tf) :=
  contDiffOn_id.prodMk ((hx.of_le one_le_two).prodMk
    ((hx.derivWithin (m := 1) (uniqueDiffOn_Icc htf) (by norm_num)).prodMk hS₀))

omit [CompleteSpace E] in
private lemma contDiffOn_B_zero {L : ℝ × E × E × ℝ → ℝ} (hL : ContDiff ℝ 3 L)
    {x : ℝ → E} {S₀ : ℝ → ℝ} {tf : ℝ} (htf : 0 < tf) (hx : ContDiffOn ℝ 2 x (Icc 0 tf))
    (hS₀ : ContDiffOn ℝ 1 S₀ (Icc 0 tf)) :
    ContDiffOn ℝ 1 (fun t ↦ herglotzDerivS L (t, x t, derivWithin x (Icc 0 tf) t, S₀ t))
      (Icc 0 tf) :=
  (contDiff_herglotzDerivS (m := 1) (hL.of_le (by norm_num))).comp_contDiffOn
    (contDiffOn_jet4_zero htf hx hS₀)

private lemma contDiffOn_clmOfBilin_apply {n : WithTop ℕ∞} {s : Set ℝ} {A : ℝ → E →L[ℝ] E →L[ℝ] ℝ}
    {v : ℝ → E} (hA : ContDiffOn ℝ n A s) (hv : ContDiffOn ℝ n v s) :
    ContDiffOn ℝ n (fun t ↦ continuousLinearMapOfBilin (A t) (v t)) s :=
  ((contDiff_continuousLinearMapOfBilin (n := n) (E := E)).comp_contDiffOn hA).clm_apply hv

omit [CompleteSpace E] in
private lemma contDiffOn_BP_zero {L : ℝ × E × E × ℝ → ℝ} (hL : ContDiff ℝ 3 L)
    {x : ℝ → E} {S₀ : ℝ → ℝ} {tf : ℝ} (htf : 0 < tf) (hx : ContDiffOn ℝ 2 x (Icc 0 tf))
    (hS₀ : ContDiffOn ℝ 1 S₀ (Icc 0 tf)) :
    ContDiffOn ℝ 1 (fun τ ↦ herglotzDerivS L (τ, x τ, derivWithin x (Icc 0 tf) τ, S₀ τ) •
      herglotzP L (τ, x τ, derivWithin x (Icc 0 tf) τ, S₀ τ)) (Icc 0 tf) :=
  (((ContinuousLinearMap.lsmul ℝ ℝ :
    ℝ →L[ℝ] (E →L[ℝ] ℝ) →L[ℝ] (E →L[ℝ] ℝ)).contDiff.comp_contDiffOn
      (contDiffOn_B_zero hL htf hx hS₀)).clm_comp
    ((contDiff_herglotzP (m := 1) hL).comp_contDiffOn
      (contDiffOn_jet4_zero htf hx hS₀))).congr fun _ _ ↦ by ext; rfl

private lemma hasDerivWithinAt_expNegPrim {B : ℝ → ℝ} {tf τ : ℝ}
    (hB : ContinuousOn B (Icc 0 tf)) (hτ : τ ∈ Icc 0 tf) :
    HasDerivWithinAt (fun u ↦ Real.exp (-(∫ s in (0 : ℝ)..u, B s)))
      (-(B τ) * Real.exp (-(∫ s in (0 : ℝ)..τ, B s))) (Icc 0 tf) τ := by
  have h0 := ((hasDerivWithinAt_prim hB hτ).neg).exp
  change HasDerivWithinAt (fun u ↦ Real.exp (-(∫ s in (0 : ℝ)..u, B s)))
    (Real.exp (-(∫ s in (0 : ℝ)..τ, B s)) * -B τ) (Icc 0 tf) τ at h0
  exact h0.congr_deriv (by ring)

/-- Appendix A `P`-term integration-by-parts identity (`\label{eq:P_beforeintegration}`, lines
768–774). -/
theorem appendixA_P_ibp {L : ℝ × E × E × ℝ → ℝ} (hL : ContDiff ℝ 3 L)
    {x y : ℝ → E} {S₀ : ℝ → ℝ} {tf : ℝ} (htf : 0 < tf)
    (hx : ContDiffOn ℝ 2 x (Icc 0 tf)) (hy : ContDiffOn ℝ 2 y (Icc 0 tf))
    (hya : y 0 = 0) (hytf : y tf = 0) (hS₀ : ContDiffOn ℝ 1 S₀ (Icc 0 tf)) :
    let z := fun τ ↦ (τ, x τ, derivWithin x (Icc 0 tf) τ, S₀ τ)
    let B := fun τ ↦ herglotzDerivS L (z τ)
    let η := paperGaugeEta L x S₀ tf y
    (∫ τ in (0 : ℝ)..tf,
      herglotzP L (z τ) (derivWithin y (Icc 0 tf) τ) (derivWithin y (Icc 0 tf) τ) *
        Real.exp (-(∫ s in (0 : ℝ)..τ, B s))) =
      ∫ τ in (0 : ℝ)..tf,
        ⟪η τ,
          (-(derivWithin (fun u ↦ continuousLinearMapOfBilin (herglotzP L (z u))
            (derivWithin y (Icc 0 tf) u)) (Icc 0 tf) τ) +
            B τ • continuousLinearMapOfBilin (herglotzP L (z τ))
              (derivWithin y (Icc 0 tf) τ))⟫_ℝ *
          Real.exp (-(1 / 2 : ℝ) * ∫ s in (0 : ℝ)..τ, B s) := by
  intro z B η
  have hu := uniqueDiffOn_Icc htf; have hB := contDiffOn_B_zero hL htf hx hS₀
  have hy1 := hy.of_le one_le_two; have hy' := hy.derivWithin (m := 1) hu (by norm_num)
  let F := fun u ↦ continuousLinearMapOfBilin (herglotzP L (z u)) (derivWithin y (Icc 0 tf) u)
  have hF : ContDiffOn ℝ 1 F (Icc 0 tf) := contDiffOn_clmOfBilin_apply
    ((contDiff_herglotzP (m := 1) hL).comp_contDiffOn (contDiffOn_jet4_zero htf hx hS₀)) hy'
  let Eneg : ℝ → ℝ := fun u ↦ Real.exp (-(∫ s in (0 : ℝ)..u, B s))
  have hEn : ContDiffOn ℝ 1 Eneg (Icc 0 tf) := (contDiffOn_prim htf hB.continuousOn).neg.exp
  have hibp : (∫ t in (0 : ℝ)..tf, ⟪derivWithin F (Icc 0 tf) t, Eneg t • y t⟫_ℝ) =
      -(∫ t in (0 : ℝ)..tf, ⟪F t, derivWithin (fun u ↦ Eneg u • y u) (Icc 0 tf) t⟫_ℝ) := by
    have h0 := integral_inner_derivWithin_eq_sub_zero (η := fun u ↦ Eneg u • y u) htf hF
      (hEn.smul hy1)
    simpa only [hya, hytf, smul_zero, inner_zero_right, sub_self, zero_sub] using h0
  have hi₁ : IntervalIntegrable (fun τ ↦ ⟪F τ, derivWithin (fun u ↦ Eneg u • y u) (Icc 0 tf) τ⟫_ℝ)
      volume 0 tf :=
    (hF.continuousOn.inner ((hEn.smul hy1).continuousOn_derivWithin hu
      le_rfl)).intervalIntegrable_of_Icc htf.le
  have hi₂ : IntervalIntegrable (fun τ ↦ B τ * ⟪F τ, y τ⟫_ℝ * Eneg τ) volume 0 tf :=
    ((hB.continuousOn.mul (hF.continuousOn.inner hy1.continuousOn)).mul
      hEn.continuousOn).intervalIntegrable_of_Icc htf.le
  have hi₃ : IntervalIntegrable (fun τ ↦ -⟪derivWithin F (Icc 0 tf) τ, Eneg τ • y τ⟫_ℝ)
      volume 0 tf :=
    ((hF.continuousOn_derivWithin hu le_rfl).inner
      (hEn.smul hy1).continuousOn).neg.intervalIntegrable_of_Icc htf.le
  have hlhs : (∫ τ in (0 : ℝ)..tf,
      herglotzP L (z τ) (derivWithin y (Icc 0 tf) τ) (derivWithin y (Icc 0 tf) τ) * Eneg τ) =
      (∫ τ in (0 : ℝ)..tf, ⟪F τ, derivWithin (fun u ↦ Eneg u • y u) (Icc 0 tf) τ⟫_ℝ) +
        (∫ τ in (0 : ℝ)..tf, B τ * ⟪F τ, y τ⟫_ℝ * Eneg τ) := by
    rw [← intervalIntegral.integral_add hi₁ hi₂]
    refine intervalIntegral.integral_congr fun τ hτ ↦ ?_
    have hτ' : τ ∈ Icc 0 tf := uIcc_of_le htf.le ▸ hτ
    have hd := ((hasDerivWithinAt_expNegPrim hB.continuousOn hτ').fun_smul
      (hy1.differentiableOn one_ne_zero τ hτ').hasDerivWithinAt).derivWithin (hu τ hτ')
    change derivWithin (fun u ↦ Eneg u • y u) (Icc 0 tf) τ = _ at hd
    rw [hd, inner_add_right, inner_smul_right, inner_smul_right,
      ← continuousLinearMapOfBilin_apply (herglotzP L (z τ)) (derivWithin y (Icc 0 tf) τ)]
    change ⟪F τ, derivWithin y (Icc 0 tf) τ⟫_ℝ * Eneg τ = _; ring
  have hrhs : (∫ τ in (0 : ℝ)..tf, ⟪η τ, (-(derivWithin F (Icc 0 tf) τ) + B τ • F τ)⟫_ℝ *
      Real.exp (-(1 / 2 : ℝ) * ∫ s in (0 : ℝ)..τ, B s)) =
      -(∫ τ in (0 : ℝ)..tf, ⟪derivWithin F (Icc 0 tf) τ, Eneg τ • y τ⟫_ℝ) +
        (∫ τ in (0 : ℝ)..tf, B τ * ⟪F τ, y τ⟫_ℝ * Eneg τ) := by
    rw [show (fun τ ↦ ⟪η τ, (-(derivWithin F (Icc 0 tf) τ) + B τ • F τ)⟫_ℝ *
          Real.exp (-(1 / 2 : ℝ) * ∫ s in (0 : ℝ)..τ, B s)) =
        fun τ ↦ -⟪derivWithin F (Icc 0 tf) τ, Eneg τ • y τ⟫_ℝ + B τ * ⟪F τ, y τ⟫_ℝ * Eneg τ by
      ext τ
      have hexp : Real.exp (-(1 / 2 : ℝ) * ∫ s in (0 : ℝ)..τ, B s) *
          Real.exp (-(1 / 2 : ℝ) * ∫ s in (0 : ℝ)..τ, B s) = Eneg τ := by
        rw [← Real.exp_add]; congr 1; ring
      dsimp only [η]
      rw [paperGaugeEta_apply, real_inner_smul_left, inner_add_right, inner_neg_right,
        real_inner_smul_right, real_inner_smul_right,
        real_inner_comm (derivWithin F (Icc 0 tf) τ) (y τ), real_inner_comm (F τ) (y τ)]
      linear_combination (-⟪derivWithin F (Icc 0 tf) τ, y τ⟫_ℝ + B τ * ⟪F τ, y τ⟫_ℝ) * hexp,
      intervalIntegral.integral_add hi₃ hi₂, intervalIntegral.integral_neg]
  rw [hlhs, hrhs]; linarith [hibp]

/-- Exact multi-dimensional Appendix A `Q`-term integration-by-parts identity retaining the
antisymmetric cross-derivative `Q (y τ) (y' τ) - Q (y' τ) (y τ)`. -/
theorem appendixA_Q_ibp_exact {L : ℝ × E × E × ℝ → ℝ} (hL : ContDiff ℝ 3 L)
    {x y : ℝ → E} {S₀ : ℝ → ℝ} {tf : ℝ} (htf : 0 < tf)
    (hx : ContDiffOn ℝ 2 x (Icc 0 tf)) (hy : ContDiffOn ℝ 1 y (Icc 0 tf))
    (hya : y 0 = 0) (hytf : y tf = 0) (hS₀ : ContDiffOn ℝ 1 S₀ (Icc 0 tf)) :
    let z := fun τ ↦ (τ, x τ, derivWithin x (Icc 0 tf) τ, S₀ τ)
    let B := fun τ ↦ herglotzDerivS L (z τ)
    (∫ τ in (0 : ℝ)..tf,
      2 * herglotzQ L (z τ) (y τ) (derivWithin y (Icc 0 tf) τ) *
        Real.exp (-(∫ s in (0 : ℝ)..τ, B s))) =
      ∫ τ in (0 : ℝ)..tf,
        ((herglotzQ L (z τ) (y τ) (derivWithin y (Icc 0 tf) τ) -
            herglotzQ L (z τ) (derivWithin y (Icc 0 tf) τ) (y τ)) +
          (-derivWithin (fun u ↦ herglotzQ L (z u)) (Icc 0 tf) τ (y τ) (y τ) +
            B τ * herglotzQ L (z τ) (y τ) (y τ))) *
          Real.exp (-(∫ s in (0 : ℝ)..τ, B s)) := by
  intro z B
  have hu := uniqueDiffOn_Icc htf; have hB := contDiffOn_B_zero hL htf hx hS₀
  have hQ : ContDiffOn ℝ 1 (fun u ↦ herglotzQ L (z u)) (Icc 0 tf) :=
    (contDiff_herglotzQ (m := 1) hL).comp_contDiffOn (contDiffOn_jet4_zero htf hx hS₀)
  let Eneg : ℝ → ℝ := fun u ↦ Real.exp (-(∫ s in (0 : ℝ)..u, B s))
  have hEn : ContDiffOn ℝ 1 Eneg (Icc 0 tf) := (contDiffOn_prim htf hB.continuousOn).neg.exp
  let g' : ℝ → ℝ := fun τ ↦ (derivWithin (fun u ↦ herglotzQ L (z u)) (Icc 0 tf) τ (y τ) (y τ) +
    herglotzQ L (z τ) (derivWithin y (Icc 0 tf) τ) (y τ) +
    herglotzQ L (z τ) (y τ) (derivWithin y (Icc 0 tf) τ) - B τ * herglotzQ L (z τ) (y τ) (y τ)) *
    Eneg τ
  have hy' := hy.continuousOn_derivWithin hu le_rfl
  have hg'_c : ContinuousOn g' (Icc 0 tf) :=
    (((((hQ.continuousOn_derivWithin hu le_rfl).clm_apply hy.continuousOn).clm_apply
      hy.continuousOn).add ((hQ.continuousOn.clm_apply hy').clm_apply hy.continuousOn)).add
      ((hQ.continuousOn.clm_apply hy.continuousOn).clm_apply hy')).sub
      (hB.continuousOn.mul
        ((hQ.continuousOn.clm_apply hy.continuousOn).clm_apply hy.continuousOn)) |>.mul
      hEn.continuousOn
  have hibp : (∫ τ in (0 : ℝ)..tf, g' τ) = 0 := by
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le htf.le
      (((hQ.continuousOn.clm_apply hy.continuousOn).clm_apply hy.continuousOn).mul
        hEn.continuousOn) (fun τ hτ ↦ by
          have hτ' := Ioo_subset_Icc_self hτ
          have hQyy : HasDerivWithinAt (fun u ↦ herglotzQ L (z u) (y u) (y u))
              (derivWithin (fun u ↦ herglotzQ L (z u)) (Icc 0 tf) τ (y τ) (y τ) +
                herglotzQ L (z τ) (derivWithin y (Icc 0 tf) τ) (y τ) +
                herglotzQ L (z τ) (y τ) (derivWithin y (Icc 0 tf) τ)) (Icc 0 tf) τ :=
            (((hQ.differentiableOn one_ne_zero τ hτ').hasDerivWithinAt.clm_apply
              (hy.differentiableOn one_ne_zero τ hτ').hasDerivWithinAt).clm_apply
              (hy.differentiableOn one_ne_zero τ hτ').hasDerivWithinAt).congr_deriv (by simp)
          exact ((hQyy.mul (hasDerivWithinAt_expNegPrim hB.continuousOn hτ')).hasDerivAt
            (Icc_mem_nhds hτ.1 hτ.2)).congr_deriv (by simp only [g', Eneg]; ring))
      (hg'_c.intervalIntegrable_of_Icc htf.le)]
    simp [hya, hytf]
  have hlhs_i : IntervalIntegrable (fun τ ↦
      2 * herglotzQ L (z τ) (y τ) (derivWithin y (Icc 0 tf) τ) * Eneg τ) volume 0 tf :=
    ((continuousOn_const.mul ((hQ.continuousOn.clm_apply hy.continuousOn).clm_apply hy')).mul
      hEn.continuousOn).intervalIntegrable_of_Icc htf.le
  have hsub := intervalIntegral.integral_sub hlhs_i (hg'_c.intervalIntegrable_of_Icc htf.le)
  rw [hibp, sub_zero] at hsub; rw [← hsub]
  exact intervalIntegral.integral_congr fun τ _ ↦ by simp only [g', Eneg]; ring

/-- Verbatim Appendix A `Q`-term identity (`\label{eq:Q_beforeintegration}`, lines 777–786) when
`Q` is symmetric along `[0, tf]`. -/
theorem appendixA_Q_ibp_symm {L : ℝ × E × E × ℝ → ℝ} (hL : ContDiff ℝ 3 L)
    {x y : ℝ → E} {S₀ : ℝ → ℝ} {tf : ℝ} (htf : 0 < tf)
    (hx : ContDiffOn ℝ 2 x (Icc 0 tf)) (hy : ContDiffOn ℝ 1 y (Icc 0 tf))
    (hya : y 0 = 0) (hytf : y tf = 0) (hS₀ : ContDiffOn ℝ 1 S₀ (Icc 0 tf))
    (hQ_symm : ∀ τ ∈ Icc 0 tf,
      (herglotzQ L (τ, x τ, derivWithin x (Icc 0 tf) τ, S₀ τ)).flip =
        herglotzQ L (τ, x τ, derivWithin x (Icc 0 tf) τ, S₀ τ)) :
    let z := fun τ ↦ (τ, x τ, derivWithin x (Icc 0 tf) τ, S₀ τ)
    let B := fun τ ↦ herglotzDerivS L (z τ)
    (∫ τ in (0 : ℝ)..tf,
      2 * herglotzQ L (z τ) (y τ) (derivWithin y (Icc 0 tf) τ) *
        Real.exp (-(∫ s in (0 : ℝ)..τ, B s))) =
      ∫ τ in (0 : ℝ)..tf,
        (-derivWithin (fun u ↦ herglotzQ L (z u)) (Icc 0 tf) τ (y τ) (y τ) +
          B τ * herglotzQ L (z τ) (y τ) (y τ)) *
          Real.exp (-(∫ s in (0 : ℝ)..τ, B s)) := by
  intro z B; rw [appendixA_Q_ibp_exact hL htf hx hy hya hytf hS₀]
  refine intervalIntegral.integral_congr fun τ hτ ↦ ?_
  have hflip := ContinuousLinearMap.ext_iff.1 (ContinuousLinearMap.ext_iff.1
    (hQ_symm τ (uIcc_of_le htf.le ▸ hτ)) (derivWithin y (Icc 0 tf) τ)) (y τ)
  rw [ContinuousLinearMap.flip_apply] at hflip; rw [hflip, sub_self, zero_add]

/-- Automatic symmetry of `Variational.herglotzQ` in dimension `1` (`E = ℝ`). -/
theorem herglotzQ_flip_eq_self_1D (L : ℝ × ℝ × ℝ × ℝ → ℝ) (z : ℝ × ℝ × ℝ × ℝ) :
    (herglotzQ L z).flip = herglotzQ L z := by ext; simp

/-- 2D smooth magnetic Lagrangian `L(t, q, v, S) = (1/2) ‖v‖² + q₀ v₁ - q₁ v₀` on
`EuclideanSpace ℝ (Fin 2)` whose mixed matrix `Q` is nonzero and skew-symmetric. -/
def magnetic2DLagrangian
    (z : ℝ × EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2) × ℝ) : ℝ :=
  (1 / 2 : ℝ) * ‖z.2.2.1‖ ^ 2 + z.2.1.ofLp 0 * z.2.2.1.ofLp 1 - z.2.1.ofLp 1 * z.2.2.1.ofLp 0

/-- Definitional unfolding of `magnetic2DLagrangian`. -/
theorem magnetic2DLagrangian_def :
    magnetic2DLagrangian = fun z ↦
      (1 / 2 : ℝ) * ‖z.2.2.1‖ ^ 2 +
        z.2.1.ofLp 0 * z.2.2.1.ofLp 1 - z.2.1.ofLp 1 * z.2.2.1.ofLp 0 := by rfl

@[simp, grind =]
theorem magnetic2DLagrangian_apply
    (z : ℝ × EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2) × ℝ) :
    magnetic2DLagrangian z =
      (1 / 2 : ℝ) * ‖z.2.2.1‖ ^ 2 +
        z.2.1.ofLp 0 * z.2.2.1.ofLp 1 - z.2.1.ofLp 1 * z.2.2.1.ofLp 0 := by rfl

/-- Closed-form 2D Dirichlet variation `y(t) = !₂[sin(π t), sin(2 π t)]` on `[0, 1]`. -/
def magnetic2DVariation (t : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 ![Real.sin (Real.pi * t), Real.sin (2 * Real.pi * t)]

/-- Definitional unfolding of `magnetic2DVariation`. -/
theorem magnetic2DVariation_def :
    magnetic2DVariation = fun t ↦
      WithLp.toLp 2 ![Real.sin (Real.pi * t), Real.sin (2 * Real.pi * t)] := by rfl

@[simp, grind =]
theorem magnetic2DVariation_apply (t : ℝ) :
    magnetic2DVariation t =
      WithLp.toLp 2 ![Real.sin (Real.pi * t), Real.sin (2 * Real.pi * t)] := by rfl

private lemma integral_cos_sq_freq_one_two :
    (∫ τ in (0 : ℝ)..1,
      ((Real.pi * Real.cos (Real.pi * τ)) ^ 2 +
        (2 * Real.pi * Real.cos (2 * Real.pi * τ)) ^ 2)) = (5 / 2 : ℝ) * Real.pi ^ 2 := by
  let F : ℝ → ℝ := fun τ ↦ (5 / 2 : ℝ) * Real.pi ^ 2 * τ +
    (Real.pi / 4) * Real.sin (2 * Real.pi * τ) + (Real.pi / 2) * Real.sin (4 * Real.pi * τ)
  have hd : ∀ τ, HasDerivAt F ((Real.pi * Real.cos (Real.pi * τ)) ^ 2 +
      (2 * Real.pi * Real.cos (2 * Real.pi * τ)) ^ 2) τ := fun τ ↦ by
    refine ((((hasDerivAt_id' τ).const_mul ((5 / 2 : ℝ) * Real.pi ^ 2)).add
      ((((hasDerivAt_id' τ).const_mul (2 * Real.pi)).sin).const_mul (Real.pi / 4))).add
      ((((hasDerivAt_id' τ).const_mul (4 * Real.pi)).sin).const_mul (Real.pi / 2))).congr_deriv ?_
    have hc2 := Real.cos_two_mul (Real.pi * τ); have hc4 := Real.cos_two_mul (2 * Real.pi * τ)
    rw [show 2 * (Real.pi * τ) = 2 * Real.pi * τ by ring] at hc2
    rw [show 2 * (2 * Real.pi * τ) = 4 * Real.pi * τ by ring] at hc4; rw [hc4, hc2]; ring
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun τ _ ↦ hd τ)
    (Continuous.intervalIntegrable (by fun_prop) 0 1)]
  simp [F, show Real.sin (4 * Real.pi) = 0 by simpa using Real.sin_nat_mul_pi 4]

private lemma magnetic2D_integral_cross :
    (∫ τ in (0 : ℝ)..1,
      (Real.sin (Real.pi * τ) * (2 * Real.pi * Real.cos (2 * Real.pi * τ)) -
        Real.sin (2 * Real.pi * τ) * (Real.pi * Real.cos (Real.pi * τ)))) = -(8 / 3 : ℝ) := by
  let G : ℝ → ℝ := fun τ ↦ -(1 / 3 : ℝ) * Real.cos (3 * Real.pi * τ) + Real.cos (Real.pi * τ) +
    (2 / 3 : ℝ) * Real.cos (Real.pi * τ) ^ 3
  have hd : ∀ τ, HasDerivAt G
      (Real.sin (Real.pi * τ) * (2 * Real.pi * Real.cos (2 * Real.pi * τ)) -
        Real.sin (2 * Real.pi * τ) * (Real.pi * Real.cos (Real.pi * τ))) τ := fun τ ↦ by
    have hd3 := ((((hasDerivAt_id' τ).const_mul Real.pi).cos).pow 3).const_mul (2 / 3 : ℝ)
    refine (((((hasDerivAt_id' τ).const_mul (3 * Real.pi)).cos).const_mul (-(1 / 3 : ℝ))).add
      ((hasDerivAt_id' τ).const_mul Real.pi).cos |>.add hd3).congr_deriv ?_
    have hs3 : Real.sin (3 * Real.pi * τ) = Real.sin (Real.pi * τ) * Real.cos (2 * Real.pi * τ) +
        Real.cos (Real.pi * τ) * Real.sin (2 * Real.pi * τ) := by
      rw [show 3 * Real.pi * τ = Real.pi * τ + 2 * Real.pi * τ by ring]; exact Real.sin_add _ _
    have hs2 : Real.sin (2 * Real.pi * τ) =
        2 * Real.sin (Real.pi * τ) * Real.cos (Real.pi * τ) := by
      simpa [mul_assoc] using Real.sin_two_mul (Real.pi * τ)
    have hc2 : Real.cos (2 * Real.pi * τ) = 2 * Real.cos (Real.pi * τ) ^ 2 - 1 := by
      simpa [mul_assoc] using Real.cos_two_mul (Real.pi * τ)
    rw [hs3, hs2, hc2]; norm_num; ring
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun τ _ ↦ hd τ)
    (Continuous.intervalIntegrable (by fun_prop) 0 1)]
  have hc3 : Real.cos (3 * Real.pi) = -1 := by
    rw [show 3 * Real.pi = Real.pi + 2 * Real.pi by ring, Real.cos_add_two_pi, Real.cos_pi]
  simp only [G, mul_one, mul_zero, hc3, Real.cos_pi, Real.cos_zero]; norm_num

/-- **Genuine 2D Appendix A counterexample** refuting the un-repaired intermediate identities
`\label{eq:Q_beforeintegration}` (line 784) and `\label{eq:d2A=ver3}` (line 802) when `Q` is
not symmetric. -/
theorem appendixA_magnetic2D_Q_counterexample :
    let L := magnetic2DLagrangian
    let x₀ : ℝ → EuclideanSpace ℝ (Fin 2) := 0
    let S₀ : ℝ → ℝ := 0
    let y := magnetic2DVariation
    let z := fun τ ↦ (τ, x₀ τ, derivWithin x₀ (Icc 0 1) τ, S₀ τ)
    let B := fun τ ↦ herglotzDerivS L (z τ)
    ContDiff ℝ ∞ L ∧
    (∀ z₀ w, herglotzP L z₀ w w = ‖w‖ ^ 2) ∧
    IsPaperHerglotzAction L x₀ 1 0 S₀ ∧
    ContDiffOn ℝ 1 (fun t ↦ herglotzGradV L (z t)) (Icc 0 1) ∧
    (∀ t ∈ Icc (0 : ℝ) 1,
      derivWithin (fun τ ↦ herglotzGradV L (z τ)) (Icc 0 1) t =
        herglotzGradQ L (z t) + B t • herglotzGradV L (z t)) ∧
    (∀ t, B t = 0) ∧
    y 0 = 0 ∧ y 1 = 0 ∧
    (∫ τ in (0 : ℝ)..1,
      2 * herglotzQ L (z τ) (y τ) (derivWithin y (Icc 0 1) τ) *
        Real.exp (-(∫ s in (0 : ℝ)..τ, B s))) = -(16 / 3 : ℝ) ∧
    (∫ τ in (0 : ℝ)..1,
      (-derivWithin (fun u ↦ herglotzQ L (z u)) (Icc 0 1) τ (y τ) (y τ) +
        B τ * herglotzQ L (z τ) (y τ) (y τ)) *
        Real.exp (-(∫ s in (0 : ℝ)..τ, B s))) = 0 ∧
    paperReducedSecondVar L x₀ S₀ y 1 = (5 / 2 : ℝ) * Real.pi ^ 2 - 16 / 3 ∧
    (∫ τ in (0 : ℝ)..1,
      ⟪paperGaugeEta L x₀ S₀ 1 y τ,
        (-(derivWithin (fun u ↦ continuousLinearMapOfBilin (herglotzP L (z u))
            (derivWithin y (Icc 0 1) u)) (Icc 0 1) τ) +
          B τ • continuousLinearMapOfBilin (herglotzP L (z τ))
            (derivWithin y (Icc 0 1) τ) +
          continuousLinearMapOfBilin (herglotzR0 L (z τ)) (y τ) +
          B τ • continuousLinearMapOfBilin ((herglotzQ L (z τ)).flip) (y τ) -
          continuousLinearMapOfBilin
            (derivWithin (fun u ↦ (herglotzQ L (z u)).flip) (Icc 0 1) τ) (y τ))⟫_ℝ *
        Real.exp (-(1 / 2 : ℝ) * ∫ s in (0 : ℝ)..τ, B s)) =
      (5 / 2 : ℝ) * Real.pi ^ 2 := by
  intro L x₀ S₀ y z B
  let p₀ : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ := EuclideanSpace.proj 0
  let p₁ : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ := EuclideanSpace.proj 1
  have hL_cd : ContDiff ℝ ∞ L := by
    change ContDiff ℝ ∞ fun w : ℝ × EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2) × ℝ ↦
      (1 / 2 : ℝ) * ‖w.2.2.1‖ ^ 2 + p₀ w.2.1 * p₁ w.2.2.1 - p₁ w.2.1 * p₀ w.2.2.1
    exact ((contDiff_const.mul ((contDiff_norm_sq ℝ).comp contDiff_snd.snd.fst)).add
      ((p₀.contDiff.comp contDiff_snd.fst).mul (p₁.contDiff.comp contDiff_snd.snd.fst))).sub
      ((p₁.contDiff.comp contDiff_snd.fst).mul (p₀.contDiff.comp contDiff_snd.snd.fst))
  have hB0 : ∀ w, herglotzDerivS L w = 0 := fun w ↦ by rw [herglotzDerivS_def]; simp [L]
  have hBt : ∀ t, B t = 0 := fun t ↦ hB0 (z t)
  have hPc : ∀ z₀, herglotzP L z₀ = innerSL ℝ := fun z₀ ↦ by
    let B₁ : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ :=
      (1 / 2 : ℝ) • (innerSL ℝ : EuclideanSpace ℝ (Fin 2) →L[ℝ]
        StrongDual ℝ (EuclideanSpace ℝ (Fin 2)))
    let L₀ := z₀.2.1.ofLp 0 • p₁ - z₀.2.1.ofLp 1 • p₀
    have hs : (fun v' ↦ L (z₀.1, z₀.2.1, v', z₀.2.2.2)) = fun v' ↦ B₁ v' v' + L₀ v' := by
      ext v'; simp only [B₁, smul_apply, smul_eq_mul, innerSL_apply_apply ℝ,
        real_inner_self_eq_norm_sq, L, L₀, p₀, p₁, magnetic2DLagrangian_apply, sub_apply,
        EuclideanSpace.proj, PiLp.proj_apply]; ring
    have hf1 : fderiv ℝ (fun v' ↦ L (z₀.1, z₀.2.1, v', z₀.2.2.2)) = fun v' ↦
        (innerSL ℝ : EuclideanSpace ℝ (Fin 2) →L[ℝ] StrongDual ℝ (EuclideanSpace ℝ (Fin 2))) v' +
          L₀ := by
      ext v' u; rw [hs]; change fderiv ℝ (fun z ↦ B₁ z z + L₀ z) v' u = _
      rw [((B₁.hasFDerivAt_apply_self v').fun_add L₀.hasFDerivAt).fderiv]
      simp only [B₁, add_apply, smul_apply,
        ContinuousLinearMap.flip_apply, smul_eq_mul, innerSL_apply_apply ℝ]
      rw [real_inner_comm u v']; ring
    rw [herglotzP_def, hf1]
    exact (((innerSL ℝ : EuclideanSpace ℝ (Fin 2) →L[ℝ]
      StrongDual ℝ (EuclideanSpace ℝ (Fin 2))).hasFDerivAt).add_const L₀).fderiv
  have hPe : ∀ z₀ w, herglotzP L z₀ w w = ‖w‖ ^ 2 := fun z₀ w ↦ by
    rw [hPc, innerSL_apply_apply, real_inner_self_eq_norm_sq]
  have hx₀' : ∀ t, derivWithin x₀ (Icc 0 1) t = 0 := fun t ↦ by simp [x₀]
  have hsol : IsPaperHerglotzAction L x₀ 1 0 S₀ := by
    rw [isPaperHerglotzAction_iff, isHerglotzActionSolOn_iff]
    refine ⟨rfl, continuousOn_const, fun t _ ↦ ?_⟩
    rw [show L (t, x₀ t, derivWithin x₀ (Icc 0 1) t, S₀ t) = 0 by simp [x₀, S₀, hx₀', L] ]
    exact (hasDerivWithinAt_const t (Icc (0 : ℝ) 1) (0 : ℝ)).congr (fun _ _ ↦ rfl) rfl
  have hGq : ∀ t, herglotzGradQ L (z t) = 0 := fun t ↦ by
    rw [herglotzGradQ_def, show (fun q ↦ L ((z t).1, q, (z t).2.2.1, (z t).2.2.2)) =
      Function.const _ 0 from funext fun q ↦ by simp [z, x₀, hx₀', L], gradient_const]
  have hGv : ∀ t, herglotzGradV L (z t) = 0 := fun t ↦ by
    have hf : (fun v ↦ L ((z t).1, (z t).2.1, v, (z t).2.2.2)) = fun v ↦ (1 / 2 : ℝ) * ‖v‖ ^ 2 :=
      by ext v; simp [z, x₀, L]
    have hg : HasFDerivAt (fun v : EuclideanSpace ℝ (Fin 2) ↦ (1 / 2 : ℝ) * ‖v‖ ^ 2)
        (toDual ℝ (EuclideanSpace ℝ (Fin 2)) 0) 0 :=
      ((hasStrictFDerivAt_norm_sq (0 : EuclideanSpace ℝ (Fin 2))).hasFDerivAt.const_mul
        (1 / 2 : ℝ)).congr_fderiv (ContinuousLinearMap.ext fun u ↦ by simp)
    rw [herglotzGradV_def, hf, show (z t).2.2.1 = 0 from hx₀' t]
    exact (hasGradientAt_iff_hasFDerivAt.2 hg).gradient
  let e₀ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 1
  let e₁ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 1 1
  have hy_eq : y = fun t ↦ Real.sin (Real.pi * t) • e₀ + Real.sin (2 * Real.pi * t) • e₁ := by
    ext t i; fin_cases i <;> simp [y, e₀, e₁, EuclideanSpace.single]
  have hy0 : y 0 = 0 := by ext i; fin_cases i <;> simp [y]
  have hy1 : y 1 = 0 := by ext i; fin_cases i <;> simp [y]
  have hy' : ∀ τ ∈ Icc (0 : ℝ) 1, derivWithin y (Icc 0 1) τ =
      (Real.pi * Real.cos (Real.pi * τ)) • e₀ +
        (2 * Real.pi * Real.cos (2 * Real.pi * τ)) • e₁ := fun τ hτ ↦
    (((((hasDerivAt_id' τ).const_mul Real.pi).sin.smul_const e₀).fun_add
      (((hasDerivAt_id' τ).const_mul (2 * Real.pi)).sin.smul_const e₁)).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun s ↦ congrFun hy_eq s) |>.congr_deriv
      (by simp [mul_comm])).hasDerivWithinAt.derivWithin (uniqueDiffOn_Icc zero_lt_one τ hτ)
  have hy'' : ∀ τ ∈ Icc (0 : ℝ) 1, derivWithin (derivWithin y (Icc 0 1)) (Icc 0 1) τ =
      -(Real.pi ^ 2 * Real.sin (Real.pi * τ)) • e₀ -
        (4 * Real.pi ^ 2 * Real.sin (2 * Real.pi * τ)) • e₁ := fun τ hτ ↦
    ((((((hasDerivAt_id' τ).const_mul Real.pi).cos).const_mul Real.pi).smul_const e₀).fun_add
      (((((hasDerivAt_id' τ).const_mul (2 * Real.pi)).cos).const_mul
        (2 * Real.pi)).smul_const e₁) |>.hasDerivWithinAt.congr (fun s hs ↦ hy' s hs)
      (hy' τ hτ)).congr_deriv (by simp only [sub_eq_add_neg, neg_smul]; module) |>.derivWithin
      (uniqueDiffOn_Icc zero_lt_one τ hτ)
  let Q₀ : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ :=
    (ContinuousLinearMap.mul ℝ ℝ).bilinearComp p₀ p₁ -
      (ContinuousLinearMap.mul ℝ ℝ).bilinearComp p₁ p₀
  have hQc : ∀ z₀, herglotzQ L z₀ = Q₀ := fun z₀ ↦ by
    ext u w
    let B₂ : (EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2)) →L[ℝ]
        (EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2)) →L[ℝ] ℝ :=
      ((1 / 2 : ℝ) • (innerSL ℝ : EuclideanSpace ℝ (Fin 2) →L[ℝ]
        StrongDual ℝ (EuclideanSpace ℝ (Fin 2)))).bilinearComp (.snd ℝ _ _) (.snd ℝ _ _) +
      ((ContinuousLinearMap.mul ℝ ℝ).bilinearComp (p₀.comp (.fst ℝ _ _)) (p₁.comp (.snd ℝ _ _)) -
       (ContinuousLinearMap.mul ℝ ℝ).bilinearComp (p₁.comp (.fst ℝ _ _)) (p₀.comp (.snd ℝ _ _)))
    have hs : (fun p : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2) ↦
        L (z₀.1, p.1, p.2, z₀.2.2.2)) = fun p ↦ B₂ p p := by ext p; simp [L, B₂, p₀, p₁]; ring
    rw [herglotzQ_def, hs, ContinuousLinearMap.fderiv_fderiv_apply_self,
      show (fun v' ↦ herglotzDerivS L (z₀.1, z₀.2.1, v', z₀.2.2.2)) = Function.const _ 0 from
        funext fun _ ↦ hB0 _, fderiv_const]
    simp [B₂, Q₀, p₀, p₁]
  have hR0 : ∀ z₀, herglotzR0 L z₀ = 0 := fun z₀ ↦ by
    ext u w
    let Lq := z₀.2.2.1.ofLp 1 • p₀ - z₀.2.2.1.ofLp 0 • p₁
    have hLq : (fun q' ↦ L (z₀.1, q', z₀.2.2.1, z₀.2.2.2)) =
        fun q' ↦ (1 / 2 : ℝ) * ‖z₀.2.2.1‖ ^ 2 + Lq q' := by ext q'; simp [L, Lq, p₀, p₁]; ring
    have hf1 : fderiv ℝ (fun q' ↦ L (z₀.1, q', z₀.2.2.1, z₀.2.2.2)) = fun _ ↦ Lq := by
      ext q' a; have hd := (hasFDerivAt_const ((1 / 2 : ℝ) * ‖z₀.2.2.1‖ ^ 2) q').add Lq.hasFDerivAt
      change HasFDerivAt (fun q' ↦ (1 / 2 : ℝ) * ‖z₀.2.2.1‖ ^ 2 + Lq q') (0 + Lq) q' at hd
      rw [hLq, hd.fderiv]; simp
    rw [herglotzR0_def, hf1, show (fun q' ↦ herglotzDerivS L (z₀.1, q', z₀.2.2.1, z₀.2.2.2)) = 0
      from funext fun _ ↦ hB0 _, show (fun s' ↦ herglotzDerivS L
        (z₀.1, z₀.2.1, z₀.2.2.1, s')) = 0 from funext fun _ ↦ hB0 _]; simp
  have hQe : ∀ τ ∈ Icc (0 : ℝ) 1, herglotzQ L (z τ) (y τ) (derivWithin y (Icc 0 1) τ) =
      Real.sin (Real.pi * τ) * (2 * Real.pi * Real.cos (2 * Real.pi * τ)) -
        Real.sin (2 * Real.pi * τ) * (Real.pi * Real.cos (Real.pi * τ)) := fun τ hτ ↦ by
    rw [hQc, hy' τ hτ]; simp [Q₀, p₀, p₁, y, e₀, e₁]
  refine ⟨hL_cd, hPe, hsol, (show (fun t ↦ herglotzGradV L (z t)) = 0 from funext hGv) ▸
      contDiffOn_const, fun t _ ↦ by
        rw [show (fun τ ↦ herglotzGradV L (z τ)) = 0 from funext hGv, derivWithin_zero, hGq, hGv]
        simp, hBt, hy0, hy1, ?_, ?_, ?_, ?_⟩
  · rw [show (∫ τ in (0 : ℝ)..1, 2 * herglotzQ L (z τ) (y τ) (derivWithin y (Icc 0 1) τ) *
        Real.exp (-(∫ s in (0 : ℝ)..τ, B s))) = 2 * ∫ τ in (0 : ℝ)..1,
        (Real.sin (Real.pi * τ) * (2 * Real.pi * Real.cos (2 * Real.pi * τ)) -
          Real.sin (2 * Real.pi * τ) * (Real.pi * Real.cos (Real.pi * τ))) by
      rw [← intervalIntegral.integral_const_mul]
      exact intervalIntegral.integral_congr fun τ hτ ↦ by
        simp only [hBt, intervalIntegral.integral_zero, neg_zero, Real.exp_zero, mul_one]
        rw [hQe τ (uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1) ▸ hτ)], magnetic2D_integral_cross]; ring
  · have hQfun : (fun u ↦ herglotzQ L (z u)) = Function.const ℝ Q₀ := funext fun _ ↦ hQc _
    simp [hQfun, hBt]
  · rw [paperReducedSecondVar_eq_integral, show (∫ τ in (0 : ℝ)..1,
        herglotzSecondaryLagrangian L (z τ) (y τ) (derivWithin y (Icc 0 1) τ) *
          Real.exp (-(∫ s in (0 : ℝ)..τ, B s))) =
        ∫ τ in (0 : ℝ)..1, (((Real.pi * Real.cos (Real.pi * τ)) ^ 2 +
            (2 * Real.pi * Real.cos (2 * Real.pi * τ)) ^ 2) +
          2 * (Real.sin (Real.pi * τ) * (2 * Real.pi * Real.cos (2 * Real.pi * τ)) -
            Real.sin (2 * Real.pi * τ) * (Real.pi * Real.cos (Real.pi * τ)))) by
      refine intervalIntegral.integral_congr fun τ hτ ↦ ?_
      have hτ' : τ ∈ Icc (0 : ℝ) 1 := uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1) ▸ hτ
      have hnorm : ‖derivWithin y (Icc 0 1) τ‖ ^ 2 = (Real.pi * Real.cos (Real.pi * τ)) ^ 2 +
          (2 * Real.pi * Real.cos (2 * Real.pi * τ)) ^ 2 := by
        rw [hy' τ hτ', EuclideanSpace.norm_sq_eq]; simp [Fin.sum_univ_two, e₀, e₁, sq_abs]
      simp only [hBt, intervalIntegral.integral_zero, neg_zero, Real.exp_zero, mul_one,
        herglotzSecondaryLagrangian_def, hPe, hR0, zero_apply, add_zero]
      rw [hnorm, hQe τ hτ'],
      intervalIntegral.integral_add (Continuous.intervalIntegrable (by fun_prop) 0 1)
        (Continuous.intervalIntegrable (by fun_prop) 0 1), integral_cos_sq_freq_one_two,
      intervalIntegral.integral_const_mul, magnetic2D_integral_cross]; ring
  · have hPd : (fun u ↦ continuousLinearMapOfBilin (herglotzP L (z u))
        (derivWithin y (Icc 0 1) u)) = derivWithin y (Icc 0 1) := funext fun u ↦ by
      rw [hPc, continuousLinearMapOfBilin_innerSL]; exact one_apply_eq_self _
    have hQf : (fun u ↦ (herglotzQ L (z u)).flip) = Function.const ℝ Q₀.flip :=
      funext fun u ↦ by rw [hQc]; rfl
    rw [show (∫ τ in (0 : ℝ)..1,
        ⟪paperGaugeEta L x₀ S₀ 1 y τ,
          (-(derivWithin (fun u ↦ continuousLinearMapOfBilin (herglotzP L (z u))
              (derivWithin y (Icc 0 1) u)) (Icc 0 1) τ) +
            B τ • continuousLinearMapOfBilin (herglotzP L (z τ)) (derivWithin y (Icc 0 1) τ) +
            continuousLinearMapOfBilin (herglotzR0 L (z τ)) (y τ) +
            B τ • continuousLinearMapOfBilin ((herglotzQ L (z τ)).flip) (y τ) -
            continuousLinearMapOfBilin
              (derivWithin (fun u ↦ (herglotzQ L (z u)).flip) (Icc 0 1) τ) (y τ))⟫_ℝ *
          Real.exp (-(1 / 2 : ℝ) * ∫ s in (0 : ℝ)..τ, B s)) =
        ∫ τ in (0 : ℝ)..1, ((Real.pi ^ 2 + 4 * Real.pi ^ 2) -
          ((Real.pi * Real.cos (Real.pi * τ)) ^ 2 +
            (2 * Real.pi * Real.cos (2 * Real.pi * τ)) ^ 2)) by
      refine intervalIntegral.integral_congr fun τ hτ ↦ ?_
      have hτ' : τ ∈ Icc (0 : ℝ) 1 := uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1) ▸ hτ
      have hη : paperGaugeEta L x₀ S₀ 1 y τ = y τ := by simp [paperGaugeEta_apply, hB0]
      rw [hη, hBt, hPd, hR0, hQf, derivWithin_const, hy'' τ hτ']
      simp only [hBt, intervalIntegral.integral_zero, mul_zero, Real.exp_zero,
        mul_one, zero_smul, continuousLinearMapOfBilin_zero, zero_apply, add_zero]
      rw [hy_eq, EuclideanSpace.inner_eq_star_dotProduct]; simp [e₀, e₁]
      linear_combination Real.pi ^ 2 * Real.sin_sq_add_cos_sq (Real.pi * τ) +
        4 * Real.pi ^ 2 * Real.sin_sq_add_cos_sq (2 * Real.pi * τ),
      intervalIntegral.integral_sub intervalIntegrable_const
        (Continuous.intervalIntegrable (by fun_prop) 0 1),
      intervalIntegral.integral_const, integral_cos_sq_freq_one_two]; norm_num; ring

/-- Gauge-transformed Jacobi operator formula (`\label{eq:d2A=Lambda}`, line 495 & line 810):
`paperGaugeEta` is `C²` on `[0, tf]` and `paperReducedSecondVar` equals
`∫ ⟪paperGaugeEta, herglotzJacobiOp (paperGaugeEta)⟫_ℝ`. -/
theorem paperReducedSecondVar_eq_integral_inner_jacobiOp {L : ℝ × E × E × ℝ → ℝ}
    (hL : ContDiff ℝ 3 L) {x y : ℝ → E} {S₀ : ℝ → ℝ} {tf : ℝ} (htf : 0 < tf)
    (hx : ContDiffOn ℝ 2 x (Icc 0 tf)) (hy : ContDiffOn ℝ 2 y (Icc 0 tf))
    (hya : y 0 = 0) (hytf : y tf = 0) (hS₀ : ContDiffOn ℝ 1 S₀ (Icc 0 tf)) :
    ContDiffOn ℝ 2 (paperGaugeEta L x S₀ tf y) (Icc 0 tf) ∧
      paperReducedSecondVar L x S₀ y tf =
        ∫ t in (0 : ℝ)..tf,
          ⟪paperGaugeEta L x S₀ tf y t,
            herglotzJacobiOp L x S₀ 0 tf (paperGaugeEta L x S₀ tf y) t⟫_ℝ := by
  simpa only [paperGaugeEta_def, paperReducedSecondVar_apply] using
    herglotzReducedSecondVar_eq_integral_inner_jacobiOp hL htf hx hy hya hytf hS₀

private lemma contDiffOn_herglotzJacobiOp_aux {L : ℝ × E × E × ℝ → ℝ} (hL : ContDiff ℝ 3 L)
    {x η : ℝ → E} {S₀ : ℝ → ℝ} {tf : ℝ} (htf : 0 < tf)
    (hx : ContDiffOn ℝ 2 x (Icc 0 tf)) (hη : ContDiffOn ℝ 2 η (Icc 0 tf))
    (hS₀ : ContDiffOn ℝ 1 S₀ (Icc 0 tf)) :
    ContDiffOn ℝ 1 (fun τ ↦ continuousLinearMapOfBilin
      (herglotzP L (τ, x τ, derivWithin x (Icc 0 tf) τ, S₀ τ))
      (derivWithin η (Icc 0 tf) τ)) (Icc 0 tf) ∧
    ContDiffOn ℝ 1 (fun τ ↦ continuousLinearMapOfBilin
      (herglotzQ L (τ, x τ, derivWithin x (Icc 0 tf) τ, S₀ τ)) (η τ)) (Icc 0 tf) ∧
    ContinuousOn (fun t ↦ continuousLinearMapOfBilin
      ((herglotzQ L (t, x t, derivWithin x (Icc 0 tf) t, S₀ t)).flip)
      (derivWithin η (Icc 0 tf) t)) (Icc 0 tf) ∧
    ContinuousOn (fun t ↦ continuousLinearMapOfBilin (herglotzR L x S₀ 0 tf t) (η t))
      (Icc 0 tf) := by
  have hu := uniqueDiffOn_Icc htf; have hz := contDiffOn_jet4_zero htf hx hS₀
  have hB := contDiffOn_B_zero hL htf hx hS₀
  have hP := (contDiff_herglotzP (m := 1) hL).comp_contDiffOn hz
  have hQ := (contDiff_herglotzQ (m := 1) hL).comp_contDiffOn hz
  have hR0 := (contDiff_herglotzR0 (m := 1) hL).comp_contDiffOn hz
  have hη1 := hη.of_le one_le_two; have hη' := hη.derivWithin (m := 1) hu (by norm_num)
  let flipCLM : (E →L[ℝ] E →L[ℝ] ℝ) →L[ℝ] (E →L[ℝ] E →L[ℝ] ℝ) :=
    (ContinuousLinearMap.flipₗᵢ ℝ E E ℝ).toContinuousLinearEquiv.toContinuousLinearMap
  have hR_cont : ContinuousOn (fun t ↦ herglotzR L x S₀ 0 tf t) (Icc 0 tf) := by
    have hR' : ContinuousOn (fun t ↦
        herglotzR0 L (t, x t, derivWithin x (Icc 0 tf) t, S₀ t) +
          (1 / 2 * herglotzDerivS L (t, x t, derivWithin x (Icc 0 tf) t, S₀ t)) •
            (herglotzQ L (t, x t, derivWithin x (Icc 0 tf) t, S₀ t) +
              (herglotzQ L (t, x t, derivWithin x (Icc 0 tf) t, S₀ t)).flip) +
          (1 / 4 * herglotzDerivS L (t, x t, derivWithin x (Icc 0 tf) t, S₀ t) ^ 2) •
            herglotzP L (t, x t, derivWithin x (Icc 0 tf) t, S₀ t) -
          (1 / 2 : ℝ) • derivWithin (fun τ ↦
            herglotzDerivS L (τ, x τ, derivWithin x (Icc 0 tf) τ, S₀ τ) •
              herglotzP L (τ, x τ, derivWithin x (Icc 0 tf) τ, S₀ τ)) (Icc 0 tf) t)
        (Icc 0 tf) :=
      (((hR0.continuousOn.add ((continuousOn_const.mul hB.continuousOn).smul
        (hQ.continuousOn.add (flipCLM.continuous.comp_continuousOn hQ.continuousOn)))).add
        ((continuousOn_const.mul (hB.continuousOn.pow 2)).smul hP.continuousOn)).sub
        (((contDiffOn_BP_zero hL htf hx hS₀).continuousOn_derivWithin hu le_rfl).const_smul
          (1 / 2 : ℝ)))
    exact hR'.congr fun t _ ↦ herglotzR_def L x S₀ 0 tf t
  exact ⟨contDiffOn_clmOfBilin_apply hP hη', contDiffOn_clmOfBilin_apply hQ hη1,
    (continuous_continuousLinearMapOfBilin.comp_continuousOn
      (flipCLM.continuous.comp_continuousOn hQ.continuousOn)).clm_apply hη'.continuousOn,
    (continuous_continuousLinearMapOfBilin.comp_continuousOn hR_cont).clm_apply hη1.continuousOn⟩

private lemma continuousOn_herglotzJacobiOp {L : ℝ × E × E × ℝ → ℝ} (hL : ContDiff ℝ 3 L)
    {x η : ℝ → E} {S₀ : ℝ → ℝ} {tf : ℝ} (htf : 0 < tf)
    (hx : ContDiffOn ℝ 2 x (Icc 0 tf)) (hη : ContDiffOn ℝ 2 η (Icc 0 tf))
    (hS₀ : ContDiffOn ℝ 1 S₀ (Icc 0 tf)) :
    ContinuousOn (herglotzJacobiOp L x S₀ 0 tf η) (Icc 0 tf) := by
  obtain ⟨hP_op, hQ_op, hQf_op, hR_op⟩ := contDiffOn_herglotzJacobiOp_aux hL htf hx hη hS₀
  exact ((((hP_op.continuousOn_derivWithin (uniqueDiffOn_Icc htf) le_rfl).neg.sub
    (hQ_op.continuousOn_derivWithin (uniqueDiffOn_Icc htf) le_rfl)).add hQf_op).add
      hR_op).congr fun t _ ↦ herglotzJacobiOp_def L x S₀ 0 tf η t

private lemma herglotzR_symm_aux {L : ℝ × E × E × ℝ → ℝ} (hL : ContDiff ℝ 3 L)
    {x : ℝ → E} {S₀ : ℝ → ℝ} {tf : ℝ} (htf : 0 < tf) (hx : ContDiffOn ℝ 2 x (Icc 0 tf))
    (hS₀ : ContDiffOn ℝ 1 S₀ (Icc 0 tf)) {t : ℝ} (ht : t ∈ Icc 0 tf) (u w : E) :
    herglotzR L x S₀ 0 tf t u w = herglotzR L x S₀ 0 tf t w u := by
  let z := fun τ ↦ (τ, x τ, derivWithin x (Icc 0 tf) τ, S₀ τ)
  have hL2 : ContDiff ℝ 2 L := hL.of_le (by norm_num)
  have hR0_s : herglotzR0 L (z t) u w = herglotzR0 L (z t) w u := by
    have hLq : ContDiff ℝ 2 (fun q' : E ↦ L ((z t).1, q', (z t).2.2.1, (z t).2.2.2)) :=
      hL2.comp (contDiff_const.prodMk (contDiff_id.prodMk (contDiff_const.prodMk contDiff_const)))
    have hsym := ((hLq.contDiffAt (x := (z t).2.1)).isSymmSndFDerivAt (by simp)).eq u w
    simp only [herglotzR0_def, add_apply, smulRight_apply, smul_apply, smul_eq_mul]; rw [hsym]; ring
  have hdBP_s : derivWithin (fun τ ↦ herglotzDerivS L (z τ) • herglotzP L (z τ))
      (Icc 0 tf) t u w = derivWithin (fun τ ↦ herglotzDerivS L (z τ) • herglotzP L (z τ))
      (Icc 0 tf) t w u := by
    let ev : (E →L[ℝ] E →L[ℝ] ℝ) →L[ℝ] ℝ :=
      ((ContinuousLinearMap.apply ℝ ℝ w).comp (ContinuousLinearMap.apply ℝ (E →L[ℝ] ℝ) u)) -
        ((ContinuousLinearMap.apply ℝ ℝ u).comp (ContinuousLinearMap.apply ℝ (E →L[ℝ] ℝ) w))
    have h1 := ((ev.hasFDerivAt.comp_hasDerivWithinAt t ((contDiffOn_BP_zero hL htf hx
      hS₀).differentiableOn one_ne_zero t ht).hasDerivWithinAt)).derivWithin
      (uniqueDiffOn_Icc htf t ht)
    have h2 : derivWithin (fun τ ↦ ev (herglotzDerivS L (z τ) • herglotzP L (z τ)))
        (Icc 0 tf) t = 0 := by
      rw [show (fun τ ↦ ev (herglotzDerivS L (z τ) • herglotzP L (z τ))) = 0 from by
        ext τ; simp [ev, herglotzP_symm hL2 (z τ) u w], derivWithin_zero]; rfl
    simpa [ev, sub_eq_zero] using h1.symm.trans h2
  rw [herglotzR_def]; dsimp only
  simp only [sub_apply, add_apply, smul_apply, flip_apply, smul_eq_mul]
  rw [hR0_s, herglotzP_symm hL2 (z t) u w, hdBP_s]; ring

private lemma integral_inner_herglotzJacobiOp_eq_bilin {L : ℝ × E × E × ℝ → ℝ}
    (hL : ContDiff ℝ 3 L) {x η₁ η₂ : ℝ → E} {S₀ : ℝ → ℝ} {tf : ℝ} (htf : 0 < tf)
    (hx : ContDiffOn ℝ 2 x (Icc 0 tf)) (hη₁ : ContDiffOn ℝ 2 η₁ (Icc 0 tf))
    (hη₂ : ContDiffOn ℝ 2 η₂ (Icc 0 tf)) (hη₁0 : η₁ 0 = 0) (hη₁tf : η₁ tf = 0)
    (hS₀ : ContDiffOn ℝ 1 S₀ (Icc 0 tf)) :
    let z := fun τ ↦ (τ, x τ, derivWithin x (Icc 0 tf) τ, S₀ τ)
    (∫ t in (0 : ℝ)..tf, ⟪η₁ t, herglotzJacobiOp L x S₀ 0 tf η₂ t⟫_ℝ) =
      ∫ t in (0 : ℝ)..tf,
        (herglotzP L (z t) (derivWithin η₂ (Icc 0 tf) t) (derivWithin η₁ (Icc 0 tf) t) +
          herglotzQ L (z t) (η₂ t) (derivWithin η₁ (Icc 0 tf) t) +
          herglotzQ L (z t) (η₁ t) (derivWithin η₂ (Icc 0 tf) t) +
          herglotzR L x S₀ 0 tf t (η₂ t) (η₁ t)) := by
  intro z
  have hu := uniqueDiffOn_Icc htf; have hη₁1 := hη₁.of_le one_le_two
  have hη₁' := hη₁.derivWithin (m := 1) hu (by norm_num)
  obtain ⟨hP_op, hQ_op, hQf_op, hR_op⟩ := contDiffOn_herglotzJacobiOp_aux hL htf hx hη₂ hS₀
  have hibp_P := integral_inner_derivWithin_eq_sub_zero htf hP_op hη₁1
  have hibp_Q := integral_inner_derivWithin_eq_sub_zero htf hQ_op hη₁1
  rw [hη₁0, hη₁tf, inner_zero_right, inner_zero_right, sub_self, zero_sub] at hibp_P hibp_Q
  let dP := fun t ↦ ⟪derivWithin (fun τ ↦ continuousLinearMapOfBilin (herglotzP L (z τ))
    (derivWithin η₂ (Icc 0 tf) τ)) (Icc 0 tf) t, η₁ t⟫_ℝ
  let dQ := fun t ↦ ⟪derivWithin (fun τ ↦ continuousLinearMapOfBilin (herglotzQ L (z τ))
    (η₂ τ)) (Icc 0 tf) t, η₁ t⟫_ℝ
  let Pt := fun t ↦ ⟪continuousLinearMapOfBilin (herglotzP L (z t))
    (derivWithin η₂ (Icc 0 tf) t), derivWithin η₁ (Icc 0 tf) t⟫_ℝ
  let Q1 := fun t ↦ ⟪continuousLinearMapOfBilin (herglotzQ L (z t)) (η₂ t),
    derivWithin η₁ (Icc 0 tf) t⟫_ℝ
  let Q2 := fun t ↦ ⟪η₁ t, continuousLinearMapOfBilin ((herglotzQ L (z t)).flip)
    (derivWithin η₂ (Icc 0 tf) t)⟫_ℝ
  let Rt := fun t ↦ ⟪η₁ t, continuousLinearMapOfBilin (herglotzR L x S₀ 0 tf t) (η₂ t)⟫_ℝ
  have hdPi : IntervalIntegrable dP volume 0 tf :=
    ((hP_op.continuousOn_derivWithin hu le_rfl).inner hη₁1.continuousOn).intervalIntegrable_of_Icc
      htf.le
  have hdQi : IntervalIntegrable dQ volume 0 tf :=
    ((hQ_op.continuousOn_derivWithin hu le_rfl).inner hη₁1.continuousOn).intervalIntegrable_of_Icc
      htf.le
  have hPi : IntervalIntegrable Pt volume 0 tf :=
    (hP_op.continuousOn.inner hη₁'.continuousOn).intervalIntegrable_of_Icc htf.le
  have hQ1i : IntervalIntegrable Q1 volume 0 tf :=
    (hQ_op.continuousOn.inner hη₁'.continuousOn).intervalIntegrable_of_Icc htf.le
  have hQ2i : IntervalIntegrable Q2 volume 0 tf :=
    (hη₁1.continuousOn.inner hQf_op).intervalIntegrable_of_Icc htf.le
  have hRi : IntervalIntegrable Rt volume 0 tf :=
    (hη₁1.continuousOn.inner hR_op).intervalIntegrable_of_Icc htf.le
  have hneg : IntervalIntegrable (fun t ↦ -dP t) volume 0 tf := hdPi.neg
  have hsub : IntervalIntegrable (fun t ↦ -dP t - dQ t) volume 0 tf := hneg.sub hdQi
  rw [show (fun t ↦ ⟪η₁ t, herglotzJacobiOp L x S₀ 0 tf η₂ t⟫_ℝ) = fun t ↦
      (-dP t - dQ t) + Q2 t + Rt t by
        ext t; rw [herglotzJacobiOp_def]; dsimp only [dP, dQ, Q2, Rt, z]
        rw [inner_add_right, inner_add_right, inner_sub_right, inner_neg_right,
          real_inner_comm (η₁ t) (derivWithin _ _ _), real_inner_comm (η₁ t) (derivWithin _ _ _)],
    show (fun t ↦ herglotzP L (z t) (derivWithin η₂ (Icc 0 tf) t) (derivWithin η₁ (Icc 0 tf) t) +
        herglotzQ L (z t) (η₂ t) (derivWithin η₁ (Icc 0 tf) t) +
        herglotzQ L (z t) (η₁ t) (derivWithin η₂ (Icc 0 tf) t) +
        herglotzR L x S₀ 0 tf t (η₂ t) (η₁ t)) = fun t ↦ Pt t + Q1 t + Q2 t + Rt t by
        ext t; simp only [Pt, Q1, Q2, Rt]
        rw [continuousLinearMapOfBilin_apply, continuousLinearMapOfBilin_apply,
          real_inner_comm _ (η₁ t), continuousLinearMapOfBilin_apply,
          ContinuousLinearMap.flip_apply, real_inner_comm _ (η₁ t),
          continuousLinearMapOfBilin_apply],
    intervalIntegral.integral_add (hsub.add hQ2i) hRi, intervalIntegral.integral_add hsub hQ2i,
    intervalIntegral.integral_sub hneg hdQi, intervalIntegral.integral_neg,
    intervalIntegral.integral_add ((hPi.add hQ1i).add hQ2i) hRi,
    intervalIntegral.integral_add (hPi.add hQ1i) hQ2i, intervalIntegral.integral_add hPi hQ1i,
    show (∫ t in (0 : ℝ)..tf, dP t) = -(∫ t in (0 : ℝ)..tf, Pt t) from hibp_P,
    show (∫ t in (0 : ℝ)..tf, dQ t) = -(∫ t in (0 : ℝ)..tf, Q1 t) from hibp_Q]; ring

/-- **Formal self-adjointness of `Variational.herglotzJacobiOp`** on `C²` Dirichlet vector fields
over `[0, tf]`. -/
theorem integral_inner_herglotzJacobiOp_symm {L : ℝ × E × E × ℝ → ℝ} (hL : ContDiff ℝ 3 L)
    {x η₁ η₂ : ℝ → E} {S₀ : ℝ → ℝ} {tf : ℝ} (htf : 0 < tf)
    (hx : ContDiffOn ℝ 2 x (Icc 0 tf)) (hη₁ : ContDiffOn ℝ 2 η₁ (Icc 0 tf))
    (hη₂ : ContDiffOn ℝ 2 η₂ (Icc 0 tf)) (hη₁0 : η₁ 0 = 0) (hη₁tf : η₁ tf = 0)
    (hη₂0 : η₂ 0 = 0) (hη₂tf : η₂ tf = 0) (hS₀ : ContDiffOn ℝ 1 S₀ (Icc 0 tf)) :
    (∫ t in (0 : ℝ)..tf, ⟪η₁ t, herglotzJacobiOp L x S₀ 0 tf η₂ t⟫_ℝ) =
      ∫ t in (0 : ℝ)..tf, ⟪η₂ t, herglotzJacobiOp L x S₀ 0 tf η₁ t⟫_ℝ := by
  rw [integral_inner_herglotzJacobiOp_eq_bilin hL htf hx hη₁ hη₂ hη₁0 hη₁tf hS₀,
    integral_inner_herglotzJacobiOp_eq_bilin hL htf hx hη₂ hη₁ hη₂0 hη₂tf hS₀]
  refine intervalIntegral.integral_congr fun t ht ↦ ?_; dsimp only
  rw [herglotzP_symm (hL.of_le (by norm_num)) (t, x t, derivWithin x (Icc 0 tf) t, S₀ t)
    (derivWithin η₂ (Icc 0 tf) t) (derivWithin η₁ (Icc 0 tf) t),
    herglotzR_symm_aux hL htf hx hS₀ (uIcc_of_le htf.le ▸ ht) (η₂ t) (η₁ t)]; ring

end AppendixA

/-! ### 3. Basis Matrix `A_{nm}`, Quadratic Expansion & Eigenvalue Sign Criteria -/

section EigenvalueCriteria

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

/-- Basis matrix entry `A_{nm} = ∫_0^{tf} ⟪b_n(t), Λ b_m(t)⟫_ℝ dt` (`\label{eq:Lambda=lambda}`,
lines 519–520). -/
def herglotzActionMatrix {ι : Type*} (L : ℝ × E × E × ℝ → ℝ) (x : ℝ → E) (S₀ : ℝ → ℝ) (tf : ℝ)
    (b : ι → ℝ → E) (n m : ι) : ℝ :=
  ∫ t in (0 : ℝ)..tf, ⟪b n t, herglotzJacobiOp L x S₀ 0 tf (b m) t⟫_ℝ

/-- Definitional unfolding of `herglotzActionMatrix`. -/
theorem herglotzActionMatrix_def {ι : Type*} (L : ℝ × E × E × ℝ → ℝ) (x : ℝ → E) (S₀ : ℝ → ℝ)
    (tf : ℝ) (b : ι → ℝ → E) :
    herglotzActionMatrix L x S₀ tf b = fun n m ↦
      ∫ t in (0 : ℝ)..tf, ⟪b n t, herglotzJacobiOp L x S₀ 0 tf (b m) t⟫_ℝ := by rfl

@[simp, grind =]
theorem herglotzActionMatrix_apply {ι : Type*} (L : ℝ × E × E × ℝ → ℝ) (x : ℝ → E) (S₀ : ℝ → ℝ)
    (tf : ℝ) (b : ι → ℝ → E) (n m : ι) :
    herglotzActionMatrix L x S₀ tf b n m =
      ∫ t in (0 : ℝ)..tf, ⟪b n t, herglotzJacobiOp L x S₀ 0 tf (b m) t⟫_ℝ := by rfl

/-- Additivity of `Variational.herglotzJacobiOp` on `C²` vector fields on `[0, tf]`. -/
theorem herglotzJacobiOp_add {L : ℝ × E × E × ℝ → ℝ} (hL : ContDiff ℝ 3 L)
    {x η₁ η₂ : ℝ → E} {S₀ : ℝ → ℝ} {tf : ℝ} (htf : 0 < tf)
    (hx : ContDiffOn ℝ 2 x (Icc 0 tf)) (hη₁ : ContDiffOn ℝ 2 η₁ (Icc 0 tf))
    (hη₂ : ContDiffOn ℝ 2 η₂ (Icc 0 tf)) (hS₀ : ContDiffOn ℝ 1 S₀ (Icc 0 tf))
    {t : ℝ} (ht : t ∈ Icc 0 tf) :
    herglotzJacobiOp L x S₀ 0 tf (η₁ + η₂) t =
      herglotzJacobiOp L x S₀ 0 tf η₁ t + herglotzJacobiOp L x S₀ 0 tf η₂ t := by
  let z := fun τ ↦ (τ, x τ, derivWithin x (Icc 0 tf) τ, S₀ τ)
  have hu := uniqueDiffOn_Icc htf; have hz := contDiffOn_jet4_zero htf hx hS₀
  have hP := (contDiff_herglotzP (m := 1) hL).comp_contDiffOn hz
  have hQ := (contDiff_herglotzQ (m := 1) hL).comp_contDiffOn hz
  have hη₁1 := hη₁.of_le one_le_two; have hη₂1 := hη₂.of_le one_le_two
  have hd_sum : ∀ τ ∈ Icc 0 tf, derivWithin (η₁ + η₂) (Icc 0 tf) τ =
      derivWithin η₁ (Icc 0 tf) τ + derivWithin η₂ (Icc 0 tf) τ := fun τ hτ ↦
    derivWithin_add (hη₁1.differentiableOn one_ne_zero τ hτ)
      (hη₂1.differentiableOn one_ne_zero τ hτ)
  have hP_eq : Set.EqOn (fun τ ↦ continuousLinearMapOfBilin
        (herglotzP L (τ, x τ, derivWithin x (Icc 0 tf) τ, S₀ τ))
        (derivWithin (η₁ + η₂) (Icc 0 tf) τ))
      (fun τ ↦ continuousLinearMapOfBilin
          (herglotzP L (τ, x τ, derivWithin x (Icc 0 tf) τ, S₀ τ))
          (derivWithin η₁ (Icc 0 tf) τ) +
        continuousLinearMapOfBilin
          (herglotzP L (τ, x τ, derivWithin x (Icc 0 tf) τ, S₀ τ))
          (derivWithin η₂ (Icc 0 tf) τ))
      (Icc 0 tf) := fun τ hτ ↦ by dsimp only; rw [hd_sum τ hτ, map_add]
  have hQ_eq : Set.EqOn (fun τ ↦ continuousLinearMapOfBilin
        (herglotzQ L (τ, x τ, derivWithin x (Icc 0 tf) τ, S₀ τ)) ((η₁ + η₂) τ))
      (fun τ ↦ continuousLinearMapOfBilin
          (herglotzQ L (τ, x τ, derivWithin x (Icc 0 tf) τ, S₀ τ)) (η₁ τ) +
        continuousLinearMapOfBilin
          (herglotzQ L (τ, x τ, derivWithin x (Icc 0 tf) τ, S₀ τ)) (η₂ τ)) (Icc 0 tf) :=
    fun τ _ ↦ by dsimp only; rw [Pi.add_apply, map_add]
  have hd_P : derivWithin (fun τ ↦ continuousLinearMapOfBilin (herglotzP L (z τ))
        (derivWithin (η₁ + η₂) (Icc 0 tf) τ)) (Icc 0 tf) t =
      derivWithin (fun τ ↦ continuousLinearMapOfBilin (herglotzP L (z τ))
        (derivWithin η₁ (Icc 0 tf) τ)) (Icc 0 tf) t +
      derivWithin (fun τ ↦ continuousLinearMapOfBilin (herglotzP L (z τ))
        (derivWithin η₂ (Icc 0 tf) τ)) (Icc 0 tf) t :=
    (derivWithin_congr (fun τ hτ ↦ hP_eq hτ) (hP_eq ht)).trans (derivWithin_fun_add
      ((contDiffOn_clmOfBilin_apply hP (hη₁.derivWithin (m := 1) hu (by norm_num))).differentiableOn
        one_ne_zero t ht)
      ((contDiffOn_clmOfBilin_apply hP (hη₂.derivWithin (m := 1) hu (by norm_num))).differentiableOn
        one_ne_zero t ht))
  have hd_Q : derivWithin (fun τ ↦ continuousLinearMapOfBilin (herglotzQ L (z τ))
        ((η₁ + η₂) τ)) (Icc 0 tf) t =
      derivWithin (fun τ ↦ continuousLinearMapOfBilin (herglotzQ L (z τ)) (η₁ τ)) (Icc 0 tf) t +
      derivWithin (fun τ ↦ continuousLinearMapOfBilin (herglotzQ L (z τ)) (η₂ τ)) (Icc 0 tf) t :=
    (derivWithin_congr (fun τ hτ ↦ hQ_eq hτ) (hQ_eq ht)).trans (derivWithin_fun_add
      ((contDiffOn_clmOfBilin_apply hQ hη₁1).differentiableOn one_ne_zero t ht)
      ((contDiffOn_clmOfBilin_apply hQ hη₂1).differentiableOn one_ne_zero t ht))
  rw [herglotzJacobiOp_def, herglotzJacobiOp_def, herglotzJacobiOp_def]; dsimp only
  change -derivWithin (fun τ ↦ continuousLinearMapOfBilin (herglotzP L (z τ))
        (derivWithin (η₁ + η₂) (Icc 0 tf) τ)) (Icc 0 tf) t -
      derivWithin (fun τ ↦ continuousLinearMapOfBilin (herglotzQ L (z τ))
        ((η₁ + η₂) τ)) (Icc 0 tf) t +
      continuousLinearMapOfBilin (herglotzQ L (z t)).flip (derivWithin (η₁ + η₂) (Icc 0 tf) t) +
      continuousLinearMapOfBilin (herglotzR L x S₀ 0 tf t) ((η₁ + η₂) t) =
    (-derivWithin (fun τ ↦ continuousLinearMapOfBilin (herglotzP L (z τ))
        (derivWithin η₁ (Icc 0 tf) τ)) (Icc 0 tf) t -
      derivWithin (fun τ ↦ continuousLinearMapOfBilin (herglotzQ L (z τ)) (η₁ τ)) (Icc 0 tf) t +
      continuousLinearMapOfBilin (herglotzQ L (z t)).flip (derivWithin η₁ (Icc 0 tf) t) +
      continuousLinearMapOfBilin (herglotzR L x S₀ 0 tf t) (η₁ t)) +
    (-derivWithin (fun τ ↦ continuousLinearMapOfBilin (herglotzP L (z τ))
        (derivWithin η₂ (Icc 0 tf) τ)) (Icc 0 tf) t -
      derivWithin (fun τ ↦ continuousLinearMapOfBilin (herglotzQ L (z τ)) (η₂ τ)) (Icc 0 tf) t +
      continuousLinearMapOfBilin (herglotzQ L (z t)).flip (derivWithin η₂ (Icc 0 tf) t) +
      continuousLinearMapOfBilin (herglotzR L x S₀ 0 tf t) (η₂ t))
  rw [hd_P, hd_Q, hd_sum t ht, Pi.add_apply, map_add, map_add]; abel

/-- Scalar homogeneity of `Variational.herglotzJacobiOp` on `[0, tf]`. -/
theorem herglotzJacobiOp_smul {L : ℝ × E × E × ℝ → ℝ} (c : ℝ)
    {x η : ℝ → E} {S₀ : ℝ → ℝ} (tf t : ℝ) :
    herglotzJacobiOp L x S₀ 0 tf (c • η) t = c • herglotzJacobiOp L x S₀ 0 tf η t := by
  have hP_eq : (fun τ ↦ continuousLinearMapOfBilin
      (herglotzP L (τ, x τ, derivWithin x (Icc 0 tf) τ, S₀ τ))
      (derivWithin (c • η) (Icc 0 tf) τ)) = c • fun τ ↦ continuousLinearMapOfBilin
        (herglotzP L (τ, x τ, derivWithin x (Icc 0 tf) τ, S₀ τ)) (derivWithin η (Icc 0 tf) τ) := by
    ext τ; rw [Pi.smul_apply, derivWithin_const_smul_field, map_smul]
  have hQ_eq : (fun τ ↦ continuousLinearMapOfBilin
      (herglotzQ L (τ, x τ, derivWithin x (Icc 0 tf) τ, S₀ τ)) ((c • η) τ)) =
      c • fun τ ↦ continuousLinearMapOfBilin
        (herglotzQ L (τ, x τ, derivWithin x (Icc 0 tf) τ, S₀ τ)) (η τ) := by
    ext τ; simp [map_smul]
  rw [herglotzJacobiOp_def, herglotzJacobiOp_def]; dsimp only
  rw [hP_eq, hQ_eq, derivWithin_const_smul_field, derivWithin_const_smul_field,
    derivWithin_const_smul_field, Pi.smul_apply, map_smul, map_smul]
  simp only [smul_add, smul_sub, smul_neg]

private lemma herglotzJacobiOp_sum {ι : Type*} {L : ℝ × E × E × ℝ → ℝ} (hL : ContDiff ℝ 3 L)
    {x : ℝ → E} {S₀ : ℝ → ℝ} {tf : ℝ} (htf : 0 < tf) (hx : ContDiffOn ℝ 2 x (Icc 0 tf))
    (hS₀ : ContDiffOn ℝ 1 S₀ (Icc 0 tf)) (s : Finset ι) (b : ι → ℝ → E)
    (hb : ∀ n ∈ s, ContDiffOn ℝ 2 (b n) (Icc 0 tf)) (β : ι → ℝ) {t : ℝ} (ht : t ∈ Icc 0 tf) :
    herglotzJacobiOp L x S₀ 0 tf (∑ n ∈ s, β n • b n) t =
      ∑ n ∈ s, β n • herglotzJacobiOp L x S₀ 0 tf (b n) t := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s has ih =>
    have ha := hb a (Finset.mem_insert_self a s)
    have hs : ∀ n ∈ s, ContDiffOn ℝ 2 (b n) (Icc 0 tf) :=
      fun n hn ↦ hb n (Finset.mem_insert_of_mem hn)
    rw [Finset.sum_insert has, Finset.sum_insert has]
    refine (herglotzJacobiOp_add hL htf hx (ha.const_smul (β a))
      ((show (∑ n ∈ s, β n • b n) = fun τ ↦ ∑ n ∈ s, β n • b n τ by
        ext τ; simp [Finset.sum_apply]) ▸
          ContDiffOn.sum fun n hn ↦ (hs n hn).const_smul (β n)) hS₀ ht).trans ?_
    change herglotzJacobiOp L x S₀ 0 tf (β a • b a) t + _ = _
    rw [herglotzJacobiOp_smul (β a) tf t, ih hs]

private lemma herglotzJacobiOp_congr_Icc {L : ℝ × E × E × ℝ → ℝ}
    {x η₁ η₂ : ℝ → E} {S₀ : ℝ → ℝ} {tf : ℝ}
    (h : Set.EqOn η₁ η₂ (Icc 0 tf)) {t : ℝ} (ht : t ∈ Ioo 0 tf) :
    herglotzJacobiOp L x S₀ 0 tf η₁ t = herglotzJacobiOp L x S₀ 0 tf η₂ t := by
  have hη_ev : η₁ =ᶠ[𝓝 t] η₂ := Filter.eventually_of_mem (Icc_mem_nhds ht.1 ht.2) fun _ hs ↦ h hs
  have hη'_ev : derivWithin η₁ (Icc 0 tf) =ᶠ[𝓝 t] derivWithin η₂ (Icc 0 tf) :=
    Filter.eventually_of_mem (Ioo_mem_nhds ht.1 ht.2) fun τ hτ ↦ Filter.EventuallyEq.derivWithin_eq
      (Filter.eventually_of_mem (nhdsWithin_le_nhds (Icc_mem_nhds hτ.1 hτ.2)) fun _ hs ↦ h hs)
      (h (Ioo_subset_Icc_self hτ))
  have hP_ev : (fun τ ↦ continuousLinearMapOfBilin
      (herglotzP L (τ, x τ, derivWithin x (Icc 0 tf) τ, S₀ τ))
      (derivWithin η₁ (Icc 0 tf) τ)) =ᶠ[𝓝[Icc 0 tf] t]
      (fun τ ↦ continuousLinearMapOfBilin
        (herglotzP L (τ, x τ, derivWithin x (Icc 0 tf) τ, S₀ τ))
        (derivWithin η₂ (Icc 0 tf) τ)) := by
    filter_upwards [nhdsWithin_le_nhds hη'_ev] with τ hτ; rw [hτ]
  have hQ_ev : (fun τ ↦ continuousLinearMapOfBilin
      (herglotzQ L (τ, x τ, derivWithin x (Icc 0 tf) τ, S₀ τ)) (η₁ τ)) =ᶠ[𝓝[Icc 0 tf] t]
      (fun τ ↦ continuousLinearMapOfBilin
        (herglotzQ L (τ, x τ, derivWithin x (Icc 0 tf) τ, S₀ τ)) (η₂ τ)) := by
    filter_upwards [nhdsWithin_le_nhds hη_ev] with τ hτ; rw [hτ]
  have ht_icc := Ioo_subset_Icc_self ht
  rw [herglotzJacobiOp_def, herglotzJacobiOp_def]; dsimp only
  rw [Filter.EventuallyEq.derivWithin_eq hP_ev (hP_ev.self_of_nhdsWithin ht_icc),
    Filter.EventuallyEq.derivWithin_eq hQ_ev (hQ_ev.self_of_nhdsWithin ht_icc),
    hη'_ev.self_of_nhds, h ht_icc]

private lemma intervalIntegral_sum {ι : Type*} (s : Finset ι) {f : ι → ℝ → ℝ} {a b : ℝ}
    (hf : ∀ i ∈ s, IntervalIntegrable (f i) volume a b) :
    (∫ x in a..b, ∑ i ∈ s, f i x) = ∑ i ∈ s, ∫ x in a..b, f i x := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    have his : IntervalIntegrable (fun x ↦ ∑ j ∈ s, f j x) volume a b := by
      convert IntervalIntegrable.sum s fun j hj ↦ hf j (Finset.mem_insert_of_mem hj) using 1
      ext x; simp [Finset.sum_apply]
    simp only [Finset.sum_insert hi]
    rw [intervalIntegral.integral_add (hf i (Finset.mem_insert_self i s)) his,
      ih fun j hj ↦ hf j (Finset.mem_insert_of_mem hj)]

/-- Symmetry `A_{nm} = A_{mn}` of `herglotzActionMatrix` on `C²` Dirichlet basis modes. -/
theorem herglotzActionMatrix_symm {ι : Type*} {L : ℝ × E × E × ℝ → ℝ} (hL : ContDiff ℝ 3 L)
    {x : ℝ → E} {S₀ : ℝ → ℝ} {tf : ℝ} (htf : 0 < tf) (hx : ContDiffOn ℝ 2 x (Icc 0 tf))
    (hS₀ : ContDiffOn ℝ 1 S₀ (Icc 0 tf)) (b : ι → ℝ → E)
    (hb : ∀ n, ContDiffOn ℝ 2 (b n) (Icc 0 tf))
    (hb0 : ∀ n, b n 0 = 0) (hbtf : ∀ n, b n tf = 0) (n m : ι) :
    herglotzActionMatrix L x S₀ tf b n m = herglotzActionMatrix L x S₀ tf b m n := by
  rw [herglotzActionMatrix_apply, herglotzActionMatrix_apply]
  exact integral_inner_herglotzJacobiOp_symm hL htf hx (hb n) (hb m) (hb0 n) (hbtf n)
    (hb0 m) (hbtf m) hS₀

/-- Finite basis expansion (`\label{eq:d2A=}`, lines 508–520): if `paperGaugeEta` agrees on
`[0, tf]` with `∑ n ∈ s, β n • b n`, then
`paperReducedSecondVar = ∑ n ∈ s, ∑ m ∈ s, A_{nm} β_n β_m`. -/
theorem paperReducedSecondVar_basis_expansion {ι : Type*} {L : ℝ × E × E × ℝ → ℝ}
    (hL : ContDiff ℝ 3 L) {x y : ℝ → E} {S₀ : ℝ → ℝ} {tf : ℝ} (htf : 0 < tf)
    (hx : ContDiffOn ℝ 2 x (Icc 0 tf)) (hy : ContDiffOn ℝ 2 y (Icc 0 tf))
    (hya : y 0 = 0) (hytf : y tf = 0) (hS₀ : ContDiffOn ℝ 1 S₀ (Icc 0 tf))
    (s : Finset ι) (b : ι → ℝ → E) (hb : ∀ n ∈ s, ContDiffOn ℝ 2 (b n) (Icc 0 tf))
    (β : ι → ℝ)
    (hη : Set.EqOn (paperGaugeEta L x S₀ tf y) (fun t ↦ ∑ n ∈ s, β n • b n t) (Icc 0 tf)) :
    paperReducedSecondVar L x S₀ y tf =
      ∑ n ∈ s, ∑ m ∈ s, herglotzActionMatrix L x S₀ tf b n m * β n * β m := by
  have hEq_sum : Set.EqOn (paperGaugeEta L x S₀ tf y) (∑ n ∈ s, β n • b n) (Icc 0 tf) :=
    fun τ hτ ↦ by rw [hη hτ]; simp [Finset.sum_apply]
  have hcongr : (∫ t in (0 : ℝ)..tf,
      ⟪paperGaugeEta L x S₀ tf y t,
        herglotzJacobiOp L x S₀ 0 tf (paperGaugeEta L x S₀ tf y) t⟫_ℝ) =
      ∫ t in (0 : ℝ)..tf,
        ⟪∑ n ∈ s, β n • b n t, ∑ m ∈ s, β m • herglotzJacobiOp L x S₀ 0 tf (b m) t⟫_ℝ := by
    refine intervalIntegral.integral_congr_ae ?_
    filter_upwards [(Ioo_ae_eq_Ioc : (Ioo 0 tf : Set ℝ) =ᵐ[volume] Ioc 0 tf).mem_iff] with
      t ht hIoc
    rw [uIoc_of_le htf.le] at hIoc
    have htoo : t ∈ Ioo 0 tf := ht.2 hIoc; have hticc := Ioo_subset_Icc_self htoo
    rw [hη hticc, herglotzJacobiOp_congr_Icc hEq_sum htoo,
      herglotzJacobiOp_sum hL htf hx hS₀ s b hb β hticc]
  have hint_fn : ∀ n ∈ s, ∀ m ∈ s, IntervalIntegrable
      (fun t ↦ β n * (β m * ⟪b n t, herglotzJacobiOp L x S₀ 0 tf (b m) t⟫_ℝ)) volume 0 tf :=
    fun n hn m hm ↦ (continuousOn_const.mul (continuousOn_const.mul
      (((hb n hn).of_le one_le_two).continuousOn.inner
        (continuousOn_herglotzJacobiOp hL htf hx (hb m hm) hS₀)))).intervalIntegrable_of_Icc
      htf.le
  have hsum_pt : (fun t ↦ ⟪∑ n ∈ s, β n • b n t,
      ∑ m ∈ s, β m • herglotzJacobiOp L x S₀ 0 tf (b m) t⟫_ℝ) =
      fun t ↦ ∑ n ∈ s, ∑ m ∈ s, β n * (β m * ⟪b n t, herglotzJacobiOp L x S₀ 0 tf (b m) t⟫_ℝ) := by
    ext t; simp_rw [sum_inner, inner_sum, real_inner_smul_left, real_inner_smul_right]
  have hint_outer : ∀ n ∈ s, IntervalIntegrable
      (fun t ↦ ∑ m ∈ s, β n * (β m * ⟪b n t, herglotzJacobiOp L x S₀ 0 tf (b m) t⟫_ℝ))
      volume 0 tf := fun n hn ↦ by
    convert IntervalIntegrable.sum s fun m hm ↦ hint_fn n hn m hm using 1
    ext t; simp [Finset.sum_apply]
  rw [(paperReducedSecondVar_eq_integral_inner_jacobiOp hL htf hx hy hya hytf hS₀).2, hcongr,
    hsum_pt, intervalIntegral_sum s hint_outer]
  refine Finset.sum_congr rfl fun n hn ↦ ?_
  rw [intervalIntegral_sum s fun m hm ↦ hint_fn n hn m hm]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
    herglotzActionMatrix_apply]; ring

private lemma herglotzActionMatrix_diagonal_entry {ι : Type*} [DecidableEq ι]
    {L : ℝ × E × E × ℝ → ℝ} {x : ℝ → E} {S₀ : ℝ → ℝ} {tf : ℝ} (htf : 0 < tf)
    {b : ι → ℝ → E} {lam : ι → ℝ} {n m : ι}
    (horth : (∫ t in (0 : ℝ)..tf, ⟪b n t, b m t⟫_ℝ) = if n = m then 1 else 0)
    (heig : ∀ t ∈ Icc 0 tf, herglotzJacobiOp L x S₀ 0 tf (b m) t = lam m • b m t) :
    herglotzActionMatrix L x S₀ tf b n m = if n = m then lam n else 0 := by
  rw [herglotzActionMatrix_apply, show (∫ t in (0 : ℝ)..tf,
      ⟪b n t, herglotzJacobiOp L x S₀ 0 tf (b m) t⟫_ℝ) = lam m * ∫ t in (0 : ℝ)..tf,
      ⟪b n t, b m t⟫_ℝ by
        rw [← intervalIntegral.integral_const_mul]
        exact intervalIntegral.integral_congr fun t ht ↦ by
          rw [heig t (uIcc_of_le htf.le ▸ ht), real_inner_smul_right], horth]
  split_ifs with h <;> simp [h]

/-- Eigenmode diagonalization of `herglotzActionMatrix` (`\label{eq:Lambda=lambda}`, line 525):
when `(b_n, b_m) = δ_{nm}` and `Λ b_m = λ_m b_m` on `[0, tf]`, `A_{nm} = λ_n δ_{nm}`. -/
theorem herglotzActionMatrix_diagonal {ι : Type*} [DecidableEq ι]
    (L : ℝ × E × E × ℝ → ℝ) (x : ℝ → E) (S₀ : ℝ → ℝ) {tf : ℝ} (htf : 0 < tf)
    (b : ι → ℝ → E) (lam : ι → ℝ)
    (horth : ∀ n m, (∫ t in (0 : ℝ)..tf, ⟪b n t, b m t⟫_ℝ) = if n = m then 1 else 0)
    (heig : ∀ m, ∀ t ∈ Icc 0 tf, herglotzJacobiOp L x S₀ 0 tf (b m) t = lam m • b m t)
    (n m : ι) :
    herglotzActionMatrix L x S₀ tf b n m = if n = m then lam n else 0 :=
  herglotzActionMatrix_diagonal_entry htf (horth n m) (heig m)

/-- Diagonalized reduced second variation `δ²𝒜 = ∑ n ∈ s, λ_n β_n²` along orthonormal
eigenmodes (`\label{eq:Lambda=lambda}`, lines 522–526). -/
theorem paperReducedSecondVar_eigenmode_expansion {ι : Type*} {L : ℝ × E × E × ℝ → ℝ}
    (hL : ContDiff ℝ 3 L) {x y : ℝ → E} {S₀ : ℝ → ℝ} {tf : ℝ} (htf : 0 < tf)
    (hx : ContDiffOn ℝ 2 x (Icc 0 tf)) (hy : ContDiffOn ℝ 2 y (Icc 0 tf))
    (hya : y 0 = 0) (hytf : y tf = 0) (hS₀ : ContDiffOn ℝ 1 S₀ (Icc 0 tf))
    (s : Finset ι) (b : ι → ℝ → E) (hb : ∀ n ∈ s, ContDiffOn ℝ 2 (b n) (Icc 0 tf))
    (lam β : ι → ℝ)
    (horth : ∀ n ∈ s, ∀ m ∈ s, (∫ t in (0 : ℝ)..tf, ⟪b n t, b m t⟫_ℝ) =
      by classical exact if n = m then 1 else 0)
    (heig : ∀ m ∈ s, ∀ t ∈ Icc 0 tf, herglotzJacobiOp L x S₀ 0 tf (b m) t = lam m • b m t)
    (hη : Set.EqOn (paperGaugeEta L x S₀ tf y) (fun t ↦ ∑ n ∈ s, β n • b n t) (Icc 0 tf)) :
    paperReducedSecondVar L x S₀ y tf = ∑ n ∈ s, lam n * β n ^ 2 := by
  classical
  rw [paperReducedSecondVar_basis_expansion hL htf hx hy hya hytf hS₀ s b hb β hη]
  refine Finset.sum_congr rfl fun n hn ↦ ?_
  rw [Finset.sum_congr rfl fun m hm ↦ show herglotzActionMatrix L x S₀ tf b n m * β n * β m =
      if m = n then lam n * β n ^ 2 else 0 from by
    rw [herglotzActionMatrix_diagonal_entry htf (horth n hn m hm) (heig m hm)]
    by_cases h : m = n <;> simp [h, Ne.symm]; ring,
    Finset.sum_ite_eq' s n (fun _ ↦ lam n * β n ^ 2), ite_eq_left_iff.2 (fun h ↦ (h hn).elim)]

/-- **Sign criterion 1 (positive eigenvalues ⟹ strict minimum)** (line 527): if all eigenvalues
`lam n > 0` on `s` and some coefficient `β n ≠ 0`, then `0 < paperReducedSecondVar` and
`0 < paperSecondVar`. -/
theorem paperSecondVar_pos_of_pos_eigenvalues {ι : Type*} {L : ℝ × E × E × ℝ → ℝ}
    (hL : ContDiff ℝ 3 L) {x y : ℝ → E} {S₀ : ℝ → ℝ} {tf : ℝ} (htf : 0 < tf)
    (hx : ContDiffOn ℝ 2 x (Icc 0 tf)) (hy : ContDiffOn ℝ 2 y (Icc 0 tf))
    (hya : y 0 = 0) (hytf : y tf = 0) (hS₀ : ContDiffOn ℝ 1 S₀ (Icc 0 tf))
    (s : Finset ι) (b : ι → ℝ → E) (hb : ∀ n ∈ s, ContDiffOn ℝ 2 (b n) (Icc 0 tf))
    (lam β : ι → ℝ)
    (horth : ∀ n ∈ s, ∀ m ∈ s, (∫ t in (0 : ℝ)..tf, ⟪b n t, b m t⟫_ℝ) =
      by classical exact if n = m then 1 else 0)
    (heig : ∀ m ∈ s, ∀ t ∈ Icc 0 tf, herglotzJacobiOp L x S₀ 0 tf (b m) t = lam m • b m t)
    (hη : Set.EqOn (paperGaugeEta L x S₀ tf y) (fun t ↦ ∑ n ∈ s, β n • b n t) (Icc 0 tf))
    (hpos : ∀ n ∈ s, 0 < lam n) (hnz : ∃ n ∈ s, β n ≠ 0) :
    0 < paperReducedSecondVar L x S₀ y tf ∧ 0 < paperSecondVar L x S₀ y tf := by
  have hred : 0 < paperReducedSecondVar L x S₀ y tf := by
    rw [paperReducedSecondVar_eigenmode_expansion hL htf hx hy hya hytf hS₀ s b hb
      lam β horth heig hη]
    obtain ⟨n₀, hn₀s, hβn₀⟩ := hnz
    exact Finset.sum_pos' (fun n hn ↦ mul_nonneg (hpos n hn).le (sq_nonneg _))
      ⟨n₀, hn₀s, mul_pos (hpos n₀ hn₀s) (sq_pos_iff.2 hβn₀)⟩
  exact ⟨hred, (paperSecondVar_pos_iff L x S₀ y tf).2 hred⟩

private lemma paperReducedSecondVar_eigenmode_eq {L : ℝ × E × E × ℝ → ℝ} (hL : ContDiff ℝ 3 L)
    {x b : ℝ → E} {S₀ : ℝ → ℝ} {tf lam : ℝ} (htf : 0 < tf)
    (hx : ContDiffOn ℝ 2 x (Icc 0 tf)) (hb : ContDiffOn ℝ 2 b (Icc 0 tf))
    (hb0 : b 0 = 0) (hbtf : b tf = 0) (hS₀ : ContDiffOn ℝ 1 S₀ (Icc 0 tf))
    (heig : ∀ t ∈ Icc 0 tf, herglotzJacobiOp L x S₀ 0 tf b t = lam • b t) :
    let z := fun τ ↦ (τ, x τ, derivWithin x (Icc 0 tf) τ, S₀ τ)
    let y : ℝ → E := fun t ↦ Real.exp ((1 / 2 : ℝ) * ∫ τ in (0 : ℝ)..t, herglotzDerivS L (z τ)) •
      b t
    y 0 = 0 ∧ y tf = 0 ∧
      paperReducedSecondVar L x S₀ y tf = lam * ∫ t in (0 : ℝ)..tf, ‖b t‖ ^ 2 := by
  intro z y
  have hB := contDiffOn_B_zero hL htf hx hS₀
  have hprim2 : ContDiffOn ℝ 2 (fun t ↦ ∫ τ in (0 : ℝ)..t, herglotzDerivS L (z τ)) (Icc 0 tf) := by
    rw [show (2 : WithTop ℕ∞) = (1 : ℕ∞) + 1 by norm_num,
      contDiffOn_succ_iff_derivWithin (uniqueDiffOn_Icc htf)]
    exact ⟨(contDiffOn_prim htf hB.continuousOn).differentiableOn one_ne_zero, by simp,
      hB.congr fun t ht ↦ (hasDerivWithinAt_prim hB.continuousOn ht).derivWithin
        (uniqueDiffOn_Icc htf t ht)⟩
  have hy_cd : ContDiffOn ℝ 2 y (Icc 0 tf) := ((contDiffOn_const.mul hprim2).exp).smul hb
  have hy0 : y 0 = 0 := by simp [y, hb0]
  have hytf : y tf = 0 := by simp [y, hbtf]
  have hη_eq : Set.EqOn (paperGaugeEta L x S₀ tf y) b (Icc 0 tf) := fun t _ ↦ by
    simp only [paperGaugeEta_apply, y, smul_smul, ← Real.exp_add]
    rw [show -(1 / 2 : ℝ) * _ + (1 / 2 : ℝ) * _ = 0 by ring, Real.exp_zero, one_smul]
  refine ⟨hy0, hytf, ?_⟩
  rw [(paperReducedSecondVar_eq_integral_inner_jacobiOp hL htf hx hy_cd hy0 hytf hS₀).2,
    ← intervalIntegral.integral_const_mul]
  refine intervalIntegral.integral_congr_ae ?_
  filter_upwards [(Ioo_ae_eq_Ioc : (Ioo 0 tf : Set ℝ) =ᵐ[volume] Ioc 0 tf).mem_iff] with t ht hIoc
  rw [uIoc_of_le htf.le] at hIoc
  have htoo : t ∈ Ioo 0 tf := ht.2 hIoc; have hticc := Ioo_subset_Icc_self htoo
  rw [hη_eq hticc, herglotzJacobiOp_congr_Icc hη_eq htoo, heig t hticc,
    real_inner_smul_right, real_inner_self_eq_norm_sq]

/-- **Sign criterion 2 (zero eigenvalue ⟹ vanishing second variation along mode)** (line 527):
for a `C²` Dirichlet Jacobi zero mode `b`, the gauge-rescaled variation
`y(t) = exp((1/2) ∫_0^t B) • b(t)` vanishes at endpoints and makes both `paperReducedSecondVar`
and `paperSecondVar` vanish. -/
theorem paperSecondVar_eq_zero_of_zero_eigenmode {L : ℝ × E × E × ℝ → ℝ} (hL : ContDiff ℝ 3 L)
    {x b : ℝ → E} {S₀ : ℝ → ℝ} {tf : ℝ} (htf : 0 < tf)
    (hx : ContDiffOn ℝ 2 x (Icc 0 tf)) (hb : ContDiffOn ℝ 2 b (Icc 0 tf))
    (hb0 : b 0 = 0) (hbtf : b tf = 0) (hS₀ : ContDiffOn ℝ 1 S₀ (Icc 0 tf))
    (heig : ∀ t ∈ Icc 0 tf, herglotzJacobiOp L x S₀ 0 tf b t = 0) :
    let z := fun τ ↦ (τ, x τ, derivWithin x (Icc 0 tf) τ, S₀ τ)
    let y : ℝ → E := fun t ↦ Real.exp ((1 / 2 : ℝ) * ∫ τ in (0 : ℝ)..t, herglotzDerivS L (z τ)) •
      b t
    y 0 = 0 ∧ y tf = 0 ∧ paperReducedSecondVar L x S₀ y tf = 0 ∧
      paperSecondVar L x S₀ y tf = 0 := by
  intro z y
  obtain ⟨hy0, hytf, hred_eq⟩ := paperReducedSecondVar_eigenmode_eq hL htf hx hb hb0 hbtf hS₀
    (lam := 0) (fun t ht ↦ by rw [heig t ht, zero_smul])
  have hred : paperReducedSecondVar L x S₀ y tf = 0 := by rw [hred_eq, zero_mul]
  exact ⟨hy0, hytf, hred, (paperSecondVar_eq_zero_iff L x S₀ y tf).2 hred⟩

/-- **Sign criterion 3 (negative eigenvalue ⟹ negative second variation along mode)** (line 527):
for a `C²` Dirichlet Jacobi eigenmode `b` with eigenvalue `lam < 0` and `0 < ∫_0^{tf} ‖b‖²`,
the gauge-rescaled variation `y(t) = exp((1/2) ∫_0^t B) • b(t)` yields strictly negative
`paperReducedSecondVar` and `paperSecondVar`. -/
theorem paperSecondVar_neg_of_neg_eigenmode {L : ℝ × E × E × ℝ → ℝ} (hL : ContDiff ℝ 3 L)
    {x b : ℝ → E} {S₀ : ℝ → ℝ} {tf lam : ℝ} (htf : 0 < tf)
    (hx : ContDiffOn ℝ 2 x (Icc 0 tf)) (hb : ContDiffOn ℝ 2 b (Icc 0 tf))
    (hb0 : b 0 = 0) (hbtf : b tf = 0) (hS₀ : ContDiffOn ℝ 1 S₀ (Icc 0 tf))
    (hnorm : 0 < ∫ t in (0 : ℝ)..tf, ‖b t‖ ^ 2)
    (heig : ∀ t ∈ Icc 0 tf, herglotzJacobiOp L x S₀ 0 tf b t = lam • b t)
    (hlam : lam < 0) :
    let z := fun τ ↦ (τ, x τ, derivWithin x (Icc 0 tf) τ, S₀ τ)
    let y : ℝ → E := fun t ↦ Real.exp ((1 / 2 : ℝ) * ∫ τ in (0 : ℝ)..t, herglotzDerivS L (z τ)) •
      b t
    y 0 = 0 ∧ y tf = 0 ∧ paperReducedSecondVar L x S₀ y tf < 0 ∧
      paperSecondVar L x S₀ y tf < 0 := by
  intro z y
  obtain ⟨hy0, hytf, hred_eq⟩ := paperReducedSecondVar_eigenmode_eq hL htf hx hb hb0 hbtf hS₀ heig
  have hred : paperReducedSecondVar L x S₀ y tf < 0 := by
    rw [hred_eq]; exact mul_neg_of_neg_of_pos hlam hnorm
  exact ⟨hy0, hytf, hred, (paperSecondVar_neg_iff L x S₀ y tf).2 hred⟩

end EigenvalueCriteria

/-! ### 4. 1D Potential-Damping Specialization -/

section PotentialDamping1D

/-- `[0, tf]` specialization of `P = m` (`\label{eq:P_1D}`, line 535) for
`Variational.herglotzPotentialDampingLagrangian m U g`. -/
theorem herglotzP_potentialDamping_Icc (m : ℝ) (U : ℝ → ℝ → ℝ) (g : ℝ → ℝ)
    (z : ℝ × ℝ × ℝ × ℝ) (w₁ w₂ : ℝ) :
    herglotzP (herglotzPotentialDampingLagrangian m U g) z w₁ w₂ = m * w₁ * w₂ :=
  herglotzP_potentialDamping_1D m U g z w₁ w₂

/-- `[0, tf]` specialization of `Q = 0` for
`Variational.herglotzPotentialDampingLagrangian m U g`. -/
theorem herglotzQ_potentialDamping_Icc {m : ℝ} {U : ℝ → ℝ → ℝ} {g : ℝ → ℝ}
    (hU : ContDiff ℝ 2 U.uncurry) (z : ℝ × ℝ × ℝ × ℝ) :
    herglotzQ (herglotzPotentialDampingLagrangian m U g) z = 0 :=
  herglotzQ_potentialDamping_1D hU z

/-- `[0, tf]` specialization of `R(t) = -∂_{qq} U(t, x(t)) + (m / 4) (g(t)² - 2 g'(t))`
(`\label{eq:R_1D}`, line 540). -/
theorem herglotzR_potentialDamping_Icc {m : ℝ} {U : ℝ → ℝ → ℝ} {g : ℝ → ℝ}
    (hU : ContDiff ℝ 2 U.uncurry) (hg : ContDiff ℝ 1 g) {x S₀ : ℝ → ℝ} {tf t : ℝ}
    (htf : 0 < tf) (ht : t ∈ Icc 0 tf) (u₁ u₂ : ℝ) :
    herglotzR (herglotzPotentialDampingLagrangian m U g) x S₀ 0 tf t u₁ u₂ =
      (-iteratedDeriv 2 (U t) (x t) +
        (m / 4 : ℝ) * (g t ^ 2 - 2 * derivWithin g (Icc 0 tf) t)) * u₁ * u₂ := by
  have hg_d : derivWithin g (Icc 0 tf) t = deriv g t :=
    ((hg.differentiable one_ne_zero t).hasDerivAt.hasDerivWithinAt (s := Icc 0 tf)).derivWithin
      (uniqueDiffOn_Icc htf t ht)
  rw [herglotzR_potentialDamping_1D hU hg htf ht u₁ u₂, hg_d, iteratedDeriv_succ,
    iteratedDeriv_one]

/-- Reduction of `paperReducedSecondVar` for `Variational.herglotzPotentialDampingLagrangian` to
`Variational.sturmQuadForm` on `paperGaugeEta`. -/
theorem paperReducedSecondVar_potentialDamping_eq_sturmQuadForm {m : ℝ} {U : ℝ → ℝ → ℝ}
    {g : ℝ → ℝ} (hU : ContDiff ℝ 2 U.uncurry) (hg : ContDiff ℝ 2 g) {x y S₀ : ℝ → ℝ} {tf : ℝ}
    (htf : 0 < tf) (hx : ContDiffOn ℝ 1 x (Icc 0 tf)) (hy : ContDiffOn ℝ 1 y (Icc 0 tf))
    (hya : y 0 = 0) (hytf : y tf = 0) (hS₀ : ContinuousOn S₀ (Icc 0 tf)) :
    let R := fun t ↦ -iteratedDeriv 2 (U t) (x t) +
      (m / 4 : ℝ) * (g t ^ 2 - 2 * derivWithin g (Icc 0 tf) t)
    paperReducedSecondVar (herglotzPotentialDampingLagrangian m U g) x S₀ y tf =
      sturmQuadForm (fun _ ↦ m) (fun t ↦ -R t)
        (paperGaugeEta (herglotzPotentialDampingLagrangian m U g) x S₀ tf y) 0 tf := by
  intro R
  let L := herglotzPotentialDampingLagrangian m U g
  have hB_eq : ∀ z : ℝ × ℝ × ℝ × ℝ, herglotzDerivS L z = g z.1 := fun z ↦ by
    rw [herglotzDerivS_def, show (fun s : ℝ ↦ L (z.1, z.2.1, z.2.2.1, s)) =
      fun s ↦ ((1 / 2 : ℝ) * m * z.2.2.1 ^ 2 - U z.1 z.2.1) + g z.1 * s from
        funext fun s ↦ herglotzPotentialDampingLagrangian_def m U g (z.1, z.2.1, z.2.2.1, s)]
    exact ((hasDerivAt_const z.2.2.2 _).add
      (((hasDerivAt_id' z.2.2.2).const_mul (g z.1)).congr_deriv
        (mul_one _))).congr_deriv (zero_add _) |>.deriv
  have hη_eq : (fun t ↦ Real.exp (-(1 / 2 : ℝ) * ∫ s in (0 : ℝ)..t, g s) * y t) =
      paperGaugeEta L x S₀ tf y := by ext t; simp only [paperGaugeEta_apply, smul_eq_mul, hB_eq]
  rw [paperReducedSecondVar_apply, herglotzReducedSecondVar_1D hU hg htf hx hy hya hytf hS₀,
    hη_eq, sturmQuadForm_def]
  refine intervalIntegral.integral_congr fun t ht ↦ ?_
  have hg_d : derivWithin g (Icc 0 tf) t = deriv g t :=
    ((hg.differentiable (by norm_num) t).hasDerivAt.hasDerivWithinAt
      (s := Icc 0 tf)).derivWithin (uniqueDiffOn_Icc htf t (uIcc_of_le htf.le ▸ ht))
  dsimp only [R, L]; rw [hg_d, iteratedDeriv_succ, iteratedDeriv_one]; ring

/-- 1D Hamiltonian analogue (`\label{eq:Hamiltonian_analogue}`, line 530):
`herglotzJacobiOp L x S₀ 0 tf b t = -m * b''(t) + R(t) * b(t)` for `t ∈ [0, tf]`. -/
theorem herglotzJacobiOp_potentialDamping_1D {m : ℝ} {U : ℝ → ℝ → ℝ} {g : ℝ → ℝ}
    (hU : ContDiff ℝ 2 U.uncurry) (hg : ContDiff ℝ 1 g) {x b : ℝ → ℝ} {S₀ : ℝ → ℝ} {tf : ℝ}
    (htf : 0 < tf) (hb : ContDiffOn ℝ 2 b (Icc 0 tf)) {t : ℝ} (ht : t ∈ Icc 0 tf) :
    let L := herglotzPotentialDampingLagrangian m U g
    let R := -iteratedDeriv 2 (U t) (x t) +
      (m / 4 : ℝ) * (g t ^ 2 - 2 * derivWithin g (Icc 0 tf) t)
    herglotzJacobiOp L x S₀ 0 tf b t =
      -m * derivWithin (derivWithin b (Icc 0 tf)) (Icc 0 tf) t + R * b t := by
  intro L R
  have hb' := hb.derivWithin (m := 1) (uniqueDiffOn_Icc htf) (by norm_num)
  have hP_d : derivWithin (fun τ ↦ continuousLinearMapOfBilin
      (herglotzP L (τ, x τ, derivWithin x (Icc 0 tf) τ, S₀ τ))
      (derivWithin b (Icc 0 tf) τ)) (Icc 0 tf) t =
      m * derivWithin (derivWithin b (Icc 0 tf)) (Icc 0 tf) t := by
    rw [show (fun τ ↦ continuousLinearMapOfBilin
        (herglotzP L (τ, x τ, derivWithin x (Icc 0 tf) τ, S₀ τ)) (derivWithin b (Icc 0 tf) τ)) =
        fun τ ↦ m * derivWithin b (Icc 0 tf) τ from funext fun τ ↦ by
          have hclm := continuousLinearMapOfBilin_apply (E := ℝ)
            (herglotzP L (τ, x τ, derivWithin x (Icc 0 tf) τ, S₀ τ))
            (derivWithin b (Icc 0 tf) τ) 1
          rw [RCLike.inner_apply, conj_trivial, one_mul] at hclm
          rw [hclm, herglotzP_potentialDamping_1D, mul_one],
      derivWithin_const_mul _ (hb'.differentiableOn one_ne_zero t ht)]
  have hQ_zero : ∀ z₀, herglotzQ L z₀ = 0 := fun z₀ ↦ herglotzQ_potentialDamping_1D hU z₀
  have hR_val : continuousLinearMapOfBilin (herglotzR L x S₀ 0 tf t) (b t) = R * b t := by
    have hclm := continuousLinearMapOfBilin_apply (E := ℝ) (herglotzR L x S₀ 0 tf t) (b t) 1
    rw [RCLike.inner_apply, conj_trivial, one_mul] at hclm; rw [hclm]
    exact (herglotzR_potentialDamping_Icc hU hg htf ht (b t) 1).trans (by simp [R])
  rw [herglotzJacobiOp_def]; dsimp only
  rw [hP_d, show (fun τ ↦ continuousLinearMapOfBilin
      (herglotzQ L (τ, x τ, derivWithin x (Icc 0 tf) τ, S₀ τ)) (b τ)) = 0 from by
    ext; simp [hQ_zero], derivWithin_zero, hQ_zero, ContinuousLinearMap.flip_zero,
    continuousLinearMapOfBilin_zero, zero_apply, Pi.zero_apply, hR_val]; ring

/-- Scaled 1D action eigenvalue equation (`\label{eq:short_eigenvalue_equation}`, line 560) with
normalized potential `U_tilde t q := U t q / m` (`m ≠ 0`). -/
theorem herglotzJacobiOp_potentialDamping_eigenvalue_iff {m : ℝ} (hm : m ≠ 0)
    {U : ℝ → ℝ → ℝ} {g : ℝ → ℝ} (hU : ContDiff ℝ 2 U.uncurry) (hg : ContDiff ℝ 1 g)
    {x b : ℝ → ℝ} {S₀ : ℝ → ℝ} {tf lam : ℝ} (htf : 0 < tf)
    (hb : ContDiffOn ℝ 2 b (Icc 0 tf)) {t : ℝ} (ht : t ∈ Icc 0 tf) :
    let L := herglotzPotentialDampingLagrangian m U g
    let U_tilde := fun τ q ↦ U τ q / m
    herglotzJacobiOp L x S₀ 0 tf b t = lam * b t ↔
      -derivWithin (derivWithin b (Icc 0 tf)) (Icc 0 tf) t -
        iteratedDeriv 2 (U_tilde t) (x t) * b t +
        ((1 / 4 : ℝ) * g t ^ 2 - (1 / 2 : ℝ) * derivWithin g (Icc 0 tf) t) * b t =
        (lam / m) * b t := by
  intro L U_tilde
  rw [herglotzJacobiOp_potentialDamping_1D hU hg htf hb ht,
    show iteratedDeriv 2 (U_tilde t) (x t) = iteratedDeriv 2 (U t) (x t) / m from
      iteratedDeriv_div_const (U t) m]
  have h_lhs : -m * derivWithin (derivWithin b (Icc 0 tf)) (Icc 0 tf) t +
      (-iteratedDeriv 2 (U t) (x t) +
        (m / 4 : ℝ) * (g t ^ 2 - 2 * derivWithin g (Icc 0 tf) t)) * b t =
      m * (-derivWithin (derivWithin b (Icc 0 tf)) (Icc 0 tf) t -
        (iteratedDeriv 2 (U t) (x t) / m) * b t +
        ((1 / 4 : ℝ) * g t ^ 2 - (1 / 2 : ℝ) * derivWithin g (Icc 0 tf) t) * b t) := by
    field_simp [hm]; ring
  rw [h_lhs, show lam * b t = m * ((lam / m) * b t) by field_simp [hm] ]
  exact ⟨fun h ↦ mul_left_cancel₀ hm h, fun h ↦ by rw [h]⟩

end PotentialDamping1D

end Papers.arxiv_2205_10318

end
