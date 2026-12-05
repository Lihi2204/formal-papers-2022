module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Longmei Shu, Feng Fu, "Eco-Evolutionary
   Dynamics of Bimatrix Games", arXiv:2208.13306, https://arxiv.org/abs/2208.13306v2, DOI:
   https://doi.org/10.1098/rspa.2022.0567. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Analysis.ODE.PlanarEquilibrium
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Data.Finset.Card
public import Papers.arxiv_2208_13306.Model

import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Topology.Order.IntermediateValue

/-!
# Bimatrix Phase Portraits, Coexistence Equilibria, and Constant of Motion

Exact logarithmic and power-law constants of motion for the planar bimatrix replicator system,
the five-equilibrium classification and mixed-strategy Nash equilibrium property at `(b^*, a^*)`,
four-quadrant vector-field directional signs, coordination-saddle and positive-diagonal stability,
linear center spectral analysis, and genuine nonlinear Lyapunov stability in the oscillatory
regime, proved under standard Lean axioms.

## Main declarations

* **Constant of motion**: `partialFraction_bimatrix`, `logMotionConst`, `motionConst`,
  `motionConst_eq_exp_logMotionConst`, `motionConst_pos`,
  `hasDerivAt_logMotionConst_along_bimatrixReplicator`,
  `hasDerivAt_motionConst_along_bimatrixReplicator`, `logMotionConst_const_on_convex`,
  `motionConst_const_on_convex`, `motionConst_const_of_hasDerivAt`.
* **Equilibria and phase portraits**: `bimatrixReplicatorVec_eq_zero_iff`,
  `card_bimatrixEquilibria`, `isMixedNashEquilibrium_coexist`, `pos_diagonal_bimatrix_params`,
  `bimatrix_coordination_quadrant_signs`, `bimatrix_coordination_stability`,
  `pos_diagonal_bimatrix_stability`, `oscillatory_conditions_iff`,
  `bimatrix_oscillatory_quadrant_signs`, `oscillatory_coexist_linear_center`,
  `oscillatory_coexist_isLyapunovStable`.

## Source correspondence

* `main.tex` (`arXiv:2208.13306` / `arXiv:2208.13306v2`):
  Sections 4 (`main.tex:556-626`) and 7 (`main.tex:904-940`).

## Formalization Notes

None in this module.
-/

public section

namespace Papers.arxiv_2208_13306

open Filter Matrix Metric Set Topology

private lemma isConstantOn_of_hasDerivAt_zero {I : Set ℝ} {f : ℝ → ℝ}
    (hI : Convex ℝ I) (hf : ContinuousOn f I) (hd : ∀ t ∈ interior I, HasDerivAt f 0 t)
    {s t : ℝ} (hs : s ∈ I) (ht : t ∈ I) : f s = f t := by
  have hm := monotoneOn_of_deriv_nonneg hI hf
    (fun r hr ↦ (hd r hr).differentiableAt.differentiableWithinAt)
    (fun r hr ↦ le_of_eq (hd r hr).deriv.symm)
  have hmn := monotoneOn_of_deriv_nonneg hI hf.neg
    (fun r hr ↦ (hd r hr).neg.differentiableAt.differentiableWithinAt)
    (fun r hr ↦ le_of_eq (by simpa using (hd r hr).neg.deriv.symm))
  rcases le_total s t with h | h
  · exact le_antisymm (hm hs ht h) (neg_le_neg_iff.mp (hmn hs ht h))
  · exact le_antisymm (neg_le_neg_iff.mp (hmn ht hs h)) (hm ht hs h)


/-! ### 2. Constant of Motion for the Planar Bimatrix Replicator System -/

/-- Partial-fraction identity `(p * y - q) / (y * (1 - y)) = (p - q) / (1 - y) - q / y`. -/
theorem partialFraction_bimatrix (p q y : ℝ) (hy0 : y ≠ 0) (hy1 : y ≠ 1) :
    (p * y - q) / (y * (1 - y)) = (p - q) / (1 - y) - q / y := by
  have : 1 - y ≠ 0 := sub_ne_zero.mpr hy1.symm; field_simp; ring

/-- Logarithmic constant of motion
`v * log x + (u - v) * log (1 - x) - q * log y + (q - p) * log (1 - y)` on `(0, 1) × (0, 1)`. -/
noncomputable def logMotionConst (p q u v x y : ℝ) : ℝ :=
  v * Real.log x + (u - v) * Real.log (1 - x) - q * Real.log y + (q - p) * Real.log (1 - y)

theorem logMotionConst_def (p q u v x y : ℝ) :
    logMotionConst p q u v x y = v * Real.log x + (u - v) * Real.log (1 - x) -
      q * Real.log y + (q - p) * Real.log (1 - y) := by rfl

@[simp, grind =]
theorem logMotionConst_apply (p q u v x y : ℝ) :
    logMotionConst p q u v x y = v * Real.log x + (u - v) * Real.log (1 - x) -
      q * Real.log y + (q - p) * Real.log (1 - y) := by rfl

/-- Multiplicative constant of motion `x ^ v * (1 - x) ^ (u - v) * y ^ (-q) * (1 - y) ^ (q - p)`
on `(0, 1) × (0, 1)`. -/
noncomputable def motionConst (p q u v x y : ℝ) : ℝ :=
  x ^ v * (1 - x) ^ (u - v) * y ^ (-q) * (1 - y) ^ (q - p)

theorem motionConst_def (p q u v x y : ℝ) :
    motionConst p q u v x y = x ^ v * (1 - x) ^ (u - v) * y ^ (-q) * (1 - y) ^ (q - p) := by rfl

@[simp, grind =]
theorem motionConst_apply (p q u v x y : ℝ) :
    motionConst p q u v x y = x ^ v * (1 - x) ^ (u - v) * y ^ (-q) * (1 - y) ^ (q - p) := by rfl

/-- On `(0, 1) × (0, 1)`, `motionConst` equals `Real.exp (logMotionConst ...)`. -/
theorem motionConst_eq_exp_logMotionConst {p q u v x y : ℝ}
    (hx : x ∈ Ioo (0 : ℝ) 1) (hy : y ∈ Ioo (0 : ℝ) 1) :
    motionConst p q u v x y = Real.exp (logMotionConst p q u v x y) := by
  rw [motionConst_apply, logMotionConst_apply, Real.rpow_def_of_pos hx.1,
    Real.rpow_def_of_pos (sub_pos.mpr hx.2), Real.rpow_def_of_pos hy.1,
    Real.rpow_def_of_pos (sub_pos.mpr hy.2), ← Real.exp_add, ← Real.exp_add, ← Real.exp_add]
  congr 1; ring

/-- `motionConst` is strictly positive everywhere on `(0, 1) × (0, 1)`. -/
theorem motionConst_pos {p q u v x y : ℝ}
    (hx : x ∈ Ioo (0 : ℝ) 1) (hy : y ∈ Ioo (0 : ℝ) 1) : 0 < motionConst p q u v x y := by
  rw [motionConst_eq_exp_logMotionConst hx hy]; exact Real.exp_pos _

/-- Along any differentiable trajectory `γ` of `bimatrixReplicatorVec A B` passing through
`(0, 1) × (0, 1)` at time `t`, the time derivative of `logMotionConst` vanishes. -/
theorem hasDerivAt_logMotionConst_along_bimatrixReplicator
    {A B : Matrix (Fin 2) (Fin 2) ℝ} {γ : ℝ → ℝ × ℝ} {t : ℝ}
    (hmem : γ t ∈ Ioo (0 : ℝ) 1 ×ˢ Ioo (0 : ℝ) 1)
    (hγ : HasDerivAt γ (bimatrixReplicatorVec A B (γ t)) t) :
    HasDerivAt (fun s ↦ logMotionConst (payoffDiffA A) (payoffThreshA A)
      (payoffDiffB B) (payoffThreshB B) (γ s).1 (γ s).2) 0 t := by
  have hx : HasDerivAt (fun s ↦ (γ s).1) ((bimatrixReplicatorVec A B (γ t)).1) t := hγ.fst
  have hy : HasDerivAt (fun s ↦ (γ s).2) ((bimatrixReplicatorVec A B (γ t)).2) t := hγ.snd
  have h1 : HasDerivAt (fun s ↦ payoffThreshB B * Real.log (γ s).1)
      (payoffThreshB B * ((bimatrixReplicatorVec A B (γ t)).1 / (γ t).1)) t :=
    (hx.log hmem.1.1.ne').const_mul _
  have h2 : HasDerivAt (fun s ↦ (payoffDiffB B - payoffThreshB B) * Real.log (1 - (γ s).1))
      ((payoffDiffB B - payoffThreshB B) *
        ((0 - (bimatrixReplicatorVec A B (γ t)).1) / (1 - (γ t).1))) t :=
    (((hasDerivAt_const t (1 : ℝ)).sub hx).log (sub_pos.mpr hmem.1.2).ne').const_mul _
  have h3 : HasDerivAt (fun s ↦ payoffThreshA A * Real.log (γ s).2)
      (payoffThreshA A * ((bimatrixReplicatorVec A B (γ t)).2 / (γ t).2)) t :=
    (hy.log hmem.2.1.ne').const_mul _
  have h4 : HasDerivAt (fun s ↦ (payoffThreshA A - payoffDiffA A) * Real.log (1 - (γ s).2))
      ((payoffThreshA A - payoffDiffA A) *
        ((0 - (bimatrixReplicatorVec A B (γ t)).2) / (1 - (γ t).2))) t :=
    (((hasDerivAt_const t (1 : ℝ)).sub hy).log (sub_pos.mpr hmem.2.2).ne').const_mul _
  refine (((h1.add h2).sub h3).add h4).congr_deriv ?_
  have := hmem.1.1.ne'; have := (sub_pos.mpr hmem.1.2).ne'
  have := hmem.2.1.ne'; have := (sub_pos.mpr hmem.2.2).ne'
  rw [bimatrixReplicatorVec_fst, bimatrixReplicatorVec_snd]; field_simp; ring

/-- Along any differentiable trajectory `γ` of `bimatrixReplicatorVec A B` passing through
`(0, 1) × (0, 1)` at time `t`, the time derivative of `motionConst` vanishes. -/
theorem hasDerivAt_motionConst_along_bimatrixReplicator
    {A B : Matrix (Fin 2) (Fin 2) ℝ} {γ : ℝ → ℝ × ℝ} {t : ℝ}
    (hmem : γ t ∈ Ioo (0 : ℝ) 1 ×ˢ Ioo (0 : ℝ) 1)
    (hγ : HasDerivAt γ (bimatrixReplicatorVec A B (γ t)) t) :
    HasDerivAt (fun s ↦ motionConst (payoffDiffA A) (payoffThreshA A)
      (payoffDiffB B) (payoffThreshB B) (γ s).1 (γ s).2) 0 t := by
  have hexp := (hasDerivAt_logMotionConst_along_bimatrixReplicator hmem hγ).exp
  rw [mul_zero] at hexp
  exact hexp.congr_of_eventuallyEq ((hγ.continuousAt.eventually
    ((isOpen_Ioo.prod isOpen_Ioo).mem_nhds hmem)).mono fun s hs ↦
      motionConst_eq_exp_logMotionConst hs.1 hs.2)

/-- `logMotionConst` is constant along any continuous trajectory `γ` on a convex interval `I`
staying in `(0, 1) × (0, 1)` that solves `bimatrixReplicatorVec A B` on `interior I`. -/
theorem logMotionConst_const_on_convex {A B : Matrix (Fin 2) (Fin 2) ℝ} {γ : ℝ → ℝ × ℝ}
    {I : Set ℝ} (hI : Convex ℝ I) (hcont : ContinuousOn γ I)
    (hmem : ∀ t ∈ I, γ t ∈ Ioo (0 : ℝ) 1 ×ˢ Ioo (0 : ℝ) 1)
    (hγ : ∀ t ∈ interior I, HasDerivAt γ (bimatrixReplicatorVec A B (γ t)) t)
    {s t : ℝ} (hs : s ∈ I) (ht : t ∈ I) :
    logMotionConst (payoffDiffA A) (payoffThreshA A) (payoffDiffB B) (payoffThreshB B)
      (γ s).1 (γ s).2 =
    logMotionConst (payoffDiffA A) (payoffThreshA A) (payoffDiffB B) (payoffThreshB B)
      (γ t).1 (γ t).2 := by
  have h1 := continuous_fst.comp_continuousOn hcont
  have h2 := continuous_snd.comp_continuousOn hcont
  exact isConstantOn_of_hasDerivAt_zero hI
    ((((continuousOn_const.mul (h1.log fun r hr ↦ (hmem r hr).1.1.ne')).add
      (continuousOn_const.mul ((continuousOn_const.sub h1).log fun r hr ↦
        (sub_pos.mpr (hmem r hr).1.2).ne'))).sub
      (continuousOn_const.mul (h2.log fun r hr ↦ (hmem r hr).2.1.ne'))).add
      (continuousOn_const.mul ((continuousOn_const.sub h2).log fun r hr ↦
        (sub_pos.mpr (hmem r hr).2.2).ne')))
    (fun r hr ↦ hasDerivAt_logMotionConst_along_bimatrixReplicator
      (hmem r (interior_subset hr)) (hγ r hr)) hs ht

/-- `motionConst` is constant along any continuous trajectory `γ` on a convex interval `I`
staying in `(0, 1) × (0, 1)` that solves `bimatrixReplicatorVec A B` on `interior I`. -/
theorem motionConst_const_on_convex {A B : Matrix (Fin 2) (Fin 2) ℝ} {γ : ℝ → ℝ × ℝ}
    {I : Set ℝ} (hI : Convex ℝ I) (hcont : ContinuousOn γ I)
    (hmem : ∀ t ∈ I, γ t ∈ Ioo (0 : ℝ) 1 ×ˢ Ioo (0 : ℝ) 1)
    (hγ : ∀ t ∈ interior I, HasDerivAt γ (bimatrixReplicatorVec A B (γ t)) t)
    {s t : ℝ} (hs : s ∈ I) (ht : t ∈ I) :
    motionConst (payoffDiffA A) (payoffThreshA A) (payoffDiffB B) (payoffThreshB B)
      (γ s).1 (γ s).2 =
    motionConst (payoffDiffA A) (payoffThreshA A) (payoffDiffB B) (payoffThreshB B)
      (γ t).1 (γ t).2 := by
  rw [motionConst_eq_exp_logMotionConst (hmem s hs).1 (hmem s hs).2,
    motionConst_eq_exp_logMotionConst (hmem t ht).1 (hmem t ht).2,
    logMotionConst_const_on_convex hI hcont hmem hγ hs ht]

/-- Global conservation of `motionConst` along any interior solution of
`bimatrixReplicatorVec A B`. -/
theorem motionConst_const_of_hasDerivAt {A B : Matrix (Fin 2) (Fin 2) ℝ} {γ : ℝ → ℝ × ℝ}
    (hmem : ∀ t, γ t ∈ Ioo (0 : ℝ) 1 ×ˢ Ioo (0 : ℝ) 1)
    (hγ : ∀ t, HasDerivAt γ (bimatrixReplicatorVec A B (γ t)) t) (s t : ℝ) :
    motionConst (payoffDiffA A) (payoffThreshA A) (payoffDiffB B) (payoffThreshB B)
      (γ s).1 (γ s).2 =
    motionConst (payoffDiffA A) (payoffThreshA A) (payoffDiffB B) (payoffThreshB B)
      (γ t).1 (γ t).2 :=
  motionConst_const_on_convex convex_univ
    (continuous_iff_continuousAt.mpr fun r ↦ (hγ r).continuousAt).continuousOn
    (fun r _ ↦ hmem r) (fun r _ ↦ hγ r) (mem_univ s) (mem_univ t)

/-! ### 3. Bimatrix Equilibria, Saddle Phase Portrait, and Center Stability -/

/-- Under non-degenerate payoff parameters with interior coexistence `(coexistX B, coexistY A)`,
the planar bimatrix replicator system has exactly five equilibria: the four corners of `[0, 1]²`
and `(coexistX B, coexistY A)`. -/
theorem bimatrixReplicatorVec_eq_zero_iff {A B : Matrix (Fin 2) (Fin 2) ℝ}
    (hp : payoffDiffA A ≠ 0) (hu : payoffDiffB B ≠ 0)
    (ha : coexistY A ∈ Ioo (0 : ℝ) 1) (hb : coexistX B ∈ Ioo (0 : ℝ) 1) (z : ℝ × ℝ) :
    bimatrixReplicatorVec A B z = (0, 0) ↔
      z = (0, 0) ∨ z = (1, 1) ∨ z = (0, 1) ∨ z = (1, 0) ∨ z = (coexistX B, coexistY A) := by
  constructor
  · intro hz
    have h1 : z.1 * (1 - z.1) * (payoffDiffA A * z.2 - payoffThreshA A) = 0 := by
      simpa using congrArg Prod.fst hz
    have h2 : z.2 * (1 - z.2) * (payoffDiffB B * z.1 - payoffThreshB B) = 0 := by
      simpa using congrArg Prod.snd hz
    rcases mul_eq_zero.mp h1 with h1a | h1b <;> rcases mul_eq_zero.mp h2 with h2a | h2b
    · rcases mul_eq_zero.mp h1a with hx0 | hx1 <;> rcases mul_eq_zero.mp h2a with hy0 | hy1
      · exact Or.inl (Prod.ext hx0 hy0)
      · exact Or.inr (Or.inr (Or.inl (Prod.ext hx0 (by linarith))))
      · exact Or.inr (Or.inr (Or.inr (Or.inl (Prod.ext (by linarith) hy0))))
      · exact Or.inr (Or.inl (Prod.ext (by linarith) (by linarith)))
    · have : z.1 = coexistX B := by rw [coexistX_def, eq_div_iff hu]; linarith
      rcases mul_eq_zero.mp h1a with hx0 | hx1 <;> linarith [hb.1, hb.2]
    · have : z.2 = coexistY A := by rw [coexistY_def, eq_div_iff hp]; linarith
      rcases mul_eq_zero.mp h2a with hy0 | hy1 <;> linarith [ha.1, ha.2]
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Prod.ext
        (by rw [coexistX_def, eq_div_iff hu]; linarith)
        (by rw [coexistY_def, eq_div_iff hp]; linarith)))))
  · rintro (rfl | rfl | rfl | rfl | rfl) <;>
      exact Prod.ext (by simp [coexistY_def, mul_div_cancel₀ _ hp])
        (by simp [coexistX_def, mul_div_cancel₀ _ hu])

/-- Whenever `coexistY A ∈ (0, 1)` and `coexistX B ∈ (0, 1)`, the five bimatrix equilibria are
pairwise distinct and form a 5-element finite set. -/
theorem card_bimatrixEquilibria {A B : Matrix (Fin 2) (Fin 2) ℝ}
    (ha : coexistY A ∈ Ioo (0 : ℝ) 1) (hb : coexistX B ∈ Ioo (0 : ℝ) 1) :
    ({(0, 0), (1, 1), (0, 1), (1, 0), (coexistX B, coexistY A)} : Finset (ℝ × ℝ)).card = 5 := by
  simp [Finset.card_insert_of_notMem, ha.1.ne, ha.2.ne', hb.1.ne, hb.2.ne']

/-- Whenever `(coexistX B, coexistY A) ∈ [0, 1]²` with `payoffDiffA A ≠ 0` and `payoffDiffB B ≠ 0`,
the coexistence mixed-strategy profile `(binaryStdSimplex (coexistX B) _,
binaryStdSimplex (coexistY A) _)` is a mixed-strategy Nash equilibrium of `bimatrixPayoff A B`. -/
theorem isMixedNashEquilibrium_coexist {A B : Matrix (Fin 2) (Fin 2) ℝ}
    (hp : payoffDiffA A ≠ 0) (hu : payoffDiffB B ≠ 0)
    (ha : coexistY A ∈ Icc (0 : ℝ) 1) (hb : coexistX B ∈ Icc (0 : ℝ) 1) :
    GameTheory.IsMixedNashEquilibrium (bimatrixPayoff A B)
      ![binaryStdSimplex (coexistX B) hb, binaryStdSimplex (coexistY A) ha] := by
  let X := binaryStdSimplex (coexistX B) hb
  let Y := binaryStdSimplex (coexistY A) ha
  rw [GameTheory.isMixedNashEquilibrium_iff]
  intro p τ
  have hτ := weights_mem_Icc_and_complement τ
  fin_cases p
  · change GameTheory.mixedPayoff (bimatrixPayoff A B) 0 (Function.update ![X, Y] 0 τ) ≤
      GameTheory.mixedPayoff (bimatrixPayoff A B) 0 ![X, Y]
    have hup :
        Function.update (![X, Y] : Fin 2 → Convexity.StdSimplex ℝ (Fin 2)) 0 τ = ![τ, Y] := by
      ext k c; fin_cases k <;> simp
    rw [hup, ← expectedPayoff₁_eq_mixedPayoff, ← expectedPayoff₁_eq_mixedPayoff,
      expectedPayoff₁_def, expectedPayoff₁_def]
    have hdiff : payoffLeft A (⇑Y.weights) - payoffRight A (⇑Y.weights) = 0 := by
      simp only [Y, payoffLeft_def, payoffRight_def, binaryStdSimplex_weights_zero,
        binaryStdSimplex_weights_one]
      have hcy : payoffDiffA A * coexistY A - payoffThreshA A = 0 := by
        rw [coexistY_def, mul_div_cancel₀ _ hp, sub_self]
      rw [payoffDiffA_def, payoffThreshA_def] at hcy
      linarith
    have heq : payoffRight A (⇑Y.weights) = payoffLeft A (⇑Y.weights) := by linarith
    have hX := weights_mem_Icc_and_complement X
    rw [heq, hτ.2, hX.2]; ring_nf; rfl
  · change GameTheory.mixedPayoff (bimatrixPayoff A B) 1 (Function.update ![X, Y] 1 τ) ≤
      GameTheory.mixedPayoff (bimatrixPayoff A B) 1 ![X, Y]
    have hup :
        Function.update (![X, Y] : Fin 2 → Convexity.StdSimplex ℝ (Fin 2)) 1 τ = ![X, τ] := by
      ext k c; fin_cases k <;> simp
    rw [hup, ← expectedPayoff₂_eq_mixedPayoff, ← expectedPayoff₂_eq_mixedPayoff,
      expectedPayoff₂_def, expectedPayoff₂_def]
    have hdiff : payoffCapL B (⇑X.weights) - payoffCapR B (⇑X.weights) = 0 := by
      simp only [X, payoffCapL_def, payoffCapR_def, binaryStdSimplex_weights_zero,
        binaryStdSimplex_weights_one]
      have hcx : payoffDiffB B * coexistX B - payoffThreshB B = 0 := by
        rw [coexistX_def, mul_div_cancel₀ _ hu, sub_self]
      rw [payoffDiffB_def, payoffThreshB_def] at hcx
      linarith
    have heq : payoffCapR B (⇑X.weights) = payoffCapL B (⇑X.weights) := by linarith
    have hY := weights_mem_Icc_and_complement Y
    rw [heq, hτ.2, hY.2]; ring_nf; rfl

/-- For positive diagonal payoff matrices `A` and `B`, both cross-payoff combinations are positive
and the interior coexistence coordinates are `a₂₂ / (a₁₁ + a₂₂) ∈ (0, 1)` and
`b₂₂ / (b₁₁ + b₂₂) ∈ (0, 1)`. -/
theorem pos_diagonal_bimatrix_params {A B : Matrix (Fin 2) (Fin 2) ℝ}
    (hA01 : A 0 1 = 0) (hA10 : A 1 0 = 0) (hB01 : B 0 1 = 0) (hB10 : B 1 0 = 0)
    (hA00 : 0 < A 0 0) (hA11 : 0 < A 1 1) (hB00 : 0 < B 0 0) (hB11 : 0 < B 1 1) :
    0 < payoffDiffA A ∧ 0 < payoffDiffB B ∧
    coexistY A = A 1 1 / (A 0 0 + A 1 1) ∧ coexistY A ∈ Ioo (0 : ℝ) 1 ∧
    coexistX B = B 1 1 / (B 0 0 + B 1 1) ∧ coexistX B ∈ Ioo (0 : ℝ) 1 := by
  have hp : payoffDiffA A = A 0 0 + A 1 1 := by simp [payoffDiffA_def, hA01, hA10]
  have hu : payoffDiffB B = B 0 0 + B 1 1 := by simp [payoffDiffB_def, hB01, hB10]
  have ha : coexistY A = A 1 1 / (A 0 0 + A 1 1) := by
    simp [coexistY_def, payoffThreshA_def, hp, hA01]
  have hb : coexistX B = B 1 1 / (B 0 0 + B 1 1) := by
    simp [coexistX_def, payoffThreshB_def, hu, hB10]
  exact ⟨by linarith, by linarith, ha,
    ha ▸ ⟨div_pos hA11 (by linarith), (div_lt_one (by linarith)).mpr (by linarith)⟩, hb,
    hb ▸ ⟨div_pos hB11 (by linarith), (div_lt_one (by linarith)).mpr (by linarith)⟩⟩

/-- Four-quadrant directional signs of `bimatrixReplicatorVec A B` on `(0, 1)²` in the
coordination/saddle regime (`0 < payoffDiffA A`, `0 < payoffDiffB B`, and interior coexistence
`(coexistX B, coexistY A) ∈ (0, 1)²`). -/
theorem bimatrix_coordination_quadrant_signs {A B : Matrix (Fin 2) (Fin 2) ℝ}
    (hp : 0 < payoffDiffA A) (hu : 0 < payoffDiffB B)
    (ha : coexistY A ∈ Ioo (0 : ℝ) 1) (hb : coexistX B ∈ Ioo (0 : ℝ) 1)
    {z : ℝ × ℝ} (hx : z.1 ∈ Ioo (0 : ℝ) 1) (hy : z.2 ∈ Ioo (0 : ℝ) 1) :
    (z.1 < coexistX B → z.2 < coexistY A →
      (bimatrixReplicatorVec A B z).1 < 0 ∧ (bimatrixReplicatorVec A B z).2 < 0) ∧
    (z.1 < coexistX B → coexistY A < z.2 →
      0 < (bimatrixReplicatorVec A B z).1 ∧ (bimatrixReplicatorVec A B z).2 < 0) ∧
    (coexistX B < z.1 → z.2 < coexistY A →
      (bimatrixReplicatorVec A B z).1 < 0 ∧ 0 < (bimatrixReplicatorVec A B z).2) ∧
    (coexistX B < z.1 → coexistY A < z.2 →
      0 < (bimatrixReplicatorVec A B z).1 ∧ 0 < (bimatrixReplicatorVec A B z).2) := by
  have hfst : (bimatrixReplicatorVec A B z).1 =
      z.1 * (1 - z.1) * (payoffDiffA A * (z.2 - coexistY A)) := by
    rw [bimatrixReplicatorVec_fst, coexistY_def]
    congr 1
    rw [mul_sub, mul_div_cancel₀ _ hp.ne']
  have hsnd : (bimatrixReplicatorVec A B z).2 =
      z.2 * (1 - z.2) * (payoffDiffB B * (z.1 - coexistX B)) := by
    rw [bimatrixReplicatorVec_snd, coexistX_def]
    congr 1
    rw [mul_sub, mul_div_cancel₀ _ hu.ne']
  refine ⟨fun hxb hya ↦ ⟨?_, ?_⟩, fun hxb hya ↦ ⟨?_, ?_⟩,
    fun hxb hya ↦ ⟨?_, ?_⟩, fun hxb hya ↦ ⟨?_, ?_⟩⟩
  · rw [hfst]
    exact mul_neg_of_pos_of_neg (mul_pos hx.1 (by linarith [hb.2]))
      (mul_neg_of_pos_of_neg hp (sub_neg.mpr hya))
  · rw [hsnd]
    exact mul_neg_of_pos_of_neg (mul_pos hy.1 (by linarith [ha.2]))
      (mul_neg_of_pos_of_neg hu (sub_neg.mpr hxb))
  · rw [hfst]
    exact mul_pos (mul_pos hx.1 (by linarith [hb.2])) (mul_pos hp (sub_pos.mpr hya))
  · rw [hsnd]
    exact mul_neg_of_pos_of_neg (mul_pos (by linarith [ha.1]) (sub_pos.mpr hy.2))
      (mul_neg_of_pos_of_neg hu (sub_neg.mpr hxb))
  · rw [hfst]
    exact mul_neg_of_pos_of_neg (mul_pos (by linarith [hb.1]) (sub_pos.mpr hx.2))
      (mul_neg_of_pos_of_neg hp (sub_neg.mpr hya))
  · rw [hsnd]
    exact mul_pos (mul_pos hy.1 (by linarith [ha.2])) (mul_pos hu (sub_pos.mpr hxb))
  · rw [hfst]
    exact mul_pos (mul_pos (by linarith [hb.1]) (sub_pos.mpr hx.2)) (mul_pos hp (sub_pos.mpr hya))
  · rw [hsnd]
    exact mul_pos (mul_pos (by linarith [ha.1]) (sub_pos.mpr hy.2)) (mul_pos hu (sub_pos.mpr hxb))

private def bimatrixJacobian (A B : Matrix (Fin 2) (Fin 2) ℝ) (z : ℝ × ℝ) :
    Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun i j : Fin 2 ↦
    if i = 0 then if j = 0 then (1 - 2 * z.1) * (payoffDiffA A * z.2 - payoffThreshA A)
      else z.1 * (1 - z.1) * payoffDiffA A
    else if j = 0 then z.2 * (1 - z.2) * payoffDiffB B
      else (1 - 2 * z.2) * (payoffDiffB B * z.1 - payoffThreshB B)

private lemma hasFDerivAt_bimatrixReplicatorVec (A B : Matrix (Fin 2) (Fin 2) ℝ) (z : ℝ × ℝ) :
    HasFDerivAt (bimatrixReplicatorVec A B) (ODE.prodMatrixCLM (bimatrixJacobian A B z)) z := by
  have h1 := hasFDerivAt_fst (𝕜 := ℝ) (E := ℝ) (F := ℝ) (p := z)
  have h2 := hasFDerivAt_snd (𝕜 := ℝ) (E := ℝ) (F := ℝ) (p := z)
  have hf1 : HasFDerivAt (fun w : ℝ × ℝ ↦ (bimatrixReplicatorVec A B w).1)
      ((bimatrixJacobian A B z 0 0) • ContinuousLinearMap.fst ℝ ℝ ℝ +
        (bimatrixJacobian A B z 0 1) • ContinuousLinearMap.snd ℝ ℝ ℝ) z := by
    rw [show (fun w : ℝ × ℝ ↦ (bimatrixReplicatorVec A B w).1) =
        fun w ↦ w.1 * (1 - w.1) * (payoffDiffA A * w.2 - payoffThreshA A) by
      funext w; exact bimatrixReplicatorVec_fst A B w]
    exact ((h1.mul ((hasFDerivAt_const (1 : ℝ) z).sub h1)).mul
      ((h2.const_mul (payoffDiffA A)).sub (hasFDerivAt_const (payoffThreshA A) z))).congr_fderiv
      (ContinuousLinearMap.ext fun ⟨dx, dy⟩ ↦ by simp [bimatrixJacobian]; ring)
  have hf2 : HasFDerivAt (fun w : ℝ × ℝ ↦ (bimatrixReplicatorVec A B w).2)
      ((bimatrixJacobian A B z 1 0) • ContinuousLinearMap.fst ℝ ℝ ℝ +
        (bimatrixJacobian A B z 1 1) • ContinuousLinearMap.snd ℝ ℝ ℝ) z := by
    rw [show (fun w : ℝ × ℝ ↦ (bimatrixReplicatorVec A B w).2) =
        fun w ↦ w.2 * (1 - w.2) * (payoffDiffB B * w.1 - payoffThreshB B) by
      funext w; exact bimatrixReplicatorVec_snd A B w]
    exact ((h2.mul ((hasFDerivAt_const (1 : ℝ) z).sub h2)).mul
      ((h1.const_mul (payoffDiffB B)).sub (hasFDerivAt_const (payoffThreshB B) z))).congr_fderiv
      (ContinuousLinearMap.ext fun ⟨dx, dy⟩ ↦ by simp [bimatrixJacobian]; ring)
  simpa only [ODE.prodMatrixCLM_def] using hf1.prodMk hf2

private lemma logistic_escape {r : ℝ} (hr : 0 < r) {δ₀ : ℝ} (hδ₀ : 0 < δ₀) :
    ∃ (T : ℝ) (u : ℝ → ℝ), 0 < T ∧ u 0 < δ₀ ∧ 0 < u 0 ∧ u T = 1 / 2 ∧
      ∀ t, HasDerivAt u (r * u t * (1 - u t)) t := by
  let δ := min (δ₀ / 2) (1 / 4)
  have hδ : 0 < δ := lt_min (half_pos hδ₀) (by norm_num)
  have hδ_lt : δ < 1 / 2 := (min_le_right _ _).trans_lt (by norm_num)
  have h1δ : 0 < 1 - δ := by linarith
  let d : ℝ → ℝ := fun t ↦ δ + (1 - δ) * Real.exp (-r * t)
  have hd_pos : ∀ t, 0 < d t := fun t ↦ add_pos hδ (mul_pos h1δ (Real.exp_pos _))
  let u : ℝ → ℝ := fun t ↦ δ / d t
  let T : ℝ := Real.log ((1 - δ) / δ) / r
  have hratio : 1 < (1 - δ) / δ := (one_lt_div hδ).mpr (by linarith)
  have hT : 0 < T := div_pos (Real.log_pos hratio) hr
  have hu0 : u 0 = δ := by simp [u, d]
  have huT : u T = 1 / 2 := by
    have hexp : Real.exp (-r * T) = δ / (1 - δ) := by
      have harg : -r * T = Real.log (δ / (1 - δ)) := by
        dsimp [T]
        rw [Real.log_div hδ.ne' h1δ.ne', Real.log_div h1δ.ne' hδ.ne']
        field_simp [hr.ne']; ring
      rw [harg, Real.exp_log (div_pos hδ h1δ)]
    dsimp [u, d]; rw [hexp]; field_simp [h1δ.ne', hδ.ne']; ring
  refine ⟨T, u, hT, hu0 ▸ (min_le_left _ _).trans_lt (half_lt_self hδ₀), hu0 ▸ hδ, huT, fun t ↦ ?_⟩
  have hdd : HasDerivAt d ((1 - δ) * (-r * Real.exp (-r * t))) t := by
    have he : HasDerivAt (fun s ↦ Real.exp (-r * s)) (-r * Real.exp (-r * t)) t := by
      simpa [mul_comm] using ((hasDerivAt_id t).const_mul (-r)).exp
    exact ((hasDerivAt_const t δ).fun_add (he.const_mul (1 - δ))).congr_deriv (by ring)
  refine ((hasDerivAt_const t δ).div hdd (hd_pos t).ne').congr_deriv ?_
  have hd0 := (hd_pos t).ne'; dsimp [u, d] at hd0 ⊢; field_simp [hd0]; ring

/-- Coordination / saddle phase-portrait stability theorem: when `0 < payoffDiffA A`,
`0 < payoffDiffB B`, and `(coexistX B, coexistY A) ∈ (0, 1)²`, the corner equilibria `(0, 0)` and
`(1, 1)` are locally asymptotically stable while `(0, 1)`, `(1, 0)`, and the interior saddle point
`(coexistX B, coexistY A)` are Lyapunov unstable. -/
theorem bimatrix_coordination_stability {A B : Matrix (Fin 2) (Fin 2) ℝ}
    (hp : 0 < payoffDiffA A) (hu : 0 < payoffDiffB B)
    (ha : coexistY A ∈ Ioo (0 : ℝ) 1) (hb : coexistX B ∈ Ioo (0 : ℝ) 1) :
    ODE.IsLocallyAsymptoticallyStable (bimatrixReplicatorVec A B) (0, 0) ∧
    ODE.IsLocallyAsymptoticallyStable (bimatrixReplicatorVec A B) (1, 1) ∧
    ¬ ODE.IsLyapunovStable (bimatrixReplicatorVec A B) (0, 1) ∧
    ¬ ODE.IsLyapunovStable (bimatrixReplicatorVec A B) (1, 0) ∧
    ¬ ODE.IsLyapunovStable (bimatrixReplicatorVec A B) (coexistX B, coexistY A) := by
  have hq : 0 < payoffThreshA A := by
    have := (lt_div_iff₀ hp).mp (by simpa [coexistY_def] using ha.1); linarith
  have hpq : 0 < payoffDiffA A - payoffThreshA A := by
    have := (div_lt_one hp).mp (by simpa [coexistY_def] using ha.2); linarith
  have hv : 0 < payoffThreshB B := by
    have := (lt_div_iff₀ hu).mp (by simpa [coexistX_def] using hb.1); linarith
  have huv : 0 < payoffDiffB B - payoffThreshB B := by
    have := (div_lt_one hu).mp (by simpa [coexistX_def] using hb.2); linarith
  have hcd : ContDiff ℝ 1 (bimatrixReplicatorVec A B) := by
    refine ContDiff.prodMk ?_ ?_
    · simp only [bimatrixReplicatorVec_fst]
      exact (contDiff_fst.mul (contDiff_const.sub contDiff_fst)).mul
        ((contDiff_const.mul contDiff_snd).sub contDiff_const)
    · simp only [bimatrixReplicatorVec_snd]
      exact (contDiff_snd.mul (contDiff_const.sub contDiff_snd)).mul
        ((contDiff_const.mul contDiff_fst).sub contDiff_const)
  have hdet_saddle : ∀ {z : ℝ × ℝ}, bimatrixReplicatorVec A B z = (0, 0) →
      (bimatrixJacobian A B z).det < 0 → ¬ ODE.IsLyapunovStable (bimatrixReplicatorVec A B) z :=
    fun {z} hz hdet ↦ ODE.not_isLyapunovStable_of_contDiffAt_det_neg hz hcd.contDiffAt
      (hasFDerivAt_bimatrixReplicatorVec A B z) hdet
  refine ⟨ODE.isLocallyAsymptoticallyStable_of_hasFDerivAt_hurwitz
      (M := bimatrixJacobian A B (0, 0)) (Prod.ext (by simp) (by simp))
      (hasFDerivAt_bimatrixReplicatorVec A B (0, 0))
      (by rw [Matrix.trace_fin_two]; simp [bimatrixJacobian]; linarith)
      (by rw [Matrix.det_fin_two]; simp [bimatrixJacobian]; nlinarith),
    ODE.isLocallyAsymptoticallyStable_of_hasFDerivAt_hurwitz
      (M := bimatrixJacobian A B (1, 1)) (Prod.ext (by simp) (by simp))
      (hasFDerivAt_bimatrixReplicatorVec A B (1, 1))
      (by rw [Matrix.trace_fin_two]; simp [bimatrixJacobian]; linarith)
      (by rw [Matrix.det_fin_two]; simp [bimatrixJacobian]; ring_nf; nlinarith [mul_pos hpq huv]),
    fun hstab ↦ ?_, fun hstab ↦ ?_,
    hdet_saddle (Prod.ext (by simp [coexistY_def, mul_div_cancel₀ _ hp.ne'])
      (by simp [coexistX_def, mul_div_cancel₀ _ hu.ne'])) ?_⟩
  · obtain ⟨δ₀, hδ₀, hs⟩ := (ODE.isLyapunovStable_iff.mp hstab).2 (1 / 2) (by norm_num)
    obtain ⟨T, u, hT, hu0_lt, hu0_pos, huT, hud⟩ := logistic_escape hpq hδ₀
    have hlt := hs T hT.le (fun t ↦ (u t, 1)) ⟨hT.le, rfl, fun _ _ ↦ mem_univ _, fun s _ ↦
      ((hud s).prodMk (hasDerivAt_const s (1 : ℝ))).hasDerivWithinAt.congr_deriv
        (Prod.ext (by simp [bimatrixReplicatorVec_fst]; ring) (by simp))⟩
      (by simp [Prod.norm_def, abs_of_pos hu0_pos, hu0_lt, hδ₀]) T ⟨hT.le, le_rfl⟩
    simp [Prod.norm_def, huT] at hlt
  · obtain ⟨δ₀, hδ₀, hs⟩ := (ODE.isLyapunovStable_iff.mp hstab).2 (1 / 2) (by norm_num)
    obtain ⟨T, u, hT, hu0_lt, hu0_pos, huT, hud⟩ := logistic_escape huv hδ₀
    have hlt := hs T hT.le (fun t ↦ (1, u t)) ⟨hT.le, rfl, fun _ _ ↦ mem_univ _, fun s _ ↦
      ((hasDerivAt_const s (1 : ℝ)).prodMk (hud s)).hasDerivWithinAt.congr_deriv
        (Prod.ext (by simp) (by simp [bimatrixReplicatorVec_snd]; ring))⟩
      (by simp [Prod.norm_def, abs_of_pos hu0_pos, hu0_lt, hδ₀]) T ⟨hT.le, le_rfl⟩
    simp [Prod.norm_def, huT] at hlt
  rw [Matrix.det_fin_two]
  simp only [bimatrixJacobian, Matrix.of_apply, ↓reduceIte, one_ne_zero, coexistY_def,
    coexistX_def, mul_div_cancel₀ _ hp.ne', mul_div_cancel₀ _ hu.ne', sub_self, mul_zero,
    zero_sub]
  have hα : 0 < coexistX B * (1 - coexistX B) * payoffDiffA A :=
    mul_pos (mul_pos hb.1 (sub_pos.mpr hb.2)) hp
  have hβ : 0 < coexistY A * (1 - coexistY A) * payoffDiffB B :=
    mul_pos (mul_pos ha.1 (sub_pos.mpr ha.2)) hu
  rw [coexistX_def] at hα; rw [coexistY_def] at hβ; linarith [mul_pos hα hβ]

/-- Specialization of `bimatrix_coordination_stability` to positive diagonal payoff matrices. -/
theorem pos_diagonal_bimatrix_stability {A B : Matrix (Fin 2) (Fin 2) ℝ}
    (hA01 : A 0 1 = 0) (hA10 : A 1 0 = 0) (hB01 : B 0 1 = 0) (hB10 : B 1 0 = 0)
    (hA00 : 0 < A 0 0) (hA11 : 0 < A 1 1) (hB00 : 0 < B 0 0) (hB11 : 0 < B 1 1) :
    ODE.IsLocallyAsymptoticallyStable (bimatrixReplicatorVec A B) (0, 0) ∧
    ODE.IsLocallyAsymptoticallyStable (bimatrixReplicatorVec A B) (1, 1) ∧
    ¬ ODE.IsLyapunovStable (bimatrixReplicatorVec A B) (0, 1) ∧
    ¬ ODE.IsLyapunovStable (bimatrixReplicatorVec A B) (1, 0) ∧
    ¬ ODE.IsLyapunovStable (bimatrixReplicatorVec A B) (coexistX B, coexistY A) := by
  have h := pos_diagonal_bimatrix_params hA01 hA10 hB01 hB10 hA00 hA11 hB00 hB11
  exact bimatrix_coordination_stability h.1 h.2.1 h.2.2.2.1 h.2.2.2.2.2

/-- Exact entrywise characterization of the oscillatory regime (`coexistY A, coexistX B ∈ (0, 1)`,
`payoffDiffA A < 0`, `0 < payoffDiffB B`). -/
theorem oscillatory_conditions_iff (A B : Matrix (Fin 2) (Fin 2) ℝ) :
    (coexistY A ∈ Ioo (0 : ℝ) 1 ∧ coexistX B ∈ Ioo (0 : ℝ) 1 ∧
      payoffDiffA A < 0 ∧ 0 < payoffDiffB B) ↔
    (A 0 0 < A 1 0 ∧ A 1 1 < A 0 1 ∧ B 0 1 < B 0 0 ∧ B 1 0 < B 1 1) := by
  simp only [mem_Ioo, coexistY_def, coexistX_def, payoffDiffA_def, payoffThreshA_def,
    payoffDiffB_def, payoffThreshB_def]
  constructor
  · rintro ⟨⟨ha0, ha1⟩, ⟨hb0, hb1⟩, hp, hu⟩
    have ha0' : 0 < -(A 1 1 - A 0 1) / -(A 0 0 + A 1 1 - A 0 1 - A 1 0) := by rwa [neg_div_neg_eq]
    have hq := (lt_div_iff₀ (neg_pos.mpr hp)).mp ha0'; have hpq := (div_lt_one_of_neg hp).mp ha1
    have hv := (lt_div_iff₀ hu).mp hb0; have huv := (div_lt_one hu).mp hb1
    exact ⟨by linarith, by linarith, by linarith, by linarith⟩
  · rintro ⟨hA1, hA2, hB1, hB2⟩
    have hp : A 0 0 + A 1 1 - A 0 1 - A 1 0 < 0 := by linarith
    have hu : 0 < B 0 0 + B 1 1 - B 0 1 - B 1 0 := by linarith
    exact ⟨⟨div_pos_of_neg_of_neg (by linarith) hp, (div_lt_one_of_neg hp).mpr (by linarith)⟩,
      ⟨div_pos (by linarith) hu, (div_lt_one hu).mpr (by linarith)⟩, hp, hu⟩

/-- Four-quadrant directional signs of `bimatrixReplicatorVec A B` on `(0, 1)²` in the
oscillatory regime (`payoffDiffA A < 0`, `0 < payoffDiffB B`, and interior coexistence
`(coexistX B, coexistY A) ∈ (0, 1)²`). -/
theorem bimatrix_oscillatory_quadrant_signs {A B : Matrix (Fin 2) (Fin 2) ℝ}
    (hp : payoffDiffA A < 0) (hu : 0 < payoffDiffB B)
    (ha : coexistY A ∈ Ioo (0 : ℝ) 1) (hb : coexistX B ∈ Ioo (0 : ℝ) 1)
    {z : ℝ × ℝ} (hx : z.1 ∈ Ioo (0 : ℝ) 1) (hy : z.2 ∈ Ioo (0 : ℝ) 1) :
    (z.1 < coexistX B → coexistY A < z.2 →
      (bimatrixReplicatorVec A B z).1 < 0 ∧ (bimatrixReplicatorVec A B z).2 < 0) ∧
    (z.1 < coexistX B → z.2 < coexistY A →
      0 < (bimatrixReplicatorVec A B z).1 ∧ (bimatrixReplicatorVec A B z).2 < 0) ∧
    (coexistX B < z.1 → z.2 < coexistY A →
      0 < (bimatrixReplicatorVec A B z).1 ∧ 0 < (bimatrixReplicatorVec A B z).2) ∧
    (coexistX B < z.1 → coexistY A < z.2 →
      (bimatrixReplicatorVec A B z).1 < 0 ∧ 0 < (bimatrixReplicatorVec A B z).2) := by
  have hfst : (bimatrixReplicatorVec A B z).1 =
      z.1 * (1 - z.1) * (payoffDiffA A * (z.2 - coexistY A)) := by
    rw [bimatrixReplicatorVec_fst, coexistY_def]
    congr 1
    rw [mul_sub, mul_div_cancel₀ _ hp.ne]
  have hsnd : (bimatrixReplicatorVec A B z).2 =
      z.2 * (1 - z.2) * (payoffDiffB B * (z.1 - coexistX B)) := by
    rw [bimatrixReplicatorVec_snd, coexistX_def]
    congr 1
    rw [mul_sub, mul_div_cancel₀ _ hu.ne']
  refine ⟨fun hxb hya ↦ ⟨?_, ?_⟩, fun hxb hya ↦ ⟨?_, ?_⟩,
    fun hxb hya ↦ ⟨?_, ?_⟩, fun hxb hya ↦ ⟨?_, ?_⟩⟩
  · rw [hfst]
    exact mul_neg_of_pos_of_neg (mul_pos hx.1 (by linarith [hb.2]))
      (mul_neg_of_neg_of_pos hp (sub_pos.mpr hya))
  · rw [hsnd]
    exact mul_neg_of_pos_of_neg (mul_pos (by linarith [ha.1]) (sub_pos.mpr hy.2))
      (mul_neg_of_pos_of_neg hu (sub_neg.mpr hxb))
  · rw [hfst]
    exact mul_pos (mul_pos hx.1 (by linarith [hb.2])) (mul_pos_of_neg_of_neg hp (sub_neg.mpr hya))
  · rw [hsnd]
    exact mul_neg_of_pos_of_neg (mul_pos hy.1 (by linarith [ha.2]))
      (mul_neg_of_pos_of_neg hu (sub_neg.mpr hxb))
  · rw [hfst]
    exact mul_pos (mul_pos (by linarith [hb.1]) (sub_pos.mpr hx.2))
      (mul_pos_of_neg_of_neg hp (sub_neg.mpr hya))
  · rw [hsnd]
    exact mul_pos (mul_pos hy.1 (by linarith [ha.2])) (mul_pos hu (sub_pos.mpr hxb))
  · rw [hfst]
    exact mul_neg_of_pos_of_neg (mul_pos (by linarith [hb.1]) (sub_pos.mpr hx.2))
      (mul_neg_of_neg_of_pos hp (sub_pos.mpr hya))
  · rw [hsnd]
    exact mul_pos (mul_pos (by linarith [ha.1]) (sub_pos.mpr hy.2)) (mul_pos hu (sub_pos.mpr hxb))

/-- Under the oscillatory payoff conditions, the linearization of `bimatrixReplicatorVec A B` at
`(coexistX B, coexistY A)` has trace `0`, strictly positive determinant `-(α * β)`, and purely
imaginary characteristic roots `± i √(-(α * β))`. -/
theorem oscillatory_coexist_linear_center {A B : Matrix (Fin 2) (Fin 2) ℝ}
    (ha : coexistY A ∈ Ioo (0 : ℝ) 1) (hb : coexistX B ∈ Ioo (0 : ℝ) 1)
    (hp : payoffDiffA A < 0) (hu : 0 < payoffDiffB B) :
    let α : ℝ := coexistX B * (1 - coexistX B) * payoffDiffA A
    let β : ℝ := coexistY A * (1 - coexistY A) * payoffDiffB B
    let M : Matrix (Fin 2) (Fin 2) ℝ :=
      Matrix.of fun i j : Fin 2 ↦
        if i = 0 then (if j = 0 then 0 else α) else (if j = 0 then β else 0)
    HasFDerivAt (bimatrixReplicatorVec A B) (ODE.prodMatrixCLM M) (coexistX B, coexistY A) ∧
    M.trace = 0 ∧ M.det = -(α * β) ∧ 0 < M.det ∧
    ∀ μ : ℂ, (M.map Complex.ofReal).charpoly.eval μ = 0 ↔
      μ = Complex.I * ↑(Real.sqrt (-(α * β))) ∨ μ = -(Complex.I * ↑(Real.sqrt (-(α * β)))) := by
  intro α β M
  have hM_eq : M = bimatrixJacobian A B (coexistX B, coexistY A) := by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [M, bimatrixJacobian, α, β, coexistY_def, coexistX_def,
        mul_div_cancel₀ _ hp.ne, mul_div_cancel₀ _ hu.ne']
  have hdet_pos : 0 < -(α * β) := by
    have hα : α < 0 := mul_neg_of_pos_of_neg (mul_pos hb.1 (sub_pos.mpr hb.2)) hp
    have hβ : 0 < β := mul_pos (mul_pos ha.1 (sub_pos.mpr ha.2)) hu
    nlinarith
  have hdet : M.det = -(α * β) := by rw [Matrix.det_fin_two]; simp [M]
  refine ⟨hM_eq ▸ hasFDerivAt_bimatrixReplicatorVec A B (coexistX B, coexistY A),
    by rw [Matrix.trace_fin_two]; simp [M], hdet, hdet ▸ hdet_pos, fun μ ↦ ?_⟩
  rw [ODE.isPlanarCharRoot_iff_charpoly, ODE.isPlanarCharRoot_iff]
  simp only [M, Matrix.of_apply, ↓reduceIte, one_ne_zero, add_zero, zero_mul,
    Complex.ofReal_zero, sub_zero, zero_sub]
  let r₀ : ℂ := Complex.I * ↑(Real.sqrt (-(α * β)))
  have hsq : r₀ ^ 2 = ((α * β : ℝ) : ℂ) := by
    dsimp only [r₀]
    rw [mul_pow, Complex.I_sq, ← Complex.ofReal_pow, Real.sq_sqrt hdet_pos.le]; simp
  rw [show ((-(α * β) : ℝ) : ℂ) = -(r₀ ^ 2) by rw [hsq, Complex.ofReal_neg],
    show μ ^ 2 + -(r₀ ^ 2) = (μ - r₀) * (μ + r₀) by ring,
    mul_eq_zero, sub_eq_zero, add_eq_zero_iff_eq_neg]

private lemma scalarKlPot_strict_bounds {c₁ c₂ zStar r : ℝ} (hc₁ : 0 < c₁) (hc₂ : 0 < c₂)
    (hzStar_eq : zStar = c₁ / (c₁ + c₂))
    (hr : 0 < r) (hlo : 0 < zStar - r) (hhi : zStar + r < 1) :
    let φ : ℝ → ℝ := fun z ↦ -(c₁ * Real.log z + c₂ * Real.log (1 - z))
    let m : ℝ := min (φ (zStar - r) - φ zStar) (φ (zStar + r) - φ zStar)
    0 < m ∧ (∀ z ∈ Ioo (0 : ℝ) 1, 0 ≤ φ z - φ zStar) ∧
      (∀ z ∈ Ioo (0 : ℝ) 1, |z - zStar| = r → m ≤ φ z - φ zStar) := by
  intro φ m; have hsum : 0 < c₁ + c₂ := by linarith
  have hzStar : zStar ∈ Ioo (0 : ℝ) 1 :=
    hzStar_eq ▸ ⟨div_pos hc₁ hsum, (div_lt_one hsum).mpr (by linarith)⟩
  have hφ_deriv : ∀ z ∈ Ioo (0 : ℝ) 1,
      HasDerivAt φ (((c₁ + c₂) * z - c₁) / (z * (1 - z))) z := fun z hz ↦ by
    have h1 : HasDerivAt (fun w ↦ c₁ * Real.log w) (c₁ * (1 / z)) z :=
      ((hasDerivAt_id z).log hz.1.ne').const_mul c₁
    have h2 : HasDerivAt (fun w ↦ c₂ * Real.log (1 - w)) (c₂ * ((0 - 1) / (1 - z))) z :=
      (((hasDerivAt_const z (1 : ℝ)).sub (hasDerivAt_id z)).log
        (sub_pos.mpr hz.2).ne').const_mul c₂
    refine ((h1.add h2).neg : HasDerivAt φ _ z).congr_deriv ?_
    have := (sub_pos.mpr hz.2).ne'; have := hz.1.ne'; field_simp; ring
  have hφ_cont : ContinuousOn φ (Ioo 0 1) := fun z hz ↦
    (hφ_deriv z hz).continuousAt.continuousWithinAt
  have hanti : StrictAntiOn φ (Ioc 0 zStar) := strictAntiOn_of_deriv_neg (convex_Ioc 0 zStar)
    (hφ_cont.mono fun z hz ↦ ⟨hz.1, hz.2.trans_lt hzStar.2⟩) fun z hz ↦ by
      rw [interior_Ioc] at hz; rw [(hφ_deriv z ⟨hz.1, hz.2.trans hzStar.2⟩).deriv]
      exact div_neg_of_neg_of_pos (by linarith [(lt_div_iff₀ hsum).mp (hzStar_eq ▸ hz.2)])
        (mul_pos hz.1 (sub_pos.mpr (hz.2.trans hzStar.2)))
  have hmono : StrictMonoOn φ (Ico zStar 1) := strictMonoOn_of_deriv_pos (convex_Ico zStar 1)
    (hφ_cont.mono fun z hz ↦ ⟨hzStar.1.trans_le hz.1, hz.2⟩) fun z hz ↦ by
      rw [interior_Ico] at hz; rw [(hφ_deriv z ⟨hzStar.1.trans hz.1, hz.2⟩).deriv]
      exact div_pos (by linarith [(div_lt_iff₀ hsum).mp (hzStar_eq ▸ hz.1)])
        (mul_pos (hzStar.1.trans hz.1) (sub_pos.mpr hz.2))
  refine ⟨lt_min (sub_pos.mpr (hanti ⟨hlo, by linarith⟩ ⟨hzStar.1, le_rfl⟩ (by linarith)))
    (sub_pos.mpr (hmono ⟨le_rfl, hzStar.2⟩ ⟨by linarith, hhi⟩ (by linarith))),
    fun z hz ↦ ?_, fun z _ habs ↦ ?_⟩
  · rcases lt_trichotomy z zStar with hlt | rfl | hgt
    · exact (sub_pos.mpr (hanti ⟨hz.1, hlt.le⟩ ⟨hzStar.1, le_rfl⟩ hlt)).le
    · simp
    · exact (sub_pos.mpr (hmono ⟨le_rfl, hzStar.2⟩ ⟨hgt.le, hz.2⟩ hgt)).le
  · rcases (abs_eq hr.le).mp habs with hpos | hneg
    · rw [show z = zStar + r by linarith]; exact min_le_right _ _
    · rw [show z = zStar - r by linarith]; exact min_le_left _ _

/-- Genuine nonlinear Lyapunov stability of the coexistence center `(coexistX B, coexistY A)`
under the oscillatory payoff conditions, proved via `logMotionConst`. -/
theorem oscillatory_coexist_isLyapunovStable {A B : Matrix (Fin 2) (Fin 2) ℝ}
    (ha : coexistY A ∈ Ioo (0 : ℝ) 1) (hb : coexistX B ∈ Ioo (0 : ℝ) 1)
    (hp : payoffDiffA A < 0) (hu : 0 < payoffDiffB B) :
    ODE.IsLyapunovStable (bimatrixReplicatorVec A B) (coexistX B, coexistY A) := by
  let xStar := coexistX B; let yStar := coexistY A
  let p := payoffDiffA A; let q := payoffThreshA A
  let u := payoffDiffB B; let v := payoffThreshB B
  have hv_pos : 0 < v := by
    have := (lt_div_iff₀ hu).mp (by simpa [v, u, coexistX_def] using hb.1); linarith
  have huv_pos : 0 < u - v := by
    have := (div_lt_one hu).mp (by simpa [v, u, coexistX_def] using hb.2); linarith
  have hnq_pos : 0 < -q := by
    have ha0 : 0 < (-q) / (-p) := by rw [neg_div_neg_eq]; simpa [q, p, coexistY_def] using ha.1
    have := (lt_div_iff₀ (neg_pos.mpr hp)).mp ha0; linarith
  have hqp_pos : 0 < q - p := by
    have := (div_lt_one_of_neg hp).mp (by simpa [q, p, coexistY_def] using ha.2); linarith
  have hxStar_eq : xStar = v / (v + (u - v)) := by simp [xStar, coexistX_def, u, v]
  have hyStar_eq : yStar = (-q) / ((-q) + (q - p)) := by
    rw [show yStar = q / p from coexistY_def A, eq_div_iff (by linarith : (-q) + (q - p) ≠ 0)]
    have : p ≠ 0 := hp.ne; field_simp; ring
  refine ⟨Prod.ext (by simp [coexistY_def, mul_div_cancel₀ _ hp.ne])
    (by simp [coexistX_def, mul_div_cancel₀ _ hu.ne']), fun ε hε ↦ ?_⟩
  have hd_pos : 0 < min (min xStar (1 - xStar)) (min yStar (1 - yStar)) :=
    lt_min (lt_min hb.1 (sub_pos.mpr hb.2)) (lt_min ha.1 (sub_pos.mpr ha.2))
  let r : ℝ := min (ε / 2) (min (min xStar (1 - xStar)) (min yStar (1 - yStar)) / 2)
  have hr_pos : 0 < r := lt_min (half_pos hε) (half_pos hd_pos)
  have hr_x : r < min xStar (1 - xStar) :=
    (min_le_right _ _).trans_lt ((half_lt_self hd_pos).trans_le (min_le_left _ _))
  have hr_y : r < min yStar (1 - yStar) :=
    (min_le_right _ _).trans_lt ((half_lt_self hd_pos).trans_le (min_le_right _ _))
  have h1 := scalarKlPot_strict_bounds hv_pos huv_pos hxStar_eq hr_pos
    (by linarith [(lt_min_iff.mp hr_x).1]) (by linarith [(lt_min_iff.mp hr_x).2])
  have h2 := scalarKlPot_strict_bounds hnq_pos hqp_pos hyStar_eq hr_pos
    (by linarith [(lt_min_iff.mp hr_y).1]) (by linarith [(lt_min_iff.mp hr_y).2])
  let φ₁ : ℝ → ℝ := fun x ↦ -(v * Real.log x + (u - v) * Real.log (1 - x))
  let φ₂ : ℝ → ℝ := fun y ↦ -((-q) * Real.log y + (q - p) * Real.log (1 - y))
  let m₁ := min (φ₁ (xStar - r) - φ₁ xStar) (φ₁ (xStar + r) - φ₁ xStar)
  let m₂ := min (φ₂ (yStar - r) - φ₂ yStar) (φ₂ (yStar + r) - φ₂ yStar)
  let L : ℝ × ℝ → ℝ := fun z ↦ logMotionConst p q u v xStar yStar - logMotionConst p q u v z.1 z.2
  have hL_cont : ContinuousAt L (xStar, yStar) := continuousAt_const.sub
    ((((continuousAt_const.mul (continuous_fst.continuousAt.log hb.1.ne')).add
      (continuousAt_const.mul ((continuousAt_const.sub continuous_fst.continuousAt).log
        (sub_pos.mpr hb.2).ne'))).sub
      (continuousAt_const.mul (continuous_snd.continuousAt.log ha.1.ne'))).add
      (continuousAt_const.mul ((continuousAt_const.sub continuous_snd.continuousAt).log
        (sub_pos.mpr ha.2).ne')))
  obtain ⟨δ₁, hδ₁_pos, hδ₁⟩ := Metric.continuousAt_iff.mp hL_cont (min m₁ m₂) (lt_min h1.1 h2.1)
  refine ⟨min δ₁ r, lt_min hδ₁_pos hr_pos, fun T hT γ hγ hinit t ht ↦ ?_⟩
  suffices hlt_r : ‖γ t - (xStar, yStar)‖ < r from
    hlt_r.trans ((min_le_left _ _).trans_lt (half_lt_self hε))
  by_contra hge_r; push Not at hge_r
  let S : Set ℝ := Icc 0 T ∩ (fun s ↦ ‖γ s - (xStar, yStar)‖) ⁻¹' Ici r
  have hnorm_cont : ContinuousOn (fun s ↦ ‖γ s - (xStar, yStar)‖) (Icc 0 T) :=
    (hγ.continuousOn.sub continuousOn_const).norm
  have hS_bdd : BddBelow S := ⟨0, fun s hs ↦ hs.1.1⟩
  let tStar : ℝ := sInf S
  have htStar : tStar ∈ S :=
    (hnorm_cont.preimage_isClosed_of_isClosed isClosed_Icc isClosed_Ici).csInf_mem
      ⟨t, ht, hge_r⟩ hS_bdd
  have hle_r : ∀ s ∈ Icc 0 tStar, ‖γ s - (xStar, yStar)‖ ≤ r := fun s hs ↦ by
    rcases eq_or_lt_of_le hs.2 with rfl | hlt
    · by_contra hgt; push Not at hgt
      obtain ⟨c, hc, hfc⟩ := intermediate_value_Icc htStar.1.1
        (hnorm_cont.mono (Icc_subset_Icc_right htStar.1.2))
        ⟨(hinit.trans_le (min_le_right _ _)).le, hgt.le⟩
      have hct : c < tStar := lt_of_le_of_ne hc.2 fun heq ↦ by linarith [heq ▸ hfc]
      linarith [csInf_le hS_bdd ⟨⟨hc.1, hc.2.trans htStar.1.2⟩, hfc.ge⟩]
    · by_contra hgt; push Not at hgt
      linarith [csInf_le hS_bdd ⟨⟨hs.1, hs.2.trans htStar.1.2⟩, hgt.le⟩]
  have hmem_box : ∀ s ∈ Icc 0 tStar, γ s ∈ Ioo (0 : ℝ) 1 ×ˢ Ioo (0 : ℝ) 1 := fun s hs ↦ by
    have hx_abs : |(γ s).1 - xStar| ≤ r := by
      simpa [Prod.norm_def, Real.norm_eq_abs] using (le_max_left _ _).trans (hle_r s hs)
    have hy_abs : |(γ s).2 - yStar| ≤ r := by
      simpa [Prod.norm_def, Real.norm_eq_abs] using (le_max_right _ _).trans (hle_r s hs)
    exact ⟨⟨by linarith [(abs_le.mp hx_abs).1, (lt_min_iff.mp hr_x).1],
      by linarith [(abs_le.mp hx_abs).2, (lt_min_iff.mp hr_x).2]⟩,
      ⟨by linarith [(abs_le.mp hy_abs).1, (lt_min_iff.mp hr_y).1],
      by linarith [(abs_le.mp hy_abs).2, (lt_min_iff.mp hr_y).2]⟩⟩
  have hL_eq : L (γ tStar) = L (γ 0) := by
    have hconst := logMotionConst_const_on_convex (convex_Icc 0 tStar)
      (hγ.continuousOn.mono (Icc_subset_Icc_right htStar.1.2)) hmem_box
      (fun s hs ↦ (hγ.restrict_Icc htStar.1.1 htStar.1.2).hasDerivAt
        (by rwa [interior_Icc] at hs)) ⟨htStar.1.1, le_rfl⟩ ⟨le_rfl, htStar.1.1⟩
    simp only [L, p, q, u, v, hconst]
  have hL_lt_m : L (γ 0) < min m₁ m₂ := by
    have hLdist := hδ₁ (by rw [dist_eq_norm]; exact hinit.trans_le (min_le_left _ _))
    rw [show L (xStar, yStar) = 0 from sub_self _, Real.dist_eq, sub_zero] at hLdist
    exact (le_abs_self _).trans_lt hLdist
  have hmax : max |(γ tStar).1 - xStar| |(γ tStar).2 - yStar| = r := by
    simpa [Prod.norm_def, Real.norm_eq_abs] using
      le_antisymm (hle_r tStar ⟨htStar.1.1, le_rfl⟩) htStar.2
  have hmemStar := hmem_box tStar ⟨htStar.1.1, le_rfl⟩
  have hL_ge_m : min m₁ m₂ ≤ L (γ tStar) := by
    rw [show L (γ tStar) = (φ₁ (γ tStar).1 - φ₁ xStar) + (φ₂ (γ tStar).2 - φ₂ yStar) by
      simp only [L, φ₁, φ₂, logMotionConst_apply]; ring]
    rcases max_eq_iff.mp hmax with ⟨hx_eq, _⟩ | ⟨hy_eq, _⟩
    · linarith [h1.2.2 (γ tStar).1 hmemStar.1 hx_eq, h2.2.1 (γ tStar).2 hmemStar.2,
        min_le_left m₁ m₂]
    · linarith [h2.2.2 (γ tStar).2 hmemStar.2 hy_eq, h1.2.1 (γ tStar).1 hmemStar.1,
        min_le_right m₁ m₂]
  linarith

end Papers.arxiv_2208_13306
