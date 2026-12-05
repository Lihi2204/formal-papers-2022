module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Venus Pasandi, Hamid Sadeghian, Mehdi Keshmiri, and Daniele Pucci, "An Integrated Programmable
CPG with Bounded Output", arXiv:2204.07766 (v1), https://arxiv.org/abs/2204.07766 (DOI:
10.1109/TAC.2022.3166715). Original paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied. See
README.md. -/

public import Mathlib.LinearAlgebra.Matrix.IsDiag
public import Papers.arxiv_2204_07766.ProgrammableOscillator

import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# Bounded Output Oscillator Kinematics & Jacobians (`arXiv:2204.07766v1`, Section 6)

This module formalizes the output map, output constraint set $\mathcal{Q}$, hyperbolic state
transformation $(\boldsymbol{g}_p, \boldsymbol{g}_v)$, and diagonal Jacobian matrices
$J_{\boldsymbol{q}}$ (Remarks 2–3) for the bounded output programmable oscillator.

## Main declarations

* Output and target maps: `bmdvoYAvg`, `bmdvoDeltaY`, `bmdvoOutput`, `bmdvoOutputRate`,
  `inOutputConstraintSet`, `IsCurveInQ`, `IsTrajectoryInQ`, `IsForwardOutputInQ`,
  `bmdvoDesiredPos`, `bmdvoDesiredVel`, `bmdvoTarget`, `bmdvo_output_always_in_Q`,
  `bmdvoOutput_bmdvoDesiredPos`, `bmdvoOutputRate_bmdvoDesiredVel`, `periodic_bmdvoTarget`.
* Diagonal Jacobians (Remarks 2–3): `bmdvoJacDiag`, `bmdvoJacInvDiag`, `diagVec_posSemidef`,
  `diagVec_posDef`, `bmdvoJacDiag_posSemidef`, `bmdvoJacDiag_posDef`, `bmdvoJacDiag_mul_inv`,
  `bmdvoJacInvDiag_mul`, `matMulVec_bmdvoJacDiag_inv`, `bmdvoJacDiag_desiredPos_posDef`,
  `bmdvoJacDiag_desiredVel_posDef`, `bmdvoJacDiag_state_posDef`.

## Source correspondence

* Section 6, Eqs. (11)–(14), (16), (19),
  Remarks 2–3.

## Formalization Notes

None in the output transformation and diagonal Jacobian definitions.
-/

@[expose] public section

namespace Papers.arxiv_2204_07766

open Filter MeasureTheory Set Topology
open scoped Matrix NNReal RealInnerProductSpace

private lemma one_sub_tanh_sq_pos (x : ℝ) : 0 < 1 - Real.tanh x ^ 2 := by
  have h1 := Real.neg_one_lt_tanh x
  have h2 := Real.tanh_lt_one x
  nlinarith

section OutputAndTransform

/-- Midpoint vector $\boldsymbol{y}_{avg} = \frac{1}{2}(\boldsymbol{y}_{max} +
\boldsymbol{y}_{min}) \in \mathbb{R}^n$. -/
noncomputable def bmdvoYAvg {n : ℕ} (yMin yMax : EuclideanSpace ℝ (Fin n)) :
    EuclideanSpace ℝ (Fin n) :=
  (1 / 2 : ℝ) • (yMax + yMin)

/-- Definitional equation for `bmdvoYAvg`. -/
lemma bmdvoYAvg_def {n : ℕ} (yMin yMax : EuclideanSpace ℝ (Fin n)) :
    bmdvoYAvg yMin yMax = (1 / 2 : ℝ) • (yMax + yMin) := rfl

@[simp]
lemma bmdvoYAvg_apply {n : ℕ} (yMin yMax : EuclideanSpace ℝ (Fin n)) (i : Fin n) :
    bmdvoYAvg yMin yMax i = (1 / 2 : ℝ) * (yMax i + yMin i) := rfl

/-- Half-range vector $\delta_{\boldsymbol{y}} = \frac{1}{2}(\boldsymbol{y}_{max} -
\boldsymbol{y}_{min}) \in \mathbb{R}^n$. -/
noncomputable def bmdvoDeltaY {n : ℕ} (yMin yMax : EuclideanSpace ℝ (Fin n)) :
    EuclideanSpace ℝ (Fin n) :=
  (1 / 2 : ℝ) • (yMax - yMin)

/-- Definitional equation for `bmdvoDeltaY`. -/
lemma bmdvoDeltaY_def {n : ℕ} (yMin yMax : EuclideanSpace ℝ (Fin n)) :
    bmdvoDeltaY yMin yMax = (1 / 2 : ℝ) • (yMax - yMin) := rfl

@[simp]
lemma bmdvoDeltaY_apply {n : ℕ} (yMin yMax : EuclideanSpace ℝ (Fin n)) (i : Fin n) :
    bmdvoDeltaY yMin yMax i = (1 / 2 : ℝ) * (yMax i - yMin i) := rfl

/-- Positivity of each component of $\delta_{\boldsymbol{y}}$ when
$\boldsymbol{y}_{min} < \boldsymbol{y}_{max}$. -/
theorem bmdvoDeltaY_pos {n : ℕ} {yMin yMax : EuclideanSpace ℝ (Fin n)}
    (hy : ∀ i, yMin i < yMax i) (i : Fin n) :
    0 < bmdvoDeltaY yMin yMax i := by
  simp only [bmdvoDeltaY_apply]
  linarith [hy i]

lemma bmdvoYAvg_sub_bmdvoDeltaY {n : ℕ} (yMin yMax : EuclideanSpace ℝ (Fin n)) (i : Fin n) :
    bmdvoYAvg yMin yMax i - bmdvoDeltaY yMin yMax i = yMin i := by
  simp only [bmdvoYAvg_apply, bmdvoDeltaY_apply]
  ring

lemma bmdvoYAvg_add_bmdvoDeltaY {n : ℕ} (yMin yMax : EuclideanSpace ℝ (Fin n)) (i : Fin n) :
    bmdvoYAvg yMin yMax i + bmdvoDeltaY yMin yMax i = yMax i := by
  simp only [bmdvoYAvg_apply, bmdvoDeltaY_apply]
  ring

/-- Bounded oscillator output $\boldsymbol{y} = \boldsymbol{y}_{avg} +
\breve{\delta}_{\boldsymbol{y}} \tanh(\boldsymbol{s}_1)$. -/
noncomputable def bmdvoOutput {n : ℕ} (yMin yMax s₁ : EuclideanSpace ℝ (Fin n)) :
    EuclideanSpace ℝ (Fin n) :=
  bmdvoYAvg yMin yMax + matMulVec (diagVec (bmdvoDeltaY yMin yMax)) (vecTanh s₁)

/-- Definitional equation for `bmdvoOutput`. -/
lemma bmdvoOutput_def {n : ℕ} (yMin yMax s₁ : EuclideanSpace ℝ (Fin n)) :
    bmdvoOutput yMin yMax s₁ =
      bmdvoYAvg yMin yMax + matMulVec (diagVec (bmdvoDeltaY yMin yMax)) (vecTanh s₁) := rfl

@[simp]
lemma bmdvoOutput_apply {n : ℕ} (yMin yMax s₁ : EuclideanSpace ℝ (Fin n)) (i : Fin n) :
    bmdvoOutput yMin yMax s₁ i =
      bmdvoYAvg yMin yMax i + bmdvoDeltaY yMin yMax i * Real.tanh (s₁ i) := by
  simp [bmdvoOutput_def]

/-- Bounded oscillator output rate $\dot{\boldsymbol{y}} =
\breve{\delta}_{\dot{\boldsymbol{y}}} \tanh(\boldsymbol{s}_2)$. -/
noncomputable def bmdvoOutputRate {n : ℕ} (dyMax s₂ : EuclideanSpace ℝ (Fin n)) :
    EuclideanSpace ℝ (Fin n) :=
  matMulVec (diagVec dyMax) (vecTanh s₂)

/-- Definitional equation for `bmdvoOutputRate`. -/
lemma bmdvoOutputRate_def {n : ℕ} (dyMax s₂ : EuclideanSpace ℝ (Fin n)) :
    bmdvoOutputRate dyMax s₂ = matMulVec (diagVec dyMax) (vecTanh s₂) := rfl

@[simp]
lemma bmdvoOutputRate_apply {n : ℕ} (dyMax s₂ : EuclideanSpace ℝ (Fin n)) (i : Fin n) :
    bmdvoOutputRate dyMax s₂ i = dyMax i * Real.tanh (s₂ i) := by
  simp [bmdvoOutputRate_def]

/-- Membership of $(\boldsymbol{y}, \dot{\boldsymbol{y}})$ in the output constraint set
$\mathcal{Q} = \{\boldsymbol{y} \in \mathbb{R}^n : \boldsymbol{y}_{min} < \boldsymbol{y} <
\boldsymbol{y}_{max},\; |\dot{\boldsymbol{y}}| < \delta_{\dot{\boldsymbol{y}}}\}$. -/
def inOutputConstraintSet {n : ℕ} (yMin yMax dyMax y dy : EuclideanSpace ℝ (Fin n)) : Prop :=
  (∀ i, yMin i < y i ∧ y i < yMax i) ∧ (∀ i, |dy i| < dyMax i)

/-- Definitional equation for `inOutputConstraintSet`. -/
lemma inOutputConstraintSet_def {n : ℕ} (yMin yMax dyMax y dy : EuclideanSpace ℝ (Fin n)) :
    inOutputConstraintSet yMin yMax dyMax y dy ↔
      (∀ i, yMin i < y i ∧ y i < yMax i) ∧ (∀ i, |dy i| < dyMax i) := Iff.rfl

@[simp]
lemma inOutputConstraintSet_iff {n : ℕ} (yMin yMax dyMax y dy : EuclideanSpace ℝ (Fin n)) :
    inOutputConstraintSet yMin yMax dyMax y dy ↔
      (∀ i, yMin i < y i ∧ y i < yMax i) ∧ (∀ i, |dy i| < dyMax i) := Iff.rfl

/-- Desired curve condition $\boldsymbol{f}(\varphi) \in \mathcal{Q}$ for all $\varphi \in
\mathbb{R}$. -/
def IsCurveInQ {n : ℕ} (yMin yMax dyMax : EuclideanSpace ℝ (Fin n))
    (f : ℝ → EuclideanSpace ℝ (Fin n)) : Prop :=
  ∀ φ : ℝ, inOutputConstraintSet yMin yMax dyMax (f φ) (deriv f φ)

/-- Definitional equation for `IsCurveInQ`. -/
lemma isCurveInQ_def {n : ℕ} (yMin yMax dyMax : EuclideanSpace ℝ (Fin n))
    (f : ℝ → EuclideanSpace ℝ (Fin n)) :
    IsCurveInQ yMin yMax dyMax f ↔
      ∀ φ : ℝ, inOutputConstraintSet yMin yMax dyMax (f φ) (deriv f φ) := Iff.rfl

@[simp]
lemma isCurveInQ_iff {n : ℕ} (yMin yMax dyMax : EuclideanSpace ℝ (Fin n))
    (f : ℝ → EuclideanSpace ℝ (Fin n)) :
    IsCurveInQ yMin yMax dyMax f ↔
      ∀ φ : ℝ, inOutputConstraintSet yMin yMax dyMax (f φ) (deriv f φ) := Iff.rfl

/-- Output trajectory constraint condition $\boldsymbol{y}(t) \in \mathcal{Q}$ for $t \ge t_0$. -/
def IsTrajectoryInQ {n : ℕ} (yMin yMax dyMax : EuclideanSpace ℝ (Fin n))
    (y : ℝ → EuclideanSpace ℝ (Fin n)) (t₀ : ℝ) : Prop :=
  ∀ t ≥ t₀, inOutputConstraintSet yMin yMax dyMax (y t) (deriv y t)

/-- Definitional equation for `IsTrajectoryInQ`. -/
lemma isTrajectoryInQ_def {n : ℕ} (yMin yMax dyMax : EuclideanSpace ℝ (Fin n))
    (y : ℝ → EuclideanSpace ℝ (Fin n)) (t₀ : ℝ) :
    IsTrajectoryInQ yMin yMax dyMax y t₀ ↔
      ∀ t ≥ t₀, inOutputConstraintSet yMin yMax dyMax (y t) (deriv y t) := Iff.rfl

/-- Forward output-rate constraint predicate on $[t_0, \infty)$ for a pair $(\boldsymbol{y},
\dot{\boldsymbol{y}})$ with right-derivative $\dot{\boldsymbol{y}}$ on $[t_0, \infty)$. -/
def IsForwardOutputInQ {n : ℕ} (yMin yMax dyMax : EuclideanSpace ℝ (Fin n))
    (y dy : ℝ → EuclideanSpace ℝ (Fin n)) (t₀ : ℝ) : Prop :=
  (∀ t ≥ t₀, HasDerivWithinAt y (dy t) (Ici t₀) t) ∧
    ∀ t ≥ t₀, inOutputConstraintSet yMin yMax dyMax (y t) (dy t)

/-- Definitional equation for `IsForwardOutputInQ`. -/
lemma isForwardOutputInQ_def {n : ℕ} (yMin yMax dyMax : EuclideanSpace ℝ (Fin n))
    (y dy : ℝ → EuclideanSpace ℝ (Fin n)) (t₀ : ℝ) :
    IsForwardOutputInQ yMin yMax dyMax y dy t₀ ↔
      (∀ t ≥ t₀, HasDerivWithinAt y (dy t) (Ici t₀) t) ∧
        ∀ t ≥ t₀, inOutputConstraintSet yMin yMax dyMax (y t) (dy t) := Iff.rfl

/-- For arbitrary finite shape states $\boldsymbol{s}_1, \boldsymbol{s}_2 \in \mathbb{R}^n$, the
output pair $(\boldsymbol{y}, \dot{\boldsymbol{y}})$ lies strictly inside $\mathcal{Q}$. -/
theorem bmdvo_output_always_in_Q {n : ℕ} {yMin yMax dyMax : EuclideanSpace ℝ (Fin n)}
    (hy : ∀ i, yMin i < yMax i) (hdy : ∀ i, 0 < dyMax i)
    (s₁ s₂ : EuclideanSpace ℝ (Fin n)) :
    inOutputConstraintSet yMin yMax dyMax
      (bmdvoOutput yMin yMax s₁) (bmdvoOutputRate dyMax s₂) := by
  refine ⟨fun i ↦ ?_, fun i ↦ ?_⟩
  · have hδ := bmdvoDeltaY_pos hy i
    have ht1 := Real.neg_one_lt_tanh (s₁ i)
    have ht2 := Real.tanh_lt_one (s₁ i)
    have hlo : yMin i < bmdvoOutput yMin yMax s₁ i := by
      rw [bmdvoOutput_apply, ← bmdvoYAvg_sub_bmdvoDeltaY yMin yMax i]
      nlinarith
    have hhi : bmdvoOutput yMin yMax s₁ i < yMax i := by
      rw [bmdvoOutput_apply, ← bmdvoYAvg_add_bmdvoDeltaY yMin yMax i]
      nlinarith
    exact ⟨hlo, hhi⟩
  · rw [bmdvoOutputRate_apply, abs_mul, abs_of_pos (hdy i)]
    have habs : |Real.tanh (s₂ i)| < 1 :=
      abs_lt.mpr ⟨Real.neg_one_lt_tanh (s₂ i), Real.tanh_lt_one (s₂ i)⟩
    nlinarith [hdy i]

/-- Desired shape position $\boldsymbol{g}_p(\varphi) =
\tanh^{-1}\!\left(\breve{\delta}_{\boldsymbol{y}}^{-1}(\boldsymbol{f}(\varphi) -
\boldsymbol{y}_{avg})\right)$. -/
noncomputable def bmdvoDesiredPos {n : ℕ} (yMin yMax : EuclideanSpace ℝ (Fin n))
    (f : ℝ → EuclideanSpace ℝ (Fin n)) (φ : ℝ) : EuclideanSpace ℝ (Fin n) :=
  vecArtanh (WithLp.toLp 2 fun i ↦ (f φ i - bmdvoYAvg yMin yMax i) / bmdvoDeltaY yMin yMax i)

/-- Definitional equation for `bmdvoDesiredPos`. -/
lemma bmdvoDesiredPos_def {n : ℕ} (yMin yMax : EuclideanSpace ℝ (Fin n))
    (f : ℝ → EuclideanSpace ℝ (Fin n)) (φ : ℝ) :
    bmdvoDesiredPos yMin yMax f φ =
      vecArtanh (WithLp.toLp 2 fun i ↦
        (f φ i - bmdvoYAvg yMin yMax i) / bmdvoDeltaY yMin yMax i) := rfl

@[simp]
lemma bmdvoDesiredPos_apply {n : ℕ} (yMin yMax : EuclideanSpace ℝ (Fin n))
    (f : ℝ → EuclideanSpace ℝ (Fin n)) (φ : ℝ) (i : Fin n) :
    bmdvoDesiredPos yMin yMax f φ i =
      Real.artanh ((f φ i - bmdvoYAvg yMin yMax i) / bmdvoDeltaY yMin yMax i) := rfl

/-- Desired shape velocity $\boldsymbol{g}_v(\varphi) =
\tanh^{-1}\!\left(\breve{\delta}_{\dot{\boldsymbol{y}}}^{-1}\boldsymbol{f}^\prime(\varphi)
\right)$. -/
noncomputable def bmdvoDesiredVel {n : ℕ} (dyMax : EuclideanSpace ℝ (Fin n))
    (f : ℝ → EuclideanSpace ℝ (Fin n)) (φ : ℝ) : EuclideanSpace ℝ (Fin n) :=
  vecArtanh (WithLp.toLp 2 fun i ↦ deriv f φ i / dyMax i)

/-- Definitional equation for `bmdvoDesiredVel`. -/
lemma bmdvoDesiredVel_def {n : ℕ} (dyMax : EuclideanSpace ℝ (Fin n))
    (f : ℝ → EuclideanSpace ℝ (Fin n)) (φ : ℝ) :
    bmdvoDesiredVel dyMax f φ = vecArtanh (WithLp.toLp 2 fun i ↦ deriv f φ i / dyMax i) := rfl

@[simp]
lemma bmdvoDesiredVel_apply {n : ℕ} (dyMax : EuclideanSpace ℝ (Fin n))
    (f : ℝ → EuclideanSpace ℝ (Fin n)) (φ : ℝ) (i : Fin n) :
    bmdvoDesiredVel dyMax f φ i = Real.artanh (deriv f φ i / dyMax i) := rfl

/-- Desired shape trajectory $\boldsymbol{x}^*(\varphi) =
[\boldsymbol{g}_p^\top(\varphi), \boldsymbol{g}_v^\top(\varphi)]^\top \in \mathbb{R}^{2n}$. -/
noncomputable def bmdvoTarget {n : ℕ} (yMin yMax dyMax : EuclideanSpace ℝ (Fin n))
    (f : ℝ → EuclideanSpace ℝ (Fin n)) (φ : ℝ) : EuclideanSpace ℝ (Fin (2 * n)) :=
  mkShape (bmdvoDesiredPos yMin yMax f φ) (bmdvoDesiredVel dyMax f φ)

/-- Definitional equation for `bmdvoTarget`. -/
lemma bmdvoTarget_def {n : ℕ} (yMin yMax dyMax : EuclideanSpace ℝ (Fin n))
    (f : ℝ → EuclideanSpace ℝ (Fin n)) (φ : ℝ) :
    bmdvoTarget yMin yMax dyMax f φ =
      mkShape (bmdvoDesiredPos yMin yMax f φ) (bmdvoDesiredVel dyMax f φ) := rfl

@[simp]
lemma shapeFst_bmdvoTarget {n : ℕ} (yMin yMax dyMax : EuclideanSpace ℝ (Fin n))
    (f : ℝ → EuclideanSpace ℝ (Fin n)) (φ : ℝ) :
    shapeFst (bmdvoTarget yMin yMax dyMax f φ) = bmdvoDesiredPos yMin yMax f φ :=
  shapeFst_mkShape _ _

@[simp]
lemma shapeSnd_bmdvoTarget {n : ℕ} (yMin yMax dyMax : EuclideanSpace ℝ (Fin n))
    (f : ℝ → EuclideanSpace ℝ (Fin n)) (φ : ℝ) :
    shapeSnd (bmdvoTarget yMin yMax dyMax f φ) = bmdvoDesiredVel dyMax f φ :=
  shapeSnd_mkShape _ _

lemma abs_desiredPosArg_lt_one {n : ℕ} {yMin yMax dyMax : EuclideanSpace ℝ (Fin n)}
    (hy : ∀ i, yMin i < yMax i) {f : ℝ → EuclideanSpace ℝ (Fin n)}
    (hfQ : IsCurveInQ yMin yMax dyMax f) (φ : ℝ) (i : Fin n) :
    |(f φ i - bmdvoYAvg yMin yMax i) / bmdvoDeltaY yMin yMax i| < 1 := by
  have hδ := bmdvoDeltaY_pos hy i
  obtain ⟨hlo, hhi⟩ := (hfQ φ).1 i
  rw [← bmdvoYAvg_sub_bmdvoDeltaY yMin yMax i] at hlo
  rw [← bmdvoYAvg_add_bmdvoDeltaY yMin yMax i] at hhi
  rw [abs_div, abs_of_pos hδ, div_lt_one hδ, abs_lt]
  exact ⟨by linarith, by linarith⟩

lemma abs_desiredVelArg_lt_one {n : ℕ} {yMin yMax dyMax : EuclideanSpace ℝ (Fin n)}
    (hdy : ∀ i, 0 < dyMax i) {f : ℝ → EuclideanSpace ℝ (Fin n)}
    (hfQ : IsCurveInQ yMin yMax dyMax f) (φ : ℝ) (i : Fin n) :
    |deriv f φ i / dyMax i| < 1 := by
  rw [abs_div, abs_of_pos (hdy i), div_lt_one (hdy i)]
  exact (hfQ φ).2 i

lemma tanh_bmdvoDesiredPos {n : ℕ} {yMin yMax dyMax : EuclideanSpace ℝ (Fin n)}
    (hy : ∀ i, yMin i < yMax i) {f : ℝ → EuclideanSpace ℝ (Fin n)}
    (hfQ : IsCurveInQ yMin yMax dyMax f) (φ : ℝ) (i : Fin n) :
    Real.tanh (bmdvoDesiredPos yMin yMax f φ i) =
      (f φ i - bmdvoYAvg yMin yMax i) / bmdvoDeltaY yMin yMax i := by
  rw [bmdvoDesiredPos_apply]
  exact Real.tanh_artanh (abs_lt.mp (abs_desiredPosArg_lt_one hy hfQ φ i))

lemma tanh_bmdvoDesiredVel {n : ℕ} {yMin yMax dyMax : EuclideanSpace ℝ (Fin n)}
    (hdy : ∀ i, 0 < dyMax i) {f : ℝ → EuclideanSpace ℝ (Fin n)}
    (hfQ : IsCurveInQ yMin yMax dyMax f) (φ : ℝ) (i : Fin n) :
    Real.tanh (bmdvoDesiredVel dyMax f φ i) = deriv f φ i / dyMax i := by
  rw [bmdvoDesiredVel_apply]
  exact Real.tanh_artanh (abs_lt.mp (abs_desiredVelArg_lt_one hdy hfQ φ i))

/-- Exact output inversion $\boldsymbol{y}(\boldsymbol{g}_p(\varphi)) = \boldsymbol{f}(\varphi)$
whenever $\boldsymbol{f}(\varphi) \in \mathcal{Q}$. -/
theorem bmdvoOutput_bmdvoDesiredPos {n : ℕ} {yMin yMax dyMax : EuclideanSpace ℝ (Fin n)}
    (hy : ∀ i, yMin i < yMax i) {f : ℝ → EuclideanSpace ℝ (Fin n)}
    (hfQ : IsCurveInQ yMin yMax dyMax f) (φ : ℝ) :
    bmdvoOutput yMin yMax (bmdvoDesiredPos yMin yMax f φ) = f φ := by
  ext i
  have hδ := (bmdvoDeltaY_pos hy i).ne'
  rw [bmdvoOutput_apply, tanh_bmdvoDesiredPos hy hfQ φ i, mul_div_cancel₀ _ hδ]
  ring

/-- Exact rate inversion $\dot{\boldsymbol{y}}(\boldsymbol{g}_v(\varphi)) =
\boldsymbol{f}^\prime(\varphi)$ whenever $\boldsymbol{f}(\varphi) \in \mathcal{Q}$. -/
theorem bmdvoOutputRate_bmdvoDesiredVel {n : ℕ} {yMin yMax dyMax : EuclideanSpace ℝ (Fin n)}
    (hdy : ∀ i, 0 < dyMax i) {f : ℝ → EuclideanSpace ℝ (Fin n)}
    (hfQ : IsCurveInQ yMin yMax dyMax f) (φ : ℝ) :
    bmdvoOutputRate dyMax (bmdvoDesiredVel dyMax f φ) = deriv f φ := by
  ext i
  rw [bmdvoOutputRate_apply, tanh_bmdvoDesiredVel hdy hfQ φ i, mul_div_cancel₀ _ (hdy i).ne']

/-- Periodicity of $\boldsymbol{x}^*(\varphi)$ for a $T$-periodic desired trajectory. -/
theorem periodic_bmdvoTarget {n : ℕ} (yMin yMax dyMax : EuclideanSpace ℝ (Fin n))
    {f : ℝ → EuclideanSpace ℝ (Fin n)} {T : ℝ} (hf_per : Function.Periodic f T) :
    Function.Periodic (bmdvoTarget yMin yMax dyMax f) T := fun φ ↦ by
  have hd_per := periodic_deriv_of_periodic hf_per
  apply shape_ext <;> ext i <;> simp [hf_per φ, hd_per φ]

end OutputAndTransform

section DiagonalJacobians

/-- Diagonal Jacobian $J_{\boldsymbol{q}} = \breve{\delta}(I_n - \tanh^2(\breve{\boldsymbol{q}}))$
with $(i, i)$ entry $\delta_i (1 - \tanh^2(q_i))$. -/
noncomputable def bmdvoJacDiag {n : ℕ} (δ q : EuclideanSpace ℝ (Fin n)) :
    Matrix (Fin n) (Fin n) ℝ :=
  diagVec (WithLp.toLp 2 fun i ↦ δ i * (1 - Real.tanh (q i) ^ 2))

/-- Definitional equation for `bmdvoJacDiag`. -/
lemma bmdvoJacDiag_def {n : ℕ} (δ q : EuclideanSpace ℝ (Fin n)) :
    bmdvoJacDiag δ q = diagVec (WithLp.toLp 2 fun i ↦ δ i * (1 - Real.tanh (q i) ^ 2)) := rfl

@[simp]
lemma bmdvoJacDiag_apply {n : ℕ} (δ q : EuclideanSpace ℝ (Fin n)) (i j : Fin n) :
    bmdvoJacDiag δ q i j = if i = j then δ i * (1 - Real.tanh (q i) ^ 2) else 0 :=
  diagVec_apply _ i j

lemma bmdvoJacDiag_isDiag {n : ℕ} (δ q : EuclideanSpace ℝ (Fin n)) :
    (bmdvoJacDiag δ q).IsDiag := by
  intro i j hij
  simp [hij]

lemma bmdvoJacDiag_isSymm {n : ℕ} (δ q : EuclideanSpace ℝ (Fin n)) :
    (bmdvoJacDiag δ q).IsSymm :=
  isSymm_diagVec _

/-- Inverse diagonal Jacobian $J_{\boldsymbol{q}}^{-1}$ with $(i, i)$ entry
$(\delta_i (1 - \tanh^2(q_i)))^{-1}$. -/
noncomputable def bmdvoJacInvDiag {n : ℕ} (δ q : EuclideanSpace ℝ (Fin n)) :
    Matrix (Fin n) (Fin n) ℝ :=
  diagVec (WithLp.toLp 2 fun i ↦ (δ i * (1 - Real.tanh (q i) ^ 2))⁻¹)

/-- Definitional equation for `bmdvoJacInvDiag`. -/
lemma bmdvoJacInvDiag_def {n : ℕ} (δ q : EuclideanSpace ℝ (Fin n)) :
    bmdvoJacInvDiag δ q =
      diagVec (WithLp.toLp 2 fun i ↦ (δ i * (1 - Real.tanh (q i) ^ 2))⁻¹) := rfl

@[simp]
lemma bmdvoJacInvDiag_apply {n : ℕ} (δ q : EuclideanSpace ℝ (Fin n)) (i j : Fin n) :
    bmdvoJacInvDiag δ q i j = if i = j then (δ i * (1 - Real.tanh (q i) ^ 2))⁻¹ else 0 :=
  diagVec_apply _ i j

lemma bmdvoJacInvDiag_isDiag {n : ℕ} (δ q : EuclideanSpace ℝ (Fin n)) :
    (bmdvoJacInvDiag δ q).IsDiag := by
  intro i j hij
  simp [hij]

lemma bmdvoJacInvDiag_isSymm {n : ℕ} (δ q : EuclideanSpace ℝ (Fin n)) :
    (bmdvoJacInvDiag δ q).IsSymm :=
  isSymm_diagVec _

/-- Positive semidefiniteness of `diagVec d` whenever `d ≥ 0` componentwise. -/
theorem diagVec_posSemidef {n : ℕ} {d : EuclideanSpace ℝ (Fin n)} (hd : ∀ i, 0 ≤ d i) :
    (diagVec d).PosSemidef := by
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg (isSymm_diagVec d) fun x ↦ ?_
  simp only [dotProduct, star_trivial, diagVec_def, Matrix.mulVec_diagonal]
  exact Finset.sum_nonneg fun i _ ↦ by nlinarith [hd i, sq_nonneg (x i)]

/-- Positive definiteness of `diagVec d` whenever `d > 0` componentwise. -/
theorem diagVec_posDef {n : ℕ} {d : EuclideanSpace ℝ (Fin n)} (hd : ∀ i, 0 < d i) :
    (diagVec d).PosDef := by
  refine Matrix.PosDef.of_dotProduct_mulVec_pos (isSymm_diagVec d) fun x hx ↦ ?_
  obtain ⟨i₀, hi₀⟩ : ∃ i₀, x i₀ ≠ 0 := by
    by_contra h
    push Not at h
    exact hx (funext h)
  simp only [dotProduct, star_trivial, diagVec_def, Matrix.mulVec_diagonal]
  refine Finset.sum_pos' (fun i _ ↦ by nlinarith [hd i, sq_nonneg (x i)])
    ⟨i₀, Finset.mem_univ i₀, ?_⟩
  have hsq : 0 < x i₀ ^ 2 := sq_pos_of_ne_zero hi₀
  nlinarith [hd i₀]

/-- Positive semidefiniteness of `bmdvoJacDiag δ q` whenever `δ ≥ 0` componentwise
(Remarks 2, 3, and 4). -/
theorem bmdvoJacDiag_posSemidef {n : ℕ} {δ : EuclideanSpace ℝ (Fin n)} (hδ : ∀ i, 0 ≤ δ i)
    (q : EuclideanSpace ℝ (Fin n)) :
    (bmdvoJacDiag δ q).PosSemidef :=
  diagVec_posSemidef fun i ↦ mul_nonneg (hδ i) (one_sub_tanh_sq_pos (q i)).le

/-- Positive definiteness of `bmdvoJacDiag δ q` whenever `δ > 0` componentwise
(Remarks 2, 3, and 4). -/
theorem bmdvoJacDiag_posDef {n : ℕ} {δ : EuclideanSpace ℝ (Fin n)} (hδ : ∀ i, 0 < δ i)
    (q : EuclideanSpace ℝ (Fin n)) :
    (bmdvoJacDiag δ q).PosDef :=
  diagVec_posDef fun i ↦ mul_pos (hδ i) (one_sub_tanh_sq_pos (q i))

/-- Right-inverse matrix identity $J_{\boldsymbol{q}} J_{\boldsymbol{q}}^{-1} = I_n$. -/
theorem bmdvoJacDiag_mul_inv {n : ℕ} {δ : EuclideanSpace ℝ (Fin n)} (hδ : ∀ i, δ i ≠ 0)
    (q : EuclideanSpace ℝ (Fin n)) :
    bmdvoJacDiag δ q * bmdvoJacInvDiag δ q = 1 := by
  rw [bmdvoJacDiag_def, bmdvoJacInvDiag_def, diagVec_def, diagVec_def,
    Matrix.diagonal_mul_diagonal]
  ext i j
  by_cases hij : i = j
  · subst hij
    have hne : δ i * (1 - Real.tanh (q i) ^ 2) ≠ 0 :=
      mul_ne_zero (hδ i) (one_sub_tanh_sq_pos (q i)).ne'
    simp only [Matrix.diagonal_apply_eq, Matrix.one_apply_eq]
    exact mul_inv_cancel₀ hne
  · simp [hij]

/-- Left-inverse matrix identity $J_{\boldsymbol{q}}^{-1} J_{\boldsymbol{q}} = I_n$. -/
theorem bmdvoJacInvDiag_mul {n : ℕ} {δ : EuclideanSpace ℝ (Fin n)} (hδ : ∀ i, δ i ≠ 0)
    (q : EuclideanSpace ℝ (Fin n)) :
    bmdvoJacInvDiag δ q * bmdvoJacDiag δ q = 1 := by
  rw [bmdvoJacDiag_def, bmdvoJacInvDiag_def, diagVec_def, diagVec_def,
    Matrix.diagonal_mul_diagonal]
  ext i j
  by_cases hij : i = j
  · subst hij
    have hne : δ i * (1 - Real.tanh (q i) ^ 2) ≠ 0 :=
      mul_ne_zero (hδ i) (one_sub_tanh_sq_pos (q i)).ne'
    simp only [Matrix.diagonal_apply_eq, Matrix.one_apply_eq]
    exact inv_mul_cancel₀ hne
  · simp [hij]

/-- Action of $J_{\boldsymbol{q}} J_{\boldsymbol{q}}^{-1}$ on vectors. -/
theorem matMulVec_bmdvoJacDiag_inv {n : ℕ} {δ : EuclideanSpace ℝ (Fin n)} (hδ : ∀ i, δ i ≠ 0)
    (q x : EuclideanSpace ℝ (Fin n)) :
    matMulVec (bmdvoJacDiag δ q) (matMulVec (bmdvoJacInvDiag δ q) x) = x := by
  rw [← matMulVec_mul, bmdvoJacDiag_mul_inv hδ q, matMulVec_one]

/-- Remark 2: $J_{\boldsymbol{g}_p}(\varphi)$ is positive definite whenever
$\boldsymbol{f}(\varphi) \in \mathcal{Q}$. -/
theorem bmdvoJacDiag_desiredPos_posDef {n : ℕ} {yMin yMax dyMax : EuclideanSpace ℝ (Fin n)}
    (hy : ∀ i, yMin i < yMax i) {f : ℝ → EuclideanSpace ℝ (Fin n)}
    (hfQ : IsCurveInQ yMin yMax dyMax f) (φ : ℝ) :
    (bmdvoJacDiag (bmdvoDeltaY yMin yMax) (bmdvoDesiredPos yMin yMax f φ)).PosDef := by
  refine diagVec_posDef fun i ↦ ?_
  dsimp only
  rw [tanh_bmdvoDesiredPos hy hfQ φ i]
  have habs := abs_lt.mp (abs_desiredPosArg_lt_one hy hfQ φ i)
  have h1 : 0 < 1 - ((f φ i - bmdvoYAvg yMin yMax i) / bmdvoDeltaY yMin yMax i) ^ 2 := by
    nlinarith [habs.1, habs.2]
  exact mul_pos (bmdvoDeltaY_pos hy i) h1

/-- Remark 2 (velocity Jacobian): $J_{\boldsymbol{g}_v}(\varphi)$ is positive definite whenever
$\boldsymbol{f}(\varphi) \in \mathcal{Q}$. -/
theorem bmdvoJacDiag_desiredVel_posDef {n : ℕ} {yMin yMax dyMax : EuclideanSpace ℝ (Fin n)}
    (hdy : ∀ i, 0 < dyMax i) {f : ℝ → EuclideanSpace ℝ (Fin n)}
    (hfQ : IsCurveInQ yMin yMax dyMax f) (φ : ℝ) :
    (bmdvoJacDiag dyMax (bmdvoDesiredVel dyMax f φ)).PosDef := by
  refine diagVec_posDef fun i ↦ ?_
  dsimp only
  rw [tanh_bmdvoDesiredVel hdy hfQ φ i]
  have habs := abs_lt.mp (abs_desiredVelArg_lt_one hdy hfQ φ i)
  have h1 : 0 < 1 - (deriv f φ i / dyMax i) ^ 2 := by nlinarith [habs.1, habs.2]
  exact mul_pos (hdy i) h1

/-- Remark 3: $J_{\boldsymbol{s}_1}(\boldsymbol{s}_1)$ is positive definite for every finite
state $\boldsymbol{s}_1 \in \mathbb{R}^n$. -/
theorem bmdvoJacDiag_state_posDef {n : ℕ} {yMin yMax : EuclideanSpace ℝ (Fin n)}
    (hy : ∀ i, yMin i < yMax i) (s₁ : EuclideanSpace ℝ (Fin n)) :
    (bmdvoJacDiag (bmdvoDeltaY yMin yMax) s₁).PosDef :=
  bmdvoJacDiag_posDef (bmdvoDeltaY_pos hy) s₁

end DiagonalJacobians

end Papers.arxiv_2204_07766

end
