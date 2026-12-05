module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Han Nguyen, Hai Pham, Sashank J. Reddi,
   Barnabás Póczos, "On the Algorithmic Stability and Generalization of Adaptive Optimization
   Methods", arXiv:2211.03970 (v1), https://arxiv.org/abs/2211.03970. Original paper copyright
   (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Mathlib.Data.Fin.VecNotation
public import Papers.arxiv_2211_03970.ConditionalEvents

/-!
# Coupled One-Step Stability Recurrences and Transition Matrix Operator-Norm Bounds

Deterministic adaptive-step Lipschitz estimates, Section 4 Theorem 2 (parameter recurrence),
Section 4 Theorem 3 (second-moment recurrence), the 2-vector matrix dynamical inequality, and
Section 4 Lemma 3 (Euclidean operator-norm bound on `aomMatrix`) for `arXiv:2211.03970v1`
(*On the Algorithmic Stability and Generalization of Adaptive Optimization Methods*, Nguyen, Pham,
Reddi, and Póczos), proved under standard Lean axioms.

## Main declarations

- **Deterministic step bounds**: `norm_vecSq_le`, `norm_vecSq_gradient_sub_le`,
  `norm_vNext_sub_le_same`, `norm_vNext_sub_le_diff`, `norm_vecAdaptiveDir_sub_le_same`,
  `norm_vecAdaptiveDir_sub_le_same_sharp`, `norm_vecAdaptiveDir_sub_le_diff`,
  `hasSecondMomentBounds_step_of_dependsOnPrefix`.
- **Theorems 2–3 & matrix recurrence**: `cond_paramDist_aomTraj_succ_le`,
  `condParamDist_succ_le`, `stateCondParamDist_succ_le`, `noHitCondParamDist_succ_le`,
  `cond_secondMomentDist_succ_le_of_step`, `condSecondMomentDist_succ_le`,
  `stateCondSecondMomentDist_succ_le`, `noHitCondSecondMomentDist_succ_le`,
  `condDist_succ_le_aomMatrix_mulVec`, `stateCondDist_succ_le_aomMatrix_mulVec`,
  `noHitCondDist_succ_le_aomMatrix_mulVec`.
- **Lemma 3 (transition matrix operator norm)**: `norm_aomMatrix_mulVec_le`,
  `norm_toEuclideanCLM_aomMatrix_le`, `l2_opNorm_aomMatrix_le`.

## Source correspondence

Read against `main.tex` (`arXiv:2211.03970v1`):
- Section 4 Theorem 2 (`\label{theorem2}`, lines 563–571) & Appendix C
  (`\label{appx:proof_theorem2}`, lines 2042–2146): `condParamDist_succ_le`,
  `stateCondParamDist_succ_le`, `noHitCondParamDist_succ_le`.
- Section 4 Theorem 3 (`\label{theorem3}`, lines 605–610), matrix recurrence (`\label{maineq}`,
  lines 742–748) & Appendix D (`\label{appx:proof_theorem3}`, lines 2149–2191):
  `condSecondMomentDist_succ_le`, `stateCondSecondMomentDist_succ_le`,
  `noHitCondSecondMomentDist_succ_le`, `condDist_succ_le_aomMatrix_mulVec`.
- Section 4 Lemma 3 (`\label{normest}`, lines 753–759) & Appendix E (`\label{appx:proof_lemma3}`,
  lines 2196–2242): `norm_toEuclideanCLM_aomMatrix_le`, `l2_opNorm_aomMatrix_le`.

## Formalization Notes

None in Theorems 2–3 or Lemma 3 (using the repaired Supportive Lemma 4 exponent from
`ConditionalEvents.lean`).
-/

@[expose] public section

namespace Papers.arxiv_2211_03970

open MeasureTheory ProbabilityTheory Finset Set BigOperators
open scoped Matrix

/-! ### Deterministic step bounds, Theorem 2, Theorem 3, and matrix recurrence -/

section StepAndRecurrences

variable {Z : Type*} {d : ℕ}

private lemma norm_smul_convex_sub_le {E : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E]
    {βt : ℝ} (hβ0 : 0 ≤ βt) (hβ1 : βt ≤ 1) (v v' a b : E) :
    ‖(βt • v + (1 - βt) • a) - (βt • v' + (1 - βt) • b)‖ ≤
      βt * ‖v - v'‖ + (1 - βt) * ‖a - b‖ := by
  have hrew : (βt • v + (1 - βt) • a) - (βt • v' + (1 - βt) • b) =
      βt • (v - v') + (1 - βt) • (a - b) := by rw [smul_sub, smul_sub, add_sub_add_comm]
  rw [hrew]
  refine (norm_add_le _ _).trans ?_
  rw [norm_smul, norm_smul, Real.norm_of_nonneg hβ0, Real.norm_of_nonneg (sub_nonneg.mpr hβ1)]

/-- Euclidean norm of a coordinatewise square satisfies $\|u^2\|_2 \le \|u\|_2^2$. -/
theorem norm_vecSq_le (u : EuclideanSpace ℝ (Fin d)) : ‖vecSq u‖ ≤ ‖u‖ ^ 2 := by
  rw [← sq_le_sq₀ (norm_nonneg _) (sq_nonneg _), EuclideanSpace.real_norm_sq_eq,
    EuclideanSpace.real_norm_sq_eq]
  exact sum_sq_le_sq_sum_of_nonneg fun j _ ↦ sq_nonneg (u.ofLp j)

/-- Same-sample Lipschitz bound $\|\nabla f(x, z)^2 - \nabla f(x', z)^2\|_2 \le 2 L \mu \|x - x'\|$.
-/
theorem norm_vecSq_gradient_sub_le {f : EuclideanSpace ℝ (Fin d) → Z → ℝ} {μ L : ℝ}
    (hf : IsSmoothLipschitzLoss f μ L) (z : Z) (x x' : EuclideanSpace ℝ (Fin d)) :
    ‖vecSq (gradient (fun y ↦ f y z) x) - vecSq (gradient (fun y ↦ f y z) x')‖ ≤
      2 * L * μ * ‖x - x'‖ := by
  let g := gradient (fun y ↦ f y z) x
  let g' := gradient (fun y ↦ f y z) x'
  have hvec : ‖vecSq g - vecSq g'‖ ≤ (2 * μ) * ‖g - g'‖ :=
    norm_le_mul_norm_of_coord_le (mul_nonneg zero_le_two hf.1) fun j ↦ by
      simp only [PiLp.sub_apply, vecSq_ofLp]
      have hcj : |g.ofLp j| ≤ μ := (PiLp.norm_apply_le g j).trans (hf.norm_gradient_le z x)
      have hcj' : |g'.ofLp j| ≤ μ := (PiLp.norm_apply_le g' j).trans (hf.norm_gradient_le z x')
      have hsum : |g.ofLp j + g'.ofLp j| ≤ 2 * μ := (abs_add_le _ _).trans (by linarith)
      rw [show g.ofLp j ^ 2 - g'.ofLp j ^ 2 = (g.ofLp j + g'.ofLp j) * (g.ofLp j - g'.ofLp j)
        by ring, abs_mul]
      exact mul_le_mul_of_nonneg_right hsum (abs_nonneg _)
  calc ‖vecSq g - vecSq g'‖ ≤ (2 * μ) * (L * ‖x - x'‖) :=
        hvec.trans (mul_le_mul_of_nonneg_left (hf.2.2.2.2 z x x') (mul_nonneg zero_le_two hf.1))
    _ = 2 * L * μ * ‖x - x'‖ := by ring

/-- Deterministic same-sample second-moment step bound (`main.tex` lines 2090–2103). -/
theorem norm_vNext_sub_le_same {f : EuclideanSpace ℝ (Fin d) → Z → ℝ} {μ L βt : ℝ}
    (hf : IsSmoothLipschitzLoss f μ L) (hβ0 : 0 ≤ βt) (hβ1 : βt ≤ 1) (z : Z)
    (x x' v v' : EuclideanSpace ℝ (Fin d)) :
    ‖(βt • v + (1 - βt) • vecSq (gradient (fun y ↦ f y z) x)) -
        (βt • v' + (1 - βt) • vecSq (gradient (fun y ↦ f y z) x'))‖ ≤
      βt * ‖v - v'‖ + 2 * L * μ * (1 - βt) * ‖x - x'‖ := by
  have h1 := norm_smul_convex_sub_le hβ0 hβ1 v v'
    (vecSq (gradient (fun y ↦ f y z) x)) (vecSq (gradient (fun y ↦ f y z) x'))
  have h2 := mul_le_mul_of_nonneg_left (norm_vecSq_gradient_sub_le hf z x x') (sub_nonneg.mpr hβ1)
  linarith

/-- Deterministic different-sample second-moment step bound (`main.tex` Appendix D lines 2175–2185).
-/
theorem norm_vNext_sub_le_diff {f : EuclideanSpace ℝ (Fin d) → Z → ℝ} {μ L βt : ℝ}
    (hf : IsSmoothLipschitzLoss f μ L) (hβ0 : 0 ≤ βt) (hβ1 : βt ≤ 1) (z z' : Z)
    (x x' v v' : EuclideanSpace ℝ (Fin d)) :
    ‖(βt • v + (1 - βt) • vecSq (gradient (fun y ↦ f y z) x)) -
        (βt • v' + (1 - βt) • vecSq (gradient (fun y ↦ f y z') x'))‖ ≤
      βt * ‖v - v'‖ + 2 * (1 - βt) * μ ^ 2 := by
  let g := gradient (fun y ↦ f y z) x
  let g' := gradient (fun y ↦ f y z') x'
  have hg2 : ‖g‖ ^ 2 ≤ μ ^ 2 := (sq_le_sq₀ (norm_nonneg g) hf.1).mpr (hf.norm_gradient_le z x)
  have hg'2 : ‖g'‖ ^ 2 ≤ μ ^ 2 := (sq_le_sq₀ (norm_nonneg g') hf.1).mpr (hf.norm_gradient_le z' x')
  have hsq : ‖vecSq g - vecSq g'‖ ≤ 2 * μ ^ 2 :=
    (norm_sub_le _ _).trans ((add_le_add (norm_vecSq_le g) (norm_vecSq_le g')).trans (by linarith))
  have h1 := norm_smul_convex_sub_le hβ0 hβ1 v v' (vecSq g) (vecSq g')
  have h2 := mul_le_mul_of_nonneg_left hsq (sub_nonneg.mpr hβ1)
  linarith

/-- Deterministic same-sample adaptive-direction step bound (`main.tex` Appendix C lines 2055–2115).
-/
theorem norm_vecAdaptiveDir_sub_le_same {f : EuclideanSpace ℝ (Fin d) → Z → ℝ}
    {μ L lam1 ε βt : ℝ} (hf : IsSmoothLipschitzLoss f μ L) (hlam : 0 < lam1 + ε)
    (hβ0 : 0 ≤ βt) (hβ1 : βt ≤ 1) (z : Z) (x x' v v' : EuclideanSpace ℝ (Fin d))
    (hvNext : ∀ j : Fin d,
      lam1 ≤ (βt • v + (1 - βt) • vecSq (gradient (fun y ↦ f y z) x)).ofLp j)
    (hvNext' : ∀ j : Fin d,
      lam1 ≤ (βt • v' + (1 - βt) • vecSq (gradient (fun y ↦ f y z) x')).ofLp j) :
    let g := gradient (fun y ↦ f y z) x
    let g' := gradient (fun y ↦ f y z) x'
    let vNext := βt • v + (1 - βt) • vecSq g
    let vNext' := βt • v' + (1 - βt) • vecSq g'
    ‖vecAdaptiveDir ε g vNext - vecAdaptiveDir ε g' vNext'‖ ≤
      (L / Real.sqrt (lam1 + ε)) * (1 + μ ^ 2 * (1 - βt) / (lam1 + ε)) * ‖x - x'‖ +
        (μ * βt / (2 * Real.sqrt (lam1 + ε) * (lam1 + ε))) * ‖v - v'‖ := by
  intro g g' vNext vNext'
  have hsq_pos : 0 < Real.sqrt (lam1 + ε) := Real.sqrt_pos.mpr hlam
  have hI : ‖vecAdaptiveDir ε g vNext - vecAdaptiveDir ε g' vNext‖ ≤
      (L / Real.sqrt (lam1 + ε)) * ‖x - x'‖ := by
    have h1 : ‖vecAdaptiveDir ε g vNext - vecAdaptiveDir ε g' vNext‖ ≤
        (1 / Real.sqrt (lam1 + ε)) * ‖g - g'‖ :=
      norm_le_mul_norm_of_coord_le (by positivity) fun j ↦ by
        simp only [PiLp.sub_apply, vecAdaptiveDir_ofLp, ← sub_div, abs_div, one_div_mul_eq_div]
        rw [abs_of_pos (Real.sqrt_pos.mpr (hlam.trans_le (by linarith [hvNext j])))]
        exact div_le_div_of_nonneg_left (abs_nonneg _) hsq_pos
          (Real.sqrt_le_sqrt (by linarith [hvNext j]))
    calc ‖vecAdaptiveDir ε g vNext - vecAdaptiveDir ε g' vNext‖
      _ ≤ (1 / Real.sqrt (lam1 + ε)) * (L * ‖x - x'‖) :=
          h1.trans (mul_le_mul_of_nonneg_left (hf.2.2.2.2 z x x') (by positivity))
      _ = (L / Real.sqrt (lam1 + ε)) * ‖x - x'‖ := by ring
  have hJ : ‖vecAdaptiveDir ε g' vNext - vecAdaptiveDir ε g' vNext'‖ ≤
      (μ / (2 * Real.sqrt (lam1 + ε) * (lam1 + ε))) * ‖vNext - vNext'‖ := by
    have h1 : ‖vecAdaptiveDir ε g' vNext - vecAdaptiveDir ε g' vNext'‖ ≤
        μ * ‖vecInvSqrtEps ε vNext - vecInvSqrtEps ε vNext'‖ :=
      norm_le_mul_norm_of_coord_le hf.1 fun j ↦ by
        simp only [PiLp.sub_apply, vecAdaptiveDir_ofLp, vecInvSqrtEps_ofLp]
        rw [show g'.ofLp j / Real.sqrt (vNext.ofLp j + ε) -
            g'.ofLp j / Real.sqrt (vNext'.ofLp j + ε) =
            g'.ofLp j * (1 / Real.sqrt (vNext.ofLp j + ε) - 1 / Real.sqrt (vNext'.ofLp j + ε))
          by ring, abs_mul]
        exact mul_le_mul_of_nonneg_right
          ((PiLp.norm_apply_le g' j).trans (hf.norm_gradient_le z x')) (abs_nonneg _)
    calc ‖vecAdaptiveDir ε g' vNext - vecAdaptiveDir ε g' vNext'‖
      _ ≤ μ * (1 / (2 * Real.sqrt (lam1 + ε) * (lam1 + ε)) * ‖vNext - vNext'‖) :=
          h1.trans (mul_le_mul_of_nonneg_left (norm_vecInvSqrtEps_sub_le hlam hvNext hvNext') hf.1)
      _ = (μ / (2 * Real.sqrt (lam1 + ε) * (lam1 + ε))) * ‖vNext - vNext'‖ := by ring
  have hv_step := norm_vNext_sub_le_same hf hβ0 hβ1 z x x' v v'
  calc ‖vecAdaptiveDir ε g vNext - vecAdaptiveDir ε g' vNext'‖
    _ ≤ (L / Real.sqrt (lam1 + ε)) * ‖x - x'‖ +
          (μ / (2 * Real.sqrt (lam1 + ε) * (lam1 + ε))) *
            (βt * ‖v - v'‖ + 2 * L * μ * (1 - βt) * ‖x - x'‖) :=
        (norm_sub_le_norm_sub_add_norm_sub _ _ _).trans (add_le_add hI
          (hJ.trans (mul_le_mul_of_nonneg_left hv_step (div_nonneg hf.1 (by positivity)))))
    _ = (L / Real.sqrt (lam1 + ε)) * (1 + μ ^ 2 * (1 - βt) / (lam1 + ε)) * ‖x - x'‖ +
          (μ * βt / (2 * Real.sqrt (lam1 + ε) * (lam1 + ε))) * ‖v - v'‖ := by
        have h1 : Real.sqrt (lam1 + ε) ≠ 0 := hsq_pos.ne'
        have h2 : lam1 + ε ≠ 0 := hlam.ne'
        field_simp [h1, h2]; ring

private lemma abs_div_sqrt_quad_sub_le {c₀ γ₀ γ₁ a b : ℝ} (hc₀ : 0 ≤ c₀) (hγ₀ : 0 ≤ γ₀)
    (hγ₁ : 0 < γ₁) (hA : γ₁ ≤ c₀ + γ₀ * a ^ 2) (hB : γ₁ ≤ c₀ + γ₀ * b ^ 2) :
    |a / Real.sqrt (c₀ + γ₀ * a ^ 2) - b / Real.sqrt (c₀ + γ₀ * b ^ 2)| ≤
      |a - b| / Real.sqrt γ₁ := by
  wlog hab : a ≤ b generalizing a b
  · rw [abs_sub_comm, abs_sub_comm a b]; exact this hB hA (le_of_not_ge hab)
  have hsq_γ : 0 < Real.sqrt γ₁ := Real.sqrt_pos.mpr hγ₁
  by_cases hopp : a ≤ 0 ∧ 0 ≤ b
  · have hsum : |a| + |b| = |a - b| := by
      rw [abs_of_nonpos hopp.1, abs_of_nonneg hopp.2, abs_of_nonpos (by linarith)]; ring
    have h1 : |a / Real.sqrt (c₀ + γ₀ * a ^ 2)| ≤ |a| / Real.sqrt γ₁ := by
      rw [abs_div, abs_of_pos (Real.sqrt_pos.mpr (hγ₁.trans_le hA))]
      exact div_le_div_of_nonneg_left (abs_nonneg a) hsq_γ (Real.sqrt_le_sqrt hA)
    have h2 : |b / Real.sqrt (c₀ + γ₀ * b ^ 2)| ≤ |b| / Real.sqrt γ₁ := by
      rw [abs_div, abs_of_pos (Real.sqrt_pos.mpr (hγ₁.trans_le hB))]
      exact div_le_div_of_nonneg_left (abs_nonneg b) hsq_γ (Real.sqrt_le_sqrt hB)
    calc |a / Real.sqrt (c₀ + γ₀ * a ^ 2) - b / Real.sqrt (c₀ + γ₀ * b ^ 2)|
      _ ≤ |a| / Real.sqrt γ₁ + |b| / Real.sqrt γ₁ := (abs_sub _ _).trans (add_le_add h1 h2)
      _ = |a - b| / Real.sqrt γ₁ := by rw [← add_div, hsum]
  · wlog ha : 0 < a generalizing a b
    · have hb_neg : b < 0 := by
        rcases lt_or_ge b 0 with hb | hb
        · exact hb
        · exact False.elim (hopp ⟨le_of_not_gt ha, hb⟩)
      have h := this (a := -b) (b := -a) (by simpa using hB) (by simpa using hA)
        (neg_le_neg hab) (fun hc ↦ by linarith [hc.1, hb_neg]) (neg_pos.mpr hb_neg)
      have hlhs : |(-b) / Real.sqrt (c₀ + γ₀ * (-b) ^ 2) -
          (-a) / Real.sqrt (c₀ + γ₀ * (-a) ^ 2)| =
          |a / Real.sqrt (c₀ + γ₀ * a ^ 2) - b / Real.sqrt (c₀ + γ₀ * b ^ 2)| := by
        simp only [neg_sq]
        exact congrArg abs (by ring)
      have hrhs : |-b - -a| = |a - b| := congrArg abs (by ring)
      rwa [hlhs, hrhs] at h
    let A := c₀ + γ₀ * a ^ 2
    let B := c₀ + γ₀ * b ^ 2
    have hb_pos : 0 < b := ha.trans_le hab
    have hAB : A ≤ B := add_le_add le_rfl
      (mul_le_mul_of_nonneg_left ((sq_le_sq₀ ha.le hb_pos.le).mpr hab) hγ₀)
    have hA_pos : 0 < A := hγ₁.trans_le hA
    have hB_pos : 0 < B := hA_pos.trans_le hAB
    have hmono : a / Real.sqrt A ≤ b / Real.sqrt B := by
      refine (sq_le_sq₀ (by positivity) (by positivity)).mp ?_
      rw [div_pow, div_pow, Real.sq_sqrt hA_pos.le, Real.sq_sqrt hB_pos.le,
        div_le_div_iff₀ hA_pos hB_pos]
      have hab2 : a ^ 2 ≤ b ^ 2 := (sq_le_sq₀ ha.le hb_pos.le).mpr hab
      dsimp only [A, B]; nlinarith
    have hupper : b / Real.sqrt B ≤ b / Real.sqrt A :=
      div_le_div_of_nonneg_left hb_pos.le (Real.sqrt_pos.mpr hA_pos) (Real.sqrt_le_sqrt hAB)
    rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hmono), abs_sub_comm a b,
      abs_of_nonneg (sub_nonneg.mpr hab)]
    calc b / Real.sqrt B - a / Real.sqrt A
      _ ≤ (b - a) / Real.sqrt A := (sub_le_sub_right hupper _).trans_eq (sub_div b a _).symm
      _ ≤ (b - a) / Real.sqrt γ₁ :=
          div_le_div_of_nonneg_left (sub_nonneg.mpr hab) hsq_γ (Real.sqrt_le_sqrt hA)

private lemma coord_vecAdaptiveDir_sub_le_sharp {c c' γ₀ γ₁ μ a b : ℝ}
    (hc : 0 ≤ c) (hc' : 0 ≤ c') (hγ₀ : 0 ≤ γ₀) (hγ₁ : 0 < γ₁) (hμ : 0 ≤ μ)
    (ha : |a| ≤ μ) (hb : |b| ≤ μ)
    (hA : γ₁ ≤ c + γ₀ * a ^ 2) (hB : γ₁ ≤ c' + γ₀ * b ^ 2) :
    |a / Real.sqrt (c + γ₀ * a ^ 2) - b / Real.sqrt (c' + γ₀ * b ^ 2)| ≤
      |a - b| / Real.sqrt γ₁ + μ / (2 * Real.sqrt γ₁ * γ₁) * |c - c'| := by
  wlog hle : c ≤ c' generalizing c c' a b
  · rw [abs_sub_comm, abs_sub_comm a b, abs_sub_comm c c']
    exact this hc' hc hb ha hB hA (le_of_not_ge hle)
  let M_mid := c' + γ₀ * a ^ 2
  have hM : γ₁ ≤ M_mid := hA.trans (add_le_add hle le_rfl)
  have h1 : |a / Real.sqrt (c + γ₀ * a ^ 2) - a / Real.sqrt M_mid| ≤
      μ / (2 * Real.sqrt γ₁ * γ₁) * |c - c'| := by
    rw [show a / Real.sqrt (c + γ₀ * a ^ 2) - a / Real.sqrt M_mid =
        a * (1 / Real.sqrt (c + γ₀ * a ^ 2) - 1 / Real.sqrt M_mid) by ring, abs_mul]
    have hinv := abs_inv_sqrt_sub_le hγ₁ hA hM
    rw [show |(c + γ₀ * a ^ 2) - M_mid| = |c - c'| by dsimp [M_mid]; ring_nf] at hinv
    exact (mul_le_mul ha hinv (abs_nonneg _) hμ).trans_eq (by ring)
  have h2 := abs_div_sqrt_quad_sub_le hc' hγ₀ hγ₁ hM hB
  exact (abs_sub_le _ _ _).trans ((add_le_add h1 h2).trans_eq (add_comm _ _))

/-- Sharp monotonicity-based same-sample adaptive-direction step bound: valid whenever
$\beta_t v_j + \epsilon \ge 0$ and $\beta_t v'_j + \epsilon \ge 0$ (e.g. $v, v' \ge 0$,
$\epsilon \ge 0$). -/
theorem norm_vecAdaptiveDir_sub_le_same_sharp {f : EuclideanSpace ℝ (Fin d) → Z → ℝ}
    {μ L lam1 ε βt : ℝ} (hf : IsSmoothLipschitzLoss f μ L) (hlam : 0 < lam1 + ε)
    (hβ0 : 0 ≤ βt) (hβ1 : βt ≤ 1) (z : Z) (x x' v v' : EuclideanSpace ℝ (Fin d))
    (hc : ∀ j : Fin d, 0 ≤ βt * v.ofLp j + ε) (hc' : ∀ j : Fin d, 0 ≤ βt * v'.ofLp j + ε)
    (hvNext : ∀ j : Fin d,
      lam1 ≤ (βt • v + (1 - βt) • vecSq (gradient (fun y ↦ f y z) x)).ofLp j)
    (hvNext' : ∀ j : Fin d,
      lam1 ≤ (βt • v' + (1 - βt) • vecSq (gradient (fun y ↦ f y z) x')).ofLp j) :
    let g := gradient (fun y ↦ f y z) x
    let g' := gradient (fun y ↦ f y z) x'
    let vNext := βt • v + (1 - βt) • vecSq g
    let vNext' := βt • v' + (1 - βt) • vecSq g'
    ‖vecAdaptiveDir ε g vNext - vecAdaptiveDir ε g' vNext'‖ ≤
      (L / Real.sqrt (lam1 + ε)) * ‖x - x'‖ +
        (μ * βt / (2 * Real.sqrt (lam1 + ε) * (lam1 + ε))) * ‖v - v'‖ := by
  intro g g' vNext vNext'
  let γ₁ := lam1 + ε
  have hsq_pos : 0 < Real.sqrt γ₁ := Real.sqrt_pos.mpr hlam
  let P : EuclideanSpace ℝ (Fin d) :=
    WithLp.toLp 2 (fun j ↦ |g.ofLp j - g'.ofLp j| / Real.sqrt γ₁)
  let Q : EuclideanSpace ℝ (Fin d) :=
    WithLp.toLp 2 (fun j ↦ (μ * βt / (2 * Real.sqrt γ₁ * γ₁)) * |v.ofLp j - v'.ofLp j|)
  have hcoord : ∀ j : Fin d,
      |(vecAdaptiveDir ε g vNext - vecAdaptiveDir ε g' vNext').ofLp j| ≤ (P + Q).ofLp j := by
    intro j
    simp only [PiLp.sub_apply, PiLp.add_apply, vecAdaptiveDir_ofLp, P, Q]
    have hvj : vNext.ofLp j + ε = (βt * v.ofLp j + ε) + (1 - βt) * g.ofLp j ^ 2 := by
      simp only [vNext, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, vecSq_ofLp]; ring
    have hvj' : vNext'.ofLp j + ε = (βt * v'.ofLp j + ε) + (1 - βt) * g'.ofLp j ^ 2 := by
      simp only [vNext', PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, vecSq_ofLp]; ring
    rw [hvj, hvj']
    have hj := coord_vecAdaptiveDir_sub_le_sharp (hc j) (hc' j) (sub_nonneg.mpr hβ1) hlam hf.1
      ((PiLp.norm_apply_le g j).trans (hf.norm_gradient_le z x))
      ((PiLp.norm_apply_le g' j).trans (hf.norm_gradient_le z x'))
      (by linarith [hvNext j]) (by linarith [hvNext' j])
    rw [show |(βt * v.ofLp j + ε) - (βt * v'.ofLp j + ε)| = βt * |v.ofLp j - v'.ofLp j| by
      rw [show (βt * v.ofLp j + ε) - (βt * v'.ofLp j + ε) = βt * (v.ofLp j - v'.ofLp j) by ring,
        abs_mul, abs_of_nonneg hβ0]] at hj
    exact hj.trans_eq (by ring)
  have hle_PQ : ‖vecAdaptiveDir ε g vNext - vecAdaptiveDir ε g' vNext'‖ ≤ ‖P + Q‖ := by
    rw [← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _), EuclideanSpace.real_norm_sq_eq,
      EuclideanSpace.real_norm_sq_eq]
    exact sum_le_sum fun j _ ↦ by
      simpa [sq_abs] using
        (sq_le_sq₀ (abs_nonneg _) ((abs_nonneg _).trans (hcoord j))).mpr (hcoord j)
  have hnorm_P : ‖P‖ ≤ (L / Real.sqrt γ₁) * ‖x - x'‖ := by
    have hP1 : ‖P‖ ≤ (1 / Real.sqrt γ₁) * ‖g - g'‖ :=
      norm_le_mul_norm_of_coord_le (by positivity) fun j ↦ by
        simp only [P, PiLp.sub_apply, abs_div, abs_of_pos hsq_pos, abs_abs]
        rw [one_div_mul_eq_div]
    calc ‖P‖ ≤ (1 / Real.sqrt γ₁) * (L * ‖x - x'‖) :=
          hP1.trans (mul_le_mul_of_nonneg_left (hf.2.2.2.2 z x x') (by positivity))
      _ = (L / Real.sqrt γ₁) * ‖x - x'‖ := by ring
  have hnorm_Q : ‖Q‖ ≤ (μ * βt / (2 * Real.sqrt γ₁ * γ₁)) * ‖v - v'‖ :=
    norm_le_mul_norm_of_coord_le (div_nonneg (mul_nonneg hf.1 hβ0) (by positivity)) fun j ↦ by
      have hc0 : 0 ≤ μ * βt / (2 * Real.sqrt γ₁ * γ₁) :=
        div_nonneg (mul_nonneg hf.1 hβ0) (by positivity)
      simp [Q, abs_mul, abs_of_nonneg hc0]
  exact hle_PQ.trans ((norm_add_le P Q).trans (add_le_add hnorm_P hnorm_Q))

/-- Deterministic different-sample adaptive-direction step bound (`main.tex` lines 2128–2139). -/
theorem norm_vecAdaptiveDir_sub_le_diff {f : EuclideanSpace ℝ (Fin d) → Z → ℝ}
    {μ L lam1 ε : ℝ} (hf : IsSmoothLipschitzLoss f μ L) (hlam : 0 < lam1 + ε)
    (z z' : Z) (x x' vNext vNext' : EuclideanSpace ℝ (Fin d))
    (hvNext : ∀ j : Fin d, lam1 ≤ vNext.ofLp j) (hvNext' : ∀ j : Fin d, lam1 ≤ vNext'.ofLp j) :
    ‖vecAdaptiveDir ε (gradient (fun y ↦ f y z) x) vNext -
        vecAdaptiveDir ε (gradient (fun y ↦ f y z') x') vNext'‖ ≤
      2 * μ / Real.sqrt (lam1 + ε) := by
  have hsq_pos : 0 < Real.sqrt (lam1 + ε) := Real.sqrt_pos.mpr hlam
  have hsingle : ∀ (z₀ : Z) (x₀ v₀ : EuclideanSpace ℝ (Fin d)),
      (∀ j : Fin d, lam1 ≤ v₀.ofLp j) →
      ‖vecAdaptiveDir ε (gradient (fun y ↦ f y z₀) x₀) v₀‖ ≤ μ / Real.sqrt (lam1 + ε) := by
    intro z₀ x₀ v₀ hv₀
    have h1 : ‖vecAdaptiveDir ε (gradient (fun y ↦ f y z₀) x₀) v₀‖ ≤
        (1 / Real.sqrt (lam1 + ε)) * ‖gradient (fun y ↦ f y z₀) x₀‖ :=
      norm_le_mul_norm_of_coord_le (by positivity) fun j ↦ by
        simp only [vecAdaptiveDir_ofLp, abs_div, one_div_mul_eq_div]
        rw [abs_of_pos (Real.sqrt_pos.mpr (hlam.trans_le (by linarith [hv₀ j])))]
        exact div_le_div_of_nonneg_left (abs_nonneg _) hsq_pos
          (Real.sqrt_le_sqrt (by linarith [hv₀ j]))
    exact (h1.trans (mul_le_mul_of_nonneg_left (hf.norm_gradient_le z₀ x₀)
      (by positivity))).trans_eq (one_div_mul_eq_div _ _)
  exact (norm_sub_le _ _).trans
    ((add_le_add (hsingle z x vNext hvNext) (hsingle z' x' vNext' hvNext')).trans_eq (by ring))

/-- Extracting coordinatewise second-moment bounds on every potential next-step index `k : Fin n`
at prefix `ω` via `Function.update ω t k` (reusable for both `aomTraj` and `adamwTraj`). -/
theorem hasSecondMomentBounds_step_of_dependsOnPrefix {n : ℕ}
    {traj traj' : (ℕ → Fin n) → ℕ → EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)}
    {stepS stepS' : (ℕ → Fin n) → Fin n → EuclideanSpace ℝ (Fin d)}
    {lam1 lam2 : ℝ} (hbnd : HasSecondMomentBounds traj traj' lam1 lam2) {t : ℕ}
    (hdep1 : DependsOnPrefix t (fun ω ↦ traj ω t))
    (hdep2 : DependsOnPrefix t (fun ω ↦ traj' ω t))
    (hstep1 : ∀ ω k, traj (Function.update ω t k) t = traj ω t →
      (traj (Function.update ω t k) (t + 1)).2 = stepS ω k)
    (hstep2 : ∀ ω k, traj' (Function.update ω t k) t = traj' ω t →
      (traj' (Function.update ω t k) (t + 1)).2 = stepS' ω k)
    (ω : ℕ → Fin n) (k : Fin n) (j : Fin d) :
    lam1 ≤ (stepS ω k).ofLp j ∧ (stepS ω k).ofLp j ≤ lam2 ∧
      lam1 ≤ (stepS' ω k).ofLp j ∧ (stepS' ω k).ofLp j ≤ lam2 := by
  have hagree : ∀ s < t, Function.update ω t k s = ω s := fun s hs ↦ by simp [hs.ne]
  rw [← hstep1 ω k (hdep1 _ ω hagree), ← hstep2 ω k (hdep2 _ ω hagree)]
  exact hbnd.2.2 (Function.update ω t k) (t + 1) j (Nat.succ_le_succ (Nat.zero_le t))

private lemma norm_sub_smul_sub_le {E : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E]
    {c : ℝ} (hc : 0 ≤ c) (x x' d₁ d₂ : E) :
    ‖(x - c • d₁) - (x' - c • d₂)‖ ≤ ‖x - x'‖ + c * ‖d₁ - d₂‖ := by
  have hrew : (x - c • d₁) - (x' - c • d₂) = (x - x') - c • (d₁ - d₂) := by rw [smul_sub]; abel
  rw [hrew]
  exact (norm_sub_le _ _).trans_eq (by rw [norm_smul, Real.norm_of_nonneg hc])

/-- General conditional parameter-distance recurrence for `aomTraj` given any prefix-`t₀` event
`E` (`t₀ ≤ t`). -/
theorem cond_paramDist_aomTraj_succ_le {n : ℕ} (hn : 0 < n) (η β : ℕ → ℝ) (ε : ℝ)
    {f : EuclideanSpace ℝ (Fin d) → Z → ℝ} {μ L lam1 lam2 : ℝ}
    (hf : IsSmoothLipschitzLoss f μ L)
    {init : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)}
    {S S' : Fin n → Z} {iStar : Fin n} (hS : DifferAtOne S S' iStar)
    (hbnd : HasSecondMomentBounds (aomTraj η β ε f init S) (aomTraj η β ε f init S') lam1 lam2)
    (hlam : 0 < lam1 + ε) {t₀ t : ℕ} (ht : t₀ ≤ t)
    {E : Set (ℕ → Fin n)} (hE : DependsOnPrefix t₀ (fun ω ↦ ω ∈ E))
    (hη : 0 ≤ η (t + 1)) (hβ0 : 0 ≤ β (t + 1)) (hβ1 : β (t + 1) ≤ 1) :
    let traj := aomTraj η β ε f init S
    let traj' := aomTraj η β ε f init S'
    (∫ ω, paramDist traj traj' ω (t + 1) ∂(aomIndexMeasure n)[|E]) ≤
      (1 + η (t + 1) * constUt n L μ lam1 ε (β (t + 1))) *
          (∫ ω, paramDist traj traj' ω t ∂(aomIndexMeasure n)[|E]) +
        η (t + 1) * constVt n μ lam1 ε (β (t + 1)) *
          (∫ ω, secondMomentDist traj traj' ω t ∂(aomIndexMeasure n)[|E]) +
        (1 / (n : ℝ)) * (η (t + 1) * constY μ lam1 ε) := by
  intro traj traj'
  have : NeZero n := ⟨hn.ne'⟩
  have hdep1 : DependsOnPrefix t (fun ω ↦ traj ω t) := dependsOnPrefix_aomTraj η β ε f init S t
  have hdep2 : DependsOnPrefix t (fun ω ↦ traj' ω t) := dependsOnPrefix_aomTraj η β ε f init S' t
  let vStep : (ℕ → Fin n) → Fin n → EuclideanSpace ℝ (Fin d) := fun ω k ↦
    β (t + 1) • (traj ω t).2 + (1 - β (t + 1)) • vecSq (gradient (fun y ↦ f y (S k)) (traj ω t).1)
  let vStep' : (ℕ → Fin n) → Fin n → EuclideanSpace ℝ (Fin d) := fun ω k ↦
    β (t + 1) • (traj' ω t).2 +
      (1 - β (t + 1)) • vecSq (gradient (fun y ↦ f y (S' k)) (traj' ω t).1)
  let R : (ℕ → Fin n) → Fin n → ℝ := fun ω k ↦
    ‖vecAdaptiveDir ε (gradient (fun y ↦ f y (S k)) (traj ω t).1) (vStep ω k) -
      vecAdaptiveDir ε (gradient (fun y ↦ f y (S' k)) (traj' ω t).1) (vStep' ω k)‖
  have hv_bnd : ∀ ω k j, lam1 ≤ (vStep ω k).ofLp j ∧ lam1 ≤ (vStep' ω k).ofLp j := fun ω k j ↦ by
    have h := hasSecondMomentBounds_step_of_dependsOnPrefix hbnd hdep1 hdep2
      (stepS := vStep) (stepS' := vStep')
      (fun ω₀ k₀ heq ↦ by simp [traj, aomTraj_succ, aomStep_def, heq, vStep])
      (fun ω₀ k₀ heq ↦ by simp [traj', aomTraj_succ, aomStep_def, heq, vStep']) ω k j
    exact ⟨h.1, h.2.2.1⟩
  have hR_dep : ∀ k : Fin n, DependsOnPrefix t (fun ω ↦ R ω k) := fun k ω ω' hω ↦ by
    have e1 : traj ω t = traj ω' t := hdep1 ω ω' hω
    have e2 : traj' ω t = traj' ω' t := hdep2 ω ω' hω
    dsimp only [R, vStep, vStep']; rw [e1, e2]
  have hpt : ∀ ω, paramDist traj traj' ω (t + 1) ≤
      paramDist traj traj' ω t + η (t + 1) * R ω (ω t) := fun ω ↦ by
    simp only [paramDist_def, traj, traj', aomTraj_succ, aomStep_def]
    exact norm_sub_smul_sub_le hη _ _ _ _
  let A := (L / Real.sqrt (lam1 + ε)) * (1 + μ ^ 2 * (1 - β (t + 1)) / (lam1 + ε))
  let B := μ * β (t + 1) / (2 * Real.sqrt (lam1 + ε) * (lam1 + ε))
  let C := 2 * μ / Real.sqrt (lam1 + ε)
  have hR_int_bound := cond_integral_step_le_of_differAtOne hn iStar ht hE hR_dep
    (hdep1.paramDist hdep2) (hdep1.secondMomentDist hdep2)
    (div_nonneg (mul_nonneg zero_le_two hf.1) (Real.sqrt_nonneg _) : 0 ≤ C)
    (A := A) (B := B)
    (fun ω k hk ↦ by
      have hSk : S' k = S k := (hS k hk).symm
      dsimp only [R, vStep, vStep', A, B]; rw [hSk, paramDist_def, secondMomentDist_def]
      exact norm_vecAdaptiveDir_sub_le_same hf hlam hβ0 hβ1 (S k)
        (traj ω t).1 (traj' ω t).1 (traj ω t).2 (traj' ω t).2
        (fun j ↦ (hv_bnd ω k j).1) (fun j ↦ by rw [← hSk]; exact (hv_bnd ω k j).2))
    (fun ω ↦ norm_vecAdaptiveDir_sub_le_diff hf hlam (S iStar) (S' iStar)
      (traj ω t).1 (traj' ω t).1 (vStep ω iStar) (vStep' ω iStar)
      (fun j ↦ (hv_bnd ω iStar j).1) (fun j ↦ (hv_bnd ω iStar j).2))
  have hR_eval_dep : DependsOnPrefix (t + 1) (fun ω ↦ R ω (ω t)) := fun ω ω' hω ↦ by
    dsimp only
    rw [hω t (Nat.lt_succ_self t)]
    exact hR_dep (ω' t) ω ω' fun s hs ↦ hω s (Nat.lt_succ_of_lt hs)
  have hδ_int : Integrable (fun ω ↦ paramDist traj traj' ω t) (aomIndexMeasure n)[|E] :=
    (hdep1.paramDist hdep2).integrable _
  have hR_int : Integrable (fun ω ↦ R ω (ω t)) (aomIndexMeasure n)[|E] :=
    hR_eval_dep.integrable _
  have h1 : (∫ ω, paramDist traj traj' ω (t + 1) ∂(aomIndexMeasure n)[|E]) ≤
      (∫ ω, paramDist traj traj' ω t ∂(aomIndexMeasure n)[|E]) +
        η (t + 1) * ∫ ω, R ω (ω t) ∂(aomIndexMeasure n)[|E] := by
    refine (integral_mono
      (((dependsOnPrefix_aomTraj η β ε f init S (t + 1)).paramDist
        (dependsOnPrefix_aomTraj η β ε f init S' (t + 1))).integrable _)
      (Integrable.add hδ_int (hR_int.const_mul _)) hpt).trans_eq ?_
    change (∫ ω, (paramDist traj traj' ω t + η (t + 1) * R ω (ω t)) ∂(aomIndexMeasure n)[|E]) = _
    rw [integral_add hδ_int (hR_int.const_mul _), integral_const_mul]
  have h2 := mul_le_mul_of_nonneg_left hR_int_bound hη
  have hUt : (1 - 1 / (n : ℝ)) * A = constUt n L μ lam1 ε (β (t + 1)) := by
    change (1 - 1 / (n : ℝ)) * A =
      (1 - 1 / (n : ℝ)) * (L / Real.sqrt (lam1 + ε)) * (1 + μ ^ 2 * (1 - β (t + 1)) / (lam1 + ε))
    dsimp only [A]; ring
  have hVt : (1 - 1 / (n : ℝ)) * B = constVt n μ lam1 ε (β (t + 1)) := rfl
  have hY : C = constY μ lam1 ε := rfl
  linarith [h1, h2,
    show η (t + 1) * ((1 - 1 / (n : ℝ)) *
        (A * ∫ ω, paramDist traj traj' ω t ∂(aomIndexMeasure n)[|E] +
          B * ∫ ω, secondMomentDist traj traj' ω t ∂(aomIndexMeasure n)[|E]) +
        (1 / (n : ℝ)) * C) =
      η (t + 1) * constUt n L μ lam1 ε (β (t + 1)) *
        (∫ ω, paramDist traj traj' ω t ∂(aomIndexMeasure n)[|E]) +
      η (t + 1) * constVt n μ lam1 ε (β (t + 1)) *
        (∫ ω, secondMomentDist traj traj' ω t ∂(aomIndexMeasure n)[|E]) +
      (1 / (n : ℝ)) * (η (t + 1) * constY μ lam1 ε) by rw [← hUt, ← hVt, ← hY]; ring]

/-- Theorem 2 (`\label{theorem2}`, `main.tex` lines 563–571) for `condParamDist`. -/
theorem condParamDist_succ_le {n : ℕ} (hn : 0 < n) (η β : ℕ → ℝ) (ε : ℝ)
    {f : EuclideanSpace ℝ (Fin d) → Z → ℝ} {μ L lam1 lam2 : ℝ}
    (hf : IsSmoothLipschitzLoss f μ L)
    (init : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d))
    {S S' : Fin n → Z} {iStar : Fin n} (hS : DifferAtOne S S' iStar)
    (hbnd : HasSecondMomentBounds (aomTraj η β ε f init S) (aomTraj η β ε f init S') lam1 lam2)
    (hlam : 0 < lam1 + ε) {t₀ t : ℕ} (ht : t₀ ≤ t)
    (hη : 0 ≤ η (t + 1)) (hβ0 : 0 ≤ β (t + 1)) (hβ1 : β (t + 1) ≤ 1) :
    let traj := aomTraj η β ε f init S
    let traj' := aomTraj η β ε f init S'
    condParamDist traj traj' t₀ (t + 1) ≤
      (1 + η (t + 1) * constUt n L μ lam1 ε (β (t + 1))) * condParamDist traj traj' t₀ t +
        η (t + 1) * constVt n μ lam1 ε (β (t + 1)) * condSecondMomentDist traj traj' t₀ t +
        (1 / (n : ℝ)) * (η (t + 1) * constY μ lam1 ε) := by
  intro traj traj'
  rw [condParamDist_def, condParamDist_def, condSecondMomentDist_def]
  exact cond_paramDist_aomTraj_succ_le hn η β ε hf hS hbnd hlam ht
    ((dependsOnPrefix_aomTraj η β ε f init S t₀).mem_zeroParamDistEvent
      (dependsOnPrefix_aomTraj η β ε f init S' t₀)) hη hβ0 hβ1

/-- Theorem 2 for `stateCondParamDist` conditioned on `zeroStateDistEvent`. -/
theorem stateCondParamDist_succ_le {n : ℕ} (hn : 0 < n) (η β : ℕ → ℝ) (ε : ℝ)
    {f : EuclideanSpace ℝ (Fin d) → Z → ℝ} {μ L lam1 lam2 : ℝ}
    (hf : IsSmoothLipschitzLoss f μ L)
    (init : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d))
    {S S' : Fin n → Z} {iStar : Fin n} (hS : DifferAtOne S S' iStar)
    (hbnd : HasSecondMomentBounds (aomTraj η β ε f init S) (aomTraj η β ε f init S') lam1 lam2)
    (hlam : 0 < lam1 + ε) {t₀ t : ℕ} (ht : t₀ ≤ t)
    (hη : 0 ≤ η (t + 1)) (hβ0 : 0 ≤ β (t + 1)) (hβ1 : β (t + 1) ≤ 1) :
    let traj := aomTraj η β ε f init S
    let traj' := aomTraj η β ε f init S'
    stateCondParamDist traj traj' t₀ (t + 1) ≤
      (1 + η (t + 1) * constUt n L μ lam1 ε (β (t + 1))) * stateCondParamDist traj traj' t₀ t +
        η (t + 1) * constVt n μ lam1 ε (β (t + 1)) * stateCondSecondMomentDist traj traj' t₀ t +
        (1 / (n : ℝ)) * (η (t + 1) * constY μ lam1 ε) := by
  intro traj traj'
  rw [stateCondParamDist_def, stateCondParamDist_def, stateCondSecondMomentDist_def]
  exact cond_paramDist_aomTraj_succ_le hn η β ε hf hS hbnd hlam ht
    ((dependsOnPrefix_aomTraj η β ε f init S t₀).mem_zeroStateDistEvent
      (dependsOnPrefix_aomTraj η β ε f init S' t₀)) hη hβ0 hβ1

/-- Theorem 2 for `noHitCondParamDist` conditioned on `noHitEvent iStar t₀`. -/
theorem noHitCondParamDist_succ_le {n : ℕ} (hn : 0 < n) (η β : ℕ → ℝ) (ε : ℝ)
    {f : EuclideanSpace ℝ (Fin d) → Z → ℝ} {μ L lam1 lam2 : ℝ}
    (hf : IsSmoothLipschitzLoss f μ L)
    (init : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d))
    {S S' : Fin n → Z} {iStar : Fin n} (hS : DifferAtOne S S' iStar)
    (hbnd : HasSecondMomentBounds (aomTraj η β ε f init S) (aomTraj η β ε f init S') lam1 lam2)
    (hlam : 0 < lam1 + ε) {t₀ t : ℕ} (ht : t₀ ≤ t)
    (hη : 0 ≤ η (t + 1)) (hβ0 : 0 ≤ β (t + 1)) (hβ1 : β (t + 1) ≤ 1) :
    let traj := aomTraj η β ε f init S
    let traj' := aomTraj η β ε f init S'
    noHitCondParamDist traj traj' iStar t₀ (t + 1) ≤
      (1 + η (t + 1) * constUt n L μ lam1 ε (β (t + 1))) *
          noHitCondParamDist traj traj' iStar t₀ t +
        η (t + 1) * constVt n μ lam1 ε (β (t + 1)) *
          noHitCondSecondMomentDist traj traj' iStar t₀ t +
        (1 / (n : ℝ)) * (η (t + 1) * constY μ lam1 ε) := by
  intro traj traj'
  rw [noHitCondParamDist_def, noHitCondParamDist_def, noHitCondSecondMomentDist_def]
  exact cond_paramDist_aomTraj_succ_le hn η β ε hf hS hbnd hlam ht
    (dependsOnPrefix_mem_noHitEvent iStar t₀) hη hβ0 hβ1

/-- General conditional second-moment recurrence for any trajectory pair `(traj, traj')` whose
`.2` update is `β (t + 1) • v_t + (1 - β (t + 1)) • vecSq g_t` (reusable for `aomTraj` and
`adamwTraj`). -/
theorem cond_secondMomentDist_succ_le_of_step {n : ℕ} (hn : 0 < n) (β : ℕ → ℝ)
    {f : EuclideanSpace ℝ (Fin d) → Z → ℝ} {μ L : ℝ} (hf : IsSmoothLipschitzLoss f μ L)
    {traj traj' : (ℕ → Fin n) → ℕ → EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)}
    {S S' : Fin n → Z} {iStar : Fin n} (hS : DifferAtOne S S' iStar)
    {t₀ t : ℕ} (ht : t₀ ≤ t) {E : Set (ℕ → Fin n)} (hE : DependsOnPrefix t₀ (fun ω ↦ ω ∈ E))
    (hdep1 : DependsOnPrefix t (fun ω ↦ traj ω t))
    (hdep2 : DependsOnPrefix t (fun ω ↦ traj' ω t))
    (hdep1_succ : DependsOnPrefix (t + 1) (fun ω ↦ traj ω (t + 1)))
    (hdep2_succ : DependsOnPrefix (t + 1) (fun ω ↦ traj' ω (t + 1)))
    (hv1 : ∀ ω, (traj ω (t + 1)).2 =
      β (t + 1) • (traj ω t).2 +
        (1 - β (t + 1)) • vecSq (gradient (fun y ↦ f y (S (ω t))) (traj ω t).1))
    (hv2 : ∀ ω, (traj' ω (t + 1)).2 =
      β (t + 1) • (traj' ω t).2 +
        (1 - β (t + 1)) • vecSq (gradient (fun y ↦ f y (S' (ω t))) (traj' ω t).1))
    (hβ0 : 0 ≤ β (t + 1)) (hβ1 : β (t + 1) ≤ 1) :
    (∫ ω, secondMomentDist traj traj' ω (t + 1) ∂(aomIndexMeasure n)[|E]) ≤
      (1 - β (t + 1)) * constW n L μ * (∫ ω, paramDist traj traj' ω t ∂(aomIndexMeasure n)[|E]) +
        β (t + 1) * (∫ ω, secondMomentDist traj traj' ω t ∂(aomIndexMeasure n)[|E]) +
        (1 / (n : ℝ)) * ((1 - β (t + 1)) * constZ μ) := by
  have : NeZero n := ⟨hn.ne'⟩
  let N : (ℕ → Fin n) → Fin n → ℝ := fun ω k ↦
    ‖vecSq (gradient (fun y ↦ f y (S k)) (traj ω t).1) -
      vecSq (gradient (fun y ↦ f y (S' k)) (traj' ω t).1)‖
  have hN_dep : ∀ k : Fin n, DependsOnPrefix t (fun ω ↦ N ω k) := fun k ω ω' hω ↦ by
    have e1 : traj ω t = traj ω' t := hdep1 ω ω' hω
    have e2 : traj' ω t = traj' ω' t := hdep2 ω ω' hω
    dsimp only [N]; rw [e1, e2]
  have hpt : ∀ ω, secondMomentDist traj traj' ω (t + 1) ≤
      β (t + 1) * secondMomentDist traj traj' ω t + (1 - β (t + 1)) * N ω (ω t) := fun ω ↦ by
    rw [secondMomentDist_def, secondMomentDist_def, hv1 ω, hv2 ω]
    exact norm_smul_convex_sub_le hβ0 hβ1 _ _ _ _
  have hN_bound := cond_integral_step_le_of_differAtOne hn iStar ht hE hN_dep
    (hdep1.paramDist hdep2) (hdep1.secondMomentDist hdep2)
    (mul_nonneg zero_le_two (sq_nonneg μ)) (A := 2 * L * μ) (B := 0)
    (fun ω k hk ↦ by
      dsimp only [N]; rw [(hS k hk).symm, zero_mul, add_zero, paramDist_def]
      exact norm_vecSq_gradient_sub_le hf (S k) (traj ω t).1 (traj' ω t).1)
    (fun ω ↦ by
      dsimp only [N]
      have hg2 : ‖gradient (fun y ↦ f y (S iStar)) (traj ω t).1‖ ^ 2 ≤ μ ^ 2 :=
        (sq_le_sq₀ (norm_nonneg _) hf.1).mpr (hf.norm_gradient_le _ _)
      have hg'2 : ‖gradient (fun y ↦ f y (S' iStar)) (traj' ω t).1‖ ^ 2 ≤ μ ^ 2 :=
        (sq_le_sq₀ (norm_nonneg _) hf.1).mpr (hf.norm_gradient_le _ _)
      exact (norm_sub_le _ _).trans
        ((add_le_add (norm_vecSq_le _) (norm_vecSq_le _)).trans (by linarith)))
  have hN_eval_dep : DependsOnPrefix (t + 1) (fun ω ↦ N ω (ω t)) := fun ω ω' hω ↦ by
    dsimp only
    rw [hω t (Nat.lt_succ_self t)]
    exact hN_dep (ω' t) ω ω' fun s hs ↦ hω s (Nat.lt_succ_of_lt hs)
  have hσ_int : Integrable (fun ω ↦ secondMomentDist traj traj' ω t) (aomIndexMeasure n)[|E] :=
    (hdep1.secondMomentDist hdep2).integrable _
  have hN_int : Integrable (fun ω ↦ N ω (ω t)) (aomIndexMeasure n)[|E] :=
    hN_eval_dep.integrable _
  have h1 : (∫ ω, secondMomentDist traj traj' ω (t + 1) ∂(aomIndexMeasure n)[|E]) ≤
      β (t + 1) * (∫ ω, secondMomentDist traj traj' ω t ∂(aomIndexMeasure n)[|E]) +
        (1 - β (t + 1)) * ∫ ω, N ω (ω t) ∂(aomIndexMeasure n)[|E] := by
    refine (integral_mono ((hdep1_succ.secondMomentDist hdep2_succ).integrable _)
      (Integrable.add (hσ_int.const_mul _) (hN_int.const_mul _)) hpt).trans_eq ?_
    change (∫ ω, (β (t + 1) * secondMomentDist traj traj' ω t + (1 - β (t + 1)) * N ω (ω t))
      ∂(aomIndexMeasure n)[|E]) = _
    rw [integral_add (hσ_int.const_mul _) (hN_int.const_mul _), integral_const_mul,
      integral_const_mul]
  have h2 := mul_le_mul_of_nonneg_left hN_bound (sub_nonneg.mpr hβ1)
  have hW : (1 - 1 / (n : ℝ)) * (2 * L * μ) = constW n L μ := by
    change (1 - 1 / (n : ℝ)) * (2 * L * μ) = 2 * (1 - 1 / (n : ℝ)) * L * μ; ring
  have hZ : 2 * μ ^ 2 = constZ μ := rfl
  linarith [h1, h2,
    show (1 - β (t + 1)) * ((1 - 1 / (n : ℝ)) *
        (2 * L * μ * ∫ ω, paramDist traj traj' ω t ∂(aomIndexMeasure n)[|E] +
          0 * ∫ ω, secondMomentDist traj traj' ω t ∂(aomIndexMeasure n)[|E]) +
        (1 / (n : ℝ)) * (2 * μ ^ 2)) =
      (1 - β (t + 1)) * constW n L μ *
        (∫ ω, paramDist traj traj' ω t ∂(aomIndexMeasure n)[|E]) +
      (1 / (n : ℝ)) * ((1 - β (t + 1)) * constZ μ) by rw [← hW, ← hZ]; ring]

private lemma cond_secondMomentDist_aomTraj_succ_le {n : ℕ} (hn : 0 < n) (η β : ℕ → ℝ) (ε : ℝ)
    {f : EuclideanSpace ℝ (Fin d) → Z → ℝ} {μ L : ℝ} (hf : IsSmoothLipschitzLoss f μ L)
    (init : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d))
    {S S' : Fin n → Z} {iStar : Fin n} (hS : DifferAtOne S S' iStar)
    {t₀ t : ℕ} (ht : t₀ ≤ t) {E : Set (ℕ → Fin n)} (hE : DependsOnPrefix t₀ (fun ω ↦ ω ∈ E))
    (hβ0 : 0 ≤ β (t + 1)) (hβ1 : β (t + 1) ≤ 1) :
    let traj := aomTraj η β ε f init S
    let traj' := aomTraj η β ε f init S'
    (∫ ω, secondMomentDist traj traj' ω (t + 1) ∂(aomIndexMeasure n)[|E]) ≤
      (1 - β (t + 1)) * constW n L μ * (∫ ω, paramDist traj traj' ω t ∂(aomIndexMeasure n)[|E]) +
        β (t + 1) * (∫ ω, secondMomentDist traj traj' ω t ∂(aomIndexMeasure n)[|E]) +
        (1 / (n : ℝ)) * ((1 - β (t + 1)) * constZ μ) :=
  cond_secondMomentDist_succ_le_of_step hn β hf hS ht hE
    (dependsOnPrefix_aomTraj η β ε f init S t) (dependsOnPrefix_aomTraj η β ε f init S' t)
    (dependsOnPrefix_aomTraj η β ε f init S (t + 1))
    (dependsOnPrefix_aomTraj η β ε f init S' (t + 1))
    (fun _ ↦ by simp [aomTraj_succ, aomStep_def])
    (fun _ ↦ by simp [aomTraj_succ, aomStep_def]) hβ0 hβ1

/-- Theorem 3 (`\label{theorem3}`, `main.tex` lines 605–610) for `condSecondMomentDist`. -/
theorem condSecondMomentDist_succ_le {n : ℕ} (hn : 0 < n) (η β : ℕ → ℝ) (ε : ℝ)
    {f : EuclideanSpace ℝ (Fin d) → Z → ℝ} {μ L : ℝ} (hf : IsSmoothLipschitzLoss f μ L)
    (init : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d))
    {S S' : Fin n → Z} {iStar : Fin n} (hS : DifferAtOne S S' iStar)
    {t₀ t : ℕ} (ht : t₀ ≤ t) (hβ0 : 0 ≤ β (t + 1)) (hβ1 : β (t + 1) ≤ 1) :
    let traj := aomTraj η β ε f init S
    let traj' := aomTraj η β ε f init S'
    condSecondMomentDist traj traj' t₀ (t + 1) ≤
      (1 - β (t + 1)) * constW n L μ * condParamDist traj traj' t₀ t +
        β (t + 1) * condSecondMomentDist traj traj' t₀ t +
        (1 / (n : ℝ)) * ((1 - β (t + 1)) * constZ μ) := by
  intro traj traj'
  rw [condSecondMomentDist_def, condParamDist_def, condSecondMomentDist_def]
  exact cond_secondMomentDist_aomTraj_succ_le hn η β ε hf init hS ht
    ((dependsOnPrefix_aomTraj η β ε f init S t₀).mem_zeroParamDistEvent
      (dependsOnPrefix_aomTraj η β ε f init S' t₀)) hβ0 hβ1

/-- Theorem 3 for `stateCondSecondMomentDist` conditioned on `zeroStateDistEvent`. -/
theorem stateCondSecondMomentDist_succ_le {n : ℕ} (hn : 0 < n) (η β : ℕ → ℝ) (ε : ℝ)
    {f : EuclideanSpace ℝ (Fin d) → Z → ℝ} {μ L : ℝ} (hf : IsSmoothLipschitzLoss f μ L)
    (init : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d))
    {S S' : Fin n → Z} {iStar : Fin n} (hS : DifferAtOne S S' iStar)
    {t₀ t : ℕ} (ht : t₀ ≤ t) (hβ0 : 0 ≤ β (t + 1)) (hβ1 : β (t + 1) ≤ 1) :
    let traj := aomTraj η β ε f init S
    let traj' := aomTraj η β ε f init S'
    stateCondSecondMomentDist traj traj' t₀ (t + 1) ≤
      (1 - β (t + 1)) * constW n L μ * stateCondParamDist traj traj' t₀ t +
        β (t + 1) * stateCondSecondMomentDist traj traj' t₀ t +
        (1 / (n : ℝ)) * ((1 - β (t + 1)) * constZ μ) := by
  intro traj traj'
  rw [stateCondSecondMomentDist_def, stateCondParamDist_def, stateCondSecondMomentDist_def]
  exact cond_secondMomentDist_aomTraj_succ_le hn η β ε hf init hS ht
    ((dependsOnPrefix_aomTraj η β ε f init S t₀).mem_zeroStateDistEvent
      (dependsOnPrefix_aomTraj η β ε f init S' t₀)) hβ0 hβ1

/-- Theorem 3 for `noHitCondSecondMomentDist` conditioned on `noHitEvent iStar t₀`. -/
theorem noHitCondSecondMomentDist_succ_le {n : ℕ} (hn : 0 < n) (η β : ℕ → ℝ) (ε : ℝ)
    {f : EuclideanSpace ℝ (Fin d) → Z → ℝ} {μ L : ℝ} (hf : IsSmoothLipschitzLoss f μ L)
    (init : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d))
    {S S' : Fin n → Z} {iStar : Fin n} (hS : DifferAtOne S S' iStar)
    {t₀ t : ℕ} (ht : t₀ ≤ t) (hβ0 : 0 ≤ β (t + 1)) (hβ1 : β (t + 1) ≤ 1) :
    let traj := aomTraj η β ε f init S
    let traj' := aomTraj η β ε f init S'
    noHitCondSecondMomentDist traj traj' iStar t₀ (t + 1) ≤
      (1 - β (t + 1)) * constW n L μ * noHitCondParamDist traj traj' iStar t₀ t +
        β (t + 1) * noHitCondSecondMomentDist traj traj' iStar t₀ t +
        (1 / (n : ℝ)) * ((1 - β (t + 1)) * constZ μ) := by
  intro traj traj'
  rw [noHitCondSecondMomentDist_def, noHitCondParamDist_def, noHitCondSecondMomentDist_def]
  exact cond_secondMomentDist_aomTraj_succ_le hn η β ε hf init hS ht
    (dependsOnPrefix_mem_noHitEvent iStar t₀) hβ0 hβ1

private lemma twoVec_le_aomMatrix_mulVec {n : ℕ} {L μ lam1 ε ηt βt d0 d1 s0 s1 : ℝ}
    (h1 : d1 ≤ (1 + ηt * constUt n L μ lam1 ε βt) * d0 +
      ηt * constVt n μ lam1 ε βt * s0 + (1 / (n : ℝ)) * (ηt * constY μ lam1 ε))
    (h2 : s1 ≤ (1 - βt) * constW n L μ * d0 + βt * s0 +
      (1 / (n : ℝ)) * ((1 - βt) * constZ μ)) (i : Fin 2) :
    ![d1, s1] i ≤ (aomMatrix n L μ lam1 ε ηt βt *ᵥ ![d0, s0]) i +
      (1 / (n : ℝ)) * ![ηt * constY μ lam1 ε, (1 - βt) * constZ μ] i := by
  fin_cases i
  · simpa only [Fin.zero_eta, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.mulVec, dotProduct, Fin.sum_univ_two, aomMatrix_00, aomMatrix_01, one_div] using h1
  · simpa only [Fin.mk_one, Fin.isValue, Matrix.cons_val_one, Matrix.cons_val_zero, Matrix.mulVec,
      dotProduct, Fin.sum_univ_two, aomMatrix_10, aomMatrix_11, one_div] using h2

/-- Combined 2-vector matrix dynamical inequality (`\label{maineq}`, `main.tex` lines 742–748) for
`(condParamDist, condSecondMomentDist)`. -/
theorem condDist_succ_le_aomMatrix_mulVec {n : ℕ} (hn : 0 < n) (η β : ℕ → ℝ) (ε : ℝ)
    {f : EuclideanSpace ℝ (Fin d) → Z → ℝ} {μ L lam1 lam2 : ℝ}
    (hf : IsSmoothLipschitzLoss f μ L)
    (init : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d))
    {S S' : Fin n → Z} {iStar : Fin n} (hS : DifferAtOne S S' iStar)
    (hbnd : HasSecondMomentBounds (aomTraj η β ε f init S) (aomTraj η β ε f init S') lam1 lam2)
    (hlam : 0 < lam1 + ε) {t₀ t : ℕ} (ht : t₀ ≤ t)
    (hη : 0 ≤ η (t + 1)) (hβ0 : 0 ≤ β (t + 1)) (hβ1 : β (t + 1) ≤ 1) (i : Fin 2) :
    let traj := aomTraj η β ε f init S
    let traj' := aomTraj η β ε f init S'
    ![condParamDist traj traj' t₀ (t + 1), condSecondMomentDist traj traj' t₀ (t + 1)] i ≤
      (aomMatrix n L μ lam1 ε (η (t + 1)) (β (t + 1)) *ᵥ
          ![condParamDist traj traj' t₀ t, condSecondMomentDist traj traj' t₀ t]) i +
        (1 / (n : ℝ)) * ![η (t + 1) * constY μ lam1 ε, (1 - β (t + 1)) * constZ μ] i :=
  twoVec_le_aomMatrix_mulVec
    (condParamDist_succ_le hn η β ε hf init hS hbnd hlam ht hη hβ0 hβ1)
    (condSecondMomentDist_succ_le hn η β ε hf init hS ht hβ0 hβ1) i

/-- Combined 2-vector matrix dynamical inequality for
`(stateCondParamDist, stateCondSecondMomentDist)`. -/
theorem stateCondDist_succ_le_aomMatrix_mulVec {n : ℕ} (hn : 0 < n) (η β : ℕ → ℝ) (ε : ℝ)
    {f : EuclideanSpace ℝ (Fin d) → Z → ℝ} {μ L lam1 lam2 : ℝ}
    (hf : IsSmoothLipschitzLoss f μ L)
    (init : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d))
    {S S' : Fin n → Z} {iStar : Fin n} (hS : DifferAtOne S S' iStar)
    (hbnd : HasSecondMomentBounds (aomTraj η β ε f init S) (aomTraj η β ε f init S') lam1 lam2)
    (hlam : 0 < lam1 + ε) {t₀ t : ℕ} (ht : t₀ ≤ t)
    (hη : 0 ≤ η (t + 1)) (hβ0 : 0 ≤ β (t + 1)) (hβ1 : β (t + 1) ≤ 1) (i : Fin 2) :
    let traj := aomTraj η β ε f init S
    let traj' := aomTraj η β ε f init S'
    ![stateCondParamDist traj traj' t₀ (t + 1), stateCondSecondMomentDist traj traj' t₀ (t + 1)]
        i ≤
      (aomMatrix n L μ lam1 ε (η (t + 1)) (β (t + 1)) *ᵥ
          ![stateCondParamDist traj traj' t₀ t, stateCondSecondMomentDist traj traj' t₀ t]) i +
        (1 / (n : ℝ)) * ![η (t + 1) * constY μ lam1 ε, (1 - β (t + 1)) * constZ μ] i :=
  twoVec_le_aomMatrix_mulVec
    (stateCondParamDist_succ_le hn η β ε hf init hS hbnd hlam ht hη hβ0 hβ1)
    (stateCondSecondMomentDist_succ_le hn η β ε hf init hS ht hβ0 hβ1) i

/-- Combined 2-vector matrix dynamical inequality for
`(noHitCondParamDist, noHitCondSecondMomentDist)`. -/
theorem noHitCondDist_succ_le_aomMatrix_mulVec {n : ℕ} (hn : 0 < n) (η β : ℕ → ℝ) (ε : ℝ)
    {f : EuclideanSpace ℝ (Fin d) → Z → ℝ} {μ L lam1 lam2 : ℝ}
    (hf : IsSmoothLipschitzLoss f μ L)
    (init : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d))
    {S S' : Fin n → Z} {iStar : Fin n} (hS : DifferAtOne S S' iStar)
    (hbnd : HasSecondMomentBounds (aomTraj η β ε f init S) (aomTraj η β ε f init S') lam1 lam2)
    (hlam : 0 < lam1 + ε) {t₀ t : ℕ} (ht : t₀ ≤ t)
    (hη : 0 ≤ η (t + 1)) (hβ0 : 0 ≤ β (t + 1)) (hβ1 : β (t + 1) ≤ 1) (i : Fin 2) :
    let traj := aomTraj η β ε f init S
    let traj' := aomTraj η β ε f init S'
    ![noHitCondParamDist traj traj' iStar t₀ (t + 1),
        noHitCondSecondMomentDist traj traj' iStar t₀ (t + 1)] i ≤
      (aomMatrix n L μ lam1 ε (η (t + 1)) (β (t + 1)) *ᵥ
          ![noHitCondParamDist traj traj' iStar t₀ t,
            noHitCondSecondMomentDist traj traj' iStar t₀ t]) i +
        (1 / (n : ℝ)) * ![η (t + 1) * constY μ lam1 ε, (1 - β (t + 1)) * constZ μ] i :=
  twoVec_le_aomMatrix_mulVec
    (noHitCondParamDist_succ_le hn η β ε hf init hS hbnd hlam ht hη hβ0 hβ1)
    (noHitCondSecondMomentDist_succ_le hn η β ε hf init hS ht hβ0 hβ1) i

end StepAndRecurrences

/-! ### Lemma 3: Euclidean operator-norm bound for `aomMatrix` -/

section Lemma3

private lemma twoByTwo_quad_le {ηt αt Ut Vt D1 W v₁ v₂ : ℝ}
    (hη_nn : 0 ≤ ηt) (hα0 : 0 ≤ αt) (hα1 : αt ≤ 1) (hD1_nn : 0 ≤ D1)
    (hD1_ge : Ut ^ 2 + Vt ^ 2 ≤ D1) :
    ((1 + ηt * Ut) * v₁ + ηt * Vt * v₂) ^ 2 +
        ((1 - (1 - αt)) * W * v₁ + (1 - αt) * v₂) ^ 2 ≤
      (Real.exp (ηt * Real.sqrt D1 + ηt ^ 2 * (D1 / 2) +
        αt * (Real.sqrt (W ^ 2 + 1) + (W ^ 2 + 1) / 2))) ^ 2 * (v₁ ^ 2 + v₂ ^ 2) := by
  have hS_nn : 0 ≤ v₁ ^ 2 + v₂ ^ 2 := by positivity
  have hcs1_sq : (Ut * v₁ + Vt * v₂) ^ 2 ≤ D1 * (v₁ ^ 2 + v₂ ^ 2) :=
    (show (Ut * v₁ + Vt * v₂) ^ 2 ≤ (Ut ^ 2 + Vt ^ 2) * (v₁ ^ 2 + v₂ ^ 2) by
      nlinarith [sq_nonneg (Ut * v₂ - Vt * v₁)]).trans
      (mul_le_mul_of_nonneg_right hD1_ge hS_nn)
  have hcs1_lin : v₁ * (Ut * v₁ + Vt * v₂) ≤ Real.sqrt D1 * (v₁ ^ 2 + v₂ ^ 2) := by
    have hsq : (v₁ * (Ut * v₁ + Vt * v₂)) ^ 2 ≤ (Real.sqrt D1 * (v₁ ^ 2 + v₂ ^ 2)) ^ 2 := by
      rw [mul_pow, mul_pow, Real.sq_sqrt hD1_nn]
      exact (mul_le_mul (by nlinarith [sq_nonneg v₂]) hcs1_sq (sq_nonneg _) hS_nn).trans_eq
        (by ring)
    exact le_of_abs_le
      ((sq_le_sq₀ (abs_nonneg _) (by positivity)).mp (by rw [sq_abs]; exact hsq))
  have hW1_nn : 0 ≤ W ^ 2 + 1 := by positivity
  have hcs2_sq : (W * v₁ - v₂) ^ 2 ≤ (W ^ 2 + 1) * (v₁ ^ 2 + v₂ ^ 2) := by
    nlinarith [sq_nonneg (v₁ + W * v₂)]
  have hcs2_lin : v₂ * (W * v₁ - v₂) ≤ Real.sqrt (W ^ 2 + 1) * (v₁ ^ 2 + v₂ ^ 2) := by
    have hsq : (v₂ * (W * v₁ - v₂)) ^ 2 ≤ (Real.sqrt (W ^ 2 + 1) * (v₁ ^ 2 + v₂ ^ 2)) ^ 2 := by
      rw [mul_pow, mul_pow, Real.sq_sqrt hW1_nn]
      exact (mul_le_mul (by nlinarith [sq_nonneg v₁]) hcs2_sq (sq_nonneg _) hS_nn).trans_eq
        (by ring)
    exact le_of_abs_le
      ((sq_le_sq₀ (abs_nonneg _) (by positivity)).mp (by rw [sq_abs]; exact hsq))
  set X := ηt * Real.sqrt D1 + ηt ^ 2 * (D1 / 2) +
    αt * (Real.sqrt (W ^ 2 + 1) + (W ^ 2 + 1) / 2)
  have hquad : ((1 + ηt * Ut) * v₁ + ηt * Vt * v₂) ^ 2 +
      ((1 - (1 - αt)) * W * v₁ + (1 - αt) * v₂) ^ 2 ≤ (1 + 2 * X) * (v₁ ^ 2 + v₂ ^ 2) := by
    have hrow0 : ((1 + ηt * Ut) * v₁ + ηt * Vt * v₂) ^ 2 =
        v₁ ^ 2 + 2 * ηt * (v₁ * (Ut * v₁ + Vt * v₂)) + ηt ^ 2 * (Ut * v₁ + Vt * v₂) ^ 2 := by ring
    have hrow1 : ((1 - (1 - αt)) * W * v₁ + (1 - αt) * v₂) ^ 2 =
        v₂ ^ 2 + 2 * αt * (v₂ * (W * v₁ - v₂)) + αt ^ 2 * (W * v₁ - v₂) ^ 2 := by ring
    have h2X : (1 + 2 * X) * (v₁ ^ 2 + v₂ ^ 2) =
        (v₁ ^ 2 + v₂ ^ 2) + 2 * ηt * (Real.sqrt D1 * (v₁ ^ 2 + v₂ ^ 2)) +
          ηt ^ 2 * (D1 * (v₁ ^ 2 + v₂ ^ 2)) +
          2 * αt * (Real.sqrt (W ^ 2 + 1) * (v₁ ^ 2 + v₂ ^ 2)) +
          αt * ((W ^ 2 + 1) * (v₁ ^ 2 + v₂ ^ 2)) := by dsimp [X]; ring
    rw [hrow0, hrow1, h2X]
    have ht1 := mul_le_mul_of_nonneg_left hcs1_lin (mul_nonneg zero_le_two hη_nn)
    have ht2 := mul_le_mul_of_nonneg_left hcs1_sq (sq_nonneg ηt)
    have ht3 := mul_le_mul_of_nonneg_left hcs2_lin (mul_nonneg zero_le_two hα0)
    have ht4 : αt ^ 2 * (W * v₁ - v₂) ^ 2 ≤ αt * ((W ^ 2 + 1) * (v₁ ^ 2 + v₂ ^ 2)) :=
      (mul_le_mul_of_nonneg_left hcs2_sq (sq_nonneg αt)).trans
        (mul_le_mul_of_nonneg_right (by nlinarith : αt ^ 2 ≤ αt) (mul_nonneg hW1_nn hS_nn))
    linarith
  have hexp_sq : 1 + 2 * X ≤ (Real.exp X) ^ 2 := by
    calc 1 + 2 * X ≤ Real.exp (2 * X) := by linarith [Real.add_one_le_exp (2 * X)]
      _ = Real.exp (X + X) := by ring_nf
      _ = (Real.exp X) ^ 2 := by rw [Real.exp_add, sq]
  exact hquad.trans (mul_le_mul_of_nonneg_right hexp_sq hS_nn)

/-- Vector-application form of Lemma 3 (`\label{normest}`, Appendix E lines 2208–2241). -/
theorem norm_aomMatrix_mulVec_le {n : ℕ} (hn : 0 < n) {L μ lam1 ε c αt : ℝ} {t : ℕ}
    (hL : 0 ≤ L) (hμ : 0 ≤ μ) (hlam : 0 < lam1 + ε) (hc : 0 ≤ c) (ht : 1 ≤ t)
    (hα0 : 0 ≤ αt) (hα1 : αt ≤ 1) (u : EuclideanSpace ℝ (Fin 2)) :
    ‖Matrix.toEuclideanCLM (n := Fin 2) (𝕜 := ℝ)
        (aomMatrix n L μ lam1 ε (c / (t : ℝ)) (1 - αt)) u‖ ≤
      Real.exp (c / (t : ℝ) * Real.sqrt (constD1 n L μ lam1 ε) +
        c ^ 2 / (t : ℝ) ^ 2 * (constD1 n L μ lam1 ε / 2) +
        αt * constD2 n L μ) * ‖u‖ := by
  have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hn_coeff : 0 ≤ 1 - 1 / (n : ℝ) := by
    have : 1 / (n : ℝ) ≤ 1 := (div_le_one (by positivity)).mpr hn1; linarith
  have hsq_pos : 0 < Real.sqrt (lam1 + ε) := Real.sqrt_pos.mpr hlam
  have hUt_nn : 0 ≤ constUt n L μ lam1 ε (1 - αt) := by
    rw [constUt_def, show 1 - (1 - αt) = αt by ring]; positivity
  have hUt_le : constUt n L μ lam1 ε (1 - αt) ≤ constU n L μ lam1 ε := by
    rw [constUt_def, constU_def]
    refine mul_le_mul_of_nonneg_left ?_ (mul_nonneg hn_coeff (div_nonneg hL hsq_pos.le))
    exact add_le_add le_rfl (div_le_div_of_nonneg_right (by nlinarith [sq_nonneg μ]) hlam.le)
  have hVt_nn : 0 ≤ constVt n μ lam1 ε (1 - αt) := by
    rw [constVt_def]
    exact mul_nonneg hn_coeff (div_nonneg (mul_nonneg hμ (sub_nonneg.mpr hα1)) (by positivity))
  have hVt_le : constVt n μ lam1 ε (1 - αt) ≤ constV n μ lam1 ε := by
    rw [constVt_def, constV_def]
    exact mul_le_mul_of_nonneg_left
      (div_le_div_of_nonneg_right (by nlinarith) (by positivity)) hn_coeff
  have hD1_ge : (constUt n L μ lam1 ε (1 - αt)) ^ 2 + (constVt n μ lam1 ε (1 - αt)) ^ 2 ≤
      constD1 n L μ lam1 ε := by
    rw [constD1_def]
    exact add_le_add ((sq_le_sq₀ hUt_nn (hUt_nn.trans hUt_le)).mpr hUt_le)
      ((sq_le_sq₀ hVt_nn (hVt_nn.trans hVt_le)).mpr hVt_le)
  have hD1_nn : 0 ≤ constD1 n L μ lam1 ε := by rw [constD1_def]; positivity
  have ht_pos : (0 : ℝ) < (t : ℝ) := by exact_mod_cast (Nat.pos_of_ne_zero (by omega))
  refine (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (Real.exp_pos _).le (norm_nonneg u))).mp ?_
  rw [mul_pow, EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two,
    EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]
  simp only [Matrix.ofLp_toEuclideanCLM, Matrix.mulVec, dotProduct, Fin.sum_univ_two,
    aomMatrix_00, aomMatrix_01, aomMatrix_10, aomMatrix_11]
  simpa only [div_pow, constD2_def] using
    twoByTwo_quad_le (ηt := c / (t : ℝ)) (div_nonneg hc ht_pos.le) hα0 hα1 hD1_nn hD1_ge
      (W := constW n L μ) (v₁ := u.ofLp 0) (v₂ := u.ofLp 1)

/-- Lemma 3 (`\label{normest}`, `main.tex` lines 753–759): Euclidean operator-norm bound on
`Matrix.toEuclideanCLM (aomMatrix n L μ lam1 ε (c / t) (1 - αt))`. -/
theorem norm_toEuclideanCLM_aomMatrix_le {n : ℕ} (hn : 0 < n) {L μ lam1 ε c αt : ℝ} {t : ℕ}
    (hL : 0 ≤ L) (hμ : 0 ≤ μ) (hlam : 0 < lam1 + ε) (hc : 0 ≤ c) (ht : 1 ≤ t)
    (hα0 : 0 ≤ αt) (hα1 : αt ≤ 1) :
    ‖Matrix.toEuclideanCLM (n := Fin 2) (𝕜 := ℝ)
        (aomMatrix n L μ lam1 ε (c / (t : ℝ)) (1 - αt))‖ ≤
      Real.exp (c / (t : ℝ) * Real.sqrt (constD1 n L μ lam1 ε) +
        c ^ 2 / (t : ℝ) ^ 2 * (constD1 n L μ lam1 ε / 2) +
        αt * constD2 n L μ) :=
  ContinuousLinearMap.opNorm_le_bound _ (Real.exp_pos _).le
    (norm_aomMatrix_mulVec_le hn hL hμ hlam hc ht hα0 hα1)

open scoped Matrix.Norms.L2Operator in
/-- Lemma 3 stated directly with the `Matrix.Norms.L2Operator` norm. -/
theorem l2_opNorm_aomMatrix_le {n : ℕ} (hn : 0 < n) {L μ lam1 ε c αt : ℝ} {t : ℕ}
    (hL : 0 ≤ L) (hμ : 0 ≤ μ) (hlam : 0 < lam1 + ε) (hc : 0 ≤ c) (ht : 1 ≤ t)
    (hα0 : 0 ≤ αt) (hα1 : αt ≤ 1) :
    ‖aomMatrix n L μ lam1 ε (c / (t : ℝ)) (1 - αt)‖ ≤
      Real.exp (c / (t : ℝ) * Real.sqrt (constD1 n L μ lam1 ε) +
        c ^ 2 / (t : ℝ) ^ 2 * (constD1 n L μ lam1 ε / 2) +
        αt * constD2 n L μ) :=
  Matrix.l2_opNorm_toEuclideanCLM (n := Fin 2) (𝕜 := ℝ)
    (aomMatrix n L μ lam1 ε (c / (t : ℝ)) (1 - αt)) ▸
    norm_toEuclideanCLM_aomMatrix_le hn hL hμ hlam hc ht hα0 hα1

end Lemma3

end Papers.arxiv_2211_03970
