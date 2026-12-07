module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Muhammad Nadeem, Sebastian A. Nugroho,
   Ahmad F. Taha, "Dynamic State Estimation of Nonlinear Differential Algebraic Equation Models
   of Power Networks", arXiv:2206.07623 (v1), https://arxiv.org/abs/2206.07623. Original paper
   copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2206_07623.PowerNetworkModel
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Analysis.Complex.Trigonometric
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

/-!
# Operating-Box Lipschitz Bounds, PMU Output Matrix, and Disturbance Coupling

Formalization of Section II-B (`arxiv_final.tex:261-299`) and Appendix A
(`arxiv_final.tex:756-776`) of `arXiv:2206.07623v1`:

1. State operating box `OperatingBox` Eqs. `(8a)–(8b)` (`arxiv_final.tex:267-270`) and
   constructive global Lipschitz bound `powerNetwork_nonlin_lipschitzOn_box` Eq. `(9)`
   (`arxiv_final.tex:273`) via the explicit diagonal matrix `powerNetworkLipschitzMatrix`.
2. Complex-to-real admittance current relation `pmuCurrent_complex_eq_real_block` Eq. `(32)`
   (`arxiv_final.tex:759`), PMU measurement matrix `pmuOutputMatrix` Eqs. `(35)`–`(39)`
   (`arxiv_final.tex:766-774`), and disturbance matrices `disturbanceInputMatrix` and
   `disturbanceFeedthroughMatrix` Eqs. `(11a)–(11b)` (`arxiv_final.tex:293-299`).

## Main declarations

- `OperatingBox`, `OperatingBox.mem`, `OperatingBox.eqAbsBound`, `OperatingBox.vAbsBound`:
  operating region `𝒳_d × 𝒳_a` and coordinate magnitude bounds.
- `powerNetworkLipschitzDiag`, `powerNetworkLipschitzMatrix`,
  `powerNetwork_nonlin_lipschitzOn_box`: diagonal Lipschitz matrix `G` and norm bound Eq. `(9)`.
- `pmuCurrent_complex_eq_real_block`, `pmuOutputMatrixTilde`, `pmuOutputMatrix`,
  `pmuOutputMatrix_mulVec_eq`, `disturbanceInputMatrix`, `disturbanceFeedthroughMatrix`:
  rectangular PMU output matrix, evaluation theorem, and disturbance matrices.

## Source correspondence

Corresponds to Section II-B (`arxiv_final.tex:261-299`) and Appendix A (`arxiv_final.tex:756-776`)
of `arXiv:2206.07623v1`.
-/

public section

namespace Papers.arxiv_2206_07623

open Matrix

section OperatingBoxAndLipschitz

variable {Gen Load : Type*}

/-- State operating box `𝒳_d × 𝒳_a` bounding the generator dynamic states and bus voltage
magnitudes and phase angles. -/
structure OperatingBox (Gen Load : Type*) where
  /-- Lower bound on generator rotor angle `δ`. -/
  deltaMin : Gen → ℝ
  /-- Upper bound on generator rotor angle `δ`. -/
  deltaMax : Gen → ℝ
  /-- Lower bound on generator rotor speed `ω`. -/
  omegaMin : Gen → ℝ
  /-- Upper bound on generator rotor speed `ω`. -/
  omegaMax : Gen → ℝ
  /-- Lower bound on `q`-axis transient voltage `E'_q`. -/
  eqMin : Gen → ℝ
  /-- Upper bound on `q`-axis transient voltage `E'_q`. -/
  eqMax : Gen → ℝ
  /-- Lower bound on `d`-axis transient voltage `E'_d`. -/
  edMin : Gen → ℝ
  /-- Upper bound on `d`-axis transient voltage `E'_d`. -/
  edMax : Gen → ℝ
  /-- Lower bound on bus voltage magnitude `v`. -/
  vMin : Bus Gen Load → ℝ
  /-- Upper bound on bus voltage magnitude `v`. -/
  vMax : Bus Gen Load → ℝ
  /-- Lower bound on bus phase angle `θ`. -/
  thetaMin : Bus Gen Load → ℝ
  /-- Upper bound on bus phase angle `θ`. -/
  thetaMax : Bus Gen Load → ℝ

/-- Membership predicate `x ∈ 𝒳_d × 𝒳_a` for `OperatingBox`. -/
def OperatingBox.mem (box : OperatingBox Gen Load) (x : StateIdx Gen Load → ℝ) : Prop :=
  let xd := x ∘ Sum.inl
  let xa := x ∘ Sum.inr
  (∀ i : Gen,
    dynDelta xd i ∈ Set.Icc (box.deltaMin i) (box.deltaMax i) ∧
    dynOmega xd i ∈ Set.Icc (box.omegaMin i) (box.omegaMax i) ∧
    dynEq' xd i ∈ Set.Icc (box.eqMin i) (box.eqMax i) ∧
    dynEd' xd i ∈ Set.Icc (box.edMin i) (box.edMax i)) ∧
  (∀ b : Bus Gen Load,
    algV xa b ∈ Set.Icc (box.vMin b) (box.vMax b) ∧
    algTheta xa b ∈ Set.Icc (box.thetaMin b) (box.thetaMax b))

/-- Definitional unfolding of `OperatingBox.mem`. -/
theorem OperatingBox.mem_def (box : OperatingBox Gen Load) (x : StateIdx Gen Load → ℝ) :
    box.mem x ↔
      (∀ i : Gen,
        dynDelta (x ∘ Sum.inl) i ∈ Set.Icc (box.deltaMin i) (box.deltaMax i) ∧
        dynOmega (x ∘ Sum.inl) i ∈ Set.Icc (box.omegaMin i) (box.omegaMax i) ∧
        dynEq' (x ∘ Sum.inl) i ∈ Set.Icc (box.eqMin i) (box.eqMax i) ∧
        dynEd' (x ∘ Sum.inl) i ∈ Set.Icc (box.edMin i) (box.edMax i)) ∧
      (∀ b : Bus Gen Load,
        algV (x ∘ Sum.inr) b ∈ Set.Icc (box.vMin b) (box.vMax b) ∧
        algTheta (x ∘ Sum.inr) b ∈ Set.Icc (box.thetaMin b) (box.thetaMax b)) := by rfl

/-- Upper bound on `|E'_{qi}|` over `box`. -/
def OperatingBox.eqAbsBound (box : OperatingBox Gen Load) (i : Gen) : ℝ :=
  max |box.eqMin i| |box.eqMax i|

/-- Upper bound on `|v_b|` over `box`. -/
def OperatingBox.vAbsBound (box : OperatingBox Gen Load) (b : Bus Gen Load) : ℝ :=
  max |box.vMin b| |box.vMax b|

/-- Nonnegativity of `OperatingBox.eqAbsBound`. -/
theorem OperatingBox.eqAbsBound_nonneg (box : OperatingBox Gen Load) (i : Gen) :
    0 ≤ box.eqAbsBound i :=
  le_trans (abs_nonneg _) (le_max_left |box.eqMin i| |box.eqMax i|)

/-- Nonnegativity of `OperatingBox.vAbsBound`. -/
theorem OperatingBox.vAbsBound_nonneg (box : OperatingBox Gen Load) (b : Bus Gen Load) :
    0 ≤ box.vAbsBound b :=
  le_trans (abs_nonneg _) (le_max_left |box.vMin b| |box.vMax b|)

private lemma OperatingBox.abs_eq_le {box : OperatingBox Gen Load} {x : StateIdx Gen Load → ℝ}
    (hx : box.mem x) (i : Gen) : |dynEq' (x ∘ Sum.inl) i| ≤ box.eqAbsBound i := by
  obtain ⟨hlo, hhi⟩ := (hx.1 i).2.2.1
  rw [abs_le, OperatingBox.eqAbsBound]
  constructor
  · exact le_trans (neg_le_neg (le_max_left _ _)) ((neg_abs_le _).trans hlo)
  · exact hhi.trans ((le_abs_self _).trans (le_max_right _ _))

private lemma OperatingBox.abs_v_le {box : OperatingBox Gen Load} {x : StateIdx Gen Load → ℝ}
    (hx : box.mem x) (b : Bus Gen Load) : |algV (x ∘ Sum.inr) b| ≤ box.vAbsBound b := by
  obtain ⟨hlo, hhi⟩ := (hx.2 b).1
  rw [abs_le, OperatingBox.vAbsBound]
  constructor
  · exact le_trans (neg_le_neg (le_max_left _ _)) ((neg_abs_le _).trans hlo)
  · exact hhi.trans ((le_abs_self _).trans (le_max_right _ _))

variable [Fintype Gen] [Fintype Load]

/-- Explicit diagonal Lipschitz entry per state coordinate over `OperatingBox`. -/
noncomputable def powerNetworkLipschitzDiag (net : PowerNetwork Gen Load)
    (box : OperatingBox Gen Load) : StateIdx Gen Load → ℝ :=
  let vM : ℝ := 1 + ∑ b : Bus Gen Load, box.vAbsBound b
  let eM : ℝ := 1 + ∑ i : Gen, box.eqAbsBound i
  let gSum : ℝ := ∑ b₁ : Bus Gen Load, ∑ b₂ : Bus Gen Load,
    (|net.conductance b₁ b₂| + |net.susceptance b₁ b₂|) ^ 2
  let cDelta : ℝ := Real.sqrt (12 * vM ^ 2 + 16 * eM ^ 2 * vM ^ 2 + 32 * vM ^ 4)
  let cEq : ℝ := Real.sqrt (8 * vM ^ 2)
  let cPG : ℝ := 1
  let nBus : ℝ := (Fintype.card (Bus Gen Load) : ℝ)
  let cV : ℝ := Real.sqrt (6 + 8 * eM ^ 2 + 20 * vM ^ 2 + 32 * nBus * vM ^ 2 * gSum)
  let cTheta : ℝ := Real.sqrt (12 * vM ^ 2 + 16 * eM ^ 2 * vM ^ 2 + 32 * vM ^ 4 +
    32 * nBus * vM ^ 4 * gSum)
  Sum.elim
    (mkDynVec (fun _ ↦ cDelta) (fun _ ↦ 0) (fun _ ↦ cEq) (fun _ ↦ 0))
    (mkAlgVec (fun _ ↦ cPG) (fun _ ↦ 0) (fun _ ↦ cV) (fun _ ↦ cTheta))

/-- Constant diagonal Lipschitz matrix `G` for `compactNonlin` over `OperatingBox`. -/
noncomputable def powerNetworkLipschitzMatrix [DecidableEq Gen] [DecidableEq Load]
    (net : PowerNetwork Gen Load) (box : OperatingBox Gen Load) :
    Matrix (StateIdx Gen Load) (StateIdx Gen Load) ℝ :=
  diagonal (powerNetworkLipschitzDiag net box)

private lemma abs_sin_sub_sin_le (a b : ℝ) : |Real.sin a - Real.sin b| ≤ |a - b| := by
  rw [Real.sin_sub_sin, abs_mul, abs_mul, abs_of_nonneg (by positivity)]
  have h1 : |Real.sin ((a - b) / 2)| ≤ |(a - b) / 2| := Real.abs_sin_le_abs
  have h2 : |Real.cos ((a + b) / 2)| ≤ 1 := Real.abs_cos_le_one _
  calc 2 * |Real.sin ((a - b) / 2)| * |Real.cos ((a + b) / 2)|
      ≤ 2 * |(a - b) / 2| * 1 :=
        mul_le_mul (mul_le_mul_of_nonneg_left h1 (by positivity)) h2 (abs_nonneg _) (by positivity)
    _ = |a - b| := by
        rw [mul_one, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
        ring

private lemma abs_cos_sub_cos_le (a b : ℝ) : |Real.cos a - Real.cos b| ≤ |a - b| := by
  rw [Real.cos_sub_cos, abs_mul, abs_mul, abs_neg, abs_of_nonneg (by positivity)]
  have h1 : |Real.sin ((a + b) / 2)| ≤ 1 := Real.abs_sin_le_one _
  have h2 : |Real.sin ((a - b) / 2)| ≤ |(a - b) / 2| := Real.abs_sin_le_abs
  calc 2 * |Real.sin ((a + b) / 2)| * |Real.sin ((a - b) / 2)|
      ≤ 2 * 1 * |(a - b) / 2| :=
        mul_le_mul (mul_le_mul_of_nonneg_left h1 (by positivity)) h2 (abs_nonneg _) (by positivity)
    _ = |a - b| := by
        rw [mul_one, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
        ring

private lemma sq_sum_three_le (a b c : ℝ) : (a + b + c) ^ 2 ≤ 3 * (a ^ 2 + b ^ 2 + c ^ 2) := by
  nlinarith [sq_nonneg (a - b), sq_nonneg (a - c), sq_nonneg (b - c)]

private lemma sq_sum_two_le (a b : ℝ) : (a + b) ^ 2 ≤ 2 * (a ^ 2 + b ^ 2) := by
  nlinarith [sq_nonneg (a - b)]

private lemma diff_v_cos_sq (v₁ v₂ α₁ α₂ Vm : ℝ) (hv : |v₂| ≤ Vm) (hV : 0 ≤ Vm) :
    (v₁ * Real.cos α₁ - v₂ * Real.cos α₂) ^ 2 ≤
      3 * (v₁ - v₂) ^ 2 + 3 * Vm ^ 2 * (α₁ - α₂) ^ 2 := by
  have hdiff : |v₁ * Real.cos α₁ - v₂ * Real.cos α₂| ≤
      |v₁ - v₂| + Vm * |α₁ - α₂| := by
    calc |v₁ * Real.cos α₁ - v₂ * Real.cos α₂|
        = |(v₁ - v₂) * Real.cos α₁ + v₂ * (Real.cos α₁ - Real.cos α₂)| := by ring_nf
      _ ≤ |(v₁ - v₂) * Real.cos α₁| + |v₂ * (Real.cos α₁ - Real.cos α₂)| := abs_add_le _ _
      _ = |v₁ - v₂| * |Real.cos α₁| + |v₂| * |Real.cos α₁ - Real.cos α₂| := by
          rw [abs_mul, abs_mul]
      _ ≤ |v₁ - v₂| * 1 + Vm * |α₁ - α₂| :=
          add_le_add (mul_le_mul_of_nonneg_left (Real.abs_cos_le_one _) (abs_nonneg _))
            (mul_le_mul hv (abs_cos_sub_cos_le α₁ α₂) (abs_nonneg _) hV)
      _ = |v₁ - v₂| + Vm * |α₁ - α₂| := by rw [mul_one]
  have hsq : (v₁ * Real.cos α₁ - v₂ * Real.cos α₂) ^ 2 ≤
      (|v₁ - v₂| + Vm * |α₁ - α₂|) ^ 2 := by
    rw [← sq_abs (v₁ * Real.cos α₁ - v₂ * Real.cos α₂)]
    exact pow_le_pow_left₀ (abs_nonneg _) hdiff 2
  have h2 := sq_sum_two_le |v₁ - v₂| (Vm * |α₁ - α₂|)
  simp only [mul_pow, sq_abs] at h2
  nlinarith [sq_nonneg (v₁ - v₂), sq_nonneg (Vm * (α₁ - α₂))]

private lemma diff_v_sin_sq (v₁ v₂ α₁ α₂ Vm : ℝ) (hv : |v₂| ≤ Vm) (hV : 0 ≤ Vm) :
    (v₁ * Real.sin α₁ - v₂ * Real.sin α₂) ^ 2 ≤
      3 * (v₁ - v₂) ^ 2 + 3 * Vm ^ 2 * (α₁ - α₂) ^ 2 := by
  have hdiff : |v₁ * Real.sin α₁ - v₂ * Real.sin α₂| ≤
      |v₁ - v₂| + Vm * |α₁ - α₂| := by
    calc |v₁ * Real.sin α₁ - v₂ * Real.sin α₂|
        = |(v₁ - v₂) * Real.sin α₁ + v₂ * (Real.sin α₁ - Real.sin α₂)| := by ring_nf
      _ ≤ |(v₁ - v₂) * Real.sin α₁| + |v₂ * (Real.sin α₁ - Real.sin α₂)| := abs_add_le _ _
      _ = |v₁ - v₂| * |Real.sin α₁| + |v₂| * |Real.sin α₁ - Real.sin α₂| := by
          rw [abs_mul, abs_mul]
      _ ≤ |v₁ - v₂| * 1 + Vm * |α₁ - α₂| :=
          add_le_add (mul_le_mul_of_nonneg_left (Real.abs_sin_le_one _) (abs_nonneg _))
            (mul_le_mul hv (abs_sin_sub_sin_le α₁ α₂) (abs_nonneg _) hV)
      _ = |v₁ - v₂| + Vm * |α₁ - α₂| := by rw [mul_one]
  have hsq : (v₁ * Real.sin α₁ - v₂ * Real.sin α₂) ^ 2 ≤
      (|v₁ - v₂| + Vm * |α₁ - α₂|) ^ 2 := by
    rw [← sq_abs (v₁ * Real.sin α₁ - v₂ * Real.sin α₂)]
    exact pow_le_pow_left₀ (abs_nonneg _) hdiff 2
  have h2 := sq_sum_two_le |v₁ - v₂| (Vm * |α₁ - α₂|)
  simp only [mul_pow, sq_abs] at h2
  nlinarith [sq_nonneg (v₁ - v₂), sq_nonneg (Vm * (α₁ - α₂))]

private lemma diff_ev_trig_sq (e₁ e₂ v₁ v₂ α₁ α₂ Em Vm : ℝ)
    (he₂ : |e₂| ≤ Em) (hv₁ : |v₁| ≤ Vm) (hv₂ : |v₂| ≤ Vm)
    (hE : 0 ≤ Em) (hV : 0 ≤ Vm) (s : ℝ → ℝ)
    (hs_one : ∀ a, |s a| ≤ 1) (hs_lip : ∀ a b, |s a - s b| ≤ |a - b|) :
    (e₁ * v₁ * s α₁ - e₂ * v₂ * s α₂) ^ 2 ≤
      4 * Vm ^ 2 * (e₁ - e₂) ^ 2 + 4 * Em ^ 2 * (v₁ - v₂) ^ 2 +
        4 * Em ^ 2 * Vm ^ 2 * (α₁ - α₂) ^ 2 := by
  have hdiff : |e₁ * v₁ * s α₁ - e₂ * v₂ * s α₂| ≤
      Vm * |e₁ - e₂| + Em * |v₁ - v₂| + Em * Vm * |α₁ - α₂| := by
    calc |e₁ * v₁ * s α₁ - e₂ * v₂ * s α₂|
        = |(e₁ - e₂) * (v₁ * s α₁) + e₂ * (v₁ - v₂) * s α₁ +
            (e₂ * v₂) * (s α₁ - s α₂)| := by ring_nf
      _ ≤ |(e₁ - e₂) * (v₁ * s α₁)| + |e₂ * (v₁ - v₂) * s α₁| +
            |(e₂ * v₂) * (s α₁ - s α₂)| := by
          grw [abs_add_le, abs_add_le]
      _ = |e₁ - e₂| * (|v₁| * |s α₁|) + |e₂| * |v₁ - v₂| * |s α₁| +
            (|e₂| * |v₂|) * |s α₁ - s α₂| := by
          simp only [abs_mul, mul_assoc]
      _ ≤ |e₁ - e₂| * (Vm * 1) + Em * |v₁ - v₂| * 1 + (Em * Vm) * |α₁ - α₂| := by
          refine add_le_add (add_le_add ?_ ?_) ?_
          · exact mul_le_mul_of_nonneg_left
              (mul_le_mul hv₁ (hs_one α₁) (abs_nonneg _) hV) (abs_nonneg _)
          · exact mul_le_mul (mul_le_mul_of_nonneg_right he₂ (abs_nonneg _)) (hs_one α₁)
              (abs_nonneg _) (mul_nonneg hE (abs_nonneg _))
          · exact mul_le_mul (mul_le_mul he₂ hv₂ (abs_nonneg _) hE) (hs_lip α₁ α₂)
              (abs_nonneg _) (mul_nonneg hE hV)
      _ = Vm * |e₁ - e₂| + Em * |v₁ - v₂| + Em * Vm * |α₁ - α₂| := by ring
  have hsq : (e₁ * v₁ * s α₁ - e₂ * v₂ * s α₂) ^ 2 ≤
      (Vm * |e₁ - e₂| + Em * |v₁ - v₂| + Em * Vm * |α₁ - α₂|) ^ 2 := by
    rw [← sq_abs (e₁ * v₁ * s α₁ - e₂ * v₂ * s α₂)]
    exact pow_le_pow_left₀ (abs_nonneg _) hdiff 2
  have h3 := sq_sum_three_le (Vm * |e₁ - e₂|) (Em * |v₁ - v₂|) (Em * Vm * |α₁ - α₂|)
  simp only [mul_pow, sq_abs] at h3
  nlinarith [sq_nonneg (Vm * (e₁ - e₂)), sq_nonneg (Em * (v₁ - v₂)),
    sq_nonneg (Em * Vm * (α₁ - α₂))]

private lemma diff_v2_trig_sq (v₁ v₂ α₁ α₂ Vm : ℝ)
    (hv₁ : |v₁| ≤ Vm) (hv₂ : |v₂| ≤ Vm) (hV : 0 ≤ Vm) (s : ℝ → ℝ)
    (hs_one : ∀ a, |s a| ≤ 1) (hs_lip : ∀ a b, |s a - s b| ≤ |a - b|) :
    (v₁ ^ 2 * s (2 * α₁) - v₂ ^ 2 * s (2 * α₂)) ^ 2 ≤
      8 * Vm ^ 2 * (v₁ - v₂) ^ 2 + 8 * Vm ^ 4 * (α₁ - α₂) ^ 2 := by
  have hvsq : |v₁ ^ 2 - v₂ ^ 2| ≤ 2 * Vm * |v₁ - v₂| := by
    calc |v₁ ^ 2 - v₂ ^ 2| = |(v₁ + v₂) * (v₁ - v₂)| := by ring_nf
      _ = |v₁ + v₂| * |v₁ - v₂| := abs_mul _ _
      _ ≤ (|v₁| + |v₂|) * |v₁ - v₂| := mul_le_mul_of_nonneg_right (abs_add_le _ _) (abs_nonneg _)
      _ ≤ (Vm + Vm) * |v₁ - v₂| := mul_le_mul_of_nonneg_right (add_le_add hv₁ hv₂) (abs_nonneg _)
      _ = 2 * Vm * |v₁ - v₂| := by ring
  have hv2sq : |v₂ ^ 2| ≤ Vm ^ 2 := by
    rw [abs_pow]
    exact pow_le_pow_left₀ (abs_nonneg v₂) hv₂ 2
  have hdiff : |v₁ ^ 2 * s (2 * α₁) - v₂ ^ 2 * s (2 * α₂)| ≤
      2 * Vm * |v₁ - v₂| + 2 * Vm ^ 2 * |α₁ - α₂| := by
    calc |v₁ ^ 2 * s (2 * α₁) - v₂ ^ 2 * s (2 * α₂)|
        = |(v₁ ^ 2 - v₂ ^ 2) * s (2 * α₁) + v₂ ^ 2 * (s (2 * α₁) - s (2 * α₂))| := by ring_nf
      _ ≤ |(v₁ ^ 2 - v₂ ^ 2) * s (2 * α₁)| + |v₂ ^ 2 * (s (2 * α₁) - s (2 * α₂))| :=
          abs_add_le _ _
      _ = |v₁ ^ 2 - v₂ ^ 2| * |s (2 * α₁)| + |v₂ ^ 2| * |s (2 * α₁) - s (2 * α₂)| := by
          rw [abs_mul, abs_mul]
      _ ≤ (2 * Vm * |v₁ - v₂|) * 1 + Vm ^ 2 * (2 * |α₁ - α₂|) := by
          refine add_le_add ?_ ?_
          · exact mul_le_mul hvsq (hs_one _) (abs_nonneg _) (by positivity)
          · have hlip2 : |s (2 * α₁) - s (2 * α₂)| ≤ 2 * |α₁ - α₂| := by
              calc |s (2 * α₁) - s (2 * α₂)| ≤ |2 * α₁ - 2 * α₂| := hs_lip _ _
                _ = 2 * |α₁ - α₂| := by
                    have h2 : 2 * α₁ - 2 * α₂ = 2 * (α₁ - α₂) := by ring
                    rw [h2, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
            exact mul_le_mul hv2sq hlip2 (abs_nonneg _) (by positivity)
      _ = 2 * Vm * |v₁ - v₂| + 2 * Vm ^ 2 * |α₁ - α₂| := by ring
  have hsq : (v₁ ^ 2 * s (2 * α₁) - v₂ ^ 2 * s (2 * α₂)) ^ 2 ≤
      (2 * Vm * |v₁ - v₂| + 2 * Vm ^ 2 * |α₁ - α₂|) ^ 2 := by
    rw [← sq_abs (v₁ ^ 2 * s (2 * α₁) - v₂ ^ 2 * s (2 * α₂))]
    exact pow_le_pow_left₀ (abs_nonneg _) hdiff 2
  have h2 := sq_sum_two_le (2 * Vm * |v₁ - v₂|) (2 * Vm ^ 2 * |α₁ - α₂|)
  simp only [mul_pow, sq_abs] at h2
  nlinarith [sq_nonneg (2 * Vm * (v₁ - v₂)), sq_nonneg (2 * Vm ^ 2 * (α₁ - α₂))]

private lemma diff_vivj_trig_sq (v₁i v₂i v₁j v₂j θ₁ij θ₂ij Gij Bij Vm : ℝ)
    (hv₁j : |v₁j| ≤ Vm) (hv₂i : |v₂i| ≤ Vm) (hv₂j : |v₂j| ≤ Vm) (hV : 0 ≤ Vm)
    (s₁ s₂ : ℝ → ℝ) (hs₁ : ∀ a, |s₁ a| ≤ 1) (hs₂ : ∀ a, |s₂ a| ≤ 1)
    (hlip₁ : ∀ a b, |s₁ a - s₁ b| ≤ |a - b|) (hlip₂ : ∀ a b, |s₂ a - s₂ b| ≤ |a - b|) :
    (v₁i * v₁j * (Gij * s₁ θ₁ij + Bij * s₂ θ₁ij) -
        v₂i * v₂j * (Gij * s₁ θ₂ij + Bij * s₂ θ₂ij)) ^ 2 ≤
      4 * (|Gij| + |Bij|) ^ 2 *
        (Vm ^ 2 * (v₁i - v₂i) ^ 2 + Vm ^ 2 * (v₁j - v₂j) ^ 2 + Vm ^ 4 * (θ₁ij - θ₂ij) ^ 2) := by
  let g₁ := Gij * s₁ θ₁ij + Bij * s₂ θ₁ij
  let g₂ := Gij * s₁ θ₂ij + Bij * s₂ θ₂ij
  have hg₁ : |g₁| ≤ |Gij| + |Bij| := by
    calc |g₁| ≤ |Gij * s₁ θ₁ij| + |Bij * s₂ θ₁ij| := abs_add_le _ _
      _ = |Gij| * |s₁ θ₁ij| + |Bij| * |s₂ θ₁ij| := by rw [abs_mul, abs_mul]
      _ ≤ |Gij| * 1 + |Bij| * 1 := add_le_add
          (mul_le_mul_of_nonneg_left (hs₁ _) (abs_nonneg _))
          (mul_le_mul_of_nonneg_left (hs₂ _) (abs_nonneg _))
      _ = |Gij| + |Bij| := by ring
  have hgdiff : |g₁ - g₂| ≤ (|Gij| + |Bij|) * |θ₁ij - θ₂ij| := by
    calc |g₁ - g₂|
        = |Gij * (s₁ θ₁ij - s₁ θ₂ij) + Bij * (s₂ θ₁ij - s₂ θ₂ij)| := by
            dsimp [g₁, g₂]; ring_nf
      _ ≤ |Gij| * |s₁ θ₁ij - s₁ θ₂ij| + |Bij| * |s₂ θ₁ij - s₂ θ₂ij| := by
          grw [abs_add_le, abs_mul, abs_mul]
      _ ≤ |Gij| * |θ₁ij - θ₂ij| + |Bij| * |θ₁ij - θ₂ij| := add_le_add
          (mul_le_mul_of_nonneg_left (hlip₁ _ _) (abs_nonneg _))
          (mul_le_mul_of_nonneg_left (hlip₂ _ _) (abs_nonneg _))
      _ = (|Gij| + |Bij|) * |θ₁ij - θ₂ij| := by ring
  have hid : ∀ x y : ℝ, v₁i * v₁j * x - v₂i * v₂j * y =
      (v₁i - v₂i) * (v₁j * x) + v₂i * (v₁j - v₂j) * x + v₂i * v₂j * (x - y) := fun _ _ ↦ by ring
  have hdiff : |v₁i * v₁j * g₁ - v₂i * v₂j * g₂| ≤
      (|Gij| + |Bij|) * (Vm * |v₁i - v₂i| + Vm * |v₁j - v₂j| + Vm ^ 2 * |θ₁ij - θ₂ij|) := by
    calc |v₁i * v₁j * g₁ - v₂i * v₂j * g₂|
        = |(v₁i - v₂i) * (v₁j * g₁) + v₂i * (v₁j - v₂j) * g₁ +
            v₂i * v₂j * (g₁ - g₂)| := by rw [hid g₁ g₂]
      _ ≤ |v₁i - v₂i| * (|v₁j| * |g₁|) + |v₂i| * |v₁j - v₂j| * |g₁| +
            |v₂i| * (|v₂j| * |g₁ - g₂|) := by
          grw [abs_add_le, abs_add_le]
          simp only [abs_mul, mul_assoc]
          rfl
      _ ≤ |v₁i - v₂i| * (Vm * (|Gij| + |Bij|)) + Vm * |v₁j - v₂j| * (|Gij| + |Bij|) +
            Vm * (Vm * ((|Gij| + |Bij|) * |θ₁ij - θ₂ij|)) := by
          refine add_le_add (add_le_add ?_ ?_) ?_
          · exact mul_le_mul_of_nonneg_left (mul_le_mul hv₁j hg₁ (abs_nonneg _) hV) (abs_nonneg _)
          · exact mul_le_mul (mul_le_mul_of_nonneg_right hv₂i (abs_nonneg _)) hg₁
              (abs_nonneg _) (mul_nonneg hV (abs_nonneg _))
          · exact mul_le_mul hv₂i (mul_le_mul hv₂j hgdiff (abs_nonneg _) hV)
              (mul_nonneg (abs_nonneg _) (abs_nonneg _)) hV
      _ = (|Gij| + |Bij|) * (Vm * |v₁i - v₂i| + Vm * |v₁j - v₂j| + Vm ^ 2 * |θ₁ij - θ₂ij|) := by
          ring
  have hsq : (v₁i * v₁j * g₁ - v₂i * v₂j * g₂) ^ 2 ≤
      ((|Gij| + |Bij|) * (Vm * |v₁i - v₂i| + Vm * |v₁j - v₂j| + Vm ^ 2 * |θ₁ij - θ₂ij|)) ^ 2 := by
    rw [← sq_abs (v₁i * v₁j * g₁ - v₂i * v₂j * g₂)]
    exact pow_le_pow_left₀ (abs_nonneg _) hdiff 2
  have h3 := sq_sum_three_le (Vm * |v₁i - v₂i|) (Vm * |v₁j - v₂j|) (Vm ^ 2 * |θ₁ij - θ₂ij|)
  simp only [mul_pow, sq_abs] at hsq h3
  have hpos : 0 ≤ (|Gij| + |Bij|) ^ 2 := sq_nonneg _
  nlinarith

private lemma sq_sub_le_two_sum_sq (a b : ℝ) : (a - b) ^ 2 ≤ 2 * (a ^ 2 + b ^ 2) := by
  nlinarith [sq_nonneg (a + b)]

private lemma gen_coord_combine (t₁ t₂ t₃ t₄ t₅ t₆ t₇ t₈ dEq dV dα dDelta dTheta eM vM : ℝ)
    (h₂ : t₂ ≤ 3 * dV + 3 * vM ^ 2 * dα)
    (h₃ : t₃ ≤ 3 * dV + 3 * vM ^ 2 * dα)
    (h₄ : t₄ ≤ 4 * vM ^ 2 * dEq + 4 * eM ^ 2 * dV + 4 * eM ^ 2 * vM ^ 2 * dα)
    (h₅ : t₅ ≤ 8 * vM ^ 2 * dV + 8 * vM ^ 4 * dα)
    (h₆ : t₆ ≤ 4 * vM ^ 2 * dEq + 4 * eM ^ 2 * dV + 4 * eM ^ 2 * vM ^ 2 * dα)
    (h₇ : t₇ ≤ 4 * vM ^ 2 * dV)
    (h₈ : t₈ ≤ 8 * vM ^ 2 * dV + 8 * vM ^ 4 * dα)
    (hα : dα ≤ 2 * (dDelta + dTheta)) :
    t₁ + t₂ + t₃ + t₄ + t₅ + t₆ + t₇ + t₈ ≤
      t₁ + (8 * vM ^ 2) * dEq +
      (12 * vM ^ 2 + 16 * eM ^ 2 * vM ^ 2 + 32 * vM ^ 4) * dDelta +
      (6 + 8 * eM ^ 2 + 20 * vM ^ 2) * dV +
      (12 * vM ^ 2 + 16 * eM ^ 2 * vM ^ 2 + 32 * vM ^ 4) * dTheta := by
  have hc : 0 ≤ 6 * vM ^ 2 + 8 * eM ^ 2 * vM ^ 2 + 16 * vM ^ 4 := by positivity
  have hmul : (6 * vM ^ 2 + 8 * eM ^ 2 * vM ^ 2 + 16 * vM ^ 4) * dα ≤
      (6 * vM ^ 2 + 8 * eM ^ 2 * vM ^ 2 + 16 * vM ^ 4) * (2 * (dDelta + dTheta)) :=
    mul_le_mul_of_nonneg_left hα hc
  linarith

private lemma flow_term_combine (t dVi dVj dα dTi dTj c Vm : ℝ)
    (hc : 0 ≤ c) (hv4 : 0 ≤ Vm ^ 4)
    (ht : t ≤ 4 * c * (Vm ^ 2 * dVi + Vm ^ 2 * dVj + Vm ^ 4 * dα))
    (hα : dα ≤ 2 * (dTi + dTj)) :
    t ≤ 4 * c * (Vm ^ 2 * dVi + Vm ^ 2 * dVj + 2 * Vm ^ 4 * (dTi + dTj)) := by
  have h1 : Vm ^ 4 * dα ≤ Vm ^ 4 * (2 * (dTi + dTj)) := mul_le_mul_of_nonneg_left hα hv4
  have h2 : 4 * c * (Vm ^ 2 * dVi + Vm ^ 2 * dVj + Vm ^ 4 * dα) ≤
      4 * c * (Vm ^ 2 * dVi + Vm ^ 2 * dVj + 2 * Vm ^ 4 * (dTi + dTj)) :=
    mul_le_mul_of_nonneg_left (by linarith) (by positivity)
  exact ht.trans h2

/-- Constructive Lipschitz bound for the stacked power-network nonlinearity `compactNonlin` on
any operating box `box : OperatingBox`:
`euclideanNorm (compactNonlin net x - compactNonlin net xHat) ≤ euclideanNorm (G *ᵥ (x - xHat))`,
where `G = powerNetworkLipschitzMatrix net box` is a constant diagonal matrix. -/
theorem powerNetwork_nonlin_lipschitzOn_box [DecidableEq Gen] [DecidableEq Load]
    (net : PowerNetwork Gen Load) (box : OperatingBox Gen Load)
    {x xHat : StateIdx Gen Load → ℝ} (hx : box.mem x) (hxHat : box.mem xHat) :
    euclideanNorm (compactNonlin net x - compactNonlin net xHat) ≤
      euclideanNorm (powerNetworkLipschitzMatrix net box *ᵥ (x - xHat)) := by
  let vM : ℝ := 1 + ∑ b : Bus Gen Load, box.vAbsBound b
  let eM : ℝ := 1 + ∑ i : Gen, box.eqAbsBound i
  let gSum : ℝ := ∑ b₁ : Bus Gen Load, ∑ b₂ : Bus Gen Load,
    (|net.conductance b₁ b₂| + |net.susceptance b₁ b₂|) ^ 2
  let nBus : ℝ := (Fintype.card (Bus Gen Load) : ℝ)
  have hvM_pos : 0 ≤ vM := by
    have hsum : 0 ≤ ∑ b : Bus Gen Load, box.vAbsBound b :=
      Finset.sum_nonneg fun b _ ↦ box.vAbsBound_nonneg b
    linarith
  have heM_pos : 0 ≤ eM := by
    have hsum : 0 ≤ ∑ i : Gen, box.eqAbsBound i :=
      Finset.sum_nonneg fun i _ ↦ box.eqAbsBound_nonneg i
    linarith
  have hv_le : ∀ z, box.mem z → ∀ b, |algV (z ∘ Sum.inr) b| ≤ vM := fun z hz b ↦ by
    have hb := OperatingBox.abs_v_le hz b
    have hsum : box.vAbsBound b ≤ ∑ c : Bus Gen Load, box.vAbsBound c :=
      Finset.single_le_sum (fun c _ ↦ box.vAbsBound_nonneg c) (Finset.mem_univ b)
    linarith
  have he_le : ∀ z, box.mem z → ∀ i, |dynEq' (z ∘ Sum.inl) i| ≤ eM := fun z hz i ↦ by
    have hi := OperatingBox.abs_eq_le hz i
    have hsum : box.eqAbsBound i ≤ ∑ c : Gen, box.eqAbsBound c :=
      Finset.single_le_sum (fun c _ ↦ box.eqAbsBound_nonneg c) (Finset.mem_univ i)
    linarith
  let xd := x ∘ Sum.inl
  let xa := x ∘ Sum.inr
  let xd' := xHat ∘ Sum.inl
  let xa' := xHat ∘ Sum.inr
  have hsin_lip := abs_sin_sub_sin_le
  have hcos_lip := abs_cos_sub_cos_le
  have hp_flow_sq : ∀ b : Bus Gen Load,
      (activePowerFlow net (algV xa) (algTheta xa) b -
        activePowerFlow net (algV xa') (algTheta xa') b) ^ 2 ≤
      nBus * ∑ j : Bus Gen Load,
        4 * (|net.conductance b j| + |net.susceptance b j|) ^ 2 *
          (vM ^ 2 * (algV xa b - algV xa' b) ^ 2 +
            vM ^ 2 * (algV xa j - algV xa' j) ^ 2 +
            2 * vM ^ 4 * ((algTheta xa b - algTheta xa' b) ^ 2 +
              (algTheta xa j - algTheta xa' j) ^ 2)) := by
    intro b
    have hsub : activePowerFlow net (algV xa) (algTheta xa) b -
        activePowerFlow net (algV xa') (algTheta xa') b =
      ∑ j : Bus Gen Load,
        (algV xa b * algV xa j *
          (net.conductance b j * Real.cos (algTheta xa b - algTheta xa j) +
            net.susceptance b j * Real.sin (algTheta xa b - algTheta xa j)) -
        algV xa' b * algV xa' j *
          (net.conductance b j * Real.cos (algTheta xa' b - algTheta xa' j) +
            net.susceptance b j * Real.sin (algTheta xa' b - algTheta xa' j))) := by
      simp only [activePowerFlow_def, ← Finset.sum_sub_distrib]
    rw [hsub]
    refine (sq_sum_le_card_mul_sum_sq (s := Finset.univ)).trans ?_
    rw [Finset.card_univ]
    refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun j _ ↦ ?_) (by positivity)
    have hterm := diff_vivj_trig_sq (algV xa b) (algV xa' b) (algV xa j) (algV xa' j)
      (algTheta xa b - algTheta xa j) (algTheta xa' b - algTheta xa' j)
      (net.conductance b j) (net.susceptance b j) vM
      (hv_le x hx j) (hv_le xHat hxHat b) (hv_le xHat hxHat j) hvM_pos
      Real.cos Real.sin Real.abs_cos_le_one Real.abs_sin_le_one hcos_lip hsin_lip
    have hth : ((algTheta xa b - algTheta xa j) - (algTheta xa' b - algTheta xa' j)) ^ 2 ≤
        2 * ((algTheta xa b - algTheta xa' b) ^ 2 +
          (algTheta xa j - algTheta xa' j) ^ 2) := by
      have hd : (algTheta xa b - algTheta xa j) - (algTheta xa' b - algTheta xa' j) =
          (algTheta xa b - algTheta xa' b) - (algTheta xa j - algTheta xa' j) := by ring
      rw [hd]
      exact sq_sub_le_two_sum_sq _ _
    exact flow_term_combine _ _ _ _ _ _ _ _ (sq_nonneg _) (by positivity) hterm hth
  have hq_flow_sq : ∀ b : Bus Gen Load,
      (reactivePowerFlow net (algV xa) (algTheta xa) b -
        reactivePowerFlow net (algV xa') (algTheta xa') b) ^ 2 ≤
      nBus * ∑ j : Bus Gen Load,
        4 * (|net.conductance b j| + |net.susceptance b j|) ^ 2 *
          (vM ^ 2 * (algV xa b - algV xa' b) ^ 2 +
            vM ^ 2 * (algV xa j - algV xa' j) ^ 2 +
            2 * vM ^ 4 * ((algTheta xa b - algTheta xa' b) ^ 2 +
              (algTheta xa j - algTheta xa' j) ^ 2)) := by
    intro b
    have hsub : reactivePowerFlow net (algV xa) (algTheta xa) b -
        reactivePowerFlow net (algV xa') (algTheta xa') b =
      ∑ j : Bus Gen Load,
        (algV xa b * algV xa j *
          (net.conductance b j * Real.sin (algTheta xa b - algTheta xa j) +
            (-net.susceptance b j) * Real.cos (algTheta xa b - algTheta xa j)) -
        algV xa' b * algV xa' j *
          (net.conductance b j * Real.sin (algTheta xa' b - algTheta xa' j) +
            (-net.susceptance b j) * Real.cos (algTheta xa' b - algTheta xa' j))) := by
      simp only [reactivePowerFlow_def, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      ring
    rw [hsub]
    refine (sq_sum_le_card_mul_sum_sq (s := Finset.univ)).trans ?_
    rw [Finset.card_univ]
    refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun j _ ↦ ?_) (by positivity)
    have hterm := diff_vivj_trig_sq (algV xa b) (algV xa' b) (algV xa j) (algV xa' j)
      (algTheta xa b - algTheta xa j) (algTheta xa' b - algTheta xa' j)
      (net.conductance b j) (-net.susceptance b j) vM
      (hv_le x hx j) (hv_le xHat hxHat b) (hv_le xHat hxHat j) hvM_pos
      Real.sin Real.cos Real.abs_sin_le_one Real.abs_cos_le_one hsin_lip hcos_lip
    rw [abs_neg] at hterm
    have hth : ((algTheta xa b - algTheta xa j) - (algTheta xa' b - algTheta xa' j)) ^ 2 ≤
        2 * ((algTheta xa b - algTheta xa' b) ^ 2 +
          (algTheta xa j - algTheta xa' j) ^ 2) := by
      have hd : (algTheta xa b - algTheta xa j) - (algTheta xa' b - algTheta xa' j) =
          (algTheta xa b - algTheta xa' b) - (algTheta xa j - algTheta xa' j) := by ring
      rw [hd]
      exact sq_sub_le_two_sum_sq _ _
    exact flow_term_combine _ _ _ _ _ _ _ _ (sq_nonneg _) (by positivity) hterm hth
  have hsq_le : euclideanNorm (compactNonlin net x - compactNonlin net xHat) ^ 2 ≤
      euclideanNorm (powerNetworkLipschitzMatrix net box *ᵥ (x - xHat)) ^ 2 := by
    rw [euclideanNorm_sq_eq_dotProduct, euclideanNorm_sq_eq_dotProduct]
    have hLHS : (compactNonlin net x - compactNonlin net xHat) ⬝ᵥ
          (compactNonlin net x - compactNonlin net xHat) =
        ∑ k : NonlinIdx Gen Load, (compactNonlin net x k - compactNonlin net xHat k) ^ 2 := by
      simp only [dotProduct, Pi.sub_apply, sq]
    have hRHS : (powerNetworkLipschitzMatrix net box *ᵥ (x - xHat)) ⬝ᵥ
          (powerNetworkLipschitzMatrix net box *ᵥ (x - xHat)) =
        ∑ s : StateIdx Gen Load,
          (powerNetworkLipschitzDiag net box s) ^ 2 * (x s - xHat s) ^ 2 := by
      simp only [dotProduct, Pi.sub_apply, powerNetworkLipschitzMatrix, Matrix.mulVec_diagonal, sq]
      refine Finset.sum_congr rfl fun s _ ↦ ?_
      ring
    rw [hLHS, hRHS]
    have hFlowSum :
        ∑ b : Bus Gen Load,
          ((activePowerFlow net (algV xa) (algTheta xa) b -
              activePowerFlow net (algV xa') (algTheta xa') b) ^ 2 +
            (reactivePowerFlow net (algV xa) (algTheta xa) b -
              reactivePowerFlow net (algV xa') (algTheta xa') b) ^ 2) ≤
        (32 * nBus * vM ^ 2 * gSum) * ∑ b : Bus Gen Load, (algV xa b - algV xa' b) ^ 2 +
        (32 * nBus * vM ^ 4 * gSum) * ∑ b : Bus Gen Load, (algTheta xa b - algTheta xa' b) ^ 2 := by
      have hpoint : ∀ b : Bus Gen Load,
          (activePowerFlow net (algV xa) (algTheta xa) b -
              activePowerFlow net (algV xa') (algTheta xa') b) ^ 2 +
            (reactivePowerFlow net (algV xa) (algTheta xa) b -
              reactivePowerFlow net (algV xa') (algTheta xa') b) ^ 2 ≤
          8 * nBus * ∑ j : Bus Gen Load,
            (|net.conductance b j| + |net.susceptance b j|) ^ 2 *
              (vM ^ 2 * (algV xa b - algV xa' b) ^ 2 +
                vM ^ 2 * (algV xa j - algV xa' j) ^ 2 +
                2 * vM ^ 4 * ((algTheta xa b - algTheta xa' b) ^ 2 +
                  (algTheta xa j - algTheta xa' j) ^ 2)) := by
        intro b
        have hp := hp_flow_sq b
        have hq := hq_flow_sq b
        rw [Finset.mul_sum] at hp hq ⊢
        calc _ ≤ _ := add_le_add hp hq
          _ = _ := by
              rw [← Finset.sum_add_distrib]
              refine Finset.sum_congr rfl fun j _ ↦ ?_
              ring
      have hsum1 :
          ∑ b : Bus Gen Load, 8 * nBus * ∑ j : Bus Gen Load,
            (|net.conductance b j| + |net.susceptance b j|) ^ 2 *
              (vM ^ 2 * (algV xa b - algV xa' b) ^ 2 +
                vM ^ 2 * (algV xa j - algV xa' j) ^ 2 +
                2 * vM ^ 4 * ((algTheta xa b - algTheta xa' b) ^ 2 +
                  (algTheta xa j - algTheta xa' j) ^ 2)) ≤
          (32 * nBus * vM ^ 2 * gSum) * ∑ b : Bus Gen Load, (algV xa b - algV xa' b) ^ 2 +
          (32 * nBus * vM ^ 4 * gSum) *
            ∑ b : Bus Gen Load, (algTheta xa b - algTheta xa' b) ^ 2 := by
        have hV_single : ∀ b j : Bus Gen Load,
            (algV xa b - algV xa' b) ^ 2 + (algV xa j - algV xa' j) ^ 2 ≤
              2 * ∑ c : Bus Gen Load, (algV xa c - algV xa' c) ^ 2 := by
          intro b j
          have hb := Finset.single_le_sum (fun c _ ↦ sq_nonneg (algV xa c - algV xa' c))
            (Finset.mem_univ b)
          have hj := Finset.single_le_sum (fun c _ ↦ sq_nonneg (algV xa c - algV xa' c))
            (Finset.mem_univ j)
          linarith
        have hT_single : ∀ b j : Bus Gen Load,
            (algTheta xa b - algTheta xa' b) ^ 2 + (algTheta xa j - algTheta xa' j) ^ 2 ≤
              2 * ∑ c : Bus Gen Load, (algTheta xa c - algTheta xa' c) ^ 2 := by
          intro b j
          have hb := Finset.single_le_sum (fun c _ ↦ sq_nonneg (algTheta xa c - algTheta xa' c))
            (Finset.mem_univ b)
          have hj := Finset.single_le_sum (fun c _ ↦ sq_nonneg (algTheta xa c - algTheta xa' c))
            (Finset.mem_univ j)
          linarith
        have hgSum_nn : 0 ≤ gSum :=
          Finset.sum_nonneg fun b₁ _ ↦ Finset.sum_nonneg fun b₂ _ ↦ sq_nonneg _
        have hnBus_nn : 0 ≤ nBus := Nat.cast_nonneg _
        have hSV_nn : 0 ≤ ∑ c : Bus Gen Load, (algV xa c - algV xa' c) ^ 2 :=
          Finset.sum_nonneg fun c _ ↦ sq_nonneg _
        have hST_nn : 0 ≤ ∑ c : Bus Gen Load, (algTheta xa c - algTheta xa' c) ^ 2 :=
          Finset.sum_nonneg fun c _ ↦ sq_nonneg _
        calc ∑ b : Bus Gen Load, 8 * nBus * ∑ j : Bus Gen Load, _
            ≤ ∑ b : Bus Gen Load, 8 * nBus * ∑ j : Bus Gen Load,
                (|net.conductance b j| + |net.susceptance b j|) ^ 2 *
                  (2 * vM ^ 2 * ∑ c, (algV xa c - algV xa' c) ^ 2 +
                    4 * vM ^ 4 * ∑ c, (algTheta xa c - algTheta xa' c) ^ 2) := by
              refine Finset.sum_le_sum fun b _ ↦ mul_le_mul_of_nonneg_left
                (Finset.sum_le_sum fun j _ ↦ mul_le_mul_of_nonneg_left ?_ (sq_nonneg _))
                (by positivity)
              have h1 := mul_le_mul_of_nonneg_left (hV_single b j) (sq_nonneg vM)
              have h2 := mul_le_mul_of_nonneg_left (hT_single b j)
                (mul_nonneg (by norm_num : (0 : ℝ) ≤ 2) (sq_nonneg (vM ^ 2)))
              linarith
          _ = (16 * nBus * vM ^ 2 * gSum) * ∑ c, (algV xa c - algV xa' c) ^ 2 +
                (32 * nBus * vM ^ 4 * gSum) * ∑ c, (algTheta xa c - algTheta xa' c) ^ 2 := by
              simp only [← Finset.sum_mul, ← Finset.mul_sum]
              dsimp [gSum]
              ring
          _ ≤ (32 * nBus * vM ^ 2 * gSum) * ∑ b : Bus Gen Load, (algV xa b - algV xa' b) ^ 2 +
                (32 * nBus * vM ^ 4 * gSum) *
                  ∑ b : Bus Gen Load, (algTheta xa b - algTheta xa' b) ^ 2 := by
              refine add_le_add_left (mul_le_mul_of_nonneg_right ?_ hSV_nn) _
              have : 0 ≤ nBus * vM ^ 2 * gSum := by positivity
              linarith
      exact (Finset.sum_le_sum fun b _ ↦ hpoint b).trans hsum1
    have hGenTerms : ∀ i : Gen,
        (nonlinFd xd xa (Sum.inl i) - nonlinFd xd' xa' (Sum.inl i)) ^ 2 +
        (nonlinFd xd xa (Sum.inr (Sum.inl i)) - nonlinFd xd' xa' (Sum.inr (Sum.inl i))) ^ 2 +
        (nonlinFd xd xa (Sum.inr (Sum.inr i)) - nonlinFd xd' xa' (Sum.inr (Sum.inr i))) ^ 2 +
        (nonlinFa net xd xa (Sum.inl (Sum.inl (Sum.inl (Sum.inl i)))) -
          nonlinFa net xd' xa' (Sum.inl (Sum.inl (Sum.inl (Sum.inl i))))) ^ 2 +
        (nonlinFa net xd xa (Sum.inl (Sum.inl (Sum.inl (Sum.inr i)))) -
          nonlinFa net xd' xa' (Sum.inl (Sum.inl (Sum.inl (Sum.inr i))))) ^ 2 +
        (nonlinFa net xd xa (Sum.inl (Sum.inl (Sum.inr (Sum.inl i)))) -
          nonlinFa net xd' xa' (Sum.inl (Sum.inl (Sum.inr (Sum.inl i))))) ^ 2 +
        (nonlinFa net xd xa (Sum.inl (Sum.inl (Sum.inr (Sum.inr i)))) -
          nonlinFa net xd' xa' (Sum.inl (Sum.inl (Sum.inr (Sum.inr i))))) ^ 2 +
        (nonlinFa net xd xa (Sum.inl (Sum.inr i)) -
          nonlinFa net xd' xa' (Sum.inl (Sum.inr i))) ^ 2 ≤
        (algPG xa i - algPG xa' i) ^ 2 +
        (8 * vM ^ 2) * (dynEq' xd i - dynEq' xd' i) ^ 2 +
        (12 * vM ^ 2 + 16 * eM ^ 2 * vM ^ 2 + 32 * vM ^ 4) * (dynDelta xd i - dynDelta xd' i) ^ 2 +
        (6 + 8 * eM ^ 2 + 20 * vM ^ 2) * (algV xa (Sum.inl i) - algV xa' (Sum.inl i)) ^ 2 +
        (12 * vM ^ 2 + 16 * eM ^ 2 * vM ^ 2 + 32 * vM ^ 4) *
          (algTheta xa (Sum.inl i) - algTheta xa' (Sum.inl i)) ^ 2 := by
      intro i
      simp only [nonlinFd_def, nonlinFa_def, Sum.elim_inl, Sum.elim_inr]
      have hfd2 := diff_v_cos_sq (algV xa (Sum.inl i)) (algV xa' (Sum.inl i))
        (dynDelta xd i - algTheta xa (Sum.inl i)) (dynDelta xd' i - algTheta xa' (Sum.inl i))
        vM (hv_le xHat hxHat (Sum.inl i)) hvM_pos
      have hfd3 := diff_v_sin_sq (algV xa (Sum.inl i)) (algV xa' (Sum.inl i))
        (dynDelta xd i - algTheta xa (Sum.inl i)) (dynDelta xd' i - algTheta xa' (Sum.inl i))
        vM (hv_le xHat hxHat (Sum.inl i)) hvM_pos
      have hfa1 := diff_ev_trig_sq (dynEq' xd i) (dynEq' xd' i)
        (algV xa (Sum.inl i)) (algV xa' (Sum.inl i))
        (dynDelta xd i - algTheta xa (Sum.inl i)) (dynDelta xd' i - algTheta xa' (Sum.inl i))
        eM vM (he_le xHat hxHat i) (hv_le x hx (Sum.inl i)) (hv_le xHat hxHat (Sum.inl i))
        heM_pos hvM_pos Real.sin Real.abs_sin_le_one hsin_lip
      have hfa3 := diff_ev_trig_sq (dynEq' xd i) (dynEq' xd' i)
        (algV xa (Sum.inl i)) (algV xa' (Sum.inl i))
        (dynDelta xd i - algTheta xa (Sum.inl i)) (dynDelta xd' i - algTheta xa' (Sum.inl i))
        eM vM (he_le xHat hxHat i) (hv_le x hx (Sum.inl i)) (hv_le xHat hxHat (Sum.inl i))
        heM_pos hvM_pos Real.cos Real.abs_cos_le_one hcos_lip
      have hfa2 := diff_v2_trig_sq (algV xa (Sum.inl i)) (algV xa' (Sum.inl i))
        (dynDelta xd i - algTheta xa (Sum.inl i)) (dynDelta xd' i - algTheta xa' (Sum.inl i))
        vM (hv_le x hx (Sum.inl i)) (hv_le xHat hxHat (Sum.inl i)) hvM_pos
        Real.sin Real.abs_sin_le_one hsin_lip
      have hfa5 := diff_v2_trig_sq (algV xa (Sum.inl i)) (algV xa' (Sum.inl i))
        (dynDelta xd i - algTheta xa (Sum.inl i)) (dynDelta xd' i - algTheta xa' (Sum.inl i))
        vM (hv_le x hx (Sum.inl i)) (hv_le xHat hxHat (Sum.inl i)) hvM_pos
        Real.cos Real.abs_cos_le_one hcos_lip
      have hfa4 : (algV xa (Sum.inl i) ^ 2 - algV xa' (Sum.inl i) ^ 2) ^ 2 ≤
          4 * vM ^ 2 * (algV xa (Sum.inl i) - algV xa' (Sum.inl i)) ^ 2 := by
        have habs : |algV xa (Sum.inl i) + algV xa' (Sum.inl i)| ≤ 2 * vM := by
          calc |algV xa (Sum.inl i) + algV xa' (Sum.inl i)|
              ≤ |algV xa (Sum.inl i)| + |algV xa' (Sum.inl i)| := abs_add_le _ _
            _ ≤ vM + vM := add_le_add (hv_le x hx (Sum.inl i)) (hv_le xHat hxHat (Sum.inl i))
            _ = 2 * vM := by ring
        have hvv : (algV xa (Sum.inl i) + algV xa' (Sum.inl i)) ^ 2 ≤ (2 * vM) ^ 2 := by
          rw [← sq_abs]
          exact pow_le_pow_left₀ (abs_nonneg _) habs 2
        calc (algV xa (Sum.inl i) ^ 2 - algV xa' (Sum.inl i) ^ 2) ^ 2
            = (algV xa (Sum.inl i) + algV xa' (Sum.inl i)) ^ 2 *
                (algV xa (Sum.inl i) - algV xa' (Sum.inl i)) ^ 2 := by ring
          _ ≤ (2 * vM) ^ 2 * (algV xa (Sum.inl i) - algV xa' (Sum.inl i)) ^ 2 :=
              mul_le_mul_of_nonneg_right hvv (sq_nonneg _)
          _ = 4 * vM ^ 2 * (algV xa (Sum.inl i) - algV xa' (Sum.inl i)) ^ 2 := by ring
      have hdiff_dt : ((dynDelta xd i - algTheta xa (Sum.inl i)) -
            (dynDelta xd' i - algTheta xa' (Sum.inl i))) ^ 2 ≤
          2 * ((dynDelta xd i - dynDelta xd' i) ^ 2 +
            (algTheta xa (Sum.inl i) - algTheta xa' (Sum.inl i)) ^ 2) := by
        have hd : (dynDelta xd i - algTheta xa (Sum.inl i)) -
              (dynDelta xd' i - algTheta xa' (Sum.inl i)) =
            (dynDelta xd i - dynDelta xd' i) -
              (algTheta xa (Sum.inl i) - algTheta xa' (Sum.inl i)) := by ring
        rw [hd]
        exact sq_sub_le_two_sum_sq _ _
      exact gen_coord_combine _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
        hfd2 hfd3 hfa1 hfa2 hfa3 hfa4 hfa5 hdiff_dt
    have hLHS_decomp :
        ∑ k : NonlinIdx Gen Load, (compactNonlin net x k - compactNonlin net xHat k) ^ 2 =
        (∑ i : Gen,
          ((nonlinFd xd xa (Sum.inl i) - nonlinFd xd' xa' (Sum.inl i)) ^ 2 +
          (nonlinFd xd xa (Sum.inr (Sum.inl i)) - nonlinFd xd' xa' (Sum.inr (Sum.inl i))) ^ 2 +
          (nonlinFd xd xa (Sum.inr (Sum.inr i)) - nonlinFd xd' xa' (Sum.inr (Sum.inr i))) ^ 2 +
          (nonlinFa net xd xa (Sum.inl (Sum.inl (Sum.inl (Sum.inl i)))) -
            nonlinFa net xd' xa' (Sum.inl (Sum.inl (Sum.inl (Sum.inl i))))) ^ 2 +
          (nonlinFa net xd xa (Sum.inl (Sum.inl (Sum.inl (Sum.inr i)))) -
            nonlinFa net xd' xa' (Sum.inl (Sum.inl (Sum.inl (Sum.inr i))))) ^ 2 +
          (nonlinFa net xd xa (Sum.inl (Sum.inl (Sum.inr (Sum.inl i)))) -
            nonlinFa net xd' xa' (Sum.inl (Sum.inl (Sum.inr (Sum.inl i))))) ^ 2 +
          (nonlinFa net xd xa (Sum.inl (Sum.inl (Sum.inr (Sum.inr i)))) -
            nonlinFa net xd' xa' (Sum.inl (Sum.inl (Sum.inr (Sum.inr i))))) ^ 2 +
          (nonlinFa net xd xa (Sum.inl (Sum.inr i)) -
            nonlinFa net xd' xa' (Sum.inl (Sum.inr i))) ^ 2)) +
        ∑ b : Bus Gen Load,
          ((activePowerFlow net (algV xa) (algTheta xa) b -
              activePowerFlow net (algV xa') (algTheta xa') b) ^ 2 +
            (reactivePowerFlow net (algV xa) (algTheta xa) b -
              reactivePowerFlow net (algV xa') (algTheta xa') b) ^ 2) := by
      simp only [compactNonlin_def, Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr,
        nonlinFa_def]
      simp only [Finset.sum_add_distrib]
      ring
    have hRHS_decomp :
        ∑ s : StateIdx Gen Load, (powerNetworkLipschitzDiag net box s) ^ 2 * (x s - xHat s) ^ 2 =
        (∑ i : Gen, (12 * vM ^ 2 + 16 * eM ^ 2 * vM ^ 2 + 32 * vM ^ 4) *
          (dynDelta xd i - dynDelta xd' i) ^ 2) +
        (∑ i : Gen, (8 * vM ^ 2) * (dynEq' xd i - dynEq' xd' i) ^ 2) +
        (∑ i : Gen, (algPG xa i - algPG xa' i) ^ 2) +
        (∑ b : Bus Gen Load,
          (6 + 8 * eM ^ 2 + 20 * vM ^ 2 + 32 * nBus * vM ^ 2 * gSum) *
            (algV xa b - algV xa' b) ^ 2) +
        (∑ b : Bus Gen Load,
          (12 * vM ^ 2 + 16 * eM ^ 2 * vM ^ 2 + 32 * vM ^ 4 + 32 * nBus * vM ^ 4 * gSum) *
            (algTheta xa b - algTheta xa' b) ^ 2) := by
      have hd1 : ∀ i : Gen, powerNetworkLipschitzDiag net box (Sum.inl (Sum.inl (Sum.inl i))) =
          Real.sqrt (12 * vM ^ 2 + 16 * eM ^ 2 * vM ^ 2 + 32 * vM ^ 4) := fun i ↦ by
        simp only [powerNetworkLipschitzDiag, Sum.elim_inl]
        exact (dynDelta_def _ i).symm.trans (dynDelta_mkDynVec _ _ _ _ i)
      have hd2 : ∀ i : Gen, powerNetworkLipschitzDiag net box (Sum.inl (Sum.inl (Sum.inr i))) = 0 :=
        fun i ↦ by
          simp only [powerNetworkLipschitzDiag, Sum.elim_inl]
          exact (dynOmega_def _ i).symm.trans (dynOmega_mkDynVec _ _ _ _ i)
      have hd3 : ∀ i : Gen, powerNetworkLipschitzDiag net box (Sum.inl (Sum.inr (Sum.inl i))) =
          Real.sqrt (8 * vM ^ 2) := fun i ↦ by
        simp only [powerNetworkLipschitzDiag, Sum.elim_inl]
        exact (dynEq'_def _ i).symm.trans (dynEq'_mkDynVec _ _ _ _ i)
      have hd4 : ∀ i : Gen, powerNetworkLipschitzDiag net box (Sum.inl (Sum.inr (Sum.inr i))) = 0 :=
        fun i ↦ by
          simp only [powerNetworkLipschitzDiag, Sum.elim_inl]
          exact (dynEd'_def _ i).symm.trans (dynEd'_mkDynVec _ _ _ _ i)
      have ha1 : ∀ i : Gen, powerNetworkLipschitzDiag net box (Sum.inr (Sum.inl (Sum.inl i))) = 1 :=
        fun i ↦ by
          simp only [powerNetworkLipschitzDiag, Sum.elim_inr]
          exact (algPG_def _ i).symm.trans (algPG_mkAlgVec _ _ _ _ i)
      have ha2 : ∀ i : Gen, powerNetworkLipschitzDiag net box (Sum.inr (Sum.inl (Sum.inr i))) = 0 :=
        fun i ↦ by
          simp only [powerNetworkLipschitzDiag, Sum.elim_inr]
          exact (algQG_def _ i).symm.trans (algQG_mkAlgVec _ _ _ _ i)
      have ha3 : ∀ b : Bus Gen Load,
          powerNetworkLipschitzDiag net box (Sum.inr (Sum.inr (Sum.inl b))) =
          Real.sqrt (6 + 8 * eM ^ 2 + 20 * vM ^ 2 + 32 * nBus * vM ^ 2 * gSum) := fun b ↦ by
        simp only [powerNetworkLipschitzDiag, Sum.elim_inr]
        exact (algV_def _ b).symm.trans (algV_mkAlgVec _ _ _ _ b)
      have ha4 : ∀ b : Bus Gen Load,
          powerNetworkLipschitzDiag net box (Sum.inr (Sum.inr (Sum.inr b))) =
          Real.sqrt (12 * vM ^ 2 + 16 * eM ^ 2 * vM ^ 2 + 32 * vM ^ 4 +
            32 * nBus * vM ^ 4 * gSum) := fun b ↦ by
        simp only [powerNetworkLipschitzDiag, Sum.elim_inr]
        exact (algTheta_def _ b).symm.trans (algTheta_mkAlgVec _ _ _ _ b)
      simp only [Fintype.sum_sum_type, hd1, hd2, hd3, hd4, ha1, ha2, ha3, ha4]
      rw [Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity),
        Real.sq_sqrt (by positivity)]
      simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_mul,
        Finset.sum_const_zero, add_zero, one_pow, one_mul]
      have hxd : ∀ a, xd a = x (Sum.inl a) := fun _ ↦ rfl
      have hxa : ∀ a, xa a = x (Sum.inr a) := fun _ ↦ rfl
      have hxd' : ∀ a, xd' a = xHat (Sum.inl a) := fun _ ↦ rfl
      have hxa' : ∀ a, xa' a = xHat (Sum.inr a) := fun _ ↦ rfl
      simp only [dynDelta_def, dynEq'_def, algPG_def, algV_def, algTheta_def, hxd, hxa, hxd', hxa']
      ring
    rw [hLHS_decomp, hRHS_decomp]
    have h1 := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) ↦ hGenTerms i
    have hV_gen : ∑ i : Gen, (6 + 8 * eM ^ 2 + 20 * vM ^ 2) *
          (algV xa (Sum.inl i) - algV xa' (Sum.inl i)) ^ 2 ≤
        ∑ b : Bus Gen Load, (6 + 8 * eM ^ 2 + 20 * vM ^ 2) *
          (algV xa b - algV xa' b) ^ 2 := by
      rw [Fintype.sum_sum_type]
      exact le_add_of_nonneg_right (Finset.sum_nonneg fun j _ ↦ by positivity)
    have hT_gen : ∑ i : Gen, (12 * vM ^ 2 + 16 * eM ^ 2 * vM ^ 2 + 32 * vM ^ 4) *
          (algTheta xa (Sum.inl i) - algTheta xa' (Sum.inl i)) ^ 2 ≤
        ∑ b : Bus Gen Load, (12 * vM ^ 2 + 16 * eM ^ 2 * vM ^ 2 + 32 * vM ^ 4) *
          (algTheta xa b - algTheta xa' b) ^ 2 := by
      rw [Fintype.sum_sum_type]
      exact le_add_of_nonneg_right (Finset.sum_nonneg fun j _ ↦ by positivity)
    simp only [Finset.sum_add_distrib] at h1
    have h1' :
        (∑ i : Gen, (nonlinFd xd xa (Sum.inl i) - nonlinFd xd' xa' (Sum.inl i)) ^ 2) +
        (∑ i : Gen, (nonlinFd xd xa (Sum.inr (Sum.inl i)) -
          nonlinFd xd' xa' (Sum.inr (Sum.inl i))) ^ 2) +
        (∑ i : Gen, (nonlinFd xd xa (Sum.inr (Sum.inr i)) -
          nonlinFd xd' xa' (Sum.inr (Sum.inr i))) ^ 2) +
        (∑ i : Gen, (nonlinFa net xd xa (Sum.inl (Sum.inl (Sum.inl (Sum.inl i)))) -
          nonlinFa net xd' xa' (Sum.inl (Sum.inl (Sum.inl (Sum.inl i))))) ^ 2) +
        (∑ i : Gen, (nonlinFa net xd xa (Sum.inl (Sum.inl (Sum.inl (Sum.inr i)))) -
          nonlinFa net xd' xa' (Sum.inl (Sum.inl (Sum.inl (Sum.inr i))))) ^ 2) +
        (∑ i : Gen, (nonlinFa net xd xa (Sum.inl (Sum.inl (Sum.inr (Sum.inl i)))) -
          nonlinFa net xd' xa' (Sum.inl (Sum.inl (Sum.inr (Sum.inl i))))) ^ 2) +
        (∑ i : Gen, (nonlinFa net xd xa (Sum.inl (Sum.inl (Sum.inr (Sum.inr i)))) -
          nonlinFa net xd' xa' (Sum.inl (Sum.inl (Sum.inr (Sum.inr i))))) ^ 2) +
        (∑ i : Gen, (nonlinFa net xd xa (Sum.inl (Sum.inr i)) -
          nonlinFa net xd' xa' (Sum.inl (Sum.inr i))) ^ 2) ≤
        (∑ i : Gen, (algPG xa i - algPG xa' i) ^ 2) +
        (∑ i : Gen, (8 * vM ^ 2) * (dynEq' xd i - dynEq' xd' i) ^ 2) +
        (∑ i : Gen, (12 * vM ^ 2 + 16 * eM ^ 2 * vM ^ 2 + 32 * vM ^ 4) *
          (dynDelta xd i - dynDelta xd' i) ^ 2) +
        (∑ b : Bus Gen Load, (6 + 8 * eM ^ 2 + 20 * vM ^ 2) *
          (algV xa b - algV xa' b) ^ 2) +
        (∑ b : Bus Gen Load, (12 * vM ^ 2 + 16 * eM ^ 2 * vM ^ 2 + 32 * vM ^ 4) *
          (algTheta xa b - algTheta xa' b) ^ 2) :=
      h1.trans (add_le_add (add_le_add_right hV_gen _) hT_gen)
    have htot := add_le_add h1' hFlowSum
    simp only [← Finset.sum_add_distrib] at htot
    exact htot.trans_eq (by
      simp only [Finset.sum_add_distrib, ← Finset.mul_sum]
      ring)
  nlinarith [euclideanNorm_nonneg (compactNonlin net x - compactNonlin net xHat),
    euclideanNorm_nonneg (powerNetworkLipschitzMatrix net box *ᵥ (x - xHat))]

end OperatingBoxAndLipschitz

section PMUAndDisturbance

variable {Gen Load PmuBus PmuBranch Branch : Type*}
  [Fintype Gen] [Fintype Load]

/-- Exact complex-to-real admittance current equation:
`[Re(Y_ft V); Im(Y_ft V)] = [[Re Y_ft, -Im Y_ft]; [Im Y_ft, Re Y_ft]] *ᵥ [V_R; V_I]`. -/
theorem pmuCurrent_complex_eq_real_block (Y_ft : Matrix Branch (Bus Gen Load) ℂ)
    (vR vI : Bus Gen Load → ℝ) :
    Sum.elim
        (fun b ↦ ((Y_ft *ᵥ fun j ↦ (vR j : ℂ) + Complex.I * (vI j : ℂ)) b).re)
        (fun b ↦ ((Y_ft *ᵥ fun j ↦ (vR j : ℂ) + Complex.I * (vI j : ℂ)) b).im) =
      fromBlocks (Y_ft.map Complex.re) (-Y_ft.map Complex.im)
        (Y_ft.map Complex.im) (Y_ft.map Complex.re) *ᵥ Sum.elim vR vI := by
  ext (b | b)
  · simp [Matrix.mulVec, dotProduct, Complex.re_sum, Complex.mul_re, Finset.sum_sub_distrib]; ring
  · simp [Matrix.mulVec, dotProduct, Complex.im_sum, Complex.mul_im, Finset.sum_add_distrib]; ring

/-- Algebraic-state PMU measurement matrix `C̃` mapping rectangular voltage coordinates onto
selected bus voltage phasors (`s_n`) and selected directed-branch current phasors
(`S_n`, `Y_ft`). -/
def pmuOutputMatrixTilde [Fintype Branch] (s_n : Matrix PmuBus (Bus Gen Load) ℝ)
    (S_n : Matrix PmuBranch Branch ℝ) (Y_ft : Matrix Branch (Bus Gen Load) ℂ) :
    Matrix ((PmuBus ⊕ PmuBus) ⊕ (PmuBranch ⊕ PmuBranch)) (AlgebraicIdx Gen Load) ℝ :=
  fromBlocks
    (0 : Matrix (PmuBus ⊕ PmuBus) (Gen ⊕ Gen) ℝ)
    (fromBlocks s_n 0 0 s_n)
    (0 : Matrix (PmuBranch ⊕ PmuBranch) (Gen ⊕ Gen) ℝ)
    (fromBlocks
      (S_n * Y_ft.map Complex.re) (-(S_n * Y_ft.map Complex.im))
      (S_n * Y_ft.map Complex.im) (S_n * Y_ft.map Complex.re))

omit [Fintype Gen] [Fintype Load] in
/-- Definitional unfolding of `pmuOutputMatrixTilde`. -/
theorem pmuOutputMatrixTilde_def [Fintype Branch] (s_n : Matrix PmuBus (Bus Gen Load) ℝ)
    (S_n : Matrix PmuBranch Branch ℝ) (Y_ft : Matrix Branch (Bus Gen Load) ℂ) :
    pmuOutputMatrixTilde s_n S_n Y_ft =
      fromBlocks
        (0 : Matrix (PmuBus ⊕ PmuBus) (Gen ⊕ Gen) ℝ)
        (fromBlocks s_n 0 0 s_n)
        (0 : Matrix (PmuBranch ⊕ PmuBranch) (Gen ⊕ Gen) ℝ)
        (fromBlocks
          (S_n * Y_ft.map Complex.re) (-(S_n * Y_ft.map Complex.im))
          (S_n * Y_ft.map Complex.im) (S_n * Y_ft.map Complex.re)) := by
  rfl

/-- Full NDAE PMU measurement matrix `C = [0, C̃]`. -/
def pmuOutputMatrix [Fintype Branch] (s_n : Matrix PmuBus (Bus Gen Load) ℝ)
    (S_n : Matrix PmuBranch Branch ℝ) (Y_ft : Matrix Branch (Bus Gen Load) ℂ) :
    Matrix ((PmuBus ⊕ PmuBus) ⊕ (PmuBranch ⊕ PmuBranch)) (StateIdx Gen Load) ℝ :=
  fromCols 0 (pmuOutputMatrixTilde s_n S_n Y_ft)

omit [Fintype Gen] [Fintype Load] in
/-- Definitional unfolding of `pmuOutputMatrix`. -/
theorem pmuOutputMatrix_def [Fintype Branch] (s_n : Matrix PmuBus (Bus Gen Load) ℝ)
    (S_n : Matrix PmuBranch Branch ℝ) (Y_ft : Matrix Branch (Bus Gen Load) ℂ) :
    pmuOutputMatrix s_n S_n Y_ft = fromCols 0 (pmuOutputMatrixTilde s_n S_n Y_ft) := by
  rfl

/-- Evaluating `pmuOutputMatrix s_n S_n Y_ft` on a state vector whose rectangular bus voltage
components `(vR, vI)` occupy the last two algebraic slots yields the PMU bus voltage measurements
`[s_n *ᵥ vR; s_n *ᵥ vI]` stacked above the PMU branch current measurements
`[S_n *ᵥ Re(Y_ft V); S_n *ᵥ Im(Y_ft V)]`. -/
theorem pmuOutputMatrix_mulVec_eq [Fintype Branch] (s_n : Matrix PmuBus (Bus Gen Load) ℝ)
    (S_n : Matrix PmuBranch Branch ℝ) (Y_ft : Matrix Branch (Bus Gen Load) ℂ)
    (xd : DynamicIdx Gen → ℝ) (pG qG : Gen → ℝ) (vR vI : Bus Gen Load → ℝ) :
    pmuOutputMatrix s_n S_n Y_ft *ᵥ Sum.elim xd (mkAlgVec pG qG vR vI) =
      Sum.elim
        (Sum.elim (s_n *ᵥ vR) (s_n *ᵥ vI))
        (Sum.elim
          (S_n *ᵥ fun b ↦ ((Y_ft *ᵥ fun j ↦ (vR j : ℂ) + Complex.I * (vI j : ℂ)) b).re)
          (S_n *ᵥ fun b ↦ ((Y_ft *ᵥ fun j ↦ (vR j : ℂ) + Complex.I * (vI j : ℂ)) b).im)) := by
  have hcur := pmuCurrent_complex_eq_real_block Y_ft vR vI
  have hcur_re : (fun b ↦ ((Y_ft *ᵥ fun j ↦ (vR j : ℂ) + Complex.I * (vI j : ℂ)) b).re) =
      Y_ft.map Complex.re *ᵥ vR - Y_ft.map Complex.im *ᵥ vI := by
    ext b
    have hb := congrFun hcur (Sum.inl b)
    simpa [fromBlocks_mulVec, Matrix.neg_mulVec, sub_eq_add_neg] using hb
  have hcur_im : (fun b ↦ ((Y_ft *ᵥ fun j ↦ (vR j : ℂ) + Complex.I * (vI j : ℂ)) b).im) =
      Y_ft.map Complex.im *ᵥ vR + Y_ft.map Complex.re *ᵥ vI := by
    ext b
    have hb := congrFun hcur (Sum.inr b)
    simpa [fromBlocks_mulVec] using hb
  have hmk : mkAlgVec pG qG vR vI = Sum.elim (Sum.elim pG qG) (Sum.elim vR vI) := by
    ext ((i | i) | (b | b))
    · simpa only [Sum.elim_inl, algPG_def] using algPG_mkAlgVec pG qG vR vI i
    · simpa only [Sum.elim_inl, Sum.elim_inr, algQG_def] using algQG_mkAlgVec pG qG vR vI i
    · simpa only [Sum.elim_inr, Sum.elim_inl, algV_def] using algV_mkAlgVec pG qG vR vI b
    · simpa only [Sum.elim_inr, algTheta_def] using algTheta_mkAlgVec pG qG vR vI b
  rw [hcur_re, hcur_im, pmuOutputMatrix_def, pmuOutputMatrixTilde_def, hmk]
  have hfc : fromCols (0 : Matrix _ (DynamicIdx Gen) ℝ)
      (fromBlocks
        (0 : Matrix (PmuBus ⊕ PmuBus) (Gen ⊕ Gen) ℝ)
        (fromBlocks s_n 0 0 s_n)
        (0 : Matrix (PmuBranch ⊕ PmuBranch) (Gen ⊕ Gen) ℝ)
        (fromBlocks
          (S_n * Y_ft.map Complex.re) (-(S_n * Y_ft.map Complex.im))
          (S_n * Y_ft.map Complex.im) (S_n * Y_ft.map Complex.re))) *ᵥ
      Sum.elim xd (Sum.elim (Sum.elim pG qG) (Sum.elim vR vI)) =
      fromBlocks
        (0 : Matrix (PmuBus ⊕ PmuBus) (Gen ⊕ Gen) ℝ)
        (fromBlocks s_n 0 0 s_n)
        (0 : Matrix (PmuBranch ⊕ PmuBranch) (Gen ⊕ Gen) ℝ)
        (fromBlocks
          (S_n * Y_ft.map Complex.re) (-(S_n * Y_ft.map Complex.im))
          (S_n * Y_ft.map Complex.im) (S_n * Y_ft.map Complex.re)) *ᵥ
      Sum.elim (Sum.elim pG qG) (Sum.elim vR vI) := by
    ext r
    simp [Matrix.mulVec, dotProduct, Fintype.sum_sum_type]
  rw [hfc]
  ext ((i | i) | (k | k))
  · simp [fromBlocks_mulVec]
  · simp [fromBlocks_mulVec]
  · simp [fromBlocks_mulVec, Matrix.neg_mulVec, ← Matrix.mulVec_mulVec,
      sub_eq_add_neg, Matrix.mulVec_add, Matrix.mulVec_neg]
  · simp [fromBlocks_mulVec, Matrix.mulVec_add, ← Matrix.mulVec_mulVec]

/-- Disturbance input matrix `B_w = Blkdiag(I, 0, B_{w_R}, B_{w_L})` mapping combined process,
measurement, renewable, and load disturbances into the compact NDAE dynamics. -/
def disturbanceInputMatrix {p : Type*} [DecidableEq (DynamicIdx Gen)]
    (B_wR B_wL : Matrix (Bus Gen Load) (Bus Gen Load) ℝ) :
    Matrix (StateIdx Gen Load) ((DynamicIdx Gen ⊕ p) ⊕ (Bus Gen Load ⊕ Bus Gen Load)) ℝ :=
  fromBlocks
    (fromCols (1 : Matrix (DynamicIdx Gen) (DynamicIdx Gen) ℝ) (0 : Matrix (DynamicIdx Gen) p ℝ))
    (0 : Matrix (DynamicIdx Gen) (Bus Gen Load ⊕ Bus Gen Load) ℝ)
    (0 : Matrix (AlgebraicIdx Gen Load) (DynamicIdx Gen ⊕ p) ℝ)
    (fromRows
      (0 : Matrix (Gen ⊕ Gen) (Bus Gen Load ⊕ Bus Gen Load) ℝ)
      (fromBlocks B_wR 0 0 B_wL))

omit [Fintype Gen] [Fintype Load] in
/-- Definitional unfolding of `disturbanceInputMatrix`. -/
theorem disturbanceInputMatrix_def {p : Type*} [DecidableEq (DynamicIdx Gen)]
    (B_wR B_wL : Matrix (Bus Gen Load) (Bus Gen Load) ℝ) :
    disturbanceInputMatrix B_wR B_wL =
      fromBlocks
        (fromCols (1 : Matrix (DynamicIdx Gen) (DynamicIdx Gen) ℝ)
          (0 : Matrix (DynamicIdx Gen) p ℝ))
        (0 : Matrix (DynamicIdx Gen) (Bus Gen Load ⊕ Bus Gen Load) ℝ)
        (0 : Matrix (AlgebraicIdx Gen Load) (DynamicIdx Gen ⊕ p) ℝ)
        (fromRows
          (0 : Matrix (Gen ⊕ Gen) (Bus Gen Load ⊕ Bus Gen Load) ℝ)
          (fromBlocks B_wR 0 0 B_wL)) := by
  rfl

/-- Disturbance feedthrough matrix `D_w = [0, I, 0, 0]` mapping measurement noise into
the PMU output equation `y = C x + D_w w`. -/
def disturbanceFeedthroughMatrix {p : Type*} [DecidableEq p] :
    Matrix p ((DynamicIdx Gen ⊕ p) ⊕ (Bus Gen Load ⊕ Bus Gen Load)) ℝ :=
  fromCols (fromCols (0 : Matrix p (DynamicIdx Gen) ℝ) (1 : Matrix p p ℝ))
    (0 : Matrix p (Bus Gen Load ⊕ Bus Gen Load) ℝ)

omit [Fintype Gen] [Fintype Load] in
/-- Definitional unfolding of `disturbanceFeedthroughMatrix`. -/
theorem disturbanceFeedthroughMatrix_def {p : Type*} [DecidableEq p] :
    (disturbanceFeedthroughMatrix :
      Matrix p ((DynamicIdx Gen ⊕ p) ⊕ (Bus Gen Load ⊕ Bus Gen Load)) ℝ) =
      fromCols (fromCols (0 : Matrix p (DynamicIdx Gen) ℝ) (1 : Matrix p p ℝ))
        (0 : Matrix p (Bus Gen Load ⊕ Bus Gen Load) ℝ) := by
  rfl

end PMUAndDisturbance

end Papers.arxiv_2206_07623
