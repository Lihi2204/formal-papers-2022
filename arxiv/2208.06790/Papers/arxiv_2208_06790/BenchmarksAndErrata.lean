module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yalchin Efendiev, Wing Tat Leung, Wenyuan
   Li, Zecheng Zhang, "Hybrid explicit-implicit learning for multiscale problems with time
   dependent source", arXiv:2208.06790 (v1), https://arxiv.org/abs/2208.06790, DOI:
   https://doi.org/10.1016/j.cnsns.2022.107081. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Topology.ContinuousMap.Basic
public import Papers.arxiv_2208_06790.PodAndHybrid

/-!
# Benchmark Parametric Well Sources, SELU Activation, and Errata Counterexamples

This module formalizes the Scaled Exponential Linear Unit (SELU) activation function and its
universal-approximation regularity properties, the 4-parameter and 10-parameter multiscale
well-source families from Section 4, and compiling real-carrier counterexamples backing the source
discrepancies in `README.md#formalization-notes` for Yalchin Efendiev, Wing Tat Leung, Wenyuan
Li, and Zecheng Zhang, *Hybrid explicit-implicit learning for multiscale problems with time
dependent source* (`arXiv:2208.06790v1`), under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2208_06790.selu`, `Papers.arxiv_2208_06790.continuous_selu`,
  `Papers.arxiv_2208_06790.not_affine_selu`,
  `Papers.arxiv_2208_06790.exists_contDiffAt_deriv_ne_zero_selu`,
  `Papers.arxiv_2208_06790.selu_universal_approx_hypotheses`:
  SELU activation and verification of continuity, non-affineness, and `C¹` regularity with nonzero
  derivative for all `lam ≠ 0` and `α : ℝ`.
* `Papers.arxiv_2208_06790.fourParamBox`, `Papers.arxiv_2208_06790.fourParamWellSource`,
  `Papers.arxiv_2208_06790.continuous_fourParamWellSource_param`,
  `Papers.arxiv_2208_06790.continuous_linearProj_fourParamWellSource`,
  `Papers.arxiv_2208_06790.tenParamBox`, `Papers.arxiv_2208_06790.tenParamWellSource`,
  `Papers.arxiv_2208_06790.continuous_tenParamWellSource_param`,
  `Papers.arxiv_2208_06790.continuous_linearProj_tenParamWellSource`:
  compact parameter boxes `[1, 10]^4` and `[1, 20]^10`, 2-well and 5-well trigonometric sources,
  parameter linearity, and continuity of spatial linear projections into any normed space.
* `Papers.arxiv_2208_06790.errata_scs_zero_on_orthogonal_split`,
  `Papers.arxiv_2208_06790.errata_appendix_spurious_gamma_factor`,
  `Papers.arxiv_2208_06790.tentSpikeSource`,
  `Papers.arxiv_2208_06790.errata_spacetime_l2_discontinuity`:
  genuine-carrier counterexamples for Equation `\label{s_CS}` and Appendix A.

## Source correspondence

* `paper17.tex` (`arXiv:2208.06790v1`): Section 3 (`\label{secML}`,
  lines 398–401 and `\label{s_CS}` line 412); Section 4 (`\label{secNR}`, SELU line 551,
  4-parameter source lines 565–573, 10-parameter source lines 593–606 and 634); Appendix A
  (`\label{appendixA}`, line 668 and lines 880, 916 `\label{ineq-1}`, 948–951).

## Formalization Notes

* Equation `\label{s_CS}` (`paper17.tex` line 412): orthogonal nontrivial subspaces yield `γ = 0`,
  refuting strict positivity `0 < γ` (`errata_scs_zero_on_orthogonal_split`).
* Appendix A (`paper17.tex` lines 880, 916, 948): spurious factor of `γ` on the source-residual
  inner product makes line 948 fail at `n = 1` even when `0 < γ < 1` and the CFL bound holds
  strictly (`errata_appendix_spurious_gamma_factor`).
* Appendix A (`paper17.tex` line 668): space-time `L²` norm on `g` fails to control pointwise-time
  Backward Euler steps (`errata_spacetime_l2_discontinuity`).
-/

public section

open scoped InnerProductSpace BigOperators

namespace Papers.arxiv_2208_06790

/-! ### 1. Scaled Exponential Linear Unit (SELU) Activation (`paper17.tex` line 551) -/

section SeluActivation

/-- Scaled exponential linear unit activation mapping `x ≥ 0` to `lam * x` and `x < 0` to
`lam * α * (exp x - 1)`. -/
noncomputable def selu (lam α x : ℝ) : ℝ :=
  if 0 ≤ x then lam * x else lam * α * (Real.exp x - 1)

theorem selu_def (lam α : ℝ) :
    selu lam α = fun x ↦ if 0 ≤ x then lam * x else lam * α * (Real.exp x - 1) := by rfl

@[simp, grind =]
theorem selu_apply (lam α x : ℝ) :
    selu lam α x = if 0 ≤ x then lam * x else lam * α * (Real.exp x - 1) := by rfl

/-- On `[0, ∞)`, `selu lam α x` equals `lam * x`. -/
theorem selu_of_nonneg (lam α : ℝ) {x : ℝ} (hx : 0 ≤ x) : selu lam α x = lam * x := by
  rw [selu_apply, ite_eq_left_iff.mpr (fun h ↦ absurd hx h)]

/-- On `(-∞, 0)`, `selu lam α x` equals `lam * α * (exp x - 1)`. -/
theorem selu_of_neg (lam α : ℝ) {x : ℝ} (hx : x < 0) :
    selu lam α x = lam * α * (Real.exp x - 1) := by
  rw [selu_apply, ite_eq_right_iff.mpr (fun h ↦ absurd h (not_le.mpr hx))]

theorem selu_zero (lam α : ℝ) : selu lam α 0 = 0 := by
  rw [selu_of_nonneg lam α le_rfl, mul_zero]

/-- Continuity of `selu lam α` on `ℝ` for arbitrary parameters `lam` and `α`. -/
theorem continuous_selu (lam α : ℝ) : Continuous (selu lam α) := by
  rw [selu_def]
  refine continuous_if_le continuous_const continuous_id
    (continuous_const.mul continuous_id).continuousOn
    (continuous_const.mul (Real.continuous_exp.sub continuous_const)).continuousOn fun x hx ↦ ?_
  rw [← hx, mul_zero, Real.exp_zero, sub_self, mul_zero]

/-- For every nonzero scale `lam ≠ 0` and arbitrary `α : ℝ`, `selu lam α` is non-affine on `ℝ`. -/
theorem not_affine_selu {lam : ℝ} (hlam : lam ≠ 0) (α : ℝ) :
    ¬ ∃ a b : ℝ, ∀ t : ℝ, selu lam α t = a * t + b := by
  rintro ⟨a, b, hab⟩
  have h0 : b = 0 := by have h := hab 0; rw [selu_zero, mul_zero, zero_add] at h; exact h.symm
  have h1 : a = lam := by
    have h := hab 1
    rw [selu_of_nonneg lam α zero_le_one, mul_one, mul_one, h0, add_zero] at h; exact h.symm
  have hm1 : α * (1 - Real.exp (-1)) = 1 := by
    have h := hab (-1); rw [selu_of_neg lam α (by norm_num), h1, h0, add_zero] at h
    exact mul_left_cancel₀ hlam (by linarith)
  have hm2 : α * (1 - Real.exp (-2)) = 2 := by
    have h := hab (-2); rw [selu_of_neg lam α (by norm_num), h1, h0, add_zero] at h
    exact mul_left_cancel₀ hlam (by linarith)
  have hexp_sq : Real.exp (-2) = Real.exp (-1) ^ 2 := by rw [sq, ← Real.exp_add]; norm_num
  have hrel : 1 + Real.exp (-1) = 2 := calc
    1 + Real.exp (-1) = α * (1 - Real.exp (-1)) * (1 + Real.exp (-1)) := by rw [hm1, one_mul]
    _ = α * (1 - Real.exp (-2)) := by rw [hexp_sq]; ring
    _ = 2 := hm2
  linarith [Real.exp_lt_one_iff.mpr (show (-1 : ℝ) < 0 by norm_num)]

private lemma selu_eventuallyEq_one (lam α : ℝ) :
    selu lam α =ᶠ[nhds (1 : ℝ)] fun t : ℝ ↦ lam * t := by
  filter_upwards [Ioi_mem_nhds (zero_lt_one : (0 : ℝ) < 1)] with t ht
  exact selu_of_nonneg lam α (le_of_lt ht)

/-- Continuous differentiability of `selu lam α` of order `1` at `1`. -/
theorem contDiffAt_selu_one (lam α : ℝ) : ContDiffAt ℝ 1 (selu lam α) 1 :=
  (contDiffAt_const.mul contDiffAt_id).congr_of_eventuallyEq (selu_eventuallyEq_one lam α)

/-- Derivative of `selu lam α` at `1` equals `lam`. -/
theorem deriv_selu_one (lam α : ℝ) : deriv (selu lam α) 1 = lam := by
  rw [(selu_eventuallyEq_one lam α).deriv_eq]; simp

/-- Whenever `lam ≠ 0`, `selu lam α` admits a `C¹` point with nonzero derivative. -/
theorem exists_contDiffAt_deriv_ne_zero_selu {lam : ℝ} (hlam : lam ≠ 0) (α : ℝ) :
    ∃ x₀ : ℝ, ContDiffAt ℝ 1 (selu lam α) x₀ ∧ deriv (selu lam α) x₀ ≠ 0 :=
  ⟨1, contDiffAt_selu_one lam α, by rw [deriv_selu_one]; exact hlam⟩

/-- Combined universal-approximation regularity conditions for `selu lam α` when `lam ≠ 0`. -/
theorem selu_universal_approx_hypotheses {lam : ℝ} (hlam : lam ≠ 0) (α : ℝ) :
    Continuous (selu lam α) ∧ (¬ ∃ a b : ℝ, ∀ t : ℝ, selu lam α t = a * t + b) ∧
      ∃ x₀ : ℝ, ContDiffAt ℝ 1 (selu lam α) x₀ ∧ deriv (selu lam α) x₀ ≠ 0 :=
  ⟨continuous_selu lam α, not_affine_selu hlam α, exists_contDiffAt_deriv_ne_zero_selu hlam α⟩

end SeluActivation

/-! ### 2. Section 4 Parametric Well-Source Families (`paper17.tex` lines 565–606) -/

section ParametricSources

/-- Membership of `x : Fin 2 → ℝ` in the closed rectangle `[a₁, b₁] × [a₂, b₂]`. -/
def inWellBox (a₁ b₁ a₂ b₂ : ℝ) (x : Fin 2 → ℝ) : Prop :=
  x 0 ∈ Set.Icc a₁ b₁ ∧ x 1 ∈ Set.Icc a₂ b₂

@[simp, grind =]
theorem inWellBox_iff (a₁ b₁ a₂ b₂ : ℝ) (x : Fin 2 → ℝ) :
    inWellBox a₁ b₁ a₂ b₂ x ↔ x 0 ∈ Set.Icc a₁ b₁ ∧ x 1 ∈ Set.Icc a₂ b₂ := Iff.rfl

/-- Classical decidability of rectangular well-box membership over `ℝ`. -/
noncomputable instance instDecidableInWellBox (a₁ b₁ a₂ b₂ : ℝ) (x : Fin 2 → ℝ) :
    Decidable (inWellBox a₁ b₁ a₂ b₂ x) :=
  Classical.propDecidable _

private lemma continuous_linearProj_of_add_smul {k : ℕ} {H : Type*}
    [NormedAddCommGroup H] [NormedSpace ℝ H] (Φ : ((Fin 2 → ℝ) → ℝ) →ₗ[ℝ] H)
    {g : (Fin k → ℝ) → (Fin 2 → ℝ) → ℝ}
    (hadd : ∀ w₁ w₂ x, g (w₁ + w₂) x = g w₁ x + g w₂ x)
    (hsmul : ∀ c w x, g (c • w) x = c * g w x) :
    Continuous fun w : Fin k → ℝ ↦ Φ (g w) :=
  LinearMap.continuous_of_finiteDimensional
    { toFun := fun w ↦ Φ (g w)
      map_add' := fun w₁ w₂ ↦ by
        rw [show g (w₁ + w₂) = g w₁ + g w₂ from funext (hadd w₁ w₂), map_add]
      map_smul' := fun c w ↦ by
        rw [show g (c • w) = c • g w from funext (hsmul c w), map_smul, RingHom.id_apply] }

/-- Four-parameter hypercube `[1, 10]^4` in `Fin 4 → ℝ`. -/
def fourParamBox : Set (Fin 4 → ℝ) := Set.pi Set.univ fun _ ↦ Set.Icc (1 : ℝ) 10

theorem fourParamBox_def : fourParamBox = Set.pi Set.univ fun _ ↦ Set.Icc (1 : ℝ) 10 := by rfl

@[simp, grind =]
theorem mem_fourParamBox_iff (w : Fin 4 → ℝ) :
    w ∈ fourParamBox ↔ ∀ i : Fin 4, w i ∈ Set.Icc (1 : ℝ) 10 := Set.mem_univ_pi

/-- Compactness of `fourParamBox`. -/
theorem isCompact_fourParamBox : IsCompact fourParamBox := isCompact_univ_pi fun _ ↦ isCompact_Icc

/-- Nonemptiness of `fourParamBox`. -/
theorem nonempty_fourParamBox : fourParamBox.Nonempty :=
  ⟨fun _ ↦ 1, (mem_fourParamBox_iff _).mpr fun _ ↦ ⟨le_rfl, by norm_num⟩⟩

/-- Four-parameter two-well sinusoidal source `g_w(x, t)` supported on `[0.2, 0.3]^2` and
`[0.8, 0.9]^2`. -/
noncomputable def fourParamWellSource (T : ℝ) (w : Fin 4 → ℝ) (x : Fin 2 → ℝ) (t : ℝ) : ℝ :=
  if inWellBox (2 / 10) (3 / 10) (2 / 10) (3 / 10) x then
    100 * (w 0 * Real.sin (2 * Real.pi * t / T) + w 1 * Real.sin ((52 / 10) * Real.pi * t / T))
  else if inWellBox (8 / 10) (9 / 10) (8 / 10) (9 / 10) x then
    100 * (w 2 * Real.sin ((24 / 10) * Real.pi * t / T) + w 3 * Real.sin (4 * Real.pi * t / T))
  else 0

theorem fourParamWellSource_def (T : ℝ) :
    fourParamWellSource T = fun w x t ↦
      if inWellBox (2 / 10) (3 / 10) (2 / 10) (3 / 10) x then
        100 * (w 0 * Real.sin (2 * Real.pi * t / T) +
          w 1 * Real.sin ((52 / 10) * Real.pi * t / T))
      else if inWellBox (8 / 10) (9 / 10) (8 / 10) (9 / 10) x then
        100 * (w 2 * Real.sin ((24 / 10) * Real.pi * t / T) +
          w 3 * Real.sin (4 * Real.pi * t / T))
      else 0 := by rfl

@[simp, grind =]
theorem fourParamWellSource_apply (T : ℝ) (w : Fin 4 → ℝ) (x : Fin 2 → ℝ) (t : ℝ) :
    fourParamWellSource T w x t =
      if inWellBox (2 / 10) (3 / 10) (2 / 10) (3 / 10) x then
        100 * (w 0 * Real.sin (2 * Real.pi * t / T) +
          w 1 * Real.sin ((52 / 10) * Real.pi * t / T))
      else if inWellBox (8 / 10) (9 / 10) (8 / 10) (9 / 10) x then
        100 * (w 2 * Real.sin ((24 / 10) * Real.pi * t / T) +
          w 3 * Real.sin (4 * Real.pi * t / T))
      else 0 := by rfl

/-- Additivity of `fourParamWellSource` in `w`. -/
theorem fourParamWellSource_add (T : ℝ) (w₁ w₂ : Fin 4 → ℝ) (x : Fin 2 → ℝ) (t : ℝ) :
    fourParamWellSource T (w₁ + w₂) x t =
      fourParamWellSource T w₁ x t + fourParamWellSource T w₂ x t := by
  rw [fourParamWellSource_apply, fourParamWellSource_apply, fourParamWellSource_apply]
  split_ifs <;> simp [Pi.add_apply] <;> ring

/-- Homogeneous scaling of `fourParamWellSource` in `w`. -/
theorem fourParamWellSource_smul (T c : ℝ) (w : Fin 4 → ℝ) (x : Fin 2 → ℝ) (t : ℝ) :
    fourParamWellSource T (c • w) x t = c * fourParamWellSource T w x t := by
  rw [fourParamWellSource_apply, fourParamWellSource_apply]
  split_ifs <;> simp [Pi.smul_apply] <;> ring

/-- Continuity of `w ↦ Φ (fourParamWellSource T w · t)` for any linear spatial projection `Φ` into
a normed space `H`. -/
theorem continuous_linearProj_fourParamWellSource {H : Type*}
    [NormedAddCommGroup H] [NormedSpace ℝ H] (Φ : ((Fin 2 → ℝ) → ℝ) →ₗ[ℝ] H) (T t : ℝ) :
    Continuous fun w : Fin 4 → ℝ ↦ Φ (fun x ↦ fourParamWellSource T w x t) :=
  continuous_linearProj_of_add_smul Φ
    (fun w₁ w₂ y ↦ fourParamWellSource_add T w₁ w₂ y t)
    (fun c w y ↦ fourParamWellSource_smul T c w y t)

/-- Continuity of `w ↦ fourParamWellSource T w x t` for fixed `(x, t)`. -/
theorem continuous_fourParamWellSource_param (T : ℝ) (x : Fin 2 → ℝ) (t : ℝ) :
    Continuous fun w : Fin 4 → ℝ ↦ fourParamWellSource T w x t :=
  continuous_linearProj_fourParamWellSource (LinearMap.proj x) T t

/-- Ten-parameter hypercube `[1, 20]^10` in `Fin 10 → ℝ`. -/
def tenParamBox : Set (Fin 10 → ℝ) := Set.pi Set.univ fun _ ↦ Set.Icc (1 : ℝ) 20

theorem tenParamBox_def : tenParamBox = Set.pi Set.univ fun _ ↦ Set.Icc (1 : ℝ) 20 := by rfl

@[simp, grind =]
theorem mem_tenParamBox_iff (w : Fin 10 → ℝ) :
    w ∈ tenParamBox ↔ ∀ i : Fin 10, w i ∈ Set.Icc (1 : ℝ) 20 := Set.mem_univ_pi

/-- Compactness of `tenParamBox`. -/
theorem isCompact_tenParamBox : IsCompact tenParamBox := isCompact_univ_pi fun _ ↦ isCompact_Icc

/-- Nonemptiness of `tenParamBox`. -/
theorem nonempty_tenParamBox : tenParamBox.Nonempty :=
  ⟨fun _ ↦ 1, (mem_tenParamBox_iff _).mpr fun _ ↦ ⟨le_rfl, by norm_num⟩⟩

/-- Ten-parameter five-well trigonometric source `g_w(x, t)` supported on five disjoint squares in
`[0, 1]^2`. -/
noncomputable def tenParamWellSource (T : ℝ) (w : Fin 10 → ℝ) (x : Fin 2 → ℝ) (t : ℝ) : ℝ :=
  if inWellBox (2 / 10) (3 / 10) (2 / 10) (3 / 10) x then
    100 * (w 0 * Real.sin (Real.pi * t / T) + w 1 * Real.cos ((32 / 10) * Real.pi * t / T))
  else if inWellBox (8 / 10) (9 / 10) (8 / 10) (9 / 10) x then
    100 * (w 2 * Real.sin ((22 / 10) * Real.pi * t / T) +
      w 3 * Real.sin ((16 / 10) * Real.pi * t / T))
  else if inWellBox (2 / 10) (3 / 10) (8 / 10) (9 / 10) x then
    100 * (w 4 * Real.cos (3 * Real.pi * t / T) + w 5 * Real.cos ((46 / 10) * Real.pi * t / T))
  else if inWellBox (8 / 10) (9 / 10) (2 / 10) (3 / 10) x then
    100 * (w 6 * Real.cos ((14 / 10) * Real.pi * t / T) + w 7 * Real.sin (5 * Real.pi * t / T))
  else if inWellBox (5 / 10) (6 / 10) (5 / 10) (6 / 10) x then
    100 * (w 8 * Real.sin ((28 / 10) * Real.pi * t / T) + w 9 * Real.sin (4 * Real.pi * t / T))
  else 0

theorem tenParamWellSource_def (T : ℝ) :
    tenParamWellSource T = fun w x t ↦
      if inWellBox (2 / 10) (3 / 10) (2 / 10) (3 / 10) x then
        100 * (w 0 * Real.sin (Real.pi * t / T) + w 1 * Real.cos ((32 / 10) * Real.pi * t / T))
      else if inWellBox (8 / 10) (9 / 10) (8 / 10) (9 / 10) x then
        100 * (w 2 * Real.sin ((22 / 10) * Real.pi * t / T) +
          w 3 * Real.sin ((16 / 10) * Real.pi * t / T))
      else if inWellBox (2 / 10) (3 / 10) (8 / 10) (9 / 10) x then
        100 * (w 4 * Real.cos (3 * Real.pi * t / T) +
          w 5 * Real.cos ((46 / 10) * Real.pi * t / T))
      else if inWellBox (8 / 10) (9 / 10) (2 / 10) (3 / 10) x then
        100 * (w 6 * Real.cos ((14 / 10) * Real.pi * t / T) +
          w 7 * Real.sin (5 * Real.pi * t / T))
      else if inWellBox (5 / 10) (6 / 10) (5 / 10) (6 / 10) x then
        100 * (w 8 * Real.sin ((28 / 10) * Real.pi * t / T) +
          w 9 * Real.sin (4 * Real.pi * t / T))
      else 0 := by rfl

@[simp, grind =]
theorem tenParamWellSource_apply (T : ℝ) (w : Fin 10 → ℝ) (x : Fin 2 → ℝ) (t : ℝ) :
    tenParamWellSource T w x t =
      if inWellBox (2 / 10) (3 / 10) (2 / 10) (3 / 10) x then
        100 * (w 0 * Real.sin (Real.pi * t / T) + w 1 * Real.cos ((32 / 10) * Real.pi * t / T))
      else if inWellBox (8 / 10) (9 / 10) (8 / 10) (9 / 10) x then
        100 * (w 2 * Real.sin ((22 / 10) * Real.pi * t / T) +
          w 3 * Real.sin ((16 / 10) * Real.pi * t / T))
      else if inWellBox (2 / 10) (3 / 10) (8 / 10) (9 / 10) x then
        100 * (w 4 * Real.cos (3 * Real.pi * t / T) +
          w 5 * Real.cos ((46 / 10) * Real.pi * t / T))
      else if inWellBox (8 / 10) (9 / 10) (2 / 10) (3 / 10) x then
        100 * (w 6 * Real.cos ((14 / 10) * Real.pi * t / T) +
          w 7 * Real.sin (5 * Real.pi * t / T))
      else if inWellBox (5 / 10) (6 / 10) (5 / 10) (6 / 10) x then
        100 * (w 8 * Real.sin ((28 / 10) * Real.pi * t / T) +
          w 9 * Real.sin (4 * Real.pi * t / T))
      else 0 := by rfl

/-- Additivity of `tenParamWellSource` in `w`. -/
theorem tenParamWellSource_add (T : ℝ) (w₁ w₂ : Fin 10 → ℝ) (x : Fin 2 → ℝ) (t : ℝ) :
    tenParamWellSource T (w₁ + w₂) x t =
      tenParamWellSource T w₁ x t + tenParamWellSource T w₂ x t := by
  rw [tenParamWellSource_apply, tenParamWellSource_apply, tenParamWellSource_apply]
  split_ifs <;> simp [Pi.add_apply] <;> ring

/-- Homogeneous scaling of `tenParamWellSource` in `w`. -/
theorem tenParamWellSource_smul (T c : ℝ) (w : Fin 10 → ℝ) (x : Fin 2 → ℝ) (t : ℝ) :
    tenParamWellSource T (c • w) x t = c * tenParamWellSource T w x t := by
  rw [tenParamWellSource_apply, tenParamWellSource_apply]
  split_ifs <;> simp [Pi.smul_apply] <;> ring

/-- Continuity of `w ↦ Φ (tenParamWellSource T w · t)` for any linear spatial projection `Φ` into
a normed space `H`. -/
theorem continuous_linearProj_tenParamWellSource {H : Type*}
    [NormedAddCommGroup H] [NormedSpace ℝ H] (Φ : ((Fin 2 → ℝ) → ℝ) →ₗ[ℝ] H) (T t : ℝ) :
    Continuous fun w : Fin 10 → ℝ ↦ Φ (fun x ↦ tenParamWellSource T w x t) :=
  continuous_linearProj_of_add_smul Φ
    (fun w₁ w₂ y ↦ tenParamWellSource_add T w₁ w₂ y t)
    (fun c w y ↦ tenParamWellSource_smul T c w y t)

/-- Continuity of `w ↦ tenParamWellSource T w x t` for fixed `(x, t)`. -/
theorem continuous_tenParamWellSource_param (T : ℝ) (x : Fin 2 → ℝ) (t : ℝ) :
    Continuous fun w : Fin 10 → ℝ ↦ tenParamWellSource T w x t :=
  continuous_linearProj_tenParamWellSource (LinearMap.proj x) T t

end ParametricSources

/-! ### 3. Errata Counterexamples (`paper17.tex` Eq. `\label{s_CS}` and Appendix A) -/

section ErrataCounterexamples

private noncomputable abbrev e2₀ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 (1 : ℝ)
private noncomputable abbrev e2₁ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 1 (1 : ℝ)
private noncomputable abbrev skewVec₂ : EuclideanSpace ℝ (Fin 2) := (1 / 10 : ℝ) • e2₀ + e2₁

/-- Orthogonal coordinate-axis subspaces `V₁ = ℝ ∙ e₀` and `V₂ = ℝ ∙ e₁` in
`EuclideanSpace ℝ (Fin 2)` with coercive symmetric operator `f = id` satisfy `V₁ ⊔ V₂ = ⊤`,
`V₁ ⊓ V₂ = ⊥`, `Nontrivial V₁`, `Nontrivial V₂`, and `IsStrictlyPositiveOn (V₁ ⊔ V₂) f`, yet have
vanishing strengthened Cauchy–Schwarz constant `V₁.strengthenedCauchySchwarzConst V₂ = 0`. -/
theorem errata_scs_zero_on_orthogonal_split :
    let e₀ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 (1 : ℝ)
    let e₁ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 1 (1 : ℝ)
    let V₁ : Submodule ℝ (EuclideanSpace ℝ (Fin 2)) := Submodule.span ℝ {e₀}
    let V₂ : Submodule ℝ (EuclideanSpace ℝ (Fin 2)) := Submodule.span ℝ {e₁}
    let f : EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] EuclideanSpace ℝ (Fin 2) := LinearMap.id
    V₁ ⊔ V₂ = ⊤ ∧ V₁ ⊓ V₂ = ⊥ ∧ Nontrivial V₁ ∧ Nontrivial V₂ ∧
      IsStrictlyPositiveOn (V₁ ⊔ V₂) f ∧ V₁.strengthenedCauchySchwarzConst V₂ = 0 ∧
      ¬ 0 < V₁.strengthenedCauchySchwarzConst V₂ := by
  intro e₀ e₁ V₁ V₂ f
  obtain ⟨hU_ne, hV_ne, hdisj, hscs⟩ :=
    Submodule.strengthenedCauchySchwarzConst_finTwo_axes_eq_zero
  have hsup : V₁ ⊔ V₂ = ⊤ := eq_top_iff.mpr fun x _ ↦ by
    have hx : x = x 0 • e₀ + x 1 • e₁ := by
      ext i; fin_cases i <;> simp [e₀, e₁, EuclideanSpace.single]
    rw [hx]
    exact Submodule.add_mem_sup
      (V₁.smul_mem (x 0) (Submodule.subset_span (Set.mem_singleton e₀)))
      (V₂.smul_mem (x 1) (Submodule.subset_span (Set.mem_singleton e₁)))
  exact ⟨hsup, hdisj, Submodule.nontrivial_iff_ne_bot.mpr hU_ne,
    Submodule.nontrivial_iff_ne_bot.mpr hV_ne,
    (isStrictlyPositiveOn_iff _ _).mpr fun _ _ hv ↦ real_inner_self_pos.mpr hv,
    hscs, by rw [hscs]; exact lt_irrefl 0⟩

private lemma inner_e2₀_self : ⟪e2₀, e2₀⟫_ℝ = 1 := by simp [e2₀]
private lemma inner_e2₁_self : ⟪e2₁, e2₁⟫_ℝ = 1 := by simp [e2₁]

private lemma inner_e2₀_e2₁ : ⟪e2₀, e2₁⟫_ℝ = 0 := by
  simp [e2₀, e2₁, EuclideanSpace.inner_single_left]

private lemma inner_e2₁_e2₀ : ⟪e2₁, e2₀⟫_ℝ = 0 := by
  simp [e2₀, e2₁, EuclideanSpace.inner_single_left]

private lemma norm_e2₀ : ‖e2₀‖ = 1 := by
  rw [← Real.sqrt_sq (norm_nonneg _), ← real_inner_self_eq_norm_sq, inner_e2₀_self, Real.sqrt_one]

private lemma norm_skewVec₂ : ‖skewVec₂‖ = Real.sqrt 101 / 10 := by
  have hsq : ‖skewVec₂‖ ^ 2 = (Real.sqrt 101 / 10) ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, div_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 101)]
    simp only [inner_add_left, inner_add_right, real_inner_smul_left, real_inner_smul_right,
      inner_e2₀_self, inner_e2₀_e2₁, inner_e2₁_e2₀, inner_e2₁_self]
    norm_num
  have hpos : 0 ≤ Real.sqrt 101 / 10 := by positivity
  nlinarith [norm_nonneg skewVec₂]

private lemma explicitEnergySup_id_eq_one {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] {V₂ : Submodule ℝ H} (hnt : Nontrivial V₂) :
    explicitEnergySup (LinearMap.id : H →ₗ[ℝ] H) V₂ = 1 := by
  rw [explicitEnergySup_def]
  obtain ⟨⟨v₀, hv₀⟩, hv₀_ne⟩ := exists_ne (0 : V₂)
  have hv₀_val_ne : v₀ ≠ 0 := fun h ↦ hv₀_ne (Subtype.ext h)
  have hset : {r : ℝ | ∃ v₂ ∈ V₂, v₂ ≠ 0 ∧
      energySeminorm (LinearMap.id : H →ₗ[ℝ] H) v₂ ^ 2 / ‖v₂‖ ^ 2 = r} = {1} := by
    ext r; simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff]
    refine ⟨fun ⟨v₂, _, hv₂_ne, hr⟩ ↦ ?_, fun hr ↦ ⟨v₀, hv₀, hv₀_val_ne, ?_⟩⟩
    · rw [← hr, sq_energySeminorm real_inner_self_nonneg]
      exact (real_inner_self_eq_norm_sq v₂).symm ▸
        div_self (pow_ne_zero 2 (norm_ne_zero_iff.mpr hv₂_ne))
    · rw [hr, sq_energySeminorm real_inner_self_nonneg]
      exact (real_inner_self_eq_norm_sq v₀).symm ▸
        div_self (pow_ne_zero 2 (norm_ne_zero_iff.mpr hv₀_val_ne))
  rw [hset, csSup_singleton]

private lemma peTrajectory_skew_smul_step2
    (hdisj : (Submodule.span ℝ {e2₀}) ⊓ (Submodule.span ℝ {skewVec₂}) = ⊥)
    (hf : ∀ v ∈ (Submodule.span ℝ {e2₀}) ⊔ (Submodule.span ℝ {skewVec₂}),
      0 ≤ ⟪(LinearMap.id : EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] _) v, v⟫_ℝ) (c₀ : ℝ) :
    let hΔt : (0 : ℝ) < 1 / 2 := by norm_num
    peTrajectory hdisj LinearMap.id hf hΔt 0 0 (fun _ ↦ c₀ • e2₀) 2 =
      ((5 / 9 * c₀ : ℝ) • e2₀, (-10 / 909 * c₀ : ℝ) • skewVec₂) := by
  intro hΔt
  let V₁ : Submodule ℝ (EuclideanSpace ℝ (Fin 2)) := Submodule.span ℝ {e2₀}
  let V₂ : Submodule ℝ (EuclideanSpace ℝ (Fin 2)) := Submodule.span ℝ {skewVec₂}
  have : FiniteDimensional ℝ ↥(V₁ ⊔ V₂) := Submodule.finiteDimensional_sup V₁ V₂
  have hv₁ : e2₀ ∈ V₁ := Submodule.subset_span (Set.mem_singleton e2₀)
  have hv₂ : skewVec₂ ∈ V₂ := Submodule.subset_span (Set.mem_singleton skewVec₂)
  have hone := peTrajectory_one_spec hdisj LinearMap.id hf hΔt 0 0 (fun _ ↦ c₀ • e2₀)
  have hbe : IsBackwardEulerStep (V₁ ⊔ V₂) (LinearMap.id : EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] _)
      (1 / 2) (0 + 0) (c₀ • e2₀) ((c₀ / 3 : ℝ) • e2₀) := by
    refine (isBackwardEulerStep_iff _ _ _ _ _ _).mpr
      ⟨Submodule.mem_sup_left (V₁.smul_mem _ hv₁), fun v _ ↦ ?_⟩
    simp only [add_zero, sub_zero, LinearMap.id_coe, id_eq, real_inner_smul_left]; ring
  have hsum : (peTrajectory hdisj LinearMap.id hf hΔt 0 0 (fun _ ↦ c₀ • e2₀) 1).1 +
      (peTrajectory hdisj LinearMap.id hf hΔt 0 0 (fun _ ↦ c₀ • e2₀) 1).2 =
      (c₀ / 3 : ℝ) • e2₀ + 0 := by
    rw [add_zero]
    have h1 := eq_backwardEulerStep_of_isBackwardEulerStep (V₁ ⊔ V₂) LinearMap.id hf hΔt hone.2.2
    have h2 := eq_backwardEulerStep_of_isBackwardEulerStep (V₁ ⊔ V₂) LinearMap.id hf hΔt hbe
    exact h1.trans h2.symm
  let u_sub : ↥(V₁ ⊔ V₂) :=
    ⟨(c₀ / 3 : ℝ) • e2₀ + 0, Submodule.add_mem_sup (V₁.smul_mem _ hv₁) V₂.zero_mem⟩
  have hp := eq_splitProj_of_add_eq hdisj hone.1 hone.2.1 (u := u_sub) hsum
  have hc₀ := eq_splitProj_of_add_eq hdisj (V₁.smul_mem _ hv₁) V₂.zero_mem (u := u_sub) rfl
  have hp1 : peTrajectory hdisj LinearMap.id hf hΔt 0 0 (fun _ ↦ c₀ • e2₀) 1 =
      ((c₀ / 3 : ℝ) • e2₀, 0) := Prod.ext (hp.1.trans hc₀.1.symm) (hp.2.trans hc₀.2.symm)
  have htwo := peTrajectory_succ_succ_spec hdisj LinearMap.id hf hΔt 0 0 (fun _ ↦ c₀ • e2₀) 0
  rw [isPartiallyExplicitStep_iff, peTrajectory_zero, hp1] at htwo
  obtain ⟨hm₁, hm₂, heq₁, heq₂⟩ := htwo
  obtain ⟨a, ha⟩ := Submodule.mem_span_singleton.mp hm₁
  obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp hm₂
  have ha_val : a = 5 / 9 * c₀ := by
    have h := heq₁ e2₀ hv₁; rw [← ha] at h
    simp only [sub_zero, smul_zero, add_zero, LinearMap.id_coe, id_eq, inner_sub_left,
      real_inner_smul_left, inner_e2₀_self] at h
    norm_num at h; linarith
  have hc_val : c = -10 / 909 * c₀ := by
    have h := heq₂ skewVec₂ hv₂; rw [← ha, ha_val, ← hc] at h
    simp only [sub_zero, add_zero, LinearMap.id_coe, id_eq, inner_add_left, inner_add_right,
      real_inner_smul_left, real_inner_smul_right, inner_e2₀_self, inner_e2₀_e2₁, inner_e2₁_e2₀,
      inner_e2₁_self] at h
    norm_num at h; linarith
  exact Prod.ext (ha.symm.trans (by rw [ha_val])) (hc.symm.trans (by rw [hc_val]))

/-- Non-orthogonal splitting `V₁ = ℝ ∙ (1, 0)` and `V₂ = ℝ ∙ (1/10, 1)` in
`EuclideanSpace ℝ (Fin 2)` with `f = id` and `Δt = 1 / 2` satisfies `V₁ ⊔ V₂ = ⊤`, `V₁ ⊓ V₂ = ⊥`,
`IsStrictlyPositiveOn (V₁ ⊔ V₂) f`, `0 < γ < 1`, and `Δt ≤ (1 - γ) * (explicitEnergySup f V₂)⁻¹`,
yet at step `n = 1` (`n + 1 = 2`) the trajectory difference `r₂` between constant source
`g₁ = (1, 0)` and zero source `g₂ = 0` strictly exceeds
`(γ * Δt / (1 - γ)) * ‖g₁ 1 - g₂ 1‖² + (2 * γ² * Δt / (1 - γ)) * ‖g₁ 1 - g₂ 1‖²`. -/
theorem errata_appendix_spurious_gamma_factor :
    let v₁ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 (1 : ℝ)
    let v₂ : EuclideanSpace ℝ (Fin 2) :=
      (1 / 10 : ℝ) • EuclideanSpace.single 0 (1 : ℝ) + EuclideanSpace.single 1 (1 : ℝ)
    let V₁ : Submodule ℝ (EuclideanSpace ℝ (Fin 2)) := Submodule.span ℝ {v₁}
    let V₂ : Submodule ℝ (EuclideanSpace ℝ (Fin 2)) := Submodule.span ℝ {v₂}
    let f : EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] EuclideanSpace ℝ (Fin 2) := LinearMap.id
    let Δt : ℝ := 1 / 2
    let γ : ℝ := V₁.strengthenedCauchySchwarzConst V₂
    ∃ (hdisj : V₁ ⊓ V₂ = ⊥) (hf : ∀ v ∈ V₁ ⊔ V₂, 0 ≤ ⟪f v, v⟫_ℝ) (hΔt : 0 < Δt),
      V₁ ⊔ V₂ = ⊤ ∧ IsStrictlyPositiveOn (V₁ ⊔ V₂) f ∧ 0 < γ ∧ γ < 1 ∧
        Δt ≤ (1 - γ) * (explicitEnergySup f V₂)⁻¹ ∧
        (let p₁ := peTrajectory hdisj f hf hΔt 0 0 (fun _ ↦ v₁) 2
         let p₂ := peTrajectory hdisj f hf hΔt 0 0 (fun _ ↦ 0) 2
         let r₂ := (p₁.1 + p₁.2) - (p₂.1 + p₂.2)
         (γ * Δt / (1 - γ)) * ‖v₁ - (0 : EuclideanSpace ℝ (Fin 2))‖ ^ 2 +
             (2 * γ ^ 2 * Δt / (1 - γ)) * ‖v₁ - (0 : EuclideanSpace ℝ (Fin 2))‖ ^ 2 <
           energySeminorm f r₂ ^ 2) := by
  intro v₁ v₂ V₁ V₂ f Δt γ
  have hv₂_ne : v₂ ≠ 0 := fun h0 ↦ by
    have h := congr($h0 1); simp [v₂, EuclideanSpace.single] at h
  have hsup : V₁ ⊔ V₂ = ⊤ := eq_top_iff.mpr fun x _ ↦ by
    have hx : x = (x 0 - (1 / 10 : ℝ) * x 1) • v₁ + x 1 • v₂ := by
      ext i; fin_cases i <;> simp [v₁, v₂, EuclideanSpace.single]; ring
    rw [hx]
    exact Submodule.add_mem_sup
      (V₁.smul_mem _ (Submodule.subset_span (Set.mem_singleton v₁)))
      (V₂.smul_mem _ (Submodule.subset_span (Set.mem_singleton v₂)))
  have hdisj : V₁ ⊓ V₂ = ⊥ := eq_bot_iff.mpr fun x ⟨hx₁, hx₂⟩ ↦ by
    obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.mp hx₁
    obtain ⟨b, hb⟩ := Submodule.mem_span_singleton.mp hx₂
    have hb0 : b = 0 := by
      have hcoord := congr($hb 1); simpa [v₁, v₂, EuclideanSpace.single] using hcoord
    rw [hb0, zero_smul] at hb; rw [← hb, Submodule.mem_bot]
  have hnt₂ : Nontrivial V₂ :=
    ⟨⟨0, V₂.zero_mem⟩, ⟨v₂, Submodule.subset_span (Set.mem_singleton v₂)⟩,
      fun h ↦ hv₂_ne (congrArg Subtype.val h).symm⟩
  have hsqrt_pos : 0 < Real.sqrt 101 := Real.sqrt_pos.mpr (by norm_num)
  have hinner_v : ⟪v₁, v₂⟫_ℝ = 1 / 10 := by
    simp only [v₁, v₂, inner_add_right, real_inner_smul_right, inner_e2₀_self, inner_e2₀_e2₁]
    norm_num
  have hscs : γ = 1 / Real.sqrt 101 := by
    refine le_antisymm ?_ ?_
    · refine (Submodule.strengthenedCauchySchwarzConst_le_iff V₁ V₂ (by positivity)).mpr ?_
      intro u hu w hw
      obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.mp hu
      obtain ⟨b, rfl⟩ := Submodule.mem_span_singleton.mp hw
      rw [real_inner_smul_left, real_inner_smul_right, hinner_v, norm_smul, norm_smul,
        norm_e2₀, norm_skewVec₂, mul_one, Real.norm_eq_abs, Real.norm_eq_abs]
      have hcalc : |a * (b * (1 / 10))| =
          1 / Real.sqrt 101 * |a| * (|b| * (Real.sqrt 101 / 10)) := by
        rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 10)]
        field_simp [hsqrt_pos.ne']
      exact hcalc.le
    · have hlow := Submodule.abs_inner_le_strengthenedCauchySchwarzConst_mul V₁ V₂
        (Submodule.subset_span (Set.mem_singleton v₁))
        (Submodule.subset_span (Set.mem_singleton v₂))
      rw [hinner_v, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 10), norm_e2₀, norm_skewVec₂,
        mul_one] at hlow
      exact (div_le_iff₀ hsqrt_pos).mpr (by linarith)
  have hgt10 : (10 : ℝ) < Real.sqrt 101 := by
    rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 10)]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  have hγ_pos : 0 < γ := by rw [hscs]; positivity
  have hγ_lt : γ < 1 / 10 := by rw [hscs, div_lt_div_iff₀ hsqrt_pos (by norm_num)]; linarith
  have hf : ∀ v ∈ V₁ ⊔ V₂, 0 ≤ ⟪f v, v⟫_ℝ := fun _ _ ↦ real_inner_self_nonneg
  have hΔt : (0 : ℝ) < Δt := by norm_num
  refine ⟨hdisj, hf, hΔt, hsup,
    (isStrictlyPositiveOn_iff _ _).mpr fun _ _ hv ↦ real_inner_self_pos.mpr hv,
    hγ_pos, by linarith, ?_, ?_⟩
  · rw [explicitEnergySup_id_eq_one hnt₂, inv_one, mul_one]
    change (1 / 2 : ℝ) ≤ 1 - γ; linarith
  · intro p₁ p₂ r₂
    have hp₁ : p₁ = ((5 / 9 : ℝ) • v₁, (-10 / 909 : ℝ) • v₂) := by
      have h := peTrajectory_skew_smul_step2 hdisj hf 1
      rw [one_smul, mul_one, mul_one] at h; exact h
    have hp₂ : p₂ = (0, 0) := by
      have h := peTrajectory_skew_smul_step2 hdisj hf 0
      rw [zero_smul, mul_zero, mul_zero, zero_smul, zero_smul] at h; exact h
    have hr₂_sq : 1 / 4 < energySeminorm f r₂ ^ 2 := by
      rw [sq_energySeminorm real_inner_self_nonneg]
      have hr₂_eq : r₂ = (5 / 9 : ℝ) • e2₀ + (-10 / 909 : ℝ) • skewVec₂ := by
        change (p₁.1 + p₁.2) - (p₂.1 + p₂.2) = _; rw [hp₁, hp₂, add_zero, sub_zero]
      change 1 / 4 < ⟪r₂, r₂⟫_ℝ
      simp only [hr₂_eq, inner_add_left, inner_add_right, real_inner_smul_left,
        real_inner_smul_right, inner_e2₀_self, inner_e2₀_e2₁, inner_e2₁_e2₀, inner_e2₁_self]
      norm_num
    rw [sub_zero, norm_e2₀, one_pow, mul_one, mul_one]
    have hterm1 : γ * Δt / (1 - γ) < 1 / 18 := by
      rw [div_lt_iff₀ (by linarith)]; change γ * (1 / 2) < 1 / 18 * (1 - γ); linarith
    have hγ_sq : γ ^ 2 < 1 / 100 := by nlinarith
    have hterm2 : 2 * γ ^ 2 * Δt / (1 - γ) < 1 / 90 := by
      rw [div_lt_iff₀ (by linarith)]; change 2 * γ ^ 2 * (1 / 2) < 1 / 90 * (1 - γ); linarith
    linarith

/-- Continuous tent-spike temporal source `t ↦ max 0 (1 - (m + 1) * |t - 1|)` peaked at `t = 1`.
-/
noncomputable def tentSpikeSource (m : ℕ) (t : ℝ) : ℝ :=
  max 0 (1 - ((m : ℝ) + 1) * |t - 1|)

theorem tentSpikeSource_def (m : ℕ) :
    tentSpikeSource m = fun t ↦ max 0 (1 - ((m : ℝ) + 1) * |t - 1|) := by rfl

@[simp, grind =]
theorem tentSpikeSource_apply (m : ℕ) (t : ℝ) :
    tentSpikeSource m t = max 0 (1 - ((m : ℝ) + 1) * |t - 1|) := by rfl

theorem tentSpikeSource_at_one (m : ℕ) : tentSpikeSource m 1 = 1 := by
  simp [tentSpikeSource_apply]

/-- Continuity of `tentSpikeSource m` on `ℝ` for every `m : ℕ`. -/
theorem continuous_tentSpikeSource (m : ℕ) : Continuous (tentSpikeSource m) := by
  rw [tentSpikeSource_def]
  exact continuous_const.max
    (continuous_const.sub (continuous_const.mul (continuous_id.sub continuous_const).abs))

private lemma tentSpikeSource_sq_eq_zero {m : ℕ} {t : ℝ}
    (h : 1 / ((m : ℝ) + 1) ≤ |t - 1|) : tentSpikeSource m t ^ 2 = 0 := by
  have hM : (0 : ℝ) < (m : ℝ) + 1 := by positivity
  have hmul : 1 ≤ ((m : ℝ) + 1) * |t - 1| := by
    have := mul_le_mul_of_nonneg_left h hM.le; rwa [mul_one_div_cancel hM.ne'] at this
  have h0 : tentSpikeSource m t = 0 := by
    rw [tentSpikeSource_apply]; exact max_eq_left (by linarith)
  rw [h0, sq, mul_zero]

/-- Upper bound `∫_0^2 (tentSpikeSource m t)² dt ≤ 2 / (m + 1)` on `[0, 2]`. -/
theorem integral_tentSpikeSource_sq_le (m : ℕ) :
    ∫ t in (0 : ℝ)..2, tentSpikeSource m t ^ 2 ≤ 2 / ((m : ℝ) + 1) := by
  have hM_pos : (0 : ℝ) < (m : ℝ) + 1 := by positivity
  let r : ℝ := 1 / ((m : ℝ) + 1)
  have hr_pos : 0 < r := div_pos one_pos hM_pos
  have hr_le : r ≤ 1 := div_le_one_of_le₀ (by linarith [Nat.cast_nonneg (α := ℝ) m]) hM_pos.le
  have hint : ∀ a b : ℝ,
      IntervalIntegrable (fun t : ℝ ↦ tentSpikeSource m t ^ 2) MeasureTheory.volume a b :=
    fun a b ↦ ((continuous_tentSpikeSource m).pow 2).intervalIntegrable a b
  have hsplit1 := (intervalIntegral.integral_add_adjacent_intervals
    (hint 0 (1 - r)) (hint (1 - r) 2)).symm
  have hsplit2 := (intervalIntegral.integral_add_adjacent_intervals
    (hint (1 - r) (1 + r)) (hint (1 + r) 2)).symm
  have hzero_left : ∫ t in (0 : ℝ)..(1 - r), tentSpikeSource m t ^ 2 = 0 := by
    rw [intervalIntegral.integral_congr (g := fun _ ↦ 0) fun t ht ↦ ?_,
      intervalIntegral.integral_zero]
    rw [Set.uIcc_of_le (by linarith)] at ht
    exact tentSpikeSource_sq_eq_zero (by rw [abs_of_nonpos (by linarith [ht.2])]; linarith [ht.2])
  have hzero_right : ∫ t in (1 + r)..2, tentSpikeSource m t ^ 2 = 0 := by
    rw [intervalIntegral.integral_congr (g := fun _ ↦ 0) fun t ht ↦ ?_,
      intervalIntegral.integral_zero]
    rw [Set.uIcc_of_le (by linarith)] at ht
    exact tentSpikeSource_sq_eq_zero (by rw [abs_of_nonneg (by linarith [ht.1])]; linarith [ht.1])
  have hmid : ∫ t in (1 - r)..(1 + r), tentSpikeSource m t ^ 2 ≤ 2 * r := by
    have hle1 : ∀ t ∈ Set.Icc (1 - r) (1 + r), tentSpikeSource m t ^ 2 ≤ 1 := fun t _ ↦ by
      have hnn : 0 ≤ tentSpikeSource m t := le_max_left _ _
      have hub : tentSpikeSource m t ≤ 1 := by
        rw [tentSpikeSource_apply]
        exact max_le zero_le_one (by linarith [mul_nonneg hM_pos.le (abs_nonneg (t - 1))])
      nlinarith
    calc
      ∫ t in (1 - r)..(1 + r), tentSpikeSource m t ^ 2 ≤ ∫ _ in (1 - r)..(1 + r), (1 : ℝ) :=
        intervalIntegral.integral_mono_on (by linarith) (hint (1 - r) (1 + r))
          intervalIntegrable_const hle1
      _ = 2 * r := by rw [intervalIntegral.integral_const, smul_eq_mul, mul_one]; ring
  rw [hsplit1, hsplit2, hzero_left, hzero_right, zero_add, add_zero]
  simpa [r, div_eq_mul_inv, mul_comm] using hmid

/-- The `L²([0, 2])` squared integral `∫_0^2 (tentSpikeSource m t)² dt` converges to `0`. -/
theorem tendsto_integral_tentSpikeSource_sq :
    Filter.Tendsto (fun m : ℕ ↦ ∫ t in (0 : ℝ)..2, tentSpikeSource m t ^ 2)
      Filter.atTop (nhds 0) := by
  have hnonneg : ∀ m : ℕ, 0 ≤ ∫ t in (0 : ℝ)..2, tentSpikeSource m t ^ 2 := fun _ ↦
    intervalIntegral.integral_nonneg (by norm_num) fun _ _ ↦ sq_nonneg _
  have htop : Filter.Tendsto (fun m : ℕ ↦ ((m : ℝ) + 1)) Filter.atTop Filter.atTop :=
    Filter.tendsto_atTop_add_const_right Filter.atTop 1 tendsto_natCast_atTop_atTop
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
    (tendsto_const_nhds.div_atTop htop) hnonneg integral_tentSpikeSource_sq_le

/-- Discontinuity of the Backward Euler step solution at `t¹ = 1` with respect to the temporal
`L²([0, 2])` topology on continuous sources: each `tentSpikeSource m` is continuous and satisfies
`∫_0^2 (tentSpikeSource m t)² dt → 0`, yet on `V_H = ⊤ ≤ ℝ` with `f = id`, `Δt = 1`, and
`u_init = 0`, the Backward Euler solution for `tentSpikeSource m` equals `1 / 2` for every `m`
while the Backward Euler solution for the zero source equals `0`. -/
theorem errata_spacetime_l2_discontinuity :
    let hf : ∀ v ∈ (⊤ : Submodule ℝ ℝ), 0 ≤ ⟪LinearMap.id v, v⟫_ℝ :=
      fun _ _ ↦ real_inner_self_nonneg
    let hΔt : (0 : ℝ) < 1 := one_pos
    (∀ m : ℕ, Continuous (tentSpikeSource m)) ∧
      Filter.Tendsto (fun m : ℕ ↦ ∫ t in (0 : ℝ)..2, tentSpikeSource m t ^ 2)
        Filter.atTop (nhds 0) ∧
      backwardEulerStep (⊤ : Submodule ℝ ℝ) LinearMap.id hf hΔt 0 0 = 0 ∧
      (∀ m : ℕ,
        backwardEulerStep (⊤ : Submodule ℝ ℝ) LinearMap.id hf hΔt 0 (tentSpikeSource m 1) =
          1 / 2) ∧
      ¬ Filter.Tendsto
          (fun m : ℕ ↦
            backwardEulerStep (⊤ : Submodule ℝ ℝ) LinearMap.id hf hΔt 0 (tentSpikeSource m 1))
          Filter.atTop
          (nhds (backwardEulerStep (⊤ : Submodule ℝ ℝ) LinearMap.id hf hΔt 0 0)) := by
  intro hf hΔt
  have hbe_zero : backwardEulerStep (⊤ : Submodule ℝ ℝ) LinearMap.id hf hΔt 0 0 = 0 := by
    symm
    refine eq_backwardEulerStep_of_isBackwardEulerStep (⊤ : Submodule ℝ ℝ) LinearMap.id hf hΔt ?_
    exact (isBackwardEulerStep_iff _ _ _ _ _ _).mpr ⟨Submodule.mem_top, fun _ _ ↦ by simp⟩
  have hbe_spike : ∀ m : ℕ,
      backwardEulerStep (⊤ : Submodule ℝ ℝ) LinearMap.id hf hΔt 0 (tentSpikeSource m 1) =
        1 / 2 := fun m ↦ by
    rw [tentSpikeSource_at_one]
    symm
    refine eq_backwardEulerStep_of_isBackwardEulerStep (⊤ : Submodule ℝ ℝ) LinearMap.id hf hΔt ?_
    refine (isBackwardEulerStep_iff _ _ _ _ _ _).mpr ⟨Submodule.mem_top, fun v _ ↦ ?_⟩
    simp only [sub_zero, inv_one, one_smul, LinearMap.id_coe, id_eq, RCLike.inner_apply,
      conj_trivial]
    ring
  refine ⟨continuous_tentSpikeSource, tendsto_integral_tentSpikeSource_sq, hbe_zero, hbe_spike,
    fun htend ↦ ?_⟩
  rw [hbe_zero] at htend
  have hfn : (fun m : ℕ ↦
      backwardEulerStep (⊤ : Submodule ℝ ℝ) LinearMap.id hf hΔt 0 (tentSpikeSource m 1)) =
      fun _ : ℕ ↦ (1 / 2 : ℝ) := funext hbe_spike
  rw [hfn] at htend
  have heq : (1 / 2 : ℝ) = 0 := tendsto_nhds_unique tendsto_const_nhds htend
  norm_num at heq

end ErrataCounterexamples

end Papers.arxiv_2208_06790

end
