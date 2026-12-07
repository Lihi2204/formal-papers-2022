module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Khalfa Douak, Pascal Maroni, "On a new
   class of 2-orthogonal polynomials, II_The integral representations", arXiv:2212.11949,
   https://arxiv.org/abs/2212.11949. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import PaperLib.Analysis.SpecialFunctions.Airy
public import PaperLib.Analysis.SpecialFunctions.GaussAiry
public import PaperLib.Analysis.SpecialFunctions.ModifiedBessel.SecondKind
public import Papers.arxiv_2212_11949.IntegralReduction
public import Papers.arxiv_2212_11949.StarlikeSystem3Reduction

import PaperLib.Analysis.SpecialFunctions.AiryAsymptotics
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.RingTheory.RootsOfUnity.Complex

/-!
# Case I Integral Representations: Gauss–Airy, Starlike Airy, and Bateman Cubic Decomposition

Formalizes Case I integral representations under standard Lean axioms: shifted Gauss–Airy weights
(`airyI1W0`, `airyI1W1`), the Airy heat equation (`heatAiry_pde`), the Macdonald `K_{1/3}`
identity (`airyI1W0_eq_besselK`), three-variable Hermite moments (`threeVarHermite0`,
`integral_pow_mul_gaussAiry`), three-ray starlike Airy weights (`airyI2W0`, `airyI2W1`), and
rescaled starlike Airy weights with the Bateman cubic decomposition (`airyI3W0`, `airyI3W1`,
`monicBatemanPoly`, `polySeq_airyI3_three_mul*`). -/

public section
noncomputable section
namespace Papers.arxiv_2212_11949
open Filter MeasureTheory Polynomial Set
open scoped Nat Topology

/-! ### 1. Shared Analytic and Combinatorial Helpers -/
private lemma differentiable_deriv_airyAi : Differentiable ℝ (deriv Real.airyAi) := by
  simpa only [iteratedDeriv_one] using
    Real.contDiff_airyAi.differentiable_iteratedDeriv 1 (by simp)
private lemma hasDerivAt_airyAi_comp {g : ℝ → ℝ} {g' x : ℝ} (hg : HasDerivAt g g' x) :
    HasDerivAt (fun t : ℝ ↦ Real.airyAi (g t)) (deriv Real.airyAi (g x) * g') x :=
  ((Real.differentiable_airyAi (g x)).hasDerivAt.comp x hg).congr_of_eventuallyEq
    (Eventually.of_forall fun _ ↦ rfl)
private lemma hasDerivAt_deriv_airyAi_comp {g : ℝ → ℝ} {g' x : ℝ} (hg : HasDerivAt g g' x) :
    HasDerivAt (fun t : ℝ ↦ deriv Real.airyAi (g t)) (g x * Real.airyAi (g x) * g') x := by
  have h := ((differentiable_deriv_airyAi (g x)).hasDerivAt.comp x hg).congr_of_eventuallyEq
    (Eventually.of_forall fun _ ↦ rfl); rwa [Real.deriv_deriv_airyAi] at h
private lemma integral_complex_ofReal {s : Set ℝ} {f : ℝ → ℝ} :
    ∫ t in s, (f t : ℂ) = ((∫ t in s, f t : ℝ) : ℂ) := integral_ofReal
private lemma shift_pow_mul_properties {h : ℝ → ℝ} (c : ℝ)
    (hint : ∀ k : ℕ, Integrable (fun t : ℝ ↦ t ^ k * h t))
    (htop : ∀ k : ℕ, Tendsto (fun t : ℝ ↦ t ^ k * h t) atTop (𝓝 0))
    (hbot : ∀ k : ℕ, Tendsto (fun t : ℝ ↦ t ^ k * h t) atBot (𝓝 0)) (n : ℕ) :
    Integrable (fun x : ℝ ↦ x ^ n * h (x + c)) ∧
      Tendsto (fun x : ℝ ↦ x ^ n * h (x + c)) atTop (𝓝 0) ∧
      Tendsto (fun x : ℝ ↦ x ^ n * h (x + c)) atBot (𝓝 0) := by
  have hF_eq : ∀ t : ℝ, (t - c) ^ n * h t = ∑ k ∈ Finset.range (n + 1),
      ((n.choose k : ℝ) * (-c) ^ (n - k)) * (t ^ k * h t) := fun t ↦ by
    rw [sub_eq_add_neg, add_pow, Finset.sum_mul]; exact Finset.sum_congr rfl fun k _ ↦ by ring
  have hlim : ∀ {l : Filter ℝ}, (∀ k : ℕ, Tendsto (fun t : ℝ ↦ t ^ k * h t) l (𝓝 0)) →
      Tendsto (fun t : ℝ ↦ (t - c) ^ n * h t) l (𝓝 0) := fun hl ↦ by
    simp_rw [hF_eq]; simpa using tendsto_finsetSum (Finset.range (n + 1)) fun k _ ↦
      (hl k).const_mul ((n.choose k : ℝ) * (-c) ^ (n - k))
  have hintF : Integrable (fun t : ℝ ↦ (t - c) ^ n * h t) := by
    simp_rw [hF_eq]; exact integrable_finsetSum _ fun k _ ↦ (hint k).const_mul _
  exact ⟨by simpa [add_sub_cancel_right] using hintF.comp_add_right c,
    by simpa [Function.comp_def, add_sub_cancel_right] using
      (hlim htop).comp (tendsto_atTop_add_const_right atTop c tendsto_id),
    by simpa [Function.comp_def, add_sub_cancel_right] using
      (hlim hbot).comp (tendsto_atBot_add_const_right atBot c tendsto_id)⟩
private lemma tendsto_pow_mul_atTop_of_exp {h : ℝ → ℝ}
    (hexp : ∀ n : ℕ, Tendsto (fun t : ℝ ↦ t ^ n * (Real.exp (1 * t) * h t)) atTop (𝓝 0))
    (n : ℕ) : Tendsto (fun t : ℝ ↦ t ^ n * h t) atTop (𝓝 0) := by
  refine squeeze_zero_norm' ?_ (by simpa using (hexp n).norm)
  filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
  rw [Real.norm_eq_abs, abs_mul, abs_pow, abs_of_nonneg ht]; exact mul_le_mul_of_nonneg_left
    (le_mul_of_one_le_left (abs_nonneg _) (Real.one_le_exp (by linarith))) (pow_nonneg ht n)
private lemma scaled_ofReal_Ioi_props {g : ℝ → ℝ} (a c : ℝ) (hc : 0 < c) (n : ℕ)
    (hint : IntegrableOn (fun u : ℝ ↦ u ^ n * g u) (Ioi 0))
    (htop : Tendsto (fun u : ℝ ↦ u ^ n * g u) atTop (𝓝 0)) :
    IntegrableOn (fun t : ℝ ↦ (t : ℂ) ^ n * ((a * g (c * t) : ℝ) : ℂ)) (Ioi 0) ∧
      Tendsto (fun t : ℝ ↦ (t : ℂ) ^ n * ((a * g (c * t) : ℝ) : ℂ)) atTop (𝓝 0) := by
  have heq : ∀ t : ℝ, a * (c ^ n)⁻¹ * ((c * t) ^ n * g (c * t)) = t ^ n * (a * g (c * t)) :=
    fun t ↦ by rw [mul_pow]; field_simp [hc.ne']
  have hri : IntegrableOn (fun t : ℝ ↦ t ^ n * (a * g (c * t))) (Ioi 0) :=
    IntegrableOn.congr_fun (((integrableOn_Ioi_comp_mul_left_iff (fun u ↦ u ^ n * g u) 0 hc).mpr
      (by simpa using hint)).const_mul (a * (c ^ n)⁻¹)) (fun t _ ↦ heq t) measurableSet_Ioi
  have hct := (htop.comp (tendsto_id.const_mul_atTop hc)).const_mul (a * (c ^ n)⁻¹)
  rw [mul_zero] at hct; have hrt : Tendsto (fun t : ℝ ↦ t ^ n * (a * g (c * t))) atTop (𝓝 0) :=
    hct.congr fun t ↦ by simpa only [Function.comp_apply, id_eq] using heq t
  rw [show (fun t : ℝ ↦ (t : ℂ) ^ n * ((a * g (c * t) : ℝ) : ℂ)) =
      fun t : ℝ ↦ ((t ^ n * (a * g (c * t)) : ℝ) : ℂ) from funext fun _ ↦ by push_cast; ring]
  exact ⟨Complex.ofRealCLM.integrable_comp hri, by simpa only [Function.comp_def,
    Complex.ofReal_zero] using (Complex.continuous_ofReal.tendsto 0).comp hrt⟩
private lemma integrableOn_neg_scaled_ofReal_Ioi {g : ℝ → ℝ} (a c : ℝ) (hc : 0 < c) (n : ℕ)
    (hint : IntegrableOn (fun u : ℝ ↦ u ^ n * g u) (Ioi 0))
    (htop : Tendsto (fun u : ℝ ↦ u ^ n * g u) atTop (𝓝 0)) :
    IntegrableOn (fun t : ℝ ↦ (t : ℂ) ^ n * (-(((a * g (c * t) : ℝ) : ℂ)))) (Ioi 0) := by
  rw [show (fun t : ℝ ↦ (t : ℂ) ^ n * (-(((a * g (c * t) : ℝ) : ℂ)))) =
      fun t : ℝ ↦ -((t : ℂ) ^ n * ((a * g (c * t) : ℝ) : ℂ)) from funext fun t ↦ by ring]
  exact (scaled_ofReal_Ioi_props a c hc n hint htop).1.neg
private lemma tendsto_ofReal_mul_nhdsGT_zero {g : ℝ → ℝ} (hg : Continuous g) (a c : ℝ) :
    Tendsto (fun t : ℝ ↦ ((a * g (c * t) : ℝ) : ℂ)) (𝓝[>] 0) (𝓝 (((a * g 0 : ℝ) : ℂ))) := by
  rw [← show ((a * g (c * 0) : ℝ) : ℂ) = ((a * g 0 : ℝ) : ℂ) by rw [mul_zero]]
  exact ((Complex.continuous_ofReal.comp (continuous_const.mul
    (hg.comp (continuous_const.mul continuous_id)))).tendsto 0).mono_left
      (nhdsWithin_le_nhds (s := Ioi (0 : ℝ)))
private lemma sum_cube_root_pow {w : ℂ} (hw3 : w ^ 3 = 1) (hwsum : 1 + w + w ^ 2 = 0)
    (r : ℕ) : (∑ k : Fin 3, w ^ (r * k.1)) = if 3 ∣ r then 3 else 0 := by
  have hpow : ∀ q m a : ℕ, w ^ ((3 * q + m) * a) = w ^ (m * a) := fun q m a ↦ by
    rw [show (3 * q + m) * a = 3 * (q * a) + m * a by ring, pow_add, pow_mul, hw3,
      one_pow, one_mul]
  rw [Fin.sum_univ_three, ← Nat.div_add_mod r 3, hpow, hpow, hpow]
  simp only [show (3 ∣ 3 * (r / 3) + r % 3) ↔ r % 3 = 0 by omega]
  have hrem : r % 3 < 3 := Nat.mod_lt r (by decide); interval_cases hm : r % 3
  · simp; ring
  · simpa using hwsum
  · simp only [OfNat.ofNat_ne_zero, ↓reduceIte, Fin.val_zero, Fin.val_one, Fin.val_two,
      mul_zero, pow_zero, mul_one]
    rw [show (2 * 2 : ℕ) = 3 + 1 by rfl, pow_add, hw3, one_mul, pow_one]; linear_combination hwsum
private lemma gammaCoeff_zero_ne_zero {K : Type*} [Field K] [CharZero K] (a : K) {γ : K}
    (hγ : γ ≠ 0) {k : ℕ} (hk : 1 ≤ k) : gammaCoeff (0 : K) 0 a γ k ≠ 0 := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hk
  rw [gammaCoeff_succ]; simp only [mul_zero, sub_zero, zero_mul, add_zero, zero_add]
  exact mul_ne_zero (mul_ne_zero (by exact_mod_cast Nat.succ_ne_zero (m + 1))
    (by exact_mod_cast Nat.succ_ne_zero m)) hγ

/-! ### 2. Subcase I.1: Shifted Gauss–Airy Weights on `ℝ` -/
section SubcaseI1
/-- Primary real-line weight `w₀(x) = exp(α (x + 2/3 α²)) Ai(x + α²)`. -/
@[expose] def airyI1W0 (α x : ℝ) : ℝ :=
  Real.exp (α * (x + 2 / 3 * α ^ 2)) * Real.airyAi (x + α ^ 2)
/-- Definitional unfolding of `airyI1W0`. -/
theorem airyI1W0_def (α x : ℝ) : airyI1W0 α x =
    Real.exp (α * (x + 2 / 3 * α ^ 2)) * Real.airyAi (x + α ^ 2) := rfl
/-- Secondary real-line weight `w₁(x) = -w₀'(x)`. -/
@[expose] def airyI1W1 (α x : ℝ) : ℝ := -deriv (airyI1W0 α) x
/-- Definitional unfolding of `airyI1W1`. -/
theorem airyI1W1_def (α x : ℝ) : airyI1W1 α x = -deriv (airyI1W0 α) x := rfl
/-- Factored exponential-Airy form of `airyI1W0`. -/
theorem airyI1W0_eq_exp_mul_airyAi (α x : ℝ) :
    airyI1W0 α x = Real.exp (2 / 3 * α ^ 3) * Real.exp (α * x) * Real.airyAi (x + α ^ 2) := by
  rw [airyI1W0_def, ← Real.exp_add]; congr 2; ring
/-- Identification of `airyI1W0` with `Real.gaussAiry x α 1`. -/
theorem airyI1W0_eq_gaussAiry {α : ℝ} (hα : 0 < α) (x : ℝ) :
    airyI1W0 α x = Real.gaussAiry x α 1 := (Real.gaussAiry_eq_exp_mul_airyAi x hα).symm
private lemma hasDerivAt_exp_airyI1_factor (α x : ℝ) :
    HasDerivAt (fun t : ℝ ↦ Real.exp (α * (t + 2 / 3 * α ^ 2)))
      (α * Real.exp (α * (x + 2 / 3 * α ^ 2))) x := by
  simpa only [id_eq, one_mul, mul_one, mul_comm α] using
    (((hasDerivAt_id x).add_const (2 / 3 * α ^ 2)).const_mul α).exp
/-- First derivative of `airyI1W0 α` at `x`. -/
theorem hasDerivAt_airyI1W0 (α x : ℝ) :
    HasDerivAt (airyI1W0 α) (Real.exp (α * (x + 2 / 3 * α ^ 2)) *
      (α * Real.airyAi (x + α ^ 2) + deriv Real.airyAi (x + α ^ 2))) x := by
  refine ((hasDerivAt_exp_airyI1_factor α x).mul
    (hasDerivAt_airyAi_comp ((hasDerivAt_id x).add_const (α ^ 2)))).congr_deriv ?_
  dsimp only [id_eq]; ring
/-- Explicit derivative formula for `airyI1W0`. -/
theorem deriv_airyI1W0 (α x : ℝ) : deriv (airyI1W0 α) x = Real.exp (α * (x + 2 / 3 * α ^ 2)) *
    (α * Real.airyAi (x + α ^ 2) + deriv Real.airyAi (x + α ^ 2)) :=
  (hasDerivAt_airyI1W0 α x).deriv
/-- Explicit formula for `airyI1W1` matching `-exp(2/3 α³) (exp(α x) Ai(x + α²))'`. -/
theorem airyI1W1_eq_neg_exp_mul_deriv (α x : ℝ) : airyI1W1 α x = -Real.exp (2 / 3 * α ^ 3) *
    deriv (fun t : ℝ ↦ Real.exp (α * t) * Real.airyAi (t + α ^ 2)) x := by
  rw [airyI1W1_def, show airyI1W0 α = fun t : ℝ ↦ Real.exp (2 / 3 * α ^ 3) *
    (Real.exp (α * t) * Real.airyAi (t + α ^ 2)) from funext fun t ↦ by
      rw [airyI1W0_eq_exp_mul_airyAi, mul_assoc], deriv_const_mul_field]; ring
/-- Second derivative of `airyI1W0 α` at `x`. -/
theorem hasDerivAt_deriv_airyI1W0 (α x : ℝ) :
    HasDerivAt (deriv (airyI1W0 α)) (2 * α * deriv (airyI1W0 α) x + x * airyI1W0 α x) x := by
  have hcomb : HasDerivAt
      (fun t : ℝ ↦ α * Real.airyAi (t + α ^ 2) + deriv Real.airyAi (t + α ^ 2))
      (α * (deriv Real.airyAi (x + α ^ 2) * 1) + (x + α ^ 2) * Real.airyAi (x + α ^ 2) * 1) x :=
    (((hasDerivAt_airyAi_comp ((hasDerivAt_id x).add_const (α ^ 2))).const_mul α).add
      (hasDerivAt_deriv_airyAi_comp ((hasDerivAt_id x).add_const (α ^ 2)))).congr_of_eventuallyEq
      (Eventually.of_forall fun _ ↦ rfl); rw [funext (deriv_airyI1W0 α)]
  refine ((hasDerivAt_exp_airyI1_factor α x).mul hcomb).congr_deriv ?_
  dsimp only [id_eq]; rw [airyI1W0_def]; ring
/-- Second-order linear differential equation `w₀'' - 2α w₀' - x w₀ = 0` for `airyI1W0`. -/
theorem airyI1W0_ode (α x : ℝ) :
    deriv (deriv (airyI1W0 α)) x - 2 * α * deriv (airyI1W0 α) x - x * airyI1W0 α x = 0 := by
  rw [(hasDerivAt_deriv_airyI1W0 α x).deriv]; ring
private lemma airyI1_moment_props {α : ℝ} (hα : 0 < α) (n : ℕ) :
    (Integrable (fun x : ℝ ↦ x ^ n * airyI1W0 α x) ∧
      Tendsto (fun x : ℝ ↦ x ^ n * airyI1W0 α x) atTop (𝓝 0) ∧
      Tendsto (fun x : ℝ ↦ x ^ n * airyI1W0 α x) atBot (𝓝 0)) ∧
    (Integrable (fun x : ℝ ↦ x ^ n * deriv (airyI1W0 α) x) ∧
      Tendsto (fun x : ℝ ↦ x ^ n * deriv (airyI1W0 α) x) atTop (𝓝 0) ∧
      Tendsto (fun x : ℝ ↦ x ^ n * deriv (airyI1W0 α) x) atBot (𝓝 0)) := by
  have hr0 := shift_pow_mul_properties (α ^ 2)
    (fun k ↦ Real.integrable_pow_mul_exp_mul_airyAi k hα)
    (fun k ↦ Real.tendsto_pow_mul_exp_mul_airyAi_atTop k hα)
    (fun k ↦ Real.tendsto_pow_mul_exp_mul_airyAi_atBot k hα) n
  have hr1 := shift_pow_mul_properties (α ^ 2)
    (fun k ↦ Real.integrable_pow_mul_exp_mul_deriv_airyAi k hα)
    (fun k ↦ Real.tendsto_pow_mul_exp_mul_deriv_airyAi_atTop k hα)
    (fun k ↦ Real.tendsto_pow_mul_exp_mul_deriv_airyAi_atBot k hα) n
  let c := Real.exp (-(α ^ 3 / 3))
  have hs0 := And.intro (hr0.1.const_mul c)
    (And.intro (by simpa using hr0.2.1.const_mul c) (by simpa using hr0.2.2.const_mul c))
  have hs1 := And.intro (hr1.1.const_mul c)
    (And.intro (by simpa using hr1.2.1.const_mul c) (by simpa using hr1.2.2.const_mul c))
  have hexp : ∀ x : ℝ, α * (x + 2 / 3 * α ^ 2) = -(α ^ 3 / 3) + α * (x + α ^ 2) := fun x ↦ by ring
  rw [show (fun x : ℝ ↦ x ^ n * airyI1W0 α x) = fun x ↦ Real.exp (-(α ^ 3 / 3)) *
        (x ^ n * (Real.exp (α * (x + α ^ 2)) * Real.airyAi (x + α ^ 2))) from
      funext fun x ↦ by simp only [airyI1W0_def, hexp, Real.exp_add]; ring,
    show (fun x : ℝ ↦ x ^ n * deriv (airyI1W0 α) x) = fun x ↦ α * (Real.exp (-(α ^ 3 / 3)) *
        (x ^ n * (Real.exp (α * (x + α ^ 2)) * Real.airyAi (x + α ^ 2)))) +
        Real.exp (-(α ^ 3 / 3)) * (x ^ n * (Real.exp (α * (x + α ^ 2)) *
          deriv Real.airyAi (x + α ^ 2))) from
      funext fun x ↦ by simp only [deriv_airyI1W0, hexp, Real.exp_add]; ring]
  exact ⟨hs0, ⟨(hs0.1.const_mul α).add hs1.1, by simpa using (hs0.2.1.const_mul α).add hs1.2.1,
    by simpa using (hs0.2.2.const_mul α).add hs1.2.2⟩⟩
/-- For every `α > 0` and `n : ℕ`, `x ↦ x ^ n * airyI1W0 α x` is integrable on `ℝ`. -/
theorem integrable_pow_mul_airyI1W0 {α : ℝ} (hα : 0 < α) (n : ℕ) :
    Integrable (fun x : ℝ ↦ x ^ n * airyI1W0 α x) := (airyI1_moment_props hα n).1.1
/-- For every `α > 0` and `n : ℕ`, `x ↦ x ^ n * airyI1W1 α x` is integrable on `ℝ`. -/
theorem integrable_pow_mul_airyI1W1 {α : ℝ} (hα : 0 < α) (n : ℕ) :
    Integrable (fun x : ℝ ↦ x ^ n * airyI1W1 α x) := by
  rw [show (fun x : ℝ ↦ x ^ n * airyI1W1 α x) = fun x : ℝ ↦ -(x ^ n * deriv (airyI1W0 α) x) from
    funext fun x ↦ by rw [airyI1W1_def]; ring]; exact (airyI1_moment_props hα n).2.1.neg
/-- Total integral normalization `∫ x : ℝ, airyI1W0 α x = 1` for `α > 0`. -/
theorem integral_airyI1W0 {α : ℝ} (hα : 0 < α) : ∫ x : ℝ, airyI1W0 α x = 1 := by
  simp_rw [airyI1W0_eq_gaussAiry hα]; exact Real.integral_gaussAiry hα
/-- Identification of the Gauss–Airy functionals with `(dualSeq ... 0, dualSeq ... 1)`. -/
theorem airyI1_eq_dualSeq {α : ℝ} (hα : 0 < α) :
    let u₀ := weightFunctional Set.univ (airyI1W0 α)
      fun n ↦ (integrable_pow_mul_airyI1W0 hα n).integrableOn
    let u₁ := weightFunctional Set.univ (airyI1W1 α)
      fun n ↦ (integrable_pow_mul_airyI1W1 hα n).integrableOn
    u₀ = dualSeq 0 0 0 (2 * α) 1 0 ∧ u₁ = dualSeq 0 0 0 (2 * α) 1 1 := by
  intro u₀ u₁
  have hsys := system2_of_smooth_univ (ϑ := varthetaPoly 0 0 (2 * α)) (χ := chiPoly 0)
    (η := etaParam 0 (2 * α) 1)
    (fun x ↦ (hasDerivAt_airyI1W0 α x).congr_deriv (deriv_airyI1W0 α x).symm)
    (hasDerivAt_deriv_airyI1W0 α)
    (integrable_pow_mul_airyI1W0 hα) (integrable_pow_mul_airyI1W1 hα)
    (fun n ↦ (airyI1_moment_props hα n).1.2.2) (fun n ↦ (airyI1_moment_props hα n).1.2.1)
    (fun n ↦ (airyI1_moment_props hα n).2.2.2) (fun n ↦ (airyI1_moment_props hα n).2.2.1)
    (fun x ↦ by simp [etaParam_def, varthetaPoly_def, chiPoly_def]) (fun x ↦ airyI1W1_def α x)
  exact eq_dualSeq_of_system2 (by norm_num) (by simp [deltaSeq_zero])
    (by simp only [u₀, weightFunctional_apply, setIntegral_univ, eval_one, one_mul]
        exact integral_airyI1W0 hα) hsys.1 hsys.2
/-- `polySeq 0 0 0 (2 * α) 1` is 2-orthogonal for the shifted Gauss–Airy functionals (`α > 0`). -/
theorem airyI1_isDOrthogonal {α : ℝ} (hα : 0 < α) :
    let u₀ := weightFunctional Set.univ (airyI1W0 α)
      fun n ↦ (integrable_pow_mul_airyI1W0 hα n).integrableOn
    let u₁ := weightFunctional Set.univ (airyI1W1 α)
      fun n ↦ (integrable_pow_mul_airyI1W1 hα n).integrableOn
    IsDOrthogonal 2 (polySeq 0 0 0 (2 * α) 1) ![u₀, u₁] := let ⟨h0, h1⟩ := airyI1_eq_dualSeq hα
  isDOrthogonal_of_eq_dualSeq h0 h1 fun _ hk ↦ gammaCoeff_zero_ne_zero _ one_ne_zero hk
end SubcaseI1

/-! ### 3. Heat Equation, Macdonald Representation, and Three-Variable Hermite Moments -/
section Remarks41

/-- Airy heat-equation kernel `u(x, t) = exp(2/3 t³ - x t) Ai(t² - x)`. -/
@[expose] def heatAiry (x t : ℝ) : ℝ := Real.exp (2 / 3 * t ^ 3 - x * t) * Real.airyAi (t ^ 2 - x)
/-- Definitional unfolding of `heatAiry`. -/
theorem heatAiry_def (x t : ℝ) :
    heatAiry x t = Real.exp (2 / 3 * t ^ 3 - x * t) * Real.airyAi (t ^ 2 - x) := rfl
/-- The kernel `heatAiry x t` satisfies `∂_t u(x, t) = ∂_{xx} u(x, t)` on `ℝ × ℝ`. -/
theorem heatAiry_pde (x t : ℝ) : deriv (fun τ : ℝ ↦ heatAiry x τ) t =
      deriv (fun y : ℝ ↦ deriv (fun z : ℝ ↦ heatAiry z t) y) x := by
  have ht0 : HasDerivAt (fun τ : ℝ ↦ 2 / 3 * τ ^ 3 - x * τ) (2 * t ^ 2 - x) t := by
    refine (((hasDerivAt_pow 3 t).const_mul (2 / 3)).sub
      ((hasDerivAt_id t).const_mul x)).congr_deriv ?_; ring
  let rhs := Real.exp (2 / 3 * t ^ 3 - x * t) *
    ((2 * t ^ 2 - x) * Real.airyAi (t ^ 2 - x) + 2 * t * deriv Real.airyAi (t ^ 2 - x))
  have ht : HasDerivAt (fun τ : ℝ ↦ heatAiry x τ) rhs t := ((ht0.exp.congr_deriv
    (mul_comm _ _)).mul (hasDerivAt_airyAi_comp ((hasDerivAt_pow 2 t).sub_const x))).congr_deriv
    (by dsimp only [rhs]; ring)
  have hexp_x : ∀ y : ℝ, HasDerivAt (fun z : ℝ ↦ Real.exp (2 / 3 * t ^ 3 - z * t))
      ((-t) * Real.exp (2 / 3 * t ^ 3 - y * t)) y := fun y ↦
    ((((hasDerivAt_id y).mul_const t).const_sub (2 / 3 * t ^ 3)).exp).congr_deriv
      (by dsimp only [id_eq]; ring)
  have hai_x : ∀ y : ℝ, HasDerivAt (fun z : ℝ ↦ Real.airyAi (t ^ 2 - z))
      (deriv Real.airyAi (t ^ 2 - y) * (-1)) y :=
    fun y ↦ hasDerivAt_airyAi_comp ((hasDerivAt_id y).const_sub (t ^ 2))
  have hxfun : (fun y : ℝ ↦ deriv (fun z : ℝ ↦ heatAiry z t) y) = fun y : ℝ ↦
      Real.exp (2 / 3 * t ^ 3 - y * t) *
        (-t * Real.airyAi (t ^ 2 - y) - deriv Real.airyAi (t ^ 2 - y)) := funext fun y ↦
    (((hexp_x y).mul (hai_x y)).congr_deriv (by ring) :
      HasDerivAt (fun z : ℝ ↦ heatAiry z t) _ y).deriv
  have hx2 : HasDerivAt (fun y : ℝ ↦ deriv (fun z : ℝ ↦ heatAiry z t) y) rhs x := by
    rw [hxfun]; have hcomb : HasDerivAt
        (fun y : ℝ ↦ -t * Real.airyAi (t ^ 2 - y) - deriv Real.airyAi (t ^ 2 - y))
        ((-t) * (deriv Real.airyAi (t ^ 2 - x) * (-1)) -
          (t ^ 2 - x) * Real.airyAi (t ^ 2 - x) * (-1)) x :=
      (((hai_x x).const_mul (-t)).sub (hasDerivAt_deriv_airyAi_comp
        ((hasDerivAt_id x).const_sub (t ^ 2)))).congr_of_eventuallyEq
          (Eventually.of_forall fun _ ↦ rfl); exact ((hexp_x x).mul hcomb).congr_deriv (by ring)
  rw [ht.deriv, hx2.deriv]
/-- Macdonald `K_{1/3}` representation of `airyI1W0` on `(-α ^ 2, ∞)` for `α > 0` (Remark 4.1(b),
the exact real domain `x + α ^ 2 > 0` where `|arg(x + α ^ 2)| < 2π / 3` in `(2.4)`). -/
theorem airyI1W0_eq_besselK {α : ℝ} (hα : 0 < α) (x : ℝ) (hx : -α ^ 2 < x) :
    airyI1W0 α x = Real.exp (2 / 3 * α ^ 3) / (Real.pi * Real.sqrt 3) * Real.exp (α * x) *
      Real.sqrt (x + α ^ 2) * Real.besselK (1 / 3) (2 / 3 * (x + α ^ 2) ^ (3 / 2 : ℝ)) := by
  rw [airyI1W0_eq_gaussAiry hα, Real.gaussAiry_eq_besselK hα hx,
    show α * (x + 2 / 3 * α ^ 2) = 2 / 3 * α ^ 3 + α * x by ring, Real.exp_add]; ring
/-- Exact positive value of `airyI1W0 α` at the boundary point `x = -α ^ 2`. -/
theorem airyI1W0_at_neg_sq (α : ℝ) :
    airyI1W0 α (-α ^ 2) =
      Real.exp (-(α ^ 3 / 3)) * ((3 : ℝ) ^ (-2 / 3 : ℝ) / Real.Gamma (2 / 3)) := by
  rw [airyI1W0_def, neg_add_cancel, Real.airyAi_zero]
  congr 1; ring_nf
/-- Bessel `J_{±1/3}` representation of `airyI1W0` on `(-∞, -α ^ 2)` (complementing Remark 4.1(b)
outside the `|arg(x + α ^ 2)| < 2π / 3` sector of `(2.4)`). -/
theorem airyI1W0_eq_besselJ_of_lt (α x : ℝ) (hx : x < -α ^ 2) :
    airyI1W0 α x = Real.exp (2 / 3 * α ^ 3) / 3 * Real.exp (α * x) *
      Real.sqrt (-(x + α ^ 2)) *
        ((Complex.besselJ (-1 / 3)
            ((2 / 3 * (-(x + α ^ 2)) ^ (3 / 2 : ℝ) : ℝ) : ℂ)).re +
          (Complex.besselJ (1 / 3)
            ((2 / 3 * (-(x + α ^ 2)) ^ (3 / 2 : ℝ) : ℝ) : ℂ)).re) := by
  have hy : 0 < -(x + α ^ 2) := by linarith
  rw [airyI1W0_eq_exp_mul_airyAi, show x + α ^ 2 = -(-(x + α ^ 2)) by ring,
    Real.airyAi_neg_eq_besselJ_re hy]
  ring
/-- For `x ≤ -α ^ 2`, the real Macdonald argument `2 / 3 * (x + α ^ 2) ^ (3 / 2 : ℝ)` is `0`
(so `¬ Real.BesselKIntegrable`) and the totalized real `K_{1/3}` expression vanishes, whereas
`0 < airyI1W0 α (-α ^ 2)`. -/
theorem airyI1W0_besselK_domain_erratum {α x : ℝ} (hx : x ≤ -α ^ 2) :
    ¬ Real.BesselKIntegrable (1 / 3) (2 / 3 * (x + α ^ 2) ^ (3 / 2 : ℝ)) ∧
      Real.exp (2 / 3 * α ^ 3) / (Real.pi * Real.sqrt 3) * Real.exp (α * x) *
        Real.sqrt (x + α ^ 2) *
          Real.besselK (1 / 3) (2 / 3 * (x + α ^ 2) ^ (3 / 2 : ℝ)) = 0 ∧
      0 < airyI1W0 α (-α ^ 2) := by
  have hle : x + α ^ 2 ≤ 0 := by linarith
  have hrpow : (x + α ^ 2) ^ (3 / 2 : ℝ) = 0 := by
    rcases eq_or_lt_of_le hle with heq | hlt
    · rw [heq, Real.zero_rpow (by norm_num)]
    · rw [Real.rpow_def_of_neg hlt, show (3 / 2 : ℝ) * Real.pi = Real.pi + Real.pi / 2 by ring,
        Real.cos_add_pi_div_two, Real.sin_pi, neg_zero, mul_zero]
  refine ⟨?_, ?_, ?_⟩
  · rw [hrpow, mul_zero]; exact Real.not_besselKIntegrable_of_nonpos (1 / 3) le_rfl
  · rw [Real.sqrt_eq_zero_of_nonpos hle, mul_zero, zero_mul]
  · rw [airyI1W0_at_neg_sq]
    have hgamma : 0 < Real.Gamma (2 / 3) := Real.Gamma_pos_of_pos (by norm_num)
    positivity
/-- Three-variable Hermite moment sequence `H_n(0, α, 1)` via its three-term recurrence. -/
@[expose] def threeVarHermite0 : ℕ → ℝ → ℝ
  | 0, _ => 1 | 1, _ => 0 | 2, α => 2 * α
  | n + 3, α => 2 * α * (n + 2 : ℝ) * threeVarHermite0 (n + 1) α +
      (n + 2 : ℝ) * (n + 1 : ℝ) * threeVarHermite0 n α
/-- Value of `threeVarHermite0` at `0`. -/
@[simp] theorem threeVarHermite0_zero (α : ℝ) : threeVarHermite0 0 α = 1 := rfl
/-- Value of `threeVarHermite0` at `1`. -/
@[simp] theorem threeVarHermite0_one (α : ℝ) : threeVarHermite0 1 α = 0 := rfl
/-- Value of `threeVarHermite0` at `2`. -/
@[simp] theorem threeVarHermite0_two (α : ℝ) : threeVarHermite0 2 α = 2 * α := rfl
/-- Three-term recurrence for `threeVarHermite0` at `n + 3`. -/
theorem threeVarHermite0_add_three (n : ℕ) (α : ℝ) : threeVarHermite0 (n + 3) α =
    2 * α * (n + 2 : ℝ) * threeVarHermite0 (n + 1) α +
      (n + 2 : ℝ) * (n + 1 : ℝ) * threeVarHermite0 n α := rfl
private def hermiteTerm (n : ℕ) (α : ℝ) (j k : ℕ) : ℝ :=
  if 2 * j + 3 * k = n then ((n ! : ℝ) / ((j ! : ℝ) * 3 ^ k * (k ! : ℝ))) * α ^ j else 0
private lemma hermiteTerm_add_three (n : ℕ) (α : ℝ) (j k : ℕ) : hermiteTerm (n + 3) α j k =
      (if 0 < j then 2 * α * (n + 2 : ℝ) * hermiteTerm (n + 1) α (j - 1) k else 0) +
      (if 0 < k then (n + 2 : ℝ) * (n + 1 : ℝ) * hermiteTerm n α j (k - 1) else 0) := by
  by_cases h : 2 * j + 3 * k = n + 3
  · simp only [hermiteTerm, h, ↓reduceIte]
    have h1 : (if 0 < j then 2 * α * (n + 2 : ℝ) * (if 2 * (j - 1) + 3 * k = n + 1 then
        (((n + 1)! : ℝ) / (((j - 1)! : ℝ) * 3 ^ k * (k ! : ℝ))) * α ^ (j - 1) else 0) else 0) =
        2 * (j : ℝ) * (((n + 2)! : ℝ) / ((j ! : ℝ) * 3 ^ k * (k ! : ℝ))) * α ^ j := by
      rcases j with _ | j'; · simp
      simp only [Nat.succ_pos', ↓reduceIte, Nat.add_one_sub_one, Nat.factorial_succ, pow_succ,
        show 2 * j' + 3 * k = n + 1 by omega]; have hne : (j' : ℝ) + 1 ≠ 0 := by positivity
      push_cast; field_simp [hne]; ring
    have h2 : (if 0 < k then (n + 2 : ℝ) * (n + 1 : ℝ) * (if 2 * j + 3 * (k - 1) = n then
        ((n ! : ℝ) / ((j ! : ℝ) * 3 ^ (k - 1) * ((k - 1)! : ℝ))) * α ^ j else 0) else 0) =
        3 * (k : ℝ) * (((n + 2)! : ℝ) / ((j ! : ℝ) * 3 ^ k * (k ! : ℝ))) * α ^ j := by
      rcases k with _ | k'; · simp
      simp only [Nat.succ_pos', ↓reduceIte, Nat.add_one_sub_one, Nat.factorial_succ, pow_succ,
        show 2 * j + 3 * k' = n by omega]; have hne : (k' : ℝ) + 1 ≠ 0 := by positivity
      push_cast; field_simp [hne]; ring
    have hn : ((n + 3 : ℕ) : ℝ) = 2 * (j : ℝ) + 3 * (k : ℝ) := by exact_mod_cast h.symm
    rw [h1, h2, Nat.factorial_succ, Nat.cast_mul,
      show ((n + 2 + 1 : ℕ) : ℝ) = ((n + 3 : ℕ) : ℝ) by push_cast; ring, hn]; ring
  · rcases j with _ | j' <;> rcases k with _ | k' <;> simp only [hermiteTerm, h, ↓reduceIte,
      lt_self_iff_false, Nat.succ_pos', Nat.add_one_sub_one, add_zero, zero_add] <;>
      split_ifs at * <;> first | omega | ring
private lemma sum_hermiteTerm_extend (n A B : ℕ) (hA : n ≤ A) (hB : n ≤ B) (α : ℝ) :
    (∑ j ∈ Finset.range (A + 1), ∑ k ∈ Finset.range (B + 1), hermiteTerm n α j k) =
      ∑ j ∈ Finset.range (n + 1), ∑ k ∈ Finset.range (n + 1), hermiteTerm n α j k := by
  symm; rw [Finset.sum_subset (Finset.range_mono (Nat.succ_le_succ hA)) fun j _ hj ↦
    Finset.sum_eq_zero fun k _ ↦ by
      rw [Finset.mem_range] at hj; simp [hermiteTerm, show 2 * j + 3 * k ≠ n by omega]]
  exact Finset.sum_congr rfl fun j _ ↦ Finset.sum_subset (Finset.range_mono (Nat.succ_le_succ hB))
    fun k _ hk ↦ by
      rw [Finset.mem_range] at hk; simp [hermiteTerm, show 2 * j + 3 * k ≠ n by omega]
/-- Explicit finite-sum form of `threeVarHermite0 n α` matching `[t^n/n!] exp(α t² + t³/3)`. -/
theorem threeVarHermite0_eq_sum (n : ℕ) (α : ℝ) :
    threeVarHermite0 n α = ∑ j ∈ Finset.range (n + 1), ∑ k ∈ Finset.range (n + 1),
      if 2 * j + 3 * k = n then ((n ! : ℝ) / ((j ! : ℝ) * 3 ^ k * (k ! : ℝ))) * α ^ j else 0 := by
  change threeVarHermite0 n α =
    ∑ j ∈ Finset.range (n + 1), ∑ k ∈ Finset.range (n + 1), hermiteTerm n α j k
  induction n using Nat.strong_induction_on with | _ n ih => match n with
    | 0 => simp [hermiteTerm]
    | 1 => rw [threeVarHermite0_one]; symm; exact Finset.sum_eq_zero fun j _ ↦
        Finset.sum_eq_zero fun k _ ↦ by simp [hermiteTerm, show 2 * j + 3 * k ≠ 1 by omega]
    | 2 => simp [hermiteTerm, Finset.sum_range_succ]
    | m + 3 =>
      have hA : (∑ j ∈ Finset.range (m + 4), ∑ k ∈ Finset.range (m + 4),
          if 0 < j then 2 * α * (m + 2 : ℝ) * hermiteTerm (m + 1) α (j - 1) k else 0) =
          2 * α * (m + 2 : ℝ) * ∑ j ∈ Finset.range (m + 2),
            ∑ k ∈ Finset.range (m + 2), hermiteTerm (m + 1) α j k := by
        rw [Finset.sum_range_succ']; simp only [lt_self_iff_false, ↓reduceIte,
          Finset.sum_const_zero, add_zero, Nat.succ_pos', Nat.add_one_sub_one, ← Finset.mul_sum,
          sum_hermiteTerm_extend (m + 1) (m + 2) (m + 3) (by omega) (by omega)]
      have hB : (∑ j ∈ Finset.range (m + 4), ∑ k ∈ Finset.range (m + 4),
          if 0 < k then (m + 2 : ℝ) * (m + 1 : ℝ) * hermiteTerm m α j (k - 1) else 0) =
          (m + 2 : ℝ) * (m + 1 : ℝ) * ∑ j ∈ Finset.range (m + 1),
            ∑ k ∈ Finset.range (m + 1), hermiteTerm m α j k := by
        rw [Finset.sum_comm, Finset.sum_range_succ']; simp only [lt_self_iff_false, ↓reduceIte,
          Finset.sum_const_zero, add_zero, Nat.succ_pos', Nat.add_one_sub_one, ← Finset.mul_sum]
        rw [Finset.sum_comm, sum_hermiteTerm_extend m (m + 3) (m + 2) (by omega) (by omega)]
      simp_rw [hermiteTerm_add_three, Finset.sum_add_distrib, threeVarHermite0_add_three, hA, hB]
      rw [ih (m + 1) (by omega), ih m (by omega)]
private lemma integral_airyI1W0_one {α : ℝ} (hα : 0 < α) : ∫ t : ℝ, t * airyI1W0 α t = 0 := by
  let g : ℝ → ℝ := fun t ↦ deriv (airyI1W0 α) t - 2 * α * airyI1W0 α t
  have h0 := airyI1_moment_props hα 0; have hbot : Tendsto g atBot (𝓝 0) := by
    simpa only [pow_zero, one_mul, mul_zero, sub_zero] using h0.2.2.2.sub (h0.1.2.2.const_mul _)
  have htop : Tendsto g atTop (𝓝 0) := by
    simpa only [pow_zero, one_mul, mul_zero, sub_zero] using h0.2.2.1.sub (h0.1.2.1.const_mul _)
  simpa using integral_of_hasDerivAt_of_tendsto (fun t : ℝ ↦
    ((hasDerivAt_deriv_airyI1W0 α t).sub (((hasDerivAt_airyI1W0 α t).congr_deriv
      (deriv_airyI1W0 α t).symm).const_mul (2 * α))).congr_deriv (by ring))
    (by simpa using integrable_pow_mul_airyI1W0 hα 1) hbot htop
private lemma integral_airyI1W0_add_two {α : ℝ} (hα : 0 < α) (k : ℕ) :
    ∫ t : ℝ, t ^ (k + 2) * airyI1W0 α t = 2 * α * (k + 1 : ℝ) * (∫ t : ℝ, t ^ k * airyI1W0 α t) +
        (k + 1 : ℝ) * (k : ℝ) * (∫ t : ℝ, t ^ (k - 1) * airyI1W0 α t) := by
  let g : ℝ → ℝ := fun t ↦ t ^ (k + 1) * deriv (airyI1W0 α) t -
    (k + 1 : ℝ) * (t ^ k * airyI1W0 α t) - 2 * α * (t ^ (k + 1) * airyI1W0 α t)
  have hderiv : ∀ t : ℝ, HasDerivAt g (t ^ (k + 2) * airyI1W0 α t -
      (2 * α * (k + 1 : ℝ)) * (t ^ k * airyI1W0 α t) -
      ((k + 1 : ℝ) * (k : ℝ)) * (t ^ (k - 1) * airyI1W0 α t)) t := fun t ↦ by
    have hw := (hasDerivAt_airyI1W0 α t).congr_deriv (deriv_airyI1W0 α t).symm
    have hp1 : HasDerivAt (fun s : ℝ ↦ s ^ (k + 1)) ((k + 1 : ℝ) * t ^ k) t := by
      simpa using hasDerivAt_pow (k + 1) t
    refine (((hp1.mul (hasDerivAt_deriv_airyI1W0 α t)).sub
      (((hasDerivAt_pow k t).mul hw).const_mul (k + 1 : ℝ))).sub
      ((hp1.mul hw).const_mul (2 * α))).congr_deriv ?_; rw [pow_succ']; ring
  have hp1 := airyI1_moment_props hα (k + 1); have hp0 := airyI1_moment_props hα k
  have hbot : Tendsto g atBot (𝓝 0) := by
    simpa [g] using (hp1.2.2.2.sub (hp0.1.2.2.const_mul _)).sub (hp1.1.2.2.const_mul _)
  have htop : Tendsto g atTop (𝓝 0) := by
    simpa [g] using (hp1.2.2.1.sub (hp0.1.2.1.const_mul _)).sub (hp1.1.2.1.const_mul _)
  have hi2 := integrable_pow_mul_airyI1W0 hα (k + 2)
  have hi1 := (integrable_pow_mul_airyI1W0 hα k).const_mul (2 * α * (k + 1 : ℝ))
  have hi0 := (integrable_pow_mul_airyI1W0 hα (k - 1)).const_mul ((k + 1 : ℝ) * (k : ℝ))
  have hI := integral_of_hasDerivAt_of_tendsto hderiv ((hi2.sub hi1).sub hi0) hbot htop
  rw [sub_self, integral_sub (f := fun x ↦ x ^ (k + 2) * airyI1W0 α x -
      (2 * α * (k + 1 : ℝ)) * (x ^ k * airyI1W0 α x))
    (g := fun x ↦ ((k + 1 : ℝ) * (k : ℝ)) * (x ^ (k - 1) * airyI1W0 α x)) (hi2.sub hi1) hi0,
    integral_sub (f := fun x ↦ x ^ (k + 2) * airyI1W0 α x)
      (g := fun x ↦ (2 * α * (k + 1 : ℝ)) * (x ^ k * airyI1W0 α x)) hi2 hi1,
    integral_const_mul, integral_const_mul] at hI; linarith
/-- Moment formula `∫ t : ℝ, t ^ n * Real.gaussAiry t α 1 = threeVarHermite0 n α`. -/
theorem integral_pow_mul_gaussAiry (n : ℕ) {α : ℝ} (hα : 0 < α) :
    ∫ t : ℝ, t ^ n * Real.gaussAiry t α 1 = threeVarHermite0 n α := by
  suffices hmain : ∫ t : ℝ, t ^ n * airyI1W0 α t = threeVarHermite0 n α from
    (integral_congr_ae (Eventually.of_forall fun t ↦
      by rw [airyI1W0_eq_gaussAiry hα t])).symm.trans hmain
  induction n using Nat.strong_induction_on with | _ n ih => match n with
    | 0 => simpa using integral_airyI1W0 hα | 1 => simpa using integral_airyI1W0_one hα
    | 2 => rw [integral_airyI1W0_add_two hα 0]; simp [integral_airyI1W0 hα]
    | m + 3 => rw [integral_airyI1W0_add_two hα (m + 1), Nat.add_sub_cancel,
        threeVarHermite0_add_three, ih (m + 1) (by omega), ih m (by omega)]; push_cast; ring
end Remarks41

/-! ### 4. Subcase I.2 & Subcase I.3: Starlike Airy Representations and Bateman Decomposition -/
section StarlikeAiryCases
private lemma tendsto_pow_mul_airyAi_atTop (n : ℕ) :
    Tendsto (fun t : ℝ ↦ t ^ n * Real.airyAi t) atTop (𝓝 0) :=
  tendsto_pow_mul_atTop_of_exp (fun k ↦ Real.tendsto_pow_mul_exp_mul_airyAi_atTop k zero_lt_one) n
private lemma tendsto_pow_mul_deriv_airyAi_atTop (n : ℕ) :
    Tendsto (fun t : ℝ ↦ t ^ n * deriv Real.airyAi t) atTop (𝓝 0) := tendsto_pow_mul_atTop_of_exp
  (fun k ↦ Real.tendsto_pow_mul_exp_mul_deriv_airyAi_atTop k zero_lt_one) n
private lemma starlike_scaled_airy_eq_dualSeq {w : ℂ} (hw3 : w ^ 3 = 1)
    (hwsum : 1 + w + w ^ 2 = 0) {c γ : ℝ} (hc : 0 < c) (hγ : γ ≠ 0) (hc3 : c ^ 3 * γ = 1)
    {w₀ w₁ : ℝ → ℂ} (hw₀ : ∀ t : ℝ, w₀ t = ((c * Real.airyAi (c * t) : ℝ) : ℂ))
    (hw₁ : ∀ t : ℝ, w₁ t = -(((c ^ 2 * deriv Real.airyAi (c * t) : ℝ) : ℂ)))
    (hint₀ : ∀ n : ℕ, IntegrableOn (fun t : ℝ ↦ (t : ℂ) ^ n * w₀ t) (Ioi 0))
    (hint₁ : ∀ n : ℕ, IntegrableOn (fun t : ℝ ↦ (t : ℂ) ^ n * w₁ t) (Ioi 0)) :
    starlikeFunctional w (fun _ ↦ 1) w₀ hint₀ = dualSeq 0 0 0 0 (γ : ℂ) 0 ∧
      starlikeFunctional w (fun k ↦ w ^ (2 * k.1)) w₁ hint₁ = dualSeq 0 0 0 0 (γ : ℂ) 1 := by
  have hlin : ∀ t : ℝ, HasDerivAt (fun s : ℝ ↦ c * s) c t :=
    fun t ↦ by simpa using (hasDerivAt_id t).const_mul c
  have hsys := system2_of_starlike hw3 hwsum (η := (-(γ : ℂ)))
    (w₀'' := fun t : ℝ ↦ (((c ^ 4 * t * Real.airyAi (c * t) : ℝ) : ℂ)))
    (fun t _ ↦ by rw [funext hw₀]; exact ((hasDerivAt_airyAi_comp (hlin t)).const_mul
      c).ofReal_comp.congr_deriv (by ring))
    (fun t _ ↦ ((hasDerivAt_deriv_airyAi_comp (hlin t)).const_mul
      (c ^ 2)).ofReal_comp.congr_deriv (by push_cast; ring)) hint₀ hint₁
    (by rw [funext hw₀]; exact tendsto_ofReal_mul_nhdsGT_zero Real.continuous_airyAi c c)
    (tendsto_ofReal_mul_nhdsGT_zero differentiable_deriv_airyAi.continuous (c ^ 2) c)
    (fun n ↦ by rw [funext hw₀]; exact (scaled_ofReal_Ioi_props c c hc n
      (Real.integrableOn_pow_mul_airyAi_Ioi n) (tendsto_pow_mul_airyAi_atTop n)).2)
    (fun n ↦ (scaled_ofReal_Ioi_props (c ^ 2) c hc n
      (Real.integrableOn_pow_mul_deriv_airyAi_Ioi n) (tendsto_pow_mul_deriv_airyAi_atTop n)).2)
    (fun t _ ↦ by rw [hw₀ t]; norm_cast; calc -γ * (c ^ 4 * t * Real.airyAi (c * t)) +
      t * (c * Real.airyAi (c * t)) = (1 - c ^ 3 * γ) * (t * (c * Real.airyAi (c * t))) := by ring
      _ = 0 := by rw [hc3, sub_self, zero_mul]) (fun t _ ↦ hw₁ t)
  rw [← show etaParam (0 : ℂ) 0 (γ : ℂ) = -(γ : ℂ) by simp [etaParam_def]] at hsys
  exact eq_dualSeq_of_system2 (Complex.ofReal_ne_zero.mpr hγ) (by simp [deltaSeq_zero]) (by
    have hsub := integral_comp_mul_left_Ioi Real.airyAi 0 hc
    rw [mul_zero, smul_eq_mul, Real.integral_Ioi_airyAi] at hsub
    simp only [starlikeFunctional_apply, one_mul, eval_one, hw₀, integral_complex_ofReal,
      integral_const_mul, hsub, mul_inv_cancel_left₀ hc.ne']; push_cast; norm_num) hsys.1 hsys.2
/-- Primary complex weight `w₀(t) = Ai(t)` along the three-ray starlike contour. -/
@[expose] def airyI2W0 (t : ℝ) : ℂ := (Real.airyAi t : ℂ)
/-- Definitional unfolding of `airyI2W0`. -/
theorem airyI2W0_def (t : ℝ) : airyI2W0 t = (Real.airyAi t : ℂ) := rfl
/-- Secondary complex weight `w₁(t) = -Ai'(t)` along the three-ray starlike contour. -/
@[expose] def airyI2W1 (t : ℝ) : ℂ := -((deriv Real.airyAi t : ℝ) : ℂ)
/-- Definitional unfolding of `airyI2W1`. -/
theorem airyI2W1_def (t : ℝ) : airyI2W1 t = -((deriv Real.airyAi t : ℝ) : ℂ) := rfl
/-- Integrability on `(0, ∞)` of complex monomial moments against `airyI2W0`. -/
theorem integrableOn_pow_mul_airyI2W0 (n : ℕ) :
    IntegrableOn (fun t : ℝ ↦ (t : ℂ) ^ n * airyI2W0 t) (Ioi 0) := by
  simpa [airyI2W0] using (scaled_ofReal_Ioi_props 1 1 zero_lt_one n
    (Real.integrableOn_pow_mul_airyAi_Ioi n) (tendsto_pow_mul_airyAi_atTop n)).1
/-- Integrability on `(0, ∞)` of complex monomial moments against `airyI2W1`. -/
theorem integrableOn_pow_mul_airyI2W1 (n : ℕ) :
    IntegrableOn (fun t : ℝ ↦ (t : ℂ) ^ n * airyI2W1 t) (Ioi 0) := by
  simpa [airyI2W1] using integrableOn_neg_scaled_ofReal_Ioi 1 1 zero_lt_one n
    (Real.integrableOn_pow_mul_deriv_airyAi_Ioi n) (tendsto_pow_mul_deriv_airyAi_atTop n)
private lemma starlike_ray_integral (w : ℂ) (a m : ℕ) (g : ℝ → ℝ) (k : Fin 3) :
    w ^ (a * k.1) * ∫ t in Ioi (0 : ℝ), (X ^ m : ℂ[X]).eval (w ^ k.1 * (t : ℂ)) * (g t : ℂ) =
      w ^ ((m + a) * k.1) * ((∫ t in Ioi (0 : ℝ), t ^ m * g t : ℝ) : ℂ) := by
  simp only [eval_X_pow, mul_pow]
  rw [show (fun t : ℝ ↦ (w ^ k.1) ^ m * (t : ℂ) ^ m * (g t : ℂ)) = fun t : ℝ ↦
      (w ^ k.1) ^ m * (((t ^ m * g t : ℝ) : ℂ)) from funext fun t ↦ by push_cast; ring,
    integral_const_mul, integral_complex_ofReal, ← mul_assoc, ← pow_mul, ← pow_add,
    show a * k.1 + k.1 * m = (m + a) * k.1 by ring]
/-- Identification of the starlike Airy functionals with `(dualSeq 0 0 0 0 1 0, ... 1)`. -/
theorem airyI2_eq_dualSeq {w : ℂ} (hw3 : w ^ 3 = 1) (hwsum : 1 + w + w ^ 2 = 0) :
    let u₀ := starlikeFunctional w (fun _ ↦ 1) airyI2W0 integrableOn_pow_mul_airyI2W0
    let u₁ := starlikeFunctional w (fun k ↦ w ^ (2 * k.1)) airyI2W1
      integrableOn_pow_mul_airyI2W1
    u₀ = dualSeq 0 0 0 0 1 0 ∧ u₁ = dualSeq 0 0 0 0 1 1 := by
  simpa using starlike_scaled_airy_eq_dualSeq hw3 hwsum (c := 1) (γ := 1) zero_lt_one
    one_ne_zero (by norm_num) (fun t ↦ by simp [airyI2W0]) (fun t ↦ by simp [airyI2W1])
    integrableOn_pow_mul_airyI2W0 integrableOn_pow_mul_airyI2W1
/-- `polySeq 0 0 0 0 1` over `ℂ` is 2-orthogonal for the starlike Airy functionals. -/
theorem airyI2_isDOrthogonal {w : ℂ} (hw3 : w ^ 3 = 1) (hwsum : 1 + w + w ^ 2 = 0) :
    let u₀ := starlikeFunctional w (fun _ ↦ 1) airyI2W0 integrableOn_pow_mul_airyI2W0
    let u₁ := starlikeFunctional w (fun k ↦ w ^ (2 * k.1)) airyI2W1
      integrableOn_pow_mul_airyI2W1
    IsDOrthogonal 2 (polySeq (0 : ℂ) 0 0 0 1) ![u₀, u₁] :=
  let ⟨h0, h1⟩ := airyI2_eq_dualSeq hw3 hwsum
  isDOrthogonal_of_eq_dualSeq h0 h1 fun _ hk ↦ gammaCoeff_zero_ne_zero _ one_ne_zero hk
private lemma airyI2_u0_moment_eval {w : ℂ} (hw3 : w ^ 3 = 1) (hwsum : 1 + w + w ^ 2 = 0)
    (m : ℕ) :
    starlikeFunctional w (fun _ ↦ 1) airyI2W0 integrableOn_pow_mul_airyI2W0 (X ^ m) =
      (if 3 ∣ m then 3 else 0) * ((∫ t in Ioi (0 : ℝ), t ^ m * Real.airyAi t : ℝ) : ℂ) := by
  rw [starlikeFunctional_apply]; simp_rw [show ∀ k : Fin 3, 1 * ∫ t in Ioi (0 : ℝ),
      (X ^ m : ℂ[X]).eval (w ^ k.1 * (t : ℂ)) * airyI2W0 t = w ^ (m * k.1) *
      ((∫ t in Ioi (0 : ℝ), t ^ m * Real.airyAi t : ℝ) : ℂ) from fun k ↦ by
    simpa [airyI2W0_def] using starlike_ray_integral w 0 m Real.airyAi k,
    ← Finset.sum_mul, sum_cube_root_pow hw3 hwsum m]
private lemma airyI2_u1_moment_eval {w : ℂ} (hw3 : w ^ 3 = 1) (hwsum : 1 + w + w ^ 2 = 0)
    (m : ℕ) : starlikeFunctional w (fun k ↦ w ^ (2 * k.1)) airyI2W1
      integrableOn_pow_mul_airyI2W1 (X ^ m) = (if 3 ∣ m + 2 then 3 else 0) *
      (-((∫ t in Ioi (0 : ℝ), t ^ m * deriv Real.airyAi t : ℝ) : ℂ)) := by
  rw [starlikeFunctional_apply]; simp_rw [show ∀ k : Fin 3, w ^ (2 * k.1) * ∫ t in Ioi (0 : ℝ),
      (X ^ m : ℂ[X]).eval (w ^ k.1 * (t : ℂ)) * airyI2W1 t = w ^ ((m + 2) * k.1) *
      (-((∫ t in Ioi (0 : ℝ), t ^ m * deriv Real.airyAi t : ℝ) : ℂ)) from fun k ↦ by
    simpa only [airyI2W1_def, mul_neg, integral_neg] using
      congrArg Neg.neg (starlike_ray_integral w 2 m (deriv Real.airyAi) k),
    ← Finset.sum_mul, sum_cube_root_pow hw3 hwsum (m + 2)]
private lemma three_mul_factorial_div_three_pow (N n : ℕ) :
    (3 : ℂ) * ((N ! : ℂ) / ((3 : ℂ) ^ (n + 1) * (n ! : ℂ))) =
      ((N ! : ℂ) / ((3 : ℂ) ^ n * (n ! : ℂ))) := by
  rw [pow_succ']; field_simp [pow_ne_zero n (three_ne_zero (α := ℂ)),
    Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)]
/-- `(3n)`-th moment of `u₀`: `(u₀)(X^(3n)) = (3n)! / (3^n n!)`. -/
theorem airyI2_u0_moment_three_mul {w : ℂ} (hw3 : w ^ 3 = 1) (hwsum : 1 + w + w ^ 2 = 0) (n : ℕ) :
    starlikeFunctional w (fun _ ↦ 1) airyI2W0 integrableOn_pow_mul_airyI2W0 (X ^ (3 * n)) =
      (((3 * n)! : ℂ) / ((3 : ℂ) ^ n * (n ! : ℂ))) := by
  rw [airyI2_u0_moment_eval hw3 hwsum]; simp only [show 3 ∣ 3 * n from ⟨n, rfl⟩, ↓reduceIte,
    Real.integral_Ioi_pow_three_mul_airyAi n]
  push_cast; exact three_mul_factorial_div_three_pow _ _
/-- `(3n + 1)`-th moment of `u₀` vanishes. -/
theorem airyI2_u0_moment_three_mul_add_one {w : ℂ} (hw3 : w ^ 3 = 1) (hwsum : 1 + w + w ^ 2 = 0)
    (n : ℕ) : starlikeFunctional w (fun _ ↦ 1) airyI2W0
      integrableOn_pow_mul_airyI2W0 (X ^ (3 * n + 1)) = 0 := by
  simp [airyI2_u0_moment_eval hw3 hwsum, show ¬ 3 ∣ 3 * n + 1 by omega]
/-- `(3n + 2)`-th moment of `u₀` vanishes. -/
theorem airyI2_u0_moment_three_mul_add_two {w : ℂ} (hw3 : w ^ 3 = 1) (hwsum : 1 + w + w ^ 2 = 0)
    (n : ℕ) : starlikeFunctional w (fun _ ↦ 1) airyI2W0
      integrableOn_pow_mul_airyI2W0 (X ^ (3 * n + 2)) = 0 := by
  simp [airyI2_u0_moment_eval hw3 hwsum, show ¬ 3 ∣ 3 * n + 2 by omega]
/-- `(3n)`-th moment of `u₁` vanishes. -/
theorem airyI2_u1_moment_three_mul {w : ℂ} (hw3 : w ^ 3 = 1) (hwsum : 1 + w + w ^ 2 = 0) (n : ℕ) :
    starlikeFunctional w (fun k ↦ w ^ (2 * k.1)) airyI2W1
      integrableOn_pow_mul_airyI2W1 (X ^ (3 * n)) = 0 := by
  simp [airyI2_u1_moment_eval hw3 hwsum, show ¬ 3 ∣ 3 * n + 2 by omega]
/-- `(3n + 1)`-th moment of `u₁`: `(u₁)(X^(3n+1)) = (3n+1)! / (3^n n!)`. -/
theorem airyI2_u1_moment_three_mul_add_one {w : ℂ} (hw3 : w ^ 3 = 1) (hwsum : 1 + w + w ^ 2 = 0)
    (n : ℕ) : starlikeFunctional w (fun k ↦ w ^ (2 * k.1)) airyI2W1 integrableOn_pow_mul_airyI2W1
      (X ^ (3 * n + 1)) = (((3 * n + 1)! : ℂ) / ((3 : ℂ) ^ n * (n ! : ℂ))) := by
  rw [airyI2_u1_moment_eval hw3 hwsum]; simp only [show 3 ∣ 3 * n + 1 + 2 from ⟨n + 1, by omega⟩,
    ↓reduceIte, Real.integral_Ioi_pow_three_mul_add_one_mul_deriv_airyAi n]
  push_cast; rw [neg_neg]; exact three_mul_factorial_div_three_pow _ _
/-- `(3n + 2)`-th moment of `u₁` vanishes. -/
theorem airyI2_u1_moment_three_mul_add_two {w : ℂ} (hw3 : w ^ 3 = 1) (hwsum : 1 + w + w ^ 2 = 0)
    (n : ℕ) : starlikeFunctional w (fun k ↦ w ^ (2 * k.1)) airyI2W1
      integrableOn_pow_mul_airyI2W1 (X ^ (3 * n + 2)) = 0 := by
  simp [airyI2_u1_moment_eval hw3 hwsum, show ¬ 3 ∣ 3 * n + 4 by omega]
/-- Canonical non-vacuity instantiation of starlike Airy 2-orthogonality at `exp(2πi/3)`. -/
theorem airyI2_isDOrthogonal_exp : let w : ℂ := Complex.exp (2 * Real.pi * Complex.I / 3)
    let u₀ := starlikeFunctional w (fun _ ↦ 1) airyI2W0 integrableOn_pow_mul_airyI2W0
    let u₁ := starlikeFunctional w (fun k ↦ w ^ (2 * k.1)) airyI2W1
      integrableOn_pow_mul_airyI2W1
    IsDOrthogonal 2 (polySeq (0 : ℂ) 0 0 0 1) ![u₀, u₁] := by
  have hp : IsPrimitiveRoot (Complex.exp (2 * Real.pi * Complex.I / 3)) 3 := by
    simpa using Complex.isPrimitiveRoot_exp 3 (by norm_num)
  exact airyI2_isDOrthogonal hp.pow_eq_one ((mul_eq_zero.mp (by
    linear_combination hp.pow_eq_one)).resolve_left (sub_ne_zero.mpr (hp.ne_one (by norm_num))))
/-- Rescaled primary starlike Airy weight `w₀(t) = 3^(2/3) Ai(3^(2/3) t)` for `γ = 1 / 9`. -/
@[expose] def airyI3W0 (t : ℝ) : ℂ :=
  (((3 : ℝ) ^ (2 / 3 : ℝ) * Real.airyAi ((3 : ℝ) ^ (2 / 3 : ℝ) * t) : ℝ) : ℂ)
/-- Definitional unfolding of `airyI3W0`. -/
theorem airyI3W0_def (t : ℝ) : airyI3W0 t =
    (((3 : ℝ) ^ (2 / 3 : ℝ) * Real.airyAi ((3 : ℝ) ^ (2 / 3 : ℝ) * t) : ℝ) : ℂ) := rfl
/-- Rescaled secondary starlike Airy weight `w₁(t) = -3^(4/3) Ai'(3^(2/3) t)` for `γ = 1 / 9`. -/
@[expose] def airyI3W1 (t : ℝ) : ℂ :=
  -(((3 : ℝ) ^ (4 / 3 : ℝ) * deriv Real.airyAi ((3 : ℝ) ^ (2 / 3 : ℝ) * t) : ℝ) : ℂ)
/-- Definitional unfolding of `airyI3W1`. -/
theorem airyI3W1_def (t : ℝ) : airyI3W1 t =
    -(((3 : ℝ) ^ (4 / 3 : ℝ) * deriv Real.airyAi ((3 : ℝ) ^ (2 / 3 : ℝ) * t) : ℝ) : ℂ) := rfl
/-- Integrability on `(0, ∞)` of complex monomial moments against `airyI3W0`. -/
theorem integrableOn_pow_mul_airyI3W0 (n : ℕ) :
    IntegrableOn (fun t : ℝ ↦ (t : ℂ) ^ n * airyI3W0 t) (Ioi 0) :=
  (scaled_ofReal_Ioi_props ((3 : ℝ) ^ (2 / 3 : ℝ)) ((3 : ℝ) ^ (2 / 3 : ℝ)) (by positivity) n
    (Real.integrableOn_pow_mul_airyAi_Ioi n) (tendsto_pow_mul_airyAi_atTop n)).1
/-- Integrability on `(0, ∞)` of complex monomial moments against `airyI3W1`. -/
theorem integrableOn_pow_mul_airyI3W1 (n : ℕ) :
    IntegrableOn (fun t : ℝ ↦ (t : ℂ) ^ n * airyI3W1 t) (Ioi 0) :=
  integrableOn_neg_scaled_ofReal_Ioi ((3 : ℝ) ^ (4 / 3 : ℝ)) ((3 : ℝ) ^ (2 / 3 : ℝ))
    (by positivity) n (Real.integrableOn_pow_mul_deriv_airyAi_Ioi n)
    (tendsto_pow_mul_deriv_airyAi_atTop n)
/-- Identification of the rescaled starlike Airy functionals with `dualSeq ... (1 / 9)`. -/
theorem airyI3_eq_dualSeq {w : ℂ} (hw3 : w ^ 3 = 1) (hwsum : 1 + w + w ^ 2 = 0) :
    let u₀ := starlikeFunctional w (fun _ ↦ 1) airyI3W0 integrableOn_pow_mul_airyI3W0
    let u₁ := starlikeFunctional w (fun k ↦ w ^ (2 * k.1)) airyI3W1
      integrableOn_pow_mul_airyI3W1
    u₀ = dualSeq 0 0 0 0 (1 / 9) 0 ∧ u₁ = dualSeq 0 0 0 0 (1 / 9) 1 := by
  have h := starlike_scaled_airy_eq_dualSeq hw3 hwsum (c := (3 : ℝ) ^ (2 / 3 : ℝ)) (γ := 1 / 9)
    (by positivity) (by norm_num) (by
      rw [← Real.rpow_natCast ((3 : ℝ) ^ (2 / 3 : ℝ)) 3, ← Real.rpow_mul (by norm_num),
        show (2 / 3 : ℝ) * (3 : ℕ) = (2 : ℕ) by norm_num, Real.rpow_natCast]; norm_num)
    (fun _ ↦ rfl) (fun t ↦ by
      rw [airyI3W1_def, ← Real.rpow_natCast ((3 : ℝ) ^ (2 / 3 : ℝ)) 2,
        ← Real.rpow_mul (by norm_num)]; congr 4; norm_num)
    integrableOn_pow_mul_airyI3W0 integrableOn_pow_mul_airyI3W1
  rw [show (((1 / 9 : ℝ) : ℂ)) = (1 / 9 : ℂ) by norm_num] at h; exact h
/-- `polySeq 0 0 0 0 (1 / 9)` over `ℂ` is 2-orthogonal for the rescaled Airy functionals. -/
theorem airyI3_isDOrthogonal {w : ℂ} (hw3 : w ^ 3 = 1) (hwsum : 1 + w + w ^ 2 = 0) :
    let u₀ := starlikeFunctional w (fun _ ↦ 1) airyI3W0 integrableOn_pow_mul_airyI3W0
    let u₁ := starlikeFunctional w (fun k ↦ w ^ (2 * k.1)) airyI3W1
      integrableOn_pow_mul_airyI3W1
    IsDOrthogonal 2 (polySeq (0 : ℂ) 0 0 0 (1 / 9)) ![u₀, u₁] :=
  let ⟨h0, h1⟩ := airyI3_eq_dualSeq hw3 hwsum
  isDOrthogonal_of_eq_dualSeq h0 h1 fun _ hk ↦ gammaCoeff_zero_ne_zero _ (by norm_num) hk
/-- Monic Bateman polynomial `B̂_n^{α,β}(x) = (-1)^n (1+α)_n (1+β)_n ₁F₂(-n; 1+α, 1+β; x)`. -/
@[expose] def monicBatemanPoly {K : Type*} [CommRing K] (α β : K) (n : ℕ) : K[X] :=
  ∑ k ∈ Finset.range (n + 1), C ((-1 : K) ^ (n - k) * (n.choose k : K) *
    (∏ j ∈ Finset.Ico k n, (α + (j : K) + 1)) * (∏ j ∈ Finset.Ico k n, (β + (j : K) + 1))) * X ^ k
/-- Definitional unfolding of `monicBatemanPoly`. -/
theorem monicBatemanPoly_def {K : Type*} [CommRing K] (α β : K) (n : ℕ) : monicBatemanPoly α β n =
    ∑ k ∈ Finset.range (n + 1), C ((-1 : K) ^ (n - k) * (n.choose k : K) *
      (∏ j ∈ Finset.Ico k n, (α + (j : K) + 1)) * (∏ j ∈ Finset.Ico k n, (β + (j : K) + 1))) *
      X ^ k := rfl
/-- Degree-zero Bateman polynomial `B̂_0^{α,β} = 1`. -/
@[simp] theorem monicBatemanPoly_zero {K : Type*} [CommRing K] (α β : K) :
    monicBatemanPoly α β 0 = 1 := by simp [monicBatemanPoly]
/-- Parameter symmetry `B̂_n^{α,β} = B̂_n^{β,α}`. -/
theorem monicBatemanPoly_comm {K : Type*} [CommRing K] (α β : K) (n : ℕ) :
    monicBatemanPoly α β n = monicBatemanPoly β α n := Finset.sum_congr rfl fun k _ ↦ by ring
private lemma coeff_monicBatemanPoly {K : Type*} [CommRing K] (α β : K) (n k : ℕ) :
    (monicBatemanPoly α β n).coeff k = if k ≤ n then (-1 : K) ^ (n - k) * (n.choose k : K) *
      (∏ j ∈ Finset.Ico k n, (α + (j : K) + 1)) * (∏ j ∈ Finset.Ico k n, (β + (j : K) + 1))
      else 0 := by
  rw [monicBatemanPoly_def, finsetSum_coeff]
  simp only [coeff_C_mul_X_pow, Finset.sum_ite_eq, Finset.mem_range, Nat.lt_succ_iff]
/-- Every `monicBatemanPoly α β` forms a monic degree-graded sequence. -/
theorem isMonicDegSeq_monicBatemanPoly {K : Type*} [CommRing K] [Nontrivial K] (α β : K) :
    IsMonicDegSeq (monicBatemanPoly α β) := fun n ↦ by
  rw [monicBatemanPoly_def, Finset.sum_range_succ]; simp only [Nat.sub_self, pow_zero,
    Nat.choose_self, Nat.cast_one, Finset.Ico_self, Finset.prod_empty, mul_one, C_1, one_mul]
  have hdeg : (∑ k ∈ Finset.range n, C ((-1 : K) ^ (n - k) * (n.choose k : K) *
      (∏ j ∈ Finset.Ico k n, (α + (j : K) + 1)) *
      (∏ j ∈ Finset.Ico k n, (β + (j : K) + 1))) * X ^ k).degree < (X ^ n : K[X]).degree := by
    rw [degree_X_pow]; refine (degree_sum_le _ _).trans_lt ((Finset.sup_lt_iff
      (WithBot.bot_lt_coe n)).mpr fun k hk ↦ (degree_C_mul_X_pow_le _ _).trans_lt
      (WithBot.coe_lt_coe.mpr (Finset.mem_range.mp hk)))
  exact ⟨(monic_X_pow n).add_of_right hdeg,
    by rw [natDegree_add_eq_right_of_degree_lt hdeg, natDegree_X_pow]⟩
private lemma prod_Ico_add_one {K : Type*} [CommRing K] (α : K) (k n : ℕ) :
    (∏ j ∈ Finset.Ico k n, (α + 1 + (j : K) + 1)) = ∏ j ∈ Finset.Ico (k + 1) (n + 1),
      (α + (j : K) + 1) := by
  rw [← Finset.prod_Ico_add' (fun j : ℕ ↦ α + (j : K) + 1) k n 1]
  exact Finset.prod_congr rfl fun j _ ↦ by push_cast; ring
/-- First Pascal shift `B̂_{n+1}^{α,β} = X * B̂_n^{α+1,β+1} - (α+n+1)(β+n+1) B̂_n^{α,β}`. -/
theorem monicBatemanPoly_succ_eq {K : Type*} [CommRing K] (α β : K) (n : ℕ) :
    monicBatemanPoly α β (n + 1) = X * monicBatemanPoly (α + 1) (β + 1) n -
      C ((α + (n : K) + 1) * (β + (n : K) + 1)) * monicBatemanPoly α β n := by
  ext k; rw [coeff_sub, coeff_C_mul, coeff_monicBatemanPoly, coeff_monicBatemanPoly]; cases k with
  | zero => simp only [mul_comm X _, coeff_mul_X_zero, zero_sub, Nat.zero_le, ↓reduceIte,
      Nat.sub_zero, Nat.choose_zero_right, Nat.cast_one, Finset.prod_Ico_succ_top (Nat.zero_le n),
      pow_succ']; ring
  | succ m =>
    rw [coeff_X_mul, coeff_monicBatemanPoly]; rcases lt_trichotomy m n with hlt | rfl | hgt
    · have hm1n : m + 1 ≤ n := Nat.succ_le_of_lt hlt
      simp only [Nat.succ_le_succ hlt.le, hlt.le, hm1n, ↓reduceIte, prod_Ico_add_one]
      rw [Finset.prod_Ico_succ_top hm1n, Finset.prod_Ico_succ_top hm1n,
        show (-1 : K) ^ (n + 1 - (m + 1)) = (-1 : K) ^ (n - m) by congr 1; omega,
        show (-1 : K) ^ (n - m) = -((-1 : K) ^ (n - (m + 1))) by
          rw [show n - m = (n - (m + 1)) + 1 by omega, pow_succ']; ring,
        show ((n + 1).choose (m + 1) : K) = (n.choose m : K) + (n.choose (m + 1) : K) by
          rw [← Nat.cast_add, Nat.choose_succ_succ]]; ring
    · simp [Nat.choose_self]
    · simp [show ¬ m + 1 ≤ n + 1 by omega, show ¬ m ≤ n by omega, show ¬ m + 1 ≤ n by omega]
/-- Second Pascal shift `B̂_{n+1}^{α+1,β} = B̂_{n+1}^{α,β} - (n+1)(β+n+1) B̂_n^{α+1,β}`. -/
theorem monicBatemanPoly_shift_left {K : Type*} [CommRing K] (α β : K) (n : ℕ) :
    monicBatemanPoly (α + 1) β (n + 1) = monicBatemanPoly α β (n + 1) -
      C (((n : K) + 1) * (β + (n : K) + 1)) * monicBatemanPoly (α + 1) β n := by
  ext k; rw [coeff_sub, coeff_C_mul, coeff_monicBatemanPoly, coeff_monicBatemanPoly,
    coeff_monicBatemanPoly]; rcases lt_trichotomy k (n + 1) with hk | rfl | hk
  · have hkn : k ≤ n := Nat.lt_succ_iff.mp hk
    have hc := (Finset.prod_Ico_consecutive (fun j : ℕ ↦ α + (j : K) + 1)
      (by omega : k ≤ k + 1) (by omega : k + 1 ≤ n + 1)).symm
    rw [Nat.Ico_succ_singleton, Finset.prod_singleton] at hc
    have hch := congrArg (Nat.cast (R := K)) (Nat.choose_mul_succ_eq n k)
    rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_add, Nat.cast_one, Nat.cast_sub hk.le,
      Nat.cast_add, Nat.cast_one] at hch; simp only [hkn, hk.le, ↓reduceIte, prod_Ico_add_one]
    rw [Finset.prod_Ico_succ_top (by omega : k + 1 ≤ n + 1),
      show α + ((n + 1 : ℕ) : K) + 1 = α + (n : K) + 2 by push_cast; ring,
      Finset.prod_Ico_succ_top hkn, hc, show (-1 : K) ^ (n + 1 - k) = -((-1 : K) ^ (n - k)) by
        rw [show n + 1 - k = (n - k) + 1 by omega, pow_succ']; ring]
    linear_combination (-1 : K) ^ (n - k) * (∏ j ∈ Finset.Ico (k + 1) (n + 1),
      (α + (j : K) + 1)) * (∏ j ∈ Finset.Ico k n, (β + (j : K) + 1)) * (β + (n : K) + 1) * hch
  · simp [Nat.choose_self]
  · simp [show ¬ k ≤ n + 1 by omega, show ¬ k ≤ n by omega]
private lemma bateman_step {K : Type*} [CommRing K] (a b : K) (n : ℕ) :
    monicBatemanPoly b (a + 1) (n + 1) = monicBatemanPoly a b (n + 1) -
      C (((n : K) + 1) * (b + (n : K) + 1)) * monicBatemanPoly b (a + 1) n := by
  simpa only [monicBatemanPoly_comm (a + 1) b] using monicBatemanPoly_shift_left a b n
private lemma polySeq_airyI3_add_three {K : Type*} [Field K] [CharZero K] (m : ℕ) :
    polySeq (0 : K) 0 0 0 (1 / 9) (m + 3) = X * polySeq (0 : K) 0 0 0 (1 / 9) (m + 2) -
      C (((m : K) + 2) * ((m : K) + 1) / 9) * polySeq (0 : K) 0 0 0 (1 / 9) m := by
  rw [polySeq_add_three, show betaCoeff (0 : K) 0 0 (m + 2) = 0 by simp [betaCoeff_def],
    show alphaCoeff (0 : K) 0 0 (m + 2) = 0 by simp, show gammaCoeff (0 : K) 0 0 (1 / 9 : K)
      (m + 1) = ((m : K) + 2) * ((m : K) + 1) / 9 by rw [gammaCoeff_succ]; ring,
    map_zero, sub_zero, zero_mul, sub_zero]
private lemma polySeq_airyI3_step {K : Type*} [Field K] [CharZero K] (a b : K) (n r : ℕ)
    (hr : (((3 * n + r : ℕ) : K) + 2) * (((3 * n + r : ℕ) : K) + 1) / 9 =
      ((n : K) + 1) * (b + (n : K) + 1))
    (ih_prev : polySeq (0 : K) 0 0 0 (1 / 9) (3 * (n + 1) + (r - 1)) =
      X ^ (r - 1) * (monicBatemanPoly a b (n + 1)).comp (X ^ 3))
    (ih_old : polySeq (0 : K) 0 0 0 (1 / 9) (3 * n + r) =
      X ^ r * (monicBatemanPoly b (a + 1) n).comp (X ^ 3)) (hr1 : 1 ≤ r) :
    polySeq (0 : K) 0 0 0 (1 / 9) (3 * (n + 1) + r) =
      X ^ r * (monicBatemanPoly b (a + 1) (n + 1)).comp (X ^ 3) := by
  rw [show 3 * (n + 1) + r = (3 * n + r) + 3 by omega, polySeq_airyI3_add_three,
    show 3 * n + r + 2 = 3 * (n + 1) + (r - 1) by omega, ih_prev, ih_old, hr, bateman_step a b n,
    sub_comp, mul_comp, C_comp, ← mul_assoc, ← pow_succ', Nat.sub_add_cancel hr1]; ring
private lemma polySeq_airyI3_decomp {K : Type*} [Field K] [CharZero K] (n : ℕ) :
    (polySeq (0 : K) 0 0 0 (1 / 9) (3 * n) =
      (monicBatemanPoly (-2 / 3 : K) (-1 / 3) n).comp (X ^ 3)) ∧
    (polySeq (0 : K) 0 0 0 (1 / 9) (3 * n + 1) =
      X * (monicBatemanPoly (-1 / 3 : K) (1 / 3) n).comp (X ^ 3)) ∧
    (polySeq (0 : K) 0 0 0 (1 / 9) (3 * n + 2) =
      X ^ 2 * (monicBatemanPoly (1 / 3 : K) (2 / 3) n).comp (X ^ 3)) := by
  have h13 : (-2 / 3 : K) + 1 = 1 / 3 := by norm_num
  have h23 : (-1 / 3 : K) + 1 = 2 / 3 := by norm_num
  have hgid : ∀ m : ℕ, (((m : K) + 2) * ((m : K) + 1) / 9) =
      ((m + 2 : K) / 3) * ((m + 1 : K) / 3) := fun m ↦ by field_simp; ring
  induction n with
  | zero => simp [polySeq_zero, polySeq_one, polySeq_two, betaCoeff_def]; ring
  | succ n ih =>
    rcases ih with ⟨ih0, ih1, ih2⟩
    have h3 : polySeq (0 : K) 0 0 0 (1 / 9) (3 * (n + 1)) =
        (monicBatemanPoly (-2 / 3 : K) (-1 / 3) (n + 1)).comp (X ^ 3) := by
      rw [show 3 * (n + 1) = 3 * n + 3 by omega, polySeq_airyI3_add_three, ih2, ih0, hgid,
        monicBatemanPoly_succ_eq (-2 / 3 : K) (-1 / 3) n, sub_comp, mul_comp, mul_comp, X_comp,
        C_comp, h13, h23]; push_cast; ring
    have h4 : polySeq (0 : K) 0 0 0 (1 / 9) (3 * (n + 1) + 1) =
        X * (monicBatemanPoly (-1 / 3 : K) (1 / 3) (n + 1)).comp (X ^ 3) := by
      simpa only [pow_one, h13] using polySeq_airyI3_step (-2 / 3 : K) (-1 / 3) n 1
        (by rw [hgid]; push_cast; ring) (by simpa using h3)
        (h13 ▸ by simpa only [pow_one] using ih1) le_rfl
    have h5 := polySeq_airyI3_step (-1 / 3 : K) (1 / 3) n 2 (by rw [hgid]; push_cast; ring)
      (by change _ = X ^ 1 * _; simpa only [pow_one] using h4) (h23 ▸ ih2) (by decide)
    exact ⟨h3, h4, h23 ▸ h5⟩
/-- Cubic decomposition at index `3n`: `P_{3n}(x) = B̂_n^{-2/3, -1/3}(x^3)`. -/
theorem polySeq_airyI3_three_mul {K : Type*} [Field K] [CharZero K] (n : ℕ) :
    polySeq (0 : K) 0 0 0 (1 / 9) (3 * n) =
      (monicBatemanPoly (-2 / 3 : K) (-1 / 3) n).comp (X ^ 3) := (polySeq_airyI3_decomp n).1
/-- Cubic decomposition at index `3n + 1`: `P_{3n+1}(x) = x * B̂_n^{-1/3, 1/3}(x^3)`. -/
theorem polySeq_airyI3_three_mul_add_one {K : Type*} [Field K] [CharZero K] (n : ℕ) :
    polySeq (0 : K) 0 0 0 (1 / 9) (3 * n + 1) =
      X * (monicBatemanPoly (-1 / 3 : K) (1 / 3) n).comp (X ^ 3) := (polySeq_airyI3_decomp n).2.1
/-- Cubic decomposition at index `3n + 2`: `P_{3n+2}(x) = x^2 * B̂_n^{1/3, 2/3}(x^3)`. -/
theorem polySeq_airyI3_three_mul_add_two {K : Type*} [Field K] [CharZero K] (n : ℕ) :
    polySeq (0 : K) 0 0 0 (1 / 9) (3 * n + 2) = X ^ 2 *
      (monicBatemanPoly (1 / 3 : K) (2 / 3) n).comp (X ^ 3) := (polySeq_airyI3_decomp n).2.2
end StarlikeAiryCases

section TwoVarAiry
/-- Two-variable scaled Airy function `Ai(x, τ) = (3τ)^(-1/3) Ai((3τ)^(-1/3) x)` ((2.7)). -/
@[expose] def twoVarAiry (x τ : ℝ) : ℝ :=
  (3 * τ) ^ (-(1 / 3 : ℝ)) * Real.airyAi ((3 * τ) ^ (-(1 / 3 : ℝ)) * x)
/-- Definitional unfolding of `twoVarAiry`. -/
theorem twoVarAiry_def (x τ : ℝ) : twoVarAiry x τ =
    (3 * τ) ^ (-(1 / 3 : ℝ)) * Real.airyAi ((3 * τ) ^ (-(1 / 3 : ℝ)) * x) := rfl
/-- Scaled Airy ODE `3τ ∂_x² Ai(x, τ) - x Ai(x, τ) = 0` for `τ > 0` ((2.6)–(2.7)). -/
theorem twoVarAiry_ode {τ : ℝ} (hτ : 0 < τ) (x : ℝ) :
    3 * τ * deriv (fun y ↦ deriv (fun z ↦ twoVarAiry z τ) y) x - x * twoVarAiry x τ = 0 := by
  let c : ℝ := (3 * τ) ^ (-(1 / 3 : ℝ))
  have hc3 : c ^ 3 = (3 * τ)⁻¹ := by
    dsimp [c]
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity),
      show -(1 / 3 : ℝ) * (3 : ℕ) = -1 by norm_num, Real.rpow_neg_one]
  have hd1 : (fun y : ℝ ↦ deriv (fun z ↦ twoVarAiry z τ) y) =
      fun y ↦ c ^ 2 * deriv Real.airyAi (c * y) := funext fun y ↦ by
    have hs : HasDerivAt (fun z : ℝ ↦ c * z) c y := by simpa using (hasDerivAt_id y).const_mul c
    have hd := ((hasDerivAt_airyAi_comp hs).const_mul c).deriv
    change deriv (fun z ↦ c * Real.airyAi (c * z)) y = _ at hd
    rw [show (fun z ↦ twoVarAiry z τ) = fun z ↦ c * Real.airyAi (c * z) from rfl, hd]; ring
  have hd2 : deriv (fun y ↦ deriv (fun z ↦ twoVarAiry z τ) y) x =
      c ^ 3 * (c * x) * Real.airyAi (c * x) := by
    rw [hd1]
    have hs : HasDerivAt (fun y : ℝ ↦ c * y) c x := by simpa using (hasDerivAt_id x).const_mul c
    rw [((hasDerivAt_deriv_airyAi_comp hs).const_mul (c ^ 2)).deriv]; ring
  rw [hd2, twoVarAiry_def]
  have h1 : 3 * τ * (c ^ 3 * (c * x) * Real.airyAi (c * x)) = x * (c * Real.airyAi (c * x)) := by
    rw [hc3]; field_simp [hτ.ne']
  exact sub_eq_zero.mpr h1
end TwoVarAiry

end Papers.arxiv_2212_11949
end
