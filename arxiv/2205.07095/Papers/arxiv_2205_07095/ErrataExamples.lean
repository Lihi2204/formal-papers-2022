module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: A. L. Rebenko, "Virial Expansions for
   Correlation Functions in Canonical Ensemble", arXiv:2205.07095 (v1),
   https://arxiv.org/abs/2205.07095v1. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2205_07095.VirialRecurrence
public import Papers.arxiv_2205_07095.BiconnectedDiagrams

import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Gaussian.FourierTransform
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Cross-Module Synthesis, Euclidean Instantiations, and Errata Counterexamples

Synthesizes `VirialRecurrence` with `BiconnectedDiagrams`, provides Euclidean instantiations on
`EuclideanSpace ℝ (Fin d)` (`1 ≤ d`), and constructs compiling counterexamples on
`EuclideanSpace ℝ (Fin 1)` (using `Λ₃`, `Λ₃_def`, and `erratumStPotential`) for every
discrepancy in `README.md#formalization-notes`, under standard Lean axioms.
-/

@[expose] public section
noncomputable section

namespace Papers.arxiv_2205_07095

open Filter Finset Function MeasureTheory ProbabilityTheory Set WithLp
open scoped ENNReal NNReal Real Topology

private lemma dist_euclidean_fin_one (x y : EuclideanSpace ℝ (Fin 1)) : dist x y = |x 0 - y 0| := by
  rw [EuclideanSpace.dist_eq, Fintype.sum_unique, Fin.default_eq_zero, Real.dist_eq,
    Real.sqrt_sq_eq_abs, abs_abs]

private lemma ne_of_coord_zero_ne {x y : EuclideanSpace ℝ (Fin 1)} (h : x 0 ≠ y 0) : x ≠ y :=
  fun heq ↦ h (congrArg (fun z : EuclideanSpace ℝ (Fin 1) ↦ z 0) heq)

private lemma measure_pi_fin_zero_univ {S : Type*} [MeasurableSpace S] (σ : Measure S) :
    (Measure.pi fun _ : Fin 0 ↦ σ) Set.univ = 1 := by
  simp [@Measure.pi_univ (Fin 0) (fun _ ↦ S) _ _ (fun _ ↦ σ) (fun i ↦ i.elim0)]

/-! ### 1. Cross-module synthesis and intended-domain instantiations -/

/-- The rooted biconnected graphical kernel `virialGraphKernel Φ β ϱ` solves the nonlinear virial
recurrence relation `SatisfiesVirialRecurrence Φ β ϱ` for every symmetric pair potential `Φ`. -/
theorem satisfiesVirialRecurrence_virialGraphKernel {S : Type*} [DecidableEq S]
    {Φ : S → S → WithTop ℝ} (hΦ : IsSymmetricPotential Φ) (β ϱ : ℝ) :
    SatisfiesVirialRecurrence Φ β ϱ (virialGraphKernel Φ β ϱ) := by
  rw [satisfiesVirialRecurrence_iff]
  exact ⟨virialGraphKernel_empty_empty Φ β ϱ,
    fun _ hγ ↦ virialGraphKernel_empty_left_of_ne_empty Φ β ϱ hγ,
    fun _ _ hnd ↦ virialGraphKernel_of_not_disjoint Φ β ϱ hnd,
    fun _ _ hdisj _ hx₁ ↦ virialGraphKernel_recurrence hΦ β ϱ hdisj hx₁⟩

/-- Uniqueness bridge: any kernel solving `SatisfiesVirialRecurrence Φ β ϱ T` agrees everywhere
with the rooted biconnected graphical kernel `virialGraphKernel Φ β ϱ`. -/
theorem eq_virialGraphKernel_of_satisfiesVirialRecurrence {S : Type*} [DecidableEq S]
    {Φ : S → S → WithTop ℝ} (hΦ : IsSymmetricPotential Φ) {β ϱ : ℝ}
    {T : Finset S → Finset S → ℝ} (hT : SatisfiesVirialRecurrence Φ β ϱ T) :
    T = virialGraphKernel Φ β ϱ :=
  eq_of_satisfiesVirialRecurrence hT (satisfiesVirialRecurrence_virialGraphKernel hΦ β ϱ)

/-- **Graphical Kirkwood–Salsburg solution theorem**: under the `j ≡ 1` integrability,
summability, and normalization assumptions, `virialAnsatz σ (virialGraphKernel Φ β ϱ) (fun _ ↦ 1)`
solves the thermodynamic-limit nonlinear canonical Kirkwood–Salsburg system `SatisfiesCanonicalKS`.
-/
theorem virialAnsatz_virialGraphKernel_satisfies_canonicalKS {S : Type*} [MeasurableSpace S]
    [MeasurableEq S] [DecidableEq S] (σ : Measure S) [SigmaFinite σ] [NullSingletonClass σ]
    {Φ : S → S → WithTop ℝ} (hΦ : IsSymmetricPotential Φ) (β ϱ : ℝ) (x₀ : S)
    (hQ_ne : canonicalNormQ σ Φ β x₀
      (virialAnsatz σ (virialGraphKernel Φ β ϱ) (fun _ ↦ 1)) ≠ 0)
    (hQ_const : ∀ x : S, canonicalNormQ σ Φ β x
      (virialAnsatz σ (virialGraphKernel Φ β ϱ) (fun _ ↦ 1)) =
      canonicalNormQ σ Φ β x₀ (virialAnsatz σ (virialGraphKernel Φ β ϱ) (fun _ ↦ 1)))
    (hintQ : ∀ x₁ : S, ∀ k m : ℕ, Integrable (fun z : (Fin k → S) × (Fin m → S) ↦
      mayerK Φ β x₁ (Finset.univ.image z.1) *
        virialGraphKernel Φ β ϱ (Finset.univ.image z.1) (Finset.univ.image z.2))
      ((Measure.pi fun _ : Fin k ↦ σ).prod (Measure.pi fun _ : Fin m ↦ σ)))
    (hsumQ : ∀ x₁ : S, Summable fun p : ℕ × ℕ ↦ (1 / ((p.1.factorial : ℝ) * (p.2.factorial : ℝ)))
      * ∫ z : (Fin p.1 → S) × (Fin p.2 → S), |mayerK Φ β x₁ (Finset.univ.image z.1) *
        virialGraphKernel Φ β ϱ (Finset.univ.image z.1) (Finset.univ.image z.2)|
        ∂((Measure.pi fun _ : Fin p.1 ↦ σ).prod (Measure.pi fun _ : Fin p.2 ↦ σ)))
    (hintMul : ∀ η : Finset S, ∀ x₁ ∈ η, ∀ k m : ℕ, Integrable
      (fun z : (Fin k → S) × (Fin m → S) ↦ virialNormPsi1 Φ β x₁ (virialGraphKernel Φ β ϱ)
        (Finset.univ.image z.1) * virialGraphKernel Φ β ϱ η (Finset.univ.image z.2))
      ((Measure.pi fun _ : Fin k ↦ σ).prod (Measure.pi fun _ : Fin m ↦ σ)))
    (hsumMul : ∀ η : Finset S, ∀ x₁ ∈ η, Summable fun p : ℕ × ℕ ↦ (1 / ((p.1.factorial : ℝ) *
      (p.2.factorial : ℝ))) * ∫ z : (Fin p.1 → S) × (Fin p.2 → S), |virialNormPsi1 Φ β x₁
        (virialGraphKernel Φ β ϱ) (Finset.univ.image z.1) * virialGraphKernel Φ β ϱ η
        (Finset.univ.image z.2)| ∂((Measure.pi fun _ : Fin p.1 ↦ σ).prod
        (Measure.pi fun _ : Fin p.2 ↦ σ)))
    (hintRHS : ∀ η : Finset S, ∀ x₁ ∈ η, ∀ k m : ℕ, Integrable
      (fun z : (Fin k → S) × (Fin m → S) ↦ mayerK Φ β x₁ (Finset.univ.image z.1) *
        virialGraphKernel Φ β ϱ (η.erase x₁ ∪ Finset.univ.image z.1) (Finset.univ.image z.2))
      ((Measure.pi fun _ : Fin k ↦ σ).prod (Measure.pi fun _ : Fin m ↦ σ)))
    (hsumRHS : ∀ η : Finset S, ∀ x₁ ∈ η, Summable fun p : ℕ × ℕ ↦ (1 / ((p.1.factorial : ℝ) *
      (p.2.factorial : ℝ))) * ∫ z : (Fin p.1 → S) × (Fin p.2 → S), |mayerK Φ β x₁
        (Finset.univ.image z.1) * virialGraphKernel Φ β ϱ
        (η.erase x₁ ∪ Finset.univ.image z.1) (Finset.univ.image z.2)|
      ∂((Measure.pi fun _ : Fin p.1 ↦ σ).prod (Measure.pi fun _ : Fin p.2 ↦ σ))) :
    SatisfiesCanonicalKS σ Φ β ϱ x₀
      (virialAnsatz σ (virialGraphKernel Φ β ϱ) (fun _ ↦ 1)) :=
  virialAnsatz_one_satisfies_canonicalKS σ Φ β ϱ x₀ (virialGraphKernel Φ β ϱ)
    (satisfiesVirialRecurrence_virialGraphKernel hΦ β ϱ) hQ_ne hQ_const hintQ hsumQ hintMul
    hsumMul hintRHS hsumRHS

/-- Ideal-gas evaluation of the graphical virial kernel: `virialGraphKernel 0 β ϱ η γ` equals
`ϱ ^ |η|` for `γ = ∅` and `0` otherwise. -/
theorem virialGraphKernel_zero_potential {S : Type*} [DecidableEq S] (β ϱ : ℝ)
    (η γ : Finset S) :
    virialGraphKernel (0 : S → S → WithTop ℝ) β ϱ η γ = if γ = ∅ then ϱ ^ η.card else 0 :=
  congrFun (congrFun (eq_virialGraphKernel_of_satisfiesVirialRecurrence
    (isSymmetricPotential_iff.mpr fun _ _ ↦ rfl)
    (satisfiesVirialRecurrence_zero_potential (S := S) β ϱ)).symm η) γ

/-- Ideal-gas (`Φ = 0`) virial ansatz evaluation `virialAnsatz σ (virialGraphKernel 0 β ϱ) 1 η =
ϱ ^ |η|`. -/
theorem virialAnsatz_virialGraphKernel_zero {S : Type*} [MeasurableSpace S] [DecidableEq S]
    (σ : Measure S) (β ϱ : ℝ) (η : Finset S) :
    virialAnsatz σ (virialGraphKernel (0 : S → S → WithTop ℝ) β ϱ) (fun _ ↦ 1) η =
      ϱ ^ η.card := by
  rw [virialAnsatz_one]
  have hfn : virialGraphKernel (0 : S → S → WithTop ℝ) β ϱ η =
      fun γ ↦ ϱ ^ η.card * ruelleOne γ := by
    ext γ; rw [virialGraphKernel_zero_potential]; by_cases hγ : γ = ∅ <;>
      simp [hγ, ruelleOne_of_ne_empty]
  rw [hfn, lebesguePoissonIntegral_const_mul, lebesguePoissonIntegral_ruelleOne, mul_one]

/-- Unconditional Euclidean ideal-gas instantiation (`EuclideanSpace ℝ (Fin d)`, `1 ≤ d`):
`virialAnsatz volume (virialGraphKernel 0 β ϱ) (fun _ ↦ 1)` evaluates to `ϱ ^ |η|` and solves
`SatisfiesCanonicalKS`. -/
theorem satisfiesCanonicalKS_virialGraphKernel_zero {d : ℕ} (hd : 1 ≤ d) (β ϱ : ℝ)
    (x₀ : EuclideanSpace ℝ (Fin d)) :
    (∀ η : Finset (EuclideanSpace ℝ (Fin d)),
      virialAnsatz (volume : Measure (EuclideanSpace ℝ (Fin d)))
        (virialGraphKernel 0 β ϱ) (fun _ ↦ 1) η = ϱ ^ η.card) ∧
    SatisfiesCanonicalKS (volume : Measure (EuclideanSpace ℝ (Fin d))) 0 β ϱ x₀
      (virialAnsatz volume (virialGraphKernel 0 β ϱ) (fun _ ↦ 1)) := by
  have := nullSingletonClass_euclidean_volume hd
  have hfn : virialAnsatz (volume : Measure (EuclideanSpace ℝ (Fin d)))
      (virialGraphKernel 0 β ϱ) (fun _ ↦ 1) = fun η ↦ ϱ ^ η.card :=
    funext (virialAnsatz_virialGraphKernel_zero volume β ϱ)
  exact ⟨fun η ↦ congrFun hfn η, hfn ▸ satisfiesCanonicalKS_zero_potential volume β ϱ x₀⟩

/-- Non-vanishing and vanishing evaluations of `virialGraphKernel (hardCorePotential 1 1) 1 ϱ` at
`m = 2, n = 1` on `EuclideanSpace ℝ (Fin 1)`. -/
theorem virialGraphKernel_hardCore_two_one (ϱ : ℝ) :
    virialGraphKernel (hardCorePotential 1 1) 1 ϱ
      {0, toLp 2 fun _ : Fin 1 ↦ (2 : ℝ)} {toLp 2 fun _ : Fin 1 ↦ (1 : ℝ)} = ϱ ^ 3 ∧
    virialGraphKernel (hardCorePotential 1 1) 1 ϱ
      {0, toLp 2 fun _ : Fin 1 ↦ (2 : ℝ)} {toLp 2 fun _ : Fin 1 ↦ (5 / 2 : ℝ)} = 0 := by
  let x₀ : EuclideanSpace ℝ (Fin 1) := 0; let x₂ : EuclideanSpace ℝ (Fin 1) := toLp 2 fun _ ↦ 2
  let y₁ : EuclideanSpace ℝ (Fin 1) := toLp 2 fun _ ↦ 1
  let y₂ : EuclideanSpace ℝ (Fin 1) := toLp 2 fun _ ↦ 5 / 2
  have hsymm := isSymmetricPotential_hardCorePotential 1 1
  have hd02 : ¬ dist x₀ x₂ ≤ 1 := by rw [dist_euclidean_fin_one]; norm_num [x₀, x₂]
  exact ⟨by
    change virialGraphKernel (hardCorePotential 1 1) 1 ϱ {x₀, x₂} {y₁} = ϱ ^ 3
    rw [virialGraphKernel_two_one hsymm 1 ϱ (ne_of_coord_zero_ne (by norm_num [x₀, x₂]))
      (ne_of_coord_zero_ne (by norm_num [x₀, y₁])) (ne_of_coord_zero_ne (by norm_num [x₂, y₁]))]
    simp [hardCorePotential_def, hd02,
      show dist x₀ y₁ ≤ 1 by rw [dist_euclidean_fin_one]; norm_num [x₀, y₁],
      show dist x₂ y₁ ≤ 1 by rw [dist_euclidean_fin_one]; norm_num [x₂, y₁]], by
    change virialGraphKernel (hardCorePotential 1 1) 1 ϱ {x₀, x₂} {y₂} = 0
    rw [virialGraphKernel_two_one hsymm 1 ϱ (ne_of_coord_zero_ne (by norm_num [x₀, x₂]))
      (ne_of_coord_zero_ne (by norm_num [x₀, y₂])) (ne_of_coord_zero_ne (by norm_num [x₂, y₂]))]
    simp [hardCorePotential_def, hd02,
      show ¬ dist x₀ y₂ ≤ 1 by rw [dist_euclidean_fin_one]; norm_num [x₀, y₂]]⟩

/-! ### 2. Erratum 1: Stability peeling constant (`-B` vs `-2B`) -/

/-- Radial pair potential `φ(r) = cos(r) exp(-r^2 / 100)` (`+∞` at `r = 0`) realizing the exact
`-2B` boundary of Ruelle's stability peeling inequality at `B = 1 / 2`. -/
def erratumStRadial (r : ℝ) : WithTop ℝ :=
  if r = 0 then ⊤ else ((Real.cos r * Real.exp (-(1 / 100 : ℝ) * r ^ 2) : ℝ) : WithTop ℝ)
theorem erratumStRadial_def (r : ℝ) : erratumStRadial r =
    if r = 0 then ⊤ else ((Real.cos r * Real.exp (-(1 / 100 : ℝ) * r ^ 2) : ℝ) : WithTop ℝ) := rfl
@[simp, grind =] theorem erratumStRadial_zero : erratumStRadial 0 = ⊤ := by
  simp [erratumStRadial_def]
theorem erratumStRadial_of_ne_zero {r : ℝ} (hr : r ≠ 0) :
    erratumStRadial r = ((Real.cos r * Real.exp (-(1 / 100 : ℝ) * r ^ 2) : ℝ) : WithTop ℝ) := by
  simp [erratumStRadial_def, hr]

/-- One-dimensional pair potential `erratumStPotential x y = erratumStRadial (dist x y)`. -/
def erratumStPotential : EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1) → WithTop ℝ :=
  radialPotential (d := 1) erratumStRadial
theorem erratumStPotential_def :
    erratumStPotential = radialPotential (d := 1) erratumStRadial := rfl
@[simp, grind =] theorem erratumStPotential_apply (x y : EuclideanSpace ℝ (Fin 1)) :
    erratumStPotential x y = erratumStRadial (dist x y) := by
  rw [erratumStPotential_def, radialPotential_apply]
theorem isSymmetricPotential_erratumStPotential : IsSymmetricPotential erratumStPotential :=
  isSymmetricPotential_radialPotential erratumStRadial

private lemma gaussian_cos_integral (t : ℝ) :
    ∫ v : ℝ, Real.exp (-25 * v ^ 2) * Real.cos (t * v) =
      Real.sqrt (Real.pi / 25) * Real.exp (-(1 / 100 : ℝ) * t ^ 2) := by
  have hint : Integrable (fun v : ℝ ↦
      Complex.exp (Complex.I * t * v) * Complex.exp (-25 * (v : ℂ) ^ 2)) := by
    convert integrable_cexp_quadratic (b := (25 : ℂ)) (by norm_num) (Complex.I * t) 0 using 1
    ext v; rw [← Complex.exp_add]; ring_nf
  have hlhs : ∫ v : ℝ, Real.exp (-25 * v ^ 2) * Real.cos (t * v) =
      (∫ v : ℝ, Complex.exp (Complex.I * t * v) * Complex.exp (-25 * (v : ℂ) ^ 2)).re := by
    rw [← Complex.reCLM_apply, ← Complex.reCLM.integral_comp_comm hint]; congr 1; ext v
    rw [Complex.reCLM_apply,
      show Complex.I * (t : ℂ) * (v : ℂ) = ((t * v : ℝ) : ℂ) * Complex.I by push_cast; ring,
      show -(25 : ℂ) * (v : ℂ) ^ 2 = ((-25 * v ^ 2 : ℝ) : ℂ) by push_cast; ring,
      ← Complex.ofReal_exp, mul_comm (Complex.exp _), Complex.re_ofReal_mul,
      Complex.exp_ofReal_mul_I_re, mul_comm]
  rw [hlhs, fourierIntegral_gaussian (b := (25 : ℂ)) (by norm_num) (t : ℂ),
    show ((Real.pi : ℂ) / 25) ^ (1 / 2 : ℂ) = ((Real.sqrt (Real.pi / 25) : ℝ) : ℂ) by
      rw [show (Real.pi : ℂ) / 25 = ((Real.pi / 25 : ℝ) : ℂ) by push_cast; rfl,
        show (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) by norm_num, ← Complex.ofReal_cpow (by positivity),
        Real.sqrt_eq_rpow],
    show -(t : ℂ) ^ 2 / (4 * (25 : ℂ)) = ((-(1 / 100 : ℝ) * t ^ 2 : ℝ) : ℂ) by push_cast; ring,
    ← Complex.ofReal_exp, ← Complex.ofReal_mul, Complex.ofReal_re]

private lemma integrable_shift_gaussian_cos (t c : ℝ) :
    Integrable (fun ω : ℝ ↦ Real.exp (-25 * (ω + c) ^ 2) * Real.cos (t * ω)) := by
  have hg : Integrable (fun ω : ℝ ↦ Real.exp (-25 * (ω + c) ^ 2)) := by
    simpa [neg_mul] using (integrable_exp_neg_mul_sq (by norm_num : (0 : ℝ) < 25)).comp_add_right c
  refine hg.mono' (Continuous.aestronglyMeasurable (by fun_prop)) (Eventually.of_forall fun ω ↦ ?_)
  rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
  exact mul_le_of_le_one_right (Real.exp_nonneg _) (Real.abs_cos_le_one _)

private lemma erratumSt_bochner_eq (t : ℝ) :
    Real.sqrt (Real.pi / 25) * (Real.cos t * Real.exp (-(1 / 100 : ℝ) * t ^ 2)) =
      ∫ ω : ℝ, ((Real.exp (-25 * (ω - 1) ^ 2) + Real.exp (-25 * (ω + 1) ^ 2)) / 2) *
        Real.cos (t * ω) := by
  have hint1 : Integrable (fun ω : ℝ ↦ Real.exp (-25 * (ω - 1) ^ 2) * Real.cos (t * ω)) := by
    simpa [sub_eq_add_neg] using integrable_shift_gaussian_cos t (-1)
  have hint2 := integrable_shift_gaussian_cos t 1
  rw [show (fun ω : ℝ ↦ ((Real.exp (-25 * (ω - 1) ^ 2) + Real.exp (-25 * (ω + 1) ^ 2)) / 2) *
        Real.cos (t * ω)) = fun ω ↦ (1 / 2 : ℝ) * (Real.exp (-25 * (ω - 1) ^ 2) *
        Real.cos (t * ω) + Real.exp (-25 * (ω + 1) ^ 2) * Real.cos (t * ω)) from funext
        fun _ ↦ by ring, integral_const_mul, integral_add hint1 hint2,
    ← integral_add_right_eq_self (fun ω ↦ Real.exp (-25 * (ω - 1) ^ 2) * Real.cos (t * ω)) 1,
    ← integral_sub_right_eq_self (fun ω ↦ Real.exp (-25 * (ω + 1) ^ 2) * Real.cos (t * ω)) 1]
  simp only [add_sub_cancel_right, sub_add_cancel]
  rw [← integral_add (by convert hint1.comp_add_right 1 using 2; simp)
      (by convert hint2.comp_sub_right 1 using 2; simp), ← integral_const_mul,
    show Real.sqrt (Real.pi / 25) * (Real.cos t * Real.exp (-(1 / 100 : ℝ) * t ^ 2)) =
      Real.cos t * ∫ v : ℝ, Real.exp (-25 * v ^ 2) * Real.cos (t * v) by
      rw [gaussian_cos_integral t]; ring, ← integral_const_mul]
  congr 1; ext v; rw [← mul_left_comm, show t * (v + 1) = t * v + t by ring,
    show t * (v - 1) = t * v - t by ring, Real.cos_add, Real.cos_sub]; ring

/-- `erratumStPotential` satisfies Condition (A) stability with `B = 1 / 2` via Bochner positivity
of its Gaussian-modulated cosine kernel. -/
theorem isStablePotential_erratumStPotential : IsStablePotential erratumStPotential (1 / 2) := by
  rw [isStablePotential_iff]; refine ⟨by norm_num, fun γ ↦ ?_⟩
  let ψ : ℝ → ℝ := fun r ↦ Real.cos r * Real.exp (-(1 / 100 : ℝ) * r ^ 2)
  let w : ℝ → ℝ := fun ω ↦ (Real.exp (-25 * (ω - 1) ^ 2) + Real.exp (-25 * (ω + 1) ^ 2)) / 2
  have hsum_nonneg : 0 ≤ ∑ x ∈ γ, ∑ y ∈ γ, ψ (x 0 - y 0) := by
    suffices h : 0 ≤ Real.sqrt (Real.pi / 25) * ∑ x ∈ γ, ∑ y ∈ γ, ψ (x 0 - y 0) from
      nonneg_of_mul_nonneg_right h (Real.sqrt_pos.mpr (by positivity))
    have hint_xy (x y : EuclideanSpace ℝ (Fin 1)) :
        Integrable (fun ω : ℝ ↦ w ω * Real.cos ((x 0 - y 0) * ω)) := by
      have h1 : Integrable (fun ω ↦ Real.exp (-25 * (ω - 1) ^ 2) * Real.cos ((x 0 - y 0) * ω)) :=
        by simpa [sub_eq_add_neg] using integrable_shift_gaussian_cos (x 0 - y 0) (-1)
      rw [show (fun ω : ℝ ↦ w ω * Real.cos ((x 0 - y 0) * ω)) = fun ω ↦ (1 / 2 : ℝ) *
          (Real.exp (-25 * (ω - 1) ^ 2) * Real.cos ((x 0 - y 0) * ω) + Real.exp (-25 *
            (ω + 1) ^ 2) * Real.cos ((x 0 - y 0) * ω)) from funext fun _ ↦ by dsimp [w]; ring]
      exact (h1.add (integrable_shift_gaussian_cos (x 0 - y 0) 1)).const_mul _
    rw [Finset.mul_sum]; simp_rw [Finset.mul_sum]; dsimp only [ψ]; simp_rw [erratumSt_bochner_eq]
    change 0 ≤ ∑ x ∈ γ, ∑ y ∈ γ, ∫ ω : ℝ, w ω * Real.cos ((x 0 - y 0) * ω)
    simp_rw [← integral_finsetSum _ fun y _ ↦ hint_xy _ y]
    rw [← integral_finsetSum _ fun x _ ↦ integrable_finsetSum _ fun y _ ↦ hint_xy x y]
    refine integral_nonneg fun ω ↦ ?_
    have hcos_xy (x y : EuclideanSpace ℝ (Fin 1)) : w ω * Real.cos ((x 0 - y 0) * ω) = w ω *
        (Real.cos (x 0 * ω) * Real.cos (y 0 * ω) + Real.sin (x 0 * ω) * Real.sin (y 0 * ω)) :=
      by rw [sub_mul, Real.cos_sub]
    simp_rw [hcos_xy, ← Finset.mul_sum, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_mul,
      ← sq]
    exact mul_nonneg (by positivity) (add_nonneg (sq_nonneg _) (sq_nonneg _))
  have hsplit : ∑ x ∈ γ, ∑ y ∈ γ, ψ (x 0 - y 0) =
      (γ.card : ℝ) + ∑ x ∈ γ, ∑ y ∈ γ.erase x, ψ (x 0 - y 0) := by
    rw [Finset.sum_congr rfl fun x hx ↦ show ∑ y ∈ γ, ψ (x 0 - y 0) =
        1 + ∑ y ∈ γ.erase x, ψ (x 0 - y 0) by rw [← Finset.add_sum_erase _ _ hx]; simp [ψ],
      Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, mul_one]
  cases hc : configEnergy erratumStPotential γ using WithTop.recTopCoe with
  | top => exact le_top
  | coe u =>
    have h2u : u + u = ∑ x ∈ γ, ∑ y ∈ γ.erase x, ψ (x 0 - y 0) := WithTop.coe_injective (by
      have h := two_nsmul_configEnergy_eq_sum_erase isSymmetricPotential_erratumStPotential γ
      rw [hc, two_nsmul, ← WithTop.coe_add] at h; rw [h, WithTop.coe_sum]
      refine Finset.sum_congr rfl fun x _ ↦ ?_
      rw [crossEnergy_singleton_left, WithTop.coe_sum]
      exact Finset.sum_congr rfl fun y hy ↦ by
        rw [erratumStPotential_apply, erratumStRadial_of_ne_zero (dist_ne_zero.mpr
          (ne_of_mem_erase hy).symm), dist_euclidean_fin_one, Real.cos_abs, sq_abs])
    exact WithTop.coe_le_coe.mpr (by linarith)

theorem measurable_boltzmannExp_erratumStPotential (β : ℝ) :
    Measurable fun p : EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1) ↦
      boltzmannExp β (erratumStPotential p.1 p.2) := by
  let U : Set (EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1)) := {p | 0 < dist p.1 p.2}
  rw [show (fun p : EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1) ↦
      boltzmannExp β (erratumStPotential p.1 p.2)) = U.indicator (fun p ↦ Real.exp
        (-β * (Real.cos (dist p.1 p.2) * Real.exp (-(1 / 100 : ℝ) * dist p.1 p.2 ^ 2)))) from
    funext fun p ↦ by
      by_cases hp : p.1 = p.2
      · simp [U, hp]
      · rw [Set.indicator_of_mem (dist_pos.mpr hp : p ∈ U), erratumStPotential_apply,
          erratumStRadial_of_ne_zero (dist_ne_zero.mpr hp), boltzmannExp_coe]]
  exact (Continuous.measurable (by fun_prop)).indicator
    (isOpen_lt continuous_const continuous_dist).measurableSet

private lemma abs_exp_sub_one_le_mul_exp_abs (u : ℝ) : |Real.exp u - 1| ≤ |u| * Real.exp |u| := by
  rcases le_or_gt 0 u with hu | hu
  · rw [abs_of_nonneg (sub_nonneg.mpr (Real.one_le_exp hu)), abs_of_nonneg hu]
    have h2 := mul_le_mul_of_nonneg_right (Real.add_one_le_exp (-u)) (Real.exp_pos u).le
    rw [Real.exp_neg, add_mul, inv_mul_cancel₀ (Real.exp_pos u).ne', one_mul] at h2; linarith
  · rw [abs_of_nonpos (sub_nonpos.mpr (Real.exp_le_one_iff.mpr hu.le)), abs_of_neg hu]
    nlinarith [Real.add_one_le_exp u, Real.one_le_exp (neg_nonneg.mpr hu.le), neg_pos.mpr hu]

private def coordOneMeasEquiv : EuclideanSpace ℝ (Fin 1) ≃ᵐ ℝ :=
  (MeasurableEquiv.toLp 2 (Fin 1 → ℝ)).symm.trans (MeasurableEquiv.funUnique (Fin 1) ℝ)
private lemma coordOneMeasEquiv_apply (x : EuclideanSpace ℝ (Fin 1)) :
    coordOneMeasEquiv x = x 0 := rfl
private lemma volume_preserving_coordOneMeasEquiv :
    MeasurePreserving coordOneMeasEquiv
      (volume : Measure (EuclideanSpace ℝ (Fin 1))) (volume : Measure ℝ) :=
  (volume_preserving_funUnique (Fin 1) ℝ).comp (PiLp.volume_preserving_ofLp (Fin 1))

/-- `erratumStPotential` satisfies Condition (A) regularity (`IsRegularPotential`) for every
`β : ℝ`. -/
theorem isRegularPotential_erratumStPotential (β : ℝ) :
    ∃ C : ℝ, IsRegularPotential (volume : Measure (EuclideanSpace ℝ (Fin 1)))
      erratumStPotential β C := by
  let I0 : ℝ := ∫ v : ℝ, Real.exp (-(1 / 100 : ℝ) * v ^ 2)
  have hI0_nn : 0 ≤ I0 := integral_nonneg fun _ ↦ (Real.exp_pos _).le
  refine ⟨|β| * Real.exp |β| * I0, isRegularPotential_iff.mpr ⟨by positivity, fun x ↦ ?_⟩⟩
  have hnull : ∀ᵐ y : EuclideanSpace ℝ (Fin 1) ∂volume, y ≠ x := by
    have := nullSingletonClass_euclidean_volume (d := 1) (le_refl 1); rw [ae_iff]
    simp [measure_singleton]
  have hbound : ∀ᵐ y : EuclideanSpace ℝ (Fin 1) ∂volume,
      ‖boltzmannExp β (erratumStPotential x y) - 1‖ ≤
        |β| * Real.exp |β| * Real.exp (-(1 / 100 : ℝ) * (y 0 - x 0) ^ 2) := by
    refine hnull.mono fun y hyx ↦ ?_
    rw [Real.norm_eq_abs, erratumStPotential_apply,
      erratumStRadial_of_ne_zero (dist_ne_zero.mpr hyx.symm),
      boltzmannExp_coe, dist_euclidean_fin_one, Real.cos_abs, sq_abs]
    let ψxy : ℝ := Real.cos (x 0 - y 0) * Real.exp (-(1 / 100 : ℝ) * (x 0 - y 0) ^ 2)
    have hψ_abs : |ψxy| ≤ Real.exp (-(1 / 100 : ℝ) * (y 0 - x 0) ^ 2) := by
      dsimp [ψxy]; rw [abs_mul, abs_of_pos (Real.exp_pos _), sub_sq_comm]
      exact mul_le_of_le_one_left (Real.exp_nonneg _) (Real.abs_cos_le_one _)
    refine (abs_exp_sub_one_le_mul_exp_abs (-β * ψxy)).trans ?_
    rw [abs_mul, abs_neg]
    refine (mul_le_mul (mul_le_mul_of_nonneg_left hψ_abs (abs_nonneg _)) (Real.exp_le_exp.mpr
      (mul_le_of_le_one_right (abs_nonneg _) (hψ_abs.trans (Real.exp_le_one_iff.mpr
        (by nlinarith [sq_nonneg (y 0 - x 0)]))))) (Real.exp_pos _).le (by positivity)).trans_eq
      (by ring)
  have hint_dom : Integrable (fun y : EuclideanSpace ℝ (Fin 1) ↦
      |β| * Real.exp |β| * Real.exp (-(1 / 100 : ℝ) * (y 0 - x 0) ^ 2)) :=
    ((volume_preserving_coordOneMeasEquiv.integrable_comp_emb
      coordOneMeasEquiv.measurableEmbedding).mpr ((integrable_exp_neg_mul_sq
      (by norm_num : (0 : ℝ) < 1 / 100)).comp_sub_right (x 0))).const_mul _
  have hint_f : Integrable (fun y : EuclideanSpace ℝ (Fin 1) ↦
      boltzmannExp β (erratumStPotential x y) - 1) volume :=
    hint_dom.mono' (((measurable_boltzmannExp_erratumStPotential β).comp
      (measurable_const.prodMk measurable_id)).sub measurable_const).aestronglyMeasurable hbound
  refine ⟨hint_f, (integral_mono_ae hint_f.abs hint_dom
    (hbound.mono fun y hy ↦ by simpa [Real.norm_eq_abs] using hy)).trans_eq ?_⟩
  rw [integral_const_mul, show (∫ y : EuclideanSpace ℝ (Fin 1),
      Real.exp (-(1 / 100 : ℝ) * (y 0 - x 0) ^ 2)) = I0 from
    (volume_preserving_coordOneMeasEquiv.integral_comp'
      (fun v : ℝ ↦ Real.exp (-(1 / 100 : ℝ) * (v - x 0) ^ 2))).trans
      (integral_sub_right_eq_self (μ := volume)
        (fun v : ℝ ↦ Real.exp (-(1 / 100 : ℝ) * v ^ 2)) (x 0))]

/-- **Erratum 1 counterexample (Eq. `\label{St}`)**: on `EuclideanSpace ℝ (Fin 1)` with Condition
(A) potential `erratumStPotential` (`B = 1 / 2`), `{0, 3}` has `W(x; η \ {x}) < -1 / 2` for every
`x ∈ η`, refuting `-B` peeling while satisfying `exists_peeling_point_ge_neg_two_mul`. -/
theorem not_exists_peeling_point_ge_neg_B :
    let x₀ : EuclideanSpace ℝ (Fin 1) := 0
    let x₁ : EuclideanSpace ℝ (Fin 1) := toLp 2 fun _ : Fin 1 ↦ (3 : ℝ)
    let η : Finset (EuclideanSpace ℝ (Fin 1)) := {x₀, x₁}
    η.Nonempty ∧
      (¬ ∃ x ∈ η, ((-(1 / 2 : ℝ) : ℝ) : WithTop ℝ) ≤
        crossEnergy erratumStPotential {x} (η.erase x)) ∧
      (∃ x ∈ η, ((-2 * (1 / 2 : ℝ) : ℝ) : WithTop ℝ) ≤
        crossEnergy erratumStPotential {x} (η.erase x)) := by
  intro x₀ x₁ η
  have hne : x₀ ≠ x₁ := ne_of_coord_zero_ne (by norm_num [x₀, x₁])
  have hη_ne : η.Nonempty := insert_nonempty x₀ {x₁}
  have hcos3 : Real.cos 3 ≤ -(9 / 10 : ℝ) := by
    have hcos_sub := Real.one_sub_sq_div_two_le_cos (x := Real.pi - 3)
    have hcos_eq : Real.cos 3 = -Real.cos (Real.pi - 3) := by rw [Real.cos_pi_sub]; ring
    nlinarith [Real.pi_gt_three, Real.pi_lt_d2]
  have hval_lt : Real.cos 3 * Real.exp (-(1 / 100 : ℝ) * (3 : ℝ) ^ 2) < -(1 / 2 : ℝ) := by
    rw [show -(1 / 100 : ℝ) * (3 : ℝ) ^ 2 = -(9 / 100 : ℝ) by norm_num]
    have h1 := mul_le_mul_of_nonneg_right hcos3 (Real.exp_pos (-(9 / 100 : ℝ))).le
    have h2 := mul_le_mul_of_nonpos_left (by linarith [Real.add_one_le_exp (-(9 / 100 : ℝ))] :
      (91 / 100 : ℝ) ≤ Real.exp (-(9 / 100 : ℝ))) (by norm_num : -(9 / 10 : ℝ) ≤ 0)
    linarith
  have hd01 : dist x₀ x₁ = 3 := by rw [dist_euclidean_fin_one]; norm_num [x₀, x₁]
  have hw (x : EuclideanSpace ℝ (Fin 1)) (hx : x ∈ η) :
      crossEnergy erratumStPotential {x} (η.erase x) =
        ((Real.cos 3 * Real.exp (-(1 / 100 : ℝ) * (3 : ℝ) ^ 2) : ℝ) : WithTop ℝ) := by
    rcases mem_insert.mp hx with rfl | hx1
    · rw [show η.erase x₀ = {x₁} from erase_insert (notMem_singleton.mpr hne),
        crossEnergy_singleton_left, sum_singleton, erratumStPotential_apply, hd01,
        erratumStRadial_of_ne_zero (by norm_num)]
    · rw [mem_singleton.mp hx1, show η = {x₁, x₀} from pair_comm x₀ x₁,
        show ({x₁, x₀} : Finset _).erase x₁ = {x₀} from erase_insert (notMem_singleton.mpr
          hne.symm), crossEnergy_singleton_left, sum_singleton, erratumStPotential_apply,
        _root_.dist_comm, hd01, erratumStRadial_of_ne_zero (by norm_num)]
  refine ⟨hη_ne, fun ⟨x, hx, hle⟩ ↦ ?_, exists_peeling_point_ge_neg_two_mul
    isSymmetricPotential_erratumStPotential isStablePotential_erratumStPotential hη_ne⟩
  rw [hw x hx, WithTop.coe_le_coe] at hle; linarith

/-! ### 3. Erratum 2: Finite-volume canonical 1-point correlation and boundary index -/

/-- Bounded 1-dimensional volume `Λ₃ = [0, 3]` in `EuclideanSpace ℝ (Fin 1)`. -/
def Λ₃ : Set (EuclideanSpace ℝ (Fin 1)) := {x | 0 ≤ x 0 ∧ x 0 ≤ 3}
theorem Λ₃_def : Λ₃ = {x : EuclideanSpace ℝ (Fin 1) | 0 ≤ x 0 ∧ x 0 ≤ 3} := rfl
@[simp, grind =] theorem mem_Λ₃ {x : EuclideanSpace ℝ (Fin 1)} :
    x ∈ Λ₃ ↔ 0 ≤ x 0 ∧ x 0 ≤ 3 := Iff.rfl
theorem measurableSet_Λ₃ : MeasurableSet Λ₃ :=
  measurableSet_Icc.preimage coordOneMeasEquiv.measurable
theorem volume_real_Λ₃ : (volume : Measure (EuclideanSpace ℝ (Fin 1))).real Λ₃ = 3 := by
  rw [measureReal_def, show Λ₃ = coordOneMeasEquiv ⁻¹' Icc (0 : ℝ) 3 from rfl,
    volume_preserving_coordOneMeasEquiv.measure_preimage measurableSet_Icc.nullMeasurableSet,
    Real.volume_Icc]; norm_num

private def finOneCoordEquiv : (Fin 1 → EuclideanSpace ℝ (Fin 1)) ≃ᵐ ℝ :=
  (MeasurableEquiv.funUnique (Fin 1) (EuclideanSpace ℝ (Fin 1))).trans coordOneMeasEquiv
private lemma volume_preserving_finOneCoordEquiv : MeasurePreserving finOneCoordEquiv
    (Measure.pi fun _ : Fin 1 ↦ (volume : Measure (EuclideanSpace ℝ (Fin 1)))) volume :=
  volume_preserving_coordOneMeasEquiv.comp
    (measurePreserving_funUnique (volume : Measure (EuclideanSpace ℝ (Fin 1))) (Fin 1))
private def finTwoCoordEquiv : (Fin 2 → EuclideanSpace ℝ (Fin 1)) ≃ᵐ ℝ × ℝ :=
  (MeasurableEquiv.piFinTwo (fun _ ↦ EuclideanSpace ℝ (Fin 1))).trans
    (coordOneMeasEquiv.prodCongr coordOneMeasEquiv)
private lemma volume_preserving_finTwoCoordEquiv : MeasurePreserving finTwoCoordEquiv
    (Measure.pi fun _ : Fin 2 ↦ (volume : Measure (EuclideanSpace ℝ (Fin 1))))
    ((volume : Measure ℝ).prod volume) :=
  (volume_preserving_coordOneMeasEquiv.prod volume_preserving_coordOneMeasEquiv).comp
    (measurePreserving_piFinTwo (fun _ : Fin 2 ↦ (volume : Measure (EuclideanSpace ℝ (Fin 1)))))

/-- Exact 1-particle partition function `Z_{[0, 3]}(β, 1) = 3` for the unit hard-core gas. -/
theorem canonicalPartitionFun_hardCore_Icc_one (β : ℝ) :
    canonicalPartitionFun (volume : Measure (EuclideanSpace ℝ (Fin 1)))
      (hardCorePotential 1 1) β Λ₃ 1 = 3 := by
  rw [canonicalPartitionFun_def, show (Set.univ.pi fun _ : Fin 1 ↦ Λ₃).indicator
      (fun x : Fin 1 → EuclideanSpace ℝ (Fin 1) ↦
        boltzmannExp β (configEnergy (hardCorePotential 1 1) (Finset.univ.image x))) =
      (Set.univ.pi fun _ : Fin 1 ↦ Λ₃).indicator fun _ ↦ (1 : ℝ) from funext fun x ↦ by
    by_cases hx : x ∈ Set.univ.pi fun _ : Fin 1 ↦ Λ₃ <;> simp [hx, Set.indicator_of_notMem],
    integral_indicator_const _ (MeasurableSet.univ_pi fun _ ↦ measurableSet_Λ₃), smul_eq_mul,
    mul_one, measureReal_def, Measure.pi_pi, Fintype.prod_unique, ← measureReal_def, volume_real_Λ₃]
  norm_num

/-- Exact 2-particle partition function `Z_{[0, 3]}(β, 2) = 2` for the unit hard-core gas on
`[0, 3]`. -/
theorem canonicalPartitionFun_hardCore_Icc_two (β : ℝ) :
    canonicalPartitionFun (volume : Measure (EuclideanSpace ℝ (Fin 1)))
      (hardCorePotential 1 1) β Λ₃ 2 = 2 := by
  have := nullSingletonClass_euclidean_volume (d := 1) (le_refl 1)
  let box : Set (ℝ × ℝ) := Icc (0 : ℝ) 3 ×ˢ Icc (0 : ℝ) 3
  let A : Set (ℝ × ℝ) := box ∩ {p | 1 < |p.1 - p.2|}
  let B₁ : Set (ℝ × ℝ) := box ∩ {p | p.1 + 1 < p.2}
  let B₂ : Set (ℝ × ℝ) := box ∩ {p | p.2 + 1 < p.1}
  have hbox_m : MeasurableSet box := measurableSet_Icc.prod measurableSet_Icc
  have hbox_int : Integrable (box.indicator fun _ ↦ (1 : ℝ)) (volume.prod volume) :=
    (integrable_indicator_iff hbox_m).mpr (integrableOn_const (by
      rw [Measure.prod_prod, Real.volume_Icc]; exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top
        ENNReal.ofReal_ne_top))
  have hint_sub (S₀ : Set (ℝ × ℝ)) (hSm : MeasurableSet S₀) (hSsub : S₀ ⊆ box) :
      Integrable (S₀.indicator fun _ ↦ (1 : ℝ)) (volume.prod volume) :=
    hbox_int.mono' (measurable_const.indicator hSm).aestronglyMeasurable
      (Eventually.of_forall fun p ↦ by rw [Real.norm_eq_abs]; by_cases hp : p ∈ S₀ <;>
        [simp [hp, hSsub hp]; simp [hp, Set.indicator_nonneg]])
  have hB₁_int := hint_sub B₁
    (hbox_m.inter (measurableSet_lt (measurable_fst.add_const 1) measurable_snd))
    Set.inter_subset_left
  have hA_split : A.indicator (fun _ ↦ (1 : ℝ)) =
      fun p ↦ B₁.indicator (fun _ ↦ (1 : ℝ)) p + B₂.indicator (fun _ ↦ (1 : ℝ)) p := by
    ext p; simp only [A, B₁, B₂, Set.indicator_apply, Set.mem_inter_iff, Set.mem_ofPred_eq]
    by_cases hb : p ∈ box <;> simp only [hb, true_and, false_and, ↓reduceIte]
    · have hiff : 1 < |p.1 - p.2| ↔ p.1 + 1 < p.2 ∨ p.2 + 1 < p.1 :=
        ⟨fun h ↦ (lt_abs.mp h).elim (fun _ ↦ Or.inr (by linarith)) (fun _ ↦ Or.inl (by linarith)),
         fun h ↦ h.elim (fun _ ↦ lt_abs.mpr (Or.inr (by linarith)))
          (fun _ ↦ lt_abs.mpr (Or.inl (by linarith)))⟩
      by_cases h1 : p.1 + 1 < p.2 <;> by_cases h2 : p.2 + 1 < p.1 <;> simp [h1, h2, hiff]
      linarith
    · norm_num
  have hB₂_eq_B₁ : ∫ p : ℝ × ℝ, B₂.indicator (fun _ ↦ (1 : ℝ)) p ∂(volume.prod volume) =
      ∫ p : ℝ × ℝ, B₁.indicator (fun _ ↦ (1 : ℝ)) p ∂(volume.prod volume) := by
    rw [show (fun p : ℝ × ℝ ↦ B₂.indicator (fun _ ↦ (1 : ℝ)) p) =
        (fun p : ℝ × ℝ ↦ B₁.indicator (fun _ ↦ (1 : ℝ)) p) ∘ Prod.swap from funext fun p ↦ by
      by_cases hp : p ∈ B₂ <;>
        [simp [hp, show Prod.swap p ∈ B₁ from ⟨⟨hp.1.2, hp.1.1⟩, hp.2⟩];
         simp [hp, show Prod.swap p ∉ B₁ from fun h ↦ hp ⟨⟨h.1.2, h.1.1⟩, h.2⟩]]]
    exact Measure.measurePreserving_swap.integral_comp
      MeasurableEquiv.prodComm.measurableEmbedding _
  have hB₁_eval : ∫ p : ℝ × ℝ, B₁.indicator (fun _ ↦ (1 : ℝ)) p ∂(volume.prod volume) = 2 := by
    rw [MeasureTheory.integral_prod _ hB₁_int]
    have hslice (x : ℝ) : (∫ y : ℝ, B₁.indicator (fun _ ↦ (1 : ℝ)) (x, y)) =
        (Icc (0 : ℝ) 2).indicator (fun t ↦ 2 - t) x := by
      by_cases hx : x ∈ Icc (0 : ℝ) 2
      · rw [Set.indicator_of_mem hx, show (fun y : ℝ ↦ B₁.indicator (fun _ ↦ (1 : ℝ)) (x, y)) =
            (Ioc (x + 1) 3).indicator fun _ ↦ (1 : ℝ) from funext fun y ↦ by
          by_cases hy : y ∈ Ioc (x + 1) 3
          · simp [hy, show (x, y) ∈ B₁ from
              ⟨⟨⟨hx.1, by linarith [hx.2]⟩, ⟨by linarith [hx.1, hy.1], hy.2⟩⟩, hy.1⟩]
          · simp [hy, show (x, y) ∉ B₁ from fun (h : (x, y) ∈ B₁) ↦ hy ⟨h.2, h.1.2.2⟩],
          integral_indicator_const _ measurableSet_Ioc, smul_eq_mul, mul_one,
          measureReal_def, Real.volume_Ioc, ENNReal.toReal_ofReal (by linarith [hx.2])]; ring
      · rw [Set.indicator_of_notMem hx, show (fun y : ℝ ↦ B₁.indicator (fun _ ↦ (1 : ℝ)) (x, y)) =
            fun _ ↦ 0 from funext fun y ↦ Set.indicator_of_notMem (fun (h : (x, y) ∈ B₁) ↦ by
          have h0 : 0 ≤ x := h.1.1.1; have h3 : y ≤ 3 := h.1.2.2; have hl : x + 1 < y := h.2
          exact hx ⟨h0, by linarith⟩) _, integral_zero]
    simp_rw [hslice, integral_indicator measurableSet_Icc, integral_Icc_eq_integral_Ioc,
      ← intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 2)]
    have hsym : ∫ t in (0 : ℝ)..2, (2 - t) = ∫ t in (0 : ℝ)..2, t := by
      rw [intervalIntegral.integral_comp_sub_left (fun t : ℝ ↦ t) 2, sub_self, sub_zero]
    have hadd := intervalIntegral.integral_add (a := 0) (b := 2) (μ := volume)
      (f := fun t : ℝ ↦ 2 - t) (g := fun t : ℝ ↦ t)
      (intervalIntegrable_const.sub continuousOn_id.intervalIntegrable)
      continuousOn_id.intervalIntegrable
    simp only [sub_add_cancel, intervalIntegral.integral_const, sub_zero, smul_eq_mul] at hadd
    linarith
  have hae : (fun x : Fin 2 → EuclideanSpace ℝ (Fin 1) ↦ (Set.univ.pi fun _ ↦ Λ₃).indicator
      (fun x ↦ boltzmannExp β (configEnergy (hardCorePotential 1 1) (Finset.univ.image x))) x) =ᵐ[
      Measure.pi fun _ : Fin 2 ↦ volume]
      fun x ↦ A.indicator (fun _ ↦ (1 : ℝ)) (finTwoCoordEquiv x) := by
    refine (ae_injective_pi (volume : Measure (EuclideanSpace ℝ (Fin 1))) 2).mono fun x hx ↦ ?_
    dsimp only; have h01 : x 0 ≠ x 1 := fun h ↦ by simpa using hx h
    have hx_box : (x ∈ Set.univ.pi fun _ : Fin 2 ↦ Λ₃) ↔ finTwoCoordEquiv x ∈ box :=
      ⟨fun h ↦ ⟨h 0 trivial, h 1 trivial⟩,
        fun h i _ ↦ by fin_cases i <;> first | exact h.1 | exact h.2⟩
    by_cases hbox : x ∈ Set.univ.pi fun _ : Fin 2 ↦ Λ₃
    · rw [Set.indicator_of_mem hbox, show (Finset.univ : Finset (Fin 2)).image x = {x 0, x 1} by
          ext z; simp [Fin.exists_fin_two, eq_comm],
        configEnergy_pair (isSymmetricPotential_hardCorePotential 1 1) h01,
        hardCorePotential_def, radialPotential_apply, dist_euclidean_fin_one]
      by_cases hd : |(x 0) 0 - (x 1) 0| ≤ 1 <;>
        [simp [hd, show finTwoCoordEquiv x ∉ A from fun h ↦ not_le.mpr h.2 hd];
          simp [hd, show finTwoCoordEquiv x ∈ A from ⟨hx_box.mp hbox, not_le.mp hd⟩]]
    · simp [Set.indicator_of_notMem hbox,
        Set.indicator_of_notMem (show finTwoCoordEquiv x ∉ A from fun h ↦ hbox (hx_box.mpr h.1))]
  rw [canonicalPartitionFun_def, integral_congr_ae hae,
    volume_preserving_finTwoCoordEquiv.integral_comp finTwoCoordEquiv.measurableEmbedding
      (A.indicator fun _ ↦ (1 : ℝ)), hA_split, integral_add hB₁_int (hint_sub B₂
        (hbox_m.inter (measurableSet_lt (measurable_snd.add_const 1) measurable_fst))
        Set.inter_subset_left), hB₂_eq_B₁, hB₁_eval]; norm_num

/-- Exact activity ratio `a_2^{[0, 3]} = 3 / 2` for the unit hard-core gas on `[0, 3]`. -/
theorem canonicalActivityRatio_hardCore_Icc_two (β : ℝ) :
    canonicalActivityRatio (volume : Measure (EuclideanSpace ℝ (Fin 1)))
      (hardCorePotential 1 1) β Λ₃ 2 = 3 / 2 := by
  rw [canonicalActivityRatio_def, show (2 - 1 : ℕ) = 1 by rfl,
    canonicalPartitionFun_hardCore_Icc_one, canonicalPartitionFun_hardCore_Icc_two]

private lemma canonicalCorrelation_singleton_two (β : ℝ) (x₁ : EuclideanSpace ℝ (Fin 1)) :
    canonicalCorrelation (volume : Measure (EuclideanSpace ℝ (Fin 1)))
      (hardCorePotential 1 1) β Λ₃ 2 {x₁} =
      (1 / 2 : ℝ) * ∫ v : ℝ, (Icc (0 : ℝ) 3 ∩ {v | 1 < |x₁ 0 - v|}).indicator (fun _ ↦ 1) v := by
  have := nullSingletonClass_euclidean_volume (d := 1) (le_refl 1)
  let S₀ : Set ℝ := Icc (0 : ℝ) 3 ∩ {v | 1 < |x₁ 0 - v|}
  have hae : (fun y : Fin 1 → EuclideanSpace ℝ (Fin 1) ↦
      (Set.univ.pi fun _ ↦ Λ₃).indicator (fun y ↦ boltzmannExp β (configEnergy
        (hardCorePotential 1 1) ({x₁} ∪ Finset.univ.image y))) y) =ᵐ[Measure.pi fun _ ↦ volume]
      fun y ↦ S₀.indicator (fun _ ↦ (1 : ℝ)) (finOneCoordEquiv y) := by
    refine (ae_disjoint_image_univ (volume : Measure (EuclideanSpace ℝ (Fin 1))) {x₁} 1).mono
      fun y hy ↦ ?_
    dsimp only
    have himg : (Finset.univ : Finset (Fin 1)).image y = {y 0} := by ext z; simp [Fin.eq_zero]
    have hne : x₁ ≠ y 0 := fun h ↦
      Finset.disjoint_left.mp hy (mem_singleton_self x₁) (h ▸ himg ▸ mem_singleton_self (y 0))
    have hbox : (y ∈ Set.univ.pi fun _ : Fin 1 ↦ Λ₃) ↔ finOneCoordEquiv y ∈ Icc (0 : ℝ) 3 :=
      ⟨fun h ↦ h 0 trivial, fun h i _ ↦ by fin_cases i; exact h⟩
    by_cases hybox : y ∈ Set.univ.pi fun _ : Fin 1 ↦ Λ₃
    · rw [Set.indicator_of_mem hybox, himg, Finset.singleton_union,
        configEnergy_pair (isSymmetricPotential_hardCorePotential 1 1) hne,
        hardCorePotential_def, radialPotential_apply, dist_euclidean_fin_one]
      by_cases hd : |x₁ 0 - (y 0) 0| ≤ 1 <;>
        [simp [hd, show finOneCoordEquiv y ∉ S₀ from fun h ↦ not_lt.mpr hd h.2];
          simp [hd, show finOneCoordEquiv y ∈ S₀ from ⟨hbox.mp hybox, not_le.mp hd⟩]]
    · simp [Set.indicator_of_notMem hybox,
        Set.indicator_of_notMem (show finOneCoordEquiv y ∉ S₀ from fun h ↦ hybox (hbox.mpr h.1))]
  have hint_red : ∀ n : ℕ, n = 1 →
      (∫ x : Fin n → EuclideanSpace ℝ (Fin 1), (Set.univ.pi fun _ ↦ Λ₃).indicator (fun y ↦
        boltzmannExp β (configEnergy (hardCorePotential 1 1) ({x₁} ∪ Finset.univ.image y))) x
        ∂Measure.pi fun _ ↦ volume) =
      ∫ x : Fin 1 → EuclideanSpace ℝ (Fin 1), (Set.univ.pi fun _ ↦ Λ₃).indicator (fun y ↦
        boltzmannExp β (configEnergy (hardCorePotential 1 1) ({x₁} ∪ Finset.univ.image y))) x
        ∂Measure.pi fun _ ↦ volume := by rintro n rfl; rfl
  rw [canonicalCorrelation_def, ite_eq_left_iff.mpr fun h ↦ absurd (by simp) h,
    hint_red (2 - ({x₁} : Finset _).card) (by simp), Finset.card_singleton,
    show (2 - 1 : ℕ) = 1 by rfl, Nat.factorial_one, Nat.cast_one, mul_one,
    canonicalPartitionFun_hardCore_Icc_two, integral_congr_ae hae,
    volume_preserving_finOneCoordEquiv.integral_comp finOneCoordEquiv.measurableEmbedding
      (S₀.indicator fun _ ↦ (1 : ℝ))]

/-- **Finite-volume 1-point correlation boundary evaluation**:
`ρ_{[0, 3]}^{(2)}({0}) = 1 ≠ 2 / 3 = N / V`. -/
theorem canonicalCorrelation_hardCore_Icc_two_boundary (β : ℝ) :
    canonicalCorrelation (volume : Measure (EuclideanSpace ℝ (Fin 1)))
      (hardCorePotential 1 1) β Λ₃ 2 {0} = 1 ∧
    canonicalCorrelation (volume : Measure (EuclideanSpace ℝ (Fin 1)))
      (hardCorePotential 1 1) β Λ₃ 2 {0} ≠ (2 : ℝ) / 3 := by
  have heval : canonicalCorrelation (volume : Measure (EuclideanSpace ℝ (Fin 1)))
      (hardCorePotential 1 1) β Λ₃ 2 {0} = 1 := by
    rw [canonicalCorrelation_singleton_two, show Icc (0 : ℝ) 3 ∩ {v : ℝ | 1 <
        |(0 : EuclideanSpace ℝ (Fin 1)) 0 - v|} = Set.Ioc (1 : ℝ) 3 from Set.ext fun v ↦ by
      simp only [Set.mem_inter_iff, Set.mem_Icc, Set.mem_ofPred_eq, Set.mem_Ioc,
        PiLp.zero_apply, zero_sub, abs_neg]
      exact ⟨fun ⟨⟨_, h3⟩, h1⟩ ↦ ⟨(lt_abs.mp h1).resolve_right (by linarith), h3⟩,
        fun ⟨h1, h3⟩ ↦ ⟨⟨by linarith, h3⟩, lt_abs.mpr (Or.inl h1)⟩⟩,
      integral_indicator_const _ measurableSet_Ioc, smul_eq_mul, mul_one,
      measureReal_def, Real.volume_Ioc]; norm_num
  exact ⟨heval, by rw [heval]; norm_num⟩

/-- **Finite-volume 1-point correlation midpoint evaluation**:
`ρ_{[0, 3]}^{(2)}({3 / 2}) = 1 / 2 ≠ 2 / 3 = N / V`, proving non-constancy of `ρ_Λ^{(N)}({x₁})`.
-/
theorem canonicalCorrelation_hardCore_Icc_two_midpoint (β : ℝ) :
    let xm : EuclideanSpace ℝ (Fin 1) := toLp 2 fun _ : Fin 1 ↦ (3 / 2 : ℝ)
    canonicalCorrelation (volume : Measure (EuclideanSpace ℝ (Fin 1)))
      (hardCorePotential 1 1) β Λ₃ 2 {xm} = 1 / 2 ∧
    canonicalCorrelation (volume : Measure (EuclideanSpace ℝ (Fin 1)))
      (hardCorePotential 1 1) β Λ₃ 2 {xm} ≠ (2 : ℝ) / 3 := by
  intro xm
  have heval : canonicalCorrelation (volume : Measure (EuclideanSpace ℝ (Fin 1)))
      (hardCorePotential 1 1) β Λ₃ 2 {xm} = 1 / 2 := by
    rw [canonicalCorrelation_singleton_two, show Icc (0 : ℝ) 3 ∩ {v : ℝ | 1 < |xm 0 - v|} =
        Set.Ico (0 : ℝ) (1 / 2) ∪ Set.Ioc (5 / 2 : ℝ) 3 from Set.ext fun v ↦ by
      simp only [Set.mem_inter_iff, Set.mem_Icc, Set.mem_ofPred_eq, Set.mem_union,
        Set.mem_Ico, Set.mem_Ioc, show xm 0 = 3 / 2 from rfl]
      exact ⟨fun ⟨⟨h0, h3⟩, hv⟩ ↦ (lt_abs.mp hv).elim (fun _ ↦ Or.inl ⟨h0, by linarith⟩)
          (fun _ ↦ Or.inr ⟨by linarith, h3⟩),
        fun h ↦ h.elim (fun ⟨h0, _⟩ ↦ ⟨⟨h0, by linarith⟩, lt_abs.mpr (Or.inl (by linarith))⟩)
          (fun ⟨_, h3⟩ ↦ ⟨⟨by linarith, h3⟩, lt_abs.mpr (Or.inr (by linarith))⟩)⟩,
      Set.indicator_union_of_disjoint (Set.disjoint_left.mpr fun _ (h1 : _ ∈ Set.Ico _ _)
        (h2 : _ ∈ Set.Ioc _ _) ↦ by linarith [h1.2, h2.1]), integral_add
      ((integrable_indicator_iff measurableSet_Ico).mpr (integrableOn_const
        (by rw [Real.volume_Ico]; exact ENNReal.ofReal_ne_top)))
      ((integrable_indicator_iff measurableSet_Ioc).mpr (integrableOn_const
        (by rw [Real.volume_Ioc]; exact ENNReal.ofReal_ne_top))),
      integral_indicator_const _ measurableSet_Ico, integral_indicator_const _ measurableSet_Ioc,
      smul_eq_mul, smul_eq_mul, mul_one, mul_one, measureReal_def, measureReal_def,
      Real.volume_Ico, Real.volume_Ioc]; norm_num
  exact ⟨heval, by rw [heval]; norm_num⟩

/-- **Direct evaluation of the finite-volume 1-point recurrence RHS**:
`a_2^{[0, 3]} (1 + (1 / 3) ∫_{[0, 3]} (exp(-β Φ(x₁, y)) - 1) dy)` yields `1 ≠ 2 / 3` at `x₁ = 0`
and `1 / 2 ≠ 2 / 3` at `x₁ = 3 / 2`. -/
theorem canonicalKS_one_point_literal_rhs_hardCore_Icc_two (β : ℝ) :
    let Φ := hardCorePotential 1 1
    let x₀ : EuclideanSpace ℝ (Fin 1) := 0
    let xm : EuclideanSpace ℝ (Fin 1) := toLp 2 fun _ : Fin 1 ↦ (3 / 2 : ℝ)
    let rhs := fun x₁ ↦ canonicalActivityRatio (volume : Measure (EuclideanSpace ℝ (Fin 1)))
        Φ β Λ₃ 2 * (1 + (1 / 3 : ℝ) * ∫ y in Λ₃, (boltzmannExp β (Φ x₁ y) - 1))
    (rhs x₀ = 1 ∧ rhs x₀ ≠ (2 : ℝ) / 3) ∧ (rhs xm = 1 / 2 ∧ rhs xm ≠ (2 : ℝ) / 3) := by
  intro Φ x₀ xm rhs
  have hact := canonicalActivityRatio_hardCore_Icc_two β
  have hint_Icc (x₁ : EuclideanSpace ℝ (Fin 1)) (a b : ℝ) (hab : a ≤ b)
      (hiff : ∀ y : EuclideanSpace ℝ (Fin 1),
        (y ∈ Λ₃ ∧ |x₁ 0 - y 0| ≤ 1) ↔ coordOneMeasEquiv y ∈ Icc a b) :
      (∫ y in Λ₃, (boltzmannExp β (Φ x₁ y) - 1)) = -(b - a) := by
    have heq : Λ₃.indicator (fun y ↦ boltzmannExp β (Φ x₁ y) - 1) =
        fun y ↦ (Icc a b).indicator (fun _ ↦ (-1 : ℝ)) (coordOneMeasEquiv y) := by
      ext y; by_cases hy : y ∈ Λ₃
      · rw [Set.indicator_of_mem hy, show Φ = hardCorePotential 1 1 from rfl,
          hardCorePotential_def, radialPotential_apply, dist_euclidean_fin_one]
        by_cases hd : |x₁ 0 - y 0| ≤ 1
        · rw [ite_eq_left_iff.mpr fun h ↦ absurd hd h, boltzmannExp_top, zero_sub,
            Set.indicator_of_mem ((hiff y).mp ⟨hy, hd⟩)]
        · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hd, boltzmannExp_zero, sub_self,
            Set.indicator_of_notMem fun h ↦ hd ((hiff y).mpr h).2]
      · rw [Set.indicator_of_notMem hy, Set.indicator_of_notMem fun h ↦ hy ((hiff y).mpr h).1]
    rw [← integral_indicator measurableSet_Λ₃, heq,
      volume_preserving_coordOneMeasEquiv.integral_comp coordOneMeasEquiv.measurableEmbedding
        ((Icc a b).indicator fun _ ↦ (-1 : ℝ)),
      integral_indicator_const _ measurableSet_Icc, smul_eq_mul, measureReal_def, Real.volume_Icc,
      ENNReal.toReal_ofReal (sub_nonneg.mpr hab)]; ring
  have h0 : (∫ y in Λ₃, (boltzmannExp β (Φ x₀ y) - 1)) = -(1 - 0) :=
    hint_Icc x₀ 0 1 (by norm_num) fun y ↦ by
      simp only [mem_Λ₃, coordOneMeasEquiv_apply, Set.mem_Icc, show x₀ 0 = 0 from rfl,
        zero_sub, abs_neg]
      exact ⟨fun ⟨⟨h0, _⟩, h⟩ ↦ ⟨h0, (abs_le.mp h).2⟩,
        fun ⟨h0, h1⟩ ↦ ⟨⟨h0, by linarith⟩, abs_le.mpr ⟨by linarith, h1⟩⟩⟩
  have hm : (∫ y in Λ₃, (boltzmannExp β (Φ xm y) - 1)) = -(5 / 2 - 1 / 2) :=
    hint_Icc xm (1 / 2) (5 / 2) (by norm_num) fun y ↦ by
      simp only [mem_Λ₃, coordOneMeasEquiv_apply, Set.mem_Icc, show xm 0 = 3 / 2 from rfl]
      exact ⟨fun ⟨_, h⟩ ↦ ⟨by linarith [(abs_le.mp h).2], by linarith [(abs_le.mp h).1]⟩,
        fun ⟨_, _⟩ ↦ ⟨⟨by linarith, by linarith⟩, abs_le.mpr ⟨by linarith, by linarith⟩⟩⟩
  have r0 : rhs x₀ = 1 := by dsimp [rhs]; rw [hact, h0]; norm_num
  have rm : rhs xm = 1 / 2 := by dsimp [rhs]; rw [hact, hm]; norm_num
  exact ⟨⟨r0, by rw [r0]; norm_num⟩, ⟨rm, by rw [rm]; norm_num⟩⟩

/-- **Saturated-cardinality 2-point correlation positivity**: at `|η| = N = 2`,
`ρ_{[0, 3]}^{(2)}({0, 2}) = 1 / 2 ≠ 0`, confirming vanishing holds for `|η| > N` rather than
`|η| ≥ N`. -/
theorem canonicalCorrelation_hardCore_Icc_two_pair_pos (β : ℝ) :
    let η : Finset (EuclideanSpace ℝ (Fin 1)) := {0, toLp 2 fun _ : Fin 1 ↦ (2 : ℝ)}
    η.card = 2 ∧
      canonicalCorrelation (volume : Measure (EuclideanSpace ℝ (Fin 1)))
        (hardCorePotential 1 1) β Λ₃ 2 η = 1 / 2 ∧
      canonicalCorrelation (volume : Measure (EuclideanSpace ℝ (Fin 1)))
        (hardCorePotential 1 1) β Λ₃ 2 η ≠ 0 := by
  intro η
  have hne : (0 : EuclideanSpace ℝ (Fin 1)) ≠ toLp 2 fun _ : Fin 1 ↦ (2 : ℝ) :=
    ne_of_coord_zero_ne (by norm_num)
  have hcard : η.card = 2 := Finset.card_pair hne
  have heval : canonicalCorrelation (volume : Measure (EuclideanSpace ℝ (Fin 1)))
      (hardCorePotential 1 1) β Λ₃ 2 η = 1 / 2 := by
    rw [canonicalCorrelation_def, ite_eq_left_iff.mpr fun h ↦ absurd hcard.le h, hcard,
      Nat.sub_self, Nat.factorial_zero, Nat.cast_one, mul_one,
      canonicalPartitionFun_hardCore_Icc_two,
      show (fun x : Fin 0 → EuclideanSpace ℝ (Fin 1) ↦
          (Set.univ.pi fun _ : Fin 0 ↦ Λ₃).indicator (fun x ↦ boltzmannExp β
            (configEnergy (hardCorePotential 1 1) (η ∪ Finset.univ.image x))) x) = fun _ ↦ 1 from
        funext fun x ↦ by
          rw [Set.indicator_of_mem (fun i _ ↦ i.elim0), Finset.univ_eq_empty, Finset.image_empty,
            Finset.union_empty, configEnergy_pair (isSymmetricPotential_hardCorePotential 1 1) hne,
            hardCorePotential_def, radialPotential_apply,
            ite_eq_right_iff.mpr fun h ↦ absurd h (by rw [dist_euclidean_fin_one]; norm_num),
            boltzmannExp_zero],
      integral_const, measureReal_def, measure_pi_fin_zero_univ, ENNReal.toReal_one, one_smul]
    norm_num
  exact ⟨hcard, heval, by rw [heval]; norm_num⟩

/-! ### 4. Erratum 3: Rooted 2-connected diagram conditions (`Remark 2` / `Proposition 4.2`) -/

private lemma symMayerEdge_hardCore10 {a b : EuclideanSpace ℝ (Fin 1)}
    (hda : |a 0 - b 0| ≤ 10) : symMayerEdge (hardCorePotential 1 10) 1 s(a, b) = -1 := by
  rw [symMayerEdge_mk (isSymmetricPotential_hardCorePotential 1 10), hardCorePotential_def,
    radialPotential_apply, dist_euclidean_fin_one, ite_eq_left_iff.mpr fun h ↦ absurd hda h,
    boltzmannExp_top]; norm_num

private lemma isBiconnected_of_triangle {V : Type*} (H : SimpleGraph V) (a b c : V)
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) (hmem : ∀ u : V, u = a ∨ u = b ∨ u = c)
    (hadj : ∀ u v : V, H.Adj u v ↔ u ≠ v) : H.IsBiconnected := by
  classical
  let e : V ≃ Fin 3 :=
    { toFun := fun u ↦ if u = a then 0 else if u = b then 1 else 2
      invFun := ![a, b, c]
      left_inv := fun u ↦ by
        rcases hmem u with rfl | rfl | rfl <;> simp [hab.symm, hac.symm, hbc.symm]
      right_inv := fun i ↦ by fin_cases i <;> simp [hab.symm, hac.symm, hbc.symm] }
  exact (SimpleGraph.Iso.isBiconnected_iff ⟨e, by
    simp [SimpleGraph.completeGraph_eq_top, hadj, e.injective.eq_iff]⟩).mp
    SimpleGraph.isBiconnected_completeGraph_fin3

private lemma diagramWeight_triangle_hardCore10
    {η γ : Finset (EuclideanSpace ℝ (Fin 1))} (G : SimpleGraph ↥(η ∪ γ))
    (a b c : ↥(η ∪ γ)) (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (hadj : ∀ u v : ↥(η ∪ γ),
      G.Adj u v ↔ u ≠ v ∧ (u = a ∨ u = b ∨ u = c) ∧ (v = a ∨ v = b ∨ v = c))
    (hf_ab : symMayerEdge (hardCorePotential 1 10) 1 s(a.1, b.1) = -1)
    (hf_ac : symMayerEdge (hardCorePotential 1 10) 1 s(a.1, c.1) = -1)
    (hf_bc : symMayerEdge (hardCorePotential 1 10) 1 s(b.1, c.1) = -1) :
    diagramWeight (hardCorePotential 1 10) 1 G = -1 := by
  classical
  have hedge : G.edgeFinset = {s(a, b), s(a, c), s(b, c)} := by
    ext e; induction e using Sym2.ind with | _ u v =>
      simp only [SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet, hadj,
        Finset.mem_insert, Finset.mem_singleton, Sym2.eq_iff]
      refine ⟨fun ⟨huv, hu, hv⟩ ↦ ?_, fun h ↦ ?_⟩
      · rcases hu with rfl | rfl | rfl <;> rcases hv with rfl | rfl | rfl <;>
          first | exact (huv rfl).elim | simp
      · rcases h with (h | h) | (h | h) | (h | h) <;> rcases h with ⟨rfl, rfl⟩ <;>
          simp [hab, hab.symm, hac, hac.symm, hbc, hbc.symm]
  rw [diagramWeight_eq_prod_edgeFinset, hedge,
    Finset.prod_insert (by simp [hab, hab.symm, hac, hbc]),
    Finset.prod_insert (Finset.notMem_singleton.mpr (by simp [hab, hac])), Finset.prod_singleton]
  change symMayerEdge (hardCorePotential 1 10) 1 s(a.1, b.1) *
    (symMayerEdge (hardCorePotential 1 10) 1 s(a.1, c.1) *
      symMayerEdge (hardCorePotential 1 10) 1 s(b.1, c.1)) = -1
  rw [hf_ab, hf_ac, hf_bc]; norm_num

/-- **Singleton-root triangle counterexample** on `EuclideanSpace ℝ (Fin 1)` with
`Φ = hardCorePotential 1 10`, `η = {0}`, `γ = {2, 4}`: the complete graph `G = ⊤` has no `η–η`
edges, is biconnected, gives every vertex of `γ` degree at least `2`, and has
`diagramWeight Φ 1 G = -1 ≠ 0`, yet `¬ IsVirialDiagram η γ G` and `virialGraphKernel Φ 1 1 η γ = 0`.
-/
theorem erratumRemark2_singleton_triangle :
    let x₁ : EuclideanSpace ℝ (Fin 1) := 0
    let y₁ : EuclideanSpace ℝ (Fin 1) := toLp 2 fun _ : Fin 1 ↦ (2 : ℝ)
    let y₂ : EuclideanSpace ℝ (Fin 1) := toLp 2 fun _ : Fin 1 ↦ (4 : ℝ)
    let η : Finset (EuclideanSpace ℝ (Fin 1)) := {x₁}
    let γ : Finset (EuclideanSpace ℝ (Fin 1)) := {y₁, y₂}
    let Φ := hardCorePotential 1 10
    let G : SimpleGraph ↥(η ∪ γ) := ⊤
    Disjoint η γ ∧ (∀ u v : ↥(η ∪ γ), u.1 ∈ η → v.1 ∈ η → ¬ G.Adj u v) ∧
      G.IsBiconnected ∧ (∀ y : ↥(η ∪ γ), y.1 ∈ γ → 2 ≤ G.degree y) ∧
      diagramWeight Φ 1 G = -1 ∧ diagramWeight Φ 1 G ≠ 0 ∧
      ¬ IsVirialDiagram η γ G ∧ virialGraphKernel Φ 1 1 η γ = 0 := by
  intro x₁ y₁ y₂ η γ Φ G
  have hx1y1 := ne_of_coord_zero_ne (by norm_num [x₁, y₁] : x₁ 0 ≠ y₁ 0)
  have hx1y2 := ne_of_coord_zero_ne (by norm_num [x₁, y₂] : x₁ 0 ≠ y₂ 0)
  have hy12 := ne_of_coord_zero_ne (by norm_num [y₁, y₂] : y₁ 0 ≠ y₂ 0)
  have hdisj : Disjoint η γ :=
    Finset.disjoint_singleton_left.mpr (by simp [γ, hx1y1, hx1y2])
  let vx₁ : ↥(η ∪ γ) := ⟨x₁, mem_union_left γ (mem_singleton_self x₁)⟩
  let vy₁ : ↥(η ∪ γ) := ⟨y₁, mem_union_right η (mem_insert_self y₁ {y₂})⟩
  let vy₂ : ↥(η ∪ γ) := ⟨y₂, mem_union_right η (mem_insert_of_mem (mem_singleton_self y₂))⟩
  have hv12 : vx₁ ≠ vy₁ := ne_of_apply_ne Subtype.val hx1y1
  have hv13 : vx₁ ≠ vy₂ := ne_of_apply_ne Subtype.val hx1y2
  have hv23 : vy₁ ≠ vy₂ := ne_of_apply_ne Subtype.val hy12
  have hmem (w : ↥(η ∪ γ)) : w = vx₁ ∨ w = vy₁ ∨ w = vy₂ := by
    rcases mem_union.mp w.2 with hw | hw
    · exact Or.inl (Subtype.ext (mem_singleton.mp hw))
    · rcases mem_insert.mp hw with h1 | h2 <;> [exact Or.inr (Or.inl (Subtype.ext h1));
        exact Or.inr (Or.inr (Subtype.ext (mem_singleton.mp h2)))]
  have hw : diagramWeight Φ 1 G = -1 := diagramWeight_triangle_hardCore10 G vx₁ vy₁ vy₂
    hv12 hv13 hv23 (fun u v ↦ by simp [G, hmem u, hmem v])
    (symMayerEdge_hardCore10 (by change |(0 : ℝ) - 2| ≤ 10; norm_num))
    (symMayerEdge_hardCore10 (by change |(0 : ℝ) - 4| ≤ 10; norm_num))
    (symMayerEdge_hardCore10 (by change |(2 : ℝ) - 4| ≤ 10; norm_num))
  have hdeg : ∀ y : ↥(η ∪ γ), y.1 ∈ γ → 2 ≤ G.degree y := fun y hy ↦ by
    rw [← G.card_neighborFinset_eq_degree]; rcases mem_insert.mp hy with hy1 | hy2
    · have heq : y = vy₁ := Subtype.ext hy1; subst heq
      exact Finset.one_lt_card.mpr ⟨vx₁, (G.mem_neighborFinset _ _).mpr hv12.symm,
        vy₂, (G.mem_neighborFinset _ _).mpr hv23, hv13⟩
    · have heq : y = vy₂ := Subtype.ext (mem_singleton.mp hy2); subst heq
      exact Finset.one_lt_card.mpr ⟨vx₁, (G.mem_neighborFinset _ _).mpr hv13.symm,
        vy₁, (G.mem_neighborFinset _ _).mpr hv23.symm, hv12⟩
  refine ⟨hdisj, fun u v hu hv hadj ↦ hadj (Subtype.ext ((mem_singleton.mp hu).trans
      (mem_singleton.mp hv).symm)),
    isBiconnected_of_triangle G vx₁ vy₁ vy₂ hv12 hv13 hv23 hmem fun _ _ ↦ Iff.rfl,
    hdeg, hw, by rw [hw]; norm_num, fun hvir ↦ (Finset.notMem_empty G) (by
      rw [← virialDiagrams_singleton_left_of_ne_empty hdisj (insert_ne_empty y₁ {y₂})]
      exact mem_virialDiagrams.mpr hvir),
    virialGraphKernel_singleton_of_ne_empty Φ 1 1 x₁ (insert_ne_empty y₁ {y₂})⟩

/-- **Cut-vertex root counterexample** on `EuclideanSpace ℝ (Fin 1)` with
`Φ = hardCorePotential 1 10`, `η = {0, 6}`, `γ = {2, 4}`: the graph `G` with edges on `{0, 2, 4}`
and isolated root `6` has no `η–η` edges, degree at least `2` on `γ`, biconnected `γ`-component,
and `diagramWeight Φ 1 G = -1 ≠ 0`, yet `x₁ = 0` is a cut vertex of `G ⊔ rootClique η γ`, so
`¬ (G ⊔ rootClique η γ).IsBiconnected` and `¬ IsVirialDiagram η γ G`. -/
theorem erratumRemark2_cutVertex_root :
    let x₁ : EuclideanSpace ℝ (Fin 1) := 0
    let y₁ : EuclideanSpace ℝ (Fin 1) := toLp 2 fun _ : Fin 1 ↦ (2 : ℝ)
    let y₂ : EuclideanSpace ℝ (Fin 1) := toLp 2 fun _ : Fin 1 ↦ (4 : ℝ)
    let x₂ : EuclideanSpace ℝ (Fin 1) := toLp 2 fun _ : Fin 1 ↦ (6 : ℝ)
    let η : Finset (EuclideanSpace ℝ (Fin 1)) := {x₁, x₂}
    let γ : Finset (EuclideanSpace ℝ (Fin 1)) := {y₁, y₂}
    let Φ := hardCorePotential 1 10
    let G : SimpleGraph ↥(η ∪ γ) :=
      { Adj := fun u v ↦ u ≠ v ∧ u.1 ≠ x₂ ∧ v.1 ≠ x₂
        symm := ⟨fun _ _ ⟨h1, h2, h3⟩ ↦ ⟨h1.symm, h3, h2⟩⟩
        loopless := ⟨fun _ h ↦ h.1 rfl⟩ }
    let vx₁ : ↥(η ∪ γ) := ⟨x₁, mem_union_left γ (mem_insert_self x₁ {x₂})⟩
    let vx₂ : ↥(η ∪ γ) := ⟨x₂, mem_union_left γ (mem_insert_of_mem (mem_singleton_self x₂))⟩
    Disjoint η γ ∧ (∀ u v : ↥(η ∪ γ), u.1 ∈ η → v.1 ∈ η → ¬ G.Adj u v) ∧
      (∀ y : ↥(η ∪ γ), y.1 ∈ γ → 2 ≤ G.degree y) ∧ G.degree vx₂ = 0 ∧
      (G.induce {w : ↥(η ∪ γ) | w.1 ∈ ({x₁, y₁, y₂} : Finset _)}).IsBiconnected ∧
      diagramWeight Φ 1 G = -1 ∧ diagramWeight Φ 1 G ≠ 0 ∧
      (G ⊔ rootClique η γ).IsCutVertex vx₁ ∧ ¬ (G ⊔ rootClique η γ).IsBiconnected ∧
      ¬ IsVirialDiagram η γ G := by
  intro x₁ y₁ y₂ x₂ η γ Φ G vx₁ vx₂
  have hx1x2 := ne_of_coord_zero_ne (by norm_num [x₁, x₂] : x₁ 0 ≠ x₂ 0)
  have hx1y1 := ne_of_coord_zero_ne (by norm_num [x₁, y₁] : x₁ 0 ≠ y₁ 0)
  have hx1y2 := ne_of_coord_zero_ne (by norm_num [x₁, y₂] : x₁ 0 ≠ y₂ 0)
  have hx2y1 := ne_of_coord_zero_ne (by norm_num [x₂, y₁] : x₂ 0 ≠ y₁ 0)
  have hx2y2 := ne_of_coord_zero_ne (by norm_num [x₂, y₂] : x₂ 0 ≠ y₂ 0)
  have hy12 := ne_of_coord_zero_ne (by norm_num [y₁, y₂] : y₁ 0 ≠ y₂ 0)
  have hdisj : Disjoint η γ := Finset.disjoint_left.mpr fun z hη hγ ↦ by
    simp only [η, γ, Finset.mem_insert, Finset.mem_singleton] at hη hγ
    rcases hη with rfl | rfl <;> rcases hγ with h | h <;>
      first | exact hx1y1 h | exact hx1y2 h | exact hx2y1 h | exact hx2y2 h
  let vy₁ : ↥(η ∪ γ) := ⟨y₁, mem_union_right η (mem_insert_self y₁ {y₂})⟩
  let vy₂ : ↥(η ∪ γ) := ⟨y₂, mem_union_right η (mem_insert_of_mem (mem_singleton_self y₂))⟩
  have hv12 : vx₁ ≠ vy₁ := ne_of_apply_ne Subtype.val hx1y1
  have hv13 : vx₁ ≠ vy₂ := ne_of_apply_ne Subtype.val hx1y2
  have hv23 : vy₁ ≠ vy₂ := ne_of_apply_ne Subtype.val hy12
  have hv1x2 : vx₁ ≠ vx₂ := ne_of_apply_ne Subtype.val hx1x2
  have hmem4 (w : ↥(η ∪ γ)) : w = vx₁ ∨ w = vy₁ ∨ w = vy₂ ∨ w = vx₂ := by
    rcases mem_union.mp w.2 with h | h <;> rcases mem_insert.mp h with h1 | h2 <;>
      [exact .inl (Subtype.ext h1); exact .inr (.inr (.inr (Subtype.ext (mem_singleton.mp h2))));
       exact .inr (.inl (Subtype.ext h1));
       exact .inr (.inr (.inl (Subtype.ext (mem_singleton.mp h2))))]
  have hno_root : ∀ u v : ↥(η ∪ γ), u.1 ∈ η → v.1 ∈ η → ¬ G.Adj u v := fun u v hu hv ⟨huv,
      hux2, hvx2⟩ ↦ (mem_insert.mp hu).elim (fun h1 ↦ (mem_insert.mp hv).elim
        (fun h3 ↦ huv (Subtype.ext (h1.trans h3.symm))) (fun h4 ↦ hvx2 (mem_singleton.mp h4)))
      (fun h2 ↦ hux2 (mem_singleton.mp h2))
  have hdeg : ∀ y : ↥(η ∪ γ), y.1 ∈ γ → 2 ≤ G.degree y := fun y hy ↦ by
    rw [← G.card_neighborFinset_eq_degree]; rcases mem_insert.mp hy with hy1 | hy2
    · have heq : y = vy₁ := Subtype.ext hy1; subst heq
      exact Finset.one_lt_card.mpr ⟨vx₁, (G.mem_neighborFinset _ _).mpr ⟨hv12.symm, hx2y1.symm,
        hx1x2⟩, vy₂, (G.mem_neighborFinset _ _).mpr ⟨hv23, hx2y1.symm, hx2y2.symm⟩, hv13⟩
    · have heq : y = vy₂ := Subtype.ext (mem_singleton.mp hy2); subst heq
      exact Finset.one_lt_card.mpr ⟨vx₁, (G.mem_neighborFinset _ _).mpr ⟨hv13.symm, hx2y2.symm,
        hx1x2⟩, vy₁, (G.mem_neighborFinset _ _).mpr ⟨hv23.symm, hx2y2.symm, hx2y1.symm⟩, hv12⟩
  have hdeg_x2 : G.degree vx₂ = 0 := by
    rw [← G.card_neighborFinset_eq_degree, Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
    exact fun z hz ↦ ((G.mem_neighborFinset vx₂ z).mp hz).2.1 rfl
  let C : Set ↥(η ∪ γ) := {w : ↥(η ∪ γ) | w.1 ∈ ({x₁, y₁, y₂} : Finset _)}
  have hnot_x2 : ∀ w : ↥(η ∪ γ), (w = vx₁ ∨ w = vy₁ ∨ w = vy₂) → w.1 ≠ x₂ := by
    rintro w (rfl | rfl | rfl) <;> [exact hx1x2; exact hx2y1.symm; exact hx2y2.symm]
  have hbi_C : (G.induce C).IsBiconnected := by
    have hC (z : C) : z.1 = vx₁ ∨ z.1 = vy₁ ∨ z.1 = vy₂ :=
      (Finset.mem_insert.mp z.2).elim (fun h ↦ .inl (Subtype.ext h)) fun h ↦
        (Finset.mem_insert.mp h).elim (fun h ↦ .inr (.inl (Subtype.ext h)))
          fun h ↦ .inr (.inr (Subtype.ext (Finset.mem_singleton.mp h)))
    refine isBiconnected_of_triangle (G.induce C) ⟨vx₁, by simp [C, vx₁]⟩ ⟨vy₁, by simp [C, vy₁]⟩
      ⟨vy₂, by simp [C, vy₂]⟩ (ne_of_apply_ne Subtype.val hv12) (ne_of_apply_ne Subtype.val hv13)
      (ne_of_apply_ne Subtype.val hv23) (fun u ↦ (hC u).elim (fun h ↦ .inl (Subtype.ext h))
        fun h ↦ h.elim (fun h ↦ .inr (.inl (Subtype.ext h))) fun h ↦ .inr (.inr (Subtype.ext h)))
      (fun u v ↦ ⟨fun h heq ↦ h.1 (congrArg Subtype.val heq), fun h ↦ ⟨fun heq ↦
        h (Subtype.ext heq), hnot_x2 u.1 (hC u), hnot_x2 v.1 (hC v)⟩⟩)
  have hw : diagramWeight Φ 1 G = -1 := diagramWeight_triangle_hardCore10 G vx₁ vy₁ vy₂
    hv12 hv13 hv23 (fun u v ↦ ⟨fun ⟨huv, hux2, hvx2⟩ ↦ ⟨huv,
        (hmem4 u).imp_right (·.imp_right (·.elim id fun hu4 ↦ (hux2 (hu4 ▸ rfl)).elim)),
        (hmem4 v).imp_right (·.imp_right (·.elim id fun hv4 ↦ (hvx2 (hv4 ▸ rfl)).elim))⟩,
      fun ⟨huv, hu, hv⟩ ↦ ⟨huv, hnot_x2 u hu, hnot_x2 v hv⟩⟩)
    (symMayerEdge_hardCore10 (by change |(0 : ℝ) - 2| ≤ 10; norm_num))
    (symMayerEdge_hardCore10 (by change |(0 : ℝ) - 4| ≤ 10; norm_num))
    (symMayerEdge_hardCore10 (by change |(2 : ℝ) - 4| ≤ 10; norm_num))
  let H := G ⊔ rootClique η γ
  have hH_conn : H.Connected := by
    have to_vx1 (z : ↥(η ∪ γ)) : H.Reachable z vx₁ := by
      rcases hmem4 z with rfl | rfl | rfl | rfl <;> first | exact .rfl |
        exact SimpleGraph.Adj.reachable (Or.inl ⟨hv12.symm, hx2y1.symm, hx1x2⟩) |
        exact SimpleGraph.Adj.reachable (Or.inl ⟨hv13.symm, hx2y2.symm, hx1x2⟩) |
        exact SimpleGraph.Adj.reachable (Or.inr (rootClique_adj.mpr ⟨hv1x2.symm,
          mem_insert_of_mem (mem_singleton_self x₂), mem_insert_self x₁ {x₂}⟩))
    exact { preconnected := fun u v ↦ (to_vx1 u).trans (to_vx1 v).symm, nonempty := ⟨vx₁⟩ }
  have hcut : H.IsCutVertex vx₁ := by
    rw [hH_conn.isCutVertex_iff_not_preconnected]; intro hpre
    obtain ⟨p⟩ := hpre ⟨vx₂, hv1x2.symm⟩ ⟨vy₁, hv12.symm⟩
    have hreach_eq : ∀ {b : ({vx₁}ᶜ : Set ↥(η ∪ γ))},
        (H.induce {vx₁}ᶜ).Walk ⟨vx₂, hv1x2.symm⟩ b → b = ⟨vx₂, hv1x2.symm⟩ := fun q ↦ by
      cases q with | nil => rfl | @cons _ z _ hadj _ =>
        rcases (hadj : H.Adj vx₂ z.1) with hG | hrc
        · exact (hG.2.1 rfl).elim
        · obtain ⟨hne, _, hzη⟩ := rootClique_adj.mp hrc
          rcases mem_insert.mp hzη with h1 | h2 <;> [exact (z.2 (Subtype.ext h1)).elim;
            exact (hne (Subtype.ext (mem_singleton.mp h2).symm)).elim]
    exact hx2y1 (congrArg (fun z : ({vx₁}ᶜ : Set ↥(η ∪ γ)) ↦ z.1.1) (hreach_eq p)).symm
  have hnot_bi : ¬ H.IsBiconnected := fun hbi ↦ hbi.not_isCutVertex vx₁ hcut
  refine ⟨hdisj, hno_root, hdeg, hdeg_x2, hbi_C, hw, by rw [hw]; norm_num, hcut, hnot_bi,
    fun hvir ↦ hnot_bi ((isVirialDiagram_iff_isBiconnected_sup_rootClique hdisj
      (insert_nonempty y₁ {y₂}) G).mp hvir).2.2⟩

end Papers.arxiv_2205_07095
