module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Aldo Gael Carranza, Sanath Kumar
   Krishnamurthy, Susan Athey, "Flexible and Efficient Contextual Bandits with Heterogeneous
   Treatment Effect Oracles", arXiv:2203.16668 (v2), https://arxiv.org/abs/2203.16668. Original
   paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2203_16668.RLossProperties
public import Papers.arxiv_2203_16668.RegretGuarantee
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Normed.Lp.MeasurableSpace

import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Tactic.Linarith

/-!
# Linear Treatment Effect Class, Dyadic Regret Rate, and Concrete Benchmark Instantiations

Formalizes `Example 1` (Section 5) and benchmark instantiations (Section 6) of `arXiv:2203.16668v2`
under standard Lean axioms.

## Main declarations
- `Papers.arxiv_2203_16668.linearTreatmentEffectModel`,
  `Papers.arxiv_2203_16668.linearTreatmentEffectClass`,
  `Papers.arxiv_2203_16668.linearFeatureClass`,
  `Papers.arxiv_2203_16668.UnitFeatureSpace`,
  `Papers.arxiv_2203_16668.unitFeatureLinearClass`,
  `Papers.arxiv_2203_16668.residualFeature`,
  `Papers.arxiv_2203_16668.rLossRisk_linearModel_eq_residual_ls`,
  `Papers.arxiv_2203_16668.empRLossRisk_linearModel_eq_residual_ls`,
  `Papers.arxiv_2203_16668.mem_linearFeatureClass_residual_ls`.
- `Papers.arxiv_2203_16668.linearEstRate`, `Papers.arxiv_2203_16668.dyadic_linear_rate_sum_le`,
  `Papers.arxiv_2203_16668.hteigw_parametric_dyadic_traj_regret_bound`,
  `Papers.arxiv_2203_16668.hteigw_linear_dyadic_traj_regret_bound`,
  `Papers.arxiv_2203_16668.hteigw_unitFeatureSpace_dyadic_traj_regret_bound`.
- `Papers.arxiv_2203_16668.benchmarkBanditDist`,
  `Papers.arxiv_2203_16668.benchmarkRealizable_rLoss_zero_lt_sqLoss`,
  `Papers.arxiv_2203_16668.benchmarkRealizable_traj_regret_bound`,
  `Papers.arxiv_2203_16668.benchmarkMisspec_strict_separation`,
  `Papers.arxiv_2203_16668.benchmarkMisspec_traj_regret_bound`.

## Source correspondence
- Section 5, `Example 1` (lines 326–332): linear treatment effect class, residual least squares,
  and closed-form $\mathcal{O}(\sqrt{K T (d + \log T)} + \sqrt{K B}\, T)$ dyadic regret bound.
- Section 6 (, lines 349–415): realizable and misspecified benchmarks.

## Formalization Notes
None.
-/

public section
noncomputable section
open MeasureTheory ProbabilityTheory Finset Set
open scoped BigOperators ENNReal NNReal unitInterval
namespace Papers.arxiv_2203_16668

/-! ### 1. Linear Treatment Effect Models and Residual Least-Squares Reduction (`Example 1`) -/
section LinearTreatmentEffects
section RawLinear
variable {A : Type*} {d : ℕ}
/-- Linear treatment effect model $g_\theta(x, a) \coloneqq \langle \theta, x_a \rangle$. -/
def linearTreatmentEffectModel (θ : EuclideanSpace ℝ (Fin d))
    (x : A → EuclideanSpace ℝ (Fin d)) (a : A) : ℝ := inner ℝ θ (x a)
/-- Definitional unfolding of `linearTreatmentEffectModel`. -/
theorem linearTreatmentEffectModel_def (θ : EuclideanSpace ℝ (Fin d))
    (x : A → EuclideanSpace ℝ (Fin d)) (a : A) :
    linearTreatmentEffectModel θ x a = inner ℝ θ (x a) := by rfl
/-- Pointwise evaluation of `linearTreatmentEffectModel`. -/
@[simp, grind =] theorem linearTreatmentEffectModel_apply (θ : EuclideanSpace ℝ (Fin d))
    (x : A → EuclideanSpace ℝ (Fin d)) (a : A) :
    linearTreatmentEffectModel θ x a = inner ℝ θ (x a) := by rfl
/-- Unit-ball linear treatment effect class $\{(x, a) \mapsto \langle\theta, x_a\rangle\}$. -/
def linearTreatmentEffectClass : Set ((A → EuclideanSpace ℝ (Fin d)) → A → ℝ) :=
  {g | ∃ θ : EuclideanSpace ℝ (Fin d), ‖θ‖ ≤ 1 ∧ g = linearTreatmentEffectModel θ}
/-- Definitional unfolding of `linearTreatmentEffectClass`. -/
theorem linearTreatmentEffectClass_def : linearTreatmentEffectClass (A := A) (d := d) =
    {g | ∃ θ : EuclideanSpace ℝ (Fin d), ‖θ‖ ≤ 1 ∧ g = linearTreatmentEffectModel θ} := by rfl
/-- Membership characterization of `linearTreatmentEffectClass`. -/
@[simp, grind =] theorem mem_linearTreatmentEffectClass_iff
    {g : (A → EuclideanSpace ℝ (Fin d)) → A → ℝ} : g ∈ linearTreatmentEffectClass ↔
      ∃ θ : EuclideanSpace ℝ (Fin d), ‖θ‖ ≤ 1 ∧ g = linearTreatmentEffectModel θ := Iff.rfl
end RawLinear
/-- Canonical unit-ball context feature space (`Example 1`, Section 5). -/
abbrev UnitFeatureSpace (A : Type*) (d : ℕ) : Type _ :=
  {x : A → EuclideanSpace ℝ (Fin d) // ∀ a, ‖x a‖ ≤ 1}
/-- Unit-ball linear treatment effect class induced by a feature map `feat`. -/
def linearFeatureClass {X A : Type*} {d : ℕ}
    (feat : X → A → EuclideanSpace ℝ (Fin d)) : Set (X → A → ℝ) :=
  {g | ∃ θ : EuclideanSpace ℝ (Fin d), ‖θ‖ ≤ 1 ∧
    g = fun x a ↦ linearTreatmentEffectModel θ (feat x) a}
/-- Definitional unfolding of `linearFeatureClass`. -/
theorem linearFeatureClass_def {X A : Type*} {d : ℕ}
    (feat : X → A → EuclideanSpace ℝ (Fin d)) :
    linearFeatureClass feat = {g | ∃ θ : EuclideanSpace ℝ (Fin d), ‖θ‖ ≤ 1 ∧
      g = fun x a ↦ linearTreatmentEffectModel θ (feat x) a} := by rfl
/-- Membership characterization of `linearFeatureClass`. -/
@[simp, grind =] theorem mem_linearFeatureClass_iff {X A : Type*} {d : ℕ}
    {feat : X → A → EuclideanSpace ℝ (Fin d)} {g : X → A → ℝ} :
    g ∈ linearFeatureClass feat ↔
      ∃ θ : EuclideanSpace ℝ (Fin d), ‖θ‖ ≤ 1 ∧
        g = fun x a ↦ linearTreatmentEffectModel θ (feat x) a := Iff.rfl
/-- Linear feature models on a measurable unit-ball map satisfy `IsBoundedMeasurableModel`. -/
theorem isBoundedMeasurableModel_linearFeature {X A : Type*} [MeasurableSpace X] {d : ℕ}
    (θ : EuclideanSpace ℝ (Fin d)) {feat : X → A → EuclideanSpace ℝ (Fin d)}
    (hfeat_meas : ∀ a, Measurable (fun x ↦ feat x a)) (hfeat_norm : ∀ x a, ‖feat x a‖ ≤ 1) :
    IsBoundedMeasurableModel (fun x a ↦ linearTreatmentEffectModel θ (feat x) a) :=
  (isBoundedMeasurableModel_iff _).mpr
    ⟨fun a ↦ ((continuous_const.inner continuous_id).measurable).comp (hfeat_meas a), ‖θ‖,
      fun x a ↦ (abs_real_inner_le_norm θ (feat x a)).trans
        ((mul_le_mul_of_nonneg_left (hfeat_norm x a) (norm_nonneg θ)).trans_eq (mul_one ‖θ‖))⟩
/-- Every model in `linearFeatureClass feat` is a bounded measurable model. -/
theorem isBoundedMeasurableModel_linearFeatureClass {X A : Type*} [MeasurableSpace X] {d : ℕ}
    {feat : X → A → EuclideanSpace ℝ (Fin d)}
    (hfeat_meas : ∀ a, Measurable (fun x ↦ feat x a)) (hfeat_norm : ∀ x a, ‖feat x a‖ ≤ 1)
    {g : X → A → ℝ} (hg : g ∈ linearFeatureClass feat) :
    IsBoundedMeasurableModel g := by
  obtain ⟨θ, _, rfl⟩ := hg
  exact isBoundedMeasurableModel_linearFeature θ hfeat_meas hfeat_norm
/-- Unit-ball linear models restricted to `UnitFeatureSpace A d` are bounded measurable models. -/
theorem isBoundedMeasurableModel_unitFeatureSpace {A : Type*} {d : ℕ}
    {g : (A → EuclideanSpace ℝ (Fin d)) → A → ℝ} (hg : g ∈ linearTreatmentEffectClass) :
    IsBoundedMeasurableModel (fun x : UnitFeatureSpace A d ↦ g x.1) := by
  obtain ⟨θ, _, rfl⟩ := hg
  exact isBoundedMeasurableModel_linearFeature θ
    (fun a ↦ (measurable_pi_apply a).comp measurable_subtype_coe) (fun x a ↦ x.2 a)
/-- Unit-ball linear treatment effect class viewed directly on `UnitFeatureSpace A d`. -/
def unitFeatureLinearClass (A : Type*) (d : ℕ) : Set (UnitFeatureSpace A d → A → ℝ) :=
  {g | ∃ f ∈ linearTreatmentEffectClass (A := A) (d := d), g = fun x ↦ f x.1}
/-- `unitFeatureLinearClass A d` equals `linearFeatureClass` for coordinate projection. -/
theorem unitFeatureLinearClass_eq_linearFeatureClass (A : Type*) (d : ℕ) :
    unitFeatureLinearClass A d = linearFeatureClass (fun (x : UnitFeatureSpace A d) a ↦ x.1 a) := by
  ext g
  constructor
  · rintro ⟨_, ⟨θ, hθ, rfl⟩, rfl⟩
    exact ⟨θ, hθ, rfl⟩
  · rintro ⟨θ, hθ, rfl⟩
    exact ⟨linearTreatmentEffectModel θ, ⟨θ, hθ, rfl⟩, rfl⟩
section ResidualOLS
variable {X : Type*} [MeasurableSpace X] {A : Type*} [Fintype A] [MeasurableSpace A] {d : ℕ}
/-- Propensity-centered residual treatment feature vector $\tilde{x}(p, x, a)$. -/
def residualFeature (feat : X → A → EuclideanSpace ℝ (Fin d)) (p : Kernel X A) (x : X) (a : A) :
    EuclideanSpace ℝ (Fin d) := feat x a - ∑ a' : A, (p x).real {a'} • feat x a'
/-- Definitional unfolding of `residualFeature`. -/
theorem residualFeature_def (feat : X → A → EuclideanSpace ℝ (Fin d)) (p : Kernel X A) (x : X)
    (a : A) : residualFeature feat p x a = feat x a - ∑ a' : A, (p x).real {a'} • feat x a' := by
  rfl
/-- Pointwise evaluation of `residualFeature`. -/
@[simp, grind =] theorem residualFeature_apply (feat : X → A → EuclideanSpace ℝ (Fin d))
    (p : Kernel X A) (x : X) (a : A) :
    residualFeature feat p x a = feat x a - ∑ a' : A, (p x).real {a'} • feat x a' := by rfl
/-- Robinson centering of linear feature models equals inner product with `residualFeature`. -/
theorem centeredModel_linearFeature_eq_inner (feat : X → A → EuclideanSpace ℝ (Fin d))
    (p : Kernel X A) (θ : EuclideanSpace ℝ (Fin d)) (x : X) (a : A) :
    centeredModel p (fun x' a' ↦ inner ℝ θ (feat x' a')) x a =
      inner ℝ θ (residualFeature feat p x a) := by
  rw [centeredModel_apply, residualFeature_apply, inner_sub_right, inner_sum]
  exact congrArg _ (Finset.sum_congr rfl fun a' _ ↦ (real_inner_smul_right _ _ _).symm)
/-- Population $R$-loss reduction to residual ordinary least squares (`Example 1`, Section 5). -/
theorem rLossRisk_linearModel_eq_residual_ls (D : Measure (X × (A → unitInterval)))
    (p : Kernel X A) (μhat : X → ℝ) (feat : X → A → EuclideanSpace ℝ (Fin d))
    (θ : EuclideanSpace ℝ (Fin d)) :
    rLossRisk D p μhat (fun x a ↦ linearTreatmentEffectModel θ (feat x) a) =
      ∫ z, ((z.2.2 : ℝ) - μhat z.1 - inner ℝ θ (residualFeature feat p z.1 z.2.1)) ^ 2
        ∂(inducedDataDist D p) := by
  rw [rLossRisk_def]
  simp_rw [linearTreatmentEffectModel_apply, centeredModel_linearFeature_eq_inner]
/-- Empirical $R$-loss reduction to residual ordinary least squares (`Example 1`, Section 5). -/
theorem empRLossRisk_linearModel_eq_residual_ls (p : Kernel X A) (n : ℕ) (μhat : Fin n → X → ℝ)
    (𝒟 : Fin n → X × A × unitInterval) (feat : X → A → EuclideanSpace ℝ (Fin d))
    (θ : EuclideanSpace ℝ (Fin d)) :
    empRLossRisk p n μhat 𝒟 (fun x a ↦ linearTreatmentEffectModel θ (feat x) a) =
      (∑ t : Fin n, (((𝒟 t).2.2 : ℝ) - μhat t (𝒟 t).1 -
        inner ℝ θ (residualFeature feat p (𝒟 t).1 (𝒟 t).2.1)) ^ 2) / (n : ℝ) := by
  rw [empRLossRisk_def]
  simp_rw [linearTreatmentEffectModel_apply, centeredModel_linearFeature_eq_inner]
/-- Every model in `linearFeatureClass feat` reduces both population and empirical $R$-loss
objectives to residual ordinary least squares over the unit ball. -/
theorem mem_linearFeatureClass_residual_ls (D : Measure (X × (A → unitInterval)))
    (p : Kernel X A) (μhat : X → ℝ) (n : ℕ) (μhatEmp : Fin n → X → ℝ)
    (𝒟 : Fin n → X × A × unitInterval) (feat : X → A → EuclideanSpace ℝ (Fin d))
    {g : X → A → ℝ} (hg : g ∈ linearFeatureClass feat) :
    ∃ θ : EuclideanSpace ℝ (Fin d), ‖θ‖ ≤ 1 ∧
      rLossRisk D p μhat g =
        ∫ z, ((z.2.2 : ℝ) - μhat z.1 - inner ℝ θ (residualFeature feat p z.1 z.2.1)) ^ 2
          ∂(inducedDataDist D p) ∧
      empRLossRisk p n μhatEmp 𝒟 g =
        (∑ t : Fin n, (((𝒟 t).2.2 : ℝ) - μhatEmp t (𝒟 t).1 -
          inner ℝ θ (residualFeature feat p (𝒟 t).1 (𝒟 t).2.1)) ^ 2) / (n : ℝ) := by
  obtain ⟨θ, hθ, rfl⟩ := hg
  exact ⟨θ, hθ, rLossRisk_linearModel_eq_residual_ls D p μhat feat θ,
    empRLossRisk_linearModel_eq_residual_ls p n μhatEmp 𝒟 feat θ⟩
end ResidualOLS
end LinearTreatmentEffects

/-! ### 2. Closed-Form Dyadic Summation and Linear-Class Trajectory Regret (`Example 1`) -/

section DyadicLinearRegret
/-- Parametric linear estimation rate $c (d + \log(1 / \zeta)) / n$. -/
def linearEstRate (c : ℝ) (d n : ℕ) (ζ : ℝ) : ℝ := c * ((d : ℝ) + Real.log (1 / ζ)) / (n : ℝ)
/-- Definitional unfolding of `linearEstRate`. -/
theorem linearEstRate_def (c : ℝ) (d n : ℕ) (ζ : ℝ) :
    linearEstRate c d n ζ = c * ((d : ℝ) + Real.log (1 / ζ)) / (n : ℝ) := by rfl
/-- Pointwise evaluation of `linearEstRate`. -/
@[simp, grind =] theorem linearEstRate_apply (c : ℝ) (d n : ℕ) (ζ : ℝ) :
    linearEstRate c d n ζ = c * ((d : ℝ) + Real.log (1 / ζ)) / (n : ℝ) := by rfl
/-- Sample-size antitonicity of `linearEstRate c d · ζ` on $\{n \mid 1 \le n\}$. -/
theorem antitoneOn_linearEstRate {c : ℝ} (hc : 0 ≤ c) (d : ℕ) {ζ : ℝ} (hζ : ζ ∈ Set.Ioo 0 1) :
    AntitoneOn (fun n : ℕ ↦ linearEstRate c d n ζ) {n : ℕ | 1 ≤ n} := by
  intro a ha b _ hab; simp only [linearEstRate_apply]
  have hlog : 0 < Real.log (1 / ζ) := Real.log_pos (by rw [lt_div_iff₀ hζ.1, one_mul]; exact hζ.2)
  exact div_le_div_of_nonneg_left (mul_nonneg hc (add_nonneg (Nat.cast_nonneg d) hlog.le))
    (Nat.cast_pos.mpr ha) (Nat.cast_le.mpr hab)
/-- Unconditional antitonicity of the dyadic per-epoch linear rate on $\{m \mid 1 \le m\}$. -/
theorem antitoneOn_dyadic_linearEstRate {c : ℝ} (hc : 0 ≤ c) (d : ℕ)
    {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ ≤ 1) :
    AntitoneOn (fun m : ℕ ↦ linearEstRate c d (2 ^ (m - 1)) (δ / (2 * ((m + 1 : ℕ) : ℝ) ^ 2)))
      {m : ℕ | 1 ≤ m} := by
  have hstep : ∀ n : ℕ, 1 ≤ n →
      linearEstRate c d (2 ^ n) (δ / (2 * ((n + 2 : ℕ) : ℝ) ^ 2)) ≤
        linearEstRate c d (2 ^ (n - 1)) (δ / (2 * ((n + 1 : ℕ) : ℝ) ^ 2)) := fun n hn ↦ by
    simp only [linearEstRate_apply, one_div_div]
    have hn_r : (1 : ℝ) ≤ n := by exact_mod_cast hn
    have harg_le : 2 * ((n + 2 : ℕ) : ℝ) ^ 2 / δ ≤ (2 * ((n + 1 : ℕ) : ℝ) ^ 2 / δ) ^ 2 := by
      push_cast; rw [div_pow, div_le_div_iff₀ hδ0 (sq_pos_of_pos hδ0)]
      have h1 : (4 : ℝ) ≤ ((n : ℝ) + 1) ^ 2 := by nlinarith
      nlinarith [show 2 * ((n : ℝ) + 2) ^ 2 ≤ 4 * ((n : ℝ) + 1) ^ 4 by nlinarith,
        show δ ^ 2 ≤ δ by nlinarith]
    have hlog := (Real.log_le_log (by positivity) harg_le).trans_eq (Real.log_pow _ 2)
    have hnum_le : c * ((d : ℝ) + Real.log (2 * ((n + 2 : ℕ) : ℝ) ^ 2 / δ)) ≤
        2 * (c * ((d : ℝ) + Real.log (2 * ((n + 1 : ℕ) : ℝ) ^ 2 / δ))) := by
      rw [Nat.cast_ofNat] at hlog; nlinarith [Nat.cast_nonneg (α := ℝ) d]
    obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, (Nat.sub_add_cancel hn).symm⟩
    rw [Nat.add_sub_cancel, show ((2 ^ (k + 1) : ℕ) : ℝ) = 2 * ((2 ^ k : ℕ) : ℝ) by
      push_cast; rw [pow_succ']]
    exact (div_le_div_of_nonneg_right hnum_le (by positivity)).trans_eq
      (mul_div_mul_left _ _ (by norm_num))
  intro a ha b hb hab; clear hb
  induction b, hab using Nat.le_induction with
  | base => exact le_rfl
  | succ k hk ih =>
    dsimp only; rw [show k + 1 - 1 = k by omega, show k + 1 + 1 = k + 2 by omega]
    exact (hstep k (ha.trans hk)).trans ih
/-- Positivity of the dyadic per-epoch linear estimation rate for $c > 0$, $\delta \in (0, 1]$. -/
theorem dyadic_linearEstRate_pos {c : ℝ} (hc : 0 < c) (d : ℕ) {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ ≤ 1)
    (m : ℕ) : 0 < linearEstRate c d (2 ^ (m - 1)) (δ / (2 * ((m + 1 : ℕ) : ℝ) ^ 2)) := by
  rw [linearEstRate_apply, one_div_div]
  have hm1 : (1 : ℝ) ≤ ((m + 1 : ℕ) : ℝ) ^ 2 := by
    have hr : (1 : ℝ) ≤ ((m + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos m
    nlinarith
  have hge2 : (2 : ℝ) ≤ 2 * ((m + 1 : ℕ) : ℝ) ^ 2 / δ :=
    (by linarith : (2 : ℝ) ≤ 2 * ((m + 1 : ℕ) : ℝ) ^ 2).trans
      ((div_one _).symm.le.trans (div_le_div_of_nonneg_left (by positivity) hδ0 hδ1))
  have hlog : 0 < Real.log (2 * ((m + 1 : ℕ) : ℝ) ^ 2 / δ) :=
    (Real.log_pos (by norm_num : (1 : ℝ) < 2)).trans_le (Real.log_le_log (by norm_num) hge2)
  have : (0 : ℝ) ≤ d := Nat.cast_nonneg d; positivity
/-- Sufficient scalar condition $2 c (d + \log(8 / \delta)) \le K$ ensuring $1 \le 2\gamma_2$. -/
theorem one_le_two_mul_igwLearningRate_two_of_le {K d : ℕ} {c δ : ℝ} (hc : 0 < c) (hδ0 : 0 < δ)
    (hδ1 : δ ≤ 1) (hK : 2 * (c * ((d : ℝ) + Real.log (8 / δ))) ≤ (K : ℝ)) :
    1 ≤ 2 * igwLearningRate K (linearEstRate c d) δ dyadicTau 2 := by
  change 1 ≤ 2 * igwLearningRate K (linearEstRate c d) δ dyadicTau (1 + 1)
  rw [igwLearningRate_succ K (linearEstRate c d) δ dyadicTau le_rfl, dyadicTau_batch_size le_rfl]
  have hξ_eq : linearEstRate c d (2 ^ (1 - 1)) (δ / (2 * ((1 + 1 : ℕ) : ℝ) ^ 2)) =
      c * ((d : ℝ) + Real.log (8 / δ)) := by rw [linearEstRate_apply, one_div_div]; norm_num
  have hdiv_ge := (le_div_iff₀ (hξ_eq ▸ dyadic_linearEstRate_pos hc d hδ0 hδ1 1)).mpr hK
  rw [hξ_eq, show (2 : ℝ) = Real.sqrt 4 by rw [show (4 : ℝ) = 2 ^ 2 by norm_num,
    Real.sqrt_sq (by norm_num)], ← mul_assoc, ← Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 4),
    show (4 : ℝ) * (1 / 8) = 1 / 2 by norm_num, ← Real.sqrt_mul (by norm_num)]
  conv_lhs => rw [← Real.sqrt_one]
  exact Real.sqrt_le_sqrt (by linarith)
private lemma igwLearningRate_linearEstRate_ratio (K d : ℕ) {c δ : ℝ} (hc : 0 < c) (hδ0 : 0 < δ)
    (hδ1 : δ ≤ 1) (m : ℕ) (hm : 2 ≤ m) :
    igwLearningRate K (linearEstRate c d) δ dyadicTau m ≤
      2 * igwLearningRate K (linearEstRate c d) δ dyadicTau (m + 1) := by
  have hrate_eq : linearEstRate c d =
      fun (n : ℕ) ζ ↦ (c * (d : ℝ) + c * Real.log (1 / ζ)) / (n : ℝ) := by
    ext n ζ; rw [linearEstRate_apply, mul_add]
  rw [hrate_eq]
  exact dyadic_parametric_gamma_ratio K (c * (d : ℝ)) c
    (mul_nonneg hc.le (Nat.cast_nonneg d)) hc hδ0 hδ1 m hm
private lemma sqrt_two_pow_nat (n : ℕ) : Real.sqrt ((2 ^ n : ℕ) : ℝ) = (Real.sqrt 2) ^ n := by
  induction n with
  | zero => simp
  | succ k ih => push_cast at ih ⊢; rw [pow_succ, Real.sqrt_mul (by positivity), ih, pow_succ]
private lemma epochOfRound_dyadicTau_le_self {T : ℕ} (hT : 2 ≤ T) :
    epochOfRound dyadicTau strictMono_dyadicTau T ≤ T ∧
      2 ^ epochOfRound dyadicTau strictMono_dyadicTau T ≤ 2 * T := by
  have hnat_pow : ∀ m : ℕ, 2 ≤ m → m ≤ 2 ^ (m - 1) := fun m hm ↦ by
    induction m, hm using Nat.le_induction with
    | base => decide
    | succ k hk ih =>
      rw [show k + 1 - 1 = k by omega, show k = (k - 1) + 1 by omega, Nat.pow_succ,
        show k - 1 + 1 = k by omega]; omega
  set M := epochOfRound dyadicTau strictMono_dyadicTau T with hM_def
  have hM2 := two_le_epochOfRound dyadicTau dyadicTau_zero strictMono_dyadicTau
    (by rw [dyadicTau_one]; omega : dyadicTau 1 < T)
  have hpred := tau_pred_lt_of_pos dyadicTau dyadicTau_zero strictMono_dyadicTau (by omega : 1 ≤ T)
  rw [← hM_def, dyadicTau_def] at hpred
  have hpow_le : 2 ^ (M - 1) ≤ T := by have := Nat.one_le_two_pow (n := M - 1); omega
  have hsplit : 2 ^ M = 2 ^ (M - 1) * 2 := by
    conv_lhs => rw [show M = (M - 1) + 1 by omega, Nat.pow_succ]
  exact ⟨(hnat_pow M hM2).trans hpow_le, by omega⟩
private lemma sum_inv_sqrt_two_pow_dyadic_le (M : ℕ) (hM : 1 ≤ M) :
    (∑ t ∈ Finset.Icc 2 (2 ^ M - 1),
      (1 : ℝ) / Real.sqrt ((2 ^ (epochOfRound dyadicTau strictMono_dyadicTau t - 2) : ℕ) : ℝ)) ≤
      (2 + Real.sqrt 2) * (Real.sqrt 2) ^ M := by
  induction M, hM using Nat.le_induction with
  | base => rw [show Finset.Icc 2 (2 ^ 1 - 1) = ∅ by decide, Finset.sum_empty]; positivity
  | succ k hk ih =>
    have hk_pow : 2 ≤ 2 ^ k := by
      obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, (Nat.sub_add_cancel hk).symm⟩
      rw [Nat.pow_succ]; have := Nat.one_le_two_pow (n := j); omega
    have hunion : Finset.Icc 2 (2 ^ (k + 1) - 1) =
        Finset.Icc 2 (2 ^ k - 1) ∪ Finset.Icc (2 ^ k) (2 ^ (k + 1) - 1) := by
      ext t; simp only [Finset.mem_Icc, Finset.mem_union]; rw [Nat.pow_succ]; omega
    have hdisj : Disjoint (Finset.Icc 2 (2 ^ k - 1)) (Finset.Icc (2 ^ k) (2 ^ (k + 1) - 1)) :=
      Finset.disjoint_left.mpr fun t h1 h2 ↦ by rw [Finset.mem_Icc] at h1 h2; omega
    have hcongr : ∀ t ∈ Finset.Icc (2 ^ k) (2 ^ (k + 1) - 1),
        epochOfRound dyadicTau strictMono_dyadicTau t = k + 1 := fun t ht ↦ by
      rw [Finset.mem_Icc] at ht
      rw [epochOfRound_eq_iff dyadicTau dyadicTau_zero strictMono_dyadicTau (by omega) (by omega),
        Nat.add_sub_cancel, dyadicTau_def, dyadicTau_def]; omega
    have hs2_pos : (0 : ℝ) < (Real.sqrt 2) ^ (k - 1) := by positivity
    have hblock : (∑ t ∈ Finset.Icc (2 ^ k) (2 ^ (k + 1) - 1),
        (1 : ℝ) / Real.sqrt ((2 ^ (epochOfRound dyadicTau strictMono_dyadicTau t - 2) : ℕ) : ℝ)) =
        (Real.sqrt 2) ^ (k + 1) := by
      rw [Finset.sum_congr rfl fun t ht ↦ by rw [hcongr t ht, show k + 1 - 2 = k - 1 by omega],
        Finset.sum_const, Nat.card_Icc, nsmul_eq_mul,
        show 2 ^ (k + 1) - 1 + 1 - 2 ^ k = 2 ^ k by rw [Nat.pow_succ]; omega, sqrt_two_pow_nat]
      push_cast; rw [mul_one_div, div_eq_iff hs2_pos.ne', ← pow_add,
        show k + 1 + (k - 1) = 2 * k by omega, pow_mul, Real.sq_sqrt (by norm_num)]
    have hstep : (2 + Real.sqrt 2) * (Real.sqrt 2) ^ k + (Real.sqrt 2) ^ (k + 1) =
        (2 + Real.sqrt 2) * (Real.sqrt 2) ^ (k + 1) := by
      rw [pow_succ]
      linear_combination -((Real.sqrt 2) ^ k) * Real.mul_self_sqrt (by norm_num : (0 : ℝ) ≤ 2)
    rw [hunion, Finset.sum_union hdisj, hblock]; linarith

/-- Closed-form $\mathcal{O}(\sqrt{K T (d + \log(T / \delta))})$ dyadic rate sum bound. -/
theorem dyadic_linear_rate_sum_le (K d : ℕ) {c : ℝ} (hc : 0 ≤ c) {T : ℕ} (hT : 2 ≤ T)
    {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ ≤ 1) :
    (∑ t ∈ Finset.Icc 2 T, Real.sqrt (8 * (K : ℝ) *
      linearEstRate c d (2 ^ (epochOfRound dyadicTau strictMono_dyadicTau t - 2))
        (δ / (2 * ((epochOfRound dyadicTau strictMono_dyadicTau t : ℕ) : ℝ) ^ 2)))) ≤
      (8 + 4 * Real.sqrt 2) *
        Real.sqrt ((K : ℝ) * (T : ℝ) * c * ((d : ℝ) + Real.log (2 * (T : ℝ) ^ 2 / δ))) ∧
    Real.log (2 * (T : ℝ) ^ 2 / δ) ≤ 2 * Real.log (2 * (T : ℝ) / δ) := by
  set M := epochOfRound dyadicTau strictMono_dyadicTau T
  obtain ⟨hMT, hpowM⟩ := epochOfRound_dyadicTau_le_self hT
  have hM1 : 1 ≤ M := epochOfRound_pos dyadicTau dyadicTau_zero strictMono_dyadicTau (by omega)
  have hT_tau : T ≤ 2 ^ M - 1 := le_tau_epochOfRound dyadicTau strictMono_dyadicTau T
  set R : ℝ := (K : ℝ) * c * ((d : ℝ) + Real.log (2 * (T : ℝ) ^ 2 / δ))
  have hlogT_pos : 0 < Real.log (2 * (T : ℝ) ^ 2 / δ) := by
    have hT_r : (2 : ℝ) ≤ T := Nat.cast_le.mpr hT
    exact Real.log_pos ((lt_div_iff₀ hδ0).mpr (by nlinarith))
  have hR_nn : 0 ≤ R := by
    have : (0 : ℝ) ≤ K := Nat.cast_nonneg K; have : (0 : ℝ) ≤ d := Nat.cast_nonneg d; positivity
  constructor
  · have hs2 : ∑ t ∈ Finset.Icc 2 T,
        (1 : ℝ) / Real.sqrt ((2 ^ (epochOfRound dyadicTau strictMono_dyadicTau t - 2) : ℕ) : ℝ) ≤
        (2 + Real.sqrt 2) * Real.sqrt (2 * (T : ℝ)) :=
      ((Finset.sum_le_sum_of_subset_of_nonneg (Finset.Icc_subset_Icc_right (a := 2) hT_tau)
        fun _ _ _ ↦ by positivity).trans (sum_inv_sqrt_two_pow_dyadic_le M hM1)).trans
        (mul_le_mul_of_nonneg_left
          (sqrt_two_pow_nat M ▸ Real.sqrt_le_sqrt (by exact_mod_cast hpowM)) (by positivity))
    refine ((Finset.sum_le_sum fun t ht ↦ ?_).trans_eq (Finset.mul_sum (Finset.Icc 2 T)
        (fun t ↦ (1 : ℝ) /
          Real.sqrt ((2 ^ (epochOfRound dyadicTau strictMono_dyadicTau t - 2) : ℕ) : ℝ))
        (Real.sqrt (8 * R))).symm).trans
      ((mul_le_mul_of_nonneg_left hs2 (Real.sqrt_nonneg _)).trans_eq ?_)
    · rw [Finset.mem_Icc] at ht
      set mt := epochOfRound dyadicTau strictMono_dyadicTau t
      have hmt_pos : (0 : ℝ) < mt :=
        Nat.cast_pos.mpr (epochOfRound_pos dyadicTau dyadicTau_zero strictMono_dyadicTau (by omega))
      have hmt_r : (mt : ℝ) ≤ T :=
        Nat.cast_le.mpr ((epochOfRound_monotone dyadicTau strictMono_dyadicTau ht.2).trans hMT)
      have hlog_le : Real.log (2 * (mt : ℝ) ^ 2 / δ) ≤ Real.log (2 * (T : ℝ) ^ 2 / δ) :=
        Real.log_le_log (by positivity) (div_le_div_of_nonneg_right
          (mul_le_mul_of_nonneg_left (sq_le_sq' (by linarith) hmt_r) (by norm_num)) hδ0.le)
      rw [mul_one_div, ← Real.sqrt_div (by positivity), linearEstRate_apply, one_div_div,
        mul_div_assoc']
      refine Real.sqrt_le_sqrt (div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg _))
      have hKc : 0 ≤ 8 * (K : ℝ) * c := by have : (0 : ℝ) ≤ K := Nat.cast_nonneg K; positivity
      dsimp only [R]; nlinarith [mul_nonneg hKc (sub_nonneg.mpr hlog_le)]
    · rw [show Real.sqrt (8 * R) * ((2 + Real.sqrt 2) * Real.sqrt (2 * (T : ℝ))) =
          (2 + Real.sqrt 2) * (Real.sqrt (8 * R) * Real.sqrt (2 * (T : ℝ))) by ring,
        ← Real.sqrt_mul (mul_nonneg (by norm_num) hR_nn),
        show 8 * R * (2 * (T : ℝ)) = (4 : ℝ) ^ 2 * ((K : ℝ) * (T : ℝ) * c *
          ((d : ℝ) + Real.log (2 * (T : ℝ) ^ 2 / δ))) by dsimp only [R]; ring,
        Real.sqrt_mul (by norm_num), Real.sqrt_sq (by norm_num)]
      ring
  · have hT_pos : (0 : ℝ) < T := by positivity
    have hsq_arg : 2 * (T : ℝ) ^ 2 / δ ≤ (2 * (T : ℝ) / δ) ^ 2 := by
      rw [div_pow, div_le_div_iff₀ hδ0 (sq_pos_of_pos hδ0)]
      nlinarith [sq_nonneg (T : ℝ), show δ ^ 2 ≤ 2 * δ by nlinarith]
    have hlog2 := Real.log_le_log (by positivity) hsq_arg
    rw [Real.log_pow, Nat.cast_ofNat] at hlog2; exact hlog2

/-- Closed-form trajectory regret guarantee for arbitrary bounded measurable classes satisfying the
parametric linear rate `linearEstRate c d`. -/
theorem hteigw_parametric_dyadic_traj_regret_bound {X : Type*} [MeasurableSpace X]
    {A : Type*} [Fintype A] [Nonempty A] [MeasurableSpace A] [MeasurableSingletonClass A]
    (D : Measure (X × (A → unitInterval))) [IsProbabilityMeasure D]
    (𝒢 : Set (X → A → ℝ)) (h𝒢_bm : ∀ g ∈ 𝒢, IsBoundedMeasurableModel g)
    (oracle : ∀ k : ℕ, (Fin k → X × A × unitInterval) → X → A → ℝ)
    (hOracleMeas : ∀ k a, Measurable (fun q : (Fin k → X × A × unitInterval) × X ↦
      oracle k q.1 q.2 a))
    (safetyCheck : ∀ t : ℕ, (Fin t → X × A × unitInterval) → Option ℕ)
    (hSafetyMeas : ∀ t (v : Option ℕ), MeasurableSet (safetyCheck t ⁻¹' {v}))
    {c : ℝ} (hc : 0 < c) (d : ℕ) (C₀ : ℝ) {δConf : ℝ} (hδConf_pos : 0 < δConf)
    (hδConf_le : δConf ≤ 1)
    (horacle_mem : ∀ (p : Kernel X A) [IsMarkovKernel p] (n : ℕ), 1 ≤ n →
      ∀ 𝒟 : Fin n → X × A × unitInterval, oracle n 𝒟 ∈ 𝒢)
    (horacle_rate : ∀ (p : Kernel X A) [IsMarkovKernel p] (n : ℕ), 1 ≤ n →
      ∀ ζ ∈ Set.Ioo (0 : ℝ) 1,
        1 - ENNReal.ofReal ζ ≤
          (Measure.pi fun _ : Fin n ↦ inducedDataDist D p)
            {𝒟 | rLossExcessRiskCanonical D p (oracle n 𝒟) ≤
              linearEstRate c d n ζ + C₀ * rLossMisspecification D 𝒢})
    {C_safe δSafe : ℝ} (hC_safe : 0 ≤ C_safe) (hδSafe : 0 ≤ δSafe)
    (hsafety_bound :
      hteigwTrajMeasure D dyadicTau dyadicTau_zero strictMono_dyadicTau oracle hOracleMeas
        safetyCheck hSafetyMeas (linearEstRate c d) δConf
        {ω | ω ∈ eventReg D 𝒢 dyadicTau oracle hOracleMeas safetyCheck
              (linearEstRate c d) δConf C₀ →
          (∀ t : ℕ, 1 ≤ t →
            (epochOfRound dyadicTau strictMono_dyadicTau t : WithTop ℕ) ≤
              safeThresholdEpoch (linearEstRate c d) δConf dyadicTau C₀
                (rLossMisspecification D 𝒢) + 1 →
            isSafeThrough safetyCheck ω (t - 1)) ∧
          (∀ t : ℕ, 1 ≤ t →
            safeThresholdEpoch (linearEstRate c d) δConf dyadicTau C₀
                (rLossMisspecification D 𝒢) + 1 <
              (epochOfRound dyadicTau strictMono_dyadicTau t : WithTop ℕ) →
            trajCondRoundRegret D dyadicTau dyadicTau_zero strictMono_dyadicTau oracle hOracleMeas
              safetyCheck (linearEstRate c d) δConf ω t ≤
              C_safe * √((Fintype.card A : ℝ) * rLossMisspecification D 𝒢))}ᶜ ≤
        ENNReal.ofReal δSafe)
    {T : ℕ} (hT : 2 ≤ T) {δAz : ℝ} (hδAz_pos : 0 < δAz) (hδAz_le : δAz ≤ 2) :
    1 - ENNReal.ofReal (δConf / 2 + δAz / 2 + δSafe) ≤
      hteigwTrajMeasure D dyadicTau dyadicTau_zero strictMono_dyadicTau oracle hOracleMeas
        safetyCheck hSafetyMeas (linearEstRate c d) δConf
        {ω | realizedCumRegret D T ω ≤ Real.sqrt (8 * (T : ℝ) * Real.log (2 / δAz)) + 1 +
          (2 + 5.15) * (8 + 4 * Real.sqrt 2) * Real.sqrt ((Fintype.card A : ℝ) * (T : ℝ) * c *
            ((d : ℝ) + Real.log (2 * (T : ℝ) ^ 2 / δConf))) +
          C_safe * Real.sqrt ((Fintype.card A : ℝ) * rLossMisspecification D 𝒢) * (T : ℝ)} := by
  have hdyadic := hteigw_dyadic_traj_regret_bound D 𝒢 h𝒢_bm oracle hOracleMeas safetyCheck
    hSafetyMeas (linearEstRate c d) C₀ hδConf_pos (hδConf_le.trans (by norm_num))
    horacle_mem horacle_rate
    (fun m _ ↦ dyadic_linearEstRate_pos hc d hδConf_pos hδConf_le m)
    (igwLearningRate_linearEstRate_ratio (Fintype.card A) d hc hδConf_pos hδConf_le)
    hC_safe hδSafe hsafety_bound T hδAz_pos hδAz_le
  have hsum := (dyadic_linear_rate_sum_le (Fintype.card A) d hc.le hT hδConf_pos hδConf_le).1
  refine hdyadic.trans (measure_mono fun ω hω ↦ ?_)
  change realizedCumRegret D T ω ≤ _ at hω ⊢; linarith

/-- Closed-form trajectory regret guarantee for the unit-ball linear treatment effect class
`linearFeatureClass feat` (`Example 1`, Section 5), discharging bounded measurability from unit-ball
features and holding unconditionally across all ambient feature dimensions $d \in \mathbb{N}$ and
action cardinalities $K \ge 1$. -/
theorem hteigw_linear_dyadic_traj_regret_bound {X : Type*} [MeasurableSpace X]
    {A : Type*} [Fintype A] [Nonempty A] [MeasurableSpace A] [MeasurableSingletonClass A]
    (D : Measure (X × (A → unitInterval))) [IsProbabilityMeasure D]
    {d : ℕ} (feat : X → A → EuclideanSpace ℝ (Fin d))
    (hfeat_meas : ∀ a, Measurable (fun x ↦ feat x a)) (hfeat_norm : ∀ x a, ‖feat x a‖ ≤ 1)
    (oracle : ∀ k : ℕ, (Fin k → X × A × unitInterval) → X → A → ℝ)
    (hOracleMeas : ∀ k a, Measurable (fun q : (Fin k → X × A × unitInterval) × X ↦
      oracle k q.1 q.2 a))
    (safetyCheck : ∀ t : ℕ, (Fin t → X × A × unitInterval) → Option ℕ)
    (hSafetyMeas : ∀ t (v : Option ℕ), MeasurableSet (safetyCheck t ⁻¹' {v}))
    {c : ℝ} (hc : 0 < c) (C₀ : ℝ) {δConf : ℝ} (hδConf_pos : 0 < δConf)
    (hδConf_le : δConf ≤ 1)
    (horacle_mem : ∀ (p : Kernel X A) [IsMarkovKernel p] (n : ℕ), 1 ≤ n →
      ∀ 𝒟 : Fin n → X × A × unitInterval, oracle n 𝒟 ∈ linearFeatureClass feat)
    (horacle_rate : ∀ (p : Kernel X A) [IsMarkovKernel p] (n : ℕ), 1 ≤ n →
      ∀ ζ ∈ Set.Ioo (0 : ℝ) 1,
        1 - ENNReal.ofReal ζ ≤
          (Measure.pi fun _ : Fin n ↦ inducedDataDist D p)
            {𝒟 | rLossExcessRiskCanonical D p (oracle n 𝒟) ≤
              linearEstRate c d n ζ +
                C₀ * rLossMisspecification D (linearFeatureClass feat)})
    {C_safe δSafe : ℝ} (hC_safe : 0 ≤ C_safe) (hδSafe : 0 ≤ δSafe)
    (hsafety_bound :
      hteigwTrajMeasure D dyadicTau dyadicTau_zero strictMono_dyadicTau oracle hOracleMeas
        safetyCheck hSafetyMeas (linearEstRate c d) δConf
        {ω | ω ∈ eventReg D (linearFeatureClass feat) dyadicTau oracle hOracleMeas safetyCheck
              (linearEstRate c d) δConf C₀ →
          (∀ t : ℕ, 1 ≤ t →
            (epochOfRound dyadicTau strictMono_dyadicTau t : WithTop ℕ) ≤
              safeThresholdEpoch (linearEstRate c d) δConf dyadicTau C₀
                (rLossMisspecification D (linearFeatureClass feat)) + 1 →
            isSafeThrough safetyCheck ω (t - 1)) ∧
          (∀ t : ℕ, 1 ≤ t →
            safeThresholdEpoch (linearEstRate c d) δConf dyadicTau C₀
                (rLossMisspecification D (linearFeatureClass feat)) + 1 <
              (epochOfRound dyadicTau strictMono_dyadicTau t : WithTop ℕ) →
            trajCondRoundRegret D dyadicTau dyadicTau_zero strictMono_dyadicTau oracle hOracleMeas
              safetyCheck (linearEstRate c d) δConf ω t ≤
              C_safe * √((Fintype.card A : ℝ) *
                rLossMisspecification D (linearFeatureClass feat)))}ᶜ ≤
        ENNReal.ofReal δSafe)
    {T : ℕ} (hT : 2 ≤ T) {δAz : ℝ} (hδAz_pos : 0 < δAz) (hδAz_le : δAz ≤ 2) :
    1 - ENNReal.ofReal (δConf / 2 + δAz / 2 + δSafe) ≤
      hteigwTrajMeasure D dyadicTau dyadicTau_zero strictMono_dyadicTau oracle hOracleMeas
        safetyCheck hSafetyMeas (linearEstRate c d) δConf
        {ω | realizedCumRegret D T ω ≤ Real.sqrt (8 * (T : ℝ) * Real.log (2 / δAz)) + 1 +
          (2 + 5.15) * (8 + 4 * Real.sqrt 2) * Real.sqrt ((Fintype.card A : ℝ) * (T : ℝ) * c *
            ((d : ℝ) + Real.log (2 * (T : ℝ) ^ 2 / δConf))) +
          C_safe * Real.sqrt ((Fintype.card A : ℝ) *
            rLossMisspecification D (linearFeatureClass feat)) * (T : ℝ)} :=
  hteigw_parametric_dyadic_traj_regret_bound D (linearFeatureClass feat)
    (fun _ hg ↦ isBoundedMeasurableModel_linearFeatureClass hfeat_meas hfeat_norm hg)
    oracle hOracleMeas safetyCheck hSafetyMeas hc d C₀ hδConf_pos hδConf_le
    horacle_mem horacle_rate hC_safe hδSafe hsafety_bound hT hδAz_pos hδAz_le

/-- Direct `UnitFeatureSpace A d` specialization of `Example 1` for `unitFeatureLinearClass`. -/
theorem hteigw_unitFeatureSpace_dyadic_traj_regret_bound
    {A : Type*} [Fintype A] [Nonempty A] [MeasurableSpace A] [MeasurableSingletonClass A]
    {d : ℕ} (D : Measure (UnitFeatureSpace A d × (A → unitInterval))) [IsProbabilityMeasure D]
    (oracle : ∀ k : ℕ, (Fin k → UnitFeatureSpace A d × A × unitInterval) →
      UnitFeatureSpace A d → A → ℝ)
    (hOracleMeas : ∀ k a, Measurable (fun q :
      (Fin k → UnitFeatureSpace A d × A × unitInterval) × UnitFeatureSpace A d ↦
      oracle k q.1 q.2 a))
    (safetyCheck : ∀ t : ℕ, (Fin t → UnitFeatureSpace A d × A × unitInterval) → Option ℕ)
    (hSafetyMeas : ∀ t (v : Option ℕ), MeasurableSet (safetyCheck t ⁻¹' {v}))
    {c : ℝ} (hc : 0 < c) (C₀ : ℝ) {δConf : ℝ} (hδConf_pos : 0 < δConf)
    (hδConf_le : δConf ≤ 1)
    (horacle_mem : ∀ (p : Kernel (UnitFeatureSpace A d) A) [IsMarkovKernel p] (n : ℕ), 1 ≤ n →
      ∀ 𝒟 : Fin n → UnitFeatureSpace A d × A × unitInterval,
        oracle n 𝒟 ∈ unitFeatureLinearClass A d)
    (horacle_rate : ∀ (p : Kernel (UnitFeatureSpace A d) A) [IsMarkovKernel p] (n : ℕ), 1 ≤ n →
      ∀ ζ ∈ Set.Ioo (0 : ℝ) 1,
        1 - ENNReal.ofReal ζ ≤
          (Measure.pi fun _ : Fin n ↦ inducedDataDist D p)
            {𝒟 | rLossExcessRiskCanonical D p (oracle n 𝒟) ≤
              linearEstRate c d n ζ +
                C₀ * rLossMisspecification D (unitFeatureLinearClass A d)})
    {C_safe δSafe : ℝ} (hC_safe : 0 ≤ C_safe) (hδSafe : 0 ≤ δSafe)
    (hsafety_bound :
      hteigwTrajMeasure D dyadicTau dyadicTau_zero strictMono_dyadicTau oracle hOracleMeas
        safetyCheck hSafetyMeas (linearEstRate c d) δConf
        {ω | ω ∈ eventReg D (unitFeatureLinearClass A d) dyadicTau oracle hOracleMeas safetyCheck
              (linearEstRate c d) δConf C₀ →
          (∀ t : ℕ, 1 ≤ t →
            (epochOfRound dyadicTau strictMono_dyadicTau t : WithTop ℕ) ≤
              safeThresholdEpoch (linearEstRate c d) δConf dyadicTau C₀
                (rLossMisspecification D (unitFeatureLinearClass A d)) + 1 →
            isSafeThrough safetyCheck ω (t - 1)) ∧
          (∀ t : ℕ, 1 ≤ t →
            safeThresholdEpoch (linearEstRate c d) δConf dyadicTau C₀
                (rLossMisspecification D (unitFeatureLinearClass A d)) + 1 <
              (epochOfRound dyadicTau strictMono_dyadicTau t : WithTop ℕ) →
            trajCondRoundRegret D dyadicTau dyadicTau_zero strictMono_dyadicTau oracle hOracleMeas
              safetyCheck (linearEstRate c d) δConf ω t ≤
              C_safe * √((Fintype.card A : ℝ) *
                rLossMisspecification D (unitFeatureLinearClass A d)))}ᶜ ≤
        ENNReal.ofReal δSafe)
    {T : ℕ} (hT : 2 ≤ T) {δAz : ℝ} (hδAz_pos : 0 < δAz) (hδAz_le : δAz ≤ 2) :
    1 - ENNReal.ofReal (δConf / 2 + δAz / 2 + δSafe) ≤
      hteigwTrajMeasure D dyadicTau dyadicTau_zero strictMono_dyadicTau oracle hOracleMeas
        safetyCheck hSafetyMeas (linearEstRate c d) δConf
        {ω | realizedCumRegret D T ω ≤ Real.sqrt (8 * (T : ℝ) * Real.log (2 / δAz)) + 1 +
          (2 + 5.15) * (8 + 4 * Real.sqrt 2) * Real.sqrt ((Fintype.card A : ℝ) * (T : ℝ) * c *
            ((d : ℝ) + Real.log (2 * (T : ℝ) ^ 2 / δConf))) +
          C_safe * Real.sqrt ((Fintype.card A : ℝ) *
            rLossMisspecification D (unitFeatureLinearClass A d)) * (T : ℝ)} := by
  rw [unitFeatureLinearClass_eq_linearFeatureClass A d] at horacle_mem horacle_rate hsafety_bound ⊢
  exact hteigw_linear_dyadic_traj_regret_bound D
    (fun (x : UnitFeatureSpace A d) a ↦ x.1 a)
    (fun a ↦ (measurable_pi_apply a).comp measurable_subtype_coe)
    (fun x a ↦ x.2 a) oracle hOracleMeas safetyCheck hSafetyMeas hc C₀ hδConf_pos hδConf_le
    horacle_mem horacle_rate hC_safe hδSafe hsafety_bound hT hδAz_pos hδAz_le
end DyadicLinearRegret

/-! ### 3. Concrete Non-Vacuous Benchmark Instantiations (Section 6 Instantiations) -/

section ConcreteBenchmarks
/-- Uniform two-point probability measure on `Bool`. -/
def uniformBoolMeasure : Measure Bool :=
  (1 / 2 : ℝ≥0∞) • Measure.dirac false + (1 / 2 : ℝ≥0∞) • Measure.dirac true
instance instIsProbabilityMeasureUniformBoolMeasure :
    IsProbabilityMeasure uniformBoolMeasure := ⟨by
  simp [uniformBoolMeasure, add_apply, smul_apply]; simpa using ENNReal.add_halves 1⟩
/-- Concrete reward payoff table $r^*(x, a) \in [0, 1]$ on `Bool × Bool`. -/
def benchmarkRewardTable (x a : Bool) : unitInterval :=
  match x, a with
  | false, false => ⟨1 / 8, by norm_num, by norm_num⟩
  | false, true  => ⟨3 / 8, by norm_num, by norm_num⟩
  | true,  false => ⟨7 / 8, by norm_num, by norm_num⟩
  | true,  true  => ⟨5 / 8, by norm_num, by norm_num⟩
/-- Canonical two-context, two-action benchmark bandit distribution $D_{\mathrm{bench}}$. -/
def benchmarkBanditDist : Measure (Bool × (Bool → unitInterval)) :=
  (1 / 2 : ℝ≥0∞) • Measure.dirac (false, benchmarkRewardTable false) +
    (1 / 2 : ℝ≥0∞) • Measure.dirac (true, benchmarkRewardTable true)
instance instIsProbabilityMeasureBenchmarkBanditDist :
    IsProbabilityMeasure benchmarkBanditDist := ⟨by
  simp [benchmarkBanditDist, add_apply, smul_apply]; simpa using ENNReal.add_halves 1⟩
private lemma benchmarkBanditDist_fst_singleton (x : Bool) :
    benchmarkBanditDist.fst {x} = (1 / 2 : ℝ≥0∞) := by
  rw [Measure.fst_apply (measurableSet_singleton x)]
  cases x <;> simp [benchmarkBanditDist, add_apply, smul_apply]
/-- Exact evaluation of `condMeanReward` on `benchmarkBanditDist`. -/
@[simp] theorem condMeanReward_benchmarkBanditDist (x a : Bool) :
    condMeanReward benchmarkBanditDist x a = (benchmarkRewardTable x a : ℝ) := by
  have hx_ne : benchmarkBanditDist.fst {x} ≠ 0 := by
    rw [benchmarkBanditDist_fst_singleton]; norm_num
  have hinv : (2 : ℝ≥0∞) * 2⁻¹ = 1 := ENNReal.mul_inv_cancel (by norm_num) (by norm_num)
  have hcond : benchmarkBanditDist.condKernel x = Measure.dirac (benchmarkRewardTable x) := by
    ext s hs
    rw [Measure.condKernel_apply_of_ne_zero hx_ne s, benchmarkBanditDist_fst_singleton]
    have hm : MeasurableSet (({x} : Set Bool) ×ˢ s) := (measurableSet_singleton x).prod hs
    simp only [benchmarkBanditDist, add_apply, smul_apply, smul_eq_mul,
      Measure.dirac_apply' _ hm, Measure.dirac_apply' _ hs]
    by_cases h : benchmarkRewardTable x ∈ s <;> cases x <;> simp [h, hinv]
  rw [condMeanReward_def, hcond, integral_dirac]
private lemma integral_contextMarginal_benchmarkBanditDist (F : Bool → ℝ) :
    ∫ x, F x ∂(contextMarginal benchmarkBanditDist) = (1 / 2) * F false + (1 / 2) * F true := by
  rw [integral_fintype Integrable.of_finite, Fintype.sum_bool]
  have hreal : ∀ x : Bool, (contextMarginal benchmarkBanditDist).real {x} = 1 / 2 := fun x ↦ by
    rw [contextMarginal_eq_fst, Measure.real, benchmarkBanditDist_fst_singleton]; norm_num
  simp only [hreal, smul_eq_mul]; ring
private lemma isBoundedMeasurableModel_bool (g : Bool → Bool → ℝ) : IsBoundedMeasurableModel g :=
  (isBoundedMeasurableModel_iff g).mpr ⟨fun _ ↦ measurable_of_countable _,
    |g false false| + |g false true| + |g true false| + |g true true|, fun x a ↦ by
      cases x <;> cases a <;> linarith [abs_nonneg (g false false), abs_nonneg (g false true),
        abs_nonneg (g true false), abs_nonneg (g true true)]⟩
private lemma const_oracle_rate_of_excess_le_misspec (𝒢 : Set (Bool → Bool → ℝ))
    {g₀ : Bool → Bool → ℝ} {c : ℝ} (hc : 0 ≤ c) (d : ℕ)
    (hexcess : ∀ (p : Kernel Bool Bool) [IsMarkovKernel p],
      rLossExcessRiskCanonical benchmarkBanditDist p g₀ ≤
        rLossMisspecification benchmarkBanditDist 𝒢)
    (p : Kernel Bool Bool) [IsMarkovKernel p] (n : ℕ) (_ : 1 ≤ n)
    (ζ : ℝ) (hζ : ζ ∈ Set.Ioo (0 : ℝ) 1) :
    1 - ENNReal.ofReal ζ ≤
      (Measure.pi fun _ : Fin n ↦ inducedDataDist benchmarkBanditDist p)
        {_𝒟 | rLossExcessRiskCanonical benchmarkBanditDist p g₀ ≤
          linearEstRate c d n ζ + 1 * rLossMisspecification benchmarkBanditDist 𝒢} := by
  have hlog : 0 < Real.log (1 / ζ) := Real.log_pos (by rw [lt_div_iff₀ hζ.1, one_mul]; exact hζ.2)
  have hξ_nn : 0 ≤ linearEstRate c d n ζ := by
    rw [linearEstRate_apply]; have : (0 : ℝ) ≤ d := Nat.cast_nonneg d; positivity
  have huniv : {_𝒟 : Fin n → Bool × Bool × unitInterval |
      rLossExcessRiskCanonical benchmarkBanditDist p g₀ ≤
        linearEstRate c d n ζ + 1 * rLossMisspecification benchmarkBanditDist 𝒢} = Set.univ :=
    Set.eq_univ_of_forall fun _ ↦ by
      change rLossExcessRiskCanonical benchmarkBanditDist p g₀ ≤ _; linarith [hexcess p]
  rw [huniv, measure_univ]; exact tsub_le_self
private lemma one_sub_ofReal_quarter : (1 : ℝ≥0∞) - ENNReal.ofReal (1 / 4 : ℝ) = 3 / 4 := by
  have hadd : (3 / 4 : ℝ≥0∞) + ENNReal.ofReal (1 / 4 : ℝ) = 1 := by
    rw [ENNReal.ofReal_div_of_pos (by norm_num), ENNReal.ofReal_one,
      show ENNReal.ofReal (4 : ℝ) = 4 by norm_num, ← ENNReal.add_div,
      show (3 : ℝ≥0∞) + 1 = 4 by norm_num, ENNReal.div_self (by norm_num) (by norm_num)]
  rw [← hadd, ENNReal.add_sub_cancel_right ENNReal.ofReal_ne_top]

/-- Action-indexed $2$-dimensional unit-ball feature map $\phi_{\mathrm{bench}}$. -/
def benchmarkLinearFeat (x a : Bool) : EuclideanSpace ℝ (Fin 2) :=
  match x, a with
  | false, true => !₂[(1 / 2 : ℝ), 0]
  | true, false => !₂[0, (1 / 2 : ℝ)]
  | _, _ => 0
/-- True linear parameter $\theta^* = (1/2, 1/2) \in \mathbb{R}^2$. -/
def benchmarkThetaStar : EuclideanSpace ℝ (Fin 2) := !₂[(1 / 2 : ℝ), (1 / 2 : ℝ)]
/-- True heterogeneous treatment effect $g^*(x, a) = \langle \theta^*, \phi(x)_a \rangle$. -/
def benchmarkTrueEffect (x a : Bool) : ℝ :=
  linearTreatmentEffectModel benchmarkThetaStar (benchmarkLinearFeat x) a
/-- True step-wise confounder $h^*(\mathrm{false}) = 1/8$, $h^*(\mathrm{true}) = 5/8$. -/
def benchmarkConfounder (x : Bool) : ℝ := if x then 5 / 8 else 1 / 8
/-- Realizable $2$-dimensional unit-ball linear treatment effect class. -/
def benchmarkLinearClass : Set (Bool → Bool → ℝ) :=
  {g | ∃ θ : EuclideanSpace ℝ (Fin 2), ‖θ‖ ≤ 1 ∧
    g = fun x a ↦ linearTreatmentEffectModel θ (benchmarkLinearFeat x) a}
/-- Realizability, non-constant confounder, and context-switching optimal policy. -/
theorem benchmarkBanditDist_decomp_and_switching :
    benchmarkTrueEffect ∈ benchmarkLinearClass ∧
      benchmarkConfounder false ≠ benchmarkConfounder true ∧
      IsTreatmentEffectDecomp benchmarkBanditDist benchmarkTrueEffect benchmarkConfounder ∧
      optimalPolicy benchmarkBanditDist false = true ∧
      optimalPolicy benchmarkBanditDist true = false := by
  have hθ : ‖benchmarkThetaStar‖ ≤ 1 := by
    rw [EuclideanSpace.norm_eq, Fin.sum_univ_two, ← Real.sqrt_one]
    exact Real.sqrt_le_sqrt (by simp [benchmarkThetaStar]; norm_num)
  obtain ⟨he00, he01, he10, he11⟩ :
      benchmarkTrueEffect false false = 0 ∧ benchmarkTrueEffect false true = 1 / 4 ∧
        benchmarkTrueEffect true false = 1 / 4 ∧ benchmarkTrueEffect true true = 0 := by
    refine ⟨?_, ?_, ?_, ?_⟩ <;> simp [benchmarkTrueEffect, linearTreatmentEffectModel_apply,
      benchmarkThetaStar, benchmarkLinearFeat, PiLp.inner_apply, Fin.sum_univ_two] <;> norm_num
  have hopt : ∀ x a : Bool, (benchmarkRewardTable x (!a) : ℝ) < benchmarkRewardTable x a →
      optimalPolicy benchmarkBanditDist x = a := fun x a hlt ↦ by
    by_contra hne; have hle := le_condMeanReward_optimalPolicy benchmarkBanditDist x a
    have heq : optimalPolicy benchmarkBanditDist x = !a := by
      revert hne; cases optimalPolicy benchmarkBanditDist x <;> cases a <;> simp
    rw [heq, condMeanReward_benchmarkBanditDist, condMeanReward_benchmarkBanditDist] at hle
    linarith
  refine ⟨⟨benchmarkThetaStar, hθ, rfl⟩, by norm_num [benchmarkConfounder], ?_,
    hopt false true (by norm_num [benchmarkRewardTable]),
    hopt true false (by norm_num [benchmarkRewardTable])⟩
  rw [isTreatmentEffectDecomp_iff]; intro x a
  cases x <;> cases a <;>
    simp [benchmarkRewardTable, benchmarkConfounder, he00, he01, he10, he11] <;> norm_num
private lemma le_sqLossMisspecification_benchmark {𝒢 : Set (Bool → Bool → ℝ)}
    {g₀ : Bool → Bool → ℝ} (hg₀ : g₀ ∈ 𝒢) {b : ℝ}
    (hlow : ∀ f ∈ 𝒢, b ≤ (1 / 2 : ℝ) * (f false false - 1 / 8) ^ 2 +
      (1 / 2 : ℝ) * (f true false - 7 / 8) ^ 2) :
    b ≤ sqLossMisspecification benchmarkBanditDist 𝒢 := by
  let p₀ : Kernel Bool Bool := Kernel.const Bool (Measure.dirac false)
  have : Nonempty 𝒢 := ⟨⟨g₀, hg₀⟩⟩
  have : Nonempty {p : Kernel Bool Bool // IsMarkovKernel p} := ⟨⟨p₀, inferInstance⟩⟩
  obtain ⟨M, hb⟩ := ((isBoundedMeasurableModel_bool g₀).sub
    (isBoundedMeasurableModel_condMeanReward benchmarkBanditDist)).exists_bound
  have hbdd : BddAbove (Set.range fun p : {p : Kernel Bool Bool // IsMarkovKernel p} ↦
      ⨅ f : 𝒢, sqLossRisk benchmarkBanditDist p.1 f.1) := by
    refine ⟨M ^ 2, ?_⟩; rintro _ ⟨⟨p, hp⟩, rfl⟩
    refine (ciInf_le ⟨0, by rintro _ ⟨f, rfl⟩; exact sqLossRisk_nonneg _ p f.1⟩ ⟨g₀, hg₀⟩).trans ?_
    rw [sqLossRisk_def]; refine (integral_mono_of_nonneg (Filter.Eventually.of_forall fun _ ↦
      sq_nonneg _) (integrable_const (M ^ 2)) (Filter.Eventually.of_forall fun z ↦ ?_)).trans
      (by simp)
    dsimp only; rw [← sq_abs]
    have hbz : |g₀ z.1 z.2.1 - condMeanReward benchmarkBanditDist z.1 z.2.1| ≤ M := hb z.1 z.2.1
    exact sq_le_sq' (by linarith [abs_nonneg (g₀ z.1 z.2.1 -
      condMeanReward benchmarkBanditDist z.1 z.2.1)]) hbz
  rw [sqLossMisspecification_def]
  refine le_trans (le_ciInf fun ⟨f, hf⟩ ↦ ?_) (le_ciSup hbdd ⟨p₀, inferInstance⟩)
  have h0 : rLossExcessRiskCanonical benchmarkBanditDist p₀ f = 0 := by
    rw [rLossExcessRiskCanonical_eq_two_action benchmarkBanditDist p₀ false true Bool.false_ne_true
      (fun a ↦ by cases a <;> simp) (isBoundedMeasurableModel_bool f)]
    simp [p₀, Measure.real]
  have hid := rLossExcessRiskCanonical_eq_sqLoss_sub benchmarkBanditDist p₀
    (isBoundedMeasurableModel_bool f)
  rw [← sqLossRisk_def, h0] at hid
  rw [show sqLossRisk benchmarkBanditDist p₀ f =
    ∫ x, (∑ a : Bool, (p₀ x).real {a} * (f x a - condMeanReward benchmarkBanditDist x a)) ^ 2
      ∂(contextMarginal benchmarkBanditDist) by linarith,
    integral_contextMarginal_benchmarkBanditDist]
  simp only [Fintype.sum_bool, condMeanReward_benchmarkBanditDist, benchmarkRewardTable, p₀,
    Kernel.const_apply]
  have hd0 : (Measure.dirac false).real ({false} : Set Bool) = 1 := by simp [Measure.real]
  have hd1 : (Measure.dirac false).real ({true} : Set Bool) = 0 := by simp [Measure.real]
  rw [hd0, hd1]; linarith [hlow f hf]
private lemma rLossExcessRiskCanonical_benchmarkTrueEffect_eq_zero (p : Kernel Bool Bool)
    [IsMarkovKernel p] :
    rLossExcessRiskCanonical benchmarkBanditDist p benchmarkTrueEffect = 0 := by
  obtain ⟨_, _, hDecomp, _, _⟩ := benchmarkBanditDist_decomp_and_switching
  rw [rLossExcessRiskCanonical_def]
  have hsub : benchmarkTrueEffect - condMeanReward benchmarkBanditDist =
      fun x _ ↦ -benchmarkConfounder x := by
    ext x a; simp only [Pi.sub_apply]; rw [(isTreatmentEffectDecomp_iff _ _ _).mp hDecomp x a]; ring
  refine integral_eq_zero_of_ae (Filter.Eventually.of_forall fun z ↦ ?_)
  dsimp only; rw [hsub, centeredModel_const]; norm_num
/-- Section 6.4 separation: $B(\mathcal{G}_{\mathrm{lin}}) = 0 < 1/128 \le B_{\mathrm{sq}}$. -/
theorem benchmarkRealizable_rLoss_zero_lt_sqLoss :
    rLossMisspecification benchmarkBanditDist benchmarkLinearClass = 0 ∧
      (1 / 128 : ℝ) ≤ sqLossMisspecification benchmarkBanditDist benchmarkLinearClass := by
  obtain ⟨hg_mem, _, _, _, _⟩ := benchmarkBanditDist_decomp_and_switching
  have : Nonempty benchmarkLinearClass := ⟨⟨benchmarkTrueEffect, hg_mem⟩⟩
  have : Nonempty {p : Kernel Bool Bool // IsMarkovKernel p} :=
    ⟨⟨Kernel.const Bool (Measure.dirac false), inferInstance⟩⟩
  refine ⟨?_, le_sqLossMisspecification_benchmark hg_mem ?_⟩
  · rw [rLossMisspecification_def]
    have hzero : ∀ p : {p : Kernel Bool Bool // IsMarkovKernel p},
        (⨅ g : benchmarkLinearClass, rLossExcessRiskCanonical benchmarkBanditDist p.1 g.1) = 0 :=
      fun ⟨p, hp⟩ ↦ le_antisymm
        ((ciInf_le ⟨0, by rintro _ ⟨g, rfl⟩; exact
          rLossExcessRiskCanonical_nonneg benchmarkBanditDist p g.1⟩
          ⟨benchmarkTrueEffect, hg_mem⟩).trans_eq
          (rLossExcessRiskCanonical_benchmarkTrueEffect_eq_zero p))
        (le_ciInf fun g ↦ rLossExcessRiskCanonical_nonneg benchmarkBanditDist p g.1)
    simp [hzero]
  · rintro f ⟨θ, _, rfl⟩; dsimp only
    rw [show linearTreatmentEffectModel θ (benchmarkLinearFeat false) false = 0 by
      simp [linearTreatmentEffectModel_apply, benchmarkLinearFeat]]
    nlinarith [sq_nonneg (linearTreatmentEffectModel θ (benchmarkLinearFeat true) false - 7 / 8)]

/-- Instantiation 1 (Realizable Linear Effect): unconditionally discharges every hypothesis of
`hteigw_linear_dyadic_traj_regret_bound` on `benchmarkBanditDist`. -/
theorem benchmarkRealizable_traj_regret_bound :
    let hMeas : ∀ k a, Measurable (fun q : (Fin k → Bool × Bool × unitInterval) × Bool ↦
        benchmarkTrueEffect q.2 a) :=
      fun _ a ↦ (measurable_of_countable (fun x ↦ benchmarkTrueEffect x a)).comp measurable_snd
    ∀ T : ℕ, 2 ≤ T → (3 / 4 : ℝ≥0∞) ≤
      hteigwTrajMeasure benchmarkBanditDist dyadicTau dyadicTau_zero strictMono_dyadicTau
        (fun _ _ ↦ benchmarkTrueEffect) hMeas (fun _ _ ↦ none)
        (fun t v ↦ measurableSet_noTriggerSafetyCheck t v) (linearEstRate (1 / 32) 2) (1 / 4)
        {ω | realizedCumRegret benchmarkBanditDist T ω ≤ Real.sqrt (8 * (T : ℝ) * Real.log 8) + 1 +
          (2 + 5.15) * (8 + 4 * Real.sqrt 2) *
            Real.sqrt (2 * (T : ℝ) * (1 / 32) * (2 + Real.log (8 * (T : ℝ) ^ 2)))} := by
  intro hMeas T hT
  obtain ⟨hg_mem, _, _, _, _⟩ := benchmarkBanditDist_decomp_and_switching
  obtain ⟨hB0, _⟩ := benchmarkRealizable_rLoss_zero_lt_sqLoss
  have hB0' : rLossMisspecification benchmarkBanditDist (linearFeatureClass benchmarkLinearFeat) =
      0 := hB0
  have hfeat_norm : ∀ x a, ‖benchmarkLinearFeat x a‖ ≤ 1 := fun x a ↦ by
    cases x <;> cases a <;>
      simp [benchmarkLinearFeat, EuclideanSpace.norm_eq, Fin.sum_univ_two] <;> norm_num
  have horacle_rate := const_oracle_rate_of_excess_le_misspec
    (linearFeatureClass benchmarkLinearFeat) (by norm_num : (0 : ℝ) ≤ 1 / 32) 2
    fun p _ ↦ by rw [rLossExcessRiskCanonical_benchmarkTrueEffect_eq_zero p, hB0']
  have hemp := noTriggerSafetyCheck_event_compl_eq_empty benchmarkBanditDist
    (linearFeatureClass benchmarkLinearFeat) dyadicTau dyadicTau_zero strictMono_dyadicTau
    (fun _ _ ↦ benchmarkTrueEffect) hMeas (linearEstRate (1 / 32) 2) (1 / 4) 1 hB0'
    fun n hn ↦ by
      rw [dyadicTau_batch_size hn]
      exact (dyadic_linearEstRate_pos (by norm_num) 2 (by norm_num) (by norm_num) n).le
  have hlin := hteigw_linear_dyadic_traj_regret_bound benchmarkBanditDist benchmarkLinearFeat
    (fun _ ↦ measurable_of_countable _) hfeat_norm (fun _ _ ↦ benchmarkTrueEffect) hMeas
    (fun _ _ ↦ none) (fun t v ↦ measurableSet_noTriggerSafetyCheck t v)
    (by norm_num : (0 : ℝ) < 1 / 32) 1 (δConf := 1 / 4) (by norm_num) (by norm_num)
    (fun _ _ _ _ _ ↦ hg_mem) horacle_rate le_rfl le_rfl
    (by rw [hemp, measure_empty]; simp) (T := T) hT
    (δAz := 1 / 4) (by norm_num) (by norm_num)
  rw [show (1 / 4 : ℝ) / 2 + (1 / 4 : ℝ) / 2 + 0 = 1 / 4 by norm_num, one_sub_ofReal_quarter,
    hB0', mul_zero, Real.sqrt_zero, mul_zero, zero_mul, add_zero, Fintype.card_bool,
    Nat.cast_ofNat, show (2 : ℝ) / (1 / 4) = 8 by norm_num,
    show 2 * (T : ℝ) ^ 2 / (1 / 4 : ℝ) = 8 * (T : ℝ) ^ 2 by ring] at hlin
  exact hlin

/-- Context-independent unit treatment model class $\mathcal{G}_{\mathrm{const}}$. -/
def benchmarkConstUnitClass : Set (Bool → Bool → ℝ) :=
  {g | ∃ c : Bool → ℝ, (∀ a, c a ∈ Set.Icc (0 : ℝ) 1) ∧ g = fun _ a ↦ c a}
/-- Every model in `benchmarkConstUnitClass` is a unit model (`IsUnitModel`). -/
theorem benchmarkConstUnitClass_subset_unitModels :
    benchmarkConstUnitClass ⊆ {g | IsUnitModel g} := by
  rintro g ⟨c, hc, rfl⟩; exact (isUnitModel_iff _).mpr ⟨fun _ ↦ measurable_const, fun _ a ↦ hc a⟩
private lemma rLossExcessRiskCanonical_const_le_one_div_64 (p : Kernel Bool Bool)
    [IsMarkovKernel p] :
    rLossExcessRiskCanonical benchmarkBanditDist p (fun _ _ ↦ (1 / 2 : ℝ)) ≤ 1 / 64 := by
  rw [rLossExcessRiskCanonical_eq_two_action benchmarkBanditDist p false true Bool.false_ne_true
    (fun a ↦ by cases a <;> simp) (isBoundedMeasurableModel_bool _)]
  simp only [integral_contextMarginal_benchmarkBanditDist, condMeanReward_benchmarkBanditDist,
    benchmarkRewardTable]
  have hp_prod : ∀ x : Bool, (p x).real {false} * (p x).real {true} ≤ 1 / 4 := fun x ↦ by
    have hsum : (p x).real {true} + (p x).real {false} = 1 := by
      simpa [Fintype.sum_bool] using sum_measureReal_singleton p x
    rw [show (p x).real {true} = 1 - (p x).real {false} by linarith]
    nlinarith [sq_nonneg ((p x).real {false} - 1 / 2)]
  nlinarith [hp_prod false, hp_prod true]
/-- Proposition 2 strict separation: $0 < B = 1/64 < 9/64 \le B_{\mathrm{sq}}$. -/
theorem benchmarkMisspec_strict_separation :
    rLossMisspecification benchmarkBanditDist benchmarkConstUnitClass = 1 / 64 ∧
      (9 / 64 : ℝ) ≤ sqLossMisspecification benchmarkBanditDist benchmarkConstUnitClass ∧
      0 < rLossMisspecification benchmarkBanditDist benchmarkConstUnitClass ∧
      rLossMisspecification benchmarkBanditDist benchmarkConstUnitClass <
        sqLossMisspecification benchmarkBanditDist benchmarkConstUnitClass := by
  have hmem_half : (fun _ _ : Bool ↦ (1 / 2 : ℝ)) ∈ benchmarkConstUnitClass :=
    ⟨fun _ ↦ 1 / 2, fun _ ↦ ⟨by norm_num, by norm_num⟩, rfl⟩
  have : Nonempty benchmarkConstUnitClass := ⟨⟨_, hmem_half⟩⟩
  have : Nonempty {p : Kernel Bool Bool // IsMarkovKernel p} :=
    ⟨⟨Kernel.const Bool uniformBoolMeasure, inferInstance⟩⟩
  have hB_eq : rLossMisspecification benchmarkBanditDist benchmarkConstUnitClass = 1 / 64 := by
    rw [rLossMisspecification_def]
    have hupper : ∀ p : {p : Kernel Bool Bool // IsMarkovKernel p},
        (⨅ g : benchmarkConstUnitClass, rLossExcessRiskCanonical benchmarkBanditDist p.1 g.1) ≤
          1 / 64 := fun ⟨p, hp⟩ ↦
      (ciInf_le ⟨0, by rintro _ ⟨g, rfl⟩; exact
        rLossExcessRiskCanonical_nonneg benchmarkBanditDist p g.1⟩
        ⟨_, hmem_half⟩).trans (rLossExcessRiskCanonical_const_le_one_div_64 p)
    refine le_antisymm (ciSup_le hupper) (le_trans ?_
      (le_ciSup ⟨1 / 64, by rintro _ ⟨p, rfl⟩; exact hupper p⟩
        ⟨Kernel.const Bool uniformBoolMeasure, inferInstance⟩))
    refine le_ciInf fun g ↦ ?_
    obtain ⟨c, _, hc⟩ := g.2; dsimp only
    rw [hc, rLossExcessRiskCanonical_eq_two_action benchmarkBanditDist
      (Kernel.const Bool uniformBoolMeasure) false true Bool.false_ne_true
      (fun a ↦ by cases a <;> simp) (isBoundedMeasurableModel_bool _)]
    simp only [integral_contextMarginal_benchmarkBanditDist, condMeanReward_benchmarkBanditDist,
      benchmarkRewardTable, Kernel.const_apply]
    have hu : ∀ a : Bool, uniformBoolMeasure.real {a} = 1 / 2 := fun a ↦ by
      rw [Measure.real]; cases a <;> simp [uniformBoolMeasure, add_apply, smul_apply]
    rw [hu false, hu true]; nlinarith [sq_nonneg (c true - c false)]
  have hBsq_ge : (9 / 64 : ℝ) ≤
      sqLossMisspecification benchmarkBanditDist benchmarkConstUnitClass :=
    le_sqLossMisspecification_benchmark hmem_half (by
      rintro f ⟨c, _, rfl⟩; nlinarith [sq_nonneg (c false - 1 / 2)])
  exact ⟨hB_eq, hBsq_ge, by linarith, by linarith⟩

private lemma roundCondRegretKernel_const_benchmarkBanditDist
    {g : Bool → Bool → ℝ} (hg_const : ∀ x a₁ a₂ : Bool, g x a₁ = g x a₂)
    (hg : ∀ a, Measurable (fun x ↦ g x a)) {γ : ℝ} (hγ : 0 ≤ γ) :
    roundCondRegretKernel benchmarkBanditDist (hteigwKernel g hg γ hγ) = 1 / 8 := by
  have hw_half : ∀ x a : Bool, hteigwWeight g γ x a = 1 / 2 := fun x a ↦ by
    by_cases ha : a = greedyPolicy g x
    · have hsum := sum_hteigwWeight_eq_one g γ x
      rw [Fintype.sum_bool] at hsum
      have hne_true : ∀ b : Bool, b ≠ greedyPolicy g x → hteigwWeight g γ x b = 1 / 2 := by
        intro b hb
        rw [hteigwWeight_apply_ne g γ x hb, hg_const x (greedyPolicy g x) b, sub_self, mul_zero,
          add_zero, Fintype.card_bool, Nat.cast_ofNat]
      cases hgr : greedyPolicy g x
      · have h1 := hne_true true (by rw [hgr]; decide)
        simp only [ha, hgr] at hsum ⊢
        linarith
      · have h0 := hne_true false (by rw [hgr]; decide)
        simp only [ha, hgr] at hsum ⊢
        linarith
    · rw [hteigwWeight_apply_ne g γ x ha, hg_const x (greedyPolicy g x) a, sub_self, mul_zero,
        add_zero, Fintype.card_bool, Nat.cast_ofNat]
  have hp_half : ∀ x a : Bool, (hteigwKernel g hg γ hγ x).real {a} = 1 / 2 := fun x a ↦ by
    rw [hteigwKernel_real_singleton, hw_half x a]
  obtain ⟨_, _, _, hopt_f, hopt_t⟩ := benchmarkBanditDist_decomp_and_switching
  rw [roundCondRegretKernel_def, integral_contextMarginal_benchmarkBanditDist]
  simp only [Fintype.sum_bool, hp_half, condMeanReward_benchmarkBanditDist, hopt_f, hopt_t,
    benchmarkRewardTable]
  norm_num

/-- Instantiation 2 (Misspecified Trajectory Regret): instantiates
`hteigw_parametric_dyadic_traj_regret_bound` with the universal safety constant
$C_{\mathrm{safe}} = 1$, giving a nontrivial misspecification term
$\sqrt{2 \cdot (1/64)} \, T = (\sqrt{2}/8)\,T < T$. -/
theorem benchmarkMisspec_traj_regret_bound :
    ∀ T : ℕ, 2 ≤ T → (3 / 4 : ℝ≥0∞) ≤
      hteigwTrajMeasure benchmarkBanditDist dyadicTau dyadicTau_zero strictMono_dyadicTau
        (fun _ _ _ _ ↦ (1 / 2 : ℝ)) (fun _ _ ↦ measurable_const) (fun _ _ ↦ none)
        (fun t v ↦ measurableSet_noTriggerSafetyCheck t v) (linearEstRate (1 / 32) 1) (1 / 4)
        {ω | realizedCumRegret benchmarkBanditDist T ω ≤ Real.sqrt (8 * (T : ℝ) * Real.log 8) + 1 +
          (2 + 5.15) * (8 + 4 * Real.sqrt 2) *
            Real.sqrt (2 * (T : ℝ) * (1 / 32) * (1 + Real.log (8 * (T : ℝ) ^ 2))) +
          Real.sqrt (2 * (1 / 64)) * (T : ℝ)} := by
  intro T hT
  obtain ⟨hB_eq, _, _, _⟩ := benchmarkMisspec_strict_separation
  have hmem_half : (fun _ _ : Bool ↦ (1 / 2 : ℝ)) ∈ benchmarkConstUnitClass :=
    ⟨fun _ ↦ 1 / 2, fun _ ↦ ⟨by norm_num, by norm_num⟩, rfl⟩
  have horacle_rate := const_oracle_rate_of_excess_le_misspec benchmarkConstUnitClass
    (by norm_num : (0 : ℝ) ≤ 1 / 32) 1 fun p _ ↦ by
      rw [hB_eq]; exact rLossExcessRiskCanonical_const_le_one_div_64 p
  have hemp :
      {ω : Π k : ℕ, TrajState Bool Bool k |
        ω ∈ eventReg benchmarkBanditDist benchmarkConstUnitClass dyadicTau
          (fun _ _ _ _ ↦ (1 / 2 : ℝ)) (fun _ _ ↦ measurable_const) (fun _ _ ↦ none)
          (linearEstRate (1 / 32) 1) (1 / 4) 1 →
          (∀ t : ℕ, 1 ≤ t →
            (epochOfRound dyadicTau strictMono_dyadicTau t : WithTop ℕ) ≤
              safeThresholdEpoch (linearEstRate (1 / 32) 1) (1 / 4) dyadicTau 1
                (rLossMisspecification benchmarkBanditDist benchmarkConstUnitClass) + 1 →
            isSafeThrough (fun _ _ ↦ none) ω (t - 1)) ∧
          (∀ t : ℕ, 1 ≤ t →
            safeThresholdEpoch (linearEstRate (1 / 32) 1) (1 / 4) dyadicTau 1
              (rLossMisspecification benchmarkBanditDist benchmarkConstUnitClass) + 1 <
              (epochOfRound dyadicTau strictMono_dyadicTau t : WithTop ℕ) →
            trajCondRoundRegret benchmarkBanditDist dyadicTau dyadicTau_zero strictMono_dyadicTau
              (fun _ _ _ _ ↦ (1 / 2 : ℝ)) (fun _ _ ↦ measurable_const) (fun _ _ ↦ none)
              (linearEstRate (1 / 32) 1) (1 / 4) ω t ≤
              1 * Real.sqrt ((Fintype.card Bool : ℝ) *
                rLossMisspecification benchmarkBanditDist benchmarkConstUnitClass))}ᶜ = ∅ := by
    ext ω
    simp only [Set.mem_compl_iff, Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false,
      Classical.not_not]
    intro _
    refine ⟨fun _ _ _ ↦ (isSafeThrough_iff _ _ _).mpr fun _ _ _ ↦ rfl, fun t ht1 _ ↦ ?_⟩
    obtain ⟨n, rfl⟩ : ∃ n, t = n + 1 := ⟨t - 1, (Nat.sub_add_cancel ht1).symm⟩
    rw [trajCondRoundRegret_succ, trajActiveKernel_def]
    have hconst : ∀ (h : _) (x a₁ a₂ : Bool),
        histActiveModel dyadicTau dyadicTau_zero strictMono_dyadicTau
          (fun _ _ _ _ ↦ (1 / 2 : ℝ)) (fun _ _ ↦ none) h x a₁ =
        histActiveModel dyadicTau dyadicTau_zero strictMono_dyadicTau
          (fun _ _ _ _ ↦ (1 / 2 : ℝ)) (fun _ _ ↦ none) h x a₂ := fun h x a₁ a₂ ↦ by
      by_cases hm2 : 2 ≤ histActiveEpoch dyadicTau strictMono_dyadicTau (fun _ _ ↦ none) h
      · have hle := histActiveEpoch_le_epochOfRound dyadicTau strictMono_dyadicTau
          (fun _ _ ↦ none) h
        have hlt := tau_pred_lt_of_pos dyadicTau dyadicTau_zero strictMono_dyadicTau
          (Nat.succ_pos n)
        have hmn : dyadicTau (histActiveEpoch dyadicTau strictMono_dyadicTau
            (fun _ _ ↦ none) h - 1) ≤ n := by
          have := (strictMono_dyadicTau.monotone (Nat.sub_le_sub_right hle 1)).trans_lt hlt
          omega
        rw [histActiveModel_of_eq_of_two_le dyadicTau dyadicTau_zero strictMono_dyadicTau _ _ h
          rfl hm2 hmn]
      · rw [histActiveModel_of_lt_two dyadicTau dyadicTau_zero strictMono_dyadicTau _ _ h hm2]
        rfl
    rw [roundCondRegretKernel_const_benchmarkBanditDist (hconst _), hB_eq, Fintype.card_bool,
      Nat.cast_ofNat, one_mul, ← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 1 / 8)]
    exact Real.sqrt_le_sqrt (by norm_num)
  have htraj := hteigw_parametric_dyadic_traj_regret_bound benchmarkBanditDist
    benchmarkConstUnitClass
    (fun g hg ↦ (benchmarkConstUnitClass_subset_unitModels hg).isBoundedMeasurableModel)
    (fun _ _ _ _ ↦ (1 / 2 : ℝ)) (fun _ _ ↦ measurable_const) (fun _ _ ↦ none)
    (fun t v ↦ measurableSet_noTriggerSafetyCheck t v) (by norm_num : (0 : ℝ) < 1 / 32) 1 1
    (δConf := 1 / 4) (by norm_num) (by norm_num)
    (fun _ _ _ _ _ ↦ hmem_half) horacle_rate zero_le_one le_rfl
    (by rw [hemp, measure_empty]; simp) (T := T) hT
    (δAz := 1 / 4) (by norm_num) (by norm_num)
  rw [show (1 / 4 : ℝ) / 2 + (1 / 4 : ℝ) / 2 + 0 = 1 / 4 by norm_num, one_sub_ofReal_quarter,
    hB_eq, Fintype.card_bool, Nat.cast_ofNat, Nat.cast_one, one_mul,
    show (2 : ℝ) / (1 / 4) = 8 by norm_num,
    show 2 * (T : ℝ) ^ 2 / (1 / 4 : ℝ) = 8 * (T : ℝ) ^ 2 by ring] at htraj
  exact htraj
end ConcreteBenchmarks
end Papers.arxiv_2203_16668
