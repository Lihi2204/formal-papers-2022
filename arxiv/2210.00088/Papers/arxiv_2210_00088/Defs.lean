module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mamadou Lamine Diop, William Kengne,
   "Statistical learning for $\psi$-weakly dependent processes", arXiv:2210.00088,
   https://arxiv.org/abs/2210.00088. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Probability.EmpiricalProcess.UniformStability
public import PaperLib.Statistics.TimeSeries.FunctionalDependence
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Probability.IdentDistrib
public import Mathlib.Probability.Independence.Basic
public import Mathlib.Probability.Kernel.CondDistrib
public import Mathlib.Probability.Moments.Covariance
public import Mathlib.Topology.ContinuousMap.Bounded.Normed
public import Mathlib.Topology.MetricSpace.CoveringNumbers
public import Mathlib.Topology.MetricSpace.Holder

/-!
# Core Definitions for Statistical Learning under $\psi$-Weak Dependence

Core mathematical setup, weak-dependence predicates, standing assumptions `(A1)`--`(A4)`, risk
functionals, Hölder hypothesis spaces, and Section 4 affine causal exogenous time-series
definitions corresponding to Sections 1--4 of Mamadou Lamine Diop and William Kengne,
"Statistical learning for $\psi$-weakly dependent processes" (`arXiv:2210.00088`, CC BY 4.0).

## Main declarations

- `l1TupleDist`, `l1TupleLip`, `InLambdaAlphaK`, `InLambdaOne`: $\ell^1$-product metric on
  `Fin u → E`, empirical/exact Lipschitz seminorm $\mathrm{Lip}_\alpha$, and the bounded
  Lipschitz function classes $\Lambda_{\alpha, \mathcal{K}}$ and $\Lambda_1(E)$.
- `PsiChoice`, `PsiChoice.psi`, `PsiChoice.Psi`: the four weak-dependence modulus families
  ($\theta, \eta, \kappa, \lambda$) and their remark constants $\Psi(u, v)$.
- `IsPsiWeaklyDependent`, `IsTwoSidedStationary`, `IsTwoSidedErgodic`: two-sided
  $(\Lambda_1(E), \psi, \epsilon)$-weak dependence and shift stationarity/ergodicity via
  `ProbabilityTheory.intShift`.
- `populationRisk`, `empiricalRisk`, `IsTargetHypothesis`, `IsEmpiricalTarget`: population and
  empirical risk functionals (bridging to `ProbabilityTheory.empiricalRisk`) and ERM targets.
- `AssumptionA1`, `AssumptionA2`, `lossSupBound`, `lossSupLip`, `AssumptionA3`,
  `IsHolderCsOn`, `AssumptionA4`: standing assumptions `(A1)`--`(A4)`, loss bounds $M, L$,
  and the Hölder regularity space $\mathcal{C}^s(\overline{\mathcal{X}})$.
- `IsAffineCausalExogModel`, `AssumptionAPsi`, `AssumptionAH`, `CovariateARProcess`,
  `ContractionACX`, `linearPredictor`, `linearARPredictor`: Section 4 affine causal models with
  exogenous covariates and linear autoregressive predictors.

## Source correspondence

Corresponds to `Stat_learn_weak_dep_v28_bis.tex`:
- Section 1 (L178--203): supervised learning risks $R(h)$, $\widehat{R}_n(h)$, $h_{\mathcal{H}}$,
  and `\label{def_hat_h}`.
- Section 2 (L249--358): covering numbers, $\Lambda_{\alpha,\mathcal{K}}$, `(A1)`--`(A2)`,
  `(A3)`, and `\label{cond_under_WD}`.
- Section 3.2 (L507--516): `(A4)` and Hölder space $\mathcal{C}^s(\overline{\mathcal{X}})$.
- Section 4.1--4.2 (L610--805): `\label{Model_AC_X}`, `A(\Psi)`, `A(H)`, and
  `\label{linear_AR_pred}`.
-/

public section

noncomputable section

open Filter MeasureTheory Metric Set Topology
open scoped ENNReal NNReal ProbabilityTheory BoundedContinuousFunction

namespace Papers.arxiv_2210_00088

section ProductGeometryAndLambda

variable {E E₁ E₂ : Type*}

/-- The $\ell^1$ product norm $\sum_{i=1}^u \|x_i\|_{E}$ on finite tuples `x : Fin u → E`. -/
def l1TupleNorm [NormedAddCommGroup E] {u : ℕ} (x : Fin u → E) : ℝ :=
  ∑ i : Fin u, ‖x i‖

lemma l1TupleNorm_def [NormedAddCommGroup E] {u : ℕ} (x : Fin u → E) :
    l1TupleNorm x = ∑ i : Fin u, ‖x i‖ := by rfl

@[simp]
lemma l1TupleNorm_zero [NormedAddCommGroup E] {u : ℕ} :
    l1TupleNorm (0 : Fin u → E) = 0 := by
  rw [l1TupleNorm_def]; simp

lemma l1TupleNorm_nonneg [NormedAddCommGroup E] {u : ℕ} (x : Fin u → E) :
    0 ≤ l1TupleNorm x := by
  rw [l1TupleNorm_def]; exact Finset.sum_nonneg fun _ _ ↦ norm_nonneg _

/-- The $\ell^1$ product distance $\sum_{i=1}^u \|x_i - y_i\|_E$ on `Fin u → E`. -/
def l1TupleDist [NormedAddCommGroup E] {u : ℕ} (x y : Fin u → E) : ℝ :=
  ∑ i : Fin u, ‖x i - y i‖

lemma l1TupleDist_def [NormedAddCommGroup E] {u : ℕ} (x y : Fin u → E) :
    l1TupleDist x y = ∑ i : Fin u, ‖x i - y i‖ := by rfl

@[simp]
lemma l1TupleDist_self [NormedAddCommGroup E] {u : ℕ} (x : Fin u → E) :
    l1TupleDist x x = 0 := by
  rw [l1TupleDist_def]; simp

lemma l1TupleDist_nonneg [NormedAddCommGroup E] {u : ℕ} (x y : Fin u → E) :
    0 ≤ l1TupleDist x y := by
  rw [l1TupleDist_def]; exact Finset.sum_nonneg fun _ _ ↦ norm_nonneg _

lemma l1TupleDist_comm [NormedAddCommGroup E] {u : ℕ} (x y : Fin u → E) :
    l1TupleDist x y = l1TupleDist y x := by
  simp only [l1TupleDist_def, norm_sub_rev]

lemma l1TupleDist_eq_zero_iff [NormedAddCommGroup E] {u : ℕ} {x y : Fin u → E} :
    l1TupleDist x y = 0 ↔ x = y := by
  rw [l1TupleDist_def, Finset.sum_eq_zero_iff_of_nonneg (fun _ _ ↦ norm_nonneg _)]
  exact ⟨fun h ↦ funext fun i ↦ sub_eq_zero.mp (norm_eq_zero.mp (h i (Finset.mem_univ i))),
    fun h i _ ↦ by simp [h]⟩

lemma l1TupleDist_pos_iff [NormedAddCommGroup E] {u : ℕ} {x y : Fin u → E} :
    0 < l1TupleDist x y ↔ x ≠ y := by
  rw [lt_iff_le_and_ne, and_iff_right (l1TupleDist_nonneg x y), ne_comm, ne_eq,
    l1TupleDist_eq_zero_iff]

lemma l1TupleDist_zero_right [NormedAddCommGroup E] {u : ℕ} (x : Fin u → E) :
    l1TupleDist x 0 = l1TupleNorm x := by
  simp [l1TupleDist_def, l1TupleNorm_def]

/-- The $\ell^1$ product norm $\|x\|_{E_1} + \|y\|_{E_2}$ on `E₁ × E₂`. -/
def l1ProdNorm [NormedAddCommGroup E₁] [NormedAddCommGroup E₂] (z : E₁ × E₂) : ℝ :=
  ‖z.1‖ + ‖z.2‖

lemma l1ProdNorm_def [NormedAddCommGroup E₁] [NormedAddCommGroup E₂] (z : E₁ × E₂) :
    l1ProdNorm z = ‖z.1‖ + ‖z.2‖ := by rfl

@[simp]
lemma l1ProdNorm_apply [NormedAddCommGroup E₁] [NormedAddCommGroup E₂] (x : E₁) (y : E₂) :
    l1ProdNorm (x, y) = ‖x‖ + ‖y‖ := by rfl

/-- The $\alpha$-Hölder Lipschitz seminorm $\mathrm{Lip}_\alpha(g)$ of a tuple map
`g : (Fin u → E₁) → E₂` with respect to `l1TupleDist`. -/
def l1TupleLipAlpha [NormedAddCommGroup E₁] [NormedAddCommGroup E₂]
    (α : ℝ) {u : ℕ} (g : (Fin u → E₁) → E₂) : ℝ :=
  sSup {r : ℝ | ∃ x y : Fin u → E₁, x ≠ y ∧ r = ‖g x - g y‖ / (l1TupleDist x y) ^ α}

lemma l1TupleLipAlpha_def [NormedAddCommGroup E₁] [NormedAddCommGroup E₂]
    (α : ℝ) {u : ℕ} (g : (Fin u → E₁) → E₂) :
    l1TupleLipAlpha α g =
      sSup {r : ℝ | ∃ x y : Fin u → E₁, x ≠ y ∧ r = ‖g x - g y‖ / (l1TupleDist x y) ^ α} := by
  rfl

/-- The $\ell^1$-Lipschitz constant $\mathrm{Lip}(g) = \mathrm{Lip}_1(g)$ on `Fin u → E₁`. -/
def l1TupleLip [NormedAddCommGroup E₁] [NormedAddCommGroup E₂]
    {u : ℕ} (g : (Fin u → E₁) → E₂) : ℝ :=
  l1TupleLipAlpha 1 g

lemma l1TupleLip_def [NormedAddCommGroup E₁] [NormedAddCommGroup E₂]
    {u : ℕ} (g : (Fin u → E₁) → E₂) :
    l1TupleLip g = l1TupleLipAlpha 1 g := by rfl

/-- Nonnegativity of `l1TupleLip`. -/
lemma l1TupleLip_nonneg [NormedAddCommGroup E₁] [NormedAddCommGroup E₂]
    {u : ℕ} (g : (Fin u → E₁) → E₂) : 0 ≤ l1TupleLip g := by
  rw [l1TupleLip_def, l1TupleLipAlpha_def]
  refine Real.sSup_nonneg ?_
  rintro r ⟨x, y, _, rfl⟩
  exact div_nonneg (norm_nonneg _) (Real.rpow_nonneg (l1TupleDist_nonneg x y) _)

/-- Membership in $\Lambda_{\alpha, \mathcal{K}}(E_1, E_2)$ for a function on `Fin u → E₁`:
uniformly bounded in norm and having $\mathrm{Lip}_\alpha(g) \le \mathcal{K}$. -/
def InLambdaAlphaK [NormedAddCommGroup E₁] [NormedAddCommGroup E₂]
    (α K : ℝ) {u : ℕ} (g : (Fin u → E₁) → E₂) : Prop :=
  (∃ B : ℝ, ∀ x : Fin u → E₁, ‖g x‖ ≤ B) ∧
    ∀ x y : Fin u → E₁, x ≠ y → ‖g x - g y‖ ≤ K * (l1TupleDist x y) ^ α

@[simp]
lemma inLambdaAlphaK_iff [NormedAddCommGroup E₁] [NormedAddCommGroup E₂]
    {α K : ℝ} {u : ℕ} {g : (Fin u → E₁) → E₂} :
    InLambdaAlphaK α K g ↔
      (∃ B : ℝ, ∀ x : Fin u → E₁, ‖g x‖ ≤ B) ∧
        ∀ x y : Fin u → E₁, x ≠ y → ‖g x - g y‖ ≤ K * (l1TupleDist x y) ^ α := Iff.rfl

/-- Membership in $\Lambda_1(E) = \Lambda_{1, 1}(E, \mathbb{R})$ for `g : (Fin u → E) → ℝ`. -/
def InLambdaOne (E : Type*) [NormedAddCommGroup E] {u : ℕ} (g : (Fin u → E) → ℝ) : Prop :=
  InLambdaAlphaK 1 1 g

lemma inLambdaOne_def (E : Type*) [NormedAddCommGroup E] {u : ℕ} (g : (Fin u → E) → ℝ) :
    InLambdaOne E g = InLambdaAlphaK 1 1 g := by rfl

@[simp]
lemma inLambdaOne_iff {E : Type*} [NormedAddCommGroup E] {u : ℕ} {g : (Fin u → E) → ℝ} :
    InLambdaOne E g ↔
      (∃ B : ℝ, ∀ x : Fin u → E, |g x| ≤ B) ∧
        ∀ x y : Fin u → E, |g x - g y| ≤ l1TupleDist x y := by
  rw [inLambdaOne_def, inLambdaAlphaK_iff]
  simp only [Real.norm_eq_abs, Real.rpow_one, one_mul]
  constructor
  · rintro ⟨hB, hL⟩
    refine ⟨hB, fun x y ↦ ?_⟩
    by_cases hxy : x = y
    · subst hxy; simp
    · exact hL x y hxy
  · rintro ⟨hB, hL⟩
    exact ⟨hB, fun x y _ ↦ hL x y⟩

/-- Every `g ∈ Λ₁(E)` has `l1TupleLip g ≤ 1`. -/
lemma l1TupleLip_le_one_of_inLambdaOne {E : Type*} [NormedAddCommGroup E] {u : ℕ}
    {g : (Fin u → E) → ℝ} (hg : InLambdaOne E g) : l1TupleLip g ≤ 1 := by
  rw [inLambdaOne_iff] at hg
  rw [l1TupleLip_def, l1TupleLipAlpha_def]
  refine Real.sSup_le ?_ zero_le_one
  rintro r ⟨x, y, hxy, rfl⟩
  have hpos : 0 < l1TupleDist x y := l1TupleDist_pos_iff.mpr hxy
  rw [Real.norm_eq_abs, Real.rpow_one]
  exact (div_le_one hpos).mpr (hg.2 x y)

/-- Pointwise Lipschitz inequality using `l1TupleLip g` for `g ∈ Λ₁(E)`. -/
lemma abs_sub_le_l1TupleLip_mul_l1TupleDist {E : Type*} [NormedAddCommGroup E]
    {u : ℕ} {g : (Fin u → E) → ℝ} (hg : InLambdaOne E g) (x y : Fin u → E) :
    |g x - g y| ≤ l1TupleLip g * l1TupleDist x y := by
  by_cases hxy : x = y
  · subst hxy; simp
  have hd_pos : 0 < l1TupleDist x y := l1TupleDist_pos_iff.mpr hxy
  have hmem : |g x - g y| / l1TupleDist x y ∈
      {r : ℝ | ∃ a b : Fin u → E, a ≠ b ∧ r = ‖g a - g b‖ / (l1TupleDist a b) ^ (1 : ℝ)} :=
    ⟨x, y, hxy, by simp [Real.norm_eq_abs]⟩
  have hbdd : BddAbove
      {r : ℝ | ∃ a b : Fin u → E, a ≠ b ∧ r = ‖g a - g b‖ / (l1TupleDist a b) ^ (1 : ℝ)} := by
    refine ⟨1, ?_⟩
    rintro r ⟨a, b, hab, rfl⟩
    have hd : 0 < l1TupleDist a b := l1TupleDist_pos_iff.mpr hab
    rw [Real.rpow_one, div_le_one hd, Real.norm_eq_abs]
    exact (inLambdaOne_iff.mp hg).2 a b
  have hle : |g x - g y| / l1TupleDist x y ≤ l1TupleLip g := by
    rw [l1TupleLip_def, l1TupleLipAlpha_def]
    exact le_csSup hbdd hmem
  exact (div_le_iff₀ hd_pos).mp hle

end ProductGeometryAndLambda

section WeakDependenceAndErgodicity

/-- The four weak-dependence modulus choices ($\theta, \eta, \kappa, \lambda$) considered in
Section 2 of the paper. -/
inductive PsiChoice where
  | theta
  | eta
  | kappa
  | lambda
  deriving DecidableEq, Repr

/-- The dependence function $\psi(\ell_1, \ell_2, u, v)$ associated to each `PsiChoice`. -/
def PsiChoice.psi : PsiChoice → ℝ → ℝ → ℕ → ℕ → ℝ
  | .theta, _, l₂, _, v => (v : ℝ) * l₂
  | .eta, l₁, l₂, u, v => (u : ℝ) * l₁ + (v : ℝ) * l₂
  | .kappa, l₁, l₂, u, v => (u : ℝ) * (v : ℝ) * l₁ * l₂
  | .lambda, l₁, l₂, u, v =>
      (u : ℝ) * l₁ + (v : ℝ) * l₂ + (u : ℝ) * (v : ℝ) * l₁ * l₂

@[simp] lemma PsiChoice.psi_theta (l₁ l₂ : ℝ) (u v : ℕ) :
    PsiChoice.theta.psi l₁ l₂ u v = (v : ℝ) * l₂ := by rfl

@[simp] lemma PsiChoice.psi_eta (l₁ l₂ : ℝ) (u v : ℕ) :
    PsiChoice.eta.psi l₁ l₂ u v = (u : ℝ) * l₁ + (v : ℝ) * l₂ := by rfl

@[simp] lemma PsiChoice.psi_kappa (l₁ l₂ : ℝ) (u v : ℕ) :
    PsiChoice.kappa.psi l₁ l₂ u v = (u : ℝ) * (v : ℝ) * l₁ * l₂ := by rfl

@[simp] lemma PsiChoice.psi_lambda (l₁ l₂ : ℝ) (u v : ℕ) :
    PsiChoice.lambda.psi l₁ l₂ u v =
      (u : ℝ) * l₁ + (v : ℝ) * l₂ + (u : ℝ) * (v : ℝ) * l₁ * l₂ := by rfl

/-- The variance-bound factor $\Psi(u, v)$ specified in Section 2 for each `PsiChoice`. -/
def PsiChoice.Psi : PsiChoice → ℕ → ℕ → ℝ
  | .theta, _, v => 2 * (v : ℝ)
  | .eta, u, v => (u : ℝ) + (v : ℝ)
  | .kappa, u, v => (u : ℝ) * (v : ℝ)
  | .lambda, u, v => ((u : ℝ) + (v : ℝ) + (u : ℝ) * (v : ℝ)) / 2

@[simp] lemma PsiChoice.Psi_theta (u v : ℕ) : PsiChoice.theta.Psi u v = 2 * (v : ℝ) := by rfl
@[simp] lemma PsiChoice.Psi_eta (u v : ℕ) : PsiChoice.eta.Psi u v = (u : ℝ) + (v : ℝ) := by rfl
@[simp] lemma PsiChoice.Psi_kappa (u v : ℕ) : PsiChoice.kappa.Psi u v = (u : ℝ) * (v : ℝ) := by rfl
@[simp] lemma PsiChoice.Psi_lambda (u v : ℕ) :
    PsiChoice.lambda.Psi u v = ((u : ℝ) + (v : ℝ) + (u : ℝ) * (v : ℝ)) / 2 := by rfl

/-- Two-sided $(\Lambda_1(E), \psi, \epsilon)$-weak dependence of a $\mathbb{Z}$-indexed
$E$-valued process `Z` under probability measure `P` (`def_weak_dep`). -/
def IsPsiWeaklyDependent {Ω E : Type*} [MeasurableSpace Ω] [NormedAddCommGroup E]
    (Z : ℤ → Ω → E) (P : Measure Ω) (ψ : ℝ → ℝ → ℕ → ℕ → ℝ) (ε : ℕ → ℝ) : Prop :=
  Antitone ε ∧ (∀ r : ℕ, 0 ≤ ε r) ∧ Tendsto ε atTop (𝓝 0) ∧
    ∀ (u v : ℕ) (g₁ : (Fin u → E) → ℝ) (g₂ : (Fin v → E) → ℝ),
      InLambdaOne E g₁ → InLambdaOne E g₂ →
        ∀ (s : Fin u → ℤ) (t : Fin v → ℤ) (r : ℕ),
          Monotone s → Monotone t → (∀ i j, s i + (r : ℤ) ≤ t j) →
            |cov[fun ω ↦ g₁ (fun i ↦ Z (s i) ω), fun ω ↦ g₂ (fun j ↦ Z (t j) ω); P]| ≤
              ψ (l1TupleLip g₁) (l1TupleLip g₂) u v * ε r

lemma isPsiWeaklyDependent_def {Ω E : Type*} [MeasurableSpace Ω] [NormedAddCommGroup E]
    (Z : ℤ → Ω → E) (P : Measure Ω) (ψ : ℝ → ℝ → ℕ → ℕ → ℝ) (ε : ℕ → ℝ) :
    IsPsiWeaklyDependent Z P ψ ε =
      (Antitone ε ∧ (∀ r : ℕ, 0 ≤ ε r) ∧ Tendsto ε atTop (𝓝 0) ∧
        ∀ (u v : ℕ) (g₁ : (Fin u → E) → ℝ) (g₂ : (Fin v → E) → ℝ),
          InLambdaOne E g₁ → InLambdaOne E g₂ →
            ∀ (s : Fin u → ℤ) (t : Fin v → ℤ) (r : ℕ),
              Monotone s → Monotone t → (∀ i j, s i + (r : ℤ) ≤ t j) →
                |cov[fun ω ↦ g₁ (fun i ↦ Z (s i) ω), fun ω ↦ g₂ (fun j ↦ Z (t j) ω); P]| ≤
                  ψ (l1TupleLip g₁) (l1TupleLip g₂) u v * ε r) := by rfl

/-- Strict stationarity of a two-sided $\mathbb{Z}$-indexed process `Z` under `P`, via
`ProbabilityTheory.intShift`. -/
def IsTwoSidedStationary {Ω E : Type*} [MeasurableSpace Ω] [MeasurableSpace E]
    (Z : ℤ → Ω → E) (P : Measure Ω) : Prop :=
  (∀ t : ℤ, Measurable (Z t)) ∧
    MeasurePreserving (ProbabilityTheory.intShift E)
      (P.map (fun ω t ↦ Z t ω)) (P.map (fun ω t ↦ Z t ω))

@[simp]
lemma isTwoSidedStationary_iff {Ω E : Type*} [MeasurableSpace Ω] [MeasurableSpace E]
    {Z : ℤ → Ω → E} {P : Measure Ω} :
    IsTwoSidedStationary Z P ↔
      (∀ t : ℤ, Measurable (Z t)) ∧
        MeasurePreserving (ProbabilityTheory.intShift E)
          (P.map (fun ω t ↦ Z t ω)) (P.map (fun ω t ↦ Z t ω)) := Iff.rfl

/-- Ergodicity (and strict stationarity) of a two-sided $\mathbb{Z}$-indexed process `Z` under `P`,
via `ProbabilityTheory.intShift`. -/
def IsTwoSidedErgodic {Ω E : Type*} [MeasurableSpace Ω] [MeasurableSpace E]
    (Z : ℤ → Ω → E) (P : Measure Ω) : Prop :=
  (∀ t : ℤ, Measurable (Z t)) ∧
    Ergodic (ProbabilityTheory.intShift E) (P.map (fun ω t ↦ Z t ω))

@[simp]
lemma isTwoSidedErgodic_iff {Ω E : Type*} [MeasurableSpace Ω] [MeasurableSpace E]
    {Z : ℤ → Ω → E} {P : Measure Ω} :
    IsTwoSidedErgodic Z P ↔
      (∀ t : ℤ, Measurable (Z t)) ∧
        Ergodic (ProbabilityTheory.intShift E) (P.map (fun ω t ↦ Z t ω)) := Iff.rfl

lemma IsTwoSidedErgodic.isTwoSidedStationary {Ω E : Type*} [MeasurableSpace Ω] [MeasurableSpace E]
    {Z : ℤ → Ω → E} {P : Measure Ω} (h : IsTwoSidedErgodic Z P) :
    IsTwoSidedStationary Z P :=
  ⟨h.1, h.2.toMeasurePreserving⟩

end WeakDependenceAndErgodicity

section LearningSetup

variable {Ω EX EY : Type*} [PseudoMetricSpace EX] [NormedAddCommGroup EY]

/-- The population (averaged) risk $R(h) = \mathbb{E}[\ell(h(X_0), Y_0)]$ for `h : ↥𝒳 →ᵇ EY`
and a process `Z` taking `(Z t ω).1 ∈ 𝒳`. -/
def populationRisk [MeasurableSpace Ω] {𝒳 : Set EX} (Z : ℤ → Ω → EX × EY) (P : Measure Ω)
    (ℓ : EY → EY → ℝ) (h : ↥𝒳 →ᵇ EY) (hX : ∀ t ω, (Z t ω).1 ∈ 𝒳) : ℝ :=
  ∫ ω, ℓ (h ⟨(Z 0 ω).1, hX 0 ω⟩) (Z 0 ω).2 ∂P

lemma populationRisk_def [MeasurableSpace Ω] {𝒳 : Set EX} (Z : ℤ → Ω → EX × EY) (P : Measure Ω)
    (ℓ : EY → EY → ℝ) (h : ↥𝒳 →ᵇ EY) (hX : ∀ t ω, (Z t ω).1 ∈ 𝒳) :
    populationRisk Z P ℓ h hX = ∫ ω, ℓ (h ⟨(Z 0 ω).1, hX 0 ω⟩) (Z 0 ω).2 ∂P := by rfl

/-- The empirical risk $\widehat{R}_n(h) = n^{-1} \sum_{i=1}^n \ell(h(X_i), Y_i)$ on a sample
indexed by `1, …, n` (`Fin n` mapped via `i ↦ (i.val + 1 : ℤ)`), expressed via
`ProbabilityTheory.empiricalRisk`. -/
def empiricalRisk {𝒳 : Set EX} (Z : ℤ → Ω → EX × EY) (ℓ : EY → EY → ℝ) (n : ℕ)
    (h : ↥𝒳 →ᵇ EY) (hX : ∀ t ω, (Z t ω).1 ∈ 𝒳) (ω : Ω) : ℝ :=
  PaperLib.ProbabilityTheory.empiricalRisk
    (fun (h' : ↥𝒳 →ᵇ EY) (z : ↥𝒳 × EY) ↦ ℓ (h' z.1) z.2)
    h (fun i : Fin n ↦ (⟨(Z (i.val + 1 : ℤ) ω).1, hX (i.val + 1 : ℤ) ω⟩, (Z (i.val + 1 : ℤ) ω).2))

lemma empiricalRisk_def {𝒳 : Set EX} (Z : ℤ → Ω → EX × EY) (ℓ : EY → EY → ℝ) (n : ℕ)
    (h : ↥𝒳 →ᵇ EY) (hX : ∀ t ω, (Z t ω).1 ∈ 𝒳) :
    empiricalRisk Z ℓ n h hX = fun ω ↦
      PaperLib.ProbabilityTheory.empiricalRisk
        (fun (h' : ↥𝒳 →ᵇ EY) (z : ↥𝒳 × EY) ↦ ℓ (h' z.1) z.2)
        h (fun i : Fin n ↦
          (⟨(Z (i.val + 1 : ℤ) ω).1, hX (i.val + 1 : ℤ) ω⟩, (Z (i.val + 1 : ℤ) ω).2)) := by rfl

@[simp]
lemma empiricalRisk_apply {𝒳 : Set EX} (Z : ℤ → Ω → EX × EY) (ℓ : EY → EY → ℝ) (n : ℕ)
    (h : ↥𝒳 →ᵇ EY) (hX : ∀ t ω, (Z t ω).1 ∈ 𝒳) (ω : Ω) :
    empiricalRisk Z ℓ n h hX ω =
      (n : ℝ)⁻¹ * ∑ i : Fin n, ℓ (h ⟨(Z (i.val + 1 : ℤ) ω).1, hX (i.val + 1 : ℤ) ω⟩)
        (Z (i.val + 1 : ℤ) ω).2 := by
  rw [empiricalRisk_def]
  dsimp only
  rw [PaperLib.ProbabilityTheory.empiricalRisk_apply, Fintype.card_fin]

/-- Predicate characterizing an oracle population risk minimizer $h_{\mathcal{H}} \in \mathcal{H}$
satisfying $R(h_{\mathcal{H}}) \le R(h)$ for all $h \in \mathcal{H}$. -/
def IsTargetHypothesis [MeasurableSpace Ω] {𝒳 : Set EX} (Z : ℤ → Ω → EX × EY) (P : Measure Ω)
    (ℓ : EY → EY → ℝ) (H : Set (↥𝒳 →ᵇ EY)) (hX : ∀ t ω, (Z t ω).1 ∈ 𝒳)
    (hH : ↥𝒳 →ᵇ EY) : Prop :=
  hH ∈ H ∧ ∀ h ∈ H, populationRisk Z P ℓ hH hX ≤ populationRisk Z P ℓ h hX

@[simp]
lemma isTargetHypothesis_iff [MeasurableSpace Ω] {𝒳 : Set EX} {Z : ℤ → Ω → EX × EY}
    {P : Measure Ω} {ℓ : EY → EY → ℝ} {H : Set (↥𝒳 →ᵇ EY)} {hX : ∀ t ω, (Z t ω).1 ∈ 𝒳}
    {hH : ↥𝒳 →ᵇ EY} :
    IsTargetHypothesis Z P ℓ H hX hH ↔
      hH ∈ H ∧ ∀ h ∈ H, populationRisk Z P ℓ hH hX ≤ populationRisk Z P ℓ h hX := Iff.rfl

/-- Predicate characterizing an empirical risk minimizer $\widehat{h}_n(\omega) \in \mathcal{H}$
satisfying $\widehat{R}_n(\widehat{h}_n(\omega)) \le \widehat{R}_n(h)$ for all $h \in \mathcal{H}$
(`def_hat_h`). -/
def IsEmpiricalTarget {𝒳 : Set EX} (Z : ℤ → Ω → EX × EY) (ℓ : EY → EY → ℝ) (n : ℕ)
    (H : Set (↥𝒳 →ᵇ EY)) (hX : ∀ t ω, (Z t ω).1 ∈ 𝒳) (hHat : Ω → ↥𝒳 →ᵇ EY) : Prop :=
  ∀ ω, hHat ω ∈ H ∧ ∀ h ∈ H, empiricalRisk Z ℓ n (hHat ω) hX ω ≤ empiricalRisk Z ℓ n h hX ω

@[simp]
lemma isEmpiricalTarget_iff {𝒳 : Set EX} {Z : ℤ → Ω → EX × EY} {ℓ : EY → EY → ℝ} {n : ℕ}
    {H : Set (↥𝒳 →ᵇ EY)} {hX : ∀ t ω, (Z t ω).1 ∈ 𝒳} {hHat : Ω → ↥𝒳 →ᵇ EY} :
    IsEmpiricalTarget Z ℓ n H hX hHat ↔
      ∀ ω, hHat ω ∈ H ∧ ∀ h ∈ H,
        empiricalRisk Z ℓ n (hHat ω) hX ω ≤ empiricalRisk Z ℓ n h hX ω := Iff.rfl

/-- Assumption `(A1)`: every $h \in \mathcal{H}$ maps $\mathcal{X}$ into $\mathcal{Y}$, is
$\mathcal{K}_{\mathcal{H}}$-Lipschitz ($\mathcal{K}_{\mathcal{H}} > 0$), and $\mathcal{H}$ is
uniformly bounded in supremum norm. -/
def AssumptionA1 (𝒳 : Set EX) (𝒴 : Set EY) (H : Set (↥𝒳 →ᵇ EY)) (KH : ℝ) : Prop :=
  0 < KH ∧
    (∀ h ∈ H, ∀ x : ↥𝒳, h x ∈ 𝒴) ∧
    (∀ h ∈ H, LipschitzWith KH.toNNReal h) ∧
    ∃ B : ℝ, ∀ h ∈ H, ‖h‖ ≤ B

@[simp]
lemma assumptionA1_iff {𝒳 : Set EX} {𝒴 : Set EY} {H : Set (↥𝒳 →ᵇ EY)} {KH : ℝ} :
    AssumptionA1 𝒳 𝒴 H KH ↔
      0 < KH ∧
        (∀ h ∈ H, ∀ x : ↥𝒳, h x ∈ 𝒴) ∧
        (∀ h ∈ H, LipschitzWith KH.toNNReal h) ∧
        ∃ B : ℝ, ∀ h ∈ H, ‖h‖ ≤ B := Iff.rfl

/-- Assumption `(A2)`: the loss $\ell : \mathcal{Y} \times \mathcal{Y} \to [0, \infty)$ belongs
to $\Lambda_{1, \mathcal{K}_\ell}(\mathcal{Y}^2)$ ($\mathcal{K}_\ell > 0$) and is uniformly
bounded by `M` over $\mathcal{H} \times \mathcal{X} \times \mathcal{Y}$. -/
def AssumptionA2 (𝒳 : Set EX) (𝒴 : Set EY) (H : Set (↥𝒳 →ᵇ EY)) (ℓ : EY → EY → ℝ)
    (Kl M : ℝ) : Prop :=
  0 < Kl ∧
    (∀ y₁ ∈ 𝒴, ∀ y₂ ∈ 𝒴, 0 ≤ ℓ y₁ y₂) ∧
    (∃ B : ℝ, ∀ y₁ ∈ 𝒴, ∀ y₂ ∈ 𝒴, |ℓ y₁ y₂| ≤ B) ∧
    (∀ y₁ ∈ 𝒴, ∀ y₂ ∈ 𝒴, ∀ y₁' ∈ 𝒴, ∀ y₂' ∈ 𝒴,
      |ℓ y₁ y₂ - ℓ y₁' y₂'| ≤ Kl * (‖y₁ - y₁'‖ + ‖y₂ - y₂'‖)) ∧
    (∀ h ∈ H, ∀ x : ↥𝒳, ∀ y ∈ 𝒴, |ℓ (h x) y| ≤ M)

@[simp]
lemma assumptionA2_iff {𝒳 : Set EX} {𝒴 : Set EY} {H : Set (↥𝒳 →ᵇ EY)} {ℓ : EY → EY → ℝ}
    {Kl M : ℝ} :
    AssumptionA2 𝒳 𝒴 H ℓ Kl M ↔
      0 < Kl ∧
        (∀ y₁ ∈ 𝒴, ∀ y₂ ∈ 𝒴, 0 ≤ ℓ y₁ y₂) ∧
        (∃ B : ℝ, ∀ y₁ ∈ 𝒴, ∀ y₂ ∈ 𝒴, |ℓ y₁ y₂| ≤ B) ∧
        (∀ y₁ ∈ 𝒴, ∀ y₂ ∈ 𝒴, ∀ y₁' ∈ 𝒴, ∀ y₂' ∈ 𝒴,
          |ℓ y₁ y₂ - ℓ y₁' y₂'| ≤ Kl * (‖y₁ - y₁'‖ + ‖y₂ - y₂'‖)) ∧
        (∀ h ∈ H, ∀ x : ↥𝒳, ∀ y ∈ 𝒴, |ℓ (h x) y| ≤ M) := Iff.rfl

/-- Exact supremum bound $M = \sup_{h \in \mathcal{H}} \sup_{(x,y) \in \mathcal{X} \times
\mathcal{Y}} |\ell(h(x), y)|$ appearing in `(A2)`. -/
def lossSupBound (𝒳 : Set EX) (𝒴 : Set EY) (H : Set (↥𝒳 →ᵇ EY)) (ℓ : EY → EY → ℝ) : ℝ :=
  sSup {r : ℝ | ∃ h ∈ H, ∃ x : ↥𝒳, ∃ y ∈ 𝒴, r = |ℓ (h x) y|}

lemma lossSupBound_def (𝒳 : Set EX) (𝒴 : Set EY) (H : Set (↥𝒳 →ᵇ EY)) (ℓ : EY → EY → ℝ) :
    lossSupBound 𝒳 𝒴 H ℓ =
      sSup {r : ℝ | ∃ h ∈ H, ∃ x : ↥𝒳, ∃ y ∈ 𝒴, r = |ℓ (h x) y|} := by rfl

/-- Exact supremum Lipschitz constant $L$ of $h \mapsto \ell(h(x), y)$ with respect to the
supremum norm on $\mathcal{H}$ (`def_L`). -/
def lossSupLip (𝒳 : Set EX) (𝒴 : Set EY) (H : Set (↥𝒳 →ᵇ EY)) (ℓ : EY → EY → ℝ) : ℝ :=
  sSup {r : ℝ | ∃ h₁ ∈ H, ∃ h₂ ∈ H, h₁ ≠ h₂ ∧ ∃ x : ↥𝒳, ∃ y ∈ 𝒴,
    r = |ℓ (h₁ x) y - ℓ (h₂ x) y| / ‖h₁ - h₂‖}

lemma lossSupLip_def (𝒳 : Set EX) (𝒴 : Set EY) (H : Set (↥𝒳 →ᵇ EY)) (ℓ : EY → EY → ℝ) :
    lossSupLip 𝒳 𝒴 H ℓ =
      sSup {r : ℝ | ∃ h₁ ∈ H, ∃ h₂ ∈ H, h₁ ≠ h₂ ∧ ∃ x : ↥𝒳, ∃ y ∈ 𝒴,
        r = |ℓ (h₁ x) y - ℓ (h₂ x) y| / ‖h₁ - h₂‖} := by rfl

end LearningSetup

section AssumptionsA3AndA4

/-- Assumption `(A3)`: `Z` is two-sided stationary and ergodic and
$(\Lambda_1(E_X \times E_Y), \psi, \epsilon)$-weakly dependent (with $\ell^1$ product norm via
`WithLp 1 (EX × EY)`) satisfying the moment-type sum condition `\label{cond_under_WD}`:
$\sum_{j \ge 0} (j + 1)^k \epsilon_j \le L_1 L_2^k (k!)^\mu$ for all $k \ge 0$. -/
def AssumptionA3 {Ω EX EY : Type*} [MeasurableSpace Ω]
    [NormedAddCommGroup EX] [MeasurableSpace EX]
    [NormedAddCommGroup EY] [MeasurableSpace EY]
    (Z : ℤ → Ω → EX × EY) (P : Measure Ω) (choice : PsiChoice)
    (ε : ℕ → ℝ) (L₁ L₂ μ : ℝ) : Prop :=
  IsTwoSidedErgodic Z P ∧
    IsPsiWeaklyDependent (fun t ω ↦ WithLp.toLp 1 (Z t ω)) P choice.psi ε ∧
    0 ≤ L₁ ∧ 0 ≤ L₂ ∧ 0 ≤ μ ∧
    ∀ k : ℕ, Summable (fun j : ℕ ↦ ((j + 1 : ℕ) : ℝ) ^ k * ε j) ∧
      ∑' j : ℕ, ((j + 1 : ℕ) : ℝ) ^ k * ε j ≤ L₁ * L₂ ^ k * ((k.factorial : ℝ) ^ μ)

lemma assumptionA3_def {Ω EX EY : Type*} [MeasurableSpace Ω]
    [NormedAddCommGroup EX] [MeasurableSpace EX]
    [NormedAddCommGroup EY] [MeasurableSpace EY]
    (Z : ℤ → Ω → EX × EY) (P : Measure Ω) (choice : PsiChoice)
    (ε : ℕ → ℝ) (L₁ L₂ μ : ℝ) :
    AssumptionA3 Z P choice ε L₁ L₂ μ =
      (IsTwoSidedErgodic Z P ∧
        IsPsiWeaklyDependent (fun t ω ↦ WithLp.toLp 1 (Z t ω)) P choice.psi ε ∧
        0 ≤ L₁ ∧ 0 ≤ L₂ ∧ 0 ≤ μ ∧
        ∀ k : ℕ, Summable (fun j : ℕ ↦ ((j + 1 : ℕ) : ℝ) ^ k * ε j) ∧
          ∑' j : ℕ, ((j + 1 : ℕ) : ℝ) ^ k * ε j ≤ L₁ * L₂ ^ k * ((k.factorial : ℝ) ^ μ)) := by rfl

/-- Hölder space $\mathcal{C}^s(S)$ on a subset $S \subseteq \mathbb{R}^d$ for $s > 0$:
bounded $C^{\lfloor s \rfloor}$ derivatives within $S$ and $(s - \lfloor s \rfloor)$-Hölder
`⌊s⌋₊`-th iterated Fréchet derivative on $S$. -/
def IsHolderCsOn (d : ℕ) (s : ℝ) (S : Set (EuclideanSpace ℝ (Fin d)))
    (f : EuclideanSpace ℝ (Fin d) → ℝ) : Prop :=
  0 < s ∧
    ContDiffOn ℝ ⌊s⌋₊ f S ∧
    (∀ i ≤ ⌊s⌋₊, ∃ C : ℝ, ∀ x ∈ S, ‖iteratedFDerivWithin ℝ i f S x‖ ≤ C) ∧
    ∃ K : ℝ≥0, HolderOnWith K (Real.toNNReal (s - ⌊s⌋₊)) (iteratedFDerivWithin ℝ ⌊s⌋₊ f S) S

@[simp]
lemma isHolderCsOn_iff {d : ℕ} {s : ℝ} {S : Set (EuclideanSpace ℝ (Fin d))}
    {f : EuclideanSpace ℝ (Fin d) → ℝ} :
    IsHolderCsOn d s S f ↔
      0 < s ∧
        ContDiffOn ℝ ⌊s⌋₊ f S ∧
        (∀ i ≤ ⌊s⌋₊, ∃ C : ℝ, ∀ x ∈ S, ‖iteratedFDerivWithin ℝ i f S x‖ ≤ C) ∧
        ∃ K : ℝ≥0, HolderOnWith K (Real.toNNReal (s - ⌊s⌋₊))
          (iteratedFDerivWithin ℝ ⌊s⌋₊ f S) S := Iff.rfl

/-- Assumption `(A4)`: $\mathcal{X} \subset \mathbb{R}^d$ is pre-compact (bounded), and every
$h \in \mathcal{H}$ agrees on $\mathcal{X}$ with some function in
$\mathcal{C}^s(\overline{\mathcal{X}})$ ($s > 0$). -/
def AssumptionA4 (d : ℕ) (𝒳 : Set (EuclideanSpace ℝ (Fin d)))
    (H : Set (↥𝒳 →ᵇ ℝ)) (s : ℝ) : Prop :=
  Bornology.IsBounded 𝒳 ∧ 0 < s ∧
    ∀ h ∈ H, ∃ f : EuclideanSpace ℝ (Fin d) → ℝ,
      IsHolderCsOn d s (closure 𝒳) f ∧ ∀ x : ↥𝒳, f x.1 = h x

@[simp]
lemma assumptionA4_iff {d : ℕ} {𝒳 : Set (EuclideanSpace ℝ (Fin d))}
    {H : Set (↥𝒳 →ᵇ ℝ)} {s : ℝ} :
    AssumptionA4 d 𝒳 H s ↔
      Bornology.IsBounded 𝒳 ∧ 0 < s ∧
        ∀ h ∈ H, ∃ f : EuclideanSpace ℝ (Fin d) → ℝ,
          IsHolderCsOn d s (closure 𝒳) f ∧ ∀ x : ↥𝒳, f x.1 = h x := Iff.rfl

end AssumptionsA3AndA4

section AffineCausalExogenous

/-- Past $\sigma$-algebra $\mathcal{V}_i = \sigma(Z_t : t \le i)$ for a two-sided process `Z`. -/
@[instance_reducible]
def twoSidedPastSigma {Ω E : Type*} [MeasurableSpace E] (Z : ℤ → Ω → E) (i : ℤ) :
    MeasurableSpace Ω :=
  ⨆ (t : ℤ) (_ : t ≤ i), MeasurableSpace.comap (Z t) inferInstance

lemma twoSidedPastSigma_def {Ω E : Type*} [MeasurableSpace E] (Z : ℤ → Ω → E) (i : ℤ) :
    twoSidedPastSigma Z i =
      ⨆ (t : ℤ) (_ : t ≤ i), MeasurableSpace.comap (Z t) inferInstance := by rfl

variable {Ω : Type*} [MeasurableSpace Ω]

/-- Class $\mathcal{AC}$-$X(\mathcal{M}, f)$ (`Model_AC_X`): a process `(Y_t)_{t ∈ ℤ}` satisfies
$Y_t = \mathcal{M}(Y_{t-1},\dots; \chi_{t-1},\dots)\xi_t + f(Y_{t-1},\dots; \chi_{t-1},\dots)$
with centered i.i.d. innovations `ξ` having finite $r$-th moment ($r \ge 2$) and unit variance. -/
def IsAffineCausalExogModel {dx : ℕ} (P : Measure Ω)
    (ℳ f : (ℕ → ℝ) → (ℕ → EuclideanSpace ℝ (Fin dx)) → ℝ)
    (Y : ℤ → Ω → ℝ) (χ : ℤ → Ω → EuclideanSpace ℝ (Fin dx))
    (ξ : ℤ → Ω → ℝ) (r : ℝ) : Prop :=
  Measurable (Function.uncurry ℳ) ∧ Measurable (Function.uncurry f) ∧
    (∀ t, Measurable (Y t)) ∧ (∀ t, Measurable (χ t)) ∧ (∀ t, Measurable (ξ t)) ∧
    ProbabilityTheory.iIndepFun ξ P ∧
    (∀ t, ProbabilityTheory.IdentDistrib (ξ t) (ξ 0) P P) ∧
    (∫ ω, ξ 0 ω ∂P = 0) ∧ 2 ≤ r ∧
    MemLp (ξ 0) (ENNReal.ofReal r) P ∧ (∫ ω, (ξ 0 ω) ^ 2 ∂P = 1) ∧
    ∀ (t : ℤ) (ω : Ω),
      Y t ω =
        ℳ (fun k ↦ Y (t - (k + 1 : ℤ)) ω) (fun k ↦ χ (t - (k + 1 : ℤ)) ω) * ξ t ω +
          f (fun k ↦ Y (t - (k + 1 : ℤ)) ω) (fun k ↦ χ (t - (k + 1 : ℤ)) ω)

lemma isAffineCausalExogModel_def {dx : ℕ} (P : Measure Ω)
    (ℳ f : (ℕ → ℝ) → (ℕ → EuclideanSpace ℝ (Fin dx)) → ℝ)
    (Y : ℤ → Ω → ℝ) (χ : ℤ → Ω → EuclideanSpace ℝ (Fin dx))
    (ξ : ℤ → Ω → ℝ) (r : ℝ) :
    IsAffineCausalExogModel P ℳ f Y χ ξ r =
      (Measurable (Function.uncurry ℳ) ∧ Measurable (Function.uncurry f) ∧
        (∀ t, Measurable (Y t)) ∧ (∀ t, Measurable (χ t)) ∧ (∀ t, Measurable (ξ t)) ∧
        ProbabilityTheory.iIndepFun ξ P ∧
        (∀ t, ProbabilityTheory.IdentDistrib (ξ t) (ξ 0) P P) ∧
        (∫ ω, ξ 0 ω ∂P = 0) ∧ 2 ≤ r ∧
        MemLp (ξ 0) (ENNReal.ofReal r) P ∧ (∫ ω, (ξ 0 ω) ^ 2 ∂P = 1) ∧
        ∀ (t : ℤ) (ω : Ω),
          Y t ω =
            ℳ (fun k ↦ Y (t - (k + 1 : ℤ)) ω) (fun k ↦ χ (t - (k + 1 : ℤ)) ω) * ξ t ω +
              f (fun k ↦ Y (t - (k + 1 : ℤ)) ω) (fun k ↦ χ (t - (k + 1 : ℤ)) ω)) := by rfl

/-- Assumption $\mathbf{A}(\Psi)$ (for $\Psi = f$ or $\mathcal{M}$) on infinite past sequences,
guarded against divergent series via extended nonnegative summation `ℝ≥0∞`. -/
def AssumptionAPsi {dx : ℕ} (Ψ : (ℕ → ℝ) → (ℕ → EuclideanSpace ℝ (Fin dx)) → ℝ)
    (αY αχ : ℕ → ℝ) : Prop :=
  (∀ k, 0 ≤ αY k) ∧ (∀ k, 0 ≤ αχ k) ∧ Summable αY ∧ Summable αχ ∧
    ∀ y y' : ℕ → ℝ, ∀ x x' : ℕ → EuclideanSpace ℝ (Fin dx),
      ENNReal.ofReal |Ψ y x - Ψ y' x'| ≤
        (∑' k : ℕ, ENNReal.ofReal (αY k * |y k - y' k|)) +
          ∑' k : ℕ, ENNReal.ofReal (αχ k * ‖x k - x' k‖)

lemma assumptionAPsi_def {dx : ℕ} (Ψ : (ℕ → ℝ) → (ℕ → EuclideanSpace ℝ (Fin dx)) → ℝ)
    (αY αχ : ℕ → ℝ) :
    AssumptionAPsi Ψ αY αχ =
      ((∀ k, 0 ≤ αY k) ∧ (∀ k, 0 ≤ αχ k) ∧ Summable αY ∧ Summable αχ ∧
        ∀ y y' : ℕ → ℝ, ∀ x x' : ℕ → EuclideanSpace ℝ (Fin dx),
          ENNReal.ofReal |Ψ y x - Ψ y' x'| ≤
            (∑' k : ℕ, ENNReal.ofReal (αY k * |y k - y' k|)) +
              ∑' k : ℕ, ENNReal.ofReal (αχ k * ‖x k - x' k‖)) := by rfl

/-- Assumption $\mathbf{A}(H)$ for volatility $H = \mathcal{M}^2$ in ARCH-X type models
($f = 0$), guarded via `ℝ≥0∞` summation. -/
def AssumptionAH {dx : ℕ} (ℳ f : (ℕ → ℝ) → (ℕ → EuclideanSpace ℝ (Fin dx)) → ℝ)
    (αY αχ : ℕ → ℝ) : Prop :=
  (∀ y x, f y x = 0) ∧ (∀ k, 0 ≤ αY k) ∧ (∀ k, 0 ≤ αχ k) ∧ Summable αY ∧ Summable αχ ∧
    ∀ y y' : ℕ → ℝ, ∀ x x' : ℕ → EuclideanSpace ℝ (Fin dx),
      ENNReal.ofReal |(ℳ y x) ^ 2 - (ℳ y' x') ^ 2| ≤
        (∑' k : ℕ, ENNReal.ofReal (αY k * |(y k) ^ 2 - (y' k) ^ 2|)) +
          ∑' k : ℕ, ENNReal.ofReal (αχ k * ‖x k - x' k‖)

lemma assumptionAH_def {dx : ℕ} (ℳ f : (ℕ → ℝ) → (ℕ → EuclideanSpace ℝ (Fin dx)) → ℝ)
    (αY αχ : ℕ → ℝ) :
    AssumptionAH ℳ f αY αχ =
      ((∀ y x, f y x = 0) ∧ (∀ k, 0 ≤ αY k) ∧ (∀ k, 0 ≤ αχ k) ∧ Summable αY ∧ Summable αχ ∧
        ∀ y y' : ℕ → ℝ, ∀ x x' : ℕ → EuclideanSpace ℝ (Fin dx),
          ENNReal.ofReal |(ℳ y x) ^ 2 - (ℳ y' x') ^ 2| ≤
            (∑' k : ℕ, ENNReal.ofReal (αY k * |(y k) ^ 2 - (y' k) ^ 2|)) +
              ∑' k : ℕ, ENNReal.ofReal (αχ k * ‖x k - x' k‖)) := by rfl

/-- Covariate autoregressive structure `\label{Process_X_AC_X}` and `L^r`-Lipschitz contraction
`\label{exp_Lip_cov_AC_X}`. -/
def CovariateARProcess {dx dη : ℕ} (P : Measure Ω)
    (g : (ℕ → EuclideanSpace ℝ (Fin dx)) → EuclideanSpace ℝ (Fin dη) → EuclideanSpace ℝ (Fin dx))
    (χ : ℤ → Ω → EuclideanSpace ℝ (Fin dx))
    (ξ : ℤ → Ω → ℝ) (η : ℤ → Ω → EuclideanSpace ℝ (Fin dη))
    (αg : ℕ → ℝ) (r : ℝ) : Prop :=
  ProbabilityTheory.iIndepFun (fun t ω ↦ (η t ω, ξ t ω)) P ∧
    (∀ t, ProbabilityTheory.IdentDistrib
      (fun ω ↦ (η t ω, ξ t ω)) (fun ω ↦ (η 0 ω, ξ 0 ω)) P P) ∧
    (∫ ω, η 0 ω ∂P = 0) ∧ 1 ≤ r ∧
    MemLp (fun ω ↦ g 0 (η 0 ω)) (ENNReal.ofReal r) P ∧
    (∀ k, 0 ≤ αg k) ∧ Summable αg ∧ (∑' k : ℕ, αg k < 1) ∧
    (∀ t ω, χ t ω = g (fun k ↦ χ (t - (k + 1 : ℤ)) ω) (η t ω)) ∧
    ∀ x x' : ℕ → EuclideanSpace ℝ (Fin dx),
      eLpNorm (fun ω ↦ ‖g x (η 0 ω) - g x' (η 0 ω)‖) (ENNReal.ofReal r) P ≤
        ∑' k : ℕ, ENNReal.ofReal (αg k * ‖x k - x' k‖)

lemma covariateARProcess_def {dx dη : ℕ} (P : Measure Ω)
    (g : (ℕ → EuclideanSpace ℝ (Fin dx)) → EuclideanSpace ℝ (Fin dη) → EuclideanSpace ℝ (Fin dx))
    (χ : ℤ → Ω → EuclideanSpace ℝ (Fin dx))
    (ξ : ℤ → Ω → ℝ) (η : ℤ → Ω → EuclideanSpace ℝ (Fin dη))
    (αg : ℕ → ℝ) (r : ℝ) :
    CovariateARProcess P g χ ξ η αg r =
      (ProbabilityTheory.iIndepFun (fun t ω ↦ (η t ω, ξ t ω)) P ∧
        (∀ t, ProbabilityTheory.IdentDistrib
          (fun ω ↦ (η t ω, ξ t ω)) (fun ω ↦ (η 0 ω, ξ 0 ω)) P P) ∧
        (∫ ω, η 0 ω ∂P = 0) ∧ 1 ≤ r ∧
        MemLp (fun ω ↦ g 0 (η 0 ω)) (ENNReal.ofReal r) P ∧
        (∀ k, 0 ≤ αg k) ∧ Summable αg ∧ (∑' k : ℕ, αg k < 1) ∧
        (∀ t ω, χ t ω = g (fun k ↦ χ (t - (k + 1 : ℤ)) ω) (η t ω)) ∧
        ∀ x x' : ℕ → EuclideanSpace ℝ (Fin dx),
          eLpNorm (fun ω ↦ ‖g x (η 0 ω) - g x' (η 0 ω)‖) (ENNReal.ofReal r) P ≤
            ∑' k : ℕ, ENNReal.ofReal (αg k * ‖x k - x' k‖)) := by rfl

/-- Contraction coefficient sequence $\alpha_k$ in `\label{Assum_lip_coefs}`:
$\max\{\alpha_k(g), \alpha_{k,Y}(f) + \|\xi_0\|_r \alpha_{k,Y}(\mathcal{M}) +
\|\xi_0\|_r^2 \alpha_{k,Y}(H)\}$. -/
def contractionSeqACX (P : Measure Ω) (ξ₀ : Ω → ℝ) (r : ℝ)
    (αg αYf αYM αYH : ℕ → ℝ) (k : ℕ) : ℝ :=
  let xiNorm : ℝ := (eLpNorm ξ₀ (ENNReal.ofReal r) P).toReal
  max (αg k) (αYf k + xiNorm * αYM k + xiNorm ^ 2 * αYH k)

lemma contractionSeqACX_def (P : Measure Ω) (ξ₀ : Ω → ℝ) (r : ℝ)
    (αg αYf αYM αYH : ℕ → ℝ) (k : ℕ) :
    contractionSeqACX P ξ₀ r αg αYf αYM αYH k =
      let xiNorm : ℝ := (eLpNorm ξ₀ (ENNReal.ofReal r) P).toReal
      max (αg k) (αYf k + xiNorm * αYM k + xiNorm ^ 2 * αYH k) := by rfl

/-- The contraction condition `\label{Assum_lip_coefs}` on `contractionSeqACX`. -/
def ContractionACX (P : Measure Ω) (ξ₀ : Ω → ℝ) (r : ℝ)
    (αg αYf αYM αYH : ℕ → ℝ) : Prop :=
  1 ≤ r ∧ Summable (contractionSeqACX P ξ₀ r αg αYf αYM αYH) ∧
    ∑' k : ℕ, contractionSeqACX P ξ₀ r αg αYf αYM αYH k < 1

lemma contractionACX_def (P : Measure Ω) (ξ₀ : Ω → ℝ) (r : ℝ)
    (αg αYf αYM αYH : ℕ → ℝ) :
    ContractionACX P ξ₀ r αg αYf αYM αYH =
      (1 ≤ r ∧ Summable (contractionSeqACX P ξ₀ r αg αYf αYM αYH) ∧
        ∑' k : ℕ, contractionSeqACX P ξ₀ r αg αYf αYM αYH k < 1) := by rfl

/-- The $\tau$-dependence coefficient $\tau(\mathcal{V}, U)$ of Dedecker and Prieur (2004)
for a sub-$\sigma$-algebra `mV` and `E^l`-valued random vector `U`, expressed via the regular
conditional distribution kernel `ProbabilityTheory.condDistrib` given `mV ⊓ mΩ`. -/
def tauPairCoeff {Ω E : Type*} [NormedAddCommGroup E] [MeasurableSpace E] [StandardBorelSpace E]
    {mΩ : MeasurableSpace Ω} (mV : MeasurableSpace Ω) {l : ℕ} (U : Ω → Fin l → E)
    (P : @Measure Ω mΩ) [IsProbabilityMeasure P] : ℝ≥0∞ :=
  ∫⁻ ω, ⨆ (h : {h : (Fin l → E) → ℝ // InLambdaOne E h}),
    ENNReal.ofReal |(∫ x, h.1 x ∂(@ProbabilityTheory.condDistrib Ω Ω (Fin l → E)
      inferInstance inferInstance inferInstance mΩ (mV ⊓ mΩ) U id P inferInstance ω)) -
      ∫ x, h.1 x ∂(@Measure.map Ω (Fin l → E) mΩ inferInstance U P)| ∂P

lemma tauPairCoeff_def {Ω E : Type*} [NormedAddCommGroup E] [MeasurableSpace E]
    [StandardBorelSpace E] {mΩ : MeasurableSpace Ω} (mV : MeasurableSpace Ω) {l : ℕ}
    (U : Ω → Fin l → E) (P : @Measure Ω mΩ) [IsProbabilityMeasure P] :
    tauPairCoeff mV U P =
      ∫⁻ ω, ⨆ (h : {h : (Fin l → E) → ℝ // InLambdaOne E h}),
        ENNReal.ofReal |(∫ x, h.1 x ∂(@ProbabilityTheory.condDistrib Ω Ω (Fin l → E)
          inferInstance inferInstance inferInstance mΩ (mV ⊓ mΩ) U id P inferInstance ω)) -
          ∫ x, h.1 x ∂(@Measure.map Ω (Fin l → E) mΩ inferInstance U P)| ∂P := by rfl

/-- The $\tau$-weak dependence coefficient $\tau(j) = \sup_{k > 0} \tau_k(j)$ of a two-sided
process `Z` at lag `j`. -/
def tauCoeff {E : Type*} [NormedAddCommGroup E] [MeasurableSpace E] [StandardBorelSpace E]
    (Z : ℤ → Ω → E) (P : Measure Ω) [IsProbabilityMeasure P] (j : ℕ) : ℝ≥0∞ :=
  ⨆ (l : ℕ) (_ : 0 < l) (i : ℤ) (t : Fin l → ℤ)
    (_ : StrictMono t) (_ : i + (j : ℤ) ≤ t ⟨0, ‹0 < l›⟩),
    (l : ℝ≥0∞)⁻¹ * tauPairCoeff (twoSidedPastSigma Z i) (fun ω a ↦ Z (t a) ω) P

lemma tauCoeff_def {E : Type*} [NormedAddCommGroup E] [MeasurableSpace E] [StandardBorelSpace E]
    (Z : ℤ → Ω → E) (P : Measure Ω) [IsProbabilityMeasure P] (j : ℕ) :
    tauCoeff Z P j =
      ⨆ (l : ℕ) (_ : 0 < l) (i : ℤ) (t : Fin l → ℤ)
        (_ : StrictMono t) (_ : i + (j : ℤ) ≤ t ⟨0, ‹0 < l›⟩),
        (l : ℝ≥0∞)⁻¹ * tauPairCoeff (twoSidedPastSigma Z i) (fun ω a ↦ Z (t a) ω) P := by rfl

/-- Linear basis-expansion predictor `\label{linear_pred}`:
$h_\theta(x) = \sum_{j=0}^q \langle \theta_j, \phi_j(x) \rangle$. -/
def linearPredictor {p dx d₀ q : ℕ}
    (φ : Fin (q + 1) → (Fin p → ℝ × EuclideanSpace ℝ (Fin dx)) → EuclideanSpace ℝ (Fin d₀))
    (θ : Fin (q + 1) → EuclideanSpace ℝ (Fin d₀))
    (x : Fin p → ℝ × EuclideanSpace ℝ (Fin dx)) : ℝ :=
  ∑ j : Fin (q + 1), @inner ℝ _ _ (θ j) (φ j x)

lemma linearPredictor_def {p dx d₀ q : ℕ}
    (φ : Fin (q + 1) → (Fin p → ℝ × EuclideanSpace ℝ (Fin dx)) → EuclideanSpace ℝ (Fin d₀)) :
    linearPredictor φ = fun θ x ↦ ∑ j : Fin (q + 1), @inner ℝ _ _ (θ j) (φ j x) := by rfl

@[simp]
lemma linearPredictor_apply {p dx d₀ q : ℕ}
    (φ : Fin (q + 1) → (Fin p → ℝ × EuclideanSpace ℝ (Fin dx)) → EuclideanSpace ℝ (Fin d₀))
    (θ : Fin (q + 1) → EuclideanSpace ℝ (Fin d₀))
    (x : Fin p → ℝ × EuclideanSpace ℝ (Fin dx)) :
    linearPredictor φ θ x = ∑ j : Fin (q + 1), @inner ℝ _ _ (θ j) (φ j x) := by rfl

/-- Linear autoregressive predictor with exogenous covariates `\label{linear_AR_pred}`:
$h_\theta(x) = \theta_0 + \sum_{j=0}^{p-1} (\theta_{j,Y} y_j + \langle \theta_{j,\chi}, \chi_j
\rangle)$. -/
def linearARPredictor {p dx : ℕ}
    (θ₀ : ℝ) (θY : Fin p → ℝ) (θχ : Fin p → EuclideanSpace ℝ (Fin dx))
    (x : Fin p → ℝ × EuclideanSpace ℝ (Fin dx)) : ℝ :=
  θ₀ + ∑ j : Fin p, (θY j * (x j).1 + @inner ℝ _ _ (θχ j) (x j).2)

lemma linearARPredictor_def {p dx : ℕ} :
    linearARPredictor (p := p) (dx := dx) = fun θ₀ θY θχ x ↦
      θ₀ + ∑ j : Fin p, (θY j * (x j).1 + @inner ℝ _ _ (θχ j) (x j).2) := by rfl

@[simp]
lemma linearARPredictor_apply {p dx : ℕ}
    (θ₀ : ℝ) (θY : Fin p → ℝ) (θχ : Fin p → EuclideanSpace ℝ (Fin dx))
    (x : Fin p → ℝ × EuclideanSpace ℝ (Fin dx)) :
    linearARPredictor θ₀ θY θχ x =
      θ₀ + ∑ j : Fin p, (θY j * (x j).1 + @inner ℝ _ _ (θχ j) (x j).2) := by rfl

end AffineCausalExogenous

end Papers.arxiv_2210_00088
