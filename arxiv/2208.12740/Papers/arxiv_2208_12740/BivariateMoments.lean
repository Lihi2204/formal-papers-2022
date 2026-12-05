module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nadeem Rao, Mamta Rani, Adem Kiliçman,
   Pradeep Malik, Mohammad Ayman-Mursaleen, "Blending type Approximations by Kantorovich variant
   of $\alpha$-Schurer operators", arXiv:2208.12740 (v1), https://arxiv.org/abs/2208.12740.
   Original paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2208_12740.Moments

import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-!
# Bivariate Blending-Type Kantorovich $\alpha$-Schurer Operators: Bundling and Moments

Canonical `PositiveLinearMap` bundling of the bivariate blending-type Kantorovich
$\alpha$-Schurer operator $K_{m_1,m_2,q_1,q_2}^{\rho,\lambda_1,\lambda_2}$ acting from
$C([0, 1 + q_1] \times [0, 1 + q_2], \mathbb{R})$ into $C([0, 1]^2, \mathbb{R})$, together
with exact bivariate raw and central moments of total order $\le 2$ proved under standard
Lean axioms via tensor-product factorization.

## Main declarations
- `bivariateSchurerKantorovichPosMap`, `bivariateSchurerKantorovichPosMap_apply`,
  `bivariateSchurerKantorovichPosMap_of_global`, `bivariateSchurerKantorovichPosMap_one`:
  canonical `PositiveLinearMap` bundling and preservation of $1$.
- `bivariateSchurerKantorovichOp_e00`, `e10`, `e01`, `e11`, `e20`, `e02`: exact bivariate
  raw moments (repaired `\label{lem2}`).
- `bivariateSchurerKantorovichOp_eta00`, `eta10`, `eta01`, `eta11`, `eta20`, `eta02`,
  `eta20_eq_univariate`, `eta02_eq_univariate`: exact bivariate central moments and
  univariate reductions (repaired `\label{lem3}`).

## Source correspondence
- `Schurer_stancu_operators.tex` (`arXiv:2208.12740v1`):
  Section 6 (`\eqref{eqn1.211}`, Lemma `\label{lem2}` L489–518, Lemma `\label{lem3}`
  L519–549).

## Formalization Notes
- The printed bivariate raw and central moment formulas in `\label{lem2}` (L492–505) and
  `\label{lem3}` (L523–536) inherit the Section 2 discrepancies, omit product parentheses in
  $e_{1,1}$ and $\eta_{1,1}$, and mix indices between the two coordinates; exact repaired
  formulas are proved here, with disproofs in `Papers/arxiv_2208_12740/Errata.lean`.
-/

public section

open Filter Set Finset BigOperators MeasureTheory

namespace Papers.arxiv_2208_12740

/-! ### Canonical `PositiveLinearMap` Bundling of the Bivariate Operator -/

private noncomputable def bivariateExt {q₁ q₂ : ℕ}
    (g : C(Set.Icc (0 : ℝ) (1 + (q₁ : ℝ)) × Set.Icc (0 : ℝ) (1 + (q₂ : ℝ)), ℝ)) :
    ℝ × ℝ → ℝ :=
  fun p ↦ g (Set.projIcc 0 (1 + (q₁ : ℝ)) (by positivity) p.1,
    Set.projIcc 0 (1 + (q₂ : ℝ)) (by positivity) p.2)

private lemma continuous_bivariateExt {q₁ q₂ : ℕ}
    (g : C(Set.Icc (0 : ℝ) (1 + (q₁ : ℝ)) × Set.Icc (0 : ℝ) (1 + (q₂ : ℝ)), ℝ)) :
    Continuous (bivariateExt g) :=
  g.continuous.comp
    ((continuous_projIcc.comp continuous_fst).prodMk (continuous_projIcc.comp continuous_snd))

private lemma continuous_rpow_of_pos {rho : ℝ} (hrho : 0 < rho) :
    Continuous fun t : ℝ ↦ t ^ rho :=
  continuous_iff_continuousAt.mpr fun t ↦ Real.continuousAt_rpow_const t rho (Or.inr hrho.le)

private lemma continuous_bivariateIntegrand (m₁ m₂ q₁ q₂ i₁ i₂ : ℕ) {rho : ℝ} (hrho : 0 < rho)
    (g : C(Set.Icc (0 : ℝ) (1 + (q₁ : ℝ)) × Set.Icc (0 : ℝ) (1 + (q₂ : ℝ)), ℝ)) :
    Continuous (Function.uncurry fun t₂ t₁ : ℝ ↦ bivariateExt g
      (((i₁ : ℝ) + t₁ ^ rho) / ((m₁ : ℝ) + 1), ((i₂ : ℝ) + t₂ ^ rho) / ((m₂ : ℝ) + 1))) :=
  (continuous_bivariateExt g).comp
    (((continuous_const.add ((continuous_rpow_of_pos hrho).comp continuous_snd)).div_const
      _).prodMk
      ((continuous_const.add ((continuous_rpow_of_pos hrho).comp continuous_fst)).div_const _))

private lemma intervalIntegrable_bivariateInner (m₁ m₂ q₁ q₂ i₁ i₂ : ℕ) {rho : ℝ}
    (hrho : 0 < rho)
    (g : C(Set.Icc (0 : ℝ) (1 + (q₁ : ℝ)) × Set.Icc (0 : ℝ) (1 + (q₂ : ℝ)), ℝ)) (t₂ : ℝ) :
    IntervalIntegrable (fun t₁ : ℝ ↦ bivariateExt g (((i₁ : ℝ) + t₁ ^ rho) / ((m₁ : ℝ) + 1),
      ((i₂ : ℝ) + t₂ ^ rho) / ((m₂ : ℝ) + 1))) volume 0 1 :=
  ((continuous_bivariateIntegrand m₁ m₂ q₁ q₂ i₁ i₂ hrho g).comp
    (continuous_const.prodMk continuous_id)).intervalIntegrable 0 1

private lemma intervalIntegrable_bivariateOuter (m₁ m₂ q₁ q₂ i₁ i₂ : ℕ) {rho : ℝ}
    (hrho : 0 < rho)
    (g : C(Set.Icc (0 : ℝ) (1 + (q₁ : ℝ)) × Set.Icc (0 : ℝ) (1 + (q₂ : ℝ)), ℝ)) :
    IntervalIntegrable (fun t₂ : ℝ ↦ ∫ t₁ in (0 : ℝ)..1, bivariateExt g
      (((i₁ : ℝ) + t₁ ^ rho) / ((m₁ : ℝ) + 1), ((i₂ : ℝ) + t₂ ^ rho) / ((m₂ : ℝ) + 1)))
      volume 0 1 :=
  (intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
    (continuous_bivariateIntegrand m₁ m₂ q₁ q₂ i₁ i₂ hrho g) 0 1).intervalIntegrable 0 1

/-- Canonical `PositiveLinearMap` bundling of the bivariate Kantorovich-type $\alpha$-Schurer
operator from $C([0, 1 + q_1] \times [0, 1 + q_2], \mathbb{R})$ into $C([0, 1]^2, \mathbb{R})$
for $\lambda_1, \lambda_2 \in [0, 1]$ and $\rho > 0$. -/
noncomputable def bivariateSchurerKantorovichPosMap (m₁ m₂ q₁ q₂ : ℕ) (lam₁ lam₂ rho : ℝ)
    (hlam₁ : lam₁ ∈ Set.Icc (0 : ℝ) 1) (hlam₂ : lam₂ ∈ Set.Icc (0 : ℝ) 1) (hrho : 0 < rho) :
    C(Set.Icc (0 : ℝ) (1 + (q₁ : ℝ)) × Set.Icc (0 : ℝ) (1 + (q₂ : ℝ)), ℝ) →ₚ[ℝ]
      C(Set.Icc (0 : ℝ) 1 × Set.Icc (0 : ℝ) 1, ℝ) :=
  { toFun := fun g ↦
      ⟨fun y ↦ bivariateSchurerKantorovichOp m₁ m₂ q₁ q₂ lam₁ lam₂ rho
          (bivariateExt g) (y.1 : ℝ) (y.2 : ℝ), by
        simp_rw [bivariateSchurerKantorovichOp_def]
        have h1 : ∀ i₁, Continuous (fun y : Set.Icc (0 : ℝ) 1 × Set.Icc (0 : ℝ) 1 ↦
            alphaSchurerBasis m₁ q₁ i₁ lam₁ (y.1 : ℝ)) := fun i₁ ↦
          (continuous_alphaSchurerBasis m₁ q₁ i₁ lam₁).comp
            (continuous_subtype_val.comp continuous_fst)
        have h2 : ∀ i₂, Continuous (fun y : Set.Icc (0 : ℝ) 1 × Set.Icc (0 : ℝ) 1 ↦
            alphaSchurerBasis m₂ q₂ i₂ lam₂ (y.2 : ℝ)) := fun i₂ ↦
          (continuous_alphaSchurerBasis m₂ q₂ i₂ lam₂).comp
            (continuous_subtype_val.comp continuous_snd)
        fun_prop⟩
    map_add' := fun f g ↦ by
      ext y; simp only [ContinuousMap.coe_mk, ContinuousMap.add_apply,
        bivariateSchurerKantorovichOp_def]
      rw [← Finset.sum_add_distrib]; refine Finset.sum_congr rfl fun i₁ _ ↦ ?_
      rw [← mul_add, ← Finset.sum_add_distrib]; congr 1
      refine Finset.sum_congr rfl fun i₂ _ ↦ ?_; rw [← mul_add]; congr 1
      have hadd : ∀ p, bivariateExt (f + g) p = bivariateExt f p + bivariateExt g p :=
        fun _ ↦ rfl
      simp_rw [hadd,
        intervalIntegral.integral_add (intervalIntegrable_bivariateInner m₁ m₂ q₁ q₂ i₁ i₂ hrho f _)
          (intervalIntegrable_bivariateInner m₁ m₂ q₁ q₂ i₁ i₂ hrho g _)]
      exact intervalIntegral.integral_add
        (intervalIntegrable_bivariateOuter m₁ m₂ q₁ q₂ i₁ i₂ hrho f)
        (intervalIntegrable_bivariateOuter m₁ m₂ q₁ q₂ i₁ i₂ hrho g)
    map_smul' := fun c f ↦ by
      ext y; simp only [ContinuousMap.coe_mk, RingHom.id_apply, ContinuousMap.smul_apply,
        smul_eq_mul, bivariateSchurerKantorovichOp_def]
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i₁ _ ↦ ?_
      rw [← mul_assoc, mul_comm c, mul_assoc]; congr 1; rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i₂ _ ↦ ?_
      simp_rw [show ∀ p, bivariateExt (c • f) p = c * bivariateExt f p from fun _ ↦ rfl,
        intervalIntegral.integral_const_mul]; ring
    monotone' := fun f g hfg y ↦ by
      simp only [bivariateSchurerKantorovichOp_def]
      refine Finset.sum_le_sum fun i₁ _ ↦ mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i₂ _ ↦
        mul_le_mul_of_nonneg_left (intervalIntegral.integral_mono_on zero_le_one
          (intervalIntegrable_bivariateOuter m₁ m₂ q₁ q₂ i₁ i₂ hrho f)
          (intervalIntegrable_bivariateOuter m₁ m₂ q₁ q₂ i₁ i₂ hrho g) fun t₂ _ ↦
          intervalIntegral.integral_mono_on zero_le_one
            (intervalIntegrable_bivariateInner m₁ m₂ q₁ q₂ i₁ i₂ hrho f t₂)
            (intervalIntegrable_bivariateInner m₁ m₂ q₁ q₂ i₁ i₂ hrho g t₂) fun _ _ ↦ hfg _)
          (alphaSchurerBasis_nonneg m₂ q₂ i₂ hlam₂ y.2.2))
        (alphaSchurerBasis_nonneg m₁ q₁ i₁ hlam₁ y.1.2) }

/-- Pointwise evaluation of `bivariateSchurerKantorovichPosMap`. -/
@[simp]
theorem bivariateSchurerKantorovichPosMap_apply (m₁ m₂ q₁ q₂ : ℕ) (lam₁ lam₂ rho : ℝ)
    (hlam₁ : lam₁ ∈ Set.Icc (0 : ℝ) 1) (hlam₂ : lam₂ ∈ Set.Icc (0 : ℝ) 1) (hrho : 0 < rho)
    (g : C(Set.Icc (0 : ℝ) (1 + (q₁ : ℝ)) × Set.Icc (0 : ℝ) (1 + (q₂ : ℝ)), ℝ))
    (y : Set.Icc (0 : ℝ) 1 × Set.Icc (0 : ℝ) 1) :
    bivariateSchurerKantorovichPosMap m₁ m₂ q₁ q₂ lam₁ lam₂ rho hlam₁ hlam₂ hrho g y =
      bivariateSchurerKantorovichOp m₁ m₂ q₁ q₂ lam₁ lam₂ rho
        (fun p ↦ g (Set.projIcc (0 : ℝ) (1 + (q₁ : ℝ)) (by positivity) p.1,
          Set.projIcc (0 : ℝ) (1 + (q₂ : ℝ)) (by positivity) p.2)) (y.1 : ℝ) (y.2 : ℝ) := by
  unfold bivariateSchurerKantorovichPosMap bivariateExt; rfl

/-- Evaluation of `bivariateSchurerKantorovichPosMap` on a function agreeing with a global map
$f : \mathbb{R} \times \mathbb{R} \to \mathbb{R}$ on $[0, 1 + q_1] \times [0, 1 + q_2]$. -/
theorem bivariateSchurerKantorovichPosMap_of_global (m₁ m₂ q₁ q₂ : ℕ) (lam₁ lam₂ rho : ℝ)
    (hlam₁ : lam₁ ∈ Set.Icc (0 : ℝ) 1) (hlam₂ : lam₂ ∈ Set.Icc (0 : ℝ) 1) (hrho : 0 < rho)
    (f : ℝ × ℝ → ℝ)
    (g : C(Set.Icc (0 : ℝ) (1 + (q₁ : ℝ)) × Set.Icc (0 : ℝ) (1 + (q₂ : ℝ)), ℝ))
    (hfg : ∀ p, g p = f (p.1, p.2)) (y : Set.Icc (0 : ℝ) 1 × Set.Icc (0 : ℝ) 1) :
    bivariateSchurerKantorovichPosMap m₁ m₂ q₁ q₂ lam₁ lam₂ rho hlam₁ hlam₂ hrho g y =
      bivariateSchurerKantorovichOp m₁ m₂ q₁ q₂ lam₁ lam₂ rho f (y.1 : ℝ) (y.2 : ℝ) := by
  rw [bivariateSchurerKantorovichPosMap_apply]
  refine bivariateSchurerKantorovichOp_congr_on hrho (fun p hp ↦ ?_) (y.1 : ℝ) (y.2 : ℝ)
  rw [hfg, Set.projIcc_of_mem (by positivity : (0 : ℝ) ≤ 1 + (q₁ : ℝ)) hp.1,
    Set.projIcc_of_mem (by positivity : (0 : ℝ) ≤ 1 + (q₂ : ℝ)) hp.2]

/-! ### Bivariate Raw Moments -/

/-- Zeroth raw moment of the bivariate Kantorovich $\alpha$-Schurer operator. -/
theorem bivariateSchurerKantorovichOp_e00 {m₁ m₂ q₁ q₂ : ℕ}
    (hN₁ : 2 ≤ m₁ + q₁) (hN₂ : 2 ≤ m₂ + q₂) (lam₁ lam₂ rho y₁ y₂ : ℝ) :
    bivariateSchurerKantorovichOp m₁ m₂ q₁ q₂ lam₁ lam₂ rho (fun _ ↦ 1) y₁ y₂ = 1 := by
  simpa only [mul_one, schurerKantorovichOp_e0 hN₁, schurerKantorovichOp_e0 hN₂] using
    bivariateSchurerKantorovichOp_mul_sep m₁ m₂ q₁ q₂ lam₁ lam₂ rho (fun _ ↦ 1) (fun _ ↦ 1) y₁ y₂

/-- Preservation of the constant function $1$ on $[0, 1]^2$ when $m_1 + q_1, m_2 + q_2 \ge 2$. -/
@[simp]
theorem bivariateSchurerKantorovichPosMap_one {m₁ m₂ q₁ q₂ : ℕ} (hN₁ : 2 ≤ m₁ + q₁)
    (hN₂ : 2 ≤ m₂ + q₂) {lam₁ lam₂ rho : ℝ} (hlam₁ : lam₁ ∈ Set.Icc (0 : ℝ) 1)
    (hlam₂ : lam₂ ∈ Set.Icc (0 : ℝ) 1) (hrho : 0 < rho) :
    bivariateSchurerKantorovichPosMap m₁ m₂ q₁ q₂ lam₁ lam₂ rho hlam₁ hlam₂ hrho 1 = 1 := by
  ext y; rw [bivariateSchurerKantorovichPosMap_apply]
  exact bivariateSchurerKantorovichOp_e00 hN₁ hN₂ lam₁ lam₂ rho (y.1 : ℝ) (y.2 : ℝ)

/-- Exact $(1, 0)$ raw moment of the bivariate Kantorovich $\alpha$-Schurer operator. -/
theorem bivariateSchurerKantorovichOp_e10 {m₁ m₂ q₁ q₂ : ℕ} (hN₁ : 2 ≤ m₁ + q₁)
    (hN₂ : 2 ≤ m₂ + q₂) {rho : ℝ} (hrho : 0 < rho) (lam₁ lam₂ y₁ y₂ : ℝ) :
    bivariateSchurerKantorovichOp m₁ m₂ q₁ q₂ lam₁ lam₂ rho (fun p ↦ p.1) y₁ y₂ =
      (((m₁ : ℝ) + q₁) / ((m₁ : ℝ) + 1)) * y₁ + 1 / ((rho + 1) * ((m₁ : ℝ) + 1)) := by
  simpa only [mul_one, schurerKantorovichOp_e1 hN₁ hrho, schurerKantorovichOp_e0 hN₂] using
    bivariateSchurerKantorovichOp_mul_sep m₁ m₂ q₁ q₂ lam₁ lam₂ rho (fun t ↦ t) (fun _ ↦ 1) y₁ y₂

/-- Exact $(0, 1)$ raw moment of the bivariate Kantorovich $\alpha$-Schurer operator. -/
theorem bivariateSchurerKantorovichOp_e01 {m₁ m₂ q₁ q₂ : ℕ} (hN₁ : 2 ≤ m₁ + q₁)
    (hN₂ : 2 ≤ m₂ + q₂) {rho : ℝ} (hrho : 0 < rho) (lam₁ lam₂ y₁ y₂ : ℝ) :
    bivariateSchurerKantorovichOp m₁ m₂ q₁ q₂ lam₁ lam₂ rho (fun p ↦ p.2) y₁ y₂ =
      (((m₂ : ℝ) + q₂) / ((m₂ : ℝ) + 1)) * y₂ + 1 / ((rho + 1) * ((m₂ : ℝ) + 1)) := by
  simpa only [one_mul, schurerKantorovichOp_e0 hN₁, schurerKantorovichOp_e1 hN₂ hrho] using
    bivariateSchurerKantorovichOp_mul_sep m₁ m₂ q₁ q₂ lam₁ lam₂ rho (fun _ ↦ 1) (fun s ↦ s) y₁ y₂

/-- Exact $(1, 1)$ raw moment of the bivariate Kantorovich $\alpha$-Schurer operator. -/
theorem bivariateSchurerKantorovichOp_e11 {m₁ m₂ q₁ q₂ : ℕ} (hN₁ : 2 ≤ m₁ + q₁)
    (hN₂ : 2 ≤ m₂ + q₂) {rho : ℝ} (hrho : 0 < rho) (lam₁ lam₂ y₁ y₂ : ℝ) :
    bivariateSchurerKantorovichOp m₁ m₂ q₁ q₂ lam₁ lam₂ rho (fun p ↦ p.1 * p.2) y₁ y₂ =
      ((((m₁ : ℝ) + q₁) / ((m₁ : ℝ) + 1)) * y₁ + 1 / ((rho + 1) * ((m₁ : ℝ) + 1))) *
        ((((m₂ : ℝ) + q₂) / ((m₂ : ℝ) + 1)) * y₂ + 1 / ((rho + 1) * ((m₂ : ℝ) + 1))) := by
  simpa only [schurerKantorovichOp_e1 hN₁ hrho, schurerKantorovichOp_e1 hN₂ hrho] using
    bivariateSchurerKantorovichOp_mul_sep m₁ m₂ q₁ q₂ lam₁ lam₂ rho (fun t ↦ t) (fun s ↦ s) y₁ y₂

/-- Exact $(2, 0)$ raw moment of the bivariate Kantorovich $\alpha$-Schurer operator. -/
theorem bivariateSchurerKantorovichOp_e20 {m₁ m₂ q₁ q₂ : ℕ} (hN₁ : 2 ≤ m₁ + q₁)
    (hN₂ : 2 ≤ m₂ + q₂) {rho : ℝ} (hrho : 0 < rho) (lam₁ lam₂ y₁ y₂ : ℝ) :
    bivariateSchurerKantorovichOp m₁ m₂ q₁ q₂ lam₁ lam₂ rho (fun p ↦ p.1 ^ 2) y₁ y₂ =
      (((m₁ : ℝ) + q₁) ^ 2 - ((m₁ : ℝ) + q₁) - 2 * (1 - lam₁)) / ((m₁ : ℝ) + 1) ^ 2 * y₁ ^ 2 +
        ((((m₁ : ℝ) + q₁) + 2 * (1 - lam₁)) / ((m₁ : ℝ) + 1) ^ 2 +
          2 * ((m₁ : ℝ) + q₁) / ((rho + 1) * ((m₁ : ℝ) + 1) ^ 2)) * y₁ +
        1 / ((2 * rho + 1) * ((m₁ : ℝ) + 1) ^ 2) := by
  rw [← schurerKantorovichOp_e2 hN₁ hrho lam₁ y₁]
  simpa only [mul_one, schurerKantorovichOp_e0 hN₂] using
    bivariateSchurerKantorovichOp_mul_sep m₁ m₂ q₁ q₂ lam₁ lam₂ rho (· ^ 2) (fun _ ↦ 1) y₁ y₂

/-- Exact $(0, 2)$ raw moment of the bivariate Kantorovich $\alpha$-Schurer operator. -/
theorem bivariateSchurerKantorovichOp_e02 {m₁ m₂ q₁ q₂ : ℕ} (hN₁ : 2 ≤ m₁ + q₁)
    (hN₂ : 2 ≤ m₂ + q₂) {rho : ℝ} (hrho : 0 < rho) (lam₁ lam₂ y₁ y₂ : ℝ) :
    bivariateSchurerKantorovichOp m₁ m₂ q₁ q₂ lam₁ lam₂ rho (fun p ↦ p.2 ^ 2) y₁ y₂ =
      (((m₂ : ℝ) + q₂) ^ 2 - ((m₂ : ℝ) + q₂) - 2 * (1 - lam₂)) / ((m₂ : ℝ) + 1) ^ 2 * y₂ ^ 2 +
        ((((m₂ : ℝ) + q₂) + 2 * (1 - lam₂)) / ((m₂ : ℝ) + 1) ^ 2 +
          2 * ((m₂ : ℝ) + q₂) / ((rho + 1) * ((m₂ : ℝ) + 1) ^ 2)) * y₂ +
        1 / ((2 * rho + 1) * ((m₂ : ℝ) + 1) ^ 2) := by
  rw [← schurerKantorovichOp_e2 hN₂ hrho lam₂ y₂]
  simpa only [one_mul, schurerKantorovichOp_e0 hN₁] using
    bivariateSchurerKantorovichOp_mul_sep m₁ m₂ q₁ q₂ lam₁ lam₂ rho (fun _ ↦ 1) (· ^ 2) y₁ y₂

/-! ### Bivariate Central Moments -/

/-- Zeroth bivariate central moment of the Kantorovich $\alpha$-Schurer operator. -/
theorem bivariateSchurerKantorovichOp_eta00 {m₁ m₂ q₁ q₂ : ℕ}
    (hN₁ : 2 ≤ m₁ + q₁) (hN₂ : 2 ≤ m₂ + q₂) (lam₁ lam₂ rho y₁ y₂ : ℝ) :
    bivariateSchurerKantorovichOp m₁ m₂ q₁ q₂ lam₁ lam₂ rho
      (fun p ↦ (p.1 - y₁) ^ 0 * (p.2 - y₂) ^ 0) y₁ y₂ = 1 := by
  simp [bivariateSchurerKantorovichOp_e00 hN₁ hN₂]

/-- Exact $(1, 0)$ central moment of the bivariate Kantorovich $\alpha$-Schurer operator. -/
theorem bivariateSchurerKantorovichOp_eta10 {m₁ m₂ q₁ q₂ : ℕ} (hN₁ : 2 ≤ m₁ + q₁)
    (hN₂ : 2 ≤ m₂ + q₂) {rho : ℝ} (hrho : 0 < rho) (lam₁ lam₂ y₁ y₂ : ℝ) :
    bivariateSchurerKantorovichOp m₁ m₂ q₁ q₂ lam₁ lam₂ rho (fun p ↦ p.1 - y₁) y₁ y₂ =
      ((q₁ : ℝ) - 1) / ((m₁ : ℝ) + 1) * y₁ + 1 / ((rho + 1) * ((m₁ : ℝ) + 1)) := by
  simpa only [mul_one, schurerKantorovichOp_centralMoment_one hN₁ hrho,
    schurerKantorovichOp_e0 hN₂] using bivariateSchurerKantorovichOp_mul_sep m₁ m₂ q₁ q₂ lam₁ lam₂
    rho (· - y₁) (fun _ ↦ 1) y₁ y₂

/-- Exact $(0, 1)$ central moment of the bivariate Kantorovich $\alpha$-Schurer operator. -/
theorem bivariateSchurerKantorovichOp_eta01 {m₁ m₂ q₁ q₂ : ℕ} (hN₁ : 2 ≤ m₁ + q₁)
    (hN₂ : 2 ≤ m₂ + q₂) {rho : ℝ} (hrho : 0 < rho) (lam₁ lam₂ y₁ y₂ : ℝ) :
    bivariateSchurerKantorovichOp m₁ m₂ q₁ q₂ lam₁ lam₂ rho (fun p ↦ p.2 - y₂) y₁ y₂ =
      ((q₂ : ℝ) - 1) / ((m₂ : ℝ) + 1) * y₂ + 1 / ((rho + 1) * ((m₂ : ℝ) + 1)) := by
  simpa only [one_mul, schurerKantorovichOp_e0 hN₁,
    schurerKantorovichOp_centralMoment_one hN₂ hrho] using bivariateSchurerKantorovichOp_mul_sep
    m₁ m₂ q₁ q₂ lam₁ lam₂ rho (fun _ ↦ 1) (· - y₂) y₁ y₂

/-- Exact $(1, 1)$ central moment of the bivariate Kantorovich $\alpha$-Schurer operator. -/
theorem bivariateSchurerKantorovichOp_eta11 {m₁ m₂ q₁ q₂ : ℕ} (hN₁ : 2 ≤ m₁ + q₁)
    (hN₂ : 2 ≤ m₂ + q₂) {rho : ℝ} (hrho : 0 < rho) (lam₁ lam₂ y₁ y₂ : ℝ) :
    bivariateSchurerKantorovichOp m₁ m₂ q₁ q₂ lam₁ lam₂ rho
        (fun p ↦ (p.1 - y₁) * (p.2 - y₂)) y₁ y₂ =
      (((q₁ : ℝ) - 1) / ((m₁ : ℝ) + 1) * y₁ + 1 / ((rho + 1) * ((m₁ : ℝ) + 1))) *
        (((q₂ : ℝ) - 1) / ((m₂ : ℝ) + 1) * y₂ + 1 / ((rho + 1) * ((m₂ : ℝ) + 1))) := by
  simpa only [schurerKantorovichOp_centralMoment_one hN₁ hrho,
      schurerKantorovichOp_centralMoment_one hN₂ hrho] using
    bivariateSchurerKantorovichOp_mul_sep m₁ m₂ q₁ q₂ lam₁ lam₂ rho (· - y₁) (· - y₂) y₁ y₂

/-- Reduction of the bivariate $(2, 0)$ central moment to the univariate second central moment. -/
theorem bivariateSchurerKantorovichOp_eta20_eq_univariate {m₁ m₂ q₁ q₂ : ℕ}
    (hN₂ : 2 ≤ m₂ + q₂) (lam₁ lam₂ rho y₁ y₂ : ℝ) :
    bivariateSchurerKantorovichOp m₁ m₂ q₁ q₂ lam₁ lam₂ rho (fun p ↦ (p.1 - y₁) ^ 2) y₁ y₂ =
      schurerKantorovichOp m₁ q₁ lam₁ rho (fun t ↦ (t - y₁) ^ 2) y₁ := by
  simpa only [mul_one, schurerKantorovichOp_e0 hN₂] using
    bivariateSchurerKantorovichOp_mul_sep m₁ m₂ q₁ q₂ lam₁ lam₂ rho
      (fun t ↦ (t - y₁) ^ 2) (fun _ ↦ 1) y₁ y₂

/-- Reduction of the bivariate $(0, 2)$ central moment to the univariate second central moment. -/
theorem bivariateSchurerKantorovichOp_eta02_eq_univariate {m₁ m₂ q₁ q₂ : ℕ}
    (hN₁ : 2 ≤ m₁ + q₁) (lam₁ lam₂ rho y₁ y₂ : ℝ) :
    bivariateSchurerKantorovichOp m₁ m₂ q₁ q₂ lam₁ lam₂ rho (fun p ↦ (p.2 - y₂) ^ 2) y₁ y₂ =
      schurerKantorovichOp m₂ q₂ lam₂ rho (fun s ↦ (s - y₂) ^ 2) y₂ := by
  simpa only [one_mul, schurerKantorovichOp_e0 hN₁] using
    bivariateSchurerKantorovichOp_mul_sep m₁ m₂ q₁ q₂ lam₁ lam₂ rho
      (fun _ ↦ 1) (fun s ↦ (s - y₂) ^ 2) y₁ y₂

/-- Exact $(2, 0)$ central moment of the bivariate Kantorovich $\alpha$-Schurer operator. -/
theorem bivariateSchurerKantorovichOp_eta20 {m₁ m₂ q₁ q₂ : ℕ} (hN₁ : 2 ≤ m₁ + q₁)
    (hN₂ : 2 ≤ m₂ + q₂) {rho : ℝ} (hrho : 0 < rho) (lam₁ lam₂ y₁ y₂ : ℝ) :
    bivariateSchurerKantorovichOp m₁ m₂ q₁ q₂ lam₁ lam₂ rho (fun p ↦ (p.1 - y₁) ^ 2) y₁ y₂ =
      (((q₁ : ℝ) - 1) ^ 2 - ((m₁ : ℝ) + q₁) - 2 * (1 - lam₁)) / ((m₁ : ℝ) + 1) ^ 2 * y₁ ^ 2 +
        ((((m₁ : ℝ) + q₁) + 2 * (1 - lam₁)) / ((m₁ : ℝ) + 1) ^ 2 +
          2 * ((q₁ : ℝ) - 1) / ((rho + 1) * ((m₁ : ℝ) + 1) ^ 2)) * y₁ +
        1 / ((2 * rho + 1) * ((m₁ : ℝ) + 1) ^ 2) := by
  rw [bivariateSchurerKantorovichOp_eta20_eq_univariate hN₂,
    schurerKantorovichOp_centralMoment_two hN₁ hrho]

/-- Exact $(0, 2)$ central moment of the bivariate Kantorovich $\alpha$-Schurer operator. -/
theorem bivariateSchurerKantorovichOp_eta02 {m₁ m₂ q₁ q₂ : ℕ} (hN₁ : 2 ≤ m₁ + q₁)
    (hN₂ : 2 ≤ m₂ + q₂) {rho : ℝ} (hrho : 0 < rho) (lam₁ lam₂ y₁ y₂ : ℝ) :
    bivariateSchurerKantorovichOp m₁ m₂ q₁ q₂ lam₁ lam₂ rho (fun p ↦ (p.2 - y₂) ^ 2) y₁ y₂ =
      (((q₂ : ℝ) - 1) ^ 2 - ((m₂ : ℝ) + q₂) - 2 * (1 - lam₂)) / ((m₂ : ℝ) + 1) ^ 2 * y₂ ^ 2 +
        ((((m₂ : ℝ) + q₂) + 2 * (1 - lam₂)) / ((m₂ : ℝ) + 1) ^ 2 +
          2 * ((q₂ : ℝ) - 1) / ((rho + 1) * ((m₂ : ℝ) + 1) ^ 2)) * y₂ +
        1 / ((2 * rho + 1) * ((m₂ : ℝ) + 1) ^ 2) := by
  rw [bivariateSchurerKantorovichOp_eta02_eq_univariate hN₁,
    schurerKantorovichOp_centralMoment_two hN₂ hrho]

end Papers.arxiv_2208_12740
