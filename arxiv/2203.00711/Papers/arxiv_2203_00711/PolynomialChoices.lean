module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Radu Ioan Bot, Mikhail A. Karapetyants, "A
   fast continuous time approach with time scaling for nonsmooth convex optimization",
   arXiv:2203.00711, https://arxiv.org/abs/2203.00711. Original paper copyright (c) 2022 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2203_00711.TrajectoryConvergence

import PaperLib.Analysis.ODE.QuasiFejer
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

/-!
# Polynomial Parameter Choices, Explicit Decay Rates, and Appendix Lemma

Formalization of Section 4 (`Polynomial choices for the system parameter functions`, lines
670–815), Remark , and Appendix Lemma  (lines 941–947) of
`arXiv:2203.00711v1` (Boț–Karapetyants, "A fast continuous time approach with time scaling for
nonsmooth convex optimization", staged source dated 2022-03-01).

## Main declarations

- **Appendix Lemma **: `appendix_lemma_l`.
- **Polynomial parameter schedules**: `polyB`, `polyB_def`, `polyBeta`, `polyBeta_def`,
  `polyLam`, `polyLam_def`, `wFun_poly_eq`, `existsUnique_poly_strongSolution`.
- **Verification of Conditions (I)–(VII)**: `poly_condition_V`, `poly_condition_VII_iff`,
  `poly_beta_zero_condition_I`, `poly_beta_zero_setting1_conditions`,
  `poly_beta_pos_condition_III_iff`, `poly_beta_pos_condition_VI`,
  `poly_beta_pos_condition_I`, `poly_beta_pos_condition_IV_of_lt`,
  `poly_beta_pos_not_condition_IV_of_gt`, `poly_beta_pos_condition_IV_iff_of_eq`,
  `poly_beta_pos_setting2_conditions`.
- **Summarising convergence theorems and Remark 2 rates**:
  `poly_beta_zero_setting1_fast_rates_and_remark2`, `poly_beta_zero_setting1_weak_convergence`,
  `poly_beta_pos_setting2_rates_and_weak_convergence`.

## Source correspondence

Anchored to `timescalingnonsmooth20220227.tex`
(`arXiv:2203.00711v1`):
- Section 4 (–, lines 670–801): `polyB`, `polyBeta`, `polyLam`,
  `poly_condition_V`, `poly_condition_VII_iff`, `poly_beta_zero_condition_I`,
  `poly_beta_zero_setting1_conditions`, `poly_beta_pos_condition_III_iff`,
  `poly_beta_pos_condition_VI`, `poly_beta_pos_condition_I`,
  `poly_beta_pos_condition_IV_of_lt`, `poly_beta_pos_not_condition_IV_of_gt`,
  `poly_beta_pos_condition_IV_iff_of_eq`, `poly_beta_pos_setting2_conditions`,
  `poly_beta_zero_setting1_weak_convergence`, `poly_beta_pos_setting2_rates_and_weak_convergence`.
- Remark  (lines 803–815): `poly_beta_zero_setting1_fast_rates_and_remark2`,
  `poly_beta_pos_setting2_rates_and_weak_convergence`.
- Appendix Lemma  (lines 941–947): `appendix_lemma_l`.

## Formalization Notes

In `arXiv:2203.00711v1`, Section 4:
1. Setting 1 (line 798) omits the exponent inequality $l \le n + 2$ needed for weak trajectory
   convergence when $\beta = 0$ (while fast function-value and gradient rates hold without it).
2. Case 2 of condition `\ref{IV}` (lines 771–784) asserts divergence for all $n + l < 2m$; when
   $l = 0$ (e.g., $n = 0, m = 1, l = 0$), $\dot\lambda \equiv 0$ so the integral is identically $0$
   and converges, whereas divergence holds for all $0 < l \le 1$ with $n + l < 2m$ and
   $0 \le m \le n + 1$.
-/

@[expose] public section

open Filter MeasureTheory Set Topology
open scoped ENNReal NNReal InnerProductSpace Asymptotics

namespace Papers.arxiv_2203_00711

/-! ### 1. Appendix Lemma  -/

section AppendixLemmaL

/-- **Appendix Lemma (, lines 941–947):** if $f : \mathbb{R} \to \mathbb{R}$ is locally
absolutely continuous and bounded below on $[t_0, \infty)$ and $f'(t) \le g(t)$ almost everywhere
on $[t_0, \infty)$ for some $g \in L^1((t_0, \infty))$, then
$\lim_{t \to \infty} f(t) \in \mathbb{R}$ exists. -/
theorem appendix_lemma_l {f g : ℝ → ℝ} {t₀ : ℝ}
    (hf : ∀ a b, t₀ ≤ a → a ≤ b → AbsolutelyContinuousOnInterval f a b)
    (hf_bdd : BddBelow (f '' Set.Ici t₀))
    (hg : IntegrableOn g (Set.Ioi t₀))
    (hderiv : ∀ᵐ t ∂volume.restrict (Set.Ici t₀), deriv f t ≤ g t) :
    ∃ L : ℝ, Tendsto f atTop (𝓝 L) := by
  rw [← integrableOn_Ici_iff_integrableOn_Ioi] at hg
  exact ODE.exists_tendsto_of_ae_deriv_le_integrableOn hf hf_bdd hg hderiv

end AppendixLemmaL

/-! ### 2. Polynomial Parameter Functions and Basic Calculus -/

section PolynomialDefs

/-- Polynomial time-scaling function $b(t) = b t^n$. -/
noncomputable def polyB (b n t : ℝ) : ℝ := b * t ^ n

/-- Definitional unfolding of `polyB`. -/
theorem polyB_def (b n t : ℝ) : polyB b n t = b * t ^ n := rfl

/-- Polynomial Hessian-damping function $\beta(t) = \beta t^m$. -/
noncomputable def polyBeta (β m t : ℝ) : ℝ := β * t ^ m

/-- Definitional unfolding of `polyBeta`. -/
theorem polyBeta_def (β m t : ℝ) : polyBeta β m t = β * t ^ m := rfl

/-- Polynomial Moreau-parameter function $\lambda(t) = \lambda t^l$. -/
noncomputable def polyLam (lam l t : ℝ) : ℝ := lam * t ^ l

/-- Definitional unfolding of `polyLam`. -/
theorem polyLam_def (lam l t : ℝ) : polyLam lam l t = lam * t ^ l := rfl

private lemma hasDerivAt_const_mul_rpow {c p t : ℝ} (ht : 0 < t) :
    HasDerivAt (fun s : ℝ ↦ c * s ^ p) (c * p * t ^ (p - 1)) t := by
  simpa only [mul_assoc] using (Real.hasDerivAt_rpow_const (p := p) (Or.inl ht.ne')).const_mul c

private lemma differentiableOn_const_mul_rpow {c p t₀ : ℝ} (ht₀ : 0 < t₀) :
    DifferentiableOn ℝ (fun s : ℝ ↦ c * s ^ p) (Set.Ici t₀) := fun _ ht ↦
  (hasDerivAt_const_mul_rpow (ht₀.trans_le ht)).differentiableAt.differentiableWithinAt

private lemma derivWithin_const_mul_rpow {c p t₀ t : ℝ} (ht₀ : 0 < t₀) (ht : t ∈ Set.Ici t₀) :
    derivWithin (fun s : ℝ ↦ c * s ^ p) (Set.Ici t₀) t = c * p * t ^ (p - 1) :=
  (hasDerivAt_const_mul_rpow (ht₀.trans_le ht)).hasDerivWithinAt.derivWithin
    (uniqueDiffOn_Ici t₀ t ht)

private lemma continuousOn_const_mul_rpow {c p t₀ : ℝ} (ht₀ : 0 < t₀) :
    ContinuousOn (fun s : ℝ ↦ c * s ^ p) (Set.Ici t₀) :=
  (differentiableOn_const_mul_rpow (c := c) (p := p) ht₀).continuousOn

private lemma monotoneOn_const_mul_rpow_iff {c p t₀ : ℝ} (ht₀ : 0 < t₀) (hc : 0 < c) :
    MonotoneOn (fun s : ℝ ↦ c * s ^ p) (Set.Ici t₀) ↔ 0 ≤ p := by
  constructor
  · intro hmono
    by_contra hp
    push Not at hp
    have hlt : (t₀ + 1) ^ p < t₀ ^ p :=
      Real.rpow_lt_rpow_of_neg ht₀ (by linarith) hp
    have hle := hmono (le_rfl : t₀ ∈ Set.Ici t₀) (by change t₀ ≤ t₀ + 1; linarith)
      (by linarith : t₀ ≤ t₀ + 1)
    nlinarith
  · intro hp s hs t ht hst
    exact mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow (ht₀.trans_le hs).le hst hp) hc.le

/-- Positivity of `polyB b n t` for $b > 0$ and $t \in [t_0, \infty)$ ($t_0 > 0$). -/
theorem polyB_pos {b n t₀ t : ℝ} (ht₀ : 0 < t₀) (hb : 0 < b) (ht : t ∈ Set.Ici t₀) :
    0 < polyB b n t :=
  mul_pos hb (Real.rpow_pos_of_pos (ht₀.trans_le ht) n)

/-- Differentiability of `polyB b n` on $[t_0, \infty)$ ($t_0 > 0$). -/
theorem polyB_differentiableOn {b n t₀ : ℝ} (ht₀ : 0 < t₀) :
    DifferentiableOn ℝ (polyB b n) (Set.Ici t₀) :=
  differentiableOn_const_mul_rpow ht₀

/-- Derivative formula for `polyB b n` on $[t_0, \infty)$ ($t_0 > 0$). -/
theorem polyB_derivWithin {b n t₀ t : ℝ} (ht₀ : 0 < t₀) (ht : t ∈ Set.Ici t₀) :
    derivWithin (polyB b n) (Set.Ici t₀) t = b * n * t ^ (n - 1) :=
  derivWithin_const_mul_rpow ht₀ ht

/-- Nonnegativity of `polyBeta β m t` for $\beta \ge 0$ and $t \in [t_0, \infty)$ ($t_0 > 0$). -/
theorem polyBeta_nonneg {β m t₀ t : ℝ} (ht₀ : 0 < t₀) (hβ : 0 ≤ β) (ht : t ∈ Set.Ici t₀) :
    0 ≤ polyBeta β m t :=
  mul_nonneg hβ (Real.rpow_nonneg (ht₀.trans_le ht).le m)

/-- Differentiability of `polyBeta β m` on $[t_0, \infty)$ ($t_0 > 0$). -/
theorem polyBeta_differentiableOn {β m t₀ : ℝ} (ht₀ : 0 < t₀) :
    DifferentiableOn ℝ (polyBeta β m) (Set.Ici t₀) :=
  differentiableOn_const_mul_rpow ht₀

/-- Derivative formula for `polyBeta β m` on $[t_0, \infty)$ ($t_0 > 0$). -/
theorem polyBeta_derivWithin {β m t₀ t : ℝ} (ht₀ : 0 < t₀) (ht : t ∈ Set.Ici t₀) :
    derivWithin (polyBeta β m) (Set.Ici t₀) t = β * m * t ^ (m - 1) :=
  derivWithin_const_mul_rpow ht₀ ht

/-- Monotonicity equivalence for `polyBeta β m` when $\beta > 0$ and $t_0 > 0$. -/
theorem polyBeta_monotoneOn_iff {β m t₀ : ℝ} (ht₀ : 0 < t₀) (hβ : 0 < β) :
    MonotoneOn (polyBeta β m) (Set.Ici t₀) ↔ 0 ≤ m :=
  monotoneOn_const_mul_rpow_iff ht₀ hβ

/-- Positivity of `polyLam lam l t` for $\lambda > 0$ and $t \in [t_0, \infty)$ ($t_0 > 0$). -/
theorem polyLam_pos {lam l t₀ t : ℝ} (ht₀ : 0 < t₀) (hlam : 0 < lam) (ht : t ∈ Set.Ici t₀) :
    0 < polyLam lam l t :=
  mul_pos hlam (Real.rpow_pos_of_pos (ht₀.trans_le ht) l)

/-- Differentiability of `polyLam lam l` on $[t_0, \infty)$ ($t_0 > 0$). -/
theorem polyLam_differentiableOn {lam l t₀ : ℝ} (ht₀ : 0 < t₀) :
    DifferentiableOn ℝ (polyLam lam l) (Set.Ici t₀) :=
  differentiableOn_const_mul_rpow ht₀

/-- Derivative formula for `polyLam lam l` on $[t_0, \infty)$ ($t_0 > 0$). -/
theorem polyLam_derivWithin {lam l t₀ t : ℝ} (ht₀ : 0 < t₀) (ht : t ∈ Set.Ici t₀) :
    derivWithin (polyLam lam l) (Set.Ici t₀) t = lam * l * t ^ (l - 1) :=
  derivWithin_const_mul_rpow ht₀ ht

/-- Monotonicity equivalence for `polyLam lam l` when $\lambda > 0$ and $t_0 > 0$. -/
theorem polyLam_monotoneOn_iff {lam l t₀ : ℝ} (ht₀ : 0 < t₀) (hlam : 0 < lam) :
    MonotoneOn (polyLam lam l) (Set.Ici t₀) ↔ 0 ≤ l :=
  monotoneOn_const_mul_rpow_iff ht₀ hlam

/-- Closed-form formula for the auxiliary function $w(t)$ under polynomial parameter choices:
$w(t) = b t^n - (m + 1) \beta t^{m - 1}$ for all $t \ge t_0 > 0$. -/
theorem wFun_poly_eq {b n β m t₀ t : ℝ} (ht₀ : 0 < t₀) (ht : t ∈ Set.Ici t₀) :
    wFun (polyBeta β m) (polyB b n) t₀ t = b * t ^ n - (m + 1) * β * t ^ (m - 1) := by
  have ht_pos := ht₀.trans_le ht
  rw [wFun_def, polyB_def, polyBeta_derivWithin ht₀ ht, polyBeta_def]
  have hdiv : β * t ^ m / t = β * t ^ (m - 1) := by
    rw [sub_eq_add_neg, Real.rpow_add ht_pos, Real.rpow_neg_one, div_eq_mul_inv]
    ring
  rw [hdiv]
  ring

private lemma wFun_poly_differentiableOn {b n β m t₀ : ℝ} (ht₀ : 0 < t₀) :
    DifferentiableOn ℝ (wFun (polyBeta β m) (polyB b n) t₀) (Set.Ici t₀) := by
  refine ((differentiableOn_const_mul_rpow (c := b) (p := n) ht₀).sub
    (differentiableOn_const_mul_rpow (c := (m + 1) * β) (p := m - 1) ht₀)).congr ?_
  intro t ht
  exact wFun_poly_eq ht₀ ht

private lemma wFun_poly_as1_expr {α b n β m t₀ t : ℝ} (ht₀ : 0 < t₀) (ht : t ∈ Set.Ici t₀) :
    (α - 3) * wFun (polyBeta β m) (polyB b n) t₀ t -
        t * derivWithin (wFun (polyBeta β m) (polyB b n) t₀) (Set.Ici t₀) t =
      (α - 3 - n) * b * t ^ n + β * (m + 1) * (m + 2 - α) * t ^ (m - 1) := by
  have ht_pos := ht₀.trans_le ht
  have hw_congr := derivWithin_congr
    (fun s hs ↦ wFun_poly_eq (b := b) (n := n) (β := β) (m := m) ht₀ hs)
    (wFun_poly_eq (b := b) (n := n) (β := β) (m := m) ht₀ ht)
  have hd_sub : derivWithin (fun s : ℝ ↦ b * s ^ n - (m + 1) * β * s ^ (m - 1)) (Set.Ici t₀) t =
      b * n * t ^ (n - 1) - (m + 1) * β * (m - 1) * t ^ (m - 1 - 1) := by
    have hd1 := (hasDerivAt_const_mul_rpow (c := b) (p := n) ht_pos).hasDerivWithinAt
      (s := Set.Ici t₀)
    have hd2 := (hasDerivAt_const_mul_rpow (c := (m + 1) * β) (p := m - 1) ht_pos).hasDerivWithinAt
      (s := Set.Ici t₀)
    exact (hd1.sub hd2).derivWithin (uniqueDiffOn_Ici t₀ t ht)
  rw [hw_congr, hd_sub, wFun_poly_eq ht₀ ht]
  have htn : t * t ^ (n - 1) = t ^ n := by
    calc
      t * t ^ (n - 1) = t ^ (1 : ℝ) * t ^ (n - 1) := by rw [Real.rpow_one]
      _ = t ^ (1 + (n - 1)) := (Real.rpow_add ht_pos _ _).symm
      _ = t ^ n := by ring_nf
  have htm : t * t ^ (m - 1 - 1) = t ^ (m - 1) := by
    calc
      t * t ^ (m - 1 - 1) = t ^ (1 : ℝ) * t ^ (m - 1 - 1) := by rw [Real.rpow_one]
      _ = t ^ (1 + (m - 1 - 1)) := (Real.rpow_add ht_pos _ _).symm
      _ = t ^ (m - 1) := by ring_nf
  calc
    (α - 3) * (b * t ^ n - (m + 1) * β * t ^ (m - 1)) -
        t * (b * n * t ^ (n - 1) - (m + 1) * β * (m - 1) * t ^ (m - 1 - 1))
        = (α - 3) * (b * t ^ n - (m + 1) * β * t ^ (m - 1)) -
            (b * n * (t * t ^ (n - 1)) - (m + 1) * β * (m - 1) * (t * t ^ (m - 1 - 1))) := by
          ring
    _ = (α - 3) * (b * t ^ n - (m + 1) * β * t ^ (m - 1)) -
          (b * n * t ^ n - (m + 1) * β * (m - 1) * t ^ (m - 1)) := by
          rw [htn, htm]
    _ = (α - 3 - n) * b * t ^ n + β * (m + 1) * (m + 2 - α) * t ^ (m - 1) := by ring

/-- Global existence and uniqueness of strong global solutions for polynomial parameter schedules
$b(t) = b t^n$, $\beta(t) = \beta t^m$, $\lambda(t) = \lambda t^l$ ($t_0 > 0, \lambda > 0$). -/
theorem existsUnique_poly_strongSolution
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    {Φ : H → EReal}
    (hΦ : VariationalAnalysis.IsProperPotential Φ)
    (hconv : Convex ℝ {q : H × ℝ | Φ q.1 ≤ q.2}) (hlsc : LowerSemicontinuous Φ)
    {α b n β m lam l t₀ : ℝ} (ht₀ : 0 < t₀) (hlam : 0 < lam)
    (x₀ u₀ : H) :
    ∃ x : ℝ → H,
      IsStrongGlobalSolution Φ α (polyBeta β m) (polyB b n) (polyLam lam l) t₀ x₀ u₀ x ∧
      ∀ y : ℝ → H,
        IsStrongGlobalSolution Φ α (polyBeta β m) (polyB b n) (polyLam lam l) t₀ x₀ u₀ y →
        Set.EqOn y x (Set.Ici t₀) := by
  refine existsUnique_strongSolution_of_contDiffOn hΦ hconv hlsc α ht₀
    (polyBeta_differentiableOn ht₀) ?_ (polyB_differentiableOn ht₀).continuousOn
    (polyLam_differentiableOn ht₀) ?_ (fun t ht ↦ polyLam_pos ht₀ hlam ht) x₀ u₀
  · exact (continuousOn_const_mul_rpow (c := β * m) (p := m - 1) ht₀).congr
      fun t ht ↦ polyBeta_derivWithin ht₀ ht
  · exact (continuousOn_const_mul_rpow (c := lam * l) (p := l - 1) ht₀).congr
      fun t ht ↦ polyLam_derivWithin ht₀ ht

end PolynomialDefs

/-! ### 3. Verification of Conditions (I)–(VII) (`\ref{0_I}`–`\ref{VII}`) -/

section PolynomialConditions

/-- **Condition (V) (`\ref{V}`, line 695):** for any $b(t) = b t^n$ with $b > 0$ and $t_0 > 0$,
there exists $C > 0$ (namely $C = \max(n + 2, 1)$) such that
$\frac{d}{dt}(t^2 b(t)) \le C t b(t)$ for all $t \ge t_0$. -/
theorem poly_condition_V {b n t₀ : ℝ} (ht₀ : 0 < t₀) (hb : 0 < b) :
    ∃ C > 0, ∀ t ∈ Set.Ici t₀,
      derivWithin (fun s ↦ s ^ 2 * polyB b n s) (Set.Ici t₀) t ≤ C * t * polyB b n t := by
  refine ⟨max (n + 2) 1, lt_of_lt_of_le zero_lt_one (le_max_right _ _), fun t ht ↦ ?_⟩
  have ht_pos := ht₀.trans_le ht
  have heq : ∀ s ∈ Set.Ici t₀, s ^ 2 * polyB b n s = b * s ^ (n + 2) := fun s hs ↦ by
    have hs_pos := ht₀.trans_le hs
    rw [polyB_def, Real.rpow_add hs_pos, Real.rpow_two]
    ring
  rw [derivWithin_congr heq (heq t ht), derivWithin_const_mul_rpow ht₀ ht, polyB_def]
  have hpow : t ^ (n + 2 - 1) = t * t ^ n := by
    calc
      t ^ (n + 2 - 1) = t ^ (1 + n) := by ring_nf
      _ = t ^ (1 : ℝ) * t ^ n := Real.rpow_add ht_pos _ _
      _ = t * t ^ n := by rw [Real.rpow_one]
  rw [hpow]
  have hprod_nn : 0 ≤ t * (b * t ^ n) := mul_nonneg ht_pos.le (polyB_pos ht₀ hb ht).le
  calc
    b * (n + 2) * (t * t ^ n) = (n + 2) * (t * (b * t ^ n)) := by ring
    _ ≤ max (n + 2) 1 * (t * (b * t ^ n)) :=
      mul_le_mul_of_nonneg_right (le_max_left _ _) hprod_nn
    _ = max (n + 2) 1 * t * (b * t ^ n) := by ring

/-- **Condition (VII) (`\ref{VII}`, lines 697, 701):** for $\lambda(t) = \lambda t^l$ with
$\lambda > 0$ and $t_0 > 0$, $\sup_{t \ge t_0} \frac{\lambda(t)}{t} < \infty$ holds if and only
if $l \le 1$. -/
theorem poly_condition_VII_iff {lam l t₀ : ℝ} (ht₀ : 0 < t₀) (hlam : 0 < lam) :
    BddAbove ((fun t ↦ polyLam lam l t / t) '' Set.Ici t₀) ↔ l ≤ 1 := by
  have hquot : ∀ t ∈ Set.Ici t₀, polyLam lam l t / t = lam * t ^ (l - 1) := fun t ht ↦ by
    have ht_pos := ht₀.trans_le ht
    rw [polyLam_def, sub_eq_add_neg, Real.rpow_add ht_pos, Real.rpow_neg_one, div_eq_mul_inv]
    ring
  constructor
  · rintro ⟨M, hM⟩
    by_contra hl
    push Not at hl
    have htend : Tendsto (fun t : ℝ ↦ lam * t ^ (l - 1)) atTop atTop :=
      (tendsto_rpow_atTop (sub_pos.mpr hl)).const_mul_atTop hlam
    obtain ⟨T, hT⟩ := eventually_atTop.mp (htend.eventually_gt_atTop M)
    set t := max t₀ T
    have ht_mem : t ∈ Set.Ici t₀ := le_max_left t₀ T
    have hle : polyLam lam l t / t ≤ M := hM ⟨t, ht_mem, rfl⟩
    rw [hquot t ht_mem] at hle
    exact not_lt_of_ge hle (hT t (le_max_right t₀ T))
  · intro hl
    refine ⟨lam * t₀ ^ (l - 1), ?_⟩
    rintro _ ⟨t, ht, rfl⟩
    dsimp only
    rw [hquot t ht]
    exact mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_nonpos ht₀ ht (sub_nonpos.mpr hl)) hlam.le

/-- **Condition (I) for $\beta = 0$ (lines 697–700):** when $\alpha > 1$, $\alpha - 3 > n$,
$b > 0$, and $\beta = 0$, condition `\ref{0_I}` holds on $[t_0, \infty)$. -/
theorem poly_beta_zero_condition_I {α b n m t₀ : ℝ} (ht₀ : 0 < t₀) (hα : 1 < α)
    (hn : n < α - 3) (hb : 0 < b) :
    ∃ ε ∈ Set.Ioo 0 (α - 1), ∀ t ∈ Set.Ici t₀,
      ε * polyB b n t ≤ (α - 3) * wFun (polyBeta 0 m) (polyB b n) t₀ t -
        t * derivWithin (wFun (polyBeta 0 m) (polyB b n) t₀) (Set.Ici t₀) t := by
  set ε : ℝ := min ((α - 1) / 2) ((α - 3 - n) / 2)
  have hε_pos : 0 < ε := lt_min (by linarith) (by linarith)
  have hε_lt1 : ε < α - 1 := lt_of_le_of_lt (min_le_left _ _) (by linarith)
  have hε_lt2 : ε ≤ α - 3 - n := le_trans (min_le_right _ _) (by linarith)
  refine ⟨ε, ⟨hε_pos, hε_lt1⟩, fun t ht ↦ ?_⟩
  rw [wFun_poly_as1_expr ht₀ ht, polyB_def]
  have hpow_nn : 0 ≤ b * t ^ n := (polyB_pos ht₀ hb ht).le
  have hzero : (0 : ℝ) * (m + 1) * (m + 2 - α) * t ^ (m - 1) = 0 := by ring
  rw [hzero, add_zero]
  nlinarith

/-- **Setting 1 conditions ($\beta = 0$, line 798):** when $\alpha > 1$, $\beta = 0$,
$\alpha - 3 > n$, $0 \le l \le 1$, $b > 0$, and $\lambda > 0$, all conditions
`\ref{0_I}`–`\ref{VII}` hold on $[t_0, \infty)$ ($t_0 > 0$). -/
theorem poly_beta_zero_setting1_conditions {α b n m lam l t₀ : ℝ} (ht₀ : 0 < t₀)
    (hα : 1 < α) (hn : n < α - 3) (hl0 : 0 ≤ l) (hl1 : l ≤ 1) (hb : 0 < b) (hlam : 0 < lam) :
    (∃ ε ∈ Set.Ioo 0 (α - 1), ∀ t ∈ Set.Ici t₀,
      ε * polyB b n t ≤ (α - 3) * wFun (polyBeta 0 m) (polyB b n) t₀ t -
        t * derivWithin (wFun (polyBeta 0 m) (polyB b n) t₀) (Set.Ici t₀) t) ∧
    MonotoneOn (polyBeta 0 m) (Set.Ici t₀) ∧
    MonotoneOn (polyLam lam l) (Set.Ici t₀) ∧
    (∀ t ∈ Set.Ici t₀, 0 < wFun (polyBeta 0 m) (polyB b n) t₀ t) ∧
    IntegrableOn (fun t ↦ max ((derivWithin (polyLam lam l) (Set.Ici t₀) t) ^ 2 * t ^ 3 *
        (polyBeta 0 m t) ^ 2 / (polyLam lam l t) ^ 4 -
        derivWithin (polyLam lam l) (Set.Ici t₀) t * t ^ 2 * polyB b n t /
        (2 * (polyLam lam l t) ^ 2)) 0) (Set.Ioi t₀) ∧
    (∃ C > 0, ∀ t ∈ Set.Ici t₀,
      derivWithin (fun s ↦ s ^ 2 * polyB b n s) (Set.Ici t₀) t ≤ C * t * polyB b n t) ∧
    BddAbove ((fun t ↦ polyBeta 0 m t / (t * wFun (polyBeta 0 m) (polyB b n) t₀ t)) ''
      Set.Ici t₀) ∧
    BddAbove ((fun t ↦ polyLam lam l t / t) '' Set.Ici t₀) := by
  have hw_eq : ∀ t ∈ Set.Ici t₀, wFun (polyBeta 0 m) (polyB b n) t₀ t = polyB b n t :=
    fun t ht ↦ wFun_eq_of_beta_eq_zero ht fun _ _ ↦ by simp [polyBeta_def]
  have hIV : IntegrableOn (fun t ↦ max ((derivWithin (polyLam lam l) (Set.Ici t₀) t) ^ 2 *
      t ^ 3 * (polyBeta 0 m t) ^ 2 / (polyLam lam l t) ^ 4 -
      derivWithin (polyLam lam l) (Set.Ici t₀) t * t ^ 2 * polyB b n t /
      (2 * (polyLam lam l t) ^ 2)) 0) (Set.Ioi t₀) := by
    refine integrableOn_zero.congr_fun (fun t ht ↦ ?_) measurableSet_Ioi
    have hlam'_nn := (polyLam_monotoneOn_iff ht₀ hlam).mpr hl0 |>.derivWithin_nonneg (x := t)
    have ht_nn := (ht₀.trans ht).le
    have hb_nn := (polyB_pos (n := n) ht₀ hb ht.le).le
    have hlam_nn := (polyLam_pos (l := l) ht₀ hlam ht.le).le
    exact (max_eq_right (by
      simp only [polyBeta_def, zero_mul, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
        mul_zero, zero_div, zero_sub]
      exact neg_nonpos.mpr (by positivity))).symm
  refine ⟨poly_beta_zero_condition_I ht₀ hα hn hb,
    fun _ _ _ _ _ ↦ by simp [polyBeta_def],
    (polyLam_monotoneOn_iff ht₀ hlam).mpr hl0,
    fun t ht ↦ by rw [hw_eq t ht]; exact polyB_pos ht₀ hb ht,
    hIV, poly_condition_V ht₀ hb,
    ⟨0, by rintro _ ⟨t, _, rfl⟩; simp [polyBeta_def]⟩,
    (poly_condition_VII_iff ht₀ hlam).mpr hl1⟩

/-- **Condition (III) for $\beta > 0$ (lines 701–713):** for $t_0 > 0, b > 0, \beta > 0$, and
$m \ge 0$, positivity $w(t) > 0$ for all $t \ge t_0$ holds if and only if $m \le n + 1$ and
$b > (m + 1) \beta t_0^{m - 1 - n}$. -/
theorem poly_beta_pos_condition_III_iff {b n β m t₀ : ℝ} (ht₀ : 0 < t₀) (hb : 0 < b)
    (hβ : 0 < β) (hm : 0 ≤ m) :
    (∀ t ∈ Set.Ici t₀, 0 < wFun (polyBeta β m) (polyB b n) t₀ t) ↔
      m ≤ n + 1 ∧ (m + 1) * β * t₀ ^ (m - 1 - n) < b := by
  have hm1_pos : 0 < m + 1 := by linarith
  have hfactor : ∀ t ∈ Set.Ici t₀,
      wFun (polyBeta β m) (polyB b n) t₀ t =
        t ^ (m - 1) * (b * t ^ (n - m + 1) - (m + 1) * β) := fun t ht ↦ by
    have ht_pos := ht₀.trans_le ht
    rw [wFun_poly_eq ht₀ ht]
    have hpow : t ^ (m - 1) * t ^ (n - m + 1) = t ^ n := by
      calc
        t ^ (m - 1) * t ^ (n - m + 1) = t ^ ((m - 1) + (n - m + 1)) :=
          (Real.rpow_add ht_pos _ _).symm
        _ = t ^ n := by ring_nf
    calc
      b * t ^ n - (m + 1) * β * t ^ (m - 1)
          = b * (t ^ (m - 1) * t ^ (n - m + 1)) - (m + 1) * β * t ^ (m - 1) := by rw [hpow]
      _ = t ^ (m - 1) * (b * t ^ (n - m + 1) - (m + 1) * β) := by ring
  constructor
  · intro hw
    have hw₀ := hw t₀ le_rfl
    rw [wFun_poly_eq ht₀ le_rfl] at hw₀
    have hb_gt : (m + 1) * β * t₀ ^ (m - 1 - n) < b := by
      have hpow0 : t₀ ^ n * t₀ ^ (m - 1 - n) = t₀ ^ (m - 1) := by
        calc
          t₀ ^ n * t₀ ^ (m - 1 - n) = t₀ ^ (n + (m - 1 - n)) := (Real.rpow_add ht₀ _ _).symm
          _ = t₀ ^ (m - 1) := by ring_nf
      have hmul := mul_lt_mul_of_pos_right (sub_pos.mp hw₀)
        (Real.rpow_pos_of_pos ht₀ (m - 1 - n))
      rw [mul_assoc b, hpow0] at hmul
      have hmul' : ((m + 1) * β * t₀ ^ (m - 1 - n)) * t₀ ^ (m - 1) < b * t₀ ^ (m - 1) := by
        linarith [show (m + 1) * β * t₀ ^ (m - 1) * t₀ ^ (m - 1 - n) =
          ((m + 1) * β * t₀ ^ (m - 1 - n)) * t₀ ^ (m - 1) by ring]
      exact lt_of_mul_lt_mul_right hmul' (Real.rpow_nonneg ht₀.le (m - 1))
    refine ⟨?_, hb_gt⟩
    by_contra hm_gt
    push Not at hm_gt
    have hexp_neg : n - m + 1 < 0 := by linarith
    have htend : Tendsto (fun t : ℝ ↦ b * t ^ (n - m + 1)) atTop (𝓝 0) := by
      simpa only [mul_zero] using (tendsto_rpow_neg_atTop (neg_pos.mpr hexp_neg) |>.congr fun t ↦ by
        ring_nf).const_mul b
    obtain ⟨T, hT⟩ := eventually_atTop.mp (htend.eventually (Iio_mem_nhds (mul_pos hm1_pos hβ)))
    set t := max t₀ T
    have ht_mem : t ∈ Set.Ici t₀ := le_max_left t₀ T
    have hwt := hw t ht_mem
    rw [hfactor t ht_mem] at hwt
    have hdiff_pos : 0 < b * t ^ (n - m + 1) - (m + 1) * β :=
      pos_of_mul_pos_right hwt (Real.rpow_nonneg (ht₀.trans_le ht_mem).le (m - 1))
    linarith [hT t (le_max_right t₀ T)]
  · rintro ⟨hm_le, hb_gt⟩ t ht
    have ht_pos := ht₀.trans_le ht
    rw [hfactor t ht]
    have hpow0 : t₀ ^ (m - 1 - n) * t₀ ^ (n - m + 1) = 1 := by
      calc
        t₀ ^ (m - 1 - n) * t₀ ^ (n - m + 1) = t₀ ^ ((m - 1 - n) + (n - m + 1)) :=
          (Real.rpow_add ht₀ _ _).symm
        _ = t₀ ^ (0 : ℝ) := by ring_nf
        _ = 1 := Real.rpow_zero t₀
    have hbase : (m + 1) * β < b * t₀ ^ (n - m + 1) := by
      have hmul := mul_lt_mul_of_pos_right hb_gt (Real.rpow_pos_of_pos ht₀ (n - m + 1))
      rw [mul_assoc ((m + 1) * β), hpow0, mul_one] at hmul
      exact hmul
    have hmono : t₀ ^ (n - m + 1) ≤ t ^ (n - m + 1) :=
      Real.rpow_le_rpow ht₀.le ht (by linarith)
    have hdiff_pos : 0 < b * t ^ (n - m + 1) - (m + 1) * β := by nlinarith
    exact mul_pos (Real.rpow_pos_of_pos ht_pos (m - 1)) hdiff_pos

/-- **Condition (VI) for $\beta > 0$ (lines 715–719):** under $0 \le m \le n + 1$ and
$b > (m + 1) \beta t_0^{m - 1 - n}$, $\sup_{t \ge t_0} \frac{\beta(t)}{t w(t)} < \infty$. -/
theorem poly_beta_pos_condition_VI {b n β m t₀ : ℝ} (ht₀ : 0 < t₀) (hb : 0 < b)
    (hβ : 0 < β) (hm0 : 0 ≤ m) (hm1 : m ≤ n + 1) (hb_gt : (m + 1) * β * t₀ ^ (m - 1 - n) < b) :
    BddAbove ((fun t ↦ polyBeta β m t / (t * wFun (polyBeta β m) (polyB b n) t₀ t)) ''
      Set.Ici t₀) := by
  have hm1_pos : 0 < m + 1 := by linarith
  have hpow0 : t₀ ^ (m - 1 - n) * t₀ ^ (n - m + 1) = 1 := by
    calc
      t₀ ^ (m - 1 - n) * t₀ ^ (n - m + 1) = t₀ ^ ((m - 1 - n) + (n - m + 1)) :=
        (Real.rpow_add ht₀ _ _).symm
      _ = t₀ ^ (0 : ℝ) := by ring_nf
      _ = 1 := Real.rpow_zero t₀
  set δ : ℝ := b * t₀ ^ (n - m + 1) - (m + 1) * β
  have hδ_pos : 0 < δ := by
    have hmul := mul_lt_mul_of_pos_right hb_gt (Real.rpow_pos_of_pos ht₀ (n - m + 1))
    rw [mul_assoc ((m + 1) * β), hpow0, mul_one] at hmul
    dsimp only [δ]; linarith
  refine ⟨β / δ, ?_⟩
  rintro _ ⟨t, ht, rfl⟩
  dsimp only
  have ht_pos := ht₀.trans_le ht
  rw [polyBeta_def, wFun_poly_eq ht₀ ht]
  have htm : t * t ^ (m - 1) = t ^ m := by
    calc
      t * t ^ (m - 1) = t ^ (1 : ℝ) * t ^ (m - 1) := by rw [Real.rpow_one]
      _ = t ^ (1 + (m - 1)) := (Real.rpow_add ht_pos _ _).symm
      _ = t ^ m := by ring_nf
  have htn : t ^ m * t ^ (n - m + 1) = t * t ^ n := by
    calc
      t ^ m * t ^ (n - m + 1) = t ^ (m + (n - m + 1)) := (Real.rpow_add ht_pos _ _).symm
      _ = t ^ (1 + n) := by ring_nf
      _ = t ^ (1 : ℝ) * t ^ n := Real.rpow_add ht_pos _ _
      _ = t * t ^ n := by rw [Real.rpow_one]
  have hden_eq : t * (b * t ^ n - (m + 1) * β * t ^ (m - 1)) =
      t ^ m * (b * t ^ (n - m + 1) - (m + 1) * β) := by
    calc
      t * (b * t ^ n - (m + 1) * β * t ^ (m - 1))
          = b * (t * t ^ n) - (m + 1) * β * (t * t ^ (m - 1)) := by ring
      _ = b * (t ^ m * t ^ (n - m + 1)) - (m + 1) * β * t ^ m := by rw [htn, htm]
      _ = t ^ m * (b * t ^ (n - m + 1) - (m + 1) * β) := by ring
  rw [hden_eq, mul_comm β (t ^ m),
    mul_div_mul_left _ _ (Real.rpow_pos_of_pos ht_pos m).ne']
  have hden_ge : δ ≤ b * t ^ (n - m + 1) - (m + 1) * β := by
    have hmono := Real.rpow_le_rpow ht₀.le ht (by linarith : 0 ≤ n - m + 1)
    dsimp only [δ]; nlinarith
  exact div_le_div_of_nonneg_left hβ.le hδ_pos hden_ge

private lemma poly_beta_pos_b_pos {α b n β m t₀ : ℝ} (ht₀ : 0 < t₀) (hn : n < α - 3)
    (hβ : 0 < β) (hm0 : 0 ≤ m) (hm1 : m ≤ n + 1)
    (hb_gt : (m + 1) * (α - m - 2) * β / ((α - 3 - n) * t₀ ^ (n - m + 1)) < b) :
    0 < b := by
  have hm1_pos : 0 < m + 1 := by linarith
  have hden1_pos : 0 < α - 3 - n := by linarith
  have hnum_pos : 0 < α - m - 2 := by linarith
  have hpow0_pos : 0 < t₀ ^ (n - m + 1) := Real.rpow_pos_of_pos ht₀ (n - m + 1)
  exact lt_trans (by positivity) hb_gt

/-- **Condition (I) and automatic Condition (III) for $\beta > 0$ (lines 721–743):** when
$\alpha > 1$, $\alpha - 3 > n$, $0 \le m \le n + 1$, $\beta > 0$, and
$b > \frac{(m + 1)(\alpha - m - 2)\beta}{(\alpha - 3 - n) t_0^{n - m + 1}}$, both `\ref{0_I}` and
`\ref{III}` hold on $[t_0, \infty)$. -/
theorem poly_beta_pos_condition_I {α b n β m t₀ : ℝ} (ht₀ : 0 < t₀) (hα : 1 < α)
    (hn : n < α - 3) (hβ : 0 < β) (hm0 : 0 ≤ m) (hm1 : m ≤ n + 1)
    (hb_gt : (m + 1) * (α - m - 2) * β / ((α - 3 - n) * t₀ ^ (n - m + 1)) < b) :
    (∃ ε ∈ Set.Ioo 0 (α - 1), ∀ t ∈ Set.Ici t₀,
      ε * polyB b n t ≤ (α - 3) * wFun (polyBeta β m) (polyB b n) t₀ t -
        t * derivWithin (wFun (polyBeta β m) (polyB b n) t₀) (Set.Ici t₀) t) ∧
    (∀ t ∈ Set.Ici t₀, 0 < wFun (polyBeta β m) (polyB b n) t₀ t) := by
  have hm1_pos : 0 < m + 1 := by linarith
  have hden1_pos : 0 < α - 3 - n := by linarith
  have hnum_pos : 0 < α - m - 2 := by linarith
  have hpow0_pos : 0 < t₀ ^ (n - m + 1) := Real.rpow_pos_of_pos ht₀ (n - m + 1)
  have hb_pos : 0 < b := poly_beta_pos_b_pos ht₀ hn hβ hm0 hm1 hb_gt
  have hratio_ge : 1 ≤ (α - m - 2) / (α - 3 - n) := by
    rw [one_le_div hden1_pos]; linarith
  have hb_III : (m + 1) * β * t₀ ^ (m - 1 - n) < b := by
    have hpow_inv : t₀ ^ (m - 1 - n) = (t₀ ^ (n - m + 1))⁻¹ := by
      rw [← Real.rpow_neg ht₀.le]; ring_nf
    have h1 : (m + 1) * β * t₀ ^ (m - 1 - n) ≤
        (m + 1) * (α - m - 2) * β / ((α - 3 - n) * t₀ ^ (n - m + 1)) := by
      rw [hpow_inv, div_eq_mul_inv, mul_inv]
      have hrew : (m + 1) * (α - m - 2) * β * ((α - 3 - n)⁻¹ * (t₀ ^ (n - m + 1))⁻¹) =
          ((m + 1) * β * (t₀ ^ (n - m + 1))⁻¹) * ((α - m - 2) / (α - 3 - n)) := by
        rw [div_eq_mul_inv]; ring
      rw [hrew]
      exact le_mul_of_one_le_right (by positivity) hratio_ge
    exact lt_of_le_of_lt h1 hb_gt
  have hprod_gt : (m + 1) * (α - m - 2) * β < (α - 3 - n) * (b * t₀ ^ (n - m + 1)) := by
    have hmul := (div_lt_iff₀ (mul_pos hden1_pos hpow0_pos)).mp hb_gt
    linarith [show b * ((α - 3 - n) * t₀ ^ (n - m + 1)) =
      (α - 3 - n) * (b * t₀ ^ (n - m + 1)) by ring]
  set gap : ℝ := α - 3 - n - (m + 1) * (α - m - 2) * β / (b * t₀ ^ (n - m + 1))
  have hgap_def : gap = α - 3 - n - (m + 1) * (α - m - 2) * β / (b * t₀ ^ (n - m + 1)) := rfl
  have hgap_pos : 0 < gap := by
    rw [hgap_def, sub_pos, div_lt_iff₀ (mul_pos hb_pos hpow0_pos)]
    exact hprod_gt
  set ε : ℝ := min ((α - 1) / 2) (gap / 2)
  have hε_pos : 0 < ε := lt_min (half_pos (sub_pos.mpr hα)) (half_pos hgap_pos)
  have hε_lt : ε < α - 1 := lt_of_le_of_lt (min_le_left _ _) (by linarith)
  have hε_le_gap : ε ≤ gap := le_trans (min_le_right _ _) (by linarith)
  refine ⟨⟨ε, ⟨hε_pos, hε_lt⟩, fun t ht ↦ ?_⟩,
    (poly_beta_pos_condition_III_iff ht₀ hb_pos hβ hm0).mpr ⟨hm1, hb_III⟩⟩
  have ht_pos := ht₀.trans_le ht
  rw [wFun_poly_as1_expr ht₀ ht, polyB_def]
  have hterm_nn : 0 ≤ (m + 1) * (α - m - 2) * β / (b * t₀ ^ (n - m + 1)) := by positivity
  have hε_le_gap2 : ε ≤ gap / 2 := min_le_right _ _
  rw [hgap_def] at hε_le_gap2
  have hcoeff_nn : 0 ≤ α - 3 - n - ε := by linarith
  have hbase_ge : (m + 1) * (α - m - 2) * β ≤ (α - 3 - n - ε) * (b * t₀ ^ (n - m + 1)) := by
    have h1 : (m + 1) * (α - m - 2) * β / (b * t₀ ^ (n - m + 1)) ≤ α - 3 - n - ε := by linarith
    exact (div_le_iff₀ (mul_pos hb_pos hpow0_pos)).mp h1
  have hmono : t₀ ^ (n - m + 1) ≤ t ^ (n - m + 1) :=
    Real.rpow_le_rpow ht₀.le ht (by linarith)
  have ht_ge : (m + 1) * (α - m - 2) * β ≤ (α - 3 - n - ε) * (b * t ^ (n - m + 1)) :=
    hbase_ge.trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hmono hb_pos.le) hcoeff_nn)
  have hpow_m : t ^ (m - 1) * t ^ (n - m + 1) = t ^ n := by
    calc
      t ^ (m - 1) * t ^ (n - m + 1) = t ^ ((m - 1) + (n - m + 1)) :=
        (Real.rpow_add ht_pos _ _).symm
      _ = t ^ n := by ring_nf
  have hmul := mul_le_mul_of_nonneg_right ht_ge (Real.rpow_pos_of_pos ht_pos (m - 1)).le
  calc
    ε * (b * t ^ n)
        = (α - 3 - n) * b * t ^ n - (α - 3 - n - ε) * b * (t ^ (m - 1) * t ^ (n - m + 1)) := by
      rw [hpow_m]; ring
    _ ≤ (α - 3 - n) * b * t ^ n - (m + 1) * (α - m - 2) * β * t ^ (m - 1) := by
      linarith [show (α - 3 - n - ε) * b * (t ^ (m - 1) * t ^ (n - m + 1)) =
        (α - 3 - n - ε) * (b * t ^ (n - m + 1)) * t ^ (m - 1) by ring]
    _ = (α - 3 - n) * b * t ^ n + β * (m + 1) * (m + 2 - α) * t ^ (m - 1) := by ring

private lemma poly_condition_IV_integrand_eq {b n β m lam l t₀ t : ℝ} (ht₀ : 0 < t₀)
    (hlam : 0 < lam) (ht : t ∈ Set.Ici t₀) :
    (derivWithin (polyLam lam l) (Set.Ici t₀) t) ^ 2 * t ^ 3 * (polyBeta β m t) ^ 2 /
        (polyLam lam l t) ^ 4 -
      derivWithin (polyLam lam l) (Set.Ici t₀) t * t ^ 2 * polyB b n t /
        (2 * (polyLam lam l t) ^ 2) =
      ((β * l / lam) ^ 2 - l * b / (2 * lam) * t ^ (n + l - 2 * m)) * t ^ (2 * m - 2 * l + 1) := by
  have ht_pos := ht₀.trans_le ht
  have hlam_ne := hlam.ne'
  rw [polyLam_derivWithin ht₀ ht, polyBeta_def, polyLam_def, polyB_def]
  have h1 : (lam * l * t ^ (l - 1)) ^ 2 * t ^ 3 * (β * t ^ m) ^ 2 / (lam * t ^ l) ^ 4 =
      (β * l / lam) ^ 2 * t ^ (2 * m - 2 * l + 1) := by
    have hp1 : (t ^ (l - 1)) ^ 2 * t ^ 3 * (t ^ m) ^ 2 = t ^ (2 * m + 2 * l + 1) := by
      rw [← Real.rpow_natCast (t ^ (l - 1)) 2, ← Real.rpow_mul ht_pos.le,
        ← Real.rpow_natCast (t ^ m) 2, ← Real.rpow_mul ht_pos.le,
        ← Real.rpow_natCast t 3, ← Real.rpow_add ht_pos, ← Real.rpow_add ht_pos]
      congr 1; push_cast; ring
    have hp2 : (t ^ l) ^ 4 = t ^ (4 * l) := by
      rw [← Real.rpow_natCast (t ^ l) 4, ← Real.rpow_mul ht_pos.le]
      congr 1; push_cast; ring
    have hp3 : t ^ (2 * m + 2 * l + 1) / t ^ (4 * l) = t ^ (2 * m - 2 * l + 1) := by
      rw [← Real.rpow_sub ht_pos]
      congr 1; ring
    calc
      (lam * l * t ^ (l - 1)) ^ 2 * t ^ 3 * (β * t ^ m) ^ 2 / (lam * t ^ l) ^ 4
          = ((lam * l * β) ^ 2 / lam ^ 4) *
              (((t ^ (l - 1)) ^ 2 * t ^ 3 * (t ^ m) ^ 2) / (t ^ l) ^ 4) := by ring
      _ = ((lam * l * β) ^ 2 / lam ^ 4) * t ^ (2 * m - 2 * l + 1) := by rw [hp1, hp2, hp3]
      _ = (β * l / lam) ^ 2 * t ^ (2 * m - 2 * l + 1) := by
          congr 1; field_simp [hlam_ne]
  have h2 : lam * l * t ^ (l - 1) * t ^ 2 * (b * t ^ n) / (2 * (lam * t ^ l) ^ 2) =
      (l * b / (2 * lam) * t ^ (n + l - 2 * m)) * t ^ (2 * m - 2 * l + 1) := by
    have hp1 : t ^ (l - 1) * t ^ 2 * t ^ n = t ^ (n + l + 1) := by
      rw [← Real.rpow_natCast t 2, ← Real.rpow_add ht_pos, ← Real.rpow_add ht_pos]
      congr 1; push_cast; ring
    have hp2 : (t ^ l) ^ 2 = t ^ (2 * l) := by
      rw [← Real.rpow_natCast (t ^ l) 2, ← Real.rpow_mul ht_pos.le]
      congr 1; push_cast; ring
    have hp3 : t ^ (n + l + 1) / t ^ (2 * l) = t ^ (n - l + 1) := by
      rw [← Real.rpow_sub ht_pos]
      congr 1; ring
    have hp4 : t ^ (n + l - 2 * m) * t ^ (2 * m - 2 * l + 1) = t ^ (n - l + 1) := by
      rw [← Real.rpow_add ht_pos]
      congr 1; ring
    calc
      lam * l * t ^ (l - 1) * t ^ 2 * (b * t ^ n) / (2 * (lam * t ^ l) ^ 2)
          = (lam * l * b / (2 * lam ^ 2)) * ((t ^ (l - 1) * t ^ 2 * t ^ n) / (t ^ l) ^ 2) := by
        ring
      _ = (lam * l * b / (2 * lam ^ 2)) * t ^ (n - l + 1) := by rw [hp1, hp2, hp3]
      _ = (l * b / (2 * lam)) * (t ^ (n + l - 2 * m) * t ^ (2 * m - 2 * l + 1)) := by
          rw [hp4]; congr 1; field_simp [hlam_ne]
      _ = (l * b / (2 * lam) * t ^ (n + l - 2 * m)) * t ^ (2 * m - 2 * l + 1) := by ring
  rw [h1, h2]; ring

/-- **Condition (IV), Case 1 ($2m < n + l$, lines 754–769):** when $2m < n + l$, $0 \le l$,
$t_0 > 0, b > 0, \lambda > 0$, condition `\ref{IV}` holds. -/
theorem poly_beta_pos_condition_IV_of_lt {b n β m lam l t₀ : ℝ} (ht₀ : 0 < t₀)
    (hb : 0 < b) (hlam : 0 < lam) (hl0 : 0 ≤ l) (hmnl : 2 * m < n + l) :
    IntegrableOn (fun t ↦ max ((derivWithin (polyLam lam l) (Set.Ici t₀) t) ^ 2 * t ^ 3 *
        (polyBeta β m t) ^ 2 / (polyLam lam l t) ^ 4 -
        derivWithin (polyLam lam l) (Set.Ici t₀) t * t ^ 2 * polyB b n t /
        (2 * (polyLam lam l t) ^ 2)) 0) (Set.Ioi t₀) := by
  rcases eq_or_lt_of_le hl0 with rfl | hl_pos
  · refine integrableOn_zero.congr_fun (fun t ht ↦ ?_) measurableSet_Ioi
    rw [poly_condition_IV_integrand_eq ht₀ hlam ht.le]
    simp
  · set p : ℝ := n + l - 2 * m
    have hp_pos : 0 < p := sub_pos.mpr hmnl
    set A : ℝ := (β * l / lam) ^ 2
    set B : ℝ := l * b / (2 * lam)
    have hB_pos : 0 < B := by positivity
    have htend : Tendsto (fun t : ℝ ↦ B * t ^ p) atTop atTop :=
      (tendsto_rpow_atTop hp_pos).const_mul_atTop hB_pos
    obtain ⟨T, hT⟩ := eventually_atTop.mp (htend.eventually_ge_atTop A)
    set t₁ : ℝ := max t₀ T
    have ht₀_le_t₁ : t₀ ≤ t₁ := le_max_left t₀ T
    let F : ℝ → ℝ := fun t ↦ max ((derivWithin (polyLam lam l) (Set.Ici t₀) t) ^ 2 * t ^ 3 *
        (polyBeta β m t) ^ 2 / (polyLam lam l t) ^ 4 -
        derivWithin (polyLam lam l) (Set.Ici t₀) t * t ^ 2 * polyB b n t /
        (2 * (polyLam lam l t) ^ 2)) 0
    have hF_cont : ContinuousOn F (Set.Ici t₀) := by
      refine ContinuousOn.sup ?_ continuousOn_const
      refine ContinuousOn.congr ?_
        (fun t ht ↦ poly_condition_IV_integrand_eq (b := b) (n := n) (β := β) (m := m)
          (lam := lam) (l := l) ht₀ hlam ht)
      exact (continuousOn_const.sub (continuousOn_const_mul_rpow (c := B) (p := p) ht₀)).mul
        (continuousOn_const_mul_rpow (c := 1) (p := 2 * m - 2 * l + 1) ht₀ |>.congr fun _ _ ↦ by
          ring)
    have hF_Ioc : IntegrableOn F (Set.Ioc t₀ t₁) :=
      ((hF_cont.mono fun _ (hx : _ ∈ Set.Icc t₀ t₁) ↦ hx.1).integrableOn_Icc).mono_set
        Set.Ioc_subset_Icc_self
    have hF_Ioi_t₁ : IntegrableOn F (Set.Ioi t₁) := by
      refine integrableOn_zero.congr_fun (fun t ht ↦ ?_) measurableSet_Ioi
      have ht_mem : t ∈ Set.Ici t₀ := ht₀_le_t₁.trans ht.le
      dsimp only [F]
      rw [poly_condition_IV_integrand_eq ht₀ hlam ht_mem]
      have hle : A - B * t ^ p ≤ 0 := sub_nonpos.mpr (hT t ((le_max_right t₀ T).trans ht.le))
      have hpow_nn : 0 ≤ t ^ (2 * m - 2 * l + 1) :=
        Real.rpow_nonneg (ht₀.trans_le ht_mem).le _
      exact (max_eq_right (mul_nonpos_of_nonpos_of_nonneg hle hpow_nn)).symm
    have hunion : Set.Ioi t₀ = Set.Ioc t₀ t₁ ∪ Set.Ioi t₁ :=
      (Set.Ioc_union_Ioi_eq_Ioi ht₀_le_t₁).symm
    rw [hunion]
    exact hF_Ioc.union hF_Ioi_t₁

/-- **Condition (IV), Case 2 ($n + l < 2m$ with $0 < l$, lines 771–784):** when
$n + l < 2m$, $m \le n + 1$, and $0 < l$, the integrand in `\ref{IV}` is not integrable on
$(t_0, \infty)$. -/
theorem poly_beta_pos_not_condition_IV_of_gt {b n β m lam l t₀ : ℝ} (ht₀ : 0 < t₀)
    (hb : 0 < b) (hβ : 0 < β) (hlam : 0 < lam) (hm1 : m ≤ n + 1) (hl_pos : 0 < l)
    (hmnl : n + l < 2 * m) :
    ¬ IntegrableOn (fun t ↦ max ((derivWithin (polyLam lam l) (Set.Ici t₀) t) ^ 2 * t ^ 3 *
        (polyBeta β m t) ^ 2 / (polyLam lam l t) ^ 4 -
        derivWithin (polyLam lam l) (Set.Ici t₀) t * t ^ 2 * polyB b n t /
        (2 * (polyLam lam l t) ^ 2)) 0) (Set.Ioi t₀) := by
  intro hint
  set p : ℝ := n + l - 2 * m
  have hp_neg : p < 0 := sub_neg.mpr hmnl
  set A : ℝ := (β * l / lam) ^ 2
  set B : ℝ := l * b / (2 * lam)
  have hA_pos : 0 < A := by positivity
  have hB_pos : 0 < B := by positivity
  have htend : Tendsto (fun t : ℝ ↦ B * t ^ p) atTop (𝓝 0) := by
    simpa only [mul_zero] using (tendsto_rpow_neg_atTop (neg_pos.mpr hp_neg) |>.congr fun t ↦ by
      ring_nf).const_mul B
  obtain ⟨T, hT⟩ := eventually_atTop.mp (htend.eventually (Iio_mem_nhds (half_pos hA_pos)))
  set t₂ : ℝ := max t₀ T
  have ht₀_le_t₂ : t₀ ≤ t₂ := le_max_left t₀ T
  have ht₂_pos : 0 < t₂ := ht₀.trans_le ht₀_le_t₂
  have hint_t₂ : IntegrableOn (fun t ↦ max ((derivWithin (polyLam lam l) (Set.Ici t₀) t) ^ 2 *
      t ^ 3 * (polyBeta β m t) ^ 2 / (polyLam lam l t) ^ 4 -
      derivWithin (polyLam lam l) (Set.Ici t₀) t * t ^ 2 * polyB b n t /
      (2 * (polyLam lam l t) ^ 2)) 0) (Set.Ioi t₂) :=
    hint.mono_set (Set.Ioi_subset_Ioi ht₀_le_t₂)
  set q : ℝ := 2 * m - 2 * l + 1
  have hq_gt : -1 < q := by dsimp only [q]; linarith
  have hnot_rpow : ¬ IntegrableOn (fun t : ℝ ↦ (A / 2) * t ^ q) (Set.Ioi t₂) := by
    intro h
    have h1 := (integrableOn_Ioi_rpow_iff ht₂_pos).mp (h.const_mul (2 / A) |>.congr
      (Eventually.of_forall fun t ↦ by dsimp only; field_simp [hA_pos.ne']))
    linarith
  apply hnot_rpow
  refine hint_t₂.mono' (aestronglyMeasurable_const.mul
    (measurable_id.pow_const q).aestronglyMeasurable) ?_
  filter_upwards [MeasureTheory.ae_restrict_mem measurableSet_Ioi] with t ht
  have ht_mem : t ∈ Set.Ici t₀ := ht₀_le_t₂.trans ht.le
  have ht_pos := ht₀.trans_le ht_mem
  rw [Real.norm_of_nonneg (mul_nonneg (half_pos hA_pos).le (Real.rpow_nonneg ht_pos.le q)),
    poly_condition_IV_integrand_eq ht₀ hlam ht_mem]
  have hB_lt := hT t ((le_max_right t₀ T).trans ht.le)
  have hle : A / 2 ≤ A - B * t ^ p := by linarith
  exact (mul_le_mul_of_nonneg_right hle (Real.rpow_nonneg ht_pos.le q)).trans
    (le_max_left _ _)

/-- **Condition (IV), Case 3 ($2m = n + l$, lines 786–794):** when $2m = n + l$, $0 \le m$,
and $0 \le l \le 1$, condition `\ref{IV}` holds if and only if $b \ge \frac{2 l \beta^2}{\lambda}$.
-/
theorem poly_beta_pos_condition_IV_iff_of_eq {b n β m lam l t₀ : ℝ} (ht₀ : 0 < t₀)
    (hb : 0 < b) (hlam : 0 < lam) (hm0 : 0 ≤ m) (hl0 : 0 ≤ l) (hl1 : l ≤ 1)
    (hmnl : 2 * m = n + l) :
    IntegrableOn (fun t ↦ max ((derivWithin (polyLam lam l) (Set.Ici t₀) t) ^ 2 * t ^ 3 *
        (polyBeta β m t) ^ 2 / (polyLam lam l t) ^ 4 -
        derivWithin (polyLam lam l) (Set.Ici t₀) t * t ^ 2 * polyB b n t /
        (2 * (polyLam lam l t) ^ 2)) 0) (Set.Ioi t₀) ↔
      2 * l * β ^ 2 / lam ≤ b := by
  set c : ℝ := (β * l / lam) ^ 2 - l * b / (2 * lam)
  set q : ℝ := 2 * m - 2 * l + 1
  have hq_ge : -1 ≤ q := by dsimp only [q]; linarith
  have hintegrand : ∀ t ∈ Set.Ioi t₀,
      max ((derivWithin (polyLam lam l) (Set.Ici t₀) t) ^ 2 * t ^ 3 *
          (polyBeta β m t) ^ 2 / (polyLam lam l t) ^ 4 -
          derivWithin (polyLam lam l) (Set.Ici t₀) t * t ^ 2 * polyB b n t /
          (2 * (polyLam lam l t) ^ 2)) 0 =
        max c 0 * t ^ q := fun t ht ↦ by
    rw [poly_condition_IV_integrand_eq ht₀ hlam ht.le]
    have hexp0 : n + l - 2 * m = 0 := by linarith
    rw [hexp0, Real.rpow_zero, mul_one]
    have ht_nn := (ht₀.trans ht).le
    have hq_nn : 0 ≤ t ^ q := Real.rpow_nonneg ht_nn q
    rcases le_total c 0 with hc | hc
    · rw [max_eq_right (mul_nonpos_of_nonpos_of_nonneg hc hq_nn), max_eq_right hc, zero_mul]
    · rw [max_eq_left (mul_nonneg hc hq_nn), max_eq_left hc]
  have hc_nonpos_iff : c ≤ 0 ↔ 2 * l * β ^ 2 / lam ≤ b := by
    have hlam_ne := hlam.ne'
    have hrew : c = (l / (2 * lam)) * (2 * l * β ^ 2 / lam - b) := by
      dsimp only [c]; field_simp [hlam_ne]
    rw [hrew]
    constructor
    · intro hle
      by_contra hlt
      push Not at hlt
      have hl_pos : 0 < l := by
        by_contra hl_le
        push Not at hl_le
        have h1 : 2 * l * β ^ 2 / lam ≤ 0 :=
          div_nonpos_of_nonpos_of_nonneg
            (mul_nonpos_of_nonpos_of_nonneg (by linarith) (sq_nonneg β)) hlam.le
        linarith
      have hpos : 0 < (l / (2 * lam)) * (2 * l * β ^ 2 / lam - b) :=
        mul_pos (div_pos hl_pos (by positivity)) (sub_pos.mpr hlt)
      linarith
    · intro hle
      exact mul_nonpos_of_nonneg_of_nonpos (div_nonneg hl0 (by positivity))
        (sub_nonpos.mpr hle)
  constructor
  · intro hint
    rw [← hc_nonpos_iff]
    by_contra hc_pos
    push Not at hc_pos
    have hint' : IntegrableOn (fun t : ℝ ↦ max c 0 * t ^ q) (Set.Ioi t₀) :=
      hint.congr_fun hintegrand measurableSet_Ioi
    rw [max_eq_left hc_pos.le] at hint'
    have h1 := (integrableOn_Ioi_rpow_iff ht₀).mp (hint'.const_mul c⁻¹ |>.congr
      (Eventually.of_forall fun t ↦ by dsimp only; field_simp [hc_pos.ne']))
    linarith
  · intro hle
    have hc_le := hc_nonpos_iff.mpr hle
    refine integrableOn_zero.congr_fun (fun t ht ↦ ?_) measurableSet_Ioi
    rw [hintegrand t ht, max_eq_right hc_le, zero_mul]

/-- **Setting 2 conditions ($\beta > 0$, line 800):** when $\alpha > 1$, $\beta > 0$,
$\alpha - 3 > n$, $0 \le l \le 1$, $0 \le m \le n + 1$,
$b > \frac{(m + 1)(\alpha - m - 2)\beta}{(\alpha - 3 - n) t_0^{n - m + 1}}$, $\lambda > 0$, and
either $2m < n + l$ or ($2m = n + l$ and $b \ge \frac{2 l \beta^2}{\lambda}$), all conditions
`\ref{0_I}`–`\ref{VII}` hold on $[t_0, \infty)$ ($t_0 > 0$). -/
theorem poly_beta_pos_setting2_conditions {α b n β m lam l t₀ : ℝ} (ht₀ : 0 < t₀)
    (hα : 1 < α) (hn : n < α - 3) (hβ : 0 < β) (hl0 : 0 ≤ l) (hl1 : l ≤ 1) (hm0 : 0 ≤ m)
    (hm1 : m ≤ n + 1)
    (hb_gt : (m + 1) * (α - m - 2) * β / ((α - 3 - n) * t₀ ^ (n - m + 1)) < b)
    (hlam : 0 < lam)
    (hIV_cond : 2 * m < n + l ∨ (2 * m = n + l ∧ 2 * l * β ^ 2 / lam ≤ b)) :
    (∃ ε ∈ Set.Ioo 0 (α - 1), ∀ t ∈ Set.Ici t₀,
      ε * polyB b n t ≤ (α - 3) * wFun (polyBeta β m) (polyB b n) t₀ t -
        t * derivWithin (wFun (polyBeta β m) (polyB b n) t₀) (Set.Ici t₀) t) ∧
    MonotoneOn (polyBeta β m) (Set.Ici t₀) ∧
    MonotoneOn (polyLam lam l) (Set.Ici t₀) ∧
    (∀ t ∈ Set.Ici t₀, 0 < wFun (polyBeta β m) (polyB b n) t₀ t) ∧
    IntegrableOn (fun t ↦ max ((derivWithin (polyLam lam l) (Set.Ici t₀) t) ^ 2 * t ^ 3 *
        (polyBeta β m t) ^ 2 / (polyLam lam l t) ^ 4 -
        derivWithin (polyLam lam l) (Set.Ici t₀) t * t ^ 2 * polyB b n t /
        (2 * (polyLam lam l t) ^ 2)) 0) (Set.Ioi t₀) ∧
    (∃ C > 0, ∀ t ∈ Set.Ici t₀,
      derivWithin (fun s ↦ s ^ 2 * polyB b n s) (Set.Ici t₀) t ≤ C * t * polyB b n t) ∧
    BddAbove ((fun t ↦ polyBeta β m t / (t * wFun (polyBeta β m) (polyB b n) t₀ t)) ''
      Set.Ici t₀) ∧
    BddAbove ((fun t ↦ polyLam lam l t / t) '' Set.Ici t₀) := by
  have hb_pos : 0 < b := poly_beta_pos_b_pos ht₀ hn hβ hm0 hm1 hb_gt
  obtain ⟨hI, hIII⟩ := poly_beta_pos_condition_I ht₀ hα hn hβ hm0 hm1 hb_gt
  have hb_III : (m + 1) * β * t₀ ^ (m - 1 - n) < b :=
    ((poly_beta_pos_condition_III_iff ht₀ hb_pos hβ hm0).mp hIII).2
  have hIV : IntegrableOn (fun t ↦ max ((derivWithin (polyLam lam l) (Set.Ici t₀) t) ^ 2 *
      t ^ 3 * (polyBeta β m t) ^ 2 / (polyLam lam l t) ^ 4 -
      derivWithin (polyLam lam l) (Set.Ici t₀) t * t ^ 2 * polyB b n t /
      (2 * (polyLam lam l t) ^ 2)) 0) (Set.Ioi t₀) := by
    rcases hIV_cond with hlt | ⟨heq, hb_ge⟩
    · exact poly_beta_pos_condition_IV_of_lt ht₀ hb_pos hlam hl0 hlt
    · exact (poly_beta_pos_condition_IV_iff_of_eq ht₀ hb_pos hlam hm0 hl0 hl1 heq).mpr hb_ge
  exact ⟨hI, (polyBeta_monotoneOn_iff ht₀ hβ).mpr hm0,
    (polyLam_monotoneOn_iff ht₀ hlam).mpr hl0, hIII, hIV, poly_condition_V ht₀ hb_pos,
    poly_beta_pos_condition_VI ht₀ hb_pos hβ hm0 hm1 hb_III,
    (poly_condition_VII_iff ht₀ hlam).mpr hl1⟩

end PolynomialConditions

/-! ### 4. Summarising Convergence Rates (Remark 2) and Weak Trajectory Convergence -/

section PolynomialConvergence

private lemma remark2_rates_of_theorem4
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    {Φ : H → EReal} {b n lam l t₀ : ℝ} {x : ℝ → H}
    (hb : 0 < b) (hlam : 0 < lam)
    (h1 : (fun t ↦ moreauEnv Φ (polyLam lam l t) (x t) - optimalValue Φ) =o[atTop]
      (fun t ↦ 1 / (t ^ 2 * polyB b n t)))
    (h2 : (fun t ↦ ‖derivWithin x (Set.Ici t₀) t‖) =o[atTop] (fun t ↦ 1 / t))
    (h3 : (fun t ↦ ‖gradMoreau Φ (polyLam lam l t) (x t)‖) =o[atTop]
      (fun t ↦ 1 / (t * Real.sqrt (polyB b n t * polyLam lam l t))))
    (h4 : (fun t ↦ (Φ (prox Φ (polyLam lam l t) (x t))).toReal - optimalValue Φ) =o[atTop]
      (fun t ↦ 1 / (t ^ 2 * polyB b n t)))
    (h5 : (fun t ↦ ‖prox Φ (polyLam lam l t) (x t) - x t‖) =o[atTop]
      (fun t ↦ Real.sqrt (polyLam lam l t) / (t * Real.sqrt (polyB b n t)))) :
    (fun t ↦ moreauEnv Φ (polyLam lam l t) (x t) - optimalValue Φ) =o[atTop]
        (fun t ↦ 1 / t ^ (n + 2)) ∧
      (fun t ↦ ‖derivWithin x (Set.Ici t₀) t‖) =o[atTop] (fun t ↦ 1 / t) ∧
      (fun t ↦ ‖gradMoreau Φ (polyLam lam l t) (x t)‖) =o[atTop]
        (fun t ↦ 1 / t ^ (n / 2 + 1 + l / 2)) ∧
      (fun t ↦ (Φ (prox Φ (polyLam lam l t) (x t))).toReal - optimalValue Φ) =o[atTop]
        (fun t ↦ 1 / t ^ (n + 2)) ∧
      (fun t ↦ ‖prox Φ (polyLam lam l t) (x t) - x t‖) =o[atTop]
        (fun t ↦ 1 / t ^ (n / 2 + 1 - l / 2)) := by
  have hev_pos : ∀ᶠ t : ℝ in atTop, 0 < t := eventually_gt_atTop (0 : ℝ)
  have h1_eq : (fun t : ℝ ↦ 1 / (t ^ 2 * polyB b n t)) =ᶠ[atTop]
      (fun t : ℝ ↦ b⁻¹ * (1 / t ^ (n + 2))) :=
    hev_pos.mono fun t ht ↦ by
      dsimp only
      have ht2 : t ^ 2 = t ^ (2 : ℝ) := by norm_cast
      rw [polyB_def, ht2]
      have hp : t ^ (2 : ℝ) * t ^ n = t ^ (n + 2) := by
        rw [← Real.rpow_add ht]; congr 1; ring
      calc
        1 / (t ^ (2 : ℝ) * (b * t ^ n)) = 1 / (b * (t ^ (2 : ℝ) * t ^ n)) := by ring
        _ = 1 / (b * t ^ (n + 2)) := by rw [hp]
        _ = b⁻¹ * (1 / t ^ (n + 2)) := by field_simp [hb.ne']
  have h3_eq : (fun t : ℝ ↦ 1 / (t * Real.sqrt (polyB b n t * polyLam lam l t))) =ᶠ[atTop]
      (fun t : ℝ ↦ (Real.sqrt (b * lam))⁻¹ * (1 / t ^ (n / 2 + 1 + l / 2))) :=
    hev_pos.mono fun t ht ↦ by
      dsimp only
      rw [polyB_def, polyLam_def]
      have hmul : b * t ^ n * (lam * t ^ l) = (b * lam) * t ^ (n + l) := by
        rw [mul_mul_mul_comm, ← Real.rpow_add ht]
      rw [hmul, Real.sqrt_mul (mul_pos hb hlam).le,
        Real.sqrt_eq_rpow (t ^ (n + l)), ← Real.rpow_mul ht.le]
      have hp : t * t ^ ((n + l) * (1 / 2)) = t ^ (n / 2 + 1 + l / 2) := by
        calc
          t * t ^ ((n + l) * (1 / 2)) = t ^ (1 : ℝ) * t ^ ((n + l) * (1 / 2)) := by
            rw [Real.rpow_one]
          _ = t ^ (1 + (n + l) * (1 / 2)) := (Real.rpow_add ht _ _).symm
          _ = t ^ (n / 2 + 1 + l / 2) := by ring_nf
      rw [← mul_assoc, mul_comm t, mul_assoc, hp]
      have hsq_ne : Real.sqrt (b * lam) ≠ 0 := (Real.sqrt_pos.mpr (mul_pos hb hlam)).ne'
      field_simp [hsq_ne]
  have h5_eq : (fun t : ℝ ↦ Real.sqrt (polyLam lam l t) / (t * Real.sqrt (polyB b n t))) =ᶠ[atTop]
      (fun t : ℝ ↦ (Real.sqrt lam / Real.sqrt b) * (1 / t ^ (n / 2 + 1 - l / 2))) :=
    hev_pos.mono fun t ht ↦ by
      dsimp only
      rw [polyB_def, polyLam_def,
        Real.sqrt_mul hlam.le, Real.sqrt_mul hb.le,
        Real.sqrt_eq_rpow (t ^ l), ← Real.rpow_mul ht.le,
        Real.sqrt_eq_rpow (t ^ n), ← Real.rpow_mul ht.le]
      have hp : t ^ (l * (1 / 2)) / (t * t ^ (n * (1 / 2))) = 1 / t ^ (n / 2 + 1 - l / 2) := by
        have hden : t * t ^ (n * (1 / 2)) = t ^ (1 + n * (1 / 2)) := by
          calc
            t * t ^ (n * (1 / 2)) = t ^ (1 : ℝ) * t ^ (n * (1 / 2)) := by rw [Real.rpow_one]
            _ = t ^ (1 + n * (1 / 2)) := (Real.rpow_add ht _ _).symm
        have h1 : 1 / t ^ (n / 2 + 1 - l / 2) = t ^ (-(n / 2 + 1 - l / 2)) := by
          rw [one_div, ← Real.rpow_neg ht.le]
        rw [hden, ← Real.rpow_sub ht, h1]
        congr 1; ring
      calc
        Real.sqrt lam * t ^ (l * (1 / 2)) / (t * (Real.sqrt b * t ^ (n * (1 / 2))))
            = (Real.sqrt lam / Real.sqrt b) *
                (t ^ (l * (1 / 2)) / (t * t ^ (n * (1 / 2)))) := by ring
        _ = (Real.sqrt lam / Real.sqrt b) * (1 / t ^ (n / 2 + 1 - l / 2)) := by rw [hp]
  refine ⟨(h1.congr' EventuallyEq.rfl h1_eq).of_const_mul_right, h2,
    (h3.congr' EventuallyEq.rfl h3_eq).of_const_mul_right,
    (h4.congr' EventuallyEq.rfl h1_eq).of_const_mul_right,
    (h5.congr' EventuallyEq.rfl h5_eq).of_const_mul_right⟩

/-- **Setting 1 fast convergence rates and Remark 2 (, lines 798, 803–815):**
when $\beta = 0$, $\alpha > 1$, $\alpha - 3 > n$, $0 \le l \le 1$, $b > 0$, and $\lambda > 0$,
every strong global solution satisfies all five explicit polynomial convergence rates of Remark 2.
-/
theorem poly_beta_zero_setting1_fast_rates_and_remark2
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    {Φ : H → EReal}
    (hΦ : VariationalAnalysis.IsProperPotential Φ)
    (hconv : Convex ℝ {q : H × ℝ | Φ q.1 ≤ q.2}) (hlsc : LowerSemicontinuous Φ)
    (hmin : (argminSet Φ).Nonempty)
    {α b n m lam l t₀ : ℝ} {x₀ u₀ : H} {x : ℝ → H}
    (ht₀ : 0 < t₀) (hα : 1 < α) (hn : n < α - 3) (hl0 : 0 ≤ l) (hl1 : l ≤ 1)
    (hb : 0 < b) (hlam : 0 < lam)
    (hx : IsStrongGlobalSolution Φ α (polyBeta 0 m) (polyB b n) (polyLam lam l) t₀ x₀ u₀ x) :
    (fun t ↦ moreauEnv Φ (polyLam lam l t) (x t) - optimalValue Φ) =o[atTop]
        (fun t ↦ 1 / t ^ (n + 2)) ∧
      (fun t ↦ ‖derivWithin x (Set.Ici t₀) t‖) =o[atTop] (fun t ↦ 1 / t) ∧
      (fun t ↦ ‖gradMoreau Φ (polyLam lam l t) (x t)‖) =o[atTop]
        (fun t ↦ 1 / t ^ (n / 2 + 1 + l / 2)) ∧
      (fun t ↦ (Φ (prox Φ (polyLam lam l t) (x t))).toReal - optimalValue Φ) =o[atTop]
        (fun t ↦ 1 / t ^ (n + 2)) ∧
      (fun t ↦ ‖prox Φ (polyLam lam l t) (x t) - x t‖) =o[atTop]
        (fun t ↦ 1 / t ^ (n / 2 + 1 - l / 2)) := by
  obtain ⟨hI, _, hlam_mono, htbbeta, _, _, _, _⟩ :=
    poly_beta_zero_setting1_conditions (m := m) ht₀ hα hn hl0 hl1 hb hlam
  obtain ⟨⟨r1, r2, r3, r4, r5⟩, _⟩ := theorem4_fast_rates_of_beta_eq_zero hΦ hconv hlsc hmin ht₀
    hlam_mono (polyLam_differentiableOn ht₀) (fun t ht ↦ polyLam_pos ht₀ hlam ht)
    (fun _ _ ↦ by simp [polyBeta_def]) (wFun_poly_differentiableOn ht₀) htbbeta hI hx
  exact remark2_rates_of_theorem4 hb hlam r1 r2 r3 r4 r5

/-- **Setting 1 weak trajectory convergence ($\beta = 0$, lines 798):** when $\beta = 0$,
$\alpha > 1$, $\alpha - 3 > n$, $0 \le l \le 1$, $b > 0$, $\lambda > 0$, and $l \le n + 2$, any
strong global solution converges weakly in $H$ to a unique global minimizer $x^\star \in
\arg\min_H \Phi$. -/
theorem poly_beta_zero_setting1_weak_convergence
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    {Φ : H → EReal}
    (hΦ : VariationalAnalysis.IsProperPotential Φ)
    (hconv : Convex ℝ {q : H × ℝ | Φ q.1 ≤ q.2}) (hlsc : LowerSemicontinuous Φ)
    (hmin : (argminSet Φ).Nonempty)
    {α b n m lam l t₀ : ℝ} {x₀ u₀ : H} {x : ℝ → H}
    (ht₀ : 0 < t₀) (hα : 1 < α) (hn : n < α - 3) (hl0 : 0 ≤ l) (hl1 : l ≤ 1)
    (hb : 0 < b) (hlam : 0 < lam) (hln : l ≤ n + 2)
    (hx : IsStrongGlobalSolution Φ α (polyBeta 0 m) (polyB b n) (polyLam lam l) t₀ x₀ u₀ x) :
    ∃! x_star : H, x_star ∈ argminSet Φ ∧
      Tendsto (fun t ↦ toWeakSpace ℝ H (x t)) atTop (𝓝 (toWeakSpace ℝ H x_star)) := by
  obtain ⟨hI, _, hlam_mono, htbbeta, _, _, _, _⟩ :=
    poly_beta_zero_setting1_conditions (m := m) ht₀ hα hn hl0 hl1 hb hlam
  refine theorem5_weak_convergence_of_beta_eq_zero hΦ hconv hlsc hmin ht₀
    hlam_mono (polyLam_differentiableOn ht₀) (fun t ht ↦ polyLam_pos ht₀ hlam ht)
    (fun _ _ ↦ by simp [polyBeta_def]) (wFun_poly_differentiableOn ht₀) htbbeta hI ?_ hx
  refine ⟨b / lam, div_pos hb hlam, (eventually_ge_atTop (max t₀ 1)).mono fun t ht ↦ ?_⟩
  have ht_ge_1 : 1 ≤ t := (le_max_right t₀ 1).trans ht
  have ht_pos : 0 < t := lt_of_lt_of_le zero_lt_one ht_ge_1
  have ht2 : t ^ 2 = t ^ (2 : ℝ) := by norm_cast
  rw [polyLam_def, polyB_def, ht2]
  have hp : t ^ (2 : ℝ) * t ^ n = t ^ (n + 2) := by
    rw [← Real.rpow_add ht_pos]; congr 1; ring
  have hlhs : b / lam * (lam * t ^ l) = b * t ^ l := by
    have hlam_ne := hlam.ne'
    field_simp [hlam_ne]
  have hrhs : t ^ (2 : ℝ) * (b * t ^ n) = b * t ^ (n + 2) := by
    rw [← mul_assoc, mul_comm (t ^ (2 : ℝ)) b, mul_assoc, hp]
  rw [hlhs, hrhs]
  exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le ht_ge_1 hln) hb.le

/-- **Setting 2 fast convergence rates, Remark 2, and weak trajectory convergence ($\beta > 0$,
lines 800–815):** when $\alpha > 1$, $\beta > 0$, $\alpha - 3 > n$, $0 \le l \le 1$,
$0 \le m \le n + 1$, $b > \frac{(m + 1)(\alpha - m - 2)\beta}{(\alpha - 3 - n) t_0^{n - m + 1}}$,
$\lambda > 0$, and either $2m < n + l$ or ($2m = n + l$ and $b \ge \frac{2 l \beta^2}{\lambda}$),
every strong global solution satisfies all five explicit polynomial convergence rates of Remark 2
and converges weakly in $H$ to a unique global minimizer $x^\star \in \arg\min_H \Phi$. -/
theorem poly_beta_pos_setting2_rates_and_weak_convergence
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    {Φ : H → EReal}
    (hΦ : VariationalAnalysis.IsProperPotential Φ)
    (hconv : Convex ℝ {q : H × ℝ | Φ q.1 ≤ q.2}) (hlsc : LowerSemicontinuous Φ)
    (hmin : (argminSet Φ).Nonempty)
    {α b n β m lam l t₀ : ℝ} {x₀ u₀ : H} {x : ℝ → H}
    (ht₀ : 0 < t₀) (hα : 1 < α) (hn : n < α - 3) (hβ : 0 < β) (hl0 : 0 ≤ l) (hl1 : l ≤ 1)
    (hm0 : 0 ≤ m) (hm1 : m ≤ n + 1)
    (hb_gt : (m + 1) * (α - m - 2) * β / ((α - 3 - n) * t₀ ^ (n - m + 1)) < b)
    (hlam : 0 < lam)
    (hIV_cond : 2 * m < n + l ∨ (2 * m = n + l ∧ 2 * l * β ^ 2 / lam ≤ b))
    (hx : IsStrongGlobalSolution Φ α (polyBeta β m) (polyB b n) (polyLam lam l) t₀ x₀ u₀ x) :
    ((fun t ↦ moreauEnv Φ (polyLam lam l t) (x t) - optimalValue Φ) =o[atTop]
        (fun t ↦ 1 / t ^ (n + 2)) ∧
      (fun t ↦ ‖derivWithin x (Set.Ici t₀) t‖) =o[atTop] (fun t ↦ 1 / t) ∧
      (fun t ↦ ‖gradMoreau Φ (polyLam lam l t) (x t)‖) =o[atTop]
        (fun t ↦ 1 / t ^ (n / 2 + 1 + l / 2)) ∧
      (fun t ↦ (Φ (prox Φ (polyLam lam l t) (x t))).toReal - optimalValue Φ) =o[atTop]
        (fun t ↦ 1 / t ^ (n + 2)) ∧
      (fun t ↦ ‖prox Φ (polyLam lam l t) (x t) - x t‖) =o[atTop]
        (fun t ↦ 1 / t ^ (n / 2 + 1 - l / 2))) ∧
    (∃! x_star : H, x_star ∈ argminSet Φ ∧
      Tendsto (fun t ↦ toWeakSpace ℝ H (x t)) atTop (𝓝 (toWeakSpace ℝ H x_star))) := by
  have hb_pos : 0 < b := poly_beta_pos_b_pos ht₀ hn hβ hm0 hm1 hb_gt
  obtain ⟨hI, hβ_mono, hlam_mono, htbbeta, hIV, hV, hVI, hVII⟩ :=
    poly_beta_pos_setting2_conditions ht₀ hα hn hβ hl0 hl1 hm0 hm1 hb_gt hlam hIV_cond
  obtain ⟨⟨r1, r2, r3, r4, r5⟩, _⟩ := theorem4_fast_rates hΦ hconv hlsc hmin ht₀
    hlam_mono (polyLam_differentiableOn ht₀) (fun t ht ↦ polyLam_pos ht₀ hlam ht)
    hβ_mono (polyBeta_differentiableOn ht₀) (fun t ht ↦ polyBeta_nonneg ht₀ hβ.le ht)
    (polyB_differentiableOn ht₀) (wFun_poly_differentiableOn ht₀) htbbeta hI hIV hV hx
  have hweak := remark1_weak_convergence hΦ hconv hlsc hmin ht₀
    hlam_mono (polyLam_differentiableOn ht₀) (fun t ht ↦ polyLam_pos ht₀ hlam ht)
    hβ_mono (polyBeta_differentiableOn ht₀) (fun t ht ↦ polyBeta_nonneg ht₀ hβ.le ht)
    (polyB_differentiableOn ht₀) (wFun_poly_differentiableOn ht₀) htbbeta hI hIV hV hVI hVII
    (Or.inl ⟨t₀, le_rfl, mul_pos hβ (Real.rpow_pos_of_pos ht₀ m)⟩) hx
  exact ⟨remark2_rates_of_theorem4 hb_pos hlam r1 r2 r3 r4 r5, hweak⟩

end PolynomialConvergence

end Papers.arxiv_2203_00711

end
