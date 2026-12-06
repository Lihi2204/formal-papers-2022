module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Joshua Holroyd, Nalini Joshi, "On the
   Perturbed Second Painlev\'{e} Equation", arXiv:2209.01523, https://arxiv.org/abs/2209.01523,
   DOI: https://doi.org/10.1088/1751-8121/acb115. Original paper copyright (c) 2022 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/
public import Papers.arxiv_2209_01523.IntegralEquation
import PaperLib.Analysis.ODE.NonautonomousFlow
import Mathlib.Analysis.Analytic.IsolatedZeros
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.SmoothSeries
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Analysis.Convex.PathConnected
import Mathlib.Analysis.Normed.Ring.InfiniteSum
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Analysis.SpecificLimits.Normed

/-!
# Perturbed Second Painlevé Equation: Real-Analytic and Holomorphic Extension on $\mathbb{R}$

Local Cauchy–Kovalevskaya power series construction, explicit geometric majorant convergence,
real-line uniqueness, and analytic patching showing that every global real $C^2$ solution of
$\mathrm{P}_{\mathrm{II}}(\mu)$—and in particular every Hastings–McLeod-type solution—extends to
a holomorphic solution $Y : \mathbb{C} \to \mathbb{C}$ on an open connected complex neighborhood of
$\mathbb{R}$, for Holroyd and Joshi (`arXiv:2209.01523v1`, Abstract, Introduction, and Section 5,
`main.tex:464`: "The Hastings-McLeod-type solution is holomorphic, real-valued and positive on the
entire real-line"), under standard Lean axioms.
-/

public section
open Filter Finset Set
open scoped Topology BigOperators ContDiff
namespace Papers.arxiv_2209_01523

/-! ### 1. Local Cauchy Uniqueness on Real Intervals -/

private def clampR (R u : ℝ) : ℝ := max (-R) (min R u)

private lemma abs_clampR_le {R : ℝ} (hR : 0 ≤ R) (u : ℝ) : |clampR R u| ≤ R :=
  abs_le.mpr ⟨le_max_of_le_left le_rfl, max_le (by linarith) (min_le_left _ _)⟩

private lemma clampR_eq_of_abs_le {R u : ℝ} (hu : |u| ≤ R) : clampR R u = u := by
  rw [clampR, min_eq_right (abs_le.mp hu).2, max_eq_right (abs_le.mp hu).1]

private lemma abs_clampR_sub_le (R u v : ℝ) : |clampR R u - clampR R v| ≤ |u - v| := by
  have hmin : ∀ x y : ℝ, min R x - min R y ≤ |x - y| := fun x y ↦ by
    have hx : x - |x - y| ≤ y := by linarith [le_abs_self (x - y)]
    linarith [le_min ((sub_le_self (min R x) (abs_nonneg (x - y))).trans (min_le_left R x))
      ((sub_le_sub_right (min_le_right R x) _).trans hx)]
  have hmax : ∀ x y : ℝ, max (-R) x - max (-R) y ≤ |x - y| := fun x y ↦ by
    have hxy : x ≤ y + |x - y| := by linarith [le_abs_self (x - y)]
    linarith [max_le ((le_max_left (-R) y).trans (le_add_of_nonneg_right (abs_nonneg (x - y))))
      (hxy.trans (add_le_add (le_max_right (-R) y) le_rfl))]
  have hmin_abs : |min R u - min R v| ≤ |u - v| :=
    abs_sub_le_iff.mpr ⟨hmin u v, by simpa [abs_sub_comm] using hmin v u⟩
  exact abs_sub_le_iff.mpr ⟨(hmax (min R u) (min R v)).trans hmin_abs,
    (hmax (min R v) (min R u)).trans (by simpa [abs_sub_comm (min R u) (min R v)] using hmin_abs)⟩

private def p2ClampedField (μ : ℕ) (R t : ℝ) (p : ℝ × ℝ) : ℝ × ℝ :=
  (p.2, 2 * clampR R p.1 ^ 3 + t ^ μ * clampR R p.1)

private lemma continuous_uncurry_p2ClampedField (μ : ℕ) (R : ℝ) :
    Continuous (Function.uncurry (p2ClampedField μ R)) := by
  have hc : Continuous fun q : ℝ × (ℝ × ℝ) ↦ clampR R q.2.1 :=
    continuous_const.max (continuous_const.min (continuous_fst.comp continuous_snd))
  exact (continuous_snd.comp continuous_snd).prodMk
    ((continuous_const.mul (hc.pow 3)).add ((continuous_fst.pow μ).mul hc))

private lemma lipschitz_p2ClampedField (μ : ℕ) {a b R : ℝ} (hR : 0 ≤ R) :
    ∀ t ∈ Set.Icc a b, ∀ p q : ℝ × ℝ,
      ‖p2ClampedField μ R t p - p2ClampedField μ R t q‖ ≤
        (1 + 6 * R ^ 2 + max |a| |b| ^ μ) * ‖p - q‖ := by
  set T := max |a| |b|
  set K := 1 + 6 * R ^ 2 + T ^ μ
  have hT_nn : 0 ≤ T := le_trans (abs_nonneg a) (le_max_left _ _)
  have hK_nn : 0 ≤ K := by dsimp [K]; positivity
  intro t ht p q
  have ht_abs : |t| ≤ T := abs_le.mpr
    ⟨by linarith [neg_abs_le a, le_max_left |a| |b|, ht.1],
     by linarith [le_abs_self b, le_max_right |a| |b|, ht.2]⟩
  have ht_pow : |t ^ μ| ≤ T ^ μ := by
    rw [abs_pow]; exact pow_le_pow_left₀ (abs_nonneg t) ht_abs μ
  set u := clampR R p.1; set v := clampR R q.1
  have hu : |u| ≤ R := abs_clampR_le hR p.1
  have hv : |v| ≤ R := abs_clampR_le hR q.1
  have huv : |u - v| ≤ ‖p - q‖ := (abs_clampR_sub_le R p.1 q.1).trans (le_max_left _ _)
  have hpoly : |2 * (u ^ 2 + u * v + v ^ 2) + t ^ μ| ≤ 6 * R ^ 2 + T ^ μ := by
    have h1 : |u| ^ 2 ≤ R ^ 2 := pow_le_pow_left₀ (abs_nonneg u) hu 2
    have h2 : |v| ^ 2 ≤ R ^ 2 := pow_le_pow_left₀ (abs_nonneg v) hv 2
    have h3 : |u| * |v| ≤ R * R := mul_le_mul hu hv (abs_nonneg v) hR
    have htri : |u ^ 2 + u * v + v ^ 2| ≤ |u ^ 2| + |u * v| + |v ^ 2| := by
      linarith [abs_add_le (u ^ 2 + u * v) (v ^ 2), abs_add_le (u ^ 2) (u * v)]
    simp only [abs_mul, abs_pow] at htri
    exact (abs_add_le _ _).trans (by rw [abs_mul, abs_of_nonneg zero_le_two]; nlinarith)
  rw [Prod.norm_def, Prod.fst_sub, Prod.snd_sub, Real.norm_eq_abs, Real.norm_eq_abs]
  have h1K : (1 : ℝ) ≤ K := by dsimp [K]; linarith [sq_nonneg R, pow_nonneg hT_nn μ]
  refine max_le ((le_max_right |p.1 - q.1| |p.2 - q.2|).trans
    (le_mul_of_one_le_left ((abs_nonneg _).trans (le_max_right _ _)) h1K)) ?_
  dsimp only [p2ClampedField]
  rw [show (2 * u ^ 3 + t ^ μ * u) - (2 * v ^ 3 + t ^ μ * v) =
    (2 * (u ^ 2 + u * v + v ^ 2) + t ^ μ) * (u - v) by ring, abs_mul]
  exact (mul_le_mul hpoly huv (abs_nonneg _) (by positivity)).trans
    (mul_le_mul_of_nonneg_right (by dsimp [K]; linarith) (norm_nonneg _))

private lemma eqOn_of_isRealPainleveIIMuOn_eq_at {μ : ℕ} {J : Set ℝ} {y₁ y₂ : ℝ → ℝ}
    (hy₁ : IsRealPainleveIIMuOn μ y₁ J) (hy₂ : IsRealPainleveIIMuOn μ y₂ J)
    {u v t₀ : ℝ} (huv : Set.Icc u v ⊆ J) (ht₀ : t₀ ∈ Set.Icc u v)
    (hval : y₁ t₀ = y₂ t₀) (hder : deriv y₁ t₀ = deriv y₂ t₀) :
    Set.EqOn y₁ y₂ (Set.Icc u v) := by
  rw [isRealPainleveIIMuOn_iff] at hy₁ hy₂
  have hcd_dy₁ := hy₁.2.1.deriv_of_isOpen hy₁.1 (m := 1) (by norm_num)
  have hcd_dy₂ := hy₂.2.1.deriv_of_isOpen hy₂.1 (m := 1) (by norm_num)
  obtain ⟨M₁, hM₁⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (hy₁.2.1.continuousOn.mono huv)
  obtain ⟨M₂, hM₂⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (hy₂.2.1.continuousOn.mono huv)
  set R := max M₁ (max M₂ 0) + 1
  have hR_pos : 0 < R := by dsimp [R]; positivity
  let F := p2ClampedField μ R
  have hF_cont : ContinuousOn (Function.uncurry F) (Set.Icc u v ×ˢ Set.univ) :=
    (continuous_uncurry_p2ClampedField μ R).continuousOn
  have hF_lip := lipschitz_p2ClampedField μ (a := u) (b := v) hR_pos.le
  let p₀ : ℝ × ℝ := (y₁ t₀, deriv y₁ t₀)
  have hflow₁ : Set.EqOn (fun s ↦ (y₁ s, deriv y₁ s))
      (ODE.nonautFlow F u v t₀ p₀) (Set.Icc u v) := by
    refine ODE.eq_nonautFlow_of_hasDerivAt ht₀ hF_cont hF_lip
      ((hy₁.2.1.continuousOn.mono huv).prodMk (hcd_dy₁.continuousOn.mono huv)) rfl fun s hs ↦ ?_
    have hsJ : s ∈ J := huv (Set.Ioo_subset_Icc_self hs)
    have hd1 := ((hy₁.2.1.contDiffAt (hy₁.1.mem_nhds hsJ)).differentiableAt
      (by decide)).hasDerivAt
    have hd2 := ((hcd_dy₁.contDiffAt (hy₁.1.mem_nhds hsJ)).differentiableAt
      (by decide)).hasDerivAt
    have hclamp : clampR R (y₁ s) = y₁ s := by
      apply clampR_eq_of_abs_le
      have h1 := hM₁ s (Set.Ioo_subset_Icc_self hs)
      rw [Real.norm_eq_abs] at h1
      dsimp [R]; linarith [le_max_left M₁ (max M₂ 0)]
    refine hd1.prodMk (hd2.congr_deriv ?_)
    rw [hy₁.2.2 s hsJ]; dsimp [F, p2ClampedField]; rw [hclamp]
  have hflow₂ : Set.EqOn (fun s ↦ (y₂ s, deriv y₂ s))
      (ODE.nonautFlow F u v t₀ p₀) (Set.Icc u v) := by
    refine ODE.eq_nonautFlow_of_hasDerivAt ht₀ hF_cont hF_lip
      ((hy₂.2.1.continuousOn.mono huv).prodMk (hcd_dy₂.continuousOn.mono huv))
      (Prod.ext hval.symm hder.symm) fun s hs ↦ ?_
    have hsJ : s ∈ J := huv (Set.Ioo_subset_Icc_self hs)
    have hd1 := ((hy₂.2.1.contDiffAt (hy₂.1.mem_nhds hsJ)).differentiableAt
      (by decide)).hasDerivAt
    have hd2 := ((hcd_dy₂.contDiffAt (hy₂.1.mem_nhds hsJ)).differentiableAt
      (by decide)).hasDerivAt
    have hclamp : clampR R (y₂ s) = y₂ s := by
      apply clampR_eq_of_abs_le
      have h2 := hM₂ s (Set.Ioo_subset_Icc_self hs)
      rw [Real.norm_eq_abs] at h2
      dsimp [R]; linarith [le_max_right M₁ (max M₂ 0), le_max_left M₂ 0]
    refine hd1.prodMk (hd2.congr_deriv ?_)
    rw [hy₂.2.2 s hsJ]; dsimp [F, p2ClampedField]; rw [hclamp]
  intro t ht
  exact congrArg Prod.fst ((hflow₁ ht).trans (hflow₂ ht).symm)

private lemma eqOn_Ioo_of_isRealPainleveIIMuOn_eq_at {μ : ℕ} {a b x₀ : ℝ} {y₁ y₂ : ℝ → ℝ}
    (hy₁ : IsRealPainleveIIMuOn μ y₁ (Set.Ioo a b))
    (hy₂ : IsRealPainleveIIMuOn μ y₂ (Set.Ioo a b))
    (hx₀ : x₀ ∈ Set.Ioo a b) (hval : y₁ x₀ = y₂ x₀) (hder : deriv y₁ x₀ = deriv y₂ x₀) :
    Set.EqOn y₁ y₂ (Set.Ioo a b) := by
  intro t ht
  have hsub : Set.Icc (min x₀ t) (max x₀ t) ⊆ Set.Ioo a b := fun s hs ↦
    ⟨lt_of_lt_of_le (lt_min hx₀.1 ht.1) hs.1, lt_of_le_of_lt hs.2 (max_lt hx₀.2 ht.2)⟩
  exact eqOn_of_isRealPainleveIIMuOn_eq_at hy₁ hy₂ hsub ⟨min_le_left _ _, le_max_left _ _⟩
    hval hder ⟨min_le_right _ _, le_max_right _ _⟩

/-! ### 2. Power Series Recurrence and Geometric Majorant -/

/-- Taylor series coefficients $c_n$ centered at $x_0$ for the initial-value problem
$y'' = 2 y^3 + x^\mu y$ with $y(x_0) = y_0$ and $y'(x_0) = dy_0$. -/
@[nolint defsWithUnderscore]
noncomputable def painleveTaylorCoeff (μ : ℕ) (x₀ y₀ dy₀ : ℝ) : ℕ → ℝ
  | 0 => y₀
  | 1 => dy₀
  | n + 2 =>
    (2 * ∑ i ∈ (Finset.range (n + 1)).attach, ∑ j ∈ (Finset.range (n - i.1 + 1)).attach,
        painleveTaylorCoeff μ x₀ y₀ dy₀ i.1 * painleveTaylorCoeff μ x₀ y₀ dy₀ j.1 *
          painleveTaylorCoeff μ x₀ y₀ dy₀ (n - i.1 - j.1) +
      ∑ m ∈ (Finset.range (min n μ + 1)).attach,
        ((μ.choose m.1 : ℝ) * x₀ ^ (μ - m.1) *
          painleveTaylorCoeff μ x₀ y₀ dy₀ (n - m.1))) /
      (((n : ℝ) + 2) * ((n : ℝ) + 1))
termination_by n => n
decreasing_by
  all_goals simp_wf
  all_goals
    try have := i.2
    try have := j.2
    try have := m.2
    simp_all only [Finset.mem_range]
  all_goals omega

@[simp] theorem painleveTaylorCoeff_zero (μ : ℕ) (x₀ y₀ dy₀ : ℝ) :
    painleveTaylorCoeff μ x₀ y₀ dy₀ 0 = y₀ := by rw [painleveTaylorCoeff.eq_def]

@[simp] theorem painleveTaylorCoeff_one (μ : ℕ) (x₀ y₀ dy₀ : ℝ) :
    painleveTaylorCoeff μ x₀ y₀ dy₀ 1 = dy₀ := by rw [painleveTaylorCoeff.eq_def]

theorem painleveTaylorCoeff_succ_succ (μ : ℕ) (x₀ y₀ dy₀ : ℝ) (n : ℕ) :
    painleveTaylorCoeff μ x₀ y₀ dy₀ (n + 2) =
      (2 * ∑ i ∈ Finset.range (n + 1), ∑ j ∈ Finset.range (n - i + 1),
          painleveTaylorCoeff μ x₀ y₀ dy₀ i * painleveTaylorCoeff μ x₀ y₀ dy₀ j *
            painleveTaylorCoeff μ x₀ y₀ dy₀ (n - i - j) +
        ∑ m ∈ Finset.range (min n μ + 1),
          ((μ.choose m : ℝ) * x₀ ^ (μ - m) * painleveTaylorCoeff μ x₀ y₀ dy₀ (n - m))) /
        (((n : ℝ) + 2) * ((n : ℝ) + 1)) := by
  conv_lhs => rw [painleveTaylorCoeff.eq_def]; dsimp only
  congr 2
  · congr 1
    exact (Finset.sum_congr rfl fun i _ ↦ Finset.sum_attach (Finset.range (n - i.1 + 1))
      (fun j ↦ painleveTaylorCoeff μ x₀ y₀ dy₀ i.1 * painleveTaylorCoeff μ x₀ y₀ dy₀ j *
        painleveTaylorCoeff μ x₀ y₀ dy₀ (n - i.1 - j))).trans
      (Finset.sum_attach (Finset.range (n + 1)) fun i ↦ ∑ j ∈ Finset.range (n - i + 1),
        painleveTaylorCoeff μ x₀ y₀ dy₀ i * painleveTaylorCoeff μ x₀ y₀ dy₀ j *
          painleveTaylorCoeff μ x₀ y₀ dy₀ (n - i - j))
  · exact Finset.sum_attach (Finset.range (min n μ + 1))
      (fun m ↦ (μ.choose m : ℝ) * x₀ ^ (μ - m) * painleveTaylorCoeff μ x₀ y₀ dy₀ (n - m))

theorem painleveTaylorCoeff_def (μ : ℕ) (x₀ y₀ dy₀ : ℝ) (n : ℕ) :
    painleveTaylorCoeff μ x₀ y₀ dy₀ n =
      if n = 0 then y₀
      else if n = 1 then dy₀
      else
        (2 * ∑ i ∈ Finset.range (n - 1), ∑ j ∈ Finset.range (n - 2 - i + 1),
            painleveTaylorCoeff μ x₀ y₀ dy₀ i * painleveTaylorCoeff μ x₀ y₀ dy₀ j *
              painleveTaylorCoeff μ x₀ y₀ dy₀ (n - 2 - i - j) +
          ∑ m ∈ Finset.range (min (n - 2) μ + 1),
            ((μ.choose m : ℝ) * x₀ ^ (μ - m) *
              painleveTaylorCoeff μ x₀ y₀ dy₀ (n - 2 - m))) /
          (((n : ℝ)) * ((n : ℝ) - 1)) := by
  rcases n with _ | _ | k
  · simp
  · simp
  · rw [ite_eq_right_iff.mpr (by omega), ite_eq_right_iff.mpr (by omega),
      painleveTaylorCoeff_succ_succ, show k + 2 - 1 = k + 1 by omega,
      show k + 2 - 2 = k by omega]
    congr 1
    push_cast; ring

private lemma two_mul_sum_range_succ_nat (n : ℕ) :
    2 * ∑ i ∈ Finset.range (n + 1), (n - i + 1) = (n + 2) * (n + 1) := by
  induction n with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ']
    simp only [Nat.sub_zero]
    have hsub : ∑ x ∈ Finset.range (k + 1), (k + 1 - (x + 1) + 1) =
        ∑ x ∈ Finset.range (k + 1), (k - x + 1) :=
      Finset.sum_congr rfl fun x _ ↦ by omega
    rw [hsub]
    linarith

private lemma two_mul_sum_range_succ (n : ℕ) :
    2 * ∑ i ∈ Finset.range (n + 1), ((n - i + 1 : ℕ) : ℝ) = ((n : ℝ) + 2) * ((n : ℝ) + 1) := by
  exact_mod_cast two_mul_sum_range_succ_nat n

/-- Explicit geometric majorant bound for `painleveTaylorCoeff`. -/
theorem painleveTaylorCoeff_bound (μ : ℕ) (x₀ y₀ dy₀ : ℝ) (n : ℕ) :
    |painleveTaylorCoeff μ x₀ y₀ dy₀ n| ≤
      max 1 (max |y₀| |dy₀|) *
        ((max 1 (max |y₀| |dy₀|)) ^ 2 + (|x₀| + 1) ^ μ + 1) ^ n := by
  set M := max 1 (max |y₀| |dy₀|)
  set B := M ^ 2 + (|x₀| + 1) ^ μ + 1
  have hM1 : 1 ≤ M := le_max_left _ _
  have hM_nn : 0 ≤ M := zero_le_one.trans hM1
  have hy₀ : |y₀| ≤ M := (le_max_left _ _).trans (le_max_right _ _)
  have hdy₀ : |dy₀| ≤ M := (le_max_right _ _).trans (le_max_right _ _)
  have hB1 : 1 ≤ B := by
    dsimp [B]
    have h1 : 1 ≤ M ^ 2 := one_le_pow₀ hM1
    have h2 : 0 ≤ (|x₀| + 1) ^ μ := by positivity
    linarith
  have hB_nn : 0 ≤ B := zero_le_one.trans hB1
  have hMB : M ^ 2 + (|x₀| + 1) ^ μ ≤ B ^ 2 := by
    have h1 : M ^ 2 + (|x₀| + 1) ^ μ ≤ B := by dsimp [B]; linarith
    exact h1.trans (le_self_pow₀ hB1 (by decide))
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    rcases n with _ | _ | k
    · simp only [painleveTaylorCoeff_zero, pow_zero, mul_one]; exact hy₀
    · simp only [Nat.zero_add, painleveTaylorCoeff_one, pow_one]
      exact hdy₀.trans (le_mul_of_one_le_right hM_nn hB1)
    · rw [painleveTaylorCoeff_succ_succ]
      set c := painleveTaylorCoeff μ x₀ y₀ dy₀
      have hden_pos : 0 < ((k : ℝ) + 2) * ((k : ℝ) + 1) := by positivity
      have hden_ge1 : (1 : ℝ) ≤ ((k : ℝ) + 2) * ((k : ℝ) + 1) := by nlinarith
      rw [abs_div, abs_of_pos hden_pos]
      have hcubic_term : ∀ i ∈ Finset.range (k + 1), ∀ j ∈ Finset.range (k - i + 1),
          |c i * c j * c (k - i - j)| ≤ M ^ 3 * B ^ k := fun i hi j hj ↦ by
        have hi' := Finset.mem_range.mp hi
        have hj' := Finset.mem_range.mp hj
        have hci := ih i (by omega)
        have hcj := ih j (by omega)
        have hck := ih (k - i - j) (by omega)
        have hidx : i + j + (k - i - j) = k := by omega
        calc |c i * c j * c (k - i - j)|
            = |c i| * |c j| * |c (k - i - j)| := by simp only [abs_mul]
          _ ≤ (M * B ^ i) * (M * B ^ j) * (M * B ^ (k - i - j)) := by gcongr
          _ = M ^ 3 * (B ^ i * B ^ j * B ^ (k - i - j)) := by ring
          _ = M ^ 3 * B ^ k := by rw [← pow_add, ← pow_add, hidx]
      have hcubic_sum :
          |2 * ∑ i ∈ Finset.range (k + 1), ∑ j ∈ Finset.range (k - i + 1),
              c i * c j * c (k - i - j)| ≤
            ((k : ℝ) + 2) * ((k : ℝ) + 1) * (M ^ 3 * B ^ k) := by
        rw [abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ 2)]
        have hle1 : |∑ i ∈ Finset.range (k + 1), ∑ j ∈ Finset.range (k - i + 1),
            c i * c j * c (k - i - j)| ≤
            ∑ i ∈ Finset.range (k + 1), ∑ j ∈ Finset.range (k - i + 1), (M ^ 3 * B ^ k) :=
          (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i hi ↦
            (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j hj ↦
              hcubic_term i hi j hj))
        have hconst : (∑ i ∈ Finset.range (k + 1), ∑ _j ∈ Finset.range (k - i + 1),
            (M ^ 3 * B ^ k)) =
            (∑ i ∈ Finset.range (k + 1), ((k - i + 1 : ℕ) : ℝ)) * (M ^ 3 * B ^ k) := by
          simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul, ← Finset.sum_mul]
        calc 2 * |∑ i ∈ Finset.range (k + 1), ∑ j ∈ Finset.range (k - i + 1),
              c i * c j * c (k - i - j)|
            ≤ 2 * ((∑ i ∈ Finset.range (k + 1), ((k - i + 1 : ℕ) : ℝ)) * (M ^ 3 * B ^ k)) := by
              gcongr; exact hle1.trans_eq hconst
          _ = (2 * ∑ i ∈ Finset.range (k + 1), ((k - i + 1 : ℕ) : ℝ)) * (M ^ 3 * B ^ k) := by ring
          _ = ((k : ℝ) + 2) * ((k : ℝ) + 1) * (M ^ 3 * B ^ k) := by
              rw [two_mul_sum_range_succ]
      have hlin_term : ∀ m ∈ Finset.range (min k μ + 1),
          |(μ.choose m : ℝ) * x₀ ^ (μ - m) * c (k - m)| ≤
            (μ.choose m : ℝ) * |x₀| ^ (μ - m) * (M * B ^ k) := fun m hm ↦ by
        have hm' := Finset.mem_range.mp hm
        have hcm := ih (k - m) (by omega)
        have hBpow : B ^ (k - m) ≤ B ^ k := pow_le_pow_right₀ hB1 (by omega)
        calc |(μ.choose m : ℝ) * x₀ ^ (μ - m) * c (k - m)|
            = (μ.choose m : ℝ) * |x₀| ^ (μ - m) * |c (k - m)| := by
              simp only [abs_mul, abs_pow, Nat.abs_cast]
          _ ≤ (μ.choose m : ℝ) * |x₀| ^ (μ - m) * (M * B ^ (k - m)) := by gcongr
          _ ≤ (μ.choose m : ℝ) * |x₀| ^ (μ - m) * (M * B ^ k) := by gcongr
      have hbinom : ∑ m ∈ Finset.range (μ + 1), (μ.choose m : ℝ) * |x₀| ^ (μ - m) =
          (|x₀| + 1) ^ μ := by
        rw [add_comm |x₀| 1, add_pow]
        refine Finset.sum_congr rfl fun m _ ↦ ?_
        rw [one_pow, one_mul, mul_comm]
      have hlin_sum :
          |∑ m ∈ Finset.range (min k μ + 1), (μ.choose m : ℝ) * x₀ ^ (μ - m) * c (k - m)| ≤
            ((k : ℝ) + 2) * ((k : ℝ) + 1) * ((|x₀| + 1) ^ μ * (M * B ^ k)) := by
        have hle1 :
            |∑ m ∈ Finset.range (min k μ + 1), (μ.choose m : ℝ) * x₀ ^ (μ - m) * c (k - m)| ≤
              ∑ m ∈ Finset.range (μ + 1), (μ.choose m : ℝ) * |x₀| ^ (μ - m) * (M * B ^ k) :=
          ((Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum hlin_term)).trans
            (Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono (by omega))
              fun _ _ _ ↦ by positivity)
        rw [← Finset.sum_mul, hbinom] at hle1
        exact hle1.trans (le_mul_of_one_le_left (by positivity) hden_ge1)
      have hnum :
          |2 * ∑ i ∈ Finset.range (k + 1), ∑ j ∈ Finset.range (k - i + 1),
              c i * c j * c (k - i - j) +
            ∑ m ∈ Finset.range (min k μ + 1), (μ.choose m : ℝ) * x₀ ^ (μ - m) * c (k - m)| ≤
            ((k : ℝ) + 2) * ((k : ℝ) + 1) * (M * (M ^ 2 + (|x₀| + 1) ^ μ) * B ^ k) := by
        calc _ ≤ _ := abs_add_le _ _
          _ ≤ ((k : ℝ) + 2) * ((k : ℝ) + 1) * (M ^ 3 * B ^ k) +
                ((k : ℝ) + 2) * ((k : ℝ) + 1) * ((|x₀| + 1) ^ μ * (M * B ^ k)) :=
              add_le_add hcubic_sum hlin_sum
          _ = ((k : ℝ) + 2) * ((k : ℝ) + 1) * (M * (M ^ 2 + (|x₀| + 1) ^ μ) * B ^ k) := by ring
      calc _ ≤ (((k : ℝ) + 2) * ((k : ℝ) + 1) * (M * (M ^ 2 + (|x₀| + 1) ^ μ) * B ^ k)) /
              (((k : ℝ) + 2) * ((k : ℝ) + 1)) := div_le_div_of_nonneg_right hnum hden_pos.le
        _ = M * (M ^ 2 + (|x₀| + 1) ^ μ) * B ^ k := by
            rw [mul_div_cancel_left₀ _ hden_pos.ne']
        _ ≤ M * B ^ 2 * B ^ k := by gcongr
        _ = M * B ^ (k + 2) := by rw [pow_add, mul_assoc]; ring

/-! ### 3. Local Holomorphic Solution on a Disk and Real-Line Agreement -/

/-- Majorant convergence radius $r = (2 B)^{-1}$ for the local Taylor series of
$\mathrm{P}_{\mathrm{II}}(\mu)$ at $(x_0, y_0, dy_0)$. -/
@[nolint defsWithUnderscore]
noncomputable def painleveTaylorRadius (μ : ℕ) (x₀ y₀ dy₀ : ℝ) : ℝ :=
  1 / (2 * ((max 1 (max |y₀| |dy₀|)) ^ 2 + (|x₀| + 1) ^ μ + 1))

theorem painleveTaylorRadius_def :
    painleveTaylorRadius = fun (μ : ℕ) (x₀ y₀ dy₀ : ℝ) ↦
      1 / (2 * ((max 1 (max |y₀| |dy₀|)) ^ 2 + (|x₀| + 1) ^ μ + 1)) := by rfl

@[simp] theorem painleveTaylorRadius_apply (μ : ℕ) (x₀ y₀ dy₀ : ℝ) :
    painleveTaylorRadius μ x₀ y₀ dy₀ =
      1 / (2 * ((max 1 (max |y₀| |dy₀|)) ^ 2 + (|x₀| + 1) ^ μ + 1)) := by rfl

theorem painleveTaylorRadius_pos (μ : ℕ) (x₀ y₀ dy₀ : ℝ) :
    0 < painleveTaylorRadius μ x₀ y₀ dy₀ := by
  rw [painleveTaylorRadius_apply]; positivity

/-- Local Taylor series solution of $\mathrm{P}_{\mathrm{II}}(\mu)$ centered at $x_0$ with
initial values $y(x_0) = y_0$ and $y'(x_0) = dy_0$. -/
@[nolint defsWithUnderscore]
noncomputable def painleveLocalTaylor (μ : ℕ) (x₀ y₀ dy₀ : ℝ) (z : ℂ) : ℂ :=
  ∑' n : ℕ, ((painleveTaylorCoeff μ x₀ y₀ dy₀ n : ℝ) : ℂ) * (z - (x₀ : ℂ)) ^ n

theorem painleveLocalTaylor_def (μ : ℕ) (x₀ y₀ dy₀ : ℝ) :
    painleveLocalTaylor μ x₀ y₀ dy₀ = fun z ↦
      ∑' n : ℕ, ((painleveTaylorCoeff μ x₀ y₀ dy₀ n : ℝ) : ℂ) * (z - (x₀ : ℂ)) ^ n := by rfl

@[simp] theorem painleveLocalTaylor_apply (μ : ℕ) (x₀ y₀ dy₀ : ℝ) (z : ℂ) :
    painleveLocalTaylor μ x₀ y₀ dy₀ z =
      ∑' n : ℕ, ((painleveTaylorCoeff μ x₀ y₀ dy₀ n : ℝ) : ℂ) * (z - (x₀ : ℂ)) ^ n := by rfl

private lemma summable_norm_painleveLocalTaylor_term (μ : ℕ) (x₀ y₀ dy₀ : ℝ) {z : ℂ}
    (hz : z ∈ Metric.ball (x₀ : ℂ) (painleveTaylorRadius μ x₀ y₀ dy₀)) :
    Summable fun n : ℕ ↦ ‖((painleveTaylorCoeff μ x₀ y₀ dy₀ n : ℝ) : ℂ) * (z - (x₀ : ℂ)) ^ n‖ := by
  set M := max 1 (max |y₀| |dy₀|)
  set B := M ^ 2 + (|x₀| + 1) ^ μ + 1
  have hB1 : 1 ≤ B := by
    dsimp [B]
    have h1 : 1 ≤ M ^ 2 := one_le_pow₀ (le_max_left 1 _)
    have h2 : 0 ≤ (|x₀| + 1) ^ μ := by positivity
    linarith
  have hB_pos : 0 < B := zero_lt_one.trans_le hB1
  have hz_lt : ‖z - (x₀ : ℂ)‖ < 1 / (2 * B) := by
    simpa [Metric.mem_ball, dist_eq_norm, painleveTaylorRadius_apply, M, B] using hz
  refine Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun n ↦ ?_)
    (summable_geometric_two.mul_left M)
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, norm_pow]
  have hpow : ‖z - (x₀ : ℂ)‖ ^ n ≤ (1 / (2 * B)) ^ n :=
    pow_le_pow_left₀ (norm_nonneg _) hz_lt.le n
  calc |painleveTaylorCoeff μ x₀ y₀ dy₀ n| * ‖z - (x₀ : ℂ)‖ ^ n
      ≤ (M * B ^ n) * (1 / (2 * B)) ^ n :=
        mul_le_mul (painleveTaylorCoeff_bound μ x₀ y₀ dy₀ n) hpow (by positivity) (by positivity)
    _ = M * ((1 : ℝ) / 2) ^ n := by
        rw [div_pow, one_pow, mul_pow]
        field_simp [hB_pos.ne']
        rw [mul_assoc, ← mul_pow]; norm_num

private lemma hasDerivAt_painleveLocalTaylor (μ : ℕ) (x₀ y₀ dy₀ : ℝ) {z : ℂ}
    (hz : z ∈ Metric.ball (x₀ : ℂ) (painleveTaylorRadius μ x₀ y₀ dy₀)) :
    HasDerivAt (painleveLocalTaylor μ x₀ y₀ dy₀)
      (∑' n : ℕ, (((((n : ℝ) + 1) * painleveTaylorCoeff μ x₀ y₀ dy₀ (n + 1)) : ℝ) : ℂ) *
        (z - (x₀ : ℂ)) ^ n) z := by
  set r := painleveTaylorRadius μ x₀ y₀ dy₀
  set M := max 1 (max |y₀| |dy₀|)
  set B := M ^ 2 + (|x₀| + 1) ^ μ + 1
  have hr_pos : 0 < r := painleveTaylorRadius_pos μ x₀ y₀ dy₀
  have hB_pos : 0 < B := by
    dsimp [B]
    have h1 : 1 ≤ M ^ 2 := one_le_pow₀ (le_max_left 1 _)
    have h2 : 0 ≤ (|x₀| + 1) ^ μ := by positivity
    linarith
  set g : ℕ → ℂ → ℂ := fun n w ↦ ((painleveTaylorCoeff μ x₀ y₀ dy₀ n : ℝ) : ℂ) * (w - (x₀ : ℂ)) ^ n
  set g' : ℕ → ℂ → ℂ :=
    fun n w ↦ ((painleveTaylorCoeff μ x₀ y₀ dy₀ n : ℝ) : ℂ) * ((n : ℂ) * (w - (x₀ : ℂ)) ^ (n - 1))
  let u : ℕ → ℝ := fun n ↦
    match n with
    | 0 => 0
    | m + 1 => M * B * ((m : ℝ) + 1) * (1 / 2 : ℝ) ^ m
  have hu_shift : Summable fun m : ℕ ↦ M * B * ((m : ℝ) + 1) * (1 / 2 : ℝ) ^ m := by
    have h1 := summable_pow_mul_geometric_of_norm_lt_one (R := ℝ) 1 (r := 1 / 2) (by norm_num)
    have h_eq : (fun m : ℕ ↦ M * B * ((m : ℝ) + 1) * (1 / 2 : ℝ) ^ m) =
        fun m : ℕ ↦ M * B * ((m : ℝ) ^ 1 * (1 / 2 : ℝ) ^ m + (1 / 2 : ℝ) ^ m) := by
      ext m; ring
    rw [h_eq]
    exact (h1.add summable_geometric_two).mul_left (M * B)
  have hu : Summable u := (summable_nat_add_iff 1).mp hu_shift
  have hg : ∀ n w, w ∈ Metric.ball (x₀ : ℂ) r → HasDerivAt (g n) (g' n w) w := fun n w _ ↦
    ((((hasDerivAt_id w).sub_const (x₀ : ℂ)).pow n).const_mul
      ((painleveTaylorCoeff μ x₀ y₀ dy₀ n : ℝ) : ℂ)).congr_deriv
      (by dsimp [g']; ring)
  have hg' : ∀ n w, w ∈ Metric.ball (x₀ : ℂ) r → ‖g' n w‖ ≤ u n := fun n w hw ↦ by
    rcases n with _ | m
    · simp [g', u]
    · have hw_lt : ‖w - (x₀ : ℂ)‖ < 1 / (2 * B) := by
        simpa [Metric.mem_ball, dist_eq_norm, r, painleveTaylorRadius_apply, M, B] using hw
      dsimp only [g', u]
      rw [Nat.add_sub_cancel, norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs,
        show ((m + 1 : ℕ) : ℂ) = (((m : ℝ) + 1 : ℝ) : ℂ) by push_cast; ring,
        Complex.norm_real, Real.norm_of_nonneg (by positivity : (0 : ℝ) ≤ (m : ℝ) + 1), norm_pow]
      have hpow : ‖w - (x₀ : ℂ)‖ ^ m ≤ (1 / (2 * B)) ^ m :=
        pow_le_pow_left₀ (norm_nonneg _) hw_lt.le m
      calc |painleveTaylorCoeff μ x₀ y₀ dy₀ (m + 1)| * (((m : ℝ) + 1) * ‖w - (x₀ : ℂ)‖ ^ m)
          ≤ (M * B ^ (m + 1)) * (((m : ℝ) + 1) * (1 / (2 * B)) ^ m) :=
            mul_le_mul (painleveTaylorCoeff_bound μ x₀ y₀ dy₀ (m + 1))
              (mul_le_mul_of_nonneg_left hpow (by positivity)) (by positivity) (by positivity)
        _ = M * B * ((m : ℝ) + 1) * (1 / 2 : ℝ) ^ m := by
            rw [div_pow, one_pow, mul_pow, pow_succ]
            field_simp [hB_pos.ne']
            rw [mul_assoc, ← mul_pow]; norm_num
  have hg0 : Summable fun n ↦ g n (x₀ : ℂ) :=
    (summable_norm_painleveLocalTaylor_term μ x₀ y₀ dy₀ (Metric.mem_ball_self hr_pos)).of_norm
  have hderiv := hasDerivAt_tsum_of_isPreconnected hu Metric.isOpen_ball
    (convex_ball (x₀ : ℂ) r).isPreconnected hg hg' (Metric.mem_ball_self hr_pos) hg0 hz
  have hsum_g' : Summable fun n ↦ g' n z := Summable.of_norm_bounded hu fun n ↦ hg' n z hz
  rw [hsum_g'.tsum_eq_zero_add] at hderiv
  have hg'0 : g' 0 z = 0 := by simp [g']
  rw [hg'0, zero_add] at hderiv
  convert hderiv using 1
  · ext w; simp [painleveLocalTaylor_apply, g]
  · refine tsum_congr fun n ↦ ?_
    dsimp [g']; push_cast; ring

private lemma hasDerivAt_deriv_painleveLocalTaylor (μ : ℕ) (x₀ y₀ dy₀ : ℝ) {z : ℂ}
    (hz : z ∈ Metric.ball (x₀ : ℂ) (painleveTaylorRadius μ x₀ y₀ dy₀)) :
    HasDerivAt (deriv (painleveLocalTaylor μ x₀ y₀ dy₀))
      (∑' n : ℕ, (((((n : ℝ) + 2) * ((n : ℝ) + 1) *
        painleveTaylorCoeff μ x₀ y₀ dy₀ (n + 2)) : ℝ) : ℂ) * (z - (x₀ : ℂ)) ^ n) z := by
  set r := painleveTaylorRadius μ x₀ y₀ dy₀
  set M := max 1 (max |y₀| |dy₀|)
  set B := M ^ 2 + (|x₀| + 1) ^ μ + 1
  have hr_pos : 0 < r := painleveTaylorRadius_pos μ x₀ y₀ dy₀
  have hB_pos : 0 < B := by
    dsimp [B]
    have h1 : 1 ≤ M ^ 2 := one_le_pow₀ (le_max_left 1 _)
    have h2 : 0 ≤ (|x₀| + 1) ^ μ := by positivity
    linarith
  set g : ℕ → ℂ → ℂ := fun n w ↦
    (((((n : ℝ) + 1) * painleveTaylorCoeff μ x₀ y₀ dy₀ (n + 1)) : ℝ) : ℂ) * (w - (x₀ : ℂ)) ^ n
  set g' : ℕ → ℂ → ℂ := fun n w ↦
    (((((n : ℝ) + 1) * painleveTaylorCoeff μ x₀ y₀ dy₀ (n + 1)) : ℝ) : ℂ) *
      ((n : ℂ) * (w - (x₀ : ℂ)) ^ (n - 1))
  let u : ℕ → ℝ := fun n ↦
    match n with
    | 0 => 0
    | m + 1 => M * B ^ 2 * ((m : ℝ) + 2) * ((m : ℝ) + 1) * (1 / 2 : ℝ) ^ m
  have hu_shift : Summable fun m : ℕ ↦
      M * B ^ 2 * ((m : ℝ) + 2) * ((m : ℝ) + 1) * (1 / 2 : ℝ) ^ m := by
    have h2 := summable_pow_mul_geometric_of_norm_lt_one (R := ℝ) 2 (r := 1 / 2) (by norm_num)
    have h1 := summable_pow_mul_geometric_of_norm_lt_one (R := ℝ) 1 (r := 1 / 2) (by norm_num)
    have h_eq : (fun m : ℕ ↦ M * B ^ 2 * ((m : ℝ) + 2) * ((m : ℝ) + 1) * (1 / 2 : ℝ) ^ m) =
        fun m : ℕ ↦ M * B ^ 2 * ((m : ℝ) ^ 2 * (1 / 2 : ℝ) ^ m +
          3 * ((m : ℝ) ^ 1 * (1 / 2 : ℝ) ^ m) + 2 * (1 / 2 : ℝ) ^ m) := by
      ext m; ring
    rw [h_eq]
    exact (((h2.add (h1.mul_left 3)).add (summable_geometric_two.mul_left 2)).mul_left (M * B ^ 2))
  have hu : Summable u := (summable_nat_add_iff 1).mp hu_shift
  have hg : ∀ n w, w ∈ Metric.ball (x₀ : ℂ) r → HasDerivAt (g n) (g' n w) w := fun n w _ ↦
    ((((hasDerivAt_id w).sub_const (x₀ : ℂ)).pow n).const_mul
      (((((n : ℝ) + 1) * painleveTaylorCoeff μ x₀ y₀ dy₀ (n + 1)) : ℝ) : ℂ)).congr_deriv
      (by dsimp [g']; ring)
  have hg' : ∀ n w, w ∈ Metric.ball (x₀ : ℂ) r → ‖g' n w‖ ≤ u n := fun n w hw ↦ by
    rcases n with _ | m
    · simp [g', u]
    · have hw_lt : ‖w - (x₀ : ℂ)‖ < 1 / (2 * B) := by
        simpa [Metric.mem_ball, dist_eq_norm, r, painleveTaylorRadius_apply, M, B] using hw
      dsimp only [g', u]
      rw [Nat.add_sub_cancel, norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_mul,
        abs_of_nonneg (by positivity : (0 : ℝ) ≤ ((m + 1 : ℕ) : ℝ) + 1),
        show ((m + 1 : ℕ) : ℂ) = (((m : ℝ) + 1 : ℝ) : ℂ) by push_cast; ring,
        Complex.norm_real, Real.norm_of_nonneg (by positivity : (0 : ℝ) ≤ (m : ℝ) + 1), norm_pow]
      have hpow : ‖w - (x₀ : ℂ)‖ ^ m ≤ (1 / (2 * B)) ^ m :=
        pow_le_pow_left₀ (norm_nonneg _) hw_lt.le m
      have hcast : ((m + 1 : ℕ) : ℝ) + 1 = (m : ℝ) + 2 := by push_cast; ring
      rw [hcast]
      calc ((m : ℝ) + 2) * |painleveTaylorCoeff μ x₀ y₀ dy₀ (m + 2)| *
              (((m : ℝ) + 1) * ‖w - (x₀ : ℂ)‖ ^ m)
          ≤ ((m : ℝ) + 2) * (M * B ^ (m + 2)) * (((m : ℝ) + 1) * (1 / (2 * B)) ^ m) :=
            mul_le_mul (mul_le_mul_of_nonneg_left (painleveTaylorCoeff_bound μ x₀ y₀ dy₀ (m + 2))
              (by positivity)) (mul_le_mul_of_nonneg_left hpow (by positivity))
              (by positivity) (by positivity)
        _ = M * B ^ 2 * ((m : ℝ) + 2) * ((m : ℝ) + 1) * (1 / 2 : ℝ) ^ m := by
            rw [div_pow, one_pow, mul_pow, pow_add]
            field_simp [hB_pos.ne']
            rw [mul_assoc, ← mul_pow]; norm_num
  have hg0 : Summable fun n ↦ g n (x₀ : ℂ) := by
    refine summable_of_ne_finset_zero (s := {0}) fun n hn ↦ ?_
    rw [Finset.mem_singleton] at hn
    simp [g, zero_pow hn]
  have hderiv := hasDerivAt_tsum_of_isPreconnected hu Metric.isOpen_ball
    (convex_ball (x₀ : ℂ) r).isPreconnected hg hg' (Metric.mem_ball_self hr_pos) hg0 hz
  have hsum_g' : Summable fun n ↦ g' n z := Summable.of_norm_bounded hu fun n ↦ hg' n z hz
  rw [hsum_g'.tsum_eq_zero_add] at hderiv
  have hg'0 : g' 0 z = 0 := by simp [g']
  rw [hg'0, zero_add] at hderiv
  have hev : deriv (painleveLocalTaylor μ x₀ y₀ dy₀) =ᶠ[𝓝 z] fun w ↦ ∑' n : ℕ, g n w := by
    filter_upwards [Metric.isOpen_ball.mem_nhds hz] with w hw
    exact (hasDerivAt_painleveLocalTaylor μ x₀ y₀ dy₀ hw).deriv
  refine (hderiv.congr_of_eventuallyEq hev).congr_deriv ?_
  refine tsum_congr fun n ↦ ?_
  dsimp [g']; push_cast; ring

/-- `painleveLocalTaylor` solves $\mathrm{P}_{\mathrm{II}}(\mu)$ holomorphically on the open disk
centered at $x_0$ of radius `painleveTaylorRadius μ x₀ y₀ dy₀`. -/
theorem isComplexPainleveIIMuOn_painleveLocalTaylor (μ : ℕ) (x₀ y₀ dy₀ : ℝ) :
    IsComplexPainleveIIMuOn μ (painleveLocalTaylor μ x₀ y₀ dy₀)
      (Metric.ball (x₀ : ℂ) (painleveTaylorRadius μ x₀ y₀ dy₀)) := by
  rw [isComplexPainleveIIMuOn_iff]
  refine ⟨Metric.isOpen_ball, fun z hz ↦
    (hasDerivAt_painleveLocalTaylor μ x₀ y₀ dy₀ hz).differentiableAt.differentiableWithinAt,
    fun z hz ↦ ?_⟩
  rw [(hasDerivAt_deriv_painleveLocalTaylor μ x₀ y₀ dy₀ hz).deriv]
  set w : ℂ := z - (x₀ : ℂ)
  set c := painleveTaylorCoeff μ x₀ y₀ dy₀
  set f : ℕ → ℂ := fun n ↦ ((c n : ℝ) : ℂ) * w ^ n
  have hf_norm : Summable fun n ↦ ‖f n‖ :=
    summable_norm_painleveLocalTaylor_term μ x₀ y₀ dy₀ hz
  set f₂ : ℕ → ℂ := fun k ↦ ∑ j ∈ Finset.range (k + 1), f j * f (k - j)
  have hf₂_norm : Summable fun k ↦ ‖f₂ k‖ :=
    summable_norm_sum_mul_range_of_summable_norm hf_norm hf_norm
  have hY_sum : painleveLocalTaylor μ x₀ y₀ dy₀ z = ∑' n : ℕ, f n := by
    rw [painleveLocalTaylor_apply]
  have hY_sq : painleveLocalTaylor μ x₀ y₀ dy₀ z * painleveLocalTaylor μ x₀ y₀ dy₀ z =
      ∑' k : ℕ, f₂ k := by
    rw [hY_sum, tsum_mul_tsum_eq_tsum_sum_range_of_summable_norm hf_norm hf_norm]
  have hcubic_inner : ∀ n : ℕ, ∑ i ∈ Finset.range (n + 1), f i * f₂ (n - i) =
      (∑ i ∈ Finset.range (n + 1), ∑ j ∈ Finset.range (n - i + 1),
        ((c i * c j * c (n - i - j) : ℝ) : ℂ)) * w ^ n := fun n ↦ by
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    have hi' := Finset.mem_range.mp hi
    dsimp only [f₂]; rw [Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    have hj' := Finset.mem_range.mp hj
    have hidx : i + j + (n - i - j) = n := by omega
    dsimp only [f]
    calc ((c i : ℝ) : ℂ) * w ^ i * (((c j : ℝ) : ℂ) * w ^ j *
          (((c (n - i - j) : ℝ) : ℂ) * w ^ (n - i - j)))
        = ((c i * c j * c (n - i - j) : ℝ) : ℂ) * (w ^ i * w ^ j * w ^ (n - i - j)) := by
            push_cast; ring
      _ = ((c i * c j * c (n - i - j) : ℝ) : ℂ) * w ^ n := by
            rw [← pow_add, ← pow_add, hidx]
  have hY_cube : painleveLocalTaylor μ x₀ y₀ dy₀ z ^ 3 =
      ∑' n : ℕ, (∑ i ∈ Finset.range (n + 1), ∑ j ∈ Finset.range (n - i + 1),
        ((c i * c j * c (n - i - j) : ℝ) : ℂ)) * w ^ n := by
    rw [pow_three, hY_sq, hY_sum,
      tsum_mul_tsum_eq_tsum_sum_range_of_summable_norm hf_norm hf₂_norm]
    exact tsum_congr hcubic_inner
  have hcubic_sum : Summable fun n : ℕ ↦
      2 * (∑ i ∈ Finset.range (n + 1), ∑ j ∈ Finset.range (n - i + 1),
        ((c i * c j * c (n - i - j) : ℝ) : ℂ)) * w ^ n := by
    have hs := (summable_norm_sum_mul_range_of_summable_norm hf_norm hf₂_norm).of_norm.mul_left 2
    refine hs.congr fun n ↦ ?_
    rw [hcubic_inner n]; ring
  set a : ℕ → ℂ := fun m ↦
    if m ≤ μ then (((μ.choose m : ℝ) * x₀ ^ (μ - m) : ℝ) : ℂ) * w ^ m else 0
  have ha_norm : Summable fun m ↦ ‖a m‖ := by
    refine summable_of_ne_finset_zero (s := Finset.range (μ + 1)) fun m hm ↦ ?_
    rw [Finset.mem_range, not_lt] at hm
    simp [a, Nat.not_le.mpr hm]
  have hz_pow : z ^ μ = ∑' m : ℕ, a m := by
    have ha_sum : ∑' m : ℕ, a m = ∑ m ∈ Finset.range (μ + 1), a m := by
      refine tsum_eq_sum fun m hm ↦ ?_
      rw [Finset.mem_range, not_lt] at hm
      simp [a, Nat.not_le.mpr hm]
    rw [ha_sum, show z = w + (x₀ : ℂ) by dsimp [w]; ring, add_pow]
    refine Finset.sum_congr rfl fun m hm ↦ ?_
    have hmμ : m ≤ μ := Nat.lt_succ_iff.mp (Finset.mem_range.mp hm)
    simp only [a, ite_eq_left_iff.mpr fun h ↦ absurd hmμ h]
    push_cast; ring
  have hlin_inner : ∀ n : ℕ, ∑ m ∈ Finset.range (n + 1), a m * f (n - m) =
      (∑ m ∈ Finset.range (min n μ + 1),
        (((μ.choose m : ℝ) * x₀ ^ (μ - m) * c (n - m) : ℝ) : ℂ)) * w ^ n := fun n ↦ by
    rw [Finset.sum_mul]
    have hsub : Finset.range (min n μ + 1) ⊆ Finset.range (n + 1) :=
      Finset.range_mono (by omega)
    rw [← Finset.sum_subset hsub fun m hm hnot ↦ ?_]
    · refine Finset.sum_congr rfl fun m hm ↦ ?_
      have hm' := Finset.mem_range.mp hm
      have hmn : m ≤ n := by omega
      have hmμ : m ≤ μ := by omega
      simp only [a, ite_eq_left_iff.mpr fun h ↦ absurd hmμ h, f]
      calc (((μ.choose m : ℝ) * x₀ ^ (μ - m) : ℝ) : ℂ) * w ^ m *
            (((c (n - m) : ℝ) : ℂ) * w ^ (n - m))
          = (((μ.choose m : ℝ) * x₀ ^ (μ - m) * c (n - m) : ℝ) : ℂ) *
              (w ^ m * w ^ (n - m)) := by push_cast; ring
        _ = (((μ.choose m : ℝ) * x₀ ^ (μ - m) * c (n - m) : ℝ) : ℂ) * w ^ n := by
              rw [← pow_add, Nat.add_sub_cancel' hmn]
    · have hm1 := Finset.mem_range.mp hm
      rw [Finset.mem_range, not_lt] at hnot
      have hmμ : ¬ (m ≤ μ) := by omega
      simp [a, hmμ]
  have hlin_eq : z ^ μ * painleveLocalTaylor μ x₀ y₀ dy₀ z =
      ∑' n : ℕ, (∑ m ∈ Finset.range (min n μ + 1),
        (((μ.choose m : ℝ) * x₀ ^ (μ - m) * c (n - m) : ℝ) : ℂ)) * w ^ n := by
    rw [hz_pow, hY_sum, tsum_mul_tsum_eq_tsum_sum_range_of_summable_norm ha_norm hf_norm]
    exact tsum_congr hlin_inner
  have hlin_sum : Summable fun n : ℕ ↦ (∑ m ∈ Finset.range (min n μ + 1),
      (((μ.choose m : ℝ) * x₀ ^ (μ - m) * c (n - m) : ℝ) : ℂ)) * w ^ n :=
    ((summable_norm_sum_mul_range_of_summable_norm ha_norm hf_norm).of_norm).congr
      fun n ↦ hlin_inner n
  rw [hY_cube, ← tsum_mul_left, hlin_eq]
  have hmul2 : (∑' n : ℕ, 2 * ((∑ i ∈ Finset.range (n + 1), ∑ j ∈ Finset.range (n - i + 1),
      ((c i * c j * c (n - i - j) : ℝ) : ℂ)) * w ^ n)) =
      ∑' n : ℕ, 2 * (∑ i ∈ Finset.range (n + 1), ∑ j ∈ Finset.range (n - i + 1),
        ((c i * c j * c (n - i - j) : ℝ) : ℂ)) * w ^ n :=
    tsum_congr fun n ↦ by ring
  rw [hmul2, ← hcubic_sum.tsum_add hlin_sum]
  refine tsum_congr fun n ↦ ?_
  have hrec : (((n : ℝ) + 2) * ((n : ℝ) + 1) * c (n + 2)) =
      2 * ∑ i ∈ Finset.range (n + 1), ∑ j ∈ Finset.range (n - i + 1),
        c i * c j * c (n - i - j) +
      ∑ m ∈ Finset.range (min n μ + 1), (μ.choose m : ℝ) * x₀ ^ (μ - m) * c (n - m) := by
    dsimp [c]; rw [painleveTaylorCoeff_succ_succ, mul_div_cancel₀ _ (by positivity)]
  calc (((((n : ℝ) + 2) * ((n : ℝ) + 1) * c (n + 2) : ℝ) : ℂ)) * w ^ n
      = ((2 * ∑ i ∈ Finset.range (n + 1), ∑ j ∈ Finset.range (n - i + 1),
            c i * c j * c (n - i - j) +
          ∑ m ∈ Finset.range (min n μ + 1),
            (μ.choose m : ℝ) * x₀ ^ (μ - m) * c (n - m) : ℝ) : ℂ) * w ^ n := by rw [hrec]
    _ = 2 * (∑ i ∈ Finset.range (n + 1), ∑ j ∈ Finset.range (n - i + 1),
            ((c i * c j * c (n - i - j) : ℝ) : ℂ)) * w ^ n +
          (∑ m ∈ Finset.range (min n μ + 1),
            (((μ.choose m : ℝ) * x₀ ^ (μ - m) * c (n - m) : ℝ) : ℂ)) * w ^ n := by
        push_cast; ring

private lemma ofReal_mem_ball_of_mem_Ioo {x₀ r t : ℝ} (ht : t ∈ Set.Ioo (x₀ - r) (x₀ + r)) :
    (t : ℂ) ∈ Metric.ball (x₀ : ℂ) r := by
  rw [Metric.mem_ball, dist_eq_norm, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs,
    abs_sub_lt_iff]
  exact ⟨by linarith [ht.2], by linarith [ht.1]⟩

/-- On the real interval `(x₀ - r, x₀ + r)`, `painleveLocalTaylor` is purely real-valued. -/
theorem painleveLocalTaylor_ofReal_im (μ : ℕ) (x₀ y₀ dy₀ : ℝ) {t : ℝ}
    (ht : t ∈ Set.Ioo (x₀ - painleveTaylorRadius μ x₀ y₀ dy₀)
      (x₀ + painleveTaylorRadius μ x₀ y₀ dy₀)) :
    (painleveLocalTaylor μ x₀ y₀ dy₀ (t : ℂ)).im = 0 := by
  have htB : (t : ℂ) ∈ Metric.ball (x₀ : ℂ) (painleveTaylorRadius μ x₀ y₀ dy₀) :=
    ofReal_mem_ball_of_mem_Ioo ht
  have hs_norm : Summable fun n : ℕ ↦ ‖painleveTaylorCoeff μ x₀ y₀ dy₀ n * (t - x₀) ^ n‖ := by
    simpa [← Complex.ofReal_sub, ← Complex.ofReal_pow, ← Complex.ofReal_mul] using
      summable_norm_painleveLocalTaylor_term μ x₀ y₀ dy₀ htB
  have hmap := (Complex.ofRealCLM.map_tsum hs_norm.of_norm).symm
  simp only [Complex.ofRealCLM_apply] at hmap
  have hsum : painleveLocalTaylor μ x₀ y₀ dy₀ (t : ℂ) =
      ((∑' n : ℕ, painleveTaylorCoeff μ x₀ y₀ dy₀ n * (t - x₀) ^ n : ℝ) : ℂ) := by
    rw [painleveLocalTaylor_apply, ← hmap]
    refine tsum_congr fun n ↦ ?_
    push_cast; rfl
  rw [hsum, Complex.ofReal_im]

private lemma isRealPainleveIIMuOn_painleveLocalTaylor_re (μ : ℕ) (x₀ y₀ dy₀ : ℝ) :
    IsRealPainleveIIMuOn μ (fun t : ℝ ↦ (painleveLocalTaylor μ x₀ y₀ dy₀ (t : ℂ)).re)
      (Set.Ioo (x₀ - painleveTaylorRadius μ x₀ y₀ dy₀)
        (x₀ + painleveTaylorRadius μ x₀ y₀ dy₀)) := by
  set r := painleveTaylorRadius μ x₀ y₀ dy₀
  set Y := painleveLocalTaylor μ x₀ y₀ dy₀
  set φ : ℝ → ℝ := fun t ↦ (Y (t : ℂ)).re
  obtain ⟨_, hdiff, hode⟩ :=
    (isComplexPainleveIIMuOn_iff _ _ _).mp
      (isComplexPainleveIIMuOn_painleveLocalTaylor μ x₀ y₀ dy₀)
  have hana : AnalyticOnNhd ℂ Y (Metric.ball (x₀ : ℂ) r) :=
    hdiff.analyticOnNhd Metric.isOpen_ball
  have hdiff1 : DifferentiableOn ℂ (deriv Y) (Metric.ball (x₀ : ℂ) r) :=
    hdiff.deriv Metric.isOpen_ball
  rw [isRealPainleveIIMuOn_iff]
  refine ⟨isOpen_Ioo, fun t ht ↦ ?_, fun t ht ↦ ?_⟩
  · have htB := ofReal_mem_ball_of_mem_Ioo ht
    exact ((hana (t : ℂ) htB).contDiffAt.real_of_complex.of_le le_top).contDiffWithinAt
  · have htB := ofReal_mem_ball_of_mem_Ioo ht
    have hderiv_at : ∀ s ∈ Set.Ioo (x₀ - r) (x₀ + r),
        deriv φ s = (deriv Y (s : ℂ)).re := fun s hs ↦ by
      have hsB := ofReal_mem_ball_of_mem_Ioo hs
      exact ((hdiff _ hsB).differentiableAt
        (Metric.isOpen_ball.mem_nhds hsB)).hasDerivAt.real_of_complex.deriv
    have hev : deriv φ =ᶠ[𝓝 t] fun s : ℝ ↦ (deriv Y (s : ℂ)).re := by
      filter_upwards [isOpen_Ioo.mem_nhds ht] with s hs using hderiv_at s hs
    have hd2 : HasDerivAt (fun s : ℝ ↦ (deriv Y (s : ℂ)).re)
        (deriv (deriv Y) (t : ℂ)).re t :=
      ((hdiff1 _ htB).differentiableAt
        (Metric.isOpen_ball.mem_nhds htB)).hasDerivAt.real_of_complex
    rw [hev.deriv_eq, hd2.deriv, hode (t : ℂ) htB]
    have him : (Y (t : ℂ)).im = 0 := painleveLocalTaylor_ofReal_im μ x₀ y₀ dy₀ ht
    have hY_eq : painleveLocalTaylor μ x₀ y₀ dy₀ (t : ℂ) = (φ t : ℂ) := Complex.ext rfl him
    rw [hY_eq, show 2 * (φ t : ℂ) ^ 3 + (t : ℂ) ^ μ * (φ t : ℂ) =
        ((2 * φ t ^ 3 + t ^ μ * φ t : ℝ) : ℂ) by push_cast; ring, Complex.ofReal_re]

/-- On the real interval `(x₀ - r, x₀ + r)`, `painleveLocalTaylor` agrees with any global real
solution `y` of $\mathrm{P}_{\mathrm{II}}(\mu)$ having initial data `y x₀` and `deriv y x₀`. -/
theorem painleveLocalTaylor_eq_of_isRealPainleveIIMu {μ : ℕ} {y : ℝ → ℝ}
    (hy : IsRealPainleveIIMu μ y) (x₀ : ℝ) {t : ℝ}
    (ht : t ∈ Set.Ioo (x₀ - painleveTaylorRadius μ x₀ (y x₀) (deriv y x₀))
      (x₀ + painleveTaylorRadius μ x₀ (y x₀) (deriv y x₀))) :
    painleveLocalTaylor μ x₀ (y x₀) (deriv y x₀) (t : ℂ) = (y t : ℂ) := by
  set r := painleveTaylorRadius μ x₀ (y x₀) (deriv y x₀)
  set Y := painleveLocalTaylor μ x₀ (y x₀) (deriv y x₀)
  set φ : ℝ → ℝ := fun s ↦ (Y (s : ℂ)).re
  have hr_pos : 0 < r := painleveTaylorRadius_pos μ x₀ (y x₀) (deriv y x₀)
  have hx₀_Ioo : x₀ ∈ Set.Ioo (x₀ - r) (x₀ + r) := ⟨by linarith, by linarith⟩
  have hY_at : Y (x₀ : ℂ) = (y x₀ : ℂ) := by
    dsimp only [Y]
    rw [painleveLocalTaylor_apply, tsum_eq_single 0]
    · simp
    · intro n hn; simp [zero_pow hn]
  have hφ_at : φ x₀ = y x₀ := by dsimp [φ]; rw [hY_at, Complex.ofReal_re]
  have hdY_at : deriv Y (x₀ : ℂ) = ((deriv y x₀ : ℝ) : ℂ) := by
    rw [(hasDerivAt_painleveLocalTaylor μ x₀ (y x₀) (deriv y x₀)
      (Metric.mem_ball_self hr_pos)).deriv, tsum_eq_single 0]
    · simp
    · intro n hn; simp [zero_pow hn]
  have hdiffY :=
    ((isComplexPainleveIIMuOn_iff _ _ _).mp
      (isComplexPainleveIIMuOn_painleveLocalTaylor μ x₀ (y x₀) (deriv y x₀))).2.1
  have hdφ_at : deriv φ x₀ = deriv y x₀ := by
    have hx₀B : (x₀ : ℂ) ∈ Metric.ball (x₀ : ℂ) r := Metric.mem_ball_self hr_pos
    have h := ((hdiffY _ hx₀B).differentiableAt
      (Metric.isOpen_ball.mem_nhds hx₀B)).hasDerivAt.real_of_complex.deriv
    change deriv φ x₀ = (deriv Y (x₀ : ℂ)).re at h
    rw [h, hdY_at, Complex.ofReal_re]
  have heq := eqOn_Ioo_of_isRealPainleveIIMuOn_eq_at
    (isRealPainleveIIMuOn_painleveLocalTaylor_re μ x₀ (y x₀) (deriv y x₀))
    (hy.isRealPainleveIIMuOn isOpen_Ioo) hx₀_Ioo hφ_at hdφ_at ht
  have him : (Y (t : ℂ)).im = 0 := painleveLocalTaylor_ofReal_im μ x₀ (y x₀) (deriv y x₀) ht
  exact Complex.ext heq him

/-! ### 4. Analytic Gluing onto an Open Connected Neighborhood of $\mathbb{R}$ -/

private lemma isComplexPainleveIIMuOn_of_local {μ : ℕ} {Y : ℂ → ℂ} {U : Set ℂ} (hU : IsOpen U)
    (hloc : ∀ z ∈ U, ∃ (y : ℂ → ℂ) (V : Set ℂ),
      IsComplexPainleveIIMuOn μ y V ∧ z ∈ V ∧ Y =ᶠ[𝓝 z] y) :
    IsComplexPainleveIIMuOn μ Y U := by
  rw [isComplexPainleveIIMuOn_iff]
  refine ⟨hU, fun z hz ↦ ?_, fun z hz ↦ ?_⟩
  · obtain ⟨y, V, hy, hzV, hev⟩ := hloc z hz
    rw [isComplexPainleveIIMuOn_iff] at hy
    have hy_at : DifferentiableAt ℂ y z :=
      (hy.2.1 _ hzV).differentiableAt (hy.1.mem_nhds hzV)
    exact (hy_at.congr_of_eventuallyEq hev).differentiableWithinAt
  · obtain ⟨y, V, hy, hzV, hev⟩ := hloc z hz
    rw [isComplexPainleveIIMuOn_iff] at hy
    rw [hev.deriv.deriv_eq, hy.2.2 z hzV, hev.eq_of_nhds]

private lemma local_painleve_overlap_eqOn {μ : ℕ} {y : ℝ → ℝ} (hy : IsRealPainleveIIMu μ y)
    (x₁ x₂ : ℝ) :
    Set.EqOn (painleveLocalTaylor μ x₁ (y x₁) (deriv y x₁))
      (painleveLocalTaylor μ x₂ (y x₂) (deriv y x₂))
      (Metric.ball (x₁ : ℂ) (painleveTaylorRadius μ x₁ (y x₁) (deriv y x₁)) ∩
        Metric.ball (x₂ : ℂ) (painleveTaylorRadius μ x₂ (y x₂) (deriv y x₂))) := by
  set r₁ := painleveTaylorRadius μ x₁ (y x₁) (deriv y x₁)
  set r₂ := painleveTaylorRadius μ x₂ (y x₂) (deriv y x₂)
  set Y₁ := painleveLocalTaylor μ x₁ (y x₁) (deriv y x₁)
  set Y₂ := painleveLocalTaylor μ x₂ (y x₂) (deriv y x₂)
  set B₁ := Metric.ball (x₁ : ℂ) r₁
  set B₂ := Metric.ball (x₂ : ℂ) r₂
  by_cases hne : (B₁ ∩ B₂).Nonempty
  · obtain ⟨w, hw₁, hw₂⟩ := hne
    have hdist : |x₁ - x₂| < r₁ + r₂ := by
      have hw₁' : ‖(x₁ : ℂ) - w‖ < r₁ := by
        rw [norm_sub_rev]
        simpa [B₁, Metric.mem_ball, dist_eq_norm] using hw₁
      have hw₂' : ‖w - (x₂ : ℂ)‖ < r₂ := by
        simpa [B₂, Metric.mem_ball, dist_eq_norm] using hw₂
      calc |x₁ - x₂| = ‖((x₁ - x₂ : ℝ) : ℂ)‖ := by rw [Complex.norm_real, Real.norm_eq_abs]
        _ = ‖(x₁ : ℂ) - (x₂ : ℂ)‖ := by rw [Complex.ofReal_sub]
        _ = ‖((x₁ : ℂ) - w) + (w - (x₂ : ℂ))‖ := by ring_nf
        _ ≤ ‖(x₁ : ℂ) - w‖ + ‖w - (x₂ : ℂ)‖ := norm_add_le _ _
        _ < r₁ + r₂ := add_lt_add hw₁' hw₂'
    have hr₁ : 0 < r₁ := painleveTaylorRadius_pos μ x₁ (y x₁) (deriv y x₁)
    have hr₂ : 0 < r₂ := painleveTaylorRadius_pos μ x₂ (y x₂) (deriv y x₂)
    set a := max (x₁ - r₁) (x₂ - r₂)
    set b := min (x₁ + r₁) (x₂ + r₂)
    have hab : a < b := by
      rcases abs_lt.mp hdist with ⟨hlo, hhi⟩
      exact max_lt (lt_min (by linarith) (by linarith)) (lt_min (by linarith) (by linarith))
    set m := (a + b) / 2
    have hm_ab : m ∈ Set.Ioo a b := ⟨by dsimp [m]; linarith, by dsimp [m]; linarith⟩
    have hIoo_sub₁ : Set.Ioo a b ⊆ Set.Ioo (x₁ - r₁) (x₁ + r₁) := fun t ht ↦
      ⟨lt_of_le_of_lt (le_max_left _ _) ht.1, lt_of_lt_of_le ht.2 (min_le_left _ _)⟩
    have hIoo_sub₂ : Set.Ioo a b ⊆ Set.Ioo (x₂ - r₂) (x₂ + r₂) := fun t ht ↦
      ⟨lt_of_le_of_lt (le_max_right _ _) ht.1, lt_of_lt_of_le ht.2 (min_le_right _ _)⟩
    have hm_B₁₂ : (m : ℂ) ∈ B₁ ∩ B₂ :=
      ⟨ofReal_mem_ball_of_mem_Ioo (hIoo_sub₁ hm_ab),
       ofReal_mem_ball_of_mem_Ioo (hIoo_sub₂ hm_ab)⟩
    have hfreq : ∃ᶠ z in 𝓝[≠] (m : ℂ), Y₁ z = Y₂ z := by
      have hlim : Tendsto (fun n : ℕ ↦ ((m + (b - m) / ((n : ℝ) + 2) : ℝ) : ℂ))
          atTop (𝓝[≠] (m : ℂ)) := by
        refine tendsto_nhdsWithin_iff.mpr
          ⟨Complex.continuous_ofReal.continuousAt.tendsto.comp ?_,
           Filter.Eventually.of_forall fun n ↦ ?_⟩
        · simpa using (tendsto_const_nhds (x := m)).add
            ((tendsto_one_div_add_atTop_nhds_zero_nat.comp (tendsto_add_atTop_nat 1)).const_mul
              (b - m) |>.congr fun n ↦ by
                simp only [Function.comp_apply]; push_cast; ring)
        · simp only [Set.mem_compl_iff, Set.mem_singleton_iff, Complex.ofReal_inj]
          have hpos : 0 < (b - m) / ((n : ℝ) + 2) :=
            div_pos (sub_pos.mpr hm_ab.2) (by positivity)
          linarith
      intro hne'
      obtain ⟨n, hn⟩ := (hlim.eventually hne').exists
      have hdiv_pos : 0 < (b - m) / ((n : ℝ) + 2) :=
        div_pos (sub_pos.mpr hm_ab.2) (by positivity)
      have hdiv_lt : (b - m) / ((n : ℝ) + 2) < b - m :=
        div_lt_self (sub_pos.mpr hm_ab.2) (by linarith [Nat.cast_nonneg (α := ℝ) n])
      have ht_ab : m + (b - m) / ((n : ℝ) + 2) ∈ Set.Ioo a b :=
        ⟨by linarith [hm_ab.1], by linarith⟩
      exact hn ((painleveLocalTaylor_eq_of_isRealPainleveIIMu hy x₁ (hIoo_sub₁ ht_ab)).trans
        (painleveLocalTaylor_eq_of_isRealPainleveIIMu hy x₂ (hIoo_sub₂ ht_ab)).symm)
    have hB_open : IsOpen (B₁ ∩ B₂) := Metric.isOpen_ball.inter Metric.isOpen_ball
    have hB_conn : IsPreconnected (B₁ ∩ B₂) :=
      ((convex_ball (x₁ : ℂ) r₁).inter (convex_ball (x₂ : ℂ) r₂)).isPreconnected
    have hdiff₁ := ((isComplexPainleveIIMuOn_iff _ _ _).mp
      (isComplexPainleveIIMuOn_painleveLocalTaylor μ x₁ (y x₁) (deriv y x₁))).2.1
    have hdiff₂ := ((isComplexPainleveIIMuOn_iff _ _ _).mp
      (isComplexPainleveIIMuOn_painleveLocalTaylor μ x₂ (y x₂) (deriv y x₂))).2.1
    have hana₁ : AnalyticOnNhd ℂ Y₁ (B₁ ∩ B₂) :=
      (hdiff₁.mono Set.inter_subset_left).analyticOnNhd hB_open
    have hana₂ : AnalyticOnNhd ℂ Y₂ (B₁ ∩ B₂) :=
      (hdiff₂.mono Set.inter_subset_right).analyticOnNhd hB_open
    exact hana₁.eqOn_of_preconnected_of_frequently_eq hana₂ hB_conn hm_B₁₂ hfreq
  · intro z hz; exact absurd ⟨z, hz⟩ hne

/-- Every global real $C^2$ solution of $\mathrm{P}_{\mathrm{II}}(\mu)$ admits a holomorphic
extension to an open connected complex neighborhood of $\mathbb{R}$. -/
theorem exists_holomorphic_extension_of_isRealPainleveIIMu {μ : ℕ} {y : ℝ → ℝ}
    (hy : IsRealPainleveIIMu μ y) :
    ∃ (U : Set ℂ) (Y : ℂ → ℂ),
      IsOpen U ∧ IsPreconnected U ∧ (∀ x : ℝ, (x : ℂ) ∈ U) ∧
        IsComplexPainleveIIMuOn μ Y U ∧ ∀ x : ℝ, Y (x : ℂ) = (y x : ℂ) := by
  classical
  let r : ℝ → ℝ := fun x₀ ↦ painleveTaylorRadius μ x₀ (y x₀) (deriv y x₀)
  let U : Set ℂ := ⋃ x₀ : ℝ, Metric.ball (x₀ : ℂ) (r x₀)
  have hr_pos : ∀ x₀ : ℝ, 0 < r x₀ := fun x₀ ↦
    painleveTaylorRadius_pos μ x₀ (y x₀) (deriv y x₀)
  have hU_open : IsOpen U := isOpen_iUnion fun _ ↦ Metric.isOpen_ball
  have hR_sub : ∀ x : ℝ, (x : ℂ) ∈ U := fun x ↦
    Set.mem_iUnion.mpr ⟨x, Metric.mem_ball_self (hr_pos x)⟩
  have hU_path : IsPathConnected U := by
    refine ⟨(0 : ℂ), hR_sub 0, fun {z} hz ↦ ?_⟩
    obtain ⟨x₀, hzx₀⟩ := Set.mem_iUnion.mp hz
    have hball_conn : IsPathConnected (Metric.ball (x₀ : ℂ) (r x₀)) :=
      (convex_ball (x₀ : ℂ) (r x₀)).isPathConnected ⟨(x₀ : ℂ), Metric.mem_ball_self (hr_pos x₀)⟩
    have hjoin₁ : JoinedIn U (x₀ : ℂ) z :=
      (hball_conn.joinedIn (x₀ : ℂ) (Metric.mem_ball_self (hr_pos x₀)) z hzx₀).mono
        (Set.subset_iUnion (fun x₀ : ℝ ↦ Metric.ball (x₀ : ℂ) (r x₀)) x₀)
    have hR_conn : IsPathConnected (Set.range Complex.ofReal) := by
      simpa only [Set.image_univ] using
        (convex_univ.isPathConnected ⟨(0 : ℝ), trivial⟩).image'
          Complex.continuous_ofReal.continuousOn
    have hjoin₀ : JoinedIn U (0 : ℂ) (x₀ : ℂ) :=
      (hR_conn.joinedIn (0 : ℂ) ⟨0, Complex.ofReal_zero⟩ (x₀ : ℂ) ⟨x₀, rfl⟩).mono
        (Set.range_subset_iff.mpr hR_sub)
    exact hjoin₀.trans hjoin₁
  let Y : ℂ → ℂ := fun z ↦
    if hz : z ∈ U then
      let x₀ := Classical.choose (Set.mem_iUnion.mp hz)
      painleveLocalTaylor μ x₀ (y x₀) (deriv y x₀) z
    else 0
  have hY_eq_ball : ∀ x₀ : ℝ,
      Set.EqOn Y (painleveLocalTaylor μ x₀ (y x₀) (deriv y x₀)) (Metric.ball (x₀ : ℂ) (r x₀)) :=
    fun x₀ z hz ↦ by
      have hzU : z ∈ U := Set.mem_iUnion.mpr ⟨x₀, hz⟩
      dsimp only [Y]; split_ifs
      set x_pick := Classical.choose (Set.mem_iUnion.mp hzU)
      have hz_pick : z ∈ Metric.ball (x_pick : ℂ) (r x_pick) :=
        Classical.choose_spec (Set.mem_iUnion.mp hzU)
      exact local_painleve_overlap_eqOn hy x_pick x₀ ⟨hz_pick, hz⟩
  have hY_ode : IsComplexPainleveIIMuOn μ Y U := isComplexPainleveIIMuOn_of_local hU_open
    fun z hz ↦ by
      obtain ⟨x₀, hzx₀⟩ := Set.mem_iUnion.mp hz
      exact ⟨painleveLocalTaylor μ x₀ (y x₀) (deriv y x₀), Metric.ball (x₀ : ℂ) (r x₀),
        isComplexPainleveIIMuOn_painleveLocalTaylor μ x₀ (y x₀) (deriv y x₀), hzx₀,
        Filter.eventually_of_mem (Metric.isOpen_ball.mem_nhds hzx₀) fun _ ht ↦ hY_eq_ball x₀ ht⟩
  refine ⟨U, Y, hU_open, hU_path.isConnected.isPreconnected, hR_sub, hY_ode, fun x ↦ ?_⟩
  rw [hY_eq_ball x (Metric.mem_ball_self (hr_pos x))]
  exact painleveLocalTaylor_eq_of_isRealPainleveIIMu hy x
    ⟨by linarith [hr_pos x], by linarith [hr_pos x]⟩

/-- Every real-valued Hastings–McLeod-type solution of $\mathrm{P}_{\mathrm{II}}(\mu)$ extends
holomorphically to an open connected complex neighborhood of $\mathbb{R}$. -/
theorem exists_holomorphic_extension_of_isRealHastingsMcLeodType {μ : ℕ} {y : ℝ → ℝ}
    (hy : IsRealHastingsMcLeodType μ y) :
    ∃ (U : Set ℂ) (Y : ℂ → ℂ),
      IsOpen U ∧ IsPreconnected U ∧ (∀ x : ℝ, (x : ℂ) ∈ U) ∧
        IsComplexPainleveIIMuOn μ Y U ∧ ∀ x : ℝ, Y (x : ℂ) = (y x : ℂ) := by
  rw [isRealHastingsMcLeodType_iff, isHastingsMcLeodType_iff] at hy
  exact exists_holomorphic_extension_of_isRealPainleveIIMu
    ((isComplexLinePainleveIIMu_ofReal_iff μ y).mp hy.1)

end Papers.arxiv_2209_01523
