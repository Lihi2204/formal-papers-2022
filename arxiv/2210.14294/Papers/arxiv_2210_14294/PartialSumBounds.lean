module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Basem Aref Frasin, "Partial sums of
   generalized Rabotnov function", arXiv:2210.14294, https://arxiv.org/abs/2210.14294. Original
   paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2210_14294.Rabotnov

import Mathlib.Analysis.Complex.TaylorSeries
import Mathlib.Analysis.SpecialFunctions.Gamma.BohrMollerup

/-!
# Partial-Sum Lower Bounds and Univalence for the Normalized Generalized Rabotnov Function

Formalizes Lemmas 1.2–1.3, Theorems 2.1–2.3, and Remark 3.5 of Frasin
(`arXiv:2210.14294`, Sections 1–3):

1. **Gamma product inequality (Lemma 1.2, Eq. (5))**: for $\alpha \ge 0$, $\gamma \ge 1$, and
   $n \ge 1$, $(\gamma + \alpha)^{n-1} (n - 1)!\,\Gamma(\gamma + \alpha) \le
   \Gamma((\gamma + \alpha) n)$.
2. **Modulus bounds on $\mathbb{R}_{\alpha, \beta, \gamma}$, $\mathbb{R}'_{\alpha, \beta, \gamma}$,
   and $\mathbb{I}[\mathbb{R}_{\alpha, \beta, \gamma}]$ (Lemma 1.3)**: sharp geometric-series
   $\ell^1$ bounds on the open unit disc $\mathfrak{U} = B(0, 1)$.
3. **Partial-sum real-part lower bounds (Theorems 2.1–2.3)**: open-disc real-part lower bounds for
   the direct and reciprocal quotients of $\mathbb{R}_{\alpha, \beta, \gamma}$,
   $\mathbb{R}'_{\alpha, \beta, \gamma}$, and $\mathbb{I}[\mathbb{R}_{\alpha, \beta, \gamma}]$
   with their $m$-th partial sums, both in removable-singularity (`dslope`) form on $\mathfrak{U}$
   and as literal ratios on $\mathfrak{U} \setminus \{0\}$.
4. **Noshiro–Warschawski univalence (Remark 3.5)**: setting $m = 0$ in Theorem 2.2 gives
   $\mathrm{Re}\,\mathbb{R}'_{\alpha, \beta, \gamma}(z) > 0$ on $\mathfrak{U}$ and hence
   univalence $\mathbb{R}_{\alpha, \beta, \gamma} \in \mathcal{R} \subseteq \mathcal{S}$ for
   $\gamma + \alpha \ge 3|\beta|$.

## Main declarations

- `Papers.arxiv_2210_14294.mul_factorial_mul_Gamma_le_Gamma_mul`: Lemma 1.2.
- `Papers.arxiv_2210_14294.norm_normGenRabotnov_le`,
  `Papers.arxiv_2210_14294.norm_deriv_normGenRabotnov_le`,
  `Papers.arxiv_2210_14294.norm_alexanderTransform_normGenRabotnov_le`:
  Lemma 1.3.
- `Papers.arxiv_2210_14294.re_dslope_normGenRabotnov_div_partialSum_ge`,
  `Papers.arxiv_2210_14294.re_normGenRabotnov_div_partialSum_ge`,
  `Papers.arxiv_2210_14294.re_dslope_partialSum_div_normGenRabotnov_ge`,
  `Papers.arxiv_2210_14294.re_partialSum_div_normGenRabotnov_ge`: Theorem 2.1.
- `Papers.arxiv_2210_14294.re_deriv_normGenRabotnov_div_partialSum_ge`,
  `Papers.arxiv_2210_14294.re_deriv_partialSum_div_normGenRabotnov_ge`:
  Theorem 2.2.
- `Papers.arxiv_2210_14294.re_dslope_alexanderTransform_normGenRabotnov_div_partialSum_ge`,
  `Papers.arxiv_2210_14294.re_alexanderTransform_normGenRabotnov_div_partialSum_ge`,
  `Papers.arxiv_2210_14294.re_dslope_partialSum_div_alexanderTransform_normGenRabotnov_ge`,
  `Papers.arxiv_2210_14294.re_partialSum_div_alexanderTransform_normGenRabotnov_ge`:
  Theorem 2.3.
- `Papers.arxiv_2210_14294.re_deriv_normGenRabotnov_pos`,
  `Papers.arxiv_2210_14294.isNoshiroWarschawski_normGenRabotnov`,
  `Papers.arxiv_2210_14294.isSchlicht_normGenRabotnov`: Remark 3.5.

## Source correspondence

In `main.tex` (`arXiv:2210.14294`):

- Lemma 1.2 (`\label{lem1}`, Eq. (5) `\label{gt}`): `mul_factorial_mul_Gamma_le_Gamma_mul`,
  `mul_factorial_mul_Gamma_le_Gamma_mul_succ`.
- Lemma 1.3: `norm_normGenRabotnov_le`, `norm_deriv_normGenRabotnov_le`,
  `norm_alexanderTransform_normGenRabotnov_le`.
- Theorem 2.1 (`\label{th1}`, Eqs. (6)–(7)): `re_dslope_normGenRabotnov_div_partialSum_ge`,
  `re_normGenRabotnov_div_partialSum_ge`, `re_dslope_partialSum_div_normGenRabotnov_ge`,
  `re_partialSum_div_normGenRabotnov_ge`.
- Theorem 2.2 (`\label{th2}`, Eqs. (9)–(10)): `re_deriv_normGenRabotnov_div_partialSum_ge`,
  `re_deriv_partialSum_div_normGenRabotnov_ge`.
- Theorem 2.3 (`\label{th3}`, Eqs. (11)–(12)):
  `re_dslope_alexanderTransform_normGenRabotnov_div_partialSum_ge`,
  `re_alexanderTransform_normGenRabotnov_div_partialSum_ge`,
  `re_dslope_partialSum_div_alexanderTransform_normGenRabotnov_ge`,
  `re_partialSum_div_alexanderTransform_normGenRabotnov_ge`.
- Remark 3.5: `re_deriv_normGenRabotnov_pos`, `isNoshiroWarschawski_normGenRabotnov`,
  `isSchlicht_normGenRabotnov`.

## Formalization Notes

None in Sections 1–2 or Remark 3.5.
-/

public section

open Complex Filter MeasureTheory Metric Set Topology
open scoped Nat Real

namespace Papers.arxiv_2210_14294

/-! ### Private Combinatorial and Gamma Monotonicity Helpers -/

private lemma real_Gamma_le_Gamma_of_two_le {x y : ℝ} (hx : 2 ≤ x) (hxy : x ≤ y) :
    Real.Gamma x ≤ Real.Gamma y := by
  rcases eq_or_lt_of_le hxy with rfl | hlt
  · exact le_rfl
  · have hconv := Real.convexOn_log_Gamma
    have h1 : (1 : ℝ) ∈ Set.Ioi (0 : ℝ) := by norm_num
    have h2 : (2 : ℝ) ∈ Set.Ioi (0 : ℝ) := by norm_num
    have hy : y ∈ Set.Ioi (0 : ℝ) := Set.mem_Ioi.mpr (by linarith)
    have hslope12 : ((Real.log ∘ Real.Gamma) 2 - (Real.log ∘ Real.Gamma) 1) / (2 - 1) = 0 := by
      simp [Real.Gamma_one]
    have hlog_le : Real.log (Real.Gamma x) ≤ Real.log (Real.Gamma y) := by
      rcases eq_or_lt_of_le hx with rfl | hx2
      · have hsec := hconv.secant_mono_aux2 h1 hy (by norm_num : (1 : ℝ) < 2) hlt
        rw [hslope12] at hsec
        dsimp only [Function.comp_apply] at hsec
        rw [div_nonneg_iff] at hsec
        rcases hsec with ⟨hnum, _⟩ | ⟨_, hden⟩
        · simp only [Real.Gamma_one, Real.log_one, sub_zero] at hnum
          have h2eq : Real.log (Real.Gamma 2) = 0 := by simp
          linarith
        · linarith
      · have hx_mem : x ∈ Set.Ioi (0 : ℝ) := Set.mem_Ioi.mpr (by linarith)
        have h1x : (1 : ℝ) < x := by linarith
        have hsec1 := hconv.secant_mono_aux2 h1 hx_mem (by norm_num : (1 : ℝ) < 2) hx2
        rw [hslope12] at hsec1
        have hsec2 := hconv.secant_mono_aux2 h1 hy h1x hlt
        have hsec3 := hconv.secant_mono_aux3 h1 hy h1x hlt
        have hnonneg : 0 ≤ ((Real.log ∘ Real.Gamma) y - (Real.log ∘ Real.Gamma) x) / (y - x) :=
          hsec1.trans (hsec2.trans hsec3)
        dsimp only [Function.comp_apply] at hnonneg
        rw [div_nonneg_iff] at hnonneg
        rcases hnonneg with ⟨hnum, _⟩ | ⟨_, hden⟩
        · linarith
        · linarith
    exact (Real.log_le_log_iff (Real.Gamma_pos_of_pos (by linarith))
      (Real.Gamma_pos_of_pos (by linarith))).mp hlog_le

private lemma maclaurinPartialSum_id (m : ℕ) :
    Complex.maclaurinPartialSum (id : ℂ → ℂ) (m + 2) = id := by
  ext w
  rw [Complex.maclaurinPartialSum_apply, Finset.sum_range_succ', Finset.sum_range_succ']
  have hd1 : deriv (id : ℂ → ℂ) = fun _ ↦ 1 := funext deriv_id
  have hd2 : deriv (deriv (id : ℂ → ℂ)) = fun _ ↦ 0 := by
    rw [hd1]; ext x; exact deriv_const x (1 : ℂ)
  have h0_fn : ∀ k : ℕ, iteratedDeriv (k + 2) (id : ℂ → ℂ) = fun _ ↦ 0 := by
    intro k
    induction k with
    | zero => rw [iteratedDeriv_succ, iteratedDeriv_one, hd2]
    | succ k ih =>
      rw [Nat.succ_add, iteratedDeriv_succ, ih]
      ext x
      exact deriv_const x (0 : ℂ)
  simp [iteratedDeriv_one, hd1, h0_fn]

private lemma two_pow_le_factorial (n : ℕ) : 2 ^ n ≤ (n + 1).factorial := by
  induction n with
  | zero => norm_num
  | succ k ih =>
    rw [pow_succ', Nat.factorial_succ]
    have hk : 2 ≤ k + 2 := by omega
    exact Nat.mul_le_mul hk ih

private lemma succ_le_two_mul_factorial (n : ℕ) : n + 2 ≤ 2 * (n + 1).factorial := by
  induction n with
  | zero => norm_num
  | succ k ih =>
    rw [Nat.factorial_succ]
    have hk1 : 1 ≤ (k + 1).factorial := Nat.factorial_pos _
    nlinarith

private lemma taylor_coeff_alexanderTransform_norm (f : ℂ → ℂ)
    (hf : DifferentiableOn ℂ f (Metric.ball 0 1)) (hf0 : f 0 = 0) (n : ℕ) :
    ‖iteratedDeriv (n + 2) (Complex.alexanderTransform f) 0 / ((n + 2).factorial : ℂ)‖ =
      ‖iteratedDeriv (n + 2) f 0 / ((n + 2).factorial : ℂ)‖ / ((n + 2 : ℝ)) := by
  have heq : n + 2 = (n + 1) + 1 := by omega
  have hcast : (((n + 1 + 1 : ℕ) : ℝ)) = (n + 2 : ℝ) := by push_cast; ring
  rw [heq, Complex.iteratedDeriv_alexanderTransform_zero_div_factorial hf hf0 (n + 1),
    norm_div, Complex.norm_natCast, hcast]

/-! ### Lemma 1.2 (`\label{lem1}`, Eq. (5) `\label{gt}`) -/

/-- Shifted form of Lemma 1.2: for $\alpha \ge 0$, $\gamma \ge 1$,
and $k \in \mathbb{N}$,
$$(\gamma + \alpha)^k k!\,\Gamma(\gamma + \alpha) \le \Gamma((\gamma + \alpha)(k + 1)).$$ -/
theorem mul_factorial_mul_Gamma_le_Gamma_mul_succ {α γ : ℝ} (hα : 0 ≤ α) (hγ : 1 ≤ γ) (k : ℕ) :
    (γ + α) ^ k * (k.factorial : ℝ) * Real.Gamma (γ + α) ≤
      Real.Gamma ((γ + α) * ((k + 1 : ℕ) : ℝ)) := by
  have hs : 1 ≤ γ + α := by linarith
  have hs_pos : 0 < γ + α := by linarith
  induction k with
  | zero =>
    simp
  | succ m ih =>
    have hm1 : 0 < (γ + α) * ((m + 1 : ℕ) : ℝ) := by positivity
    have hstep1 : Real.Gamma ((γ + α) * ((m + 1 : ℕ) : ℝ) + 1) =
        ((γ + α) * ((m + 1 : ℕ) : ℝ)) * Real.Gamma ((γ + α) * ((m + 1 : ℕ) : ℝ)) :=
      Real.Gamma_add_one hm1.ne'
    have h2le : 2 ≤ (γ + α) * ((m + 1 : ℕ) : ℝ) + 1 := by
      have hm_ge : (1 : ℝ) ≤ ((m + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos m
      nlinarith
    have hxy : (γ + α) * ((m + 1 : ℕ) : ℝ) + 1 ≤ (γ + α) * ((m + 2 : ℕ) : ℝ) := by
      push_cast; nlinarith
    have hmono : Real.Gamma ((γ + α) * ((m + 1 : ℕ) : ℝ) + 1) ≤
        Real.Gamma ((γ + α) * ((m + 2 : ℕ) : ℝ)) :=
      real_Gamma_le_Gamma_of_two_le h2le hxy
    calc (γ + α) ^ (m + 1) * ((m + 1).factorial : ℝ) * Real.Gamma (γ + α)
        = ((γ + α) * ((m + 1 : ℕ) : ℝ)) *
            ((γ + α) ^ m * (m.factorial : ℝ) * Real.Gamma (γ + α)) := by
          rw [pow_succ', Nat.factorial_succ, Nat.cast_mul]; ring
      _ ≤ ((γ + α) * ((m + 1 : ℕ) : ℝ)) *
            Real.Gamma ((γ + α) * ((m + 1 : ℕ) : ℝ)) :=
          mul_le_mul_of_nonneg_left ih hm1.le
      _ = Real.Gamma ((γ + α) * ((m + 1 : ℕ) : ℝ) + 1) := hstep1.symm
      _ ≤ Real.Gamma ((γ + α) * ((m + 2 : ℕ) : ℝ)) := hmono

/-- **Lemma 1.2** (`\label{lem1}`, Eq. (5) `\label{gt}`): if $n \ge 1$ and
$\alpha \ge 0, \gamma \ge 1$, then
$$(\gamma + \alpha)^{n-1} (n - 1)!\,\Gamma(\gamma + \alpha) \le \Gamma((\gamma + \alpha) n).$$ -/
theorem mul_factorial_mul_Gamma_le_Gamma_mul {α γ : ℝ} (hα : 0 ≤ α) (hγ : 1 ≤ γ)
    {n : ℕ} (hn : 1 ≤ n) :
    (γ + α) ^ (n - 1) * ((n - 1).factorial : ℝ) * Real.Gamma (γ + α) ≤
      Real.Gamma ((γ + α) * (n : ℝ)) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hn
  simpa using mul_factorial_mul_Gamma_le_Gamma_mul_succ hα hγ k

/-- Coefficient norm bound from Lemma 1.2:
$\|A_{n+1}\| \le \frac{\|\beta\|^{n+1}}{(\gamma + \alpha)^{n+1} (n + 1)!}$. -/
theorem norm_normGenRabotnovCoeff_add_two_le {α γ : ℝ} (hα : 0 ≤ α) (hγ : 1 ≤ γ)
    (β : ℂ) (n : ℕ) :
    ‖normGenRabotnovCoeff (α : ℂ) β (γ : ℂ) (n + 2)‖ ≤
      ‖β‖ ^ (n + 1) / ((γ + α) ^ (n + 1) * ((n + 1).factorial : ℝ)) := by
  have hs : 0 < γ + α := by linarith
  have hG1 : 0 < Real.Gamma (γ + α) := Real.Gamma_pos_of_pos hs
  have hG2 : 0 < Real.Gamma ((γ + α) * ((n + 2 : ℕ) : ℝ)) := Real.Gamma_pos_of_pos (by positivity)
  have hlem := mul_factorial_mul_Gamma_le_Gamma_mul_succ hα hγ (n + 1)
  have hnormG1 : ‖Complex.Gamma ((γ : ℂ) + (α : ℂ))‖ = Real.Gamma (γ + α) := by
    have h : ((γ : ℂ) + (α : ℂ)) = (((γ + α : ℝ)) : ℂ) := by push_cast; rfl
    rw [h, Complex.Gamma_ofReal, Complex.norm_real, Real.norm_of_nonneg hG1.le]
  have hnormG2 : ‖Complex.Gamma (((γ : ℂ) + (α : ℂ)) * ((n + 2 : ℕ) : ℂ))‖ =
      Real.Gamma ((γ + α) * ((n + 2 : ℕ) : ℝ)) := by
    have h : ((γ : ℂ) + (α : ℂ)) * ((n + 2 : ℕ) : ℂ) =
        (((γ + α) * ((n + 2 : ℕ) : ℝ) : ℝ) : ℂ) := by push_cast; rfl
    rw [h, Complex.Gamma_ofReal, Complex.norm_real, Real.norm_of_nonneg hG2.le]
  rw [normGenRabotnovCoeff_add_two, norm_div, norm_mul, norm_pow, hnormG1, hnormG2]
  rw [div_le_div_iff₀ hG2 (by positivity)]
  calc ‖β‖ ^ (n + 1) * Real.Gamma (γ + α) * ((γ + α) ^ (n + 1) * ((n + 1).factorial : ℝ))
      = ‖β‖ ^ (n + 1) * ((γ + α) ^ (n + 1) * ((n + 1).factorial : ℝ) * Real.Gamma (γ + α)) := by
        ring
    _ ≤ ‖β‖ ^ (n + 1) * Real.Gamma ((γ + α) * ((n + 2 : ℕ) : ℝ)) :=
        mul_le_mul_of_nonneg_left hlem (by positivity)

/-! ### Lemma 1.3 -/

/-- Weighted $\ell^1$ coefficient bound used in Lemma 1.3(i) and Theorem 2.1:
for $\alpha \ge 0$, $\gamma \ge 1$, and $2(\gamma + \alpha) > \|\beta\|$,
$$(2(\gamma + \alpha) - \|\beta\|) \sum_{n=1}^{\infty} \|A_n\| \le 2\|\beta\|, \qquad
  1 + \sum_{n=1}^{\infty} \|A_n\| \le \frac{2(\gamma + \alpha) + \|\beta\|}
  {2(\gamma + \alpha) - \|\beta\|}.$$ -/
theorem summable_and_tsum_norm_coeff_le {α γ : ℝ} (hα : 0 ≤ α) (hγ : 1 ≤ γ)
    {β : ℂ} (hβ : ‖β‖ < 2 * (γ + α)) :
    Summable (fun n : ℕ ↦ ‖normGenRabotnovCoeff (α : ℂ) β (γ : ℂ) (n + 2)‖) ∧
      (2 * (γ + α) - ‖β‖) *
          (∑' n : ℕ, ‖normGenRabotnovCoeff (α : ℂ) β (γ : ℂ) (n + 2)‖) ≤ 2 * ‖β‖ ∧
      1 + (∑' n : ℕ, ‖normGenRabotnovCoeff (α : ℂ) β (γ : ℂ) (n + 2)‖) ≤
        (2 * (γ + α) + ‖β‖) / (2 * (γ + α) - ‖β‖) := by
  have hs : 0 < γ + α := by linarith
  set r : ℝ := ‖β‖ / (2 * (γ + α))
  have hr_nonneg : 0 ≤ r := by positivity
  have hr_lt : r < 1 := (div_lt_one (by positivity)).mpr hβ
  have hgeom : Summable fun n : ℕ ↦ (‖β‖ / (γ + α)) * r ^ n :=
    (summable_geometric_of_lt_one hr_nonneg hr_lt).mul_left _
  have hterm_le : ∀ n : ℕ,
      ‖normGenRabotnovCoeff (α : ℂ) β (γ : ℂ) (n + 2)‖ ≤ (‖β‖ / (γ + α)) * r ^ n := by
    intro n
    have h1 := norm_normGenRabotnovCoeff_add_two_le hα hγ β n
    have hfac : (2 : ℝ) ^ n ≤ ((n + 1).factorial : ℝ) := by exact_mod_cast two_pow_le_factorial n
    refine h1.trans ?_
    rw [div_mul_eq_mul_div, div_le_div_iff₀ (by positivity) (by positivity)]
    have heq : ‖β‖ * r ^ n * ((γ + α) ^ (n + 1) * ((n + 1).factorial : ℝ)) =
        ‖β‖ ^ (n + 1) * (((n + 1).factorial : ℝ) / (2 : ℝ) ^ n) * (γ + α) := by
      dsimp only [r]
      rw [div_pow, mul_pow, pow_succ']
      field_simp [hs.ne']; ring
    rw [heq]
    have hratio : 1 ≤ ((n + 1).factorial : ℝ) / (2 : ℝ) ^ n :=
      (one_le_div (by positivity)).mpr hfac
    calc ‖β‖ ^ (n + 1) * (γ + α)
        = ‖β‖ ^ (n + 1) * 1 * (γ + α) := by ring
      _ ≤ ‖β‖ ^ (n + 1) * (((n + 1).factorial : ℝ) / (2 : ℝ) ^ n) * (γ + α) := by gcongr
  have hsum : Summable fun n : ℕ ↦ ‖normGenRabotnovCoeff (α : ℂ) β (γ : ℂ) (n + 2)‖ :=
    Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) hterm_le hgeom
  have htsum_le : (∑' n : ℕ, ‖normGenRabotnovCoeff (α : ℂ) β (γ : ℂ) (n + 2)‖) ≤
      (2 * ‖β‖) / (2 * (γ + α) - ‖β‖) := by
    have hts := hsum.tsum_le_tsum hterm_le hgeom
    rw [tsum_mul_left, tsum_geometric_of_lt_one hr_nonneg hr_lt] at hts
    refine hts.trans_eq ?_
    dsimp only [r]
    have hden : 2 * (γ + α) - ‖β‖ ≠ 0 := by linarith
    field_simp [hs.ne', hden]
  have hden_pos : 0 < 2 * (γ + α) - ‖β‖ := by linarith
  have hprod : (2 * (γ + α) - ‖β‖) *
      (∑' n : ℕ, ‖normGenRabotnovCoeff (α : ℂ) β (γ : ℂ) (n + 2)‖) ≤ 2 * ‖β‖ := by
    rw [mul_comm]
    exact (le_div_iff₀ hden_pos).mp htsum_le
  refine ⟨hsum, hprod, ?_⟩
  calc 1 + (∑' n : ℕ, ‖normGenRabotnovCoeff (α : ℂ) β (γ : ℂ) (n + 2)‖)
      ≤ 1 + (2 * ‖β‖) / (2 * (γ + α) - ‖β‖) := by linarith
    _ = (2 * (γ + α) + ‖β‖) / (2 * (γ + α) - ‖β‖) := by
        field_simp [hden_pos.ne']; ring

/-- **Lemma 1.3(i)**: if $\alpha \ge 0$, $\gamma \ge 1$, and
$2(\gamma + \alpha) > \|\beta\|$, then for all $z \in \mathfrak{U}$,
$$\|\mathbb{R}_{\alpha, \beta, \gamma}(z)\| \le
  \frac{2(\gamma + \alpha) + \|\beta\|}{2(\gamma + \alpha) - \|\beta\|}.$$ -/
theorem norm_normGenRabotnov_le {α γ : ℝ} (hα : 0 ≤ α) (hγ : 1 ≤ γ)
    {β : ℂ} (hβ : ‖β‖ < 2 * (γ + α)) {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) 1) :
    ‖normGenRabotnov (α : ℂ) β (γ : ℂ) z‖ ≤
      (2 * (γ + α) + ‖β‖) / (2 * (γ + α) - ‖β‖) := by
  have hz1 : ‖z‖ < 1 := mem_ball_zero_iff.mp hz
  obtain ⟨hsum, _, hbound⟩ := summable_and_tsum_norm_coeff_le hα hγ hβ
  have hsum_z : Summable fun n : ℕ ↦
      normGenRabotnovCoeff (α : ℂ) β (γ : ℂ) (n + 2) * z ^ (n + 2) := by
    refine Summable.of_norm_bounded hsum fun n ↦ ?_
    rw [norm_mul, norm_pow]
    exact mul_le_of_le_one_right (norm_nonneg _) (pow_le_one₀ (norm_nonneg _) hz1.le)
  have htsum_z : ‖∑' n : ℕ, normGenRabotnovCoeff (α : ℂ) β (γ : ℂ) (n + 2) * z ^ (n + 2)‖ ≤
      ∑' n : ℕ, ‖normGenRabotnovCoeff (α : ℂ) β (γ : ℂ) (n + 2)‖ := by
    refine (norm_tsum_le_tsum_norm hsum_z.norm).trans (hsum_z.norm.tsum_le_tsum (fun n ↦ ?_) hsum)
    rw [norm_mul, norm_pow]
    exact mul_le_of_le_one_right (norm_nonneg _) (pow_le_one₀ (norm_nonneg _) hz1.le)
  rw [normGenRabotnov_def]
  calc ‖z + ∑' n : ℕ, normGenRabotnovCoeff (α : ℂ) β (γ : ℂ) (n + 2) * z ^ (n + 2)‖
      ≤ ‖z‖ + ‖∑' n : ℕ, normGenRabotnovCoeff (α : ℂ) β (γ : ℂ) (n + 2) * z ^ (n + 2)‖ :=
        norm_add_le _ _
    _ ≤ 1 + ∑' n : ℕ, ‖normGenRabotnovCoeff (α : ℂ) β (γ : ℂ) (n + 2)‖ := by linarith
    _ ≤ (2 * (γ + α) + ‖β‖) / (2 * (γ + α) - ‖β‖) := hbound

/-- Weighted $\ell^1$ derivative coefficient bound used in Lemma 1.3(ii) and Theorem 2.2:
for $\alpha \ge 0$, $\gamma \ge 1$, and $\gamma + \alpha > \|\beta\|$,
$$(\gamma + \alpha - \|\beta\|) \sum_{n=1}^{\infty} (n + 1)\|A_n\| \le 2\|\beta\|, \qquad
  1 + \sum_{n=1}^{\infty} (n + 1)\|A_n\| \le \frac{\gamma + \alpha + \|\beta\|}
  {\gamma + \alpha - \|\beta\|}.$$ -/
theorem summable_and_tsum_succ_mul_norm_coeff_le {α γ : ℝ} (hα : 0 ≤ α) (hγ : 1 ≤ γ)
    {β : ℂ} (hβ : ‖β‖ < γ + α) :
    Summable (fun n : ℕ ↦ ((n + 2 : ℝ)) * ‖normGenRabotnovCoeff (α : ℂ) β (γ : ℂ) (n + 2)‖) ∧
      (γ + α - ‖β‖) *
          (∑' n : ℕ, ((n + 2 : ℝ)) * ‖normGenRabotnovCoeff (α : ℂ) β (γ : ℂ) (n + 2)‖) ≤
        2 * ‖β‖ ∧
      1 + (∑' n : ℕ, ((n + 2 : ℝ)) * ‖normGenRabotnovCoeff (α : ℂ) β (γ : ℂ) (n + 2)‖) ≤
        (γ + α + ‖β‖) / (γ + α - ‖β‖) := by
  have hs : 0 < γ + α := by linarith
  set r : ℝ := ‖β‖ / (γ + α)
  have hr_nonneg : 0 ≤ r := by positivity
  have hr_lt : r < 1 := (div_lt_one hs).mpr hβ
  have hgeom : Summable fun n : ℕ ↦ (2 * ‖β‖ / (γ + α)) * r ^ n :=
    (summable_geometric_of_lt_one hr_nonneg hr_lt).mul_left _
  have hterm_le : ∀ n : ℕ,
      ((n + 2 : ℝ)) * ‖normGenRabotnovCoeff (α : ℂ) β (γ : ℂ) (n + 2)‖ ≤
        (2 * ‖β‖ / (γ + α)) * r ^ n := by
    intro n
    have h1 := mul_le_mul_of_nonneg_left (norm_normGenRabotnovCoeff_add_two_le hα hγ β n)
      (by positivity : 0 ≤ (n + 2 : ℝ))
    have hfac : (n + 2 : ℝ) ≤ 2 * ((n + 1).factorial : ℝ) := by
      exact_mod_cast succ_le_two_mul_factorial n
    refine h1.trans ?_
    rw [mul_div_assoc', div_mul_eq_mul_div, div_le_div_iff₀ (by positivity) (by positivity)]
    have heq : 2 * ‖β‖ * r ^ n * ((γ + α) ^ (n + 1) * ((n + 1).factorial : ℝ)) =
        ‖β‖ ^ (n + 1) * (2 * ((n + 1).factorial : ℝ)) * (γ + α) := by
      dsimp only [r]
      rw [div_pow, pow_succ']
      field_simp [hs.ne']; ring
    rw [heq]
    calc (n + 2 : ℝ) * ‖β‖ ^ (n + 1) * (γ + α)
        ≤ (2 * ((n + 1).factorial : ℝ)) * ‖β‖ ^ (n + 1) * (γ + α) := by gcongr
      _ = ‖β‖ ^ (n + 1) * (2 * ((n + 1).factorial : ℝ)) * (γ + α) := by ring
  have hsum : Summable fun n : ℕ ↦
      ((n + 2 : ℝ)) * ‖normGenRabotnovCoeff (α : ℂ) β (γ : ℂ) (n + 2)‖ :=
    Summable.of_nonneg_of_le (fun _ ↦ by positivity) hterm_le hgeom
  have htsum_le :
      (∑' n : ℕ, ((n + 2 : ℝ)) * ‖normGenRabotnovCoeff (α : ℂ) β (γ : ℂ) (n + 2)‖) ≤
        (2 * ‖β‖) / (γ + α - ‖β‖) := by
    have hts := hsum.tsum_le_tsum hterm_le hgeom
    rw [tsum_mul_left, tsum_geometric_of_lt_one hr_nonneg hr_lt] at hts
    refine hts.trans_eq ?_
    dsimp only [r]
    have hden : γ + α - ‖β‖ ≠ 0 := by linarith
    field_simp [hs.ne', hden]
  have hden_pos : 0 < γ + α - ‖β‖ := by linarith
  have hprod : (γ + α - ‖β‖) *
      (∑' n : ℕ, ((n + 2 : ℝ)) * ‖normGenRabotnovCoeff (α : ℂ) β (γ : ℂ) (n + 2)‖) ≤
        2 * ‖β‖ := by
    rw [mul_comm]
    exact (le_div_iff₀ hden_pos).mp htsum_le
  refine ⟨hsum, hprod, ?_⟩
  calc 1 + (∑' n : ℕ, ((n + 2 : ℝ)) * ‖normGenRabotnovCoeff (α : ℂ) β (γ : ℂ) (n + 2)‖)
      ≤ 1 + (2 * ‖β‖) / (γ + α - ‖β‖) := by linarith
    _ = (γ + α + ‖β‖) / (γ + α - ‖β‖) := by
        field_simp [hden_pos.ne']; ring

/-- **Lemma 1.3(ii)**: if $\alpha \ge 0$, $\gamma \ge 1$, and
$\gamma + \alpha > \|\beta\|$, then for all $z \in \mathfrak{U}$,
$$\|\mathbb{R}'_{\alpha, \beta, \gamma}(z)\| \le
  \frac{\gamma + \alpha + \|\beta\|}{\gamma + \alpha - \|\beta\|}.$$ -/
theorem norm_deriv_normGenRabotnov_le {α γ : ℝ} (hα : 0 ≤ α) (hγ : 1 ≤ γ)
    {β : ℂ} (hβ : ‖β‖ < γ + α) {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) 1) :
    ‖deriv (normGenRabotnov (α : ℂ) β (γ : ℂ)) z‖ ≤
      (γ + α + ‖β‖) / (γ + α - ‖β‖) := by
  have hz1 : ‖z‖ < 1 := mem_ball_zero_iff.mp hz
  have hγα : 0 < ((γ : ℂ) + (α : ℂ)).re := by
    have : ((γ : ℂ) + (α : ℂ)).re = γ + α := by simp
    linarith
  obtain ⟨hsum, _, hbound⟩ := summable_and_tsum_succ_mul_norm_coeff_le hα hγ hβ
  have hf := isNormalizedAnalytic_normGenRabotnov (α := (α : ℂ)) (β := β) (γ := (γ : ℂ)) hγα
  have hderiv_eq : deriv (normGenRabotnov (α : ℂ) β (γ : ℂ)) z =
      1 + ∑' n : ℕ, ((n + 2 : ℕ) : ℂ) *
        normGenRabotnovCoeff (α : ℂ) β (γ : ℂ) (n + 2) * z ^ (n + 1) := by
    have hsum_d := hasSum_taylorSeries_on_ball (hf.differentiableOn.deriv isOpen_ball) hz
    rw [← hasSum_nat_add_iff' 1] at hsum_d
    simp only [Finset.sum_range_one, iteratedDeriv_zero, hf.deriv_zero, Nat.factorial_zero,
      Nat.cast_one, inv_one, pow_zero, smul_eq_mul, mul_one] at hsum_d
    have hcongr : (∑' n : ℕ, (((n + 1).factorial : ℂ)⁻¹ * ((z - 0) ^ (n + 1) *
        iteratedDeriv (n + 1) (deriv (normGenRabotnov (α : ℂ) β (γ : ℂ))) 0))) =
        ∑' n : ℕ, ((n + 2 : ℕ) : ℂ) *
          normGenRabotnovCoeff (α : ℂ) β (γ : ℂ) (n + 2) * z ^ (n + 1) := by
      refine tsum_congr fun n ↦ ?_
      rw [sub_zero, ← iteratedDeriv_succ',
        ← iteratedDeriv_normGenRabotnov_zero_div_factorial hγα (n + 2),
        Nat.factorial_succ (n + 1), Nat.cast_mul]
      have hn2 : ((n + 2 : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero (n + 1))
      have hfac : ((n + 1).factorial : ℂ) ≠ 0 :=
        Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (n + 1))
      field_simp [hn2, hfac]
    calc deriv (normGenRabotnov (α : ℂ) β (γ : ℂ)) z
        = 1 + (deriv (normGenRabotnov (α : ℂ) β (γ : ℂ)) z - 1) := by ring
      _ = _ := by rw [← hsum_d.tsum_eq, hcongr]
  have hsum_z : Summable fun n : ℕ ↦
      ((n + 2 : ℕ) : ℂ) * normGenRabotnovCoeff (α : ℂ) β (γ : ℂ) (n + 2) * z ^ (n + 1) := by
    refine Summable.of_norm_bounded hsum fun n ↦ ?_
    rw [norm_mul, norm_mul, Complex.norm_natCast, norm_pow]
    have hcast : ((n + 2 : ℕ) : ℝ) = (n + 2 : ℝ) := by push_cast; ring
    rw [hcast]
    exact mul_le_of_le_one_right (by positivity) (pow_le_one₀ (norm_nonneg _) hz1.le)
  have htsum_z :
      ‖∑' n : ℕ, ((n + 2 : ℕ) : ℂ) *
          normGenRabotnovCoeff (α : ℂ) β (γ : ℂ) (n + 2) * z ^ (n + 1)‖ ≤
        ∑' n : ℕ, ((n + 2 : ℝ)) * ‖normGenRabotnovCoeff (α : ℂ) β (γ : ℂ) (n + 2)‖ := by
    refine (norm_tsum_le_tsum_norm hsum_z.norm).trans (hsum_z.norm.tsum_le_tsum (fun n ↦ ?_) hsum)
    rw [norm_mul, norm_mul, Complex.norm_natCast, norm_pow]
    have hcast : ((n + 2 : ℕ) : ℝ) = (n + 2 : ℝ) := by push_cast; ring
    rw [hcast]
    exact mul_le_of_le_one_right (by positivity) (pow_le_one₀ (norm_nonneg _) hz1.le)
  rw [hderiv_eq]
  calc ‖(1 : ℂ) + ∑' n : ℕ, ((n + 2 : ℕ) : ℂ) *
          normGenRabotnovCoeff (α : ℂ) β (γ : ℂ) (n + 2) * z ^ (n + 1)‖
      ≤ ‖(1 : ℂ)‖ + ‖∑' n : ℕ, ((n + 2 : ℕ) : ℂ) *
          normGenRabotnovCoeff (α : ℂ) β (γ : ℂ) (n + 2) * z ^ (n + 1)‖ := norm_add_le _ _
    _ ≤ 1 + ∑' n : ℕ, ((n + 2 : ℝ)) * ‖normGenRabotnovCoeff (α : ℂ) β (γ : ℂ) (n + 2)‖ := by
        rw [norm_one]; linarith
    _ ≤ (γ + α + ‖β‖) / (γ + α - ‖β‖) := hbound

/-- Weighted $\ell^1$ Alexander-transform coefficient bound used in Lemma 1.3(iii) and Theorem 2.3:
for $\alpha \ge 0$, $\gamma \ge 1$, and $2(\gamma + \alpha) > \|\beta\|$,
$$(2(\gamma + \alpha) - \|\beta\|) \sum_{n=1}^{\infty} \frac{\|A_n\|}{n + 1} \le \|\beta\|, \qquad
  1 + \sum_{n=1}^{\infty} \frac{\|A_n\|}{n + 1} \le \frac{2(\gamma + \alpha)}
  {2(\gamma + \alpha) - \|\beta\|}.$$ -/
theorem summable_and_tsum_norm_coeff_div_le {α γ : ℝ} (hα : 0 ≤ α) (hγ : 1 ≤ γ)
    {β : ℂ} (hβ : ‖β‖ < 2 * (γ + α)) :
    Summable (fun n : ℕ ↦ ‖normGenRabotnovCoeff (α : ℂ) β (γ : ℂ) (n + 2)‖ / ((n + 2 : ℝ))) ∧
      (2 * (γ + α) - ‖β‖) *
          (∑' n : ℕ, ‖normGenRabotnovCoeff (α : ℂ) β (γ : ℂ) (n + 2)‖ / ((n + 2 : ℝ))) ≤
        ‖β‖ ∧
      1 + (∑' n : ℕ, ‖normGenRabotnovCoeff (α : ℂ) β (γ : ℂ) (n + 2)‖ / ((n + 2 : ℝ))) ≤
        (2 * (γ + α)) / (2 * (γ + α) - ‖β‖) := by
  have hs : 0 < γ + α := by linarith
  set r : ℝ := ‖β‖ / (2 * (γ + α))
  have hr_nonneg : 0 ≤ r := by positivity
  have hr_lt : r < 1 := (div_lt_one (by positivity)).mpr hβ
  have hgeom : Summable fun n : ℕ ↦ r * r ^ n :=
    (summable_geometric_of_lt_one hr_nonneg hr_lt).mul_left _
  have hterm_le : ∀ n : ℕ,
      ‖normGenRabotnovCoeff (α : ℂ) β (γ : ℂ) (n + 2)‖ / ((n + 2 : ℝ)) ≤ r * r ^ n := by
    intro n
    have h1 := div_le_div_of_nonneg_right (norm_normGenRabotnovCoeff_add_two_le hα hγ β n)
      (by positivity : 0 ≤ (n + 2 : ℝ))
    have hfac : (2 : ℝ) ^ (n + 1) ≤ ((n + 2).factorial : ℝ) := by
      exact_mod_cast two_pow_le_factorial (n + 1)
    refine h1.trans ?_
    rw [div_div, div_le_iff₀ (by positivity)]
    have heq : r * r ^ n * ((γ + α) ^ (n + 1) * ((n + 1).factorial : ℝ) * (n + 2 : ℝ)) =
        ‖β‖ ^ (n + 1) * (((n + 2).factorial : ℝ) / (2 : ℝ) ^ (n + 1)) := by
      dsimp only [r]
      rw [div_pow, mul_pow, pow_succ', show n + 2 = (n + 1) + 1 by omega,
        Nat.factorial_succ (n + 1), Nat.cast_mul, Nat.cast_succ]
      field_simp [hs.ne']; push_cast; ring
    rw [heq]
    have hratio : 1 ≤ ((n + 2).factorial : ℝ) / (2 : ℝ) ^ (n + 1) :=
      (one_le_div (by positivity)).mpr hfac
    exact le_mul_of_one_le_right (by positivity) hratio
  have hsum : Summable fun n : ℕ ↦
      ‖normGenRabotnovCoeff (α : ℂ) β (γ : ℂ) (n + 2)‖ / ((n + 2 : ℝ)) :=
    Summable.of_nonneg_of_le (fun _ ↦ by positivity) hterm_le hgeom
  have htsum_le :
      (∑' n : ℕ, ‖normGenRabotnovCoeff (α : ℂ) β (γ : ℂ) (n + 2)‖ / ((n + 2 : ℝ))) ≤
        ‖β‖ / (2 * (γ + α) - ‖β‖) := by
    have hts := hsum.tsum_le_tsum hterm_le hgeom
    rw [tsum_mul_left, tsum_geometric_of_lt_one hr_nonneg hr_lt] at hts
    refine hts.trans_eq ?_
    dsimp only [r]
    have hden : 2 * (γ + α) - ‖β‖ ≠ 0 := by linarith
    field_simp [hs.ne', hden]
  have hden_pos : 0 < 2 * (γ + α) - ‖β‖ := by linarith
  have hprod : (2 * (γ + α) - ‖β‖) *
      (∑' n : ℕ, ‖normGenRabotnovCoeff (α : ℂ) β (γ : ℂ) (n + 2)‖ / ((n + 2 : ℝ))) ≤ ‖β‖ := by
    rw [mul_comm]
    exact (le_div_iff₀ hden_pos).mp htsum_le
  refine ⟨hsum, hprod, ?_⟩
  calc 1 + (∑' n : ℕ, ‖normGenRabotnovCoeff (α : ℂ) β (γ : ℂ) (n + 2)‖ / ((n + 2 : ℝ)))
      ≤ 1 + ‖β‖ / (2 * (γ + α) - ‖β‖) := by linarith
    _ = (2 * (γ + α)) / (2 * (γ + α) - ‖β‖) := by
        field_simp [hden_pos.ne']; ring

/-- **Lemma 1.3(iii)**: if $\alpha \ge 0$, $\gamma \ge 1$, and
$2(\gamma + \alpha) > \|\beta\|$, then for all $z \in \mathfrak{U}$,
$$\|\mathbb{I}[\mathbb{R}_{\alpha, \beta, \gamma}](z)\| \le
  \frac{2(\gamma + \alpha)}{2(\gamma + \alpha) - \|\beta\|}.$$ -/
theorem norm_alexanderTransform_normGenRabotnov_le {α γ : ℝ} (hα : 0 ≤ α) (hγ : 1 ≤ γ)
    {β : ℂ} (hβ : ‖β‖ < 2 * (γ + α)) {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) 1) :
    ‖Complex.alexanderTransform (normGenRabotnov (α : ℂ) β (γ : ℂ)) z‖ ≤
      (2 * (γ + α)) / (2 * (γ + α) - ‖β‖) := by
  have hz1 : ‖z‖ < 1 := mem_ball_zero_iff.mp hz
  have hγα : 0 < ((γ : ℂ) + (α : ℂ)).re := by
    have : ((γ : ℂ) + (α : ℂ)).re = γ + α := by simp
    linarith
  obtain ⟨hsum, _, hbound⟩ := summable_and_tsum_norm_coeff_div_le hα hγ hβ
  have hsum_alex := Complex.hasSum_alexanderTransform
    (differentiableOn_normGenRabotnov_ball (α := (α : ℂ)) (β := β) (γ := (γ : ℂ)) hγα)
    (normGenRabotnov_zero _ _ _) hz
  rw [← hasSum_nat_add_iff' 2] at hsum_alex
  rw [Finset.sum_range_succ, Finset.sum_range_one] at hsum_alex
  simp only [↓reduceIte, Nat.succ_ne_zero, iteratedDeriv_normGenRabotnov_zero_div_factorial hγα,
    normGenRabotnovCoeff_one, Nat.cast_one, div_one, pow_one, one_mul] at hsum_alex
  have halex_eq : Complex.alexanderTransform (normGenRabotnov (α : ℂ) β (γ : ℂ)) z =
      z + ∑' n : ℕ, (normGenRabotnovCoeff (α : ℂ) β (γ : ℂ) (n + 2) /
        ((n + 2 : ℕ) : ℂ)) * z ^ (n + 2) := by
    have hts := hsum_alex.tsum_eq
    linear_combination -hts
  have hsum_z : Summable fun n : ℕ ↦
      (normGenRabotnovCoeff (α : ℂ) β (γ : ℂ) (n + 2) / ((n + 2 : ℕ) : ℂ)) * z ^ (n + 2) := by
    refine Summable.of_norm_bounded hsum fun n ↦ ?_
    rw [norm_mul, norm_div, Complex.norm_natCast, norm_pow]
    have hcast : ((n + 2 : ℕ) : ℝ) = (n + 2 : ℝ) := by push_cast; ring
    rw [hcast]
    exact mul_le_of_le_one_right (by positivity) (pow_le_one₀ (norm_nonneg _) hz1.le)
  have htsum_z :
      ‖∑' n : ℕ, (normGenRabotnovCoeff (α : ℂ) β (γ : ℂ) (n + 2) /
          ((n + 2 : ℕ) : ℂ)) * z ^ (n + 2)‖ ≤
        ∑' n : ℕ, ‖normGenRabotnovCoeff (α : ℂ) β (γ : ℂ) (n + 2)‖ / ((n + 2 : ℝ)) := by
    refine (norm_tsum_le_tsum_norm hsum_z.norm).trans (hsum_z.norm.tsum_le_tsum (fun n ↦ ?_) hsum)
    rw [norm_mul, norm_div, Complex.norm_natCast, norm_pow]
    have hcast : ((n + 2 : ℕ) : ℝ) = (n + 2 : ℝ) := by push_cast; ring
    rw [hcast]
    exact mul_le_of_le_one_right (by positivity) (pow_le_one₀ (norm_nonneg _) hz1.le)
  rw [halex_eq]
  calc ‖z + ∑' n : ℕ, (normGenRabotnovCoeff (α : ℂ) β (γ : ℂ) (n + 2) /
          ((n + 2 : ℕ) : ℂ)) * z ^ (n + 2)‖
      ≤ ‖z‖ + ‖∑' n : ℕ, (normGenRabotnovCoeff (α : ℂ) β (γ : ℂ) (n + 2) /
          ((n + 2 : ℕ) : ℂ)) * z ^ (n + 2)‖ := norm_add_le _ _
    _ ≤ 1 + ∑' n : ℕ, ‖normGenRabotnovCoeff (α : ℂ) β (γ : ℂ) (n + 2)‖ / ((n + 2 : ℝ)) := by
        linarith
    _ ≤ (2 * (γ + α)) / (2 * (γ + α) - ‖β‖) := hbound

/-! ### Private Helpers Bridging $\beta = 0$ and $\beta \ne 0$ to Silverman's Bounds -/

private lemma normGenRabotnov_of_beta_zero (α γ z : ℂ) :
    normGenRabotnov α 0 γ z = z := by
  rw [normGenRabotnov_def]
  have h0 : (fun n : ℕ ↦ normGenRabotnovCoeff α 0 γ (n + 2) * z ^ (n + 2)) = fun _ ↦ 0 := by
    ext n; simp [normGenRabotnovCoeff_add_two]
  rw [h0, tsum_zero, add_zero]

private lemma re_ofReal_add_ofReal_pos {α γ : ℝ} (hα : 0 ≤ α) (hγ : 1 ≤ γ) :
    0 < ((γ : ℂ) + (α : ℂ)).re := by
  have : ((γ : ℂ) + (α : ℂ)).re = γ + α := by simp
  linarith

private lemma dslope_id_at (z : ℂ) : dslope (id : ℂ → ℂ) 0 z = 1 := by
  by_cases hz0 : z = 0
  · subst hz0; simp [dslope_same]
  · simp [dslope_of_ne _ hz0, slope_def_field, hz0]

private lemma taylorCoeff_data_normGenRabotnov {α γ : ℝ} (hα : 0 ≤ α) (hγ : 1 ≤ γ)
    {β : ℂ} (hβ_pos : 0 < ‖β‖) (hβ : 3 * ‖β‖ ≤ 2 * (γ + α)) :
    let K : ℝ := (2 * (γ + α) - ‖β‖) / (2 * ‖β‖)
    1 ≤ K ∧
      Summable (fun n : ℕ ↦
        ‖iteratedDeriv (n + 2) (normGenRabotnov (α : ℂ) β (γ : ℂ)) 0 /
          ((n + 2).factorial : ℂ)‖) ∧
      K * (∑' n : ℕ,
        ‖iteratedDeriv (n + 2) (normGenRabotnov (α : ℂ) β (γ : ℂ)) 0 /
          ((n + 2).factorial : ℂ)‖) ≤ 1 := by
  dsimp only
  have hγα := re_ofReal_add_ofReal_pos hα hγ
  have hβ_lt : ‖β‖ < 2 * (γ + α) := by linarith
  obtain ⟨hsum, hprod, _⟩ := summable_and_tsum_norm_coeff_le hα hγ hβ_lt
  have hK : 1 ≤ (2 * (γ + α) - ‖β‖) / (2 * ‖β‖) := (one_le_div (by positivity)).mpr (by linarith)
  have hsum' : Summable fun n : ℕ ↦
      ‖iteratedDeriv (n + 2) (normGenRabotnov (α : ℂ) β (γ : ℂ)) 0 /
        ((n + 2).factorial : ℂ)‖ :=
    hsum.congr fun n ↦ by rw [iteratedDeriv_normGenRabotnov_zero_div_factorial hγα (n + 2)]
  have htot' : (2 * (γ + α) - ‖β‖) / (2 * ‖β‖) * (∑' n : ℕ,
      ‖iteratedDeriv (n + 2) (normGenRabotnov (α : ℂ) β (γ : ℂ)) 0 /
        ((n + 2).factorial : ℂ)‖) ≤ 1 := by
    have hts : (∑' n : ℕ,
        ‖iteratedDeriv (n + 2) (normGenRabotnov (α : ℂ) β (γ : ℂ)) 0 /
          ((n + 2).factorial : ℂ)‖) =
        ∑' n : ℕ, ‖normGenRabotnovCoeff (α : ℂ) β (γ : ℂ) (n + 2)‖ :=
      tsum_congr fun n ↦ by rw [iteratedDeriv_normGenRabotnov_zero_div_factorial hγα (n + 2)]
    rw [hts, div_mul_eq_mul_div, div_le_one (by positivity)]
    exact hprod
  exact ⟨hK, hsum', htot'⟩

private lemma succ_mul_taylorCoeff_data_normGenRabotnov {α γ : ℝ} (hα : 0 ≤ α) (hγ : 1 ≤ γ)
    {β : ℂ} (hβ_pos : 0 < ‖β‖) (hβ : 3 * ‖β‖ ≤ γ + α) :
    let K : ℝ := (γ + α - ‖β‖) / (2 * ‖β‖)
    1 ≤ K ∧
      Summable (fun n : ℕ ↦
        ((n + 2 : ℝ)) * ‖iteratedDeriv (n + 2) (normGenRabotnov (α : ℂ) β (γ : ℂ)) 0 /
          ((n + 2).factorial : ℂ)‖) ∧
      K * (∑' n : ℕ,
        ((n + 2 : ℝ)) * ‖iteratedDeriv (n + 2) (normGenRabotnov (α : ℂ) β (γ : ℂ)) 0 /
          ((n + 2).factorial : ℂ)‖) ≤ 1 := by
  dsimp only
  have hγα := re_ofReal_add_ofReal_pos hα hγ
  have hβ_lt : ‖β‖ < γ + α := by linarith
  obtain ⟨hsum, hprod, _⟩ := summable_and_tsum_succ_mul_norm_coeff_le hα hγ hβ_lt
  have hK : 1 ≤ (γ + α - ‖β‖) / (2 * ‖β‖) := (one_le_div (by positivity)).mpr (by linarith)
  have hsum' : Summable fun n : ℕ ↦
      ((n + 2 : ℝ)) * ‖iteratedDeriv (n + 2) (normGenRabotnov (α : ℂ) β (γ : ℂ)) 0 /
        ((n + 2).factorial : ℂ)‖ :=
    hsum.congr fun n ↦ by rw [iteratedDeriv_normGenRabotnov_zero_div_factorial hγα (n + 2)]
  have htot' : (γ + α - ‖β‖) / (2 * ‖β‖) * (∑' n : ℕ,
      ((n + 2 : ℝ)) * ‖iteratedDeriv (n + 2) (normGenRabotnov (α : ℂ) β (γ : ℂ)) 0 /
        ((n + 2).factorial : ℂ)‖) ≤ 1 := by
    have hts : (∑' n : ℕ,
        ((n + 2 : ℝ)) * ‖iteratedDeriv (n + 2) (normGenRabotnov (α : ℂ) β (γ : ℂ)) 0 /
          ((n + 2).factorial : ℂ)‖) =
        ∑' n : ℕ, ((n + 2 : ℝ)) * ‖normGenRabotnovCoeff (α : ℂ) β (γ : ℂ) (n + 2)‖ :=
      tsum_congr fun n ↦ by rw [iteratedDeriv_normGenRabotnov_zero_div_factorial hγα (n + 2)]
    rw [hts, div_mul_eq_mul_div, div_le_one (by positivity)]
    exact hprod
  exact ⟨hK, hsum', htot'⟩

private lemma alexander_taylorCoeff_data_normGenRabotnov {α γ : ℝ} (hα : 0 ≤ α) (hγ : 1 ≤ γ)
    {β : ℂ} (hβ_pos : 0 < ‖β‖) (hβ : ‖β‖ ≤ γ + α) :
    let K : ℝ := (2 * (γ + α) - ‖β‖) / ‖β‖
    1 ≤ K ∧
      Summable (fun n : ℕ ↦
        ‖iteratedDeriv (n + 2)
          (Complex.alexanderTransform (normGenRabotnov (α : ℂ) β (γ : ℂ))) 0 /
          ((n + 2).factorial : ℂ)‖) ∧
      K * (∑' n : ℕ,
        ‖iteratedDeriv (n + 2)
          (Complex.alexanderTransform (normGenRabotnov (α : ℂ) β (γ : ℂ))) 0 /
          ((n + 2).factorial : ℂ)‖) ≤ 1 := by
  dsimp only
  have hγα := re_ofReal_add_ofReal_pos hα hγ
  have hβ_lt : ‖β‖ < 2 * (γ + α) := by linarith
  obtain ⟨hsum, hprod, _⟩ := summable_and_tsum_norm_coeff_div_le hα hγ hβ_lt
  have hK : 1 ≤ (2 * (γ + α) - ‖β‖) / ‖β‖ := (one_le_div hβ_pos).mpr (by linarith)
  have hsum_I : Summable fun n : ℕ ↦
      ‖iteratedDeriv (n + 2)
        (Complex.alexanderTransform (normGenRabotnov (α : ℂ) β (γ : ℂ))) 0 /
        ((n + 2).factorial : ℂ)‖ := by
    refine hsum.congr fun n ↦ ?_
    rw [taylor_coeff_alexanderTransform_norm _
      (differentiableOn_normGenRabotnov_ball hγα) (normGenRabotnov_zero _ _ _) n,
      iteratedDeriv_normGenRabotnov_zero_div_factorial hγα (n + 2)]
  have htot_I : (2 * (γ + α) - ‖β‖) / ‖β‖ * (∑' n : ℕ,
      ‖iteratedDeriv (n + 2)
        (Complex.alexanderTransform (normGenRabotnov (α : ℂ) β (γ : ℂ))) 0 /
        ((n + 2).factorial : ℂ)‖) ≤ 1 := by
    have hts : (∑' n : ℕ,
        ‖iteratedDeriv (n + 2)
          (Complex.alexanderTransform (normGenRabotnov (α : ℂ) β (γ : ℂ))) 0 /
          ((n + 2).factorial : ℂ)‖) =
        ∑' n : ℕ, ‖normGenRabotnovCoeff (α : ℂ) β (γ : ℂ) (n + 2)‖ / ((n + 2 : ℝ)) :=
      tsum_congr fun n ↦ by
        rw [taylor_coeff_alexanderTransform_norm _
          (differentiableOn_normGenRabotnov_ball hγα) (normGenRabotnov_zero _ _ _) n,
          iteratedDeriv_normGenRabotnov_zero_div_factorial hγα (n + 2)]
    rw [hts, div_mul_eq_mul_div, div_le_one hβ_pos]
    exact hprod
  exact ⟨hK, hsum_I, htot_I⟩

/-! ### Theorem 2.1 (`\label{th1}`, Eqs. (6)–(7)) -/

/-- **Theorem 2.1(i)** (`\label{th1}`, Eq. (6) `\label{t}`, removable-singularity `dslope` form on
all of $\mathfrak{U}$): for $\alpha \ge 0$, $\gamma \ge 1$, and $2(\gamma + \alpha) \ge 3\|\beta\|$,
$$\mathrm{Re}\left(\frac{\Delta_0 \mathbb{R}_{\alpha, \beta, \gamma}(z)}
  {\Delta_0 (\mathbb{R}_{\alpha, \beta, \gamma})_m(z)}\right) \ge
  \frac{2(\gamma + \alpha) - 3\|\beta\|}{2(\gamma + \alpha) - \|\beta\|}, \qquad
  z \in \mathfrak{U}.$$ -/
theorem re_dslope_normGenRabotnov_div_partialSum_ge {α γ : ℝ} (hα : 0 ≤ α) (hγ : 1 ≤ γ)
    {β : ℂ} (hβ : 3 * ‖β‖ ≤ 2 * (γ + α)) (m : ℕ)
    {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) 1) :
    dslope (Complex.maclaurinPartialSum (normGenRabotnov (α : ℂ) β (γ : ℂ)) (m + 2)) 0 z ≠ 0 ∧
      (2 * (γ + α) - 3 * ‖β‖) / (2 * (γ + α) - ‖β‖) ≤
        (dslope (normGenRabotnov (α : ℂ) β (γ : ℂ)) 0 z /
          dslope (Complex.maclaurinPartialSum
            (normGenRabotnov (α : ℂ) β (γ : ℂ)) (m + 2)) 0 z).re := by
  have hγα := re_ofReal_add_ofReal_pos hα hγ
  by_cases hβ0 : β = 0
  · subst hβ0
    rw [show normGenRabotnov (α : ℂ) 0 (γ : ℂ) = id from
      funext (normGenRabotnov_of_beta_zero _ _), maclaurinPartialSum_id m, dslope_id_at]
    refine ⟨one_ne_zero, ?_⟩
    simp [norm_zero, div_self (by positivity : 2 * (γ + α) ≠ 0)]
  · have hβ_pos : 0 < ‖β‖ := norm_pos_iff.mpr hβ0
    obtain ⟨hK, hsum', htot'⟩ := taylorCoeff_data_normGenRabotnov hα hγ hβ_pos hβ
    obtain ⟨hne, hgt⟩ :=
      (isNormalizedAnalytic_normGenRabotnov hγα).re_dslope_div_dslope_maclaurinPartialSum_gt
        m hK hsum' htot' hz
    have hK_eq : (((2 * (γ + α) - ‖β‖) / (2 * ‖β‖)) - 1) /
        ((2 * (γ + α) - ‖β‖) / (2 * ‖β‖)) =
        (2 * (γ + α) - 3 * ‖β‖) / (2 * (γ + α) - ‖β‖) := by
      have hden : 2 * (γ + α) - ‖β‖ ≠ 0 := by linarith
      field_simp [hβ_pos.ne', hden]; ring
    rw [hK_eq] at hgt
    exact ⟨hne, hgt.le⟩

/-- **Theorem 2.1(i)** (`\label{th1}`, Eq. (6) `\label{t}`, literal ratio on
$\mathfrak{U} \setminus \{0\}$): for $\alpha \ge 0$, $\gamma \ge 1$, and
$2(\gamma + \alpha) \ge 3\|\beta\|$,
$$\mathrm{Re}\left(\frac{\mathbb{R}_{\alpha, \beta, \gamma}(z)}
  {(\mathbb{R}_{\alpha, \beta, \gamma})_m(z)}\right) \ge
  \frac{2(\gamma + \alpha) - 3\|\beta\|}{2(\gamma + \alpha) - \|\beta\|}, \qquad
  z \in \mathfrak{U} \setminus \{0\}.$$ -/
theorem re_normGenRabotnov_div_partialSum_ge {α γ : ℝ} (hα : 0 ≤ α) (hγ : 1 ≤ γ)
    {β : ℂ} (hβ : 3 * ‖β‖ ≤ 2 * (γ + α)) (m : ℕ)
    {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) 1) (hz0 : z ≠ 0) :
    Complex.maclaurinPartialSum (normGenRabotnov (α : ℂ) β (γ : ℂ)) (m + 2) z ≠ 0 ∧
      (2 * (γ + α) - 3 * ‖β‖) / (2 * (γ + α) - ‖β‖) ≤
        (normGenRabotnov (α : ℂ) β (γ : ℂ) z /
          Complex.maclaurinPartialSum (normGenRabotnov (α : ℂ) β (γ : ℂ)) (m + 2) z).re := by
  have hγα := re_ofReal_add_ofReal_pos hα hγ
  obtain ⟨hdp_ne, hge⟩ := re_dslope_normGenRabotnov_div_partialSum_ge hα hγ hβ m hz
  have hf := isNormalizedAnalytic_normGenRabotnov (α := (α : ℂ)) (β := β) (γ := (γ : ℂ)) hγα
  have heq_f : normGenRabotnov (α : ℂ) β (γ : ℂ) z =
      z * dslope (normGenRabotnov (α : ℂ) β (γ : ℂ)) 0 z := hf.eq_mul_dslope z
  have heq_p : Complex.maclaurinPartialSum (normGenRabotnov (α : ℂ) β (γ : ℂ)) (m + 2) z =
      z * dslope (Complex.maclaurinPartialSum (normGenRabotnov (α : ℂ) β (γ : ℂ)) (m + 2))
        0 z := by
    have h := sub_smul_dslope
      (Complex.maclaurinPartialSum (normGenRabotnov (α : ℂ) β (γ : ℂ)) (m + 2)) 0 z
    rw [sub_zero, smul_eq_mul, Complex.maclaurinPartialSum_at_zero _ (by omega), hf.map_zero,
      sub_zero] at h
    exact h.symm
  rw [heq_f, heq_p]
  exact ⟨mul_ne_zero hz0 hdp_ne, by rwa [mul_div_mul_left _ _ hz0]⟩

/-- **Theorem 2.1(ii)** (`\label{th1}`, Eq. (7) `\label{tt}`, removable-singularity `dslope` form on
all of $\mathfrak{U}$): for $\alpha \ge 0$, $\gamma \ge 1$, and $2(\gamma + \alpha) \ge 3\|\beta\|$,
$$\mathrm{Re}\left(\frac{\Delta_0 (\mathbb{R}_{\alpha, \beta, \gamma})_m(z)}
  {\Delta_0 \mathbb{R}_{\alpha, \beta, \gamma}(z)}\right) \ge
  \frac{2(\gamma + \alpha) - \|\beta\|}{2(\gamma + \alpha) + \|\beta\|}, \qquad
  z \in \mathfrak{U}.$$ -/
theorem re_dslope_partialSum_div_normGenRabotnov_ge {α γ : ℝ} (hα : 0 ≤ α) (hγ : 1 ≤ γ)
    {β : ℂ} (hβ : 3 * ‖β‖ ≤ 2 * (γ + α)) (m : ℕ)
    {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) 1) :
    dslope (normGenRabotnov (α : ℂ) β (γ : ℂ)) 0 z ≠ 0 ∧
      (2 * (γ + α) - ‖β‖) / (2 * (γ + α) + ‖β‖) ≤
        (dslope (Complex.maclaurinPartialSum (normGenRabotnov (α : ℂ) β (γ : ℂ)) (m + 2)) 0 z /
          dslope (normGenRabotnov (α : ℂ) β (γ : ℂ)) 0 z).re := by
  have hγα := re_ofReal_add_ofReal_pos hα hγ
  by_cases hβ0 : β = 0
  · subst hβ0
    rw [show normGenRabotnov (α : ℂ) 0 (γ : ℂ) = id from
      funext (normGenRabotnov_of_beta_zero _ _), maclaurinPartialSum_id m, dslope_id_at]
    refine ⟨one_ne_zero, ?_⟩
    simp [norm_zero, div_self (by positivity : 2 * (γ + α) ≠ 0)]
  · have hβ_pos : 0 < ‖β‖ := norm_pos_iff.mpr hβ0
    obtain ⟨hK, hsum', htot'⟩ := taylorCoeff_data_normGenRabotnov hα hγ hβ_pos hβ
    obtain ⟨hne, hgt⟩ :=
      (isNormalizedAnalytic_normGenRabotnov hγα).re_dslope_maclaurinPartialSum_div_dslope_gt
        m hK hsum' htot' hz
    have hK_eq : ((2 * (γ + α) - ‖β‖) / (2 * ‖β‖)) /
        (((2 * (γ + α) - ‖β‖) / (2 * ‖β‖)) + 1) =
        (2 * (γ + α) - ‖β‖) / (2 * (γ + α) + ‖β‖) := by
      have hsum1 : (2 * (γ + α) - ‖β‖) / (2 * ‖β‖) + 1 =
          (2 * (γ + α) + ‖β‖) / (2 * ‖β‖) := by
        field_simp [hβ_pos.ne']; ring
      rw [hsum1, div_div_div_cancel_right₀ (by positivity : 2 * ‖β‖ ≠ 0)]
    rw [hK_eq] at hgt
    exact ⟨hne, hgt.le⟩

/-- **Theorem 2.1(ii)** (`\label{th1}`, Eq. (7) `\label{tt}`, literal ratio on
$\mathfrak{U} \setminus \{0\}$): for $\alpha \ge 0$, $\gamma \ge 1$, and
$2(\gamma + \alpha) \ge 3\|\beta\|$,
$$\mathrm{Re}\left(\frac{(\mathbb{R}_{\alpha, \beta, \gamma})_m(z)}
  {\mathbb{R}_{\alpha, \beta, \gamma}(z)}\right) \ge
  \frac{2(\gamma + \alpha) - \|\beta\|}{2(\gamma + \alpha) + \|\beta\|}, \qquad
  z \in \mathfrak{U} \setminus \{0\}.$$ -/
theorem re_partialSum_div_normGenRabotnov_ge {α γ : ℝ} (hα : 0 ≤ α) (hγ : 1 ≤ γ)
    {β : ℂ} (hβ : 3 * ‖β‖ ≤ 2 * (γ + α)) (m : ℕ)
    {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) 1) (hz0 : z ≠ 0) :
    normGenRabotnov (α : ℂ) β (γ : ℂ) z ≠ 0 ∧
      (2 * (γ + α) - ‖β‖) / (2 * (γ + α) + ‖β‖) ≤
        (Complex.maclaurinPartialSum (normGenRabotnov (α : ℂ) β (γ : ℂ)) (m + 2) z /
          normGenRabotnov (α : ℂ) β (γ : ℂ) z).re := by
  have hγα := re_ofReal_add_ofReal_pos hα hγ
  obtain ⟨hdf_ne, hge⟩ := re_dslope_partialSum_div_normGenRabotnov_ge hα hγ hβ m hz
  have hf := isNormalizedAnalytic_normGenRabotnov (α := (α : ℂ)) (β := β) (γ := (γ : ℂ)) hγα
  have heq_f : normGenRabotnov (α : ℂ) β (γ : ℂ) z =
      z * dslope (normGenRabotnov (α : ℂ) β (γ : ℂ)) 0 z := hf.eq_mul_dslope z
  have heq_p : Complex.maclaurinPartialSum (normGenRabotnov (α : ℂ) β (γ : ℂ)) (m + 2) z =
      z * dslope (Complex.maclaurinPartialSum (normGenRabotnov (α : ℂ) β (γ : ℂ)) (m + 2))
        0 z := by
    have h := sub_smul_dslope
      (Complex.maclaurinPartialSum (normGenRabotnov (α : ℂ) β (γ : ℂ)) (m + 2)) 0 z
    rw [sub_zero, smul_eq_mul, Complex.maclaurinPartialSum_at_zero _ (by omega), hf.map_zero,
      sub_zero] at h
    exact h.symm
  rw [heq_f, heq_p]
  exact ⟨mul_ne_zero hz0 hdf_ne, by rwa [mul_div_mul_left _ _ hz0]⟩

/-! ### Theorem 2.2 (`\label{th2}`, Eqs. (9)–(10)) -/

/-- **Theorem 2.2(i)** (`\label{th2}`, Eq. (9) `\label{kl}`): for $\alpha \ge 0$, $\gamma \ge 1$,
and $\gamma + \alpha \ge 3\|\beta\|$,
$$\mathrm{Re}\left(\frac{\mathbb{R}'_{\alpha, \beta, \gamma}(z)}
  {(\mathbb{R}_{\alpha, \beta, \gamma})'_m(z)}\right) \ge
  \frac{\gamma + \alpha - 3\|\beta\|}{\gamma + \alpha - \|\beta\|}, \qquad
  z \in \mathfrak{U}.$$ -/
theorem re_deriv_normGenRabotnov_div_partialSum_ge {α γ : ℝ} (hα : 0 ≤ α) (hγ : 1 ≤ γ)
    {β : ℂ} (hβ : 3 * ‖β‖ ≤ γ + α) (m : ℕ)
    {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) 1) :
    deriv (Complex.maclaurinPartialSum (normGenRabotnov (α : ℂ) β (γ : ℂ)) (m + 2)) z ≠ 0 ∧
      (γ + α - 3 * ‖β‖) / (γ + α - ‖β‖) ≤
        (deriv (normGenRabotnov (α : ℂ) β (γ : ℂ)) z /
          deriv (Complex.maclaurinPartialSum
            (normGenRabotnov (α : ℂ) β (γ : ℂ)) (m + 2)) z).re := by
  have hγα := re_ofReal_add_ofReal_pos hα hγ
  by_cases hβ0 : β = 0
  · subst hβ0
    rw [show normGenRabotnov (α : ℂ) 0 (γ : ℂ) = id from
      funext (normGenRabotnov_of_beta_zero _ _), maclaurinPartialSum_id m, deriv_id]
    refine ⟨one_ne_zero, ?_⟩
    simp [norm_zero, div_self (by positivity : γ + α ≠ 0)]
  · have hβ_pos : 0 < ‖β‖ := norm_pos_iff.mpr hβ0
    obtain ⟨hK, hsum', htot'⟩ := succ_mul_taylorCoeff_data_normGenRabotnov hα hγ hβ_pos hβ
    obtain ⟨hne, hgt⟩ :=
      (isNormalizedAnalytic_normGenRabotnov hγα).re_deriv_div_deriv_maclaurinPartialSum_gt
        m hK hsum' htot' hz
    have hK_eq : (((γ + α - ‖β‖) / (2 * ‖β‖)) - 1) / ((γ + α - ‖β‖) / (2 * ‖β‖)) =
        (γ + α - 3 * ‖β‖) / (γ + α - ‖β‖) := by
      have hden : γ + α - ‖β‖ ≠ 0 := by linarith
      field_simp [hβ_pos.ne', hden]; ring
    rw [hK_eq] at hgt
    exact ⟨hne, hgt.le⟩

/-- **Theorem 2.2(ii)** (`\label{th2}`, Eq. (10) `\label{mmy}`): for $\alpha \ge 0$, $\gamma \ge 1$,
and $\gamma + \alpha \ge 3\|\beta\|$,
$$\mathrm{Re}\left(\frac{(\mathbb{R}_{\alpha, \beta, \gamma})'_m(z)}
  {\mathbb{R}'_{\alpha, \beta, \gamma}(z)}\right) \ge
  \frac{\gamma + \alpha - \|\beta\|}{\gamma + \alpha + \|\beta\|}, \qquad
  z \in \mathfrak{U}.$$ -/
theorem re_deriv_partialSum_div_normGenRabotnov_ge {α γ : ℝ} (hα : 0 ≤ α) (hγ : 1 ≤ γ)
    {β : ℂ} (hβ : 3 * ‖β‖ ≤ γ + α) (m : ℕ)
    {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) 1) :
    deriv (normGenRabotnov (α : ℂ) β (γ : ℂ)) z ≠ 0 ∧
      (γ + α - ‖β‖) / (γ + α + ‖β‖) ≤
        (deriv (Complex.maclaurinPartialSum (normGenRabotnov (α : ℂ) β (γ : ℂ)) (m + 2)) z /
          deriv (normGenRabotnov (α : ℂ) β (γ : ℂ)) z).re := by
  have hγα := re_ofReal_add_ofReal_pos hα hγ
  by_cases hβ0 : β = 0
  · subst hβ0
    rw [show normGenRabotnov (α : ℂ) 0 (γ : ℂ) = id from
      funext (normGenRabotnov_of_beta_zero _ _), maclaurinPartialSum_id m, deriv_id]
    refine ⟨one_ne_zero, ?_⟩
    simp [norm_zero, div_self (by positivity : γ + α ≠ 0)]
  · have hβ_pos : 0 < ‖β‖ := norm_pos_iff.mpr hβ0
    obtain ⟨hK, hsum', htot'⟩ := succ_mul_taylorCoeff_data_normGenRabotnov hα hγ hβ_pos hβ
    obtain ⟨hne, hgt⟩ :=
      (isNormalizedAnalytic_normGenRabotnov hγα).re_deriv_maclaurinPartialSum_div_deriv_gt
        m hK hsum' htot' hz
    have hK_eq : ((γ + α - ‖β‖) / (2 * ‖β‖)) /
        (((γ + α - ‖β‖) / (2 * ‖β‖)) + 1) =
        (γ + α - ‖β‖) / (γ + α + ‖β‖) := by
      have hsum1 : (γ + α - ‖β‖) / (2 * ‖β‖) + 1 =
          (γ + α + ‖β‖) / (2 * ‖β‖) := by
        field_simp [hβ_pos.ne']; ring
      rw [hsum1, div_div_div_cancel_right₀ (by positivity : 2 * ‖β‖ ≠ 0)]
    rw [hK_eq] at hgt
    exact ⟨hne, hgt.le⟩

/-! ### Theorem 2.3 (`\label{th3}`, Eqs. (11)–(12)) -/

/-- **Theorem 2.3(i)** (`\label{th3}`, Eq. (11) `\label{re}`, removable-singularity `dslope` form on
all of $\mathfrak{U}$): for $\alpha \ge 0$, $\gamma \ge 1$, and $\gamma + \alpha \ge \|\beta\|$,
$$\mathrm{Re}\left(\frac{\Delta_0 \mathbb{I}[\mathbb{R}_{\alpha, \beta, \gamma}](z)}
  {\Delta_0 (\mathbb{I}[\mathbb{R}_{\alpha, \beta, \gamma}])_m(z)}\right) \ge
  \frac{2(\gamma + \alpha) - 2\|\beta\|}{2(\gamma + \alpha) - \|\beta\|}, \qquad
  z \in \mathfrak{U}.$$ -/
theorem re_dslope_alexanderTransform_normGenRabotnov_div_partialSum_ge
    {α γ : ℝ} (hα : 0 ≤ α) (hγ : 1 ≤ γ)
    {β : ℂ} (hβ : ‖β‖ ≤ γ + α) (m : ℕ)
    {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) 1) :
    dslope (Complex.maclaurinPartialSum
        (Complex.alexanderTransform (normGenRabotnov (α : ℂ) β (γ : ℂ))) (m + 2)) 0 z ≠ 0 ∧
      (2 * (γ + α) - 2 * ‖β‖) / (2 * (γ + α) - ‖β‖) ≤
        (dslope (Complex.alexanderTransform (normGenRabotnov (α : ℂ) β (γ : ℂ))) 0 z /
          dslope (Complex.maclaurinPartialSum
            (Complex.alexanderTransform (normGenRabotnov (α : ℂ) β (γ : ℂ))) (m + 2)) 0 z).re := by
  have hγα := re_ofReal_add_ofReal_pos hα hγ
  by_cases hβ0 : β = 0
  · subst hβ0
    have hfun : Complex.alexanderTransform (normGenRabotnov (α : ℂ) 0 (γ : ℂ)) = id := by
      ext w
      rw [show normGenRabotnov (α : ℂ) 0 (γ : ℂ) = id from
        funext (normGenRabotnov_of_beta_zero _ _), Complex.alexanderTransform_id]
      rfl
    rw [hfun, maclaurinPartialSum_id m, dslope_id_at]
    refine ⟨one_ne_zero, ?_⟩
    simp [norm_zero, div_self (by positivity : 2 * (γ + α) ≠ 0)]
  · have hβ_pos : 0 < ‖β‖ := norm_pos_iff.mpr hβ0
    obtain ⟨hK, hsum_I, htot_I⟩ := alexander_taylorCoeff_data_normGenRabotnov hα hγ hβ_pos hβ
    obtain ⟨hne, hgt⟩ :=
      (isNormalizedAnalytic_normGenRabotnov hγα).alexanderTransform
        |>.re_dslope_div_dslope_maclaurinPartialSum_gt m hK hsum_I htot_I hz
    have hK_eq : (((2 * (γ + α) - ‖β‖) / ‖β‖) - 1) / ((2 * (γ + α) - ‖β‖) / ‖β‖) =
        (2 * (γ + α) - 2 * ‖β‖) / (2 * (γ + α) - ‖β‖) := by
      have hden : 2 * (γ + α) - ‖β‖ ≠ 0 := by linarith
      field_simp [hβ_pos.ne', hden]; ring
    rw [hK_eq] at hgt
    exact ⟨hne, hgt.le⟩

/-- **Theorem 2.3(i)** (`\label{th3}`, Eq. (11) `\label{re}`, literal ratio on
$\mathfrak{U} \setminus \{0\}$): for $\alpha \ge 0$, $\gamma \ge 1$,
and $\gamma + \alpha \ge \|\beta\|$,
$$\mathrm{Re}\left(\frac{\mathbb{I}[\mathbb{R}_{\alpha, \beta, \gamma}](z)}
  {(\mathbb{I}[\mathbb{R}_{\alpha, \beta, \gamma}])_m(z)}\right) \ge
  \frac{2(\gamma + \alpha) - 2\|\beta\|}{2(\gamma + \alpha) - \|\beta\|}, \qquad
  z \in \mathfrak{U} \setminus \{0\}.$$ -/
theorem re_alexanderTransform_normGenRabotnov_div_partialSum_ge
    {α γ : ℝ} (hα : 0 ≤ α) (hγ : 1 ≤ γ)
    {β : ℂ} (hβ : ‖β‖ ≤ γ + α) (m : ℕ)
    {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) 1) (hz0 : z ≠ 0) :
    Complex.maclaurinPartialSum
        (Complex.alexanderTransform (normGenRabotnov (α : ℂ) β (γ : ℂ))) (m + 2) z ≠ 0 ∧
      (2 * (γ + α) - 2 * ‖β‖) / (2 * (γ + α) - ‖β‖) ≤
        (Complex.alexanderTransform (normGenRabotnov (α : ℂ) β (γ : ℂ)) z /
          Complex.maclaurinPartialSum
            (Complex.alexanderTransform (normGenRabotnov (α : ℂ) β (γ : ℂ))) (m + 2) z).re := by
  have hγα := re_ofReal_add_ofReal_pos hα hγ
  obtain ⟨hdp_ne, hge⟩ :=
    re_dslope_alexanderTransform_normGenRabotnov_div_partialSum_ge hα hγ hβ m hz
  have hf := (isNormalizedAnalytic_normGenRabotnov (α := (α : ℂ)) (β := β) (γ := (γ : ℂ))
    hγα).alexanderTransform
  have heq_f : Complex.alexanderTransform (normGenRabotnov (α : ℂ) β (γ : ℂ)) z =
      z * dslope (Complex.alexanderTransform (normGenRabotnov (α : ℂ) β (γ : ℂ))) 0 z :=
    hf.eq_mul_dslope z
  have heq_p : Complex.maclaurinPartialSum
        (Complex.alexanderTransform (normGenRabotnov (α : ℂ) β (γ : ℂ))) (m + 2) z =
      z * dslope (Complex.maclaurinPartialSum
        (Complex.alexanderTransform (normGenRabotnov (α : ℂ) β (γ : ℂ))) (m + 2)) 0 z := by
    have h := sub_smul_dslope (Complex.maclaurinPartialSum
      (Complex.alexanderTransform (normGenRabotnov (α : ℂ) β (γ : ℂ))) (m + 2)) 0 z
    rw [sub_zero, smul_eq_mul, Complex.maclaurinPartialSum_at_zero _ (by omega), hf.map_zero,
      sub_zero] at h
    exact h.symm
  rw [heq_f, heq_p]
  exact ⟨mul_ne_zero hz0 hdp_ne, by rwa [mul_div_mul_left _ _ hz0]⟩

/-- **Theorem 2.3(ii)** (`\label{th3}`, Eq. (12) `\label{oo}`, removable-singularity `dslope`
form on all of $\mathfrak{U}$): for $\alpha \ge 0$, $\gamma \ge 1$,
and $\gamma + \alpha \ge \|\beta\|$,
$$\mathrm{Re}\left(\frac{\Delta_0 (\mathbb{I}[\mathbb{R}_{\alpha, \beta, \gamma}])_m(z)}
  {\Delta_0 \mathbb{I}[\mathbb{R}_{\alpha, \beta, \gamma}](z)}\right) \ge
  \frac{2(\gamma + \alpha) - \|\beta\|}{2(\gamma + \alpha)}, \qquad
  z \in \mathfrak{U}.$$ -/
theorem re_dslope_partialSum_div_alexanderTransform_normGenRabotnov_ge
    {α γ : ℝ} (hα : 0 ≤ α) (hγ : 1 ≤ γ)
    {β : ℂ} (hβ : ‖β‖ ≤ γ + α) (m : ℕ)
    {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) 1) :
    dslope (Complex.alexanderTransform (normGenRabotnov (α : ℂ) β (γ : ℂ))) 0 z ≠ 0 ∧
      (2 * (γ + α) - ‖β‖) / (2 * (γ + α)) ≤
        (dslope (Complex.maclaurinPartialSum
            (Complex.alexanderTransform (normGenRabotnov (α : ℂ) β (γ : ℂ))) (m + 2)) 0 z /
          dslope (Complex.alexanderTransform (normGenRabotnov (α : ℂ) β (γ : ℂ))) 0 z).re := by
  have hs : 0 < γ + α := by linarith
  have hγα := re_ofReal_add_ofReal_pos hα hγ
  by_cases hβ0 : β = 0
  · subst hβ0
    have hfun : Complex.alexanderTransform (normGenRabotnov (α : ℂ) 0 (γ : ℂ)) = id := by
      ext w
      rw [show normGenRabotnov (α : ℂ) 0 (γ : ℂ) = id from
        funext (normGenRabotnov_of_beta_zero _ _), Complex.alexanderTransform_id]
      rfl
    rw [hfun, maclaurinPartialSum_id m, dslope_id_at]
    refine ⟨one_ne_zero, ?_⟩
    simp [norm_zero, div_self (by positivity : 2 * (γ + α) ≠ 0)]
  · have hβ_pos : 0 < ‖β‖ := norm_pos_iff.mpr hβ0
    obtain ⟨hK, hsum_I, htot_I⟩ := alexander_taylorCoeff_data_normGenRabotnov hα hγ hβ_pos hβ
    obtain ⟨hne, hgt⟩ :=
      (isNormalizedAnalytic_normGenRabotnov hγα).alexanderTransform
        |>.re_dslope_maclaurinPartialSum_div_dslope_gt m hK hsum_I htot_I hz
    have hK_eq : ((2 * (γ + α) - ‖β‖) / ‖β‖) / (((2 * (γ + α) - ‖β‖) / ‖β‖) + 1) =
        (2 * (γ + α) - ‖β‖) / (2 * (γ + α)) := by
      field_simp [hβ_pos.ne', hs.ne']; ring
    rw [hK_eq] at hgt
    exact ⟨hne, hgt.le⟩

/-- **Theorem 2.3(ii)** (`\label{th3}`, Eq. (12) `\label{oo}`, literal ratio on
$\mathfrak{U} \setminus \{0\}$): for $\alpha \ge 0$, $\gamma \ge 1$,
and $\gamma + \alpha \ge \|\beta\|$,
$$\mathrm{Re}\left(\frac{(\mathbb{I}[\mathbb{R}_{\alpha, \beta, \gamma}])_m(z)}
  {\mathbb{I}[\mathbb{R}_{\alpha, \beta, \gamma}](z)}\right) \ge
  \frac{2(\gamma + \alpha) - \|\beta\|}{2(\gamma + \alpha)}, \qquad
  z \in \mathfrak{U} \setminus \{0\}.$$ -/
theorem re_partialSum_div_alexanderTransform_normGenRabotnov_ge
    {α γ : ℝ} (hα : 0 ≤ α) (hγ : 1 ≤ γ)
    {β : ℂ} (hβ : ‖β‖ ≤ γ + α) (m : ℕ)
    {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) 1) (hz0 : z ≠ 0) :
    Complex.alexanderTransform (normGenRabotnov (α : ℂ) β (γ : ℂ)) z ≠ 0 ∧
      (2 * (γ + α) - ‖β‖) / (2 * (γ + α)) ≤
        (Complex.maclaurinPartialSum
            (Complex.alexanderTransform (normGenRabotnov (α : ℂ) β (γ : ℂ))) (m + 2) z /
          Complex.alexanderTransform (normGenRabotnov (α : ℂ) β (γ : ℂ)) z).re := by
  have hγα := re_ofReal_add_ofReal_pos hα hγ
  obtain ⟨hdf_ne, hge⟩ :=
    re_dslope_partialSum_div_alexanderTransform_normGenRabotnov_ge hα hγ hβ m hz
  have hf := (isNormalizedAnalytic_normGenRabotnov (α := (α : ℂ)) (β := β) (γ := (γ : ℂ))
    hγα).alexanderTransform
  have heq_f : Complex.alexanderTransform (normGenRabotnov (α : ℂ) β (γ : ℂ)) z =
      z * dslope (Complex.alexanderTransform (normGenRabotnov (α : ℂ) β (γ : ℂ))) 0 z :=
    hf.eq_mul_dslope z
  have heq_p : Complex.maclaurinPartialSum
        (Complex.alexanderTransform (normGenRabotnov (α : ℂ) β (γ : ℂ))) (m + 2) z =
      z * dslope (Complex.maclaurinPartialSum
        (Complex.alexanderTransform (normGenRabotnov (α : ℂ) β (γ : ℂ))) (m + 2)) 0 z := by
    have h := sub_smul_dslope (Complex.maclaurinPartialSum
      (Complex.alexanderTransform (normGenRabotnov (α : ℂ) β (γ : ℂ))) (m + 2)) 0 z
    rw [sub_zero, smul_eq_mul, Complex.maclaurinPartialSum_at_zero _ (by omega), hf.map_zero,
      sub_zero] at h
    exact h.symm
  rw [heq_f, heq_p]
  exact ⟨mul_ne_zero hz0 hdf_ne, by rwa [mul_div_mul_left _ _ hz0]⟩

/-! ### Remark 3.5: Noshiro–Warschawski Univalence of $\mathbb{R}_{\alpha, \beta, \gamma}$ -/

/-- **Remark 3.5** (first part): putting $m = 0$ in Theorem 2.2 gives
$\mathrm{Re}\,\mathbb{R}'_{\alpha, \beta, \gamma}(z) > 0$ on $\mathfrak{U}$ whenever
$\alpha \ge 0$, $\gamma \ge 1$, and $\gamma + \alpha \ge 3\|\beta\|$. -/
theorem re_deriv_normGenRabotnov_pos {α γ : ℝ} (hα : 0 ≤ α) (hγ : 1 ≤ γ)
    {β : ℂ} (hβ : 3 * ‖β‖ ≤ γ + α) {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) 1) :
    0 < (deriv (normGenRabotnov (α : ℂ) β (γ : ℂ)) z).re := by
  have hz1 : ‖z‖ < 1 := mem_ball_zero_iff.mp hz
  have hγα := re_ofReal_add_ofReal_pos hα hγ
  have hβ_lt : ‖β‖ < γ + α := by linarith
  obtain ⟨hsum, hprod, _⟩ := summable_and_tsum_succ_mul_norm_coeff_le hα hγ hβ_lt
  have hden_pos : 0 < γ + α - ‖β‖ := by linarith
  have htsum_le_one :
      (∑' n : ℕ, ((n + 2 : ℝ)) * ‖normGenRabotnovCoeff (α : ℂ) β (γ : ℂ) (n + 2)‖) ≤ 1 := by
    have hle : (γ + α - ‖β‖) *
        (∑' n : ℕ, ((n + 2 : ℝ)) * ‖normGenRabotnovCoeff (α : ℂ) β (γ : ℂ) (n + 2)‖) ≤
          (γ + α - ‖β‖) * 1 := by linarith
    exact le_of_mul_le_mul_left hle hden_pos
  have hf := isNormalizedAnalytic_normGenRabotnov (α := (α : ℂ)) (β := β) (γ := (γ : ℂ)) hγα
  have hderiv_sub : deriv (normGenRabotnov (α : ℂ) β (γ : ℂ)) z - 1 =
      ∑' n : ℕ, ((n + 2 : ℕ) : ℂ) *
        normGenRabotnovCoeff (α : ℂ) β (γ : ℂ) (n + 2) * z ^ (n + 1) := by
    have hsum_d := hasSum_taylorSeries_on_ball (hf.differentiableOn.deriv isOpen_ball) hz
    rw [← hasSum_nat_add_iff' 1] at hsum_d
    simp only [Finset.sum_range_one, iteratedDeriv_zero, hf.deriv_zero, Nat.factorial_zero,
      Nat.cast_one, inv_one, pow_zero, smul_eq_mul, mul_one] at hsum_d
    have hcongr : (∑' n : ℕ, (((n + 1).factorial : ℂ)⁻¹ * ((z - 0) ^ (n + 1) *
        iteratedDeriv (n + 1) (deriv (normGenRabotnov (α : ℂ) β (γ : ℂ))) 0))) =
        ∑' n : ℕ, ((n + 2 : ℕ) : ℂ) *
          normGenRabotnovCoeff (α : ℂ) β (γ : ℂ) (n + 2) * z ^ (n + 1) := by
      refine tsum_congr fun n ↦ ?_
      rw [sub_zero, ← iteratedDeriv_succ',
        ← iteratedDeriv_normGenRabotnov_zero_div_factorial hγα (n + 2),
        Nat.factorial_succ (n + 1), Nat.cast_mul]
      have hn2 : ((n + 2 : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero (n + 1))
      have hfac : ((n + 1).factorial : ℂ) ≠ 0 :=
        Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (n + 1))
      field_simp [hn2, hfac]
    rw [← hsum_d.tsum_eq, hcongr]
  have hterm_bound : ∀ n : ℕ,
      ‖((n + 2 : ℕ) : ℂ) * normGenRabotnovCoeff (α : ℂ) β (γ : ℂ) (n + 2) * z ^ (n + 1)‖ ≤
        ‖z‖ * (((n + 2 : ℝ)) * ‖normGenRabotnovCoeff (α : ℂ) β (γ : ℂ) (n + 2)‖) := by
    intro n
    rw [norm_mul, norm_mul, Complex.norm_natCast, norm_pow, pow_succ']
    have hcast : ((n + 2 : ℕ) : ℝ) = (n + 2 : ℝ) := by push_cast; ring
    rw [hcast]
    calc (n + 2 : ℝ) * ‖normGenRabotnovCoeff (α : ℂ) β (γ : ℂ) (n + 2)‖ * (‖z‖ * ‖z‖ ^ n)
        = ‖z‖ * ((n + 2 : ℝ) * ‖normGenRabotnovCoeff (α : ℂ) β (γ : ℂ) (n + 2)‖) * ‖z‖ ^ n := by
          ring
      _ ≤ ‖z‖ * ((n + 2 : ℝ) * ‖normGenRabotnovCoeff (α : ℂ) β (γ : ℂ) (n + 2)‖) :=
          mul_le_of_le_one_right (by positivity) (pow_le_one₀ (norm_nonneg _) hz1.le)
  have hsum_z : Summable fun n : ℕ ↦
      ((n + 2 : ℕ) : ℂ) * normGenRabotnovCoeff (α : ℂ) β (γ : ℂ) (n + 2) * z ^ (n + 1) :=
    Summable.of_norm_bounded (hsum.mul_left ‖z‖) hterm_bound
  have hnorm_lt : ‖deriv (normGenRabotnov (α : ℂ) β (γ : ℂ)) z - 1‖ < 1 := by
    rw [hderiv_sub]
    calc ‖∑' n : ℕ, ((n + 2 : ℕ) : ℂ) *
            normGenRabotnovCoeff (α : ℂ) β (γ : ℂ) (n + 2) * z ^ (n + 1)‖
        ≤ ∑' n : ℕ, ‖((n + 2 : ℕ) : ℂ) *
            normGenRabotnovCoeff (α : ℂ) β (γ : ℂ) (n + 2) * z ^ (n + 1)‖ :=
          norm_tsum_le_tsum_norm hsum_z.norm
      _ ≤ ∑' n : ℕ, ‖z‖ * (((n + 2 : ℝ)) * ‖normGenRabotnovCoeff (α : ℂ) β (γ : ℂ) (n + 2)‖) :=
          hsum_z.norm.tsum_le_tsum hterm_bound (hsum.mul_left ‖z‖)
      _ = ‖z‖ * ∑' n : ℕ, ((n + 2 : ℝ)) * ‖normGenRabotnovCoeff (α : ℂ) β (γ : ℂ) (n + 2)‖ :=
          tsum_mul_left
      _ ≤ ‖z‖ * 1 := mul_le_mul_of_nonneg_left htsum_le_one (norm_nonneg _)
      _ < 1 := by linarith
  have hre_le : 1 - (deriv (normGenRabotnov (α : ℂ) β (γ : ℂ)) z).re ≤
      ‖deriv (normGenRabotnov (α : ℂ) β (γ : ℂ)) z - 1‖ := by
    have hre1 : (1 - deriv (normGenRabotnov (α : ℂ) β (γ : ℂ)) z).re =
        1 - (deriv (normGenRabotnov (α : ℂ) β (γ : ℂ)) z).re := by simp
    rw [← hre1, ← norm_sub_rev]
    exact Complex.re_le_norm _
  linarith

/-- **Remark 3.5** (Noshiro–Warschawski class $\mathcal{R}$):
$\mathbb{R}_{\alpha, \beta, \gamma} \in \mathcal{R}$ whenever $\alpha \ge 0$, $\gamma \ge 1$,
and $\gamma + \alpha \ge 3\|\beta\|$. -/
theorem isNoshiroWarschawski_normGenRabotnov {α γ : ℝ} (hα : 0 ≤ α) (hγ : 1 ≤ γ)
    {β : ℂ} (hβ : 3 * ‖β‖ ≤ γ + α) :
    Complex.IsNoshiroWarschawski (normGenRabotnov (α : ℂ) β (γ : ℂ)) := by
  have hγα : 0 < ((γ : ℂ) + (α : ℂ)).re := by
    have : ((γ : ℂ) + (α : ℂ)).re = γ + α := by simp
    linarith
  rw [Complex.isNoshiroWarschawski_iff_deriv_re_pos]
  exact ⟨isNormalizedAnalytic_normGenRabotnov hγα,
    fun z hz ↦ re_deriv_normGenRabotnov_pos hα hγ hβ hz⟩

/-- **Remark 3.5** (univalence in $\mathfrak{U}$): by the Noshiro–Warschawski theorem,
$\mathbb{R}_{\alpha, \beta, \gamma}$ is univalent (`Complex.IsSchlicht`) on $\mathfrak{U}$ whenever
$\alpha \ge 0$, $\gamma \ge 1$, and $\gamma + \alpha \ge 3\|\beta\|$. -/
theorem isSchlicht_normGenRabotnov {α γ : ℝ} (hα : 0 ≤ α) (hγ : 1 ≤ γ)
    {β : ℂ} (hβ : 3 * ‖β‖ ≤ γ + α) :
    Complex.IsSchlicht (normGenRabotnov (α : ℂ) β (γ : ℂ)) :=
  (isNoshiroWarschawski_normGenRabotnov hα hγ hβ).isSchlicht

end Papers.arxiv_2210_14294
