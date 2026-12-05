module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yusuke Higuchi, Mohamed Sabri, Etsuo
   Segawa, "Toward fixed point and pulsation quantum search on graphs driven by quantum walks
   with in- and out-flows: a trial to the complete graph", arXiv:2207.10633 (v1),
   https://arxiv.org/abs/2207.10633. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Papers.arxiv_2207_10633.SpectralExpansion
public import Mathlib.Analysis.Asymptotics.Theta
public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.Analysis.SpecialFunctions.Log.Basic

import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# $\ell^2$-Mixing Time $\Theta(N \log N)$ on the Complete Graph with Tails

Formalizes the non-asymptotic spectral decay estimates and exact asymptotic order
$t_N(\theta) \in \Theta(N \log N)$ of the internal $\ell^2$-mixing time for the quantum walk
with inflows and outflows on the complete graph $K_N$:

- Combining the exact Lagrange spectral error representation of $\bs{\alpha}_\infty - \bs{\alpha}_t$
  with non-asymptotic eigenvalue modulus bounds yields both a sharp two-mode exponential decay bound
  for $N \ge 8$ and a uniform single-mode bound $150 \sqrt{N} \exp(-t / (2N))$ for all $N \ge 4$.
- Inverting the exponential bound establishes $t_N(\theta) \le C(\theta) N \log N$ for all
  $N \ge 4$ and $\theta > 0$.
- A phase-free quadratic norm identity on the leading eigenspace vector
  $P_{1,+}(0)\bs{\alpha}_\infty$ shows $\|2\,\mathrm{Re}(z P_{1,+}(0)\bs{\alpha}_\infty)\|_2^2 =
  2(N - 1)\|z\|^2$ identically for every $z \in \mathbb{C}$, avoiding oscillatory cancellation and
  yielding the matching lower bound $t_N(\theta) \ge \frac{1}{16} N \log N$ for large $N$.

## Main declarations

- `Papers.arxiv_2207_10633.mixingTime_congr`: independence of $t_N(\theta)$ from the choice of
  marked vertex $u_* \in V(K_N)$.
- `Papers.arxiv_2207_10633.internalNorm_diff_two_mode_le`: non-asymptotic two-mode upper bound on
  $\|\Psi_\infty - \Psi_t\|_{K_N}$ for $N \ge 8$.
- `Papers.arxiv_2207_10633.internalNorm_diff_le_exp`: uniform exponential upper bound
  $\|\Psi_\infty - \Psi_t\|_{K_N} \le 150 \sqrt{N} \exp(-t / (2N))$ for all $N \ge 4$.
- `Papers.arxiv_2207_10633.mixingTime_upper_bound`: explicit upper bound
  $t_N(\theta) \le C N \log N$ for all $N \ge 4$ and $\theta > 0$.
- `Papers.arxiv_2207_10633.normSqVec_vPlusLead_re`: exact phase-free Euclidean norm identity
  $\sum_{i=0}^2 (2\,\mathrm{Re}(z (P_{1,+}(0)\bs{\alpha}_\infty)_i))^2 = 2(N - 1)\|z\|^2$.
- `Papers.arxiv_2207_10633.mixingTime_lower_bound`: eventual lower bound
  $\frac{1}{16} N \log N \le t_N(\theta)$ as $N \to \infty$.
- `Papers.arxiv_2207_10633.mixingTime_isTheta`: asymptotic equivalence
  $t_N(\theta) = \Theta(N \log N)$ for every $\theta > 0$.

## Source correspondence

- `main01.tex:176-189`: Definition 2 ($\ell^2$-mixing time $t(\theta)$) and Theorem 2
  ($t(\theta) \in \Theta(N \log N)$ for fixed $\theta > 0$).
- `main01.tex:383-408`: Step 4 proof of Theorem 2 from the spectral expansion of
  $\bs{\alpha}_\infty - \bs{\alpha}_t$.

## Formalization Notes

In `main01.tex:386,393`, the conjugate eigenvalues $\lambda_{1,\pm}(\epsilon) =
1 \pm i\epsilon - \frac{5}{4}\epsilon^2 + O(\epsilon^3)$ are assigned modulus
$\exp(-\frac{5}{4}\epsilon^2(1 + o(1))) = \exp(-\frac{5}{2N}(1 + o(1)))$, omitting the
$+\frac{1}{2}\epsilon^2$ modulus contribution of the imaginary term $\pm i\epsilon$; the true
modulus is $\|\lambda_{1,\pm}(\epsilon)\| = 1 - \frac{3}{4}\epsilon^2 + O(\epsilon^4) =
\exp(-\frac{3}{2N} + O(N^{-2}))$ (with non-asymptotic two-mode bounds $\exp(-3t/(4N))$ and
$\exp(-t/N)$ rather than $\exp(-5t/(4N))$). Because both exponents scale as $\Theta(t / N)$, the
asymptotic mixing time $t_N(\theta) \in \Theta(N \log N)$ in Theorem 2 holds unchanged.
-/

namespace Papers.arxiv_2207_10633

public section

/-! ### 1. Marked-Vertex Symmetry of the Mixing Time -/

/-- For every complete-graph size $N \ge 2$ and threshold parameter $\theta \in \mathbb{R}$, the
$\ell^2$-mixing time is independent of the choice of marked vertex in $K_N$. -/
theorem mixingTime_congr {N : ℕ} (hN : 2 ≤ N) (u₁ u₂ : Fin N) (θ : ℝ) :
    mixingTime N u₁ θ = mixingTime N u₂ θ := by
  rw [mixingTime_def, mixingTime_def]
  congr 1
  ext s
  simp only [Set.mem_ofPred_eq, internalNorm_def, internalNormSq_diff_eq hN]

/-! ### 2. Non-Asymptotic Two-Mode and Single-Mode Exponential Decay Bounds -/

private lemma sqrt_normSqVec_le_two_mul {x : Fin 3 → ℝ} {B : ℝ} (hB0 : 0 ≤ B)
    (hB : ∀ i : Fin 3, |x i| ≤ B) :
    Real.sqrt (normSqVec x) ≤ 2 * B := by
  refine Real.sqrt_le_iff.mpr ⟨by positivity, ?_⟩
  have hsq : ∀ i : Fin 3, (x i) ^ 2 ≤ B ^ 2 := fun i ↦ by
    rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (hB i) 2
  rw [normSqVec_def]
  nlinarith [hsq 0, hsq 1, hsq 2, sq_nonneg B]

private lemma pow_le_exp_of_le_one_sub {a r : ℝ} (ha : 0 ≤ a) (hr : a ≤ 1 - r) (t : ℕ) :
    a ^ t ≤ Real.exp (-(t : ℝ) * r) := by
  have hexp1 : a ≤ Real.exp (-r) := by linarith [Real.add_one_le_exp (-r)]
  calc
    a ^ t ≤ (Real.exp (-r)) ^ t := pow_le_pow_left₀ ha hexp1 t
    _ = Real.exp ((t : ℝ) * (-r)) := (Real.exp_nat_mul (-r) t).symm
    _ = Real.exp (-(t : ℝ) * r) := by congr 1; ring

private lemma abs_eigZero_pow_le_exp {N : ℕ} (hN : 4 ≤ N) (t : ℕ) :
    |eigZero (eps N)| ^ t ≤ Real.exp (-3 * (t : ℝ) / (4 * (N : ℝ))) := by
  obtain ⟨_, hε0, hε1⟩ := eps_bounds_of_four_le hN
  obtain ⟨_, hz_lo, hz_hi⟩ := eigZero_spec hε0 hε1
  have hε6 : (eps N) ^ 6 ≤ (1 / 4 : ℝ) * (eps N) ^ 2 := by
    have hrew : (eps N) ^ 6 = (eps N) ^ 2 * ((eps N) ^ 2) ^ 2 := by ring
    rw [hrew]; nlinarith [sq_nonneg ((eps N) ^ 2)]
  have hrate : (3 / 8 : ℝ) * (eps N) ^ 2 = 3 / (4 * (N : ℝ)) := by
    rw [eps_sq (by omega)]; ring
  have habs_le : |eigZero (eps N)| ≤ 1 - 3 / (4 * (N : ℝ)) := by
    rw [abs_of_neg (by linarith)]; linarith
  exact (pow_le_exp_of_le_one_sub (abs_nonneg _) habs_le t).trans_eq (by congr 1; ring)

private lemma norm_eigPlus_pow_le_exp_half {N : ℕ} (hN : 4 ≤ N) (t : ℕ) :
    ‖eigPlus (eps N)‖ ^ t ≤ Real.exp (-(t : ℝ) / (2 * (N : ℝ))) := by
  obtain ⟨_, hε0, hε1⟩ := eps_bounds_of_four_le hN
  have hp := (norm_eigPlus_bounds hε0 hε1).2
  have hε4 : (eps N) ^ 4 ≤ (1 / 2 : ℝ) * (eps N) ^ 2 := by
    have hrew : (eps N) ^ 4 = ((eps N) ^ 2) ^ 2 := by ring
    nlinarith [sq_nonneg ((eps N) ^ 2)]
  have hrate : (1 / 4 : ℝ) * (eps N) ^ 2 = 1 / (2 * (N : ℝ)) := by
    rw [eps_sq (by omega)]; ring
  exact (pow_le_exp_of_le_one_sub (norm_nonneg _) (by linarith) t).trans_eq (by congr 1; ring)

private lemma norm_eigPlus_pow_le_exp_one {N : ℕ} (hN : 8 ≤ N) (t : ℕ) :
    ‖eigPlus (eps N)‖ ^ t ≤ Real.exp (-(t : ℝ) / (N : ℝ)) := by
  obtain ⟨_, hε0, hε1⟩ := eps_bounds_of_four_le (by omega : 4 ≤ N)
  have hp := (norm_eigPlus_bounds hε0 hε1).2
  have hε_q : (eps N) ^ 2 ≤ 1 / 4 := by
    rw [eps_sq (by omega), div_le_iff₀ (by positivity)]
    have : (8 : ℝ) ≤ N := by exact_mod_cast hN
    linarith
  have hε4 : (eps N) ^ 4 ≤ (1 / 4 : ℝ) * (eps N) ^ 2 := by
    have hrew : (eps N) ^ 4 = ((eps N) ^ 2) ^ 2 := by ring
    nlinarith [sq_nonneg ((eps N) ^ 2)]
  have hrate : (1 / 2 : ℝ) * (eps N) ^ 2 = 1 / (N : ℝ) := by
    rw [eps_sq (by omega)]; ring
  exact (pow_le_exp_of_le_one_sub (norm_nonneg _) (by linarith) t).trans_eq (by congr 1; ring)

private lemma norm_vPlusLead_le_sqrt (N : ℕ) (i : Fin 3) :
    ‖vPlusLead N i‖ ≤ Real.sqrt (N : ℝ) := by
  have hN_nn : (0 : ℝ) ≤ N := Nat.cast_nonneg N
  have hs1 : Real.sqrt ((N : ℝ) - 1) ≤ Real.sqrt (N : ℝ) := Real.sqrt_le_sqrt (by linarith)
  have hs2 : Real.sqrt (((N : ℝ) - 1) / 2) ≤ Real.sqrt (N : ℝ) := Real.sqrt_le_sqrt (by linarith)
  fin_cases i <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk]
  · rw [vPlusLead_zero, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    linarith [Real.sqrt_nonneg (N : ℝ)]
  · rw [vPlusLead_one, Complex.norm_real, Real.norm_eq_abs, abs_neg,
      abs_of_nonneg (by positivity)]
    linarith [Real.sqrt_nonneg (N : ℝ)]
  · rw [vPlusLead_two, norm_mul, Complex.norm_I, one_mul, Complex.norm_real,
      Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _)]
    exact hs2

private lemma norm_vPlusVec_le {N : ℕ} (hN : 4 ≤ N) (i : Fin 3) :
    ‖vPlusVec N i‖ ≤ (37 / 2 : ℝ) * Real.sqrt (N : ℝ) := by
  have hsqN : (2 : ℝ) ≤ Real.sqrt (N : ℝ) := by
    have hN4 : (4 : ℝ) ≤ N := by exact_mod_cast hN
    exact Real.le_sqrt_of_sq_le (by linarith)
  have htri : ‖vPlusVec N i‖ ≤ ‖vPlusVec N i - vPlusLead N i‖ + ‖vPlusLead N i‖ := by
    simpa [sub_add_cancel] using norm_add_le (vPlusVec N i - vPlusLead N i) (vPlusLead N i)
  linarith [(vPlusVec_bounds hN).1 i, norm_vPlusLead_le_sqrt N i]

private lemma coord_diff_bound {N : ℕ} (hN : 4 ≤ N) (t : ℕ) (i : Fin 3) :
    |(alphaInf N - alphaVec N t) i| ≤
      6 * eps N * |eigZero (eps N)| ^ t +
        37 * Real.sqrt (N : ℝ) * ‖eigPlus (eps N)‖ ^ t := by
  rw [alphaInf_sub_alphaVec_spectral hN t i, ← vZeroVec_def, ← vPlusVec_def]
  have hv0 : |(vZeroVec N i).re| ≤ 6 * eps N :=
    (Complex.abs_re_le_norm _).trans ((vZeroVec_bounds hN).2.1 i)
  have ht0 : |eigZero (eps N) ^ t * (vZeroVec N i).re| ≤
      6 * eps N * |eigZero (eps N)| ^ t := by
    rw [abs_mul, abs_pow, mul_comm]
    exact mul_le_mul_of_nonneg_right hv0 (pow_nonneg (abs_nonneg _) t)
  have hre : |(eigPlus (eps N) ^ t * vPlusVec N i).re| ≤
      ‖eigPlus (eps N)‖ ^ t * ‖vPlusVec N i‖ := by
    simpa [norm_mul, norm_pow] using Complex.abs_re_le_norm (eigPlus (eps N) ^ t * vPlusVec N i)
  have htP : |2 * (eigPlus (eps N) ^ t * vPlusVec N i).re| ≤
      37 * Real.sqrt (N : ℝ) * ‖eigPlus (eps N)‖ ^ t := by
    rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    have hmul := mul_le_mul_of_nonneg_left (norm_vPlusVec_le hN i)
      (pow_nonneg (norm_nonneg (eigPlus (eps N))) t)
    linarith
  linarith [abs_add_le (eigZero (eps N) ^ t * (vZeroVec N i).re)
    (2 * (eigPlus (eps N) ^ t * vPlusVec N i).re)]

/-- Non-asymptotic two-mode exponential decay bound on the internal $\ell^2$-distance
$\|\Psi_\infty - \Psi_t\|_{K_N}$ for all $N \ge 8$ and $t \in \mathbb{N}$, separating the
$O(\epsilon_N)$ real spectral mode from the $O(\sqrt{N})$ conjugate pair. -/
theorem internalNorm_diff_two_mode_le {N : ℕ} (hN : 8 ≤ N) (uStar : Fin N) (t : ℕ) :
    internalNorm N (stationaryState uStar - walkState N uStar t) ≤
      12 * eps N * Real.exp (-3 * (t : ℝ) / (4 * (N : ℝ))) +
        150 * Real.sqrt (N : ℝ) * Real.exp (-(t : ℝ) / (N : ℝ)) := by
  have hN4 : 4 ≤ N := by omega
  obtain ⟨hεpos, _, _⟩ := eps_bounds_of_four_le hN4
  rw [internalNorm_def, internalNormSq_diff_eq (by omega : 2 ≤ N)]
  set B : ℝ := 6 * eps N * Real.exp (-3 * (t : ℝ) / (4 * (N : ℝ))) +
    37 * Real.sqrt (N : ℝ) * Real.exp (-(t : ℝ) / (N : ℝ))
  have hcoord : ∀ i : Fin 3, |(alphaInf N - alphaVec N t) i| ≤ B := fun i ↦ by
    have he0 := mul_le_mul_of_nonneg_left (abs_eigZero_pow_le_exp hN4 t)
      (by positivity : 0 ≤ 6 * eps N)
    have heP := mul_le_mul_of_nonneg_left (norm_eigPlus_pow_le_exp_one hN t)
      (by positivity : 0 ≤ 37 * Real.sqrt (N : ℝ))
    linarith [coord_diff_bound hN4 t i]
  have h2B := sqrt_normSqVec_le_two_mul (by positivity : 0 ≤ B) hcoord
  have hnn : 0 ≤ Real.sqrt (N : ℝ) * Real.exp (-(t : ℝ) / (N : ℝ)) := by positivity
  dsimp only [B] at h2B
  linarith

/-- Uniform single-mode exponential upper bound on the internal $\ell^2$-distance
$\|\Psi_\infty - \Psi_t\|_{K_N}$ valid for every complete-graph size $N \ge 4$ and step
$t \in \mathbb{N}$. -/
theorem internalNorm_diff_le_exp {N : ℕ} (hN : 4 ≤ N) (uStar : Fin N) (t : ℕ) :
    internalNorm N (stationaryState uStar - walkState N uStar t) ≤
      150 * Real.sqrt (N : ℝ) * Real.exp (-(t : ℝ) / (2 * (N : ℝ))) := by
  obtain ⟨hεpos, _, hε1⟩ := eps_bounds_of_four_le hN
  have hε_le1 : eps N ≤ 1 := by nlinarith
  have hsqN : (2 : ℝ) ≤ Real.sqrt (N : ℝ) := by
    have hN4 : (4 : ℝ) ≤ N := by exact_mod_cast hN
    exact Real.le_sqrt_of_sq_le (by linarith)
  rw [internalNorm_def, internalNormSq_diff_eq (by omega : 2 ≤ N)]
  set E : ℝ := Real.exp (-(t : ℝ) / (2 * (N : ℝ)))
  have hE_pos : 0 < E := Real.exp_pos _
  have hexp_le : Real.exp (-3 * (t : ℝ) / (4 * (N : ℝ))) ≤ E := by
    refine Real.exp_le_exp.mpr ?_
    have hrew : -(t : ℝ) / (2 * (N : ℝ)) - (-3 * (t : ℝ) / (4 * (N : ℝ))) =
        (t : ℝ) / (4 * (N : ℝ)) := by ring
    have hnn : 0 ≤ (t : ℝ) / (4 * (N : ℝ)) := by positivity
    linarith
  have hcoord : ∀ i : Fin 3, |(alphaInf N - alphaVec N t) i| ≤
      40 * Real.sqrt (N : ℝ) * E := fun i ↦ by
    have he0 : 6 * eps N * |eigZero (eps N)| ^ t ≤ 3 * Real.sqrt (N : ℝ) * E := by
      have h1 := mul_le_mul_of_nonneg_left ((abs_eigZero_pow_le_exp hN t).trans hexp_le)
        (by positivity : 0 ≤ 6 * eps N)
      have h2 : 6 * eps N ≤ 3 * Real.sqrt (N : ℝ) := by linarith
      exact h1.trans (mul_le_mul_of_nonneg_right h2 hE_pos.le)
    have heP := mul_le_mul_of_nonneg_left (norm_eigPlus_pow_le_exp_half hN t)
      (by positivity : 0 ≤ 37 * Real.sqrt (N : ℝ))
    linarith [coord_diff_bound hN t i]
  have h2B := sqrt_normSqVec_le_two_mul (by positivity : 0 ≤ 40 * Real.sqrt (N : ℝ) * E) hcoord
  have hnn : 0 ≤ Real.sqrt (N : ℝ) * E := by positivity
  linarith

/-! ### 3. Mixing Time Upper Bound -/

private lemma one_le_log_of_four_le {N : ℕ} (hN : 4 ≤ N) :
    1 ≤ Real.log (N : ℝ) := by
  have h1 : (1 / 2 : ℝ) ≤ Real.exp (-1 / 2) := by linarith [Real.add_one_le_exp (-1 / 2)]
  have h2 : (1 / 4 : ℝ) ≤ Real.exp (-1) := by
    have hexp : Real.exp (-1 / 2) * Real.exp (-1 / 2) = Real.exp (-1) := by
      rw [← Real.exp_add]; norm_num
    nlinarith
  have hexp1 : Real.exp 1 ≤ 4 := by
    have hprod : Real.exp 1 * Real.exp (-1) = 1 := by rw [← Real.exp_add]; simp
    linarith [mul_le_mul_of_nonneg_left h2 (Real.exp_pos 1).le]
  have hN4 : (4 : ℝ) ≤ N := by exact_mod_cast hN
  exact (Real.log_exp 1).symm.trans_le (Real.log_le_log (Real.exp_pos 1) (hexp1.trans hN4))

private lemma sqrt_eq_exp_half_log {x : ℝ} (hx : 0 < x) :
    Real.sqrt x = Real.exp ((1 / 2 : ℝ) * Real.log x) := by
  refine (Real.sqrt_eq_iff_eq_sq hx.le (Real.exp_pos _).le).mpr ?_
  rw [sq, ← Real.exp_add, show (1 / 2 : ℝ) * Real.log x + (1 / 2 : ℝ) * Real.log x =
    Real.log x by ring, Real.exp_log hx]

/-- For every accuracy parameter $\theta > 0$, there exists an explicit positive constant $C > 0$
such that $t_N(\theta) \le C N \log N$ holds for all $N \ge 4$ and all marked vertices
$u_* \in V(K_N)$. -/
theorem mixingTime_upper_bound {θ : ℝ} (hθ : 0 < θ) :
    ∃ C > 0, ∀ {N : ℕ} (_hN : 4 ≤ N) (uStar : Fin N),
      (mixingTime N uStar θ : ℝ) ≤ C * ((N : ℝ) * Real.log (N : ℝ)) := by
  have hlog150 : 0 < Real.log 150 := Real.log_pos (by norm_num)
  let C₀ : ℝ := 2 * (θ + Real.log 150 + 1)
  have hC₀_pos : 0 < C₀ := by positivity
  refine ⟨C₀ + 1, by positivity, fun {N} hN uStar ↦ ?_⟩
  have hN4 : (4 : ℝ) ≤ N := by exact_mod_cast hN
  have hN_pos : (0 : ℝ) < N := by linarith
  have hlogN : 1 ≤ Real.log (N : ℝ) := one_le_log_of_four_le hN
  have hNL_ge1 : 1 ≤ (N : ℝ) * Real.log (N : ℝ) := by nlinarith
  set X : ℝ := C₀ * ((N : ℝ) * Real.log (N : ℝ))
  let s : ℕ := ⌊X⌋₊ + 1
  have hs_le : mixingTime N uStar θ ≤ s := by
    refine (mixingTime_spec (by omega : 2 ≤ N) uStar θ).2.2 s (Nat.succ_pos _) (fun t hst ↦ ?_)
    have hX_lt_s : X < (s : ℝ) := by dsimp only [s]; exact_mod_cast Nat.lt_floor_add_one X
    have hs_lt_t : (s : ℝ) < (t : ℝ) := by exact_mod_cast hst
    have hdiv : (C₀ / 2) * Real.log (N : ℝ) < (t : ℝ) / (2 * (N : ℝ)) := by
      rw [lt_div_iff₀ (by positivity)]
      linarith [hX_lt_s.trans hs_lt_t]
    have hcoef_le : θ + Real.log 150 + (1 / 2 : ℝ) * Real.log (N : ℝ) ≤
        (C₀ / 2) * Real.log (N : ℝ) := by
      have h1 := le_mul_of_one_le_right (by positivity : 0 ≤ θ + Real.log 150) hlogN
      dsimp only [C₀]
      linarith
    have hexp_eq : 150 * Real.sqrt (N : ℝ) * Real.exp (-(t : ℝ) / (2 * (N : ℝ))) =
        Real.exp (Real.log 150 + (1 / 2 : ℝ) * Real.log (N : ℝ) -
          (t : ℝ) / (2 * (N : ℝ))) := by
      rw [sub_eq_add_neg, Real.exp_add, Real.exp_add, Real.exp_log (by norm_num),
        ← sqrt_eq_exp_half_log hN_pos, neg_div]
    exact (internalNorm_diff_le_exp hN uStar t).trans_lt
      (hexp_eq ▸ Real.exp_lt_exp.mpr (by linarith))
  have hfl : (⌊X⌋₊ : ℝ) ≤ X := Nat.floor_le (by positivity)
  have hs_cast_le : (s : ℝ) ≤ (C₀ + 1) * ((N : ℝ) * Real.log (N : ℝ)) := by
    rw [show (s : ℝ) = (⌊X⌋₊ : ℝ) + 1 by simp [s]]
    dsimp only [X] at hfl
    linarith
  exact (Nat.cast_le.mpr hs_le).trans hs_cast_le

/-! ### 4. Phase-Free Leading Norm Identity and Mixing Time Lower Bound -/

/-- Exact phase-free Euclidean norm identity for the leading eigenspace vector
$P_{1,+}(0)\bs{\alpha}_\infty$: for every $N \ge 1$ and every complex scalar $z \in \mathbb{C}$,
$\sum_{i=0}^2 (2\,\mathrm{Re}(z (P_{1,+}(0)\bs{\alpha}_\infty)_i))^2 = 2(N - 1)\|z\|^2$. -/
theorem normSqVec_vPlusLead_re {N : ℕ} (hN : 1 ≤ N) (z : ℂ) :
    normSqVec (fun i ↦ 2 * (z * vPlusLead N i).re) = 2 * ((N : ℝ) - 1) * ‖z‖ ^ 2 := by
  have hN1 : (0 : ℝ) ≤ (N : ℝ) - 1 := by
    have : (1 : ℝ) ≤ N := by exact_mod_cast hN
    linarith
  have hs1 : Real.sqrt ((N : ℝ) - 1) ^ 2 = (N : ℝ) - 1 := Real.sq_sqrt hN1
  have hs2 : Real.sqrt (((N : ℝ) - 1) / 2) ^ 2 = ((N : ℝ) - 1) / 2 :=
    Real.sq_sqrt (by positivity)
  have hnorm : z.re ^ 2 + z.im ^ 2 = ‖z‖ ^ 2 := by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; ring
  rw [normSqVec_def, vPlusLead_zero, vPlusLead_one, vPlusLead_two]
  simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re,
    Complex.I_mul_im, mul_zero, zero_mul, sub_zero, zero_sub]
  linear_combination 2 * (z.re ^ 2) * hs1 + 4 * (z.im ^ 2) * hs2 +
    2 * ((N : ℝ) - 1) * hnorm

private lemma sqrt_normSqVec_le_add (u v : Fin 3 → ℝ) :
    Real.sqrt (normSqVec (u + v)) ≤ Real.sqrt (normSqVec u) + Real.sqrt (normSqVec v) := by
  refine Real.sqrt_le_iff.mpr ⟨by positivity, ?_⟩
  have hsq_u : Real.sqrt (normSqVec u) ^ 2 = normSqVec u := Real.sq_sqrt (normSqVec_nonneg u)
  have hsq_v : Real.sqrt (normSqVec v) ^ 2 = normSqVec v := Real.sq_sqrt (normSqVec_nonneg v)
  have hmul : Real.sqrt (normSqVec u) * Real.sqrt (normSqVec v) =
      Real.sqrt (normSqVec u * normSqVec v) := (Real.sqrt_mul (normSqVec_nonneg u) _).symm
  have hrhs : (Real.sqrt (normSqVec u) + Real.sqrt (normSqVec v)) ^ 2 =
      normSqVec u + normSqVec v + 2 * Real.sqrt (normSqVec u * normSqVec v) := by
    linear_combination hsq_u + hsq_v + 2 * hmul
  have hlhs : normSqVec (u + v) =
      normSqVec u + normSqVec v + 2 * (u 0 * v 0 + u 1 * v 1 + u 2 * v 2) := by
    simp only [normSqVec_def, Pi.add_apply]; ring
  rw [hlhs, hrhs]
  have hcs : u 0 * v 0 + u 1 * v 1 + u 2 * v 2 ≤ Real.sqrt (normSqVec u * normSqVec v) := by
    by_cases hneg : u 0 * v 0 + u 1 * v 1 + u 2 * v 2 ≤ 0
    · exact hneg.trans (Real.sqrt_nonneg _)
    · refine Real.le_sqrt_of_sq_le ?_
      have hlagrange : normSqVec u * normSqVec v - (u 0 * v 0 + u 1 * v 1 + u 2 * v 2) ^ 2 =
          (u 0 * v 1 - u 1 * v 0) ^ 2 + (u 0 * v 2 - u 2 * v 0) ^ 2 +
            (u 1 * v 2 - u 2 * v 1) ^ 2 := by simp only [normSqVec_def]; ring
      have hnn : 0 ≤ (u 0 * v 1 - u 1 * v 0) ^ 2 + (u 0 * v 2 - u 2 * v 0) ^ 2 +
          (u 1 * v 2 - u 2 * v 1) ^ 2 := by positivity
      linarith
  linarith

private lemma exp_neg_two_mul_le_one_sub {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1 / 2) :
    Real.exp (-2 * x) ≤ 1 - x := by
  have h1 : 1 + 2 * x ≤ Real.exp (2 * x) := by linarith [Real.add_one_le_exp (2 * x)]
  have hprod : 1 ≤ (1 - x) * Real.exp (2 * x) :=
    (show 1 ≤ (1 - x) * (1 + 2 * x) by nlinarith).trans
      (mul_le_mul_of_nonneg_left h1 (by linarith))
  have hexp_inv : Real.exp (2 * x) * Real.exp (-2 * x) = 1 := by rw [← Real.exp_add]; simp
  have hle := mul_le_mul_of_nonneg_right hprod (Real.exp_pos (-2 * x)).le
  rwa [one_mul, mul_assoc, hexp_inv, mul_one] at hle

private lemma norm_eigPlus_pow_ge_exp {N : ℕ} (hN : 8 ≤ N) (t : ℕ) :
    Real.exp (-4 * (t : ℝ) / (N : ℝ)) ≤ ‖eigPlus (eps N)‖ ^ t := by
  obtain ⟨_, hε0, hε1⟩ := eps_bounds_of_four_le (by omega : 4 ≤ N)
  have hp := (norm_eigPlus_bounds hε0 hε1).1
  have hε_q : (eps N) ^ 2 ≤ 1 / 4 := by
    rw [eps_sq (by omega), div_le_iff₀ (by positivity)]
    have : (8 : ℝ) ≤ N := by exact_mod_cast hN
    linarith
  have hε4 : (eps N) ^ 4 ≤ (1 / 4 : ℝ) * (eps N) ^ 2 := by
    have hrew : (eps N) ^ 4 = ((eps N) ^ 2) ^ 2 := by ring
    nlinarith [sq_nonneg ((eps N) ^ 2)]
  have hexp1 : Real.exp (-4 / (N : ℝ)) ≤ ‖eigPlus (eps N)‖ := by
    have hexp_x := exp_neg_two_mul_le_one_sub hε0.le (by linarith : (eps N) ^ 2 ≤ 1 / 2)
    rw [show -2 * (eps N) ^ 2 = -4 / (N : ℝ) by rw [eps_sq (by omega)]; ring] at hexp_x
    exact hexp_x.trans (by linarith)
  calc
    Real.exp (-4 * (t : ℝ) / (N : ℝ))
      = Real.exp ((t : ℝ) * (-4 / (N : ℝ))) := by congr 1; ring
    _ = (Real.exp (-4 / (N : ℝ))) ^ t := Real.exp_nat_mul _ t
    _ ≤ ‖eigPlus (eps N)‖ ^ t := pow_le_pow_left₀ (Real.exp_pos _).le hexp1 t

private lemma internalNorm_diff_ge_sub {N : ℕ} (hN : 8 ≤ N) (uStar : Fin N) (t : ℕ) :
    Real.sqrt (N : ℝ) * Real.exp (-4 * (t : ℝ) / (N : ℝ)) - 152 ≤
      internalNorm N (stationaryState uStar - walkState N uStar t) := by
  have hN4 : 4 ≤ N := by omega
  obtain ⟨hεpos, hε0, hε1⟩ := eps_bounds_of_four_le hN4
  rw [internalNorm_def, internalNormSq_diff_eq (by omega : 2 ≤ N)]
  set d : Fin 3 → ℝ := alphaInf N - alphaVec N t
  set w : Fin 3 → ℝ := fun i ↦ 2 * (eigPlus (eps N) ^ t * vPlusLead N i).re
  have htri : Real.sqrt (normSqVec w) ≤
      Real.sqrt (normSqVec d) + Real.sqrt (normSqVec (w - d)) := by
    simpa [add_sub_cancel] using sqrt_normSqVec_le_add d (w - d)
  have hrem : Real.sqrt (normSqVec (w - d)) ≤ 152 := by
    have hε_le1 : eps N ≤ 1 := by nlinarith
    have hz1 : |eigZero (eps N)| ≤ 1 := by
      have hb := eigZero_bounds hε0 hε1
      rw [abs_le]; constructor <;> linarith
    have hp1 : ‖eigPlus (eps N)‖ ≤ 1 := by
      have hb := (norm_eigPlus_bounds hε0 hε1).2
      have h4 : (eps N) ^ 4 ≤ (1 / 2 : ℝ) * (eps N) ^ 2 := by
        have : (eps N) ^ 4 = ((eps N) ^ 2) ^ 2 := by ring
        nlinarith [sq_nonneg ((eps N) ^ 2)]
      linarith
    have hcoord : ∀ i : Fin 3, |(w - d) i| ≤ 76 := fun i ↦ by
      have hdi := alphaInf_sub_alphaVec_spectral hN4 t i
      rw [← vZeroVec_def, ← vPlusVec_def] at hdi
      have hsub : (w - d) i = -(eigZero (eps N) ^ t * (vZeroVec N i).re) +
          2 * (eigPlus (eps N) ^ t * (vPlusLead N i - vPlusVec N i)).re := by
        change w i - d i = _
        dsimp only [w, d]
        rw [hdi, mul_sub, Complex.sub_re]
        ring
      have ht0 : |-(eigZero (eps N) ^ t * (vZeroVec N i).re)| ≤ 6 := by
        rw [abs_neg, abs_mul, abs_pow]
        have hpow1 : |eigZero (eps N)| ^ t ≤ 1 := pow_le_one₀ (abs_nonneg _) hz1
        have hv0 : |(vZeroVec N i).re| ≤ 6 := by
          linarith [(Complex.abs_re_le_norm _).trans ((vZeroVec_bounds hN4).2.1 i)]
        nlinarith [abs_nonneg (vZeroVec N i).re]
      have htP : |2 * (eigPlus (eps N) ^ t * (vPlusLead N i - vPlusVec N i)).re| ≤ 70 := by
        rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
        have hpow1 : ‖eigPlus (eps N)‖ ^ t ≤ 1 := pow_le_one₀ (norm_nonneg _) hp1
        have hvP : ‖vPlusLead N i - vPlusVec N i‖ ≤ 35 := by
          rw [norm_sub_rev]; exact (vPlusVec_bounds hN4).1 i
        have hre : |(eigPlus (eps N) ^ t * (vPlusLead N i - vPlusVec N i)).re| ≤ 35 := by
          have hle := Complex.abs_re_le_norm (eigPlus (eps N) ^ t * (vPlusLead N i - vPlusVec N i))
          rw [norm_mul, norm_pow] at hle
          exact hle.trans ((mul_le_mul hpow1 hvP (norm_nonneg _) (by norm_num)).trans_eq
            (one_mul 35))
        linarith
      rw [hsub]
      linarith [abs_add_le (-(eigZero (eps N) ^ t * (vZeroVec N i).re))
        (2 * (eigPlus (eps N) ^ t * (vPlusLead N i - vPlusVec N i)).re)]
    simpa [show (2 : ℝ) * 76 = 152 by norm_num] using
      sqrt_normSqVec_le_two_mul (by norm_num : (0 : ℝ) ≤ 76) hcoord
  have hw_lb : Real.sqrt (N : ℝ) * Real.exp (-4 * (t : ℝ) / (N : ℝ)) ≤
      Real.sqrt (normSqVec w) := by
    have hw_eq := normSqVec_vPlusLead_re (by omega : 1 ≤ N) (eigPlus (eps N) ^ t)
    rw [norm_pow] at hw_eq
    have h2N : (N : ℝ) ≤ 2 * ((N : ℝ) - 1) := by
      have : (8 : ℝ) ≤ N := by exact_mod_cast hN
      linarith
    have hsq_le : (Real.sqrt (N : ℝ) * ‖eigPlus (eps N)‖ ^ t) ^ 2 ≤ normSqVec w := by
      rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg N), hw_eq]
      exact mul_le_mul_of_nonneg_right h2N (sq_nonneg _)
    exact (mul_le_mul_of_nonneg_left (norm_eigPlus_pow_ge_exp hN t)
      (Real.sqrt_nonneg _)).trans (Real.le_sqrt_of_sq_le hsq_le)
  linarith

/-- For any threshold parameter $\theta \in \mathbb{R}$, eventually as $N \to \infty$, every
choice of marked vertex $u_* \in V(K_N)$ satisfies
$\frac{1}{16} N \log N \le t_N(\theta)$. -/
theorem mixingTime_lower_bound (θ : ℝ) :
    ∀ᶠ N in Filter.atTop, ∀ uStar : Fin N,
      (1 / 16 : ℝ) * ((N : ℝ) * Real.log (N : ℝ)) ≤ (mixingTime N uStar θ : ℝ) := by
  have hlog_tend : Filter.Tendsto (fun N : ℕ ↦ Real.log (N : ℝ)) Filter.atTop Filter.atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  let M : ℝ := max 16 (8 * (Real.exp (-θ) + 152))
  filter_upwards [Filter.eventually_ge_atTop 8, hlog_tend.eventually_ge_atTop M] with
    N hN8 hlogM uStar
  have hN8_cast : (8 : ℝ) ≤ N := by exact_mod_cast hN8
  have hN_pos : (0 : ℝ) < N := by linarith
  set L : ℝ := Real.log (N : ℝ)
  have hL16 : 16 ≤ L := (le_max_left _ _).trans hlogM
  have hLM : 8 * (Real.exp (-θ) + 152) ≤ L := (le_max_right _ _).trans hlogM
  set X : ℝ := (1 / 16 : ℝ) * ((N : ℝ) * L)
  let t₁ : ℕ := ⌊X⌋₊ + 1
  have ht₁_cast_le : (t₁ : ℝ) ≤ X + 1 := by
    have hfl : (⌊X⌋₊ : ℝ) ≤ X := Nat.floor_le (by positivity)
    simp only [t₁, Nat.cast_add, Nat.cast_one]; linarith
  have hexp_arg : -(3 / 8 : ℝ) * L ≤ -4 * (t₁ : ℝ) / (N : ℝ) := by
    have hdiv : 4 * (t₁ : ℝ) / (N : ℝ) ≤ (1 / 4 : ℝ) * L + 4 / (N : ℝ) := by
      rw [div_le_iff₀ hN_pos]
      have hrhs : ((1 / 4 : ℝ) * L + 4 / (N : ℝ)) * (N : ℝ) = 4 * (X + 1) := by
        dsimp only [X]; field_simp; ring
      linarith
    have h4N : 4 / (N : ℝ) ≤ 1 / 2 := by rw [div_le_iff₀ hN_pos]; linarith
    have hneg_eq : -4 * (t₁ : ℝ) / (N : ℝ) = -(4 * (t₁ : ℝ) / (N : ℝ)) := by ring
    linarith
  have hprod_lb : Real.exp (-θ) <
      Real.sqrt (N : ℝ) * Real.exp (-4 * (t₁ : ℝ) / (N : ℝ)) - 152 := by
    have hexp_le : Real.exp ((1 / 8 : ℝ) * L) ≤
        Real.sqrt (N : ℝ) * Real.exp (-4 * (t₁ : ℝ) / (N : ℝ)) := by
      rw [sqrt_eq_exp_half_log hN_pos, ← Real.exp_add]
      refine Real.exp_le_exp.mpr ?_
      dsimp only [L] at hexp_arg ⊢
      linarith
    linarith [Real.add_one_le_exp ((1 / 8 : ℝ) * L)]
  have hnorm_gt : Real.exp (-θ) <
      internalNorm N (stationaryState uStar - walkState N uStar t₁) :=
    hprod_lb.trans_le (internalNorm_diff_ge_sub hN8 uStar t₁)
  have ht₁_le_mix : t₁ ≤ mixingTime N uStar θ := by
    by_contra hlt
    push Not at hlt
    linarith [(mixingTime_spec (by omega : 2 ≤ N) uStar θ).2.1 t₁ hlt]
  have hX_le_t₁ : X ≤ (t₁ : ℝ) := by
    dsimp only [t₁]; exact_mod_cast (Nat.lt_floor_add_one X).le
  exact hX_le_t₁.trans (Nat.cast_le.mpr ht₁_le_mix)

/-! ### 5. Asymptotic Mixing Time $\Theta(N \log N)$ -/

/-- For every fixed accuracy threshold $\theta > 0$ and any family of marked vertices
$u_*(N) \in V(K_N)$, the internal $\ell^2$-mixing time satisfies
$t_N(\theta) \in \Theta(N \log N)$ as $N \to \infty$. -/
theorem mixingTime_isTheta {θ : ℝ} (hθ : 0 < θ) (uStar : (N : ℕ) → 0 < N → Fin N) :
    (fun N : ℕ ↦ if h : 0 < N then (mixingTime N (uStar N h) θ : ℝ) else 0) =Θ[Filter.atTop]
      (fun N : ℕ ↦ (N : ℝ) * Real.log (N : ℝ)) := by
  constructor
  · obtain ⟨C, _, hC⟩ := mixingTime_upper_bound hθ
    refine Asymptotics.IsBigO.of_bound C ?_
    filter_upwards [Filter.eventually_ge_atTop 4] with N hN
    have hpos : 0 < N := by omega
    have hlogN : 0 ≤ Real.log (N : ℝ) := by linarith [one_le_log_of_four_le hN]
    rw [dite_eq_left hpos, Real.norm_eq_abs, Real.norm_eq_abs,
      abs_of_nonneg (Nat.cast_nonneg _), abs_of_nonneg (by positivity)]
    exact hC hN (uStar N hpos)
  · refine Asymptotics.IsBigO.of_bound 16 ?_
    filter_upwards [Filter.eventually_ge_atTop 4, mixingTime_lower_bound θ] with N hN hlow
    have hpos : 0 < N := by omega
    have hlogN : 0 ≤ Real.log (N : ℝ) := by linarith [one_le_log_of_four_le hN]
    rw [dite_eq_left hpos, Real.norm_eq_abs, Real.norm_eq_abs,
      abs_of_nonneg (by positivity), abs_of_nonneg (Nat.cast_nonneg _)]
    linarith [hlow (uStar N hpos)]

end

end Papers.arxiv_2207_10633
