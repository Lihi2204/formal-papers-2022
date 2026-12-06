module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Molla Basir Ahamed, "The sharp refined
   Bohr-Rogosinski inequalities for certain classes of harmonic mappings", arXiv:2212.05710,
   https://arxiv.org/abs/2212.05710. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2212_05710.ClassPAlphaCor
public import Papers.arxiv_2212_05710.ClassPMExtremalCor
public import Papers.arxiv_2212_05710.ClassWAlphaExtremalCor

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv

/-!
# Source Discrepancy Counterexamples for `arXiv:2212.05710` (`v1`)

This module formalizes compiling counterexamples on genuine members of the classes
$\mathcal{P}^0_{\mathcal{H}}(\alpha)$, $\mathcal{P}^0_{\mathcal{H}}(M)$, and
$\mathcal{W}^0_{\mathcal{H}}(\alpha)$ refuting the six statement discrepancies identified in
`main.tex` (`arXiv:2212.05710v1`), together with the eq. (2.1) radial-liminf vs. topological
boundary distance analysis on $\mathcal{P}^0_{\mathcal{H}}(M)$:

1. **Target-domain boundary distance $d(f(0), \partial f(\mathbb{D}))$ vs.
   $d(f(0), \partial\mathbb{D})$** in Theorems 2.1–2.3 and Corollaries 2.1–2.3 (pp. 8–15).
2. **The $n = 1$ summand $4(1 - \alpha)^2$ vs. $(|a_1| + |b_1|)^2 = 1$ in $G^N_{\alpha, t}(r)$
   (Theorem 2.1, p. 8, eq. (2.6))**:
   * For $\alpha \in (1/2, 1)$, $\mu > 0$, and $N \ge 5$ ($t \ge 2$), $4(1 - \alpha)^2 < 1$, so
     the genuine extremal mapping $f_\alpha \in \mathcal{P}^0_{\mathcal{H}}(\alpha)$ strictly
     violates Theorem 2.1 at the printed root $R_{\mathrm{paper}}$ (e.g., $\alpha = 3/4, \mu = 1,
     \lambda = 0, m = 1, N = 5$). For $\alpha \in [0, 1/2)$, $\mu > 0$, sharpness fails.
3. **The $n = 1$ summand in $\Phi^N_{M,t}(r)$ (Theorem 2.2, p. 11)**:
   * The printed sum $\frac{4M^2 r^N}{1-r}\mathrm{sgn}(t)\sum_{n=1}^t \frac{1}{n^2(n-1)^2}$ has
     denominator $1^2 \cdot 0^2 = 0$ at $n = 1$, whereas $a_1 = 1, b_1 = 0$ gives
     $(|a_1| + |b_1|)^2 = 1$.
4. **Sharpness defect for $f^*_\alpha$ from the $n = 1$ summand in Theorem 2.3
   (eq. (2.24), pp. 14–15)**.
5. **Unseparated $n = 1$ summands in Corollary 2.3(i)–(ii) (Section 2.3, p. 14)**:
   * In Corollary 2.3(i) ($N = 1$), $\mathcal{C}_{m, 1}(r)$ uses $2r$ instead of $r$ at $n = 1$
     and the $\lambda$ series uses $4r^2$ instead of $r^2$, refuting best-possibility of
     $R^{m, 1, 0}_{3, \mu, \lambda}(\alpha)$ for all $\lambda \ge 0$. In Corollary 2.3(ii)
     ($N = 2$), the $\lambda$ series uses $4r^2$ instead of $r^2$ at $n = 1$, refuting
     best-possibility of $R^{m, 2, 0}_{3, \mu, \lambda}(\alpha)$ whenever $\lambda > 0$.
6. **Omitted factor $\mu$ in Corollary 2.3(iii)–(iv) (Section 2.3, p. 14)**.
7. **Eq. (2.1) radial liminf vs. topological Euclidean boundary distance on
   $\frac{1}{2\ln 2} < M < \frac{1}{2(\ln 4 - 1)}$ (Section 2.2)**:
   * On $0 < M \le \frac{1}{2\ln 2}$, $f_M$ is univalent and both notions agree (so sharpness of
     Theorem 2.2 and Corollary 2.2 holds for both). On $\frac{1}{2\ln 2} < M <
     \frac{1}{2(\ln 4 - 1)}$, $f_M$ has critical point $1 - e^{1/(2M)} \in (-1, 0)$ and fails to
     be univalent, $-(1 + 2M(1 - 2\ln 2)) \in \mathrm{int}(f_M(\mathbb{D}))$, and the eq. (2.1)
     radial liminf strictly underestimates `topologicalBoundaryDistAtZero`.
-/

public section

namespace Papers.arxiv_2212_05710

open Complex Filter Metric Set Topology
open scoped BigOperators Nat

/-! ### Helper Bounds on $\log 2$ -/

section LogTwoBounds

private lemma real_log_two_lt_one : Real.log 2 < 1 := by
  have h1 : (2 : ℝ) < Real.exp 1 := by
    have := Real.exp_one_gt_d9
    linarith
  calc Real.log 2 < Real.log (Real.exp 1) := Real.log_lt_log (by norm_num) h1
    _ = 1 := Real.log_exp 1

private lemma one_lt_two_mul_real_log_two : 1 < 2 * Real.log 2 := by
  have h1 : Real.exp 1 < (4 : ℝ) := by
    have := Real.exp_one_lt_d9
    linarith
  have h2 : (1 : ℝ) < Real.log 4 := by
    calc (1 : ℝ) = Real.log (Real.exp 1) := (Real.log_exp 1).symm
      _ < Real.log 4 := Real.log_lt_log (Real.exp_pos 1) h1
  have h4 : Real.log 4 = 2 * Real.log 2 := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]
    norm_num
  linarith

end LogTwoBounds

/-! ### Discrepancy 1: Target-Domain Boundary Distance $d(f(0), \partial f(\mathbb{D})) < 1$ -/

section TargetDomainDistance

/-- On the genuine extremal mapping $f_0 \in \mathcal{P}^0_{\mathcal{H}}(0)$, $f_0(0) = 0$ has
distance $1$ to $\partial\mathbb{D}$, whereas $d(f_0(0), \partial f_0(\mathbb{D})) =
1 + 2(\log 2 - 1) < 1$. -/
theorem errata_th2_1_target_domain_dist :
    IsCloseToConvexPAlpha 0 (extremalPAlphaFst 0) extremalPAlphaSnd ∧
    harmonicMap (extremalPAlphaFst 0) extremalPAlphaSnd 0 = 0 ∧
    boundaryDistAtZero (harmonicMap (extremalPAlphaFst 0) extremalPAlphaSnd) < 1 := by
  have hf := isCloseToConvexPAlpha_extremalPAlpha zero_lt_one
  have hf0 : harmonicMap (extremalPAlphaFst 0) extremalPAlphaSnd 0 = 0 := hf.1.harmonicMap_zero
  have hdist := boundaryDistAtZero_extremalPAlpha (α := 0) (by norm_num) (by norm_num)
  have hlog := real_log_two_lt_one
  exact ⟨hf, hf0, by linarith⟩

/-- On the genuine extremal mapping $f_{1/2} \in \mathcal{P}^0_{\mathcal{H}}(1/2)$,
$f_{1/2}(0) = 0$ has distance $1$ to $\partial\mathbb{D}$, whereas
$d(f_{1/2}(0), \partial f_{1/2}(\mathbb{D})) = 2 - 2\log 2 < 1$. -/
theorem errata_th2_2_target_domain_dist :
    IsClassPM (1 / 2) (extremalPMFst (1 / 2)) extremalPMSnd ∧
    harmonicMap (extremalPMFst (1 / 2)) extremalPMSnd 0 = 0 ∧
    boundaryDistAtZero (harmonicMap (extremalPMFst (1 / 2)) extremalPMSnd) < 1 := by
  have hM : (0 : ℝ) < 1 / 2 := by norm_num
  have hf := isClassPM_extremalPM hM
  have hf0 : harmonicMap (extremalPMFst (1 / 2)) extremalPMSnd 0 = 0 := hf.1.harmonicMap_zero
  have hlog_lt := real_log_two_lt_one
  have hlog_gt := one_lt_two_mul_real_log_two
  have h4 : Real.log 4 = 2 * Real.log 2 := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]
    norm_num
  have hM_lt : (1 / 2 : ℝ) < 1 / (2 * (Real.log 4 - 1)) := by
    rw [lt_div_iff₀ (by linarith)]
    linarith
  have hdist := boundaryDistAtZero_extremalPM hM hM_lt
  exact ⟨hf, hf0, by linarith⟩

/-- On the genuine extremal mapping $f^*_0 \in \mathcal{W}^0_{\mathcal{H}}(0)$, $f^*_0(0) = 0$ has
distance $1$ to $\partial\mathbb{D}$, whereas $d(f^*_0(0), \partial f^*_0(\mathbb{D})) < 1$. -/
theorem errata_th2_3_target_domain_dist :
    IsClassWAlpha 0 (extremalWAlphaFst 0) extremalWAlphaSnd ∧
    harmonicMap (extremalWAlphaFst 0) extremalWAlphaSnd 0 = 0 ∧
    boundaryDistAtZero (harmonicMap (extremalWAlphaFst 0) extremalWAlphaSnd) < 1 := by
  have hf := isClassWAlpha_extremalWAlpha le_rfl
  have hf0 : harmonicMap (extremalWAlphaFst 0) extremalWAlphaSnd 0 = 0 := hf.1.harmonicMap_zero
  have hdist : boundaryDistAtZero (harmonicMap (extremalWAlphaFst 0) extremalWAlphaSnd) =
      lowerDistWAlpha 0 :=
    boundaryDistAtZero_extremalWAlpha le_rfl zero_lt_one
  have hlt := (lowerDistWAlpha_pos_and_lt_one le_rfl).2
  exact ⟨hf, hf0, by linarith⟩

end TargetDomainDistance

/-! ### Discrepancy 2: The $n = 1$ Summand in $G^N_{\alpha, t}(r)$ (Theorem 2.1) -/

section Theorem21FirstTerm

/-- Unseparated finite sum $G^N_{\alpha, t}(r) = \frac{4(1 - \alpha)^2 r^N}{1 - r}\mathrm{sgn}(t)
\sum_{n=1}^t \frac{1}{n^2}$ printed in Theorem 2.1 (p. 8, eq. (2.6)). -/
noncomputable def paperGAlpha (α : ℝ) (N t : ℕ) (r : ℝ) : ℝ :=
  if t = 0 then 0
  else (4 * (1 - α) ^ 2 * r ^ N / (1 - r)) * ∑ n ∈ Finset.Icc 1 t, 1 / (n : ℝ) ^ 2

/-- Unseparated determining function $\Phi^{N, m, \alpha}_{1, \mu, \lambda, t}(r)$ printed in
Theorem 2.1 (p. 8, eq. (2.3)), using $4(1 - \alpha)^2$ at $n = 1$ instead of
$(|a_1| + |b_1|)^2 = 1$. -/
noncomputable def paperPhiPAlphaUnseparated (N m : ℕ) (α μ lam : ℝ) (t : ℕ) (r : ℝ) : ℝ :=
  (upperBoundPAlpha α r) ^ m
    - 2 * (1 - α) * (Real.log (1 - r) + ∑ n ∈ Finset.Icc 1 (N - 1), r ^ n / (n : ℝ))
    + μ * paperGAlpha α N t r
    - lam * HAlpha α t r
    - (1 + 2 * (1 - α) * (Real.log 2 - 1))

private lemma paperPhiPAlphaUnseparated_eq_zero_mu (N m : ℕ) (α μ lam : ℝ) (t : ℕ) (r : ℝ) :
    paperPhiPAlphaUnseparated N m α μ lam t r =
      phiPAlpha N m α 0 lam t r + μ * paperGAlpha α N t r := by
  unfold paperPhiPAlphaUnseparated
  rw [phiPAlpha_def]
  ring

private lemma paperPhiPAlphaUnseparated_eq_phiPAlpha_of_pos (N m : ℕ) (α μ lam : ℝ)
    {t : ℕ} (ht : 1 ≤ t) (r : ℝ) :
    paperPhiPAlphaUnseparated N m α μ lam t r =
      phiPAlpha N m α μ lam t r + μ * (4 * (1 - α) ^ 2 - 1) * (r ^ N / (1 - r)) := by
  have ht0 : t ≠ 0 := by omega
  have hsplit := Finset.add_sum_erase (Finset.Icc 1 t)
    (fun n : ℕ ↦ 1 / (n : ℝ) ^ 2) (Finset.mem_Icc.mpr ⟨le_rfl, ht⟩)
  have herase : (Finset.Icc 1 t).erase 1 = Finset.Icc 2 t := by
    ext n; simp only [Finset.mem_erase, Finset.mem_Icc]; omega
  rw [herase] at hsplit
  unfold paperPhiPAlphaUnseparated paperGAlpha
  rw [phiPAlpha_def, correctedGAlpha_def]
  simp only [ht0, ↓reduceIte]
  rw [← hsplit]
  simp only [Nat.cast_one, one_pow, div_one]
  ring

private lemma strictMonoOn_paperPhiPAlphaUnseparated {N m : ℕ} (hN : 1 ≤ N) (hm : 1 ≤ m)
    {α μ lam : ℝ} (hα1 : α < 1) (hμ : 0 ≤ μ) (hlam : 0 ≤ lam) (t : ℕ) :
    StrictMonoOn (paperPhiPAlphaUnseparated N m α μ lam t) (Ico 0 1) := by
  intro r₁ hr₁ r₂ hr₂ hlt
  rw [paperPhiPAlphaUnseparated_eq_zero_mu, paperPhiPAlphaUnseparated_eq_zero_mu]
  have h1 := strictMonoOn_phiPAlpha hN hm hα1 le_rfl hlam t hr₁ hr₂ hlt
  have hG_le : μ * paperGAlpha α N t r₁ ≤ μ * paperGAlpha α N t r₂ := by
    refine mul_le_mul_of_nonneg_left ?_ hμ
    unfold paperGAlpha
    split_ifs
    · exact le_rfl
    · have hc : 0 ≤ 4 * (1 - α) ^ 2 := by positivity
      have hs : 0 ≤ ∑ n ∈ Finset.Icc 1 t, 1 / (n : ℝ) ^ 2 :=
        Finset.sum_nonneg fun _ _ ↦ by positivity
      have hrat : 4 * (1 - α) ^ 2 * r₁ ^ N / (1 - r₁) ≤ 4 * (1 - α) ^ 2 * r₂ ^ N / (1 - r₂) :=
        div_le_div₀ (mul_nonneg hc (pow_nonneg hr₂.1 N))
          (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hr₁.1 hlt.le N) hc)
          (by linarith [hr₂.2]) (by linarith)
      exact mul_le_mul_of_nonneg_right hrat hs
  linarith

/-- Existence and uniqueness of the root $R_{\mathrm{paper}} \in (0, 1)$ of
`paperPhiPAlphaUnseparated N m α μ lam t`. -/
theorem existsUnique_paperPhiPAlphaUnseparated_root {N m : ℕ} (hN : 1 ≤ N) (hm : 1 ≤ m)
    {α μ lam : ℝ} (hα0 : 0 ≤ α) (hα1 : α < 1) (hμ : 0 ≤ μ) (hlam : 0 ≤ lam) (t : ℕ) :
    ∃! R_paper : ℝ, R_paper ∈ Ioo (0 : ℝ) 1 ∧
      paperPhiPAlphaUnseparated N m α μ lam t R_paper = 0 := by
  have hcont : ContinuousOn (paperPhiPAlphaUnseparated N m α μ lam t) (Ico 0 1) := by
    have heq : paperPhiPAlphaUnseparated N m α μ lam t =
        fun r ↦ phiPAlpha N m α 0 lam t r + μ * paperGAlpha α N t r := by
      ext r; exact paperPhiPAlphaUnseparated_eq_zero_mu N m α μ lam t r
    rw [heq]
    have h1r : ∀ r ∈ Ico (0 : ℝ) 1, 1 - r ≠ 0 := fun r hr ↦ by linarith [hr.2]
    refine (continuousOn_phiPAlpha N m α 0 lam t).add (continuousOn_const.mul ?_)
    unfold paperGAlpha
    by_cases ht : t = 0
    · simp [ht, continuousOn_const]
    · simp only [ht, ↓reduceIte]
      exact ((continuousOn_const.mul (continuous_pow N).continuousOn).div
        (continuous_const.sub continuous_id).continuousOn h1r).mul continuousOn_const
  have hzero : paperPhiPAlphaUnseparated N m α μ lam t 0 < 0 := by
    rw [paperPhiPAlphaUnseparated_eq_zero_mu]
    have hN0 : N ≠ 0 := by omega
    have hG0 : paperGAlpha α N t 0 = 0 := by simp [paperGAlpha, hN0]
    rw [hG0, mul_zero, add_zero]
    exact phiPAlpha_zero_neg hN hm hα0 hα1 t
  have htend : Tendsto (paperPhiPAlphaUnseparated N m α μ lam t) (nhdsWithin 1 (Iio 1)) atTop := by
    refine tendsto_atTop_mono' _ ?_ (tendsto_phiPAlpha_atTop N m hα1 le_rfl hlam t)
    filter_upwards [Ioo_mem_nhdsLT zero_lt_one] with r hr
    rw [paperPhiPAlphaUnseparated_eq_zero_mu]
    have hG_nonneg : 0 ≤ μ * paperGAlpha α N t r := by
      refine mul_nonneg hμ ?_
      unfold paperGAlpha
      split_ifs
      · exact le_rfl
      · have hr0 : 0 ≤ r := hr.1.le
        exact mul_nonneg
          (div_nonneg (mul_nonneg (by positivity) (pow_nonneg hr0 N)) (by linarith [hr.2]))
          (Finset.sum_nonneg fun _ _ ↦ by positivity)
    linarith
  exact existsUnique_root_Ioo_of_strictMono hcont
    (strictMonoOn_paperPhiPAlphaUnseparated hN hm hα1 hμ hlam t) hzero htend

/-- Counterexample to the main inequality of Theorem 2.1 (p. 8) for all
$\alpha \in (1/2, 1)$, $\mu > 0$, $\lambda \ge 0$, $m \ge 1$, and $N \ge 5$: at the unique root
$R_{\mathrm{paper}} \in (0, 1)$ of the printed equation
$\Phi^{N, m, \alpha}_{1, \mu, \lambda, t}(r) = 0$, the genuine extremal mapping
$f_\alpha \in \mathcal{P}^0_{\mathcal{H}}(\alpha)$ satisfies
$d(f_\alpha(0), \partial f_\alpha(\mathbb{D})) <
S^{f_\alpha}_{\mu, \lambda, m, N}(R_{\mathrm{paper}}, R_{\mathrm{paper}})$. -/
theorem errata_th2_1_n1_main_ineq_false
    {α μ lam : ℝ} (hα_gt : 1 / 2 < α) (hα1 : α < 1) (hμ : 0 < μ) (hlam : 0 ≤ lam)
    {m N : ℕ} (hm : 1 ≤ m) (hN : 5 ≤ N) :
    (∃! R_paper : ℝ, R_paper ∈ Ioo (0 : ℝ) 1 ∧
      paperPhiPAlphaUnseparated N m α μ lam ((N - 1) / 2) R_paper = 0) ∧
    ∀ R_paper ∈ Ioo (0 : ℝ) 1,
      paperPhiPAlphaUnseparated N m α μ lam ((N - 1) / 2) R_paper = 0 →
      IsCloseToConvexPAlpha α (extremalPAlphaFst α) extremalPAlphaSnd ∧
      boundaryDistAtZero (harmonicMap (extremalPAlphaFst α) extremalPAlphaSnd) <
        refinedBohrRogosinskiSum (extremalPAlphaFst α) extremalPAlphaSnd μ lam m N
          (R_paper : ℂ) R_paper := by
  have hα0 : 0 ≤ α := by linarith
  refine ⟨existsUnique_paperPhiPAlphaUnseparated_root (by omega) hm hα0 hα1 hμ.le hlam
    ((N - 1) / 2), fun R_paper hRp hRp_eq ↦ ⟨isCloseToConvexPAlpha_extremalPAlpha hα1, ?_⟩⟩
  have ht1 : 1 ≤ (N - 1) / 2 := by omega
  have hrel := paperPhiPAlphaUnseparated_eq_phiPAlpha_of_pos N m α μ lam ht1 R_paper
  have heval := refinedBohrRogosinskiSum_extremalPAlpha_of_three_le (m := m) hα1 (by omega : 3 ≤ N)
    μ lam hRp.1.le hRp.2
  have hdist := boundaryDistAtZero_extremalPAlpha hα0 hα1
  have h4_lt : 4 * (1 - α) ^ 2 < 1 := by nlinarith
  have hrat_pos : 0 < R_paper ^ N / (1 - R_paper) :=
    div_pos (pow_pos hRp.1 N) (by linarith [hRp.2])
  have hneg : μ * (4 * (1 - α) ^ 2 - 1) * (R_paper ^ N / (1 - R_paper)) < 0 :=
    mul_neg_of_neg_of_pos (mul_neg_of_pos_of_neg hμ (by linarith)) hrat_pos
  linarith

/-- Concrete counterexample witness for Theorem 2.1 at $\alpha = 3/4, \mu = 1, \lambda = 0,
m = 1, N = 5$ ($t = 2$). -/
theorem errata_th2_1_n1_concrete_witness :
    ∃ R_paper ∈ Ioo (0 : ℝ) 1,
      paperPhiPAlphaUnseparated 5 1 (3 / 4) 1 0 2 R_paper = 0 ∧
      IsCloseToConvexPAlpha (3 / 4) (extremalPAlphaFst (3 / 4)) extremalPAlphaSnd ∧
      boundaryDistAtZero (harmonicMap (extremalPAlphaFst (3 / 4)) extremalPAlphaSnd) <
        refinedBohrRogosinskiSum (extremalPAlphaFst (3 / 4)) extremalPAlphaSnd 1 0 1 5
          (R_paper : ℂ) R_paper := by
  obtain ⟨hex, hviol⟩ := errata_th2_1_n1_main_ineq_false
    (α := 3 / 4) (μ := 1) (lam := 0) (m := 1) (N := 5)
    (by norm_num) (by norm_num) (by norm_num) le_rfl le_rfl le_rfl
  obtain ⟨R_paper, ⟨hRp, hRp_eq⟩, _⟩ := hex
  obtain ⟨hf, hlt⟩ := hviol R_paper hRp hRp_eq
  have hdiv : (5 - 1) / 2 = 2 := by decide
  rw [hdiv] at hRp_eq
  exact ⟨R_paper, hRp, hRp_eq, hf, hlt⟩

/-- Sharpness failure in Theorem 2.1 for $\alpha \in [0, 1/2)$, $\mu > 0$, $\lambda \ge 0$,
$m \ge 1$, and $N \ge 5$: because $4(1 - \alpha)^2 > 1$, the printed root $R_{\mathrm{paper}}$
lies strictly below the sharp radius $R^{m, N, t}_{1, \mu, \lambda}(\alpha)$. -/
theorem errata_th2_1_n1_sharpness_defect
    {α μ lam : ℝ} (hα0 : 0 ≤ α) (hα_lt : α < 1 / 2) (hμ : 0 < μ) (hlam : 0 ≤ lam)
    {m N : ℕ} (hm : 1 ≤ m) (hN : 5 ≤ N) :
    ∃ R_paper ∈ Ioo (0 : ℝ) 1,
      paperPhiPAlphaUnseparated N m α μ lam ((N - 1) / 2) R_paper = 0 ∧
      refinedBohrRogosinskiSum (extremalPAlphaFst α) extremalPAlphaSnd μ lam m N
        (R_paper : ℂ) R_paper <
        boundaryDistAtZero (harmonicMap (extremalPAlphaFst α) extremalPAlphaSnd) ∧
      R_paper < bohrRadiusPAlpha N m α μ lam ((N - 1) / 2) := by
  have hα1 : α < 1 := by linarith
  set t : ℕ := (N - 1) / 2
  obtain ⟨R_paper, ⟨hRp, hRp_eq⟩, _⟩ :=
    existsUnique_paperPhiPAlphaUnseparated_root (by omega : 1 ≤ N) hm hα0 hα1 hμ.le hlam t
  obtain ⟨hR, hR_eq⟩ := bohrRadiusPAlpha_spec (by omega : 1 ≤ N) hm hα0 hα1 hμ.le hlam t
  have ht1 : 1 ≤ t := by omega
  have hrel := paperPhiPAlphaUnseparated_eq_phiPAlpha_of_pos N m α μ lam ht1 R_paper
  have h4_gt : 1 < 4 * (1 - α) ^ 2 := by nlinarith
  have hrat_pos : 0 < R_paper ^ N / (1 - R_paper) :=
    div_pos (pow_pos hRp.1 N) (by linarith [hRp.2])
  have hpos : 0 < μ * (4 * (1 - α) ^ 2 - 1) * (R_paper ^ N / (1 - R_paper)) :=
    mul_pos (mul_pos hμ (by linarith)) hrat_pos
  have hphi_neg : phiPAlpha N m α μ lam t R_paper < 0 := by linarith
  have heval := refinedBohrRogosinskiSum_extremalPAlpha_of_three_le (m := m) hα1 (by omega : 3 ≤ N)
    μ lam hRp.1.le hRp.2
  have hdist := boundaryDistAtZero_extremalPAlpha hα0 hα1
  have hlt_R : R_paper < bohrRadiusPAlpha N m α μ lam t := by
    by_contra! hge
    have hle := (strictMonoOn_phiPAlpha (by omega : 1 ≤ N) hm hα1 hμ.le hlam t).monotoneOn
      ⟨hR.1.le, hR.2⟩ ⟨hRp.1.le, hRp.2⟩ hge
    linarith
  exact ⟨R_paper, hRp, hRp_eq, by linarith, hlt_R⟩

end Theorem21FirstTerm

/-! ### Discrepancy 3: The $n = 1$ Summand in $\Phi^N_{M,t}(r)$ (Theorem 2.2) -/

section Theorem22FirstTerm

/-- In Theorem 2.2 (p. 11), the printed expression $\frac{1}{n^2(n-1)^2}$ has
denominator $0$ at $n = 1$, whereas on any $f \in \mathcal{P}^0_{\mathcal{H}}(M)$ (including
$f_M$ for $M > 0$) the $n = 1$ summand $(|a_1| + |b_1|)^2$ equals $1$. -/
theorem errata_th2_2_n1_denominator_zero {M : ℝ} (hM : 0 < M) :
    ((1 : ℝ) ^ 2 * ((1 : ℝ) - 1) ^ 2 = 0) ∧
    IsClassPM M (extremalPMFst M) extremalPMSnd ∧
    (‖taylorCoeffZero (extremalPMFst M) 1‖ + ‖taylorCoeffZero extremalPMSnd 1‖) ^ 2 = 1 := by
  have hf := isClassPM_extremalPM hM
  refine ⟨by norm_num, hf, ?_⟩
  simp [hf.1.taylorCoeffZero_fst_one, hf.1.taylorCoeffZero_snd_one]

end Theorem22FirstTerm

/-! ### Discrepancies 4–6: Theorem 2.3 and Corollary 2.3(i)–(iv) -/

section ErrataTheorem23AndCorollary23

/-- Uncorrected determining function $\Phi^{N,m,\alpha}_{3,\mu,\lambda,t}(r)$ printed in
Theorem 2.3 (p. 14), using $\frac{4\mu}{(\alpha n^2 + (1-\alpha)n)^2}$ at
$n = 1$ ($= 4\mu$) rather than $\mu(|a_1| + |b_1|)^2 = \mu$. -/
noncomputable def paperPhiWAlphaUnseparated (N m : ℕ) (α μ lam : ℝ) (t : ℕ) (r : ℝ) : ℝ :=
  phiWAlpha N m α μ lam t r +
    if t = 0 then 0 else 3 * μ * (r ^ N / (1 - r))

/-- General sharpness counterexample for Theorem 2.3 (eq. (2.24), p. 15) for all $N \ge 3$
(including $N \ge 5$ in Theorem 2.3): for $f^*_\alpha \in \mathcal{W}^0_{\mathcal{H}}(\alpha)$
with $0 \le \alpha < 1$, $m \ge 1$, $\mu > 0$, $\lambda \ge 0$, and $t = \lfloor (N - 1)/2
\rfloor \ge 1$, there exists a root $R_{\mathrm{paper}} \in (0, 1)$ of
`paperPhiWAlphaUnseparated N m α μ lam t R_paper = 0` strictly violating eq. (2.24) via
$S^{f^*_\alpha}_{\mu,\lambda,m,N}(R_{\mathrm{paper}}, R_{\mathrm{paper}}) <
d(f^*_\alpha(0), \partial f^*_\alpha(\mathbb{D}))$. -/
theorem errata_th2_3_sharpness_n1_defect_of_three_le
    {α μ lam : ℝ} (hα0 : 0 ≤ α) (hα1 : α < 1) (hμ : 0 < μ) (hlam : 0 ≤ lam)
    {m N : ℕ} (hm : 1 ≤ m) (hN : 3 ≤ N) :
    ∃ R_paper ∈ Ioo (0 : ℝ) 1,
      paperPhiWAlphaUnseparated N m α μ lam ((N - 1) / 2) R_paper = 0 ∧
      refinedBohrRogosinskiSum (extremalWAlphaFst α) extremalWAlphaSnd μ lam m N
        (R_paper : ℂ) R_paper <
        boundaryDistAtZero (harmonicMap (extremalWAlphaFst α) extremalWAlphaSnd) := by
  set t : ℕ := (N - 1) / 2
  have ht0 : t ≠ 0 := by omega
  set R := bohrRadiusWAlpha N m α μ lam t
  obtain ⟨hR_Ioo, hR_eq⟩ := bohrRadiusWAlpha_spec (by omega : 2 ≤ N) hm hα0 hμ.le hlam t
  have hcont : ContinuousOn (paperPhiWAlphaUnseparated N m α μ lam t) (Icc 0 R) := by
    unfold paperPhiWAlphaUnseparated
    refine (continuousOn_phiWAlpha (by omega : 2 ≤ N) m hα0 μ lam t |>.mono
      (fun (x : ℝ) (hx : x ∈ Icc 0 R) ↦ ⟨hx.1, hx.2.trans_lt hR_Ioo.2⟩)).add ?_
    simp only [ht0, ↓reduceIte]
    exact continuousOn_const.mul ((continuousOn_id.pow N).div
      (continuous_const.sub continuous_id).continuousOn
      (fun (x : ℝ) (hx : x ∈ Icc 0 R) ↦ by linarith [hx.2, hR_Ioo.2]))
  have h0_neg : paperPhiWAlphaUnseparated N m α μ lam t 0 < 0 := by
    unfold paperPhiWAlphaUnseparated
    rw [phiWAlpha_def, upperBoundWAlpha_def]
    have hm0 : m ≠ 0 := by omega
    have hN0 : N ≠ 0 := by omega
    have hk20 : ∀ k : ℕ, k + 2 ≠ 0 := fun _ ↦ by omega
    have hkN0 : ∀ k : ℕ, k + N ≠ 0 := fun _ ↦ by omega
    have htt0 : ∀ k : ℕ, 2 * (k + (t + 1)) ≠ 0 := fun _ ↦ by omega
    simp only [zero_pow hm0, zero_pow hN0, zero_pow (hk20 _),
      zero_pow (hkN0 _), zero_pow (htt0 _),
      zero_div, mul_zero, zero_mul, tsum_zero, ht0, ↓reduceIte, add_zero, sub_zero,
      zero_sub]
    linarith [(lowerDistWAlpha_pos_and_lt_one hα0).1]
  have hR_pos : 0 < paperPhiWAlphaUnseparated N m α μ lam t R := by
    unfold paperPhiWAlphaUnseparated
    simp only [ht0, ↓reduceIte]
    have h1R : 0 < 1 - R := by linarith [hR_Ioo.2]
    have hR0 : 0 < R := hR_Ioo.1
    have hpos : 0 < 3 * μ * (R ^ N / (1 - R)) := by positivity
    linarith
  obtain ⟨R_paper, hRp_Icc, hRp_eq⟩ :=
    intermediate_value_Icc hR_Ioo.1.le hcont ⟨h0_neg.le, hR_pos.le⟩
  have hRp_pos : 0 < R_paper := by
    rcases hRp_Icc.1.eq_or_lt with h0 | hp
    · rw [← h0] at hRp_eq
      exact absurd hRp_eq h0_neg.ne
    · exact hp
  have hRp_Ioo : R_paper ∈ Ioo (0 : ℝ) 1 := ⟨hRp_pos, hRp_Icc.2.trans_lt hR_Ioo.2⟩
  refine ⟨R_paper, hRp_Ioo, hRp_eq, ?_⟩
  have heval := refinedBohrRogosinskiSum_extremalWAlpha_of_three_le hα0 hN
    (m := m) μ lam hRp_Ioo.1.le hRp_Ioo.2
  have hdist := boundaryDistAtZero_extremalWAlpha hα0 hα1
  have hpos : 0 < 3 * μ * (R_paper ^ N / (1 - R_paper)) := by
    have h1R : 0 < 1 - R_paper := by linarith [hRp_Ioo.2]
    positivity
  unfold paperPhiWAlphaUnseparated at hRp_eq
  simp only [ht0, ↓reduceIte] at hRp_eq
  linarith

/-- Sharpness counterexample for Theorem 2.3 (eq. (2.24), p. 15) at $N = 3$ ($t = 1$): for
$f^*_\alpha \in \mathcal{W}^0_{\mathcal{H}}(\alpha)$ with $0 \le \alpha < 1$, $m \ge 1$, $\mu > 0$,
and $\lambda \ge 0$, there exists a root $R_{\mathrm{paper}} \in (0, 1)$ of
`paperPhiWAlphaUnseparated 3 m α μ lam 1 R_paper = 0`, and at $r = R_{\mathrm{paper}}$ we have
$S^{f^*_\alpha}_{\mu,\lambda,m,3}(R_{\mathrm{paper}}, R_{\mathrm{paper}}) <
d(f^*_\alpha(0), \partial f^*_\alpha(\mathbb{D}))$ strictly. -/
theorem errata_th2_3_sharpness_n1_defect
    {α μ lam : ℝ} (hα0 : 0 ≤ α) (hα1 : α < 1) (hμ : 0 < μ) (hlam : 0 ≤ lam)
    {m : ℕ} (hm : 1 ≤ m) :
    ∃ R_paper ∈ Ioo (0 : ℝ) 1,
      paperPhiWAlphaUnseparated 3 m α μ lam 1 R_paper = 0 ∧
      refinedBohrRogosinskiSum (extremalWAlphaFst α) extremalWAlphaSnd μ lam m 3
        (R_paper : ℂ) R_paper <
        boundaryDistAtZero (harmonicMap (extremalWAlphaFst α) extremalWAlphaSnd) := by
  simpa using errata_th2_3_sharpness_n1_defect_of_three_le hα0 hα1 hμ hlam hm (N := 3) (by decide)

/-- Unseparated determining function printed in Corollary 2.3(i) (Section 2.3, p. 14), using $2r$
instead of $r$ at $n = 1$ in $\mathcal{C}_{m, 1}(r)$ and $4r^2$ instead of $r^2$ at $n = 1$ in the
$\lambda$ series. -/
noncomputable def paperPhiWAlphaN1Unseparated (α : ℝ) (m : ℕ) (lam r : ℝ) : ℝ :=
  CAlpha α m 1 r + lam * (1 + r / (1 - r)) *
    ∑' k : ℕ, 4 * r ^ (2 * (k + 1)) /
      (α * ((k : ℝ) + 1) ^ 2 + (1 - α) * ((k : ℝ) + 1)) ^ 2

/-- Unseparated determining function printed in Corollary 2.3(ii) (Section 2.3, p. 14), using
$4r^2$ instead of $r^2$ at $n = 1$ in the $\lambda$ series. -/
noncomputable def paperPhiWAlphaN2Unseparated (α : ℝ) (m : ℕ) (lam r : ℝ) : ℝ :=
  CAlpha α m 2 r + lam * (1 + r / (1 - r)) *
    ∑' k : ℕ, 4 * r ^ (2 * (k + 1)) /
      (α * ((k : ℝ) + 1) ^ 2 + (1 - α) * ((k : ℝ) + 1)) ^ 2

private lemma paperPhiWAlphaN2Unseparated_eq_phiWAlpha (α : ℝ) (m : ℕ) (lam x : ℝ) :
    paperPhiWAlphaN2Unseparated α m lam x = phiWAlpha 2 m α 0 lam 0 x := by
  unfold paperPhiWAlphaN2Unseparated
  rw [phiWAlpha_def, CAlpha_def]
  simp only [Nat.cast_ofNat, ↓reduceIte, zero_add, Nat.cast_zero, add_zero]
  have hts : (∑' k : ℕ, 4 * x ^ (2 * (k + 1)) /
        (α * ((k : ℝ) + 1) ^ 2 + (1 - α) * ((k : ℝ) + 1)) ^ 2) =
      4 * ∑' k : ℕ, x ^ (2 * (k + 1)) /
        (α * ((k : ℝ) + 1) ^ 2 + (1 - α) * ((k : ℝ) + 1)) ^ 2 := by
    rw [← tsum_mul_left]; congr 1; ext k; ring
  rw [hts]
  ring

private lemma paperPhiWAlphaN2Unseparated_eq_repaired {α : ℝ} (hα0 : 0 ≤ α) (m : ℕ) (lam : ℝ)
    {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) :
    paperPhiWAlphaN2Unseparated α m lam r =
      phiWAlphaN2 α m lam r + 3 * lam * (r ^ 2 / (1 - r)) := by
  have hs : Summable (fun k : ℕ ↦ 4 * r ^ (2 * (k + 1)) /
      (α * ((k : ℝ) + 1) ^ 2 + (1 - α) * ((k : ℝ) + 1)) ^ 2) := by
    have h1 := (summable_pow_sq_div_wAlpha_denom_sq hα0 (by omega : 1 ≤ 1) hr0 hr1.le).mul_left 4
    refine h1.congr fun k ↦ ?_
    push_cast; ring
  unfold paperPhiWAlphaN2Unseparated
  rw [phiWAlphaN2_def, ← hs.sum_add_tsum_nat_add 1]
  simp only [Finset.sum_range_one, Nat.cast_zero, zero_add, one_pow, mul_one]
  have h1 : α + (1 - α) = 1 := by ring
  rw [h1, one_pow, div_one]
  have htail : (∑' k : ℕ, 4 * r ^ (2 * (k + 1 + 1)) /
        (α * ((↑(k + 1) : ℝ) + 1) ^ 2 + (1 - α) * ((↑(k + 1) : ℝ) + 1)) ^ 2) =
      ∑' k : ℕ, 4 * r ^ (2 * (k + 2)) /
        (α * ((k : ℝ) + 2) ^ 2 + (1 - α) * ((k : ℝ) + 2)) ^ 2 := by
    congr 1; ext k; push_cast; ring
  rw [htail]
  have h1r : 1 - r ≠ 0 := by linarith
  field_simp [h1r]
  ring

private lemma paperPhiWAlphaN1Unseparated_eq_two_mul_add {α : ℝ} (hα0 : 0 ≤ α) (m : ℕ) (lam : ℝ)
    {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) :
    paperPhiWAlphaN1Unseparated α m lam r =
      2 * r + paperPhiWAlphaN2Unseparated α m lam r := by
  have hden_ge : ∀ k : ℕ, (1 : ℝ) ≤ α * ((k : ℝ) + 1) ^ 2 + (1 - α) * ((k : ℝ) + 1) := by
    intro k
    have h1 := add_le_wAlpha_general_denom hα0 (by omega : 1 ≤ 1) k
    simp only [Nat.cast_one] at h1
    linarith [Nat.cast_nonneg (α := ℝ) k]
  have hs1 : Summable (fun k : ℕ ↦
      2 / (α * ((k : ℝ) + 1) ^ 2 + (1 - α) * ((k : ℝ) + 1)) * r ^ (k + 1)) := by
    refine Summable.of_nonneg_of_le (fun k ↦ by
      have : 0 ≤ α * ((k : ℝ) + 1) ^ 2 + (1 - α) * ((k : ℝ) + 1) := by linarith [hden_ge k]
      positivity) (fun k ↦ ?_) ((summable_geometric_of_lt_one hr0 hr1).mul_left 2)
    have hdg := hden_ge k
    have hcoeff : 2 / (α * ((k : ℝ) + 1) ^ 2 + (1 - α) * ((k : ℝ) + 1)) ≤ 2 := by
      rw [div_le_iff₀ (by linarith)]; linarith
    have hpow : r ^ (k + 1) ≤ r ^ k := pow_le_pow_of_le_one hr0 hr1.le (by omega)
    nlinarith [pow_nonneg hr0 (k + 1)]
  unfold paperPhiWAlphaN1Unseparated paperPhiWAlphaN2Unseparated
  rw [CAlpha_def, CAlpha_def]
  simp only [Nat.cast_one, Nat.cast_ofNat]
  rw [← hs1.sum_add_tsum_nat_add 1]
  simp only [Finset.sum_range_one, Nat.cast_zero, zero_add, one_pow, mul_one, pow_one]
  have h1 : α + (1 - α) = 1 := by ring
  rw [h1, div_one]
  have htail : (∑' k : ℕ, 2 / (α * ((↑(k + 1) : ℝ) + 1) ^ 2 + (1 - α) * ((↑(k + 1) : ℝ) + 1)) *
        r ^ (k + 1 + 1)) =
      ∑' k : ℕ, 2 / (α * ((k : ℝ) + 2) ^ 2 + (1 - α) * ((k : ℝ) + 2)) * r ^ (k + 2) := by
    congr 1; ext k; push_cast; ring
  rw [htail]
  ring

/-- Counterexample to the claimed sharpness of Corollary 2.3(i) (`main.tex`, p. 14): for all
$0 \le \alpha < 1$, $\mu, \lambda \ge 0$, and $1 \le m$, the printed equation has a unique root
$R_{\mathrm{paper}} \in (0, 1)$, at which $f^*_\alpha \in \mathcal{W}^0_{\mathcal{H}}(\alpha)$
satisfies $S^{f^*_\alpha}_{\mu, \lambda, m, 1}(R_{\mathrm{paper}}, R_{\mathrm{paper}}) =
d_\alpha - R_{\mathrm{paper}} - 3\lambda \frac{R_{\mathrm{paper}}^2}{1 - R_{\mathrm{paper}}} <
d(f^*_\alpha(0), \partial f^*_\alpha(\mathbb{D}))$, and $R_{\mathrm{paper}}$ lies strictly below
the true sharp radius `bohrRadiusWAlphaN1 α m lam` (even when $\lambda = 0$). -/
theorem errata_cor_2_3_i_sharpness_n1_defect
    {α μ lam : ℝ} (hα0 : 0 ≤ α) (hα1 : α < 1) (hlam : 0 ≤ lam) {m : ℕ} (hm : 1 ≤ m) :
    (∃! R_paper : ℝ, R_paper ∈ Ioo (0 : ℝ) 1 ∧
      paperPhiWAlphaN1Unseparated α m lam R_paper = 0) ∧
    ∀ R_paper ∈ Ioo (0 : ℝ) 1,
      paperPhiWAlphaN1Unseparated α m lam R_paper = 0 →
      refinedBohrRogosinskiSum (extremalWAlphaFst α) extremalWAlphaSnd μ lam m 1
        (R_paper : ℂ) R_paper =
        boundaryDistAtZero (harmonicMap (extremalWAlphaFst α) extremalWAlphaSnd) -
          R_paper - 3 * lam * (R_paper ^ 2 / (1 - R_paper)) ∧
      refinedBohrRogosinskiSum (extremalWAlphaFst α) extremalWAlphaSnd μ lam m 1
        (R_paper : ℂ) R_paper <
        boundaryDistAtZero (harmonicMap (extremalWAlphaFst α) extremalWAlphaSnd) ∧
      R_paper < bohrRadiusWAlphaN1 α m lam := by
  have hex : ∃! R_paper : ℝ, R_paper ∈ Ioo (0 : ℝ) 1 ∧
      paperPhiWAlphaN1Unseparated α m lam R_paper = 0 := by
    set R₂ := bohrRadiusWAlpha 2 m α 0 lam 0
    obtain ⟨hR₂, hroot₂⟩ := bohrRadiusWAlpha_spec (by omega : 2 ≤ 2) hm hα0 le_rfl hlam 0
    have hcont : ContinuousOn (paperPhiWAlphaN1Unseparated α m lam) (Ico 0 1) := by
      refine ((continuousOn_id.const_mul 2).add
        (continuousOn_phiWAlpha (by omega : 2 ≤ 2) m hα0 0 lam 0)).congr fun r hr ↦ ?_
      rw [paperPhiWAlphaN1Unseparated_eq_two_mul_add hα0 m lam hr.1 hr.2,
        paperPhiWAlphaN2Unseparated_eq_phiWAlpha]
      rfl
    have hmono : StrictMonoOn (paperPhiWAlphaN1Unseparated α m lam) (Ico 0 1) := by
      intro r₁ hr₁ r₂ hr₂ hlt
      rw [paperPhiWAlphaN1Unseparated_eq_two_mul_add hα0 m lam hr₁.1 hr₁.2,
        paperPhiWAlphaN1Unseparated_eq_two_mul_add hα0 m lam hr₂.1 hr₂.2,
        paperPhiWAlphaN2Unseparated_eq_phiWAlpha, paperPhiWAlphaN2Unseparated_eq_phiWAlpha]
      have h1 := strictMonoOn_phiWAlpha (by omega : 2 ≤ 2) hm hα0 le_rfl hlam 0 hr₁ hr₂ hlt
      linarith
    have hneg : paperPhiWAlphaN1Unseparated α m lam 0 < 0 := by
      rw [paperPhiWAlphaN1Unseparated_eq_two_mul_add hα0 m lam le_rfl zero_lt_one,
        paperPhiWAlphaN2Unseparated_eq_phiWAlpha, phiWAlpha_def, upperBoundWAlpha_def]
      have hm0 : m ≠ 0 := by omega
      have ht0 : ∀ k : ℕ, 2 * (k + (0 + 1)) ≠ 0 := fun _ ↦ by omega
      simp only [Nat.cast_ofNat, zero_pow (Nat.succ_ne_zero _), zero_pow hm0,
        zero_pow (ht0 _), zero_div, mul_zero, tsum_zero, ↓reduceIte, add_zero, sub_zero,
        zero_sub]
      linarith [(lowerDistWAlpha_pos_and_lt_one hα0).1]
    have hpos : 0 < paperPhiWAlphaN1Unseparated α m lam R₂ := by
      rw [paperPhiWAlphaN1Unseparated_eq_two_mul_add hα0 m lam hR₂.1.le hR₂.2,
        paperPhiWAlphaN2Unseparated_eq_phiWAlpha, hroot₂]
      linarith [hR₂.1]
    obtain ⟨R, hR_Icc, hR_eq⟩ := intermediate_value_Icc hR₂.1.le
      (hcont.mono (Icc_subset_Ico_right hR₂.2)) ⟨hneg.le, hpos.le⟩
    have hR_ne0 : R ≠ 0 := fun h ↦ by rw [h] at hR_eq; linarith
    have hR_neR₂ : R ≠ R₂ := fun h ↦ by rw [h] at hR_eq; linarith
    have hR_Ioo : R ∈ Ioo (0 : ℝ) 1 :=
      ⟨lt_of_le_of_ne hR_Icc.1 hR_ne0.symm, (lt_of_le_of_ne hR_Icc.2 hR_neR₂).trans hR₂.2⟩
    refine ⟨R, ⟨hR_Ioo, hR_eq⟩, fun R' ⟨hR'_Ioo, hR'_eq⟩ ↦ ?_⟩
    rcases lt_trichotomy R' R with hlt | rfl | hgt
    · have := hmono (Ioo_subset_Ico_self hR'_Ioo) (Ioo_subset_Ico_self hR_Ioo) hlt
      linarith
    · rfl
    · have := hmono (Ioo_subset_Ico_self hR_Ioo) (Ioo_subset_Ico_self hR'_Ioo) hgt
      linarith
  refine ⟨hex, fun R_paper hRp hRp_eq ↦ ?_⟩
  have hrel1 := paperPhiWAlphaN1Unseparated_eq_two_mul_add hα0 m lam hRp.1.le hRp.2
  have hrel2 := paperPhiWAlphaN2Unseparated_eq_repaired hα0 m lam hRp.1.le hRp.2
  have hrel12 : phiWAlphaN1 α m lam R_paper = R_paper + phiWAlphaN2 α m lam R_paper := by
    rw [phiWAlphaN1_def, phiWAlphaN2_def]; ring
  have heval := refinedBohrRogosinskiSum_extremalWAlpha_N1 hα0 m μ lam hRp.1.le hRp.2
  have hdist := boundaryDistAtZero_extremalWAlpha hα0 hα1
  have hq_nonneg : 0 ≤ 3 * lam * (R_paper ^ 2 / (1 - R_paper)) :=
    mul_nonneg (by linarith) (div_nonneg (sq_nonneg R_paper) (by linarith [hRp.2]))
  have hphi_neg : phiWAlphaN1 α m lam R_paper < 0 := by linarith [hRp.1]
  obtain ⟨hR_sharp, hR_sharp_eq⟩ := bohrRadiusWAlphaN1_spec hα0 hlam hm
  have hlt_sharp : R_paper < bohrRadiusWAlphaN1 α m lam := by
    by_contra! hge
    have hle := (strictMonoOn_phiWAlphaN1 hα0 hlam hm).monotoneOn
      ⟨hR_sharp.1.le, hR_sharp.2⟩ ⟨hRp.1.le, hRp.2⟩ hge
    linarith
  exact ⟨by linarith, by linarith [hRp.1], hlt_sharp⟩

/-- Counterexample to the claimed sharpness of Corollary 2.3(ii) (`main.tex`, p. 14): for all
$0 \le \alpha < 1$, $\mu \ge 0$, $\lambda > 0$, and $1 \le m$, the printed equation has a unique
root $R_{\mathrm{paper}} \in (0, 1)$, at which $f^*_\alpha \in \mathcal{W}^0_{\mathcal{H}}(\alpha)$
satisfies $S^{f^*_\alpha}_{\mu, \lambda, m, 2}(R_{\mathrm{paper}}, R_{\mathrm{paper}}) =
d_\alpha - 3\lambda \frac{R_{\mathrm{paper}}^2}{1 - R_{\mathrm{paper}}} <
d(f^*_\alpha(0), \partial f^*_\alpha(\mathbb{D}))$, and $R_{\mathrm{paper}}$ lies strictly below
the true sharp radius `bohrRadiusWAlphaN2 α m lam`. -/
theorem errata_cor_2_3_ii_sharpness_n1_defect
    {α μ lam : ℝ} (hα0 : 0 ≤ α) (hα1 : α < 1) (hlam : 0 < lam) {m : ℕ} (hm : 1 ≤ m) :
    (∃! R_paper : ℝ, R_paper ∈ Ioo (0 : ℝ) 1 ∧
      paperPhiWAlphaN2Unseparated α m lam R_paper = 0) ∧
    ∀ R_paper ∈ Ioo (0 : ℝ) 1,
      paperPhiWAlphaN2Unseparated α m lam R_paper = 0 →
      refinedBohrRogosinskiSum (extremalWAlphaFst α) extremalWAlphaSnd μ lam m 2
        (R_paper : ℂ) R_paper =
        boundaryDistAtZero (harmonicMap (extremalWAlphaFst α) extremalWAlphaSnd) -
          3 * lam * (R_paper ^ 2 / (1 - R_paper)) ∧
      refinedBohrRogosinskiSum (extremalWAlphaFst α) extremalWAlphaSnd μ lam m 2
        (R_paper : ℂ) R_paper <
        boundaryDistAtZero (harmonicMap (extremalWAlphaFst α) extremalWAlphaSnd) ∧
      R_paper < bohrRadiusWAlphaN2 α m lam := by
  have hex : ∃! R_paper : ℝ, R_paper ∈ Ioo (0 : ℝ) 1 ∧
      paperPhiWAlphaN2Unseparated α m lam R_paper = 0 := by
    simp_rw [paperPhiWAlphaN2Unseparated_eq_phiWAlpha]
    exact existsUnique_bohrRadiusWAlpha (by omega : 2 ≤ 2) hm hα0 le_rfl hlam.le 0
  refine ⟨hex, fun R_paper hRp hRp_eq ↦ ?_⟩
  have hrel2 := paperPhiWAlphaN2Unseparated_eq_repaired hα0 m lam hRp.1.le hRp.2
  have heval := refinedBohrRogosinskiSum_extremalWAlpha_N2 hα0 m μ lam hRp.1.le hRp.2
  have hdist := boundaryDistAtZero_extremalWAlpha hα0 hα1
  have hq_pos : 0 < 3 * lam * (R_paper ^ 2 / (1 - R_paper)) :=
    mul_pos (by linarith) (div_pos (pow_pos hRp.1 2) (by linarith [hRp.2]))
  have hphi_neg : phiWAlphaN2 α m lam R_paper < 0 := by linarith
  obtain ⟨hR_sharp, hR_sharp_eq⟩ := bohrRadiusWAlphaN2_spec hα0 hlam.le hm
  have hlt_sharp : R_paper < bohrRadiusWAlphaN2 α m lam := by
    by_contra! hge
    have hle := (strictMonoOn_phiWAlphaN2 hα0 hlam.le hm).monotoneOn
      ⟨hR_sharp.1.le, hR_sharp.2⟩ ⟨hRp.1.le, hRp.2⟩ hge
    linarith
  exact ⟨by linarith, by linarith, hlt_sharp⟩

/-- Uncorrected determining function for Corollary 2.3(iii) (Section 2.3, p. 14), omitting the
factor $\mu$ in front of $\frac{r^3}{1-r}$. -/
noncomputable def paperPhiWAlphaN3MissingMu (α : ℝ) (m : ℕ) (lam r : ℝ) : ℝ :=
  CAlpha α m 3 r + r ^ 3 / (1 - r) +
    lam * (1 + r / (1 - r)) *
      ∑' k : ℕ, 4 * r ^ (2 * (k + 2)) /
        (α * ((k : ℝ) + 2) ^ 2 + (1 - α) * ((k : ℝ) + 2)) ^ 2

/-- For $0 \le \alpha < 1$, $m \ge 1$, $\mu = 2$, and $\lambda = 0$, there exists a root
$R_{\mathrm{paper}} \in (0, 1)$ of `paperPhiWAlphaN3MissingMu α m 0 R_paper = 0`, and the genuine
extremal mapping $f^*_\alpha \in \mathcal{W}^0_{\mathcal{H}}(\alpha)$ violates the inequality of
Corollary 2.3(iii) at $r = R_{\mathrm{paper}}$ because $\mu - 1 = 1 > 0$. -/
theorem errata_cor_2_3_iii_missing_mu
    {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α < 1) {m : ℕ} (hm : 1 ≤ m) :
    ∃ R_paper ∈ Ioo (0 : ℝ) 1,
      paperPhiWAlphaN3MissingMu α m 0 R_paper = 0 ∧
      IsClassWAlpha α (extremalWAlphaFst α) extremalWAlphaSnd ∧
      boundaryDistAtZero (harmonicMap (extremalWAlphaFst α) extremalWAlphaSnd) <
        refinedBohrRogosinskiSum (extremalWAlphaFst α) extremalWAlphaSnd 2 0 m 3
          (R_paper : ℂ) R_paper := by
  have heq1 : ∀ x : ℝ, paperPhiWAlphaN3MissingMu α m 0 x = phiWAlpha 3 m α 1 0 1 x := by
    intro x
    unfold paperPhiWAlphaN3MissingMu
    rw [phiWAlpha_def, CAlpha_def]
    have hemp : Finset.Icc 2 1 = ∅ := by decide
    rw [hemp]
    simp only [Nat.cast_ofNat, one_ne_zero, ↓reduceIte, Finset.sum_empty, mul_zero, add_zero,
      mul_one, zero_mul]
    ring
  set R_paper := bohrRadiusWAlpha 3 m α 1 0 1
  obtain ⟨hR, hroot1⟩ := bohrRadiusWAlpha_spec (by omega : 2 ≤ 3) hm hα0 zero_le_one le_rfl 1
  have hroot : paperPhiWAlphaN3MissingMu α m 0 R_paper = 0 := by rw [heq1]; exact hroot1
  refine ⟨R_paper, hR, hroot, isClassWAlpha_extremalWAlpha hα0, ?_⟩
  have heval := refinedBohrRogosinskiSum_extremalWAlpha_of_three_le hα0 (by omega : 3 ≤ 3)
    (m := m) 2 0 hR.1.le hR.2
  have h1 : (3 - 1 : ℕ) / 2 = 1 := by norm_num
  rw [h1] at heval
  have hdist := boundaryDistAtZero_extremalWAlpha hα0 hα1
  have hrel : phiWAlpha 3 m α 2 0 1 R_paper =
      paperPhiWAlphaN3MissingMu α m 0 R_paper + R_paper ^ 3 / (1 - R_paper) := by
    unfold paperPhiWAlphaN3MissingMu
    rw [phiWAlpha_def, CAlpha_def]
    have hemp : Finset.Icc 2 1 = ∅ := by decide
    rw [hemp]
    simp only [Nat.cast_ofNat, one_ne_zero, ↓reduceIte, Finset.sum_empty, mul_zero, add_zero,
      mul_one, zero_mul]
    ring
  have hpos : 0 < R_paper ^ 3 / (1 - R_paper) := by
    have h1R : 0 < 1 - R_paper := by linarith [hR.2]
    have hR0 : 0 < R_paper := hR.1
    positivity
  linarith

/-- Uncorrected determining function for Corollary 2.3(iv) (Section 2.3, p. 14), omitting the
factor $\mu$ in front of $\frac{r^4}{1-r}$. -/
noncomputable def paperPhiWAlphaN4MissingMu (α : ℝ) (m : ℕ) (lam r : ℝ) : ℝ :=
  CAlpha α m 4 r + r ^ 4 / (1 - r) +
    lam * (1 + r / (1 - r)) *
      ∑' k : ℕ, 4 * r ^ (2 * (k + 2)) /
        (α * ((k : ℝ) + 2) ^ 2 + (1 - α) * ((k : ℝ) + 2)) ^ 2

/-- For $0 \le \alpha < 1$, $m \ge 1$, $\mu = 2$, and $\lambda = 0$, there exists a root
$R_{\mathrm{paper}} \in (0, 1)$ of `paperPhiWAlphaN4MissingMu α m 0 R_paper = 0`, and the genuine
extremal mapping $f^*_\alpha \in \mathcal{W}^0_{\mathcal{H}}(\alpha)$ violates the inequality of
Corollary 2.3(iv) at $r = R_{\mathrm{paper}}$ because $\mu - 1 = 1 > 0$. -/
theorem errata_cor_2_3_iv_missing_mu
    {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α < 1) {m : ℕ} (hm : 1 ≤ m) :
    ∃ R_paper ∈ Ioo (0 : ℝ) 1,
      paperPhiWAlphaN4MissingMu α m 0 R_paper = 0 ∧
      IsClassWAlpha α (extremalWAlphaFst α) extremalWAlphaSnd ∧
      boundaryDistAtZero (harmonicMap (extremalWAlphaFst α) extremalWAlphaSnd) <
        refinedBohrRogosinskiSum (extremalWAlphaFst α) extremalWAlphaSnd 2 0 m 4
          (R_paper : ℂ) R_paper := by
  have heq1 : ∀ x : ℝ, paperPhiWAlphaN4MissingMu α m 0 x = phiWAlpha 4 m α 1 0 1 x := by
    intro x
    unfold paperPhiWAlphaN4MissingMu
    rw [phiWAlpha_def, CAlpha_def]
    have hemp : Finset.Icc 2 1 = ∅ := by decide
    rw [hemp]
    simp only [Nat.cast_ofNat, one_ne_zero, ↓reduceIte, Finset.sum_empty, mul_zero, add_zero,
      mul_one, zero_mul]
    ring
  set R_paper := bohrRadiusWAlpha 4 m α 1 0 1
  obtain ⟨hR, hroot1⟩ := bohrRadiusWAlpha_spec (by omega : 2 ≤ 4) hm hα0 zero_le_one le_rfl 1
  have hroot : paperPhiWAlphaN4MissingMu α m 0 R_paper = 0 := by rw [heq1]; exact hroot1
  refine ⟨R_paper, hR, hroot, isClassWAlpha_extremalWAlpha hα0, ?_⟩
  have heval := refinedBohrRogosinskiSum_extremalWAlpha_of_three_le hα0 (by omega : 3 ≤ 4)
    (m := m) 2 0 hR.1.le hR.2
  have h1 : (4 - 1 : ℕ) / 2 = 1 := by norm_num
  rw [h1] at heval
  have hdist := boundaryDistAtZero_extremalWAlpha hα0 hα1
  have hrel : phiWAlpha 4 m α 2 0 1 R_paper =
      paperPhiWAlphaN4MissingMu α m 0 R_paper + R_paper ^ 4 / (1 - R_paper) := by
    unfold paperPhiWAlphaN4MissingMu
    rw [phiWAlpha_def, CAlpha_def]
    have hemp : Finset.Icc 2 1 = ∅ := by decide
    rw [hemp]
    simp only [Nat.cast_ofNat, one_ne_zero, ↓reduceIte, Finset.sum_empty, mul_zero, add_zero,
      mul_one, zero_mul]
    ring
  have hpos : 0 < R_paper ^ 4 / (1 - R_paper) := by
    have h1R : 0 < 1 - R_paper := by linarith [hR.2]
    have hR0 : 0 < R_paper := hR.1
    positivity
  linarith

end ErrataTheorem23AndCorollary23

/-! ### Discrepancy 7: Eq. (2.1) Radial Liminf vs. Topological Boundary Distance -/

section Eq21VsTopologicalBoundaryDist

/-- **Sharpness of Corollary 2.2(i)** for `topologicalBoundaryDistAtZero` on
$0 < M \le \frac{1}{2\log 2}$. -/
theorem sharpness_cor_2_2_N1_topological_of_le
    {M μ lam : ℝ} (hM : 0 < M) (hM_le : M ≤ 1 / (2 * Real.log 2))
    (hlam : 0 ≤ lam) {m : ℕ} (hm : 1 ≤ m) :
    let R := bohrRadiusPMN1 m M lam
    refinedBohrRogosinskiSum (extremalPMFst M) extremalPMSnd μ lam m 1 (R : ℂ) R =
      topologicalBoundaryDistAtZero (harmonicMap (extremalPMFst M) extremalPMSnd) ∧
    ∀ r ∈ Ioo R 1,
      topologicalBoundaryDistAtZero (harmonicMap (extremalPMFst M) extremalPMSnd) <
        refinedBohrRogosinskiSum (extremalPMFst M) extremalPMSnd μ lam m 1 (r : ℂ) r := by
  have hM_upper := hM_le.trans_lt one_div_two_mul_log_two_lt
  have hsh := sharpness_cor_2_2_N1 hM hM_upper hlam hm (μ := μ)
  rwa [boundaryDistAtZero_extremalPM hM hM_upper,
    ← topologicalBoundaryDistAtZero_extremalPM_of_le hM hM_le] at hsh

/-- **Sharpness of Corollary 2.2(ii)** for `topologicalBoundaryDistAtZero` on
$0 < M \le \frac{1}{2\log 2}$. -/
theorem sharpness_cor_2_2_N2_topological_of_le
    {M μ lam : ℝ} (hM : 0 < M) (hM_le : M ≤ 1 / (2 * Real.log 2))
    (hlam : 0 ≤ lam) {m : ℕ} (hm : 1 ≤ m) :
    let R := bohrRadiusPMN2 m M lam
    refinedBohrRogosinskiSum (extremalPMFst M) extremalPMSnd μ lam m 2 (R : ℂ) R =
      topologicalBoundaryDistAtZero (harmonicMap (extremalPMFst M) extremalPMSnd) ∧
    ∀ r ∈ Ioo R 1,
      topologicalBoundaryDistAtZero (harmonicMap (extremalPMFst M) extremalPMSnd) <
        refinedBohrRogosinskiSum (extremalPMFst M) extremalPMSnd μ lam m 2 (r : ℂ) r := by
  have hM_upper := hM_le.trans_lt one_div_two_mul_log_two_lt
  have hsh := sharpness_cor_2_2_N2 hM hM_upper hlam hm (μ := μ)
  rwa [boundaryDistAtZero_extremalPM hM hM_upper,
    ← topologicalBoundaryDistAtZero_extremalPM_of_le hM hM_le] at hsh

/-- **Sharpness of Corollary 2.2(iii)** for `topologicalBoundaryDistAtZero` on
$0 < M \le \frac{1}{2\log 2}$. -/
theorem sharpness_cor_2_2_N3_topological_of_le
    {M μ lam : ℝ} (hM : 0 < M) (hM_le : M ≤ 1 / (2 * Real.log 2))
    (hμ : 0 ≤ μ) (hlam : 0 ≤ lam) {m : ℕ} (hm : 1 ≤ m) :
    let R := bohrRadiusPMN3 m M μ lam
    refinedBohrRogosinskiSum (extremalPMFst M) extremalPMSnd μ lam m 3 (R : ℂ) R =
      topologicalBoundaryDistAtZero (harmonicMap (extremalPMFst M) extremalPMSnd) ∧
    ∀ r ∈ Ioo R 1,
      topologicalBoundaryDistAtZero (harmonicMap (extremalPMFst M) extremalPMSnd) <
        refinedBohrRogosinskiSum (extremalPMFst M) extremalPMSnd μ lam m 3 (r : ℂ) r := by
  have hM_upper := hM_le.trans_lt one_div_two_mul_log_two_lt
  have hsh := sharpness_cor_2_2_N3 hM hM_upper hμ hlam hm
  rwa [boundaryDistAtZero_extremalPM hM hM_upper,
    ← topologicalBoundaryDistAtZero_extremalPM_of_le hM hM_le] at hsh

/-- **Sharpness of Corollary 2.2(iv)** for `topologicalBoundaryDistAtZero` on
$0 < M \le \frac{1}{2\log 2}$. -/
theorem sharpness_cor_2_2_N4_topological_of_le
    {M μ lam : ℝ} (hM : 0 < M) (hM_le : M ≤ 1 / (2 * Real.log 2))
    (hμ : 0 ≤ μ) (hlam : 0 ≤ lam) {m : ℕ} (hm : 1 ≤ m) :
    let R := bohrRadiusPMN4 m M μ lam
    refinedBohrRogosinskiSum (extremalPMFst M) extremalPMSnd μ lam m 4 (R : ℂ) R =
      topologicalBoundaryDistAtZero (harmonicMap (extremalPMFst M) extremalPMSnd) ∧
    ∀ r ∈ Ioo R 1,
      topologicalBoundaryDistAtZero (harmonicMap (extremalPMFst M) extremalPMSnd) <
        refinedBohrRogosinskiSum (extremalPMFst M) extremalPMSnd μ lam m 4 (r : ℂ) r := by
  have hM_upper := hM_le.trans_lt one_div_two_mul_log_two_lt
  have hsh := sharpness_cor_2_2_N4 hM hM_upper hμ hlam hm
  rwa [boundaryDistAtZero_extremalPM hM hM_upper,
    ← topologicalBoundaryDistAtZero_extremalPM_of_le hM hM_le] at hsh

private lemma extremalPMFst_real {M x : ℝ} (hx : x < 1) :
    extremalPMFst M (x : ℂ) = ((x + 2 * M * (x + (1 - x) * Real.log (1 - x)) : ℝ) : ℂ) := by
  rw [extremalPMFst_def]
  have h1x : 0 < 1 - x := sub_pos.mpr hx
  rw [show (1 : ℂ) - (x : ℂ) = ((1 - x : ℝ) : ℂ) by push_cast; ring,
    ← Complex.ofReal_log h1x.le]
  push_cast
  ring

private lemma hasDerivAt_extremalPM_real (M : ℝ) {x : ℝ} (hx : x < 1) :
    HasDerivAt (fun s : ℝ ↦ s + 2 * M * (s + (1 - s) * Real.log (1 - s)))
      (1 - 2 * M * Real.log (1 - x)) x := by
  have h1x : 0 < 1 - x := sub_pos.mpr hx
  have hlin : HasDerivAt (fun s : ℝ ↦ 1 - s) (-1) x := by
    simpa using (hasDerivAt_id x).const_sub 1
  have hlog : HasDerivAt (fun s : ℝ ↦ Real.log (1 - s)) ((1 - x)⁻¹ * (-1)) x :=
    (Real.hasDerivAt_log h1x.ne').comp x hlin
  have hprod := hlin.mul hlog
  refine ((hasDerivAt_id x).add (((hasDerivAt_id x).add hprod).const_mul (2 * M))).congr_deriv ?_
  field_simp [h1x.ne']
  ring

/-- On `1 / (2 log 2) < M`, the extremal mapping `f_M` has a critical point at
`x₀ = 1 - exp (1 / (2 * M)) ∈ (-1, 0)`. -/
theorem extremalPM_deriv_eq_zero_at_crit {M : ℝ} (hM_gt : 1 / (2 * Real.log 2) < M) :
    1 - Real.exp (1 / (2 * M)) ∈ Ioo (-1 : ℝ) 0 ∧
    deriv (extremalPMFst M) (((1 - Real.exp (1 / (2 * M)) : ℝ) : ℂ)) = 0 := by
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hM : 0 < M := lt_trans (by positivity) hM_gt
  have hexp_gt1 : 1 < Real.exp (1 / (2 * M)) := Real.one_lt_exp_iff.mpr (by positivity)
  have hdiv_lt : 1 / (2 * M) < Real.log 2 := by
    rw [div_lt_iff₀ (by positivity)]
    have h1 := (div_lt_iff₀ (by positivity)).mp hM_gt
    nlinarith
  have hexp_lt2 : Real.exp (1 / (2 * M)) < 2 := (Real.lt_log_iff_exp_lt (by norm_num)).mp hdiv_lt
  set x₀ : ℝ := 1 - Real.exp (1 / (2 * M))
  have hx₀ : x₀ ∈ Ioo (-1 : ℝ) 0 := ⟨by linarith, by linarith⟩
  refine ⟨hx₀, ?_⟩
  have hx₀_ball : (x₀ : ℂ) ∈ ball (0 : ℂ) 1 := by
    rw [mem_ball_zero_iff, Complex.norm_real, Real.norm_eq_abs, abs_lt]
    exact ⟨hx₀.1, by linarith [hx₀.2]⟩
  rw [deriv_extremalPMFst M hx₀_ball]
  rw [show (1 : ℂ) - (x₀ : ℂ) = ((Real.exp (1 / (2 * M)) : ℝ) : ℂ) by
    dsimp [x₀]; push_cast; ring]
  rw [← Complex.ofReal_log (Real.exp_pos _).le, Real.log_exp]
  push_cast
  field_simp [hM.ne']
  ring

/-- For `1 / (2 log 2) < M < 1 / (2 (log 4 - 1))`, the radial-liminf boundary value
`-(1 + 2M(1 - 2 log 2))` of `f_M` lies strictly in the interior of `f_M(𝔻)` because `f_M` turns
around at `x₀ = 1 - exp(1/(2M))` and assumes that value again at some `x₁ ∈ (x₀, 0)` where
`f_M'(x₁) ≠ 0`. -/
theorem extremalPM_boundaryLimit_mem_interior {M : ℝ}
    (hM_gt : 1 / (2 * Real.log 2) < M) (hM_upper : M < 1 / (2 * (Real.log 4 - 1))) :
    -((1 + 2 * M * (1 - 2 * Real.log 2) : ℝ) : ℂ) ∈
      interior (harmonicMap (extremalPMFst M) extremalPMSnd '' ball (0 : ℂ) 1) := by
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hM : 0 < M := lt_trans (by positivity) hM_gt
  have hcrit := (extremalPM_deriv_eq_zero_at_crit hM_gt).1
  set x₀ : ℝ := 1 - Real.exp (1 / (2 * M))
  let g_real : ℝ → ℝ := fun x ↦ x + 2 * M * (x + (1 - x) * Real.log (1 - x))
  have hg_cont : ContinuousOn g_real (Icc (-1) x₀) := fun x hx ↦
    (hasDerivAt_extremalPM_real M (by linarith [hx.2, hcrit.2])).continuousAt.continuousWithinAt
  have hg_anti : StrictAntiOn g_real (Icc (-1) x₀) := by
    refine strictAntiOn_of_deriv_neg (convex_Icc (-1) x₀) hg_cont fun x hx ↦ ?_
    rw [interior_Icc] at hx
    rw [(hasDerivAt_extremalPM_real M (by linarith [hx.2, hcrit.2])).deriv]
    have hexp_lt : Real.exp (1 / (2 * M)) < 1 - x := by dsimp [x₀] at hx; linarith [hx.2]
    have hlog_gt : 1 / (2 * M) < Real.log (1 - x) :=
      (Real.lt_log_iff_exp_lt (by linarith [hx.2, hcrit.2])).mpr hexp_lt
    have hmul : 1 < 2 * M * Real.log (1 - x) := by
      calc (1 : ℝ) = 2 * M * (1 / (2 * M)) := by field_simp [hM.ne']
        _ < 2 * M * Real.log (1 - x) := mul_lt_mul_of_pos_left hlog_gt (by positivity)
    linarith
  have hg_m1 : g_real (-1) = -(1 + 2 * M * (1 - 2 * Real.log 2)) := by
    have hlog4 : Real.log 4 = 2 * Real.log 2 := by
      rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow, Nat.cast_ofNat]
    dsimp [g_real]
    rw [show (1 : ℝ) - (-1) = 2 by norm_num]
    ring
  have hg_x₀_lt : g_real x₀ < -(1 + 2 * M * (1 - 2 * Real.log 2)) := by
    rw [← hg_m1]
    exact hg_anti ⟨le_rfl, hcrit.1.le⟩ ⟨hcrit.1.le, le_rfl⟩ hcrit.1
  have hg_0 : g_real 0 = 0 := by simp [g_real]
  have hL_pos : 0 < 1 + 2 * M * (1 - 2 * Real.log 2) := one_add_two_mul_M_pos hM_upper
  have hg_cont0 : ContinuousOn g_real (Icc x₀ 0) :=
    fun x hx ↦ (hasDerivAt_extremalPM_real M (by linarith [hx.2])).continuousAt.continuousWithinAt
  obtain ⟨x₁, hx₁_Icc, hx₁_eq⟩ := intermediate_value_Icc hcrit.2.le hg_cont0
    ⟨hg_x₀_lt.le, by linarith [hg_0, hL_pos]⟩
  have hx₁_Ioo : x₁ ∈ Ioo x₀ 0 := by
    refine ⟨lt_of_le_of_ne hx₁_Icc.1 ?_, lt_of_le_of_ne hx₁_Icc.2 ?_⟩
    · rintro rfl; linarith
    · rintro rfl; linarith
  have hx₁_ball : (x₁ : ℂ) ∈ ball (0 : ℂ) 1 := by
    rw [mem_ball_zero_iff, Complex.norm_real, Real.norm_eq_abs, abs_lt]
    exact ⟨by linarith [hcrit.1, hx₁_Ioo.1], by linarith [hx₁_Ioo.2]⟩
  have hf := isClassPM_extremalPM hM
  have h1x₁ : 0 < 1 - x₁ := by linarith [hx₁_Ioo.2]
  have h1x₁_lt : 1 - x₁ < Real.exp (1 / (2 * M)) := by dsimp [x₀] at hx₁_Ioo; linarith [hx₁_Ioo.1]
  have hlog_lt : Real.log (1 - x₁) < 1 / (2 * M) := (Real.log_lt_iff_lt_exp h1x₁).mpr h1x₁_lt
  have hderiv_pos : 0 < 1 - 2 * M * Real.log (1 - x₁) := by
    have hmul : 2 * M * Real.log (1 - x₁) < 1 := by
      calc 2 * M * Real.log (1 - x₁)
          < 2 * M * (1 / (2 * M)) := mul_lt_mul_of_pos_left hlog_lt (by positivity)
        _ = 1 := by field_simp [hM.ne']
    linarith
  have hderiv_ne : deriv (extremalPMFst M) (x₁ : ℂ) ≠ 0 := by
    rw [deriv_extremalPMFst M hx₁_ball]
    rw [show (1 : ℂ) - (x₁ : ℂ) = ((1 - x₁ : ℝ) : ℂ) by push_cast; ring,
      ← Complex.ofReal_log h1x₁.le]
    rw [show (1 : ℂ) - 2 * (M : ℂ) * ((Real.log (1 - x₁) : ℝ) : ℂ) =
        ((1 - 2 * M * Real.log (1 - x₁) : ℝ) : ℂ) by push_cast; ring]
    exact Complex.ofReal_ne_zero.mpr hderiv_pos.ne'
  have hg_snd0 : deriv extremalPMSnd (x₁ : ℂ) = 0 := by
    change deriv (fun _ : ℂ ↦ (0 : ℂ)) (x₁ : ℂ) = 0; simp
  have hjac : ‖deriv extremalPMSnd (x₁ : ℂ)‖ < ‖deriv (extremalPMFst M) (x₁ : ℂ)‖ := by
    rw [hg_snd0, norm_zero]
    exact norm_pos_iff.mpr hderiv_ne
  have hint := harmonicMap_mem_interior_of_norm_deriv_lt hf.1.1.1 hf.1.1.2.1 hx₁_ball hjac
  have hf_val : harmonicMap (extremalPMFst M) extremalPMSnd (x₁ : ℂ) =
      -((1 + 2 * M * (1 - 2 * Real.log 2) : ℝ) : ℂ) := by
    rw [harmonicMap_extremalPM, extremalPMFst_real (by linarith [hx₁_Ioo.2])]
    change ((g_real x₁ : ℝ) : ℂ) = _
    rw [hx₁_eq]
    push_cast
    ring
  rwa [hf_val] at hint

/-- On `1 / (2 log 2) < M`, the extremal mapping `f_M` fails to be univalent on `ball 0 1`. -/
theorem extremalPM_not_injOn_of_gt {M : ℝ} (hM_gt : 1 / (2 * Real.log 2) < M) :
    ¬ Set.InjOn (harmonicMap (extremalPMFst M) extremalPMSnd) (ball (0 : ℂ) 1) := by
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hM : 0 < M := lt_trans (by positivity) hM_gt
  have hcrit := (extremalPM_deriv_eq_zero_at_crit hM_gt).1
  set x₀ : ℝ := 1 - Real.exp (1 / (2 * M))
  let g_real : ℝ → ℝ := fun x ↦ x + 2 * M * (x + (1 - x) * Real.log (1 - x))
  have hg_cont1 : ContinuousOn g_real (Icc (-1) x₀) := fun x hx ↦
    (hasDerivAt_extremalPM_real M (by linarith [hx.2, hcrit.2])).continuousAt.continuousWithinAt
  have hg_cont2 : ContinuousOn g_real (Icc x₀ 0) :=
    fun x hx ↦ (hasDerivAt_extremalPM_real M (by linarith [hx.2])).continuousAt.continuousWithinAt
  have hg_anti : StrictAntiOn g_real (Icc (-1) x₀) := by
    refine strictAntiOn_of_deriv_neg (convex_Icc (-1) x₀) hg_cont1 fun x hx ↦ ?_
    rw [interior_Icc] at hx
    rw [(hasDerivAt_extremalPM_real M (by linarith [hx.2, hcrit.2])).deriv]
    have hexp_lt : Real.exp (1 / (2 * M)) < 1 - x := by dsimp [x₀] at hx; linarith [hx.2]
    have hlog_gt : 1 / (2 * M) < Real.log (1 - x) :=
      (Real.lt_log_iff_exp_lt (by linarith [hx.2, hcrit.2])).mpr hexp_lt
    have hmul : 1 < 2 * M * Real.log (1 - x) := by
      calc (1 : ℝ) = 2 * M * (1 / (2 * M)) := by field_simp [hM.ne']
        _ < 2 * M * Real.log (1 - x) := mul_lt_mul_of_pos_left hlog_gt (by positivity)
    linarith
  have hg_mono : StrictMonoOn g_real (Icc x₀ 0) := by
    refine strictMonoOn_of_deriv_pos (convex_Icc x₀ 0) hg_cont2 fun x hx ↦ ?_
    rw [interior_Icc] at hx
    rw [(hasDerivAt_extremalPM_real M (by linarith [hx.2])).deriv]
    have hexp_gt : 1 - x < Real.exp (1 / (2 * M)) := by dsimp [x₀] at hx; linarith [hx.1]
    have hlog_lt : Real.log (1 - x) < 1 / (2 * M) :=
      (Real.log_lt_iff_lt_exp (by linarith [hx.2])).mpr hexp_gt
    have hmul : 2 * M * Real.log (1 - x) < 1 := by
      calc 2 * M * Real.log (1 - x)
          < 2 * M * (1 / (2 * M)) := mul_lt_mul_of_pos_left hlog_lt (by positivity)
        _ = 1 := by field_simp [hM.ne']
    linarith
  have hx₀_lt_m1 : g_real x₀ < g_real (-1) :=
    hg_anti ⟨le_rfl, hcrit.1.le⟩ ⟨hcrit.1.le, le_rfl⟩ hcrit.1
  have hx₀_lt_0 : g_real x₀ < g_real 0 := hg_mono ⟨le_rfl, hcrit.2.le⟩ ⟨hcrit.2.le, le_rfl⟩ hcrit.2
  let y : ℝ := (g_real x₀ + min (g_real (-1)) (g_real 0)) / 2
  have hy_gt : g_real x₀ < y := by dsimp [y]; linarith [lt_min hx₀_lt_m1 hx₀_lt_0]
  have hy_lt_m1 : y < g_real (-1) := by
    dsimp [y]
    linarith [min_le_left (g_real (-1)) (g_real 0), lt_min hx₀_lt_m1 hx₀_lt_0]
  have hy_lt_0 : y < g_real 0 := by
    dsimp [y]
    linarith [min_le_right (g_real (-1)) (g_real 0), lt_min hx₀_lt_m1 hx₀_lt_0]
  obtain ⟨t₁, ht₁_Icc, ht₁_eq⟩ := intermediate_value_Icc' hcrit.1.le hg_cont1
    ⟨hy_gt.le, hy_lt_m1.le⟩
  obtain ⟨t₂, ht₂_Icc, ht₂_eq⟩ := intermediate_value_Icc hcrit.2.le hg_cont2
    ⟨hy_gt.le, hy_lt_0.le⟩
  have ht₁_Ioo : t₁ ∈ Ioo (-1) x₀ := by
    refine ⟨lt_of_le_of_ne ht₁_Icc.1 ?_, lt_of_le_of_ne ht₁_Icc.2 ?_⟩
    · rintro rfl; linarith
    · rintro rfl; linarith
  have ht₂_Ioo : t₂ ∈ Ioo x₀ 0 := by
    refine ⟨lt_of_le_of_ne ht₂_Icc.1 ?_, lt_of_le_of_ne ht₂_Icc.2 ?_⟩
    · rintro rfl; linarith
    · rintro rfl; linarith
  have ht₁_ball : (t₁ : ℂ) ∈ ball (0 : ℂ) 1 := by
    rw [mem_ball_zero_iff, Complex.norm_real, Real.norm_eq_abs, abs_lt]
    exact ⟨ht₁_Ioo.1, by linarith [ht₁_Ioo.2, hcrit.2]⟩
  have ht₂_ball : (t₂ : ℂ) ∈ ball (0 : ℂ) 1 := by
    rw [mem_ball_zero_iff, Complex.norm_real, Real.norm_eq_abs, abs_lt]
    exact ⟨by linarith [hcrit.1, ht₂_Ioo.1], by linarith [ht₂_Ioo.2]⟩
  intro hinj
  have hfeq : harmonicMap (extremalPMFst M) extremalPMSnd (t₁ : ℂ) =
      harmonicMap (extremalPMFst M) extremalPMSnd (t₂ : ℂ) := by
    rw [harmonicMap_extremalPM, harmonicMap_extremalPM,
      extremalPMFst_real (by linarith [ht₁_Ioo.2, hcrit.2]),
      extremalPMFst_real (by linarith [ht₂_Ioo.2])]
    change ((g_real t₁ : ℝ) : ℂ) = ((g_real t₂ : ℝ) : ℂ)
    rw [ht₁_eq, ht₂_eq]
  have hceq := hinj ht₁_ball ht₂_ball hfeq
  have hreq : t₁ = t₂ := Complex.ofReal_injective hceq
  linarith [ht₁_Ioo.2, ht₂_Ioo.1]

private lemma tendsto_mul_complex_log_zero {z : ℕ → ℂ} (hz_ball : ∀ k, z k ∈ ball (0 : ℂ) 1)
    (hz_tend : Tendsto z atTop (𝓝 1)) :
    Tendsto (fun k ↦ (1 - z k) * Complex.log (1 - z k)) atTop (𝓝 0) := by
  rw [tendsto_zero_iff_norm_tendsto_zero]
  have h1z : Tendsto (fun k ↦ (1 : ℂ) - z k) atTop (𝓝 0) := by
    have h0 : Tendsto (fun k ↦ (1 : ℂ) - z k) atTop (𝓝 (1 - 1)) :=
      tendsto_const_nhds.sub hz_tend
    simpa only [sub_self] using h0
  have hnorm_tend : Tendsto (fun k ↦ ‖(1 : ℂ) - z k‖) atTop (𝓝 0) := by
    simpa only [norm_zero] using h1z.norm
  have hev_lt1 : ∀ᶠ k in atTop, ‖1 - z k‖ < 1 :=
    (tendsto_order.mp hnorm_tend).2 1 zero_lt_one
  have hbound_tend : Tendsto (fun k ↦ 2 * Real.sqrt ‖1 - z k‖ + Real.pi * ‖1 - z k‖) atTop
      (𝓝 0) := by
    have h0 : Tendsto (fun k ↦ 2 * Real.sqrt ‖1 - z k‖ + Real.pi * ‖1 - z k‖) atTop
        (𝓝 (2 * Real.sqrt 0 + Real.pi * 0)) :=
      (tendsto_const_nhds.mul hnorm_tend.sqrt).add (tendsto_const_nhds.mul hnorm_tend)
    simpa using h0
  refine squeeze_zero' (Eventually.of_forall fun k ↦ norm_nonneg _) ?_ hbound_tend
  filter_upwards [hev_lt1] with k hk_lt
  set u : ℂ := 1 - z k
  have hu_ne : u ≠ 0 := by
    intro h0
    have hzk1 : z k = 1 := sub_eq_zero.mp h0 |>.symm
    have hnorm := mem_ball_zero_iff.mp (hz_ball k)
    rw [hzk1, norm_one] at hnorm
    exact lt_irrefl 1 hnorm
  have hu_pos : 0 < ‖u‖ := norm_pos_iff.mpr hu_ne
  have hlog_re : |(Complex.log u).re| ≤ 2 / Real.sqrt ‖u‖ := by
    rw [Complex.log_re, abs_of_neg (Real.log_neg hu_pos hk_lt)]
    have hsq : (1 / Real.sqrt ‖u‖) ^ 2 = 1 / ‖u‖ := by
      rw [div_pow, one_pow, Real.sq_sqrt hu_pos.le]
    have hsub_two : 2 * (1 / Real.sqrt ‖u‖ - 1) = 2 / Real.sqrt ‖u‖ - 2 := by ring
    calc -Real.log ‖u‖ = Real.log (1 / ‖u‖) := by rw [one_div, Real.log_inv]
      _ = Real.log ((1 / Real.sqrt ‖u‖) ^ 2) := by rw [hsq]
      _ = 2 * Real.log (1 / Real.sqrt ‖u‖) := by rw [Real.log_pow, Nat.cast_ofNat]
      _ ≤ 2 * (1 / Real.sqrt ‖u‖ - 1) := by
          gcongr
          exact Real.log_le_sub_one_of_pos (by positivity)
      _ ≤ 2 / Real.sqrt ‖u‖ := by linarith [hsub_two]
  have hlog_im : |(Complex.log u).im| ≤ Real.pi := by
    rw [Complex.log_im]
    exact Complex.abs_arg_le_pi u
  have hlog_norm : ‖Complex.log u‖ ≤ 2 / Real.sqrt ‖u‖ + Real.pi :=
    (Complex.norm_le_abs_re_add_abs_im (Complex.log u)).trans (add_le_add hlog_re hlog_im)
  rw [norm_mul]
  calc ‖u‖ * ‖Complex.log u‖
      ≤ ‖u‖ * (2 / Real.sqrt ‖u‖ + Real.pi) :=
        mul_le_mul_of_nonneg_left hlog_norm hu_pos.le
    _ = 2 * Real.sqrt ‖u‖ + Real.pi * ‖u‖ := by
        have hsq : Real.sqrt ‖u‖ ^ 2 = ‖u‖ := Real.sq_sqrt hu_pos.le
        field_simp [(Real.sqrt_pos.mpr hu_pos).ne']
        nlinarith [hsq]

/-- On `1 / (2 log 2) < M < 1 / (2 (log 4 - 1))`, the eq. (2.1) radial liminf
`boundaryDistAtZero` of `f_M` strictly underestimates `topologicalBoundaryDistAtZero`. -/
theorem boundaryDistAtZero_lt_topologicalBoundaryDistAtZero_extremalPM {M : ℝ}
    (hM_gt : 1 / (2 * Real.log 2) < M) (hM_upper : M < 1 / (2 * (Real.log 4 - 1))) :
    boundaryDistAtZero (harmonicMap (extremalPMFst M) extremalPMSnd) <
      topologicalBoundaryDistAtZero (harmonicMap (extremalPMFst M) extremalPMSnd) := by
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hM : 0 < M := lt_trans (by positivity) hM_gt
  have hf := isClassPM_extremalPM hM
  rw [boundaryDistAtZero_extremalPM hM hM_upper]
  set L : ℝ := 1 + 2 * M * (1 - 2 * Real.log 2)
  let f := harmonicMap (extremalPMFst M) extremalPMSnd
  have hge := hf.topologicalBoundaryDistAtZero_ge
  by_contra! hle
  have hne_img : (f '' ball (0 : ℂ) 1).Nonempty := ⟨f 0, 0, mem_ball_self zero_lt_one, rfl⟩
  have hsub : f '' ball (0 : ℂ) 1 ⊆ closedBall (0 : ℂ) (1 + 2 * M) := by
    intro w hw
    obtain ⟨z, hz, rfl⟩ := hw
    rw [mem_closedBall_zero_iff]
    have hz0 : 0 ≤ ‖z‖ := norm_nonneg z
    have hz1 : ‖z‖ < 1 := mem_ball_zero_iff.mp hz
    have hnorm_le := hf.norm_harmonicMap_le hz
    have hsum_eq : ‖z‖ + ∑' k : ℕ, 2 * M / (((k : ℝ) + 2) * ((k : ℝ) + 1)) * ‖z‖ ^ (k + 2) =
        ‖z‖ + 2 * M * (‖z‖ + (1 - ‖z‖) * Real.log (1 - ‖z‖)) := by
      have hts := tsum_pow_div_mul_pred_ge_two hz0 hz1
      have heq : (∑' k : ℕ, 2 * M / (((k : ℝ) + 2) * ((k : ℝ) + 1)) * ‖z‖ ^ (k + 2)) =
          (2 * M) * ∑' k : ℕ, ‖z‖ ^ (k + 2) / (((k + 2 : ℝ)) * ((k + 1 : ℝ))) := by
        rw [← tsum_mul_left]; congr 1; ext k; ring
      rw [heq, hts]
    have hlog_le : (1 - ‖z‖) * Real.log (1 - ‖z‖) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos (by linarith) (Real.log_nonpos (by linarith) (by linarith))
    nlinarith
  have hbdd_img : Bornology.IsBounded (f '' ball (0 : ℂ) 1) := isBounded_closedBall.subset hsub
  have hne_fr : (frontier (f '' ball (0 : ℂ) 1)).Nonempty :=
    frontier_nonempty_of_isBounded hne_img hbdd_img
  have hcomp_fr : IsCompact (frontier (f '' ball (0 : ℂ) 1)) :=
    (isCompact_closedBall (0 : ℂ) (1 + 2 * M)).of_isClosed_subset isClosed_frontier
      (frontier_subset_closure.trans (isClosed_closedBall.closure_subset_iff.mpr hsub))
  obtain ⟨w, hw_fr, hw_min⟩ :=
    hcomp_fr.exists_isMinOn hne_fr (continuous_norm.continuousOn)
  have hw_norm_le : ‖w‖ ≤ L := by
    have hmin_dist : IsMinOn (fun x : ℂ ↦ dist (f 0) x) (frontier (f '' ball (0 : ℂ) 1)) w := by
      intro x hx
      have hf0 : f 0 = 0 := hf.1.harmonicMap_zero
      change dist (f 0) w ≤ dist (f 0) x
      rw [hf0, dist_comm 0 w, dist_comm 0 x, Complex.dist_eq, Complex.dist_eq, sub_zero, sub_zero]
      exact hw_min hx
    have hw_le_inf : dist (f 0) w ≤ topologicalBoundaryDistAtZero f := by
      rw [topologicalBoundaryDistAtZero_def]
      exact (Metric.le_infDist hne_fr).mpr fun x hx ↦ hmin_dist hx
    have hdw : dist (f 0) w = ‖w‖ := by
      rw [dist_comm, Complex.dist_eq]
      change ‖w - harmonicMap (extremalPMFst M) extremalPMSnd 0‖ = ‖w‖
      rw [hf.1.harmonicMap_zero, sub_zero]
    linarith
  obtain ⟨u, hu_mem, hu_tend⟩ := mem_closure_iff_seq_limit.mp hw_fr.1
  choose z hz_ball hfz using hu_mem
  obtain ⟨ζ, hζ_cb, sub, hsub_mono, hsub_tend⟩ :=
    (isCompact_closedBall (0 : ℂ) 1).tendsto_subseq fun n ↦ ball_subset_closedBall (hz_ball n)
  have hdiv_lt : 1 / (2 * M) < Real.log 2 := by
    rw [div_lt_iff₀ (by positivity)]
    nlinarith [(div_lt_iff₀ (by positivity)).mp hM_gt]
  set r₀ : ℝ := Real.exp (1 / (2 * M)) - 1
  have hr₀_pos : 0 < r₀ := sub_pos.mpr (Real.one_lt_exp_iff.mpr (by positivity))
  have hr₀_lt1 : r₀ < 1 := by
    have : Real.exp (1 / (2 * M)) < 2 := (Real.lt_log_iff_exp_lt (by norm_num)).mp hdiv_lt
    dsimp [r₀]; linarith
  have hf_cont : ContinuousOn f (ball (0 : ℂ) 1) :=
    hf.1.1.1.continuousOn.add (Complex.continuous_conj.comp_continuousOn hf.1.1.2.1.continuousOn)
  have hu_lim : Tendsto (fun k ↦ f (z (sub k))) atTop (𝓝 w) := by
    convert hu_tend.comp hsub_mono.tendsto_atTop using 1
    ext k; exact hfz (sub k)
  let L_fun : ℝ → ℝ := fun r ↦ r + 2 * M * (r - (1 + r) * Real.log (1 + r))
  have hL_deriv : ∀ r ∈ Icc r₀ 1, HasDerivAt L_fun (1 - 2 * M * Real.log (1 + r)) r := by
    intro r hr
    have h1r : 0 < 1 + r := by linarith [hr.1, hr₀_pos]
    have hlin : HasDerivAt (fun s : ℝ ↦ 1 + s) 1 r := by
      simpa using (hasDerivAt_id r).const_add 1
    have hlog := (Real.hasDerivAt_log h1r.ne').comp r hlin
    have hprod := hlin.mul hlog
    refine ((hasDerivAt_id r).add (((hasDerivAt_id r).sub hprod).const_mul (2 * M))).congr_deriv ?_
    simp only [Function.comp_apply]
    field_simp [h1r.ne']
    ring
  have hL1_eq : L_fun 1 = L := by
    simp only [L_fun, L]
    norm_num
  have hζ_le1 : ‖ζ‖ ≤ 1 := mem_closedBall_zero_iff.mp hζ_cb
  rcases hζ_le1.eq_or_lt with hζ_eq1 | hζ_lt1
  · by_cases hζ1 : ζ = 1
    · have hzk_tend : Tendsto (fun k ↦ z (sub k)) atTop (𝓝 1) := hζ1 ▸ hsub_tend
      have hzk_ball : ∀ k, z (sub k) ∈ ball (0 : ℂ) 1 := fun k ↦ hz_ball (sub k)
      have hmul_tend := tendsto_mul_complex_log_zero hzk_ball hzk_tend
      have hf_lim : Tendsto (fun k ↦ f (z (sub k))) atTop (𝓝 ((1 + 2 * M : ℝ) : ℂ)) := by
        have h1 : Tendsto (fun k ↦ z (sub k) + 2 * (M : ℂ) *
            (z (sub k) + (1 - z (sub k)) * Complex.log (1 - z (sub k)))) atTop
            (𝓝 (1 + 2 * (M : ℂ) * (1 + 0))) :=
          hzk_tend.add (tendsto_const_nhds.mul (hzk_tend.add hmul_tend))
        convert h1 using 1
        · ext k
          dsimp only [f]
          rw [harmonicMap_extremalPM, extremalPMFst_def]
        · push_cast; ring_nf
      have hw_eq : w = ((1 + 2 * M : ℝ) : ℂ) := tendsto_nhds_unique hu_lim hf_lim
      have hw_norm : ‖w‖ = 1 + 2 * M := by
        rw [hw_eq, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
      have h1_lt : 1 < 2 * Real.log 2 := one_lt_two_mul_real_log_two
      nlinarith
    · by_cases hζm1 : ζ = -1
      · have hslit : (1 : ℂ) - (-1) ∈ Complex.slitPlane := by
          rw [Complex.mem_slitPlane_iff]
          left; norm_num
        have heqf : extremalPMFst M =
            fun y ↦ y + 2 * (M : ℂ) * (y + (1 - y) * Complex.log (1 - y)) :=
          funext (extremalPMFst_def M)
        have hcont_m1 : ContinuousAt (extremalPMFst M) (-1) := by
          rw [heqf]
          refine continuousAt_id.add (continuousAt_const.mul (continuousAt_id.add
            ((continuousAt_const.sub continuousAt_id).mul
              (((Complex.hasDerivAt_log hslit).continuousAt).comp
                (continuousAt_const.sub continuousAt_id)))))
        have hf_lim : Tendsto (fun k ↦ f (z (sub k))) atTop (𝓝 (extremalPMFst M (-1))) := by
          convert hcont_m1.tendsto.comp (hζm1 ▸ hsub_tend) using 1
          ext k
          exact harmonicMap_extremalPM M (z (sub k))
        have hw_eq : w = -((L : ℝ) : ℂ) := by
          rw [tendsto_nhds_unique hu_lim hf_lim,
            show (-1 : ℂ) = ((-1 : ℝ) : ℂ) by norm_num,
            extremalPMFst_real (by norm_num : (-1 : ℝ) < 1)]
          norm_num [L]
          ring
        have hint := extremalPM_boundaryLimit_mem_interior hM_gt hM_upper
        exact hw_fr.2 (hw_eq ▸ hint)
      · have hζ_re_sq : ζ.re ^ 2 + ζ.im ^ 2 = 1 := by
          rw [sq, sq, ← Complex.normSq_apply, Complex.normSq_eq_norm_sq, hζ_eq1, one_pow]
        have hζ_re_lt : ζ.re < 1 := by
          rcases (Complex.re_le_norm ζ |>.trans hζ_eq1.le).eq_or_lt with hre1 | hre_lt
          · have him0 : ζ.im = 0 := by nlinarith [hζ_re_sq]
            exact absurd (Complex.ext hre1 him0) hζ1
          · exact hre_lt
        have hζ_re_gt : -1 < ζ.re := by
          have hle : -1 ≤ ζ.re := by
            have := neg_le_of_abs_le (Complex.abs_re_le_norm ζ)
            linarith [hζ_eq1]
          rcases hle.eq_or_lt with hrem1 | hre_gt
          · have him0 : ζ.im = 0 := by nlinarith [hζ_re_sq]
            exact absurd (Complex.ext hrem1.symm (by simpa using him0)) hζm1
          · exact hre_gt
        have hslit_t : ∀ t ∈ Icc (0 : ℝ) 1, (1 : ℂ) - (t : ℂ) * ζ ∈ Complex.slitPlane := by
          intro t ht
          rw [Complex.mem_slitPlane_iff]
          left
          simp only [Complex.sub_re, Complex.one_re, Complex.mul_re, Complex.ofReal_re,
            Complex.ofReal_im, zero_mul, sub_zero]
          nlinarith [ht.1, ht.2, hζ_re_lt]
        have heqf : extremalPMFst M =
            fun y ↦ y + 2 * (M : ℂ) * (y + (1 - y) * Complex.log (1 - y)) :=
          funext (extremalPMFst_def M)
        have hcont_ζ : ContinuousAt (extremalPMFst M) ζ := by
          have hslit : (1 : ℂ) - ζ ∈ Complex.slitPlane := by
            simpa using hslit_t 1 ⟨zero_le_one, le_rfl⟩
          rw [heqf]
          refine continuousAt_id.add (continuousAt_const.mul (continuousAt_id.add
            ((continuousAt_const.sub continuousAt_id).mul
              (((Complex.hasDerivAt_log hslit).continuousAt).comp
                (continuousAt_const.sub continuousAt_id)))))
        have hf_lim : Tendsto (fun k ↦ f (z (sub k))) atTop (𝓝 (extremalPMFst M ζ)) := by
          convert hcont_ζ.tendsto.comp hsub_tend using 1
          ext k
          exact harmonicMap_extremalPM M (z (sub k))
        have hw_eq : w = extremalPMFst M ζ := tendsto_nhds_unique hu_lim hf_lim
        let ψ : ℝ → ℝ := fun t ↦ (starRingEnd ℂ ζ * extremalPMFst M ((t : ℂ) * ζ)).re
        let diff : ℝ → ℝ := fun t ↦ ψ t - L_fun t
        have hdiff_deriv : ∀ t ∈ Icc (0 : ℝ) 1,
            HasDerivAt diff (2 * M * (Real.log (1 + t) - Real.log ‖(1 : ℂ) - (t : ℂ) * ζ‖)) t := by
          intro t ht
          have hline : HasDerivAt (fun s : ℝ ↦ (s : ℂ) * ζ) ζ t := by
            simpa using Complex.ofRealCLM.hasDerivAt.mul_const ζ
          have hsub_d : HasDerivAt (fun s : ℝ ↦ (1 : ℂ) - (s : ℂ) * ζ) (-ζ) t := by
            simpa using hline.const_sub (1 : ℂ)
          have hlog_d : HasDerivAt (fun s : ℝ ↦ Complex.log ((1 : ℂ) - (s : ℂ) * ζ))
              (((1 : ℂ) - (t : ℂ) * ζ)⁻¹ * (-ζ)) t := by
            simpa [Function.comp_def, smul_eq_mul, mul_comm] using
              (Complex.hasDerivAt_log (hslit_t t ht)).scomp t hsub_d
          have hprod_d : HasDerivAt
              (fun s : ℝ ↦ ((1 : ℂ) - (s : ℂ) * ζ) * Complex.log ((1 : ℂ) - (s : ℂ) * ζ))
              ((-ζ) * Complex.log ((1 : ℂ) - (t : ℂ) * ζ) +
                ((1 : ℂ) - (t : ℂ) * ζ) * (((1 : ℂ) - (t : ℂ) * ζ)⁻¹ * (-ζ))) t :=
            hsub_d.mul hlog_d
          have h1tz_ne : (1 : ℂ) - (t : ℂ) * ζ ≠ 0 :=
            Complex.slitPlane_ne_zero (hslit_t t ht)
          have hprod_d' : HasDerivAt
              (fun s : ℝ ↦ ((1 : ℂ) - (s : ℂ) * ζ) * Complex.log ((1 : ℂ) - (s : ℂ) * ζ))
              (-ζ * (Complex.log ((1 : ℂ) - (t : ℂ) * ζ) + 1)) t := by
            refine hprod_d.congr_deriv ?_
            rw [← mul_assoc, mul_inv_cancel₀ h1tz_ne, one_mul]
            ring
          have hf_d : HasDerivAt (fun s : ℝ ↦ extremalPMFst M ((s : ℂ) * ζ))
              (ζ * (1 - 2 * (M : ℂ) * Complex.log ((1 : ℂ) - (t : ℂ) * ζ))) t := by
            rw [show (fun s : ℝ ↦ extremalPMFst M ((s : ℂ) * ζ)) =
                fun s : ℝ ↦ (s : ℂ) * ζ + 2 * (M : ℂ) * ((s : ℂ) * ζ +
                  ((1 : ℂ) - (s : ℂ) * ζ) * Complex.log ((1 : ℂ) - (s : ℂ) * ζ)) from
              funext fun s ↦ extremalPMFst_def M _]
            refine (hline.add ((hline.add hprod_d').const_mul (2 * (M : ℂ)))).congr_deriv ?_
            ring
          have hmul_d : HasDerivAt (fun s : ℝ ↦ starRingEnd ℂ ζ * extremalPMFst M ((s : ℂ) * ζ))
              (starRingEnd ℂ ζ *
                (ζ * (1 - 2 * (M : ℂ) * Complex.log ((1 : ℂ) - (t : ℂ) * ζ)))) t :=
            hf_d.const_mul (starRingEnd ℂ ζ)
          have hconj_ζ : starRingEnd ℂ ζ * ζ = 1 := by
            rw [Complex.conj_mul', hζ_eq1]
            norm_num
          have hψ_d : HasDerivAt ψ (1 - 2 * M * Real.log ‖(1 : ℂ) - (t : ℂ) * ζ‖) t := by
            refine (Complex.reCLM.hasFDerivAt.comp_hasDerivAt t hmul_d).congr_deriv ?_
            simp only [Complex.reCLM_apply]
            rw [← mul_assoc, hconj_ζ, one_mul,
              show (2 : ℂ) * (M : ℂ) = ((2 * M : ℝ) : ℂ) by push_cast; ring]
            simp only [Complex.sub_re, Complex.one_re, Complex.mul_re, Complex.ofReal_re,
              Complex.ofReal_im, zero_mul, sub_zero, Complex.log_re]
          have hL_d : HasDerivAt L_fun (1 - 2 * M * Real.log (1 + t)) t := by
            have h1t : 0 < 1 + t := by linarith [ht.1]
            have hlin : HasDerivAt (fun s : ℝ ↦ 1 + s) 1 t := by
              simpa using (hasDerivAt_id t).const_add 1
            have hlog := (Real.hasDerivAt_log h1t.ne').comp t hlin
            have hprod := hlin.mul hlog
            refine ((hasDerivAt_id t).add
              (((hasDerivAt_id t).sub hprod).const_mul (2 * M))).congr_deriv ?_
            simp only [Function.comp_apply]
            field_simp [h1t.ne']
            ring
          exact (hψ_d.sub hL_d).congr_deriv (by ring)
        have hdiff_mono : StrictMonoOn diff (Icc (0 : ℝ) 1) := by
          refine strictMonoOn_of_deriv_pos (convex_Icc 0 1)
            (fun t ht ↦ (hdiff_deriv t ht).continuousAt.continuousWithinAt) fun t ht ↦ ?_
          rw [interior_Icc] at ht
          rw [(hdiff_deriv t ⟨ht.1.le, ht.2.le⟩).deriv]
          have h1tz_ne : (1 : ℂ) - (t : ℂ) * ζ ≠ 0 :=
            Complex.slitPlane_ne_zero (hslit_t t ⟨ht.1.le, ht.2.le⟩)
          have hnorm_pos : 0 < ‖(1 : ℂ) - (t : ℂ) * ζ‖ := norm_pos_iff.mpr h1tz_ne
          have hsq_lt : ‖(1 : ℂ) - (t : ℂ) * ζ‖ ^ 2 < (1 + t) ^ 2 := by
            rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
            simp only [Complex.sub_re, Complex.one_re, Complex.mul_re, Complex.ofReal_re,
              Complex.ofReal_im, zero_mul, sub_zero, Complex.sub_im, Complex.one_im,
              Complex.mul_im, add_zero, zero_sub]
            nlinarith [hζ_re_sq, ht.1, hζ_re_gt]
          have hnorm_lt : ‖(1 : ℂ) - (t : ℂ) * ζ‖ < 1 + t := by
            nlinarith [ht.1, hnorm_pos]
          have hlog_lt : Real.log ‖(1 : ℂ) - (t : ℂ) * ζ‖ < Real.log (1 + t) :=
            Real.log_lt_log hnorm_pos hnorm_lt
          nlinarith [hM]
        have hdiff_0 : diff 0 = 0 := by
          have h00 : extremalPMFst M 0 = 0 := by
            rw [show (0 : ℂ) = ((0 : ℝ) : ℂ) by norm_num, extremalPMFst_real (by norm_num)]
            norm_num
          simp [diff, ψ, L_fun, h00]
        have hdiff_pos : 0 < diff 1 := by
          rw [← hdiff_0]
          exact hdiff_mono ⟨le_rfl, zero_le_one⟩ ⟨zero_le_one, le_rfl⟩ zero_lt_one
        have hψ1_gt : L < ψ 1 := by
          have : L_fun 1 < ψ 1 := by dsimp [diff] at hdiff_pos; linarith
          rwa [hL1_eq] at this
        have hψ1_le : ψ 1 ≤ ‖w‖ := by
          simp only [ψ, Complex.ofReal_one, one_mul, ← hw_eq]
          calc (starRingEnd ℂ ζ * w).re ≤ ‖starRingEnd ℂ ζ * w‖ := Complex.re_le_norm _
            _ = ‖starRingEnd ℂ ζ‖ * ‖w‖ := norm_mul _ _
            _ = ‖w‖ := by rw [Complex.norm_conj, hζ_eq1, one_mul]
        linarith
  · have hζ_ball : ζ ∈ ball (0 : ℂ) 1 := mem_ball_zero_iff.mpr hζ_lt1
    have hf_lim : Tendsto (fun k ↦ f (z (sub k))) atTop (𝓝 (f ζ)) :=
      (hf_cont ζ hζ_ball).tendsto.comp
        (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hsub_tend
          (Eventually.of_forall fun k ↦ hz_ball (sub k)))
    have hw_eq : w = f ζ := tendsto_nhds_unique hu_lim hf_lim
    by_cases hζ_r0 : ‖ζ‖ < r₀
    · have hζ_min : ζ ∈ ball (0 : ℂ) (min 1 r₀) :=
        mem_ball_zero_iff.mpr (lt_min hζ_lt1 hζ_r0)
      have hjac := hf.norm_deriv_snd_lt_norm_deriv_fst hζ_min
      have hint := harmonicMap_mem_interior_of_norm_deriv_lt hf.1.1.1 hf.1.1.2.1 hζ_ball hjac
      exact hw_fr.2 (hw_eq ▸ hint)
    · have hr0_le : r₀ ≤ ‖ζ‖ := not_lt.mp hζ_r0
      have hL_anti : StrictAntiOn L_fun (Icc r₀ 1) := by
        refine strictAntiOn_of_deriv_neg (convex_Icc r₀ 1)
          (fun r hr ↦ (hL_deriv r hr).continuousAt.continuousWithinAt) fun r hr ↦ ?_
        rw [interior_Icc] at hr
        rw [(hL_deriv r ⟨hr.1.le, hr.2.le⟩).deriv]
        have hexp_lt : Real.exp (1 / (2 * M)) < 1 + r := by dsimp [r₀] at hr; linarith [hr.1]
        have hlog_gt : 1 / (2 * M) < Real.log (1 + r) :=
          (Real.lt_log_iff_exp_lt (by linarith [hr.1, hr₀_pos])).mpr hexp_lt
        have hmul : 1 < 2 * M * Real.log (1 + r) := by
          calc (1 : ℝ) = 2 * M * (1 / (2 * M)) := by field_simp [hM.ne']
            _ < 2 * M * Real.log (1 + r) := mul_lt_mul_of_pos_left hlog_gt (by positivity)
        linarith
      have hL_lt : L < L_fun ‖ζ‖ := by
        rw [← hL1_eq]
        exact hL_anti ⟨hr0_le, hζ_lt1.le⟩ ⟨hr₀_lt1.le, le_rfl⟩ hζ_lt1
      have hrad := hf.radial_lower_le_norm_harmonicMap hζ_ball
      change L_fun ‖ζ‖ ≤ ‖f ζ‖ at hrad
      linarith [hw_eq ▸ hrad]

/-- On `1 / (2 log 2) < M < 1 / (2 (log 4 - 1))`, `topologicalBoundaryDistAtZero` sharpness at
`R = bohrRadiusPM N m M μ lam ((N - 1) / 2)` fails for `f_M`. -/
theorem topologicalBoundaryDistAtZero_sharpness_fails_extremalPM
    {M μ lam : ℝ} (hM_gt : 1 / (2 * Real.log 2) < M)
    (hM_upper : M < 1 / (2 * (Real.log 4 - 1))) (hμ : 0 ≤ μ) (hlam : 0 ≤ lam)
    {m N : ℕ} (hm : 1 ≤ m) (hN : 5 ≤ N) :
    let R := bohrRadiusPM N m M μ lam ((N - 1) / 2)
    refinedBohrRogosinskiSum (extremalPMFst M) extremalPMSnd μ lam m N (R : ℂ) R <
      topologicalBoundaryDistAtZero (harmonicMap (extremalPMFst M) extremalPMSnd) := by
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hM : 0 < M := lt_trans (by positivity) hM_gt
  have hsh := (sharpness_refinedBohrRogosinskiSum_PM hM hM_upper hμ hlam hm hN).1
  have hlt := boundaryDistAtZero_lt_topologicalBoundaryDistAtZero_extremalPM hM_gt hM_upper
  linarith

/-- The concrete parameter `M = 1` lies in the non-univalent subrange
`(1 / (2 log 2), 1 / (2 (log 4 - 1)))`. -/
theorem one_mem_nonunivalent_subrange :
    1 / (2 * Real.log 2) < (1 : ℝ) ∧ (1 : ℝ) < 1 / (2 * (Real.log 4 - 1)) := by
  have h1 : 1 < 2 * Real.log 2 := one_lt_two_mul_real_log_two
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hleft : 1 / (2 * Real.log 2) < 1 := (div_lt_one (by linarith)).mpr h1
  have h4_lt_exp : (4 : ℝ) < Real.exp (3 / 2 : ℝ) := by
    have hexp1 : (2.7 : ℝ) < Real.exp 1 := by linarith [Real.exp_one_gt_d9]
    have hsq_eq : Real.exp (3 / 2 : ℝ) ^ 2 = Real.exp 1 ^ 3 := by
      calc Real.exp (3 / 2 : ℝ) ^ 2
          = Real.exp (2 * (3 / 2 : ℝ)) := by rw [← Real.exp_nat_mul]; norm_num
        _ = Real.exp ((3 : ℕ) * (1 : ℝ)) := by norm_num
        _ = Real.exp 1 ^ 3 := Real.exp_nat_mul 1 3
    have hpow_gt : (4 : ℝ) ^ 2 < Real.exp 1 ^ 3 := by
      calc (4 : ℝ) ^ 2 < (2.7 : ℝ) ^ 3 := by norm_num
        _ < Real.exp 1 ^ 3 := by gcongr
    have hpos : 0 < Real.exp (3 / 2 : ℝ) := Real.exp_pos _
    nlinarith [hsq_eq]
  have hlog4_lt : Real.log 4 < 3 / 2 := (Real.log_lt_iff_lt_exp (by norm_num)).mpr h4_lt_exp
  have hlog4 : Real.log 4 = 2 * Real.log 2 := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow, Nat.cast_ofNat]
  have hright : (1 : ℝ) < 1 / (2 * (Real.log 4 - 1)) := by
    rw [lt_div_iff₀ (by linarith)]
    linarith
  exact ⟨hleft, hright⟩

/-- Concrete non-univalent witness at `M = 1`: `boundaryDistAtZero` strictly underestimates
`topologicalBoundaryDistAtZero` on `f_1`, and `f_1` fails to be univalent on `ball 0 1`. -/
theorem boundaryDistAtZero_lt_topologicalBoundaryDistAtZero_extremalPM_one :
    boundaryDistAtZero (harmonicMap (extremalPMFst 1) extremalPMSnd) <
      topologicalBoundaryDistAtZero (harmonicMap (extremalPMFst 1) extremalPMSnd) ∧
    ¬ Set.InjOn (harmonicMap (extremalPMFst 1) extremalPMSnd) (ball (0 : ℂ) 1) :=
  ⟨boundaryDistAtZero_lt_topologicalBoundaryDistAtZero_extremalPM
      one_mem_nonunivalent_subrange.1 one_mem_nonunivalent_subrange.2,
    extremalPM_not_injOn_of_gt one_mem_nonunivalent_subrange.1⟩

end Eq21VsTopologicalBoundaryDist

end Papers.arxiv_2212_05710
