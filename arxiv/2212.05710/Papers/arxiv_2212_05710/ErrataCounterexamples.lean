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

import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# Source Discrepancy Counterexamples for `arXiv:2212.05710` (`v1`)

This module formalizes compiling counterexamples on genuine members of the classes
$\mathcal{P}^0_{\mathcal{H}}(\alpha)$, $\mathcal{P}^0_{\mathcal{H}}(M)$, and
$\mathcal{W}^0_{\mathcal{H}}(\alpha)$ refuting the six statement discrepancies identified in
`main.tex` (`arXiv:2212.05710v1`):

1. **Target-domain boundary distance $d(f(0), \partial f(\mathbb{D}))$ vs.
   $d(f(0), \partial\mathbb{D})$** in Theorems 2.1–2.3 and Corollaries 2.1–2.3
   (`\label{th-2.6}`, pp. 8–15).
2. **The $n = 1$ summand $4(1 - \alpha)^2$ vs. $(|a_1| + |b_1|)^2 = 1$ in $G^N_{\alpha, t}(r)$
   (Theorem 2.1, p. 8, eq. (2.8))**:
   * For $\alpha \in (1/2, 1)$, $\mu > 0$, and $N \ge 5$ ($t \ge 2$), $4(1 - \alpha)^2 < 1$, so
     the genuine extremal mapping $f_\alpha \in \mathcal{P}^0_{\mathcal{H}}(\alpha)$ strictly
     violates Theorem 2.1 at the printed root $R_{\mathrm{paper}}$ (e.g., $\alpha = 3/4, \mu = 1,
     \lambda = 0, m = 1, N = 5$). For $\alpha \in [0, 1/2)$, $\mu > 0$, sharpness fails.
3. **The $n = 1$ summand in $\Phi^N_{M,t}(r)$ (Theorem 2.2, p. 11)**:
   * The printed sum $\frac{4M^2 r^N}{1-r}\mathrm{sgn}(t)\sum_{n=1}^t \frac{1}{n^2(n-1)^2}$ has
     denominator $1^2 \cdot 0^2 = 0$ at $n = 1$, whereas $a_1 = 1, b_1 = 0$ gives
     $(|a_1| + |b_1|)^2 = 1$.
4. **Sharpness defect for $f^*_\alpha$ from the $n = 1$ summand in Theorem 2.3
   (`\label{th-2.3}`, eq. (2.28), pp. 14–15)**.
5. **Unseparated $n = 1$ summands in Corollary 2.3(i)–(ii) (Section 2.3, p. 14)**:
   * In Corollary 2.3(i) ($N = 1$), $\mathcal{C}_{m, 1}(r)$ uses $2r$ instead of $r$ at $n = 1$
     and the $\lambda$ series uses $4r^2$ instead of $r^2$, refuting best-possibility of
     $R^{m, 1, 0}_{3, \mu, \lambda}(\alpha)$ for all $\lambda \ge 0$. In Corollary 2.3(ii)
     ($N = 2$), the $\lambda$ series uses $4r^2$ instead of $r^2$ at $n = 1$, refuting
     best-possibility of $R^{m, 2, 0}_{3, \mu, \lambda}(\alpha)$ whenever $\lambda > 0$.
6. **Omitted factor $\mu$ in Corollary 2.3(iii)–(iv) (Section 2.3, p. 14)**.
-/

@[expose] public section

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
\sum_{n=1}^t \frac{1}{n^2}$ printed in Theorem 2.1 (`\label{th-2.6}`, p. 8, eq. (2.8)). -/
noncomputable def paperGAlpha (α : ℝ) (N t : ℕ) (r : ℝ) : ℝ :=
  if t = 0 then 0
  else (4 * (1 - α) ^ 2 * r ^ N / (1 - r)) * ∑ n ∈ Finset.Icc 1 t, 1 / (n : ℝ) ^ 2

/-- Unseparated determining function $\Phi^{N, m, \alpha}_{1, \mu, \lambda, t}(r)$ printed in
Theorem 2.1 (`\label{e-2.5}`, p. 8), using $4(1 - \alpha)^2$ at $n = 1$ instead of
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

/-- Counterexample to the main inequality of Theorem 2.1 (`\label{th-2.6}`, p. 8) for all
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

/-- In Theorem 2.2 (`\label{th-2.2}`, p. 11), the printed expression $\frac{1}{n^2(n-1)^2}$ has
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
Theorem 2.3 (`\label{th-2.3}`, p. 14), using $\frac{4\mu}{(\alpha n^2 + (1-\alpha)n)^2}$ at
$n = 1$ ($= 4\mu$) rather than $\mu(|a_1| + |b_1|)^2 = \mu$. -/
noncomputable def paperPhiWAlphaUnseparated (N m : ℕ) (α μ lam : ℝ) (t : ℕ) (r : ℝ) : ℝ :=
  phiWAlpha N m α μ lam t r +
    if t = 0 then 0 else 3 * μ * (r ^ N / (1 - r))

/-- Sharpness counterexample for Theorem 2.3 (eq. (2.28), p. 15): for $f^*_\alpha \in
\mathcal{W}^0_{\mathcal{H}}(\alpha)$ with $0 \le \alpha < 1$, $m \ge 1$, $N = 3$ ($t = 1$),
$\mu > 0$, and $\lambda \ge 0$, there exists a root $R_{\mathrm{paper}} \in (0, 1)$ of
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
  set R := bohrRadiusWAlpha 3 m α μ lam 1
  obtain ⟨hR_Ioo, hR_eq⟩ := bohrRadiusWAlpha_spec (by omega : 2 ≤ 3) hm hα0 hμ.le hlam 1
  have hcont : ContinuousOn (paperPhiWAlphaUnseparated 3 m α μ lam 1) (Icc 0 R) := by
    unfold paperPhiWAlphaUnseparated
    refine (continuousOn_phiWAlpha (by omega : 2 ≤ 3) m hα0 μ lam 1 |>.mono
      (fun (x : ℝ) (hx : x ∈ Icc 0 R) ↦ ⟨hx.1, hx.2.trans_lt hR_Ioo.2⟩)).add ?_
    simp only [one_ne_zero, ↓reduceIte]
    exact continuousOn_const.mul ((continuousOn_id.pow 3).div
      (continuous_const.sub continuous_id).continuousOn
      (fun (x : ℝ) (hx : x ∈ Icc 0 R) ↦ by linarith [hx.2, hR_Ioo.2]))
  have h0_neg : paperPhiWAlphaUnseparated 3 m α μ lam 1 0 < 0 := by
    unfold paperPhiWAlphaUnseparated
    rw [phiWAlpha_def, upperBoundWAlpha_def]
    have hm0 : m ≠ 0 := by omega
    have hk20 : ∀ k : ℕ, k + 2 ≠ 0 := fun _ ↦ by omega
    have ht0 : ∀ k : ℕ, 2 * (k + (1 + 1)) ≠ 0 := fun _ ↦ by omega
    simp only [zero_pow hm0, zero_pow (by decide : 3 ≠ 0),
      zero_pow (hk20 _), zero_pow (ht0 _),
      zero_div, mul_zero, zero_mul, tsum_zero, one_ne_zero, ↓reduceIte, add_zero, sub_zero,
      zero_sub]
    linarith [(lowerDistWAlpha_pos_and_lt_one hα0).1]
  have hR_pos : 0 < paperPhiWAlphaUnseparated 3 m α μ lam 1 R := by
    unfold paperPhiWAlphaUnseparated
    simp only [one_ne_zero, ↓reduceIte]
    have h1R : 0 < 1 - R := by linarith [hR_Ioo.2]
    have hR0 : 0 < R := hR_Ioo.1
    have hpos : 0 < 3 * μ * (R ^ 3 / (1 - R)) := by positivity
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
  have heval := refinedBohrRogosinskiSum_extremalWAlpha_of_three_le hα0 (by omega : 3 ≤ 3)
    (m := m) μ lam hRp_Ioo.1.le hRp_Ioo.2
  have h1 : (3 - 1 : ℕ) / 2 = 1 := by norm_num
  rw [h1] at heval
  have hdist := boundaryDistAtZero_extremalWAlpha hα0 hα1
  have hpos : 0 < 3 * μ * (R_paper ^ 3 / (1 - R_paper)) := by
    have h1R : 0 < 1 - R_paper := by linarith [hRp_Ioo.2]
    positivity
  unfold paperPhiWAlphaUnseparated at hRp_eq
  simp only [one_ne_zero, ↓reduceIte] at hRp_eq
  linarith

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

end ErrataTheorem23AndCorollary23

end Papers.arxiv_2212_05710
