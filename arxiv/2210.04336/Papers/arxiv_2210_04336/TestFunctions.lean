module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mostafa Hassanlou, Ebrahim Abbasi, Mehdi
   Kanani Arpatapeh, Sepideh Nasresfahani, "Product-type operators between minimal M\"{o}bius
   invariant spaces and Zygmund type spaces", arXiv:2210.04336,
   https://arxiv.org/abs/2210.04336v1. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2210_04336.Operators

import Mathlib.Analysis.Complex.TaylorSeries
import Mathlib.Analysis.SpecialFunctions.Pow.Complex

/-!
# Section 2 Lemmas: Pointwise Derivative Bounds and Test Functions in $B_1$

Formalizes Lemmas 2.1, 2.2, 2.3, and 2.4 from Section 2 of Mostafa Hassanlou, Ebrahim Abbasi,
Mehdi Kanani Arpatapeh, and Sepideh Nasresfahani, *"Product-type operators between minimal Möbius
invariant spaces and Zygmund type spaces"* (`arXiv:2210.04336v1`, `main.tex:156-190`):

* **Lemma 2.1** (`\label{l10}`, `main.tex:162-165`): For every $n \in \mathbb{N}$, there exists a
  positive constant $C > 0$ such that $(1 - |z|^2)^n |f^{(n)}(z)| \le C \|f\|_{B_1}$ for all
  $f \in B_1$ and $z \in \mathbb{D}$ (`lemma_2_1` and `lemma_2_1_explicit`).
* **Lemma 2.2** (`\label{l11}`, `main.tex:167-173`): The test functions
  $f_{j,a}(z) = \left(\frac{1 - |a|^2}{1 - \overline{a}z}\right)^j$ ($j \in \mathbb{N}$,
  $a \in \mathbb{D}$) belong to $B_1$ (`testFun j a`), satisfy
  $\sup_{a \in \mathbb{D}} \|f_{j,a}\|_{B_1} < \infty$ (`norm_testFun_le`, `bddAbove_norm_testFun`),
  and for $j \ge 1$ converge uniformly to $0$ on compact subsets of $\mathbb{D}$ as $|a| \to 1^-$
  (`lemma_2_2`).
* **Lemma 2.3** (`\label{l12}`, `main.tex:175-184`):
  - **Source Discrepancy & Counterexample** (`lemma_2_3_three_term_counterexample`): The two 3-term
    combinations $\sum_{j=1}^3 c_j^i f_{j,a}$ and $\sum_{j=m+1}^{m+3} c_j^i f_{j,a}$ displayed in
    `main.tex:181` satisfy the Kronecker-delta derivative condition within their own 3-element
    index blocks $\{0, 1, 2\}$ (`lemma_2_3_block_first`) and $\{m, m+1, m+2\}$
    (`lemma_2_3_block_second`), but cannot satisfy it across all six indices
    $k \in \mathfrak{Q} = \{0, 1, 2, m, m+1, m+2\}$ simultaneously.
  - **Sharp 6-term Repair** (`lemma_2_3` and `interpTestFun`): The 6-term linear combination
    $g_{i,a} = \sum_{j=1}^6 c_j^i f_{j,a}$ (matching the authors' own proof of Theorem 3.1 at
    `main.tex:389`) satisfies $g_{i,a}^{(k)}(a) = \frac{\delta_{ik}\overline{a}^k}{(1-|a|^2)^k}$
    for all $i, k \in \mathfrak{Q}$ with coefficients $c_j^i$ independent of $a$ and uniform
    $B_1$-norm bound $\sup_{a \in \mathbb{D}} \|g_{i,a}\|_{B_1} < \infty$.
* **Lemma 2.4** (`\label{m123}`, `main.tex:185-189`): For $m \in \{1, 2\}$,
  $0 \ne a \in \mathbb{D}$, and $i, k \in \{0, 1, \dots, m+2\}$, there exists $g_{i,a} \in B_1$
  (constructed as a linear combination $\sum_{j=1}^{m+3} c_j^i f_{j,a}$ with coefficients
  independent of $a$) such that $g_{i,a}^{(k)}(a) = \frac{\delta_{ik}\overline{a}^k}{(1-|a|^2)^k}$
  (`lemma_2_4`).
-/

public section

noncomputable section

namespace Papers.arxiv_2210_04336

open Complex Filter MeasureTheory Metric Set Topology
open scoped ENNReal NNReal Real ComplexConjugate

/-! ### Section 2.1: $H^\infty$ Embedding and Lemma 2.1 -/

private lemma blochBergmanWeight_monomial_of_mem (n : ℕ) {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1) :
    blochBergmanWeight (DiskBlochSpace.monomial n) z =
      ((n + 2 : ℕ) : ℂ) * ((1 - ‖z‖ ^ 2 : ℝ) : ℂ) * z ^ n := by
  rw [blochBergmanWeight_of_mem _ hz, DiskBlochSpace.monomial_apply_of_mem n hz]
  have hev : (DiskBlochSpace.monomial n : ℂ → ℂ) =ᶠ[𝓝 z] fun w : ℂ ↦ w ^ n := by
    filter_upwards [isOpen_ball.mem_nhds hz] with w hw
    exact DiskBlochSpace.monomial_apply_of_mem n hw
  rw [hev.deriv_eq]
  cases n with
  | zero =>
    simp
    ring
  | succ m =>
    have hd : deriv (fun w : ℂ ↦ w ^ (m + 1)) z = ((m + 1 : ℕ) : ℂ) * z ^ m := by
      simp
    rw [hd]
    push_cast
    rw [pow_succ]
    ring

private lemma taylorCoeffCLM_eq_integral_one_sub_norm_sq (g : DiskBergmanSpace 1) (n : ℕ) :
    (DiskBergmanSpace.taylorCoeffCLM 1 n g / (((n + 1 : ℕ) : ℂ) * ((n + 2 : ℕ) : ℂ))) =
      ∫ z, ((1 - ‖z‖ ^ 2 : ℝ) : ℂ) * star z ^ n * g z ∂diskArea := by
  have h1 : blochBergmanPairing (((n + 1 : ℕ) : ℂ) • DiskBlochSpace.monomial n) =
      DiskBergmanSpace.taylorCoeffCLM 1 n := by
    rw [← DiskBlochSpace.bergmanOneDualEquiv_symm_taylorCoeffCLM n,
      ← DiskBlochSpace.bergmanOneDualEquiv_apply,
      ContinuousLinearEquiv.apply_symm_apply]
  have h2 := congrArg (fun Λ : StrongDual ℂ (DiskBergmanSpace 1) ↦ Λ g) h1
  simp only [map_smulₛₗ, map_natCast, smul_apply, smul_eq_mul] at h2
  have hpair : blochBergmanPairing (DiskBlochSpace.monomial n) g =
      ((n + 2 : ℕ) : ℂ) * ∫ z, ((1 - ‖z‖ ^ 2 : ℝ) : ℂ) * star z ^ n * g z ∂diskArea := by
    rw [blochBergmanPairing_def, ← integral_const_mul]
    refine integral_congr_ae ?_
    filter_upwards [ae_mem_ball_diskAreaMeasure] with z hz
    rw [blochBergmanWeight_monomial_of_mem n hz]
    simp only [star_mul', star_pow, Complex.star_def, map_natCast, Complex.conj_ofReal]
    ring
  have hn1 : ((n + 1 : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero n)
  have hn2 : ((n + 2 : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero (n + 1))
  rw [← h2, hpair]
  field_simp [hn1, hn2]

private lemma iteratedDeriv_deriv (k : ℕ) (g : ℂ → ℂ) :
    iteratedDeriv k (deriv g) = iteratedDeriv (k + 1) g := by
  induction k with
  | zero =>
    ext z
    rw [iteratedDeriv_zero, zero_add, iteratedDeriv_one]
  | succ m ih =>
    ext z
    rw [iteratedDeriv_succ, ih, ← iteratedDeriv_succ]

private lemma taylorCoeff_add_two_eq_deriv2Bergman (f : MinimalMoebiusSpace) (n : ℕ) :
    (((n + 2).factorial : ℂ)⁻¹ * iteratedDeriv (n + 2) f 0) =
      DiskBergmanSpace.taylorCoeffCLM 1 n f.deriv2Bergman /
        (((n + 1 : ℕ) : ℂ) * ((n + 2 : ℕ) : ℂ)) := by
  rw [DiskBergmanSpace.taylorCoeffCLM_apply]
  have hz0 : (0 : ℂ) ∈ ball (0 : ℂ) 1 := mem_ball_self zero_lt_one
  have hev : iteratedDeriv 2 (f : ℂ → ℂ) =ᶠ[𝓝 0] (f.deriv2Bergman : ℂ → ℂ) := by
    filter_upwards [isOpen_ball.mem_nhds hz0] with w hw
    exact f.iteratedDeriv_two_eq_deriv2Bergman hw
  have hiter : iteratedDeriv n (f.deriv2Bergman : ℂ → ℂ) 0 = iteratedDeriv (n + 2) f 0 := by
    rw [← hev.iteratedDeriv_eq n, iteratedDeriv_succ, iteratedDeriv_one,
      iteratedDeriv_deriv, iteratedDeriv_deriv]
  have hfac : (((n + 2).factorial : ℂ))⁻¹ =
      (n.factorial : ℂ)⁻¹ / (((n + 1 : ℕ) : ℂ) * ((n + 2 : ℕ) : ℂ)) := by
    rw [Nat.factorial_succ (n + 1), Nat.factorial_succ n]
    push_cast
    rw [show (n : ℂ) + 1 + 1 = (n : ℂ) + 2 by ring, div_eq_mul_inv, mul_inv, mul_inv, mul_inv]
    ring
  rw [hiter, hfac, div_mul_eq_mul_div]

/-- Reproducing integral formula for $f \in B_1$ in terms of $f'' \in A^1(\mathbb{D})$:
$f(w) - f(0) - w f'(0) = \int_{\mathbb{D}} \frac{w^2 (1 - |z|^2)}{1 - \overline{z} w} f''(z)\,dA(z)$
for all $w \in \mathbb{D}$. -/
theorem MinimalMoebiusSpace.sub_taylor_one_eq_integral_deriv2Bergman
    (f : MinimalMoebiusSpace) {w : ℂ} (hw : w ∈ ball (0 : ℂ) 1) :
    f w - f 0 - w * deriv f 0 =
      ∫ z, (w ^ 2 * ((1 - ‖z‖ ^ 2 : ℝ) : ℂ) * (1 - star z * w)⁻¹) *
        f.deriv2Bergman z ∂diskArea := by
  have hw_lt : ‖w‖ < 1 := mem_ball_zero_iff.mp hw
  let g : DiskBergmanSpace 1 := f.deriv2Bergman
  let F : ℕ → ℂ → ℂ := fun n z ↦
    w ^ (n + 2) * (((1 - ‖z‖ ^ 2 : ℝ) : ℂ) * star z ^ n * g z)
  have hF_int : ∀ n : ℕ, Integrable (F n) diskArea := fun n ↦ by
    have hmeas : AEStronglyMeasurable (F n) diskArea := by
      rw [diskArea_eq_diskAreaMeasure]
      refine aestronglyMeasurable_diskAreaMeasure_of_continuousOn ?_
      exact continuousOn_const.mul
        (((Complex.continuous_ofReal.comp
          (continuous_const.sub (continuous_norm.pow 2))).continuousOn.mul
          (continuous_star.pow n).continuousOn).mul g.continuousOn)
    refine (g.integrable_diskArea.norm.const_mul (‖w‖ ^ (n + 2))).mono' hmeas ?_
    filter_upwards [ae_mem_ball_diskAreaMeasure] with z hz
    have hz_lt : ‖z‖ < 1 := mem_ball_zero_iff.mp hz
    have h1z : 0 ≤ 1 - ‖z‖ ^ 2 := by nlinarith [norm_nonneg z]
    have h1z_le : 1 - ‖z‖ ^ 2 ≤ 1 := by nlinarith [sq_nonneg ‖z‖]
    have hzn : ‖z‖ ^ n ≤ 1 := pow_le_one₀ (norm_nonneg z) hz_lt.le
    dsimp only [F]
    rw [norm_mul, norm_mul, norm_mul, norm_pow, norm_pow, norm_star,
      Complex.norm_of_nonneg h1z]
    calc
      ‖w‖ ^ (n + 2) * ((1 - ‖z‖ ^ 2) * ‖z‖ ^ n * ‖g z‖)
          ≤ ‖w‖ ^ (n + 2) * (1 * 1 * ‖g z‖) := by
            refine mul_le_mul_of_nonneg_left ?_ (by positivity)
            exact mul_le_mul (mul_le_mul h1z_le hzn (by positivity) zero_le_one)
              le_rfl (norm_nonneg _) (by positivity)
      _ = ‖w‖ ^ (n + 2) * ‖g z‖ := by ring
  have hF_norm_le : ∀ n : ℕ, ∫ z, ‖F n z‖ ∂diskArea ≤ ‖w‖ ^ (n + 2) * ‖g‖ := fun n ↦ by
    rw [g.norm_eq_integral_norm, ← integral_const_mul]
    refine integral_mono_ae (hF_int n).norm (g.integrable_diskArea.norm.const_mul _) ?_
    filter_upwards [ae_mem_ball_diskAreaMeasure] with z hz
    have hz_lt : ‖z‖ < 1 := mem_ball_zero_iff.mp hz
    have h1z : 0 ≤ 1 - ‖z‖ ^ 2 := by nlinarith [norm_nonneg z]
    have h1z_le : 1 - ‖z‖ ^ 2 ≤ 1 := by nlinarith [sq_nonneg ‖z‖]
    have hzn : ‖z‖ ^ n ≤ 1 := pow_le_one₀ (norm_nonneg z) hz_lt.le
    dsimp only [F]
    rw [norm_mul, norm_mul, norm_mul, norm_pow, norm_pow, norm_star,
      Complex.norm_of_nonneg h1z]
    calc
      ‖w‖ ^ (n + 2) * ((1 - ‖z‖ ^ 2) * ‖z‖ ^ n * ‖g z‖)
          ≤ ‖w‖ ^ (n + 2) * (1 * 1 * ‖g z‖) := by
            refine mul_le_mul_of_nonneg_left ?_ (by positivity)
            exact mul_le_mul (mul_le_mul h1z_le hzn (by positivity) zero_le_one)
              le_rfl (norm_nonneg _) (by positivity)
      _ = ‖w‖ ^ (n + 2) * ‖g z‖ := by ring
  have hsum_norm : Summable (fun n : ℕ ↦ ∫ z, ‖F n z‖ ∂diskArea) := by
    refine Summable.of_nonneg_of_le (fun _ ↦ integral_nonneg fun _ ↦ norm_nonneg _)
      hF_norm_le ?_
    have hgeom : Summable (fun n : ℕ ↦ ‖w‖ ^ n * (‖w‖ ^ 2 * ‖g‖)) :=
      (summable_geometric_of_lt_one (norm_nonneg w) hw_lt).mul_right (‖w‖ ^ 2 * ‖g‖)
    exact hgeom.congr fun n ↦ by rw [pow_add]; ring
  have hhas_int : HasSum (fun n : ℕ ↦ ∫ z, F n z ∂diskArea)
      (∫ z, (∑' n : ℕ, F n z) ∂diskArea) :=
    hasSum_integral_of_summable_integral_norm hF_int hsum_norm
  have htsum_eq : ∫ z, (∑' n : ℕ, F n z) ∂diskArea =
      ∫ z, (w ^ 2 * ((1 - ‖z‖ ^ 2 : ℝ) : ℂ) * (1 - star z * w)⁻¹) * g z ∂diskArea := by
    refine integral_congr_ae ?_
    filter_upwards [ae_mem_ball_diskAreaMeasure] with z hz
    have hzw : ‖star z * w‖ < 1 := by
      rw [norm_mul, norm_star]
      calc
        ‖z‖ * ‖w‖ ≤ 1 * ‖w‖ :=
          mul_le_mul_of_nonneg_right (mem_ball_zero_iff.mp hz).le (norm_nonneg w)
        _ = ‖w‖ := one_mul _
        _ < 1 := hw_lt
    have hgeom : HasSum (fun n : ℕ ↦ (star z * w) ^ n) ((1 - star z * w)⁻¹) :=
      hasSum_geometric_of_norm_lt_one hzw
    have hF_has : HasSum (fun n : ℕ ↦ F n z)
        ((w ^ 2 * ((1 - ‖z‖ ^ 2 : ℝ) : ℂ) * (1 - star z * w)⁻¹) * g z) := by
      have hmul := (hgeom.mul_left (w ^ 2 * ((1 - ‖z‖ ^ 2 : ℝ) : ℂ))).mul_right (g z)
      refine hmul.congr_fun fun n ↦ ?_
      dsimp only [F]
      rw [mul_pow, pow_add]
      ring
    exact hF_has.tsum_eq
  rw [htsum_eq] at hhas_int
  have hhas_taylor : HasSum (fun n : ℕ ↦ (((n.factorial : ℂ)⁻¹ * iteratedDeriv n f 0) * w ^ n))
      (f w) :=
    (Complex.hasSum_taylorSeries_on_ball f.differentiableOn hw).congr_fun fun n ↦ by
      simp only [sub_zero, smul_eq_mul]
      ring
  have hhas_shift := (hasSum_nat_add_iff' 2).mpr hhas_taylor
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
    Nat.factorial_zero, Nat.cast_one, inv_one, one_mul, iteratedDeriv_zero, pow_zero, mul_one,
    Nat.factorial_one, iteratedDeriv_one, pow_one] at hhas_shift
  have hshift_eq : f w - (f 0 + deriv f 0 * w) = f w - f 0 - w * deriv f 0 := by ring
  rw [hshift_eq] at hhas_shift
  have hterm_eq : ∀ n : ℕ,
      ∫ z, F n z ∂diskArea =
        (((n + 2).factorial : ℂ)⁻¹ * iteratedDeriv (n + 2) f 0) * w ^ (n + 2) := fun n ↦ by
    rw [taylorCoeff_add_two_eq_deriv2Bergman f n,
      taylorCoeffCLM_eq_integral_one_sub_norm_sq g n, mul_comm, ← integral_const_mul]
  exact (hhas_shift.congr_fun hterm_eq).unique hhas_int

/-- Every $f \in B_1$ satisfies $\|f(z)\| \le 2 \|f\|_{B_1}$ on $\mathbb{D}$ (`main.tex:156`). -/
theorem MinimalMoebiusSpace.norm_apply_le_two_mul_norm (f : MinimalMoebiusSpace) (z : ℂ) :
    ‖f z‖ ≤ 2 * ‖f‖ := by
  by_cases hz : z ∈ ball (0 : ℂ) 1
  · have hz_lt : ‖z‖ < 1 := mem_ball_zero_iff.mp hz
    have hrep := f.sub_taylor_one_eq_integral_deriv2Bergman hz
    have hrem_le : ‖f z - f 0 - z * deriv f 0‖ ≤ 2 * ‖f.deriv2Bergman‖ := by
      rw [hrep, f.deriv2Bergman.norm_eq_integral_norm, ← integral_const_mul]
      refine (norm_integral_le_integral_norm _).trans ?_
      refine integral_mono_ae
        (by
          have hmeas : AEStronglyMeasurable
              (fun w ↦ (z ^ 2 * ((1 - ‖w‖ ^ 2 : ℝ) : ℂ) * (1 - star w * z)⁻¹) *
                f.deriv2Bergman w) diskArea := by
            rw [diskArea_eq_diskAreaMeasure]
            refine aestronglyMeasurable_diskAreaMeasure_of_continuousOn ?_
            refine ((continuousOn_const.mul
              (Complex.continuous_ofReal.comp
                (continuous_const.sub (continuous_norm.pow 2))).continuousOn).mul ?_).mul
              f.deriv2Bergman.continuousOn
            refine ContinuousOn.inv₀
              (continuousOn_const.sub (continuous_star.mul continuous_const).continuousOn)
              fun w hw h0 ↦ ?_
            have hzw : ‖star w * z‖ < 1 := by
              rw [norm_mul, norm_star]
              nlinarith [mem_ball_zero_iff.mp hw, norm_nonneg w, norm_nonneg z]
            have h1 : (1 : ℂ) = star w * z := sub_eq_zero.mp h0
            rw [← h1, norm_one] at hzw
            exact lt_irrefl 1 hzw
          exact ((f.deriv2Bergman.integrable_diskArea.norm.const_mul 2).mono' hmeas (by
            filter_upwards [ae_mem_ball_diskAreaMeasure] with w hw
            have hw_lt : ‖w‖ < 1 := mem_ball_zero_iff.mp hw
            have h1w : 0 ≤ 1 - ‖w‖ ^ 2 := by nlinarith [norm_nonneg w]
            have hden : 1 - ‖w‖ ≤ ‖1 - star w * z‖ := by
              have htri := norm_sub_norm_le (1 : ℂ) (star w * z)
              rw [norm_one, norm_mul, norm_star] at htri
              nlinarith [norm_nonneg w, norm_nonneg z]
            have h1mw_pos : 0 < 1 - ‖w‖ := sub_pos.mpr hw_lt
            have hkern : ‖z ^ 2 * ((1 - ‖w‖ ^ 2 : ℝ) : ℂ) * (1 - star w * z)⁻¹‖ ≤ 2 := by
              rw [norm_mul, norm_mul, norm_pow, Complex.norm_of_nonneg h1w, norm_inv]
              have hquot : (1 - ‖w‖ ^ 2) * ‖1 - star w * z‖⁻¹ ≤ 2 := by
                rw [← div_eq_mul_inv, div_le_iff₀ (lt_of_lt_of_le h1mw_pos hden)]
                nlinarith [hden, norm_nonneg w]
              calc
                ‖z‖ ^ 2 * (1 - ‖w‖ ^ 2) * ‖1 - star w * z‖⁻¹
                    ≤ 1 * ((1 - ‖w‖ ^ 2) * ‖1 - star w * z‖⁻¹) := by
                      rw [mul_assoc]
                      exact mul_le_mul_of_nonneg_right
                        (pow_le_one₀ (norm_nonneg z) hz_lt.le) (by positivity)
                _ ≤ 2 := by linarith
            rw [norm_mul]
            exact mul_le_mul_of_nonneg_right hkern (norm_nonneg _))).norm)
        (f.deriv2Bergman.integrable_diskArea.norm.const_mul 2) ?_
      filter_upwards [ae_mem_ball_diskAreaMeasure] with w hw
      have hw_lt : ‖w‖ < 1 := mem_ball_zero_iff.mp hw
      have h1w : 0 ≤ 1 - ‖w‖ ^ 2 := by nlinarith [norm_nonneg w]
      have hden : 1 - ‖w‖ ≤ ‖1 - star w * z‖ := by
        have htri := norm_sub_norm_le (1 : ℂ) (star w * z)
        rw [norm_one, norm_mul, norm_star] at htri
        nlinarith [norm_nonneg w, norm_nonneg z]
      have h1mw_pos : 0 < 1 - ‖w‖ := sub_pos.mpr hw_lt
      have hkern : ‖z ^ 2 * ((1 - ‖w‖ ^ 2 : ℝ) : ℂ) * (1 - star w * z)⁻¹‖ ≤ 2 := by
        rw [norm_mul, norm_mul, norm_pow, Complex.norm_of_nonneg h1w, norm_inv]
        have hquot : (1 - ‖w‖ ^ 2) * ‖1 - star w * z‖⁻¹ ≤ 2 := by
          rw [← div_eq_mul_inv, div_le_iff₀ (lt_of_lt_of_le h1mw_pos hden)]
          nlinarith [hden, norm_nonneg w]
        calc
          ‖z‖ ^ 2 * (1 - ‖w‖ ^ 2) * ‖1 - star w * z‖⁻¹
              ≤ 1 * ((1 - ‖w‖ ^ 2) * ‖1 - star w * z‖⁻¹) := by
                rw [mul_assoc]
                exact mul_le_mul_of_nonneg_right
                  (pow_le_one₀ (norm_nonneg z) hz_lt.le) (by positivity)
          _ ≤ 2 := by linarith
      rw [norm_mul]
      exact mul_le_mul_of_nonneg_right hkern (norm_nonneg _)
    have hsplit : f z = f 0 + z * deriv f 0 + (f z - f 0 - z * deriv f 0) := by ring
    have h1 : ‖f z‖ ≤ ‖f 0‖ + ‖z * deriv f 0‖ + ‖f z - f 0 - z * deriv f 0‖ := by
      have ha := norm_add_le (f 0 + z * deriv f 0) (f z - f 0 - z * deriv f 0)
      rw [← hsplit] at ha
      linarith [norm_add_le (f 0) (z * deriv f 0)]
    have h2 : ‖z * deriv f 0‖ ≤ ‖deriv f 0‖ := by
      rw [norm_mul]
      exact (mul_le_mul_of_nonneg_right hz_lt.le (norm_nonneg _)).trans_eq (one_mul _)
    have hnorm : ‖f‖ = ‖f 0‖ + ‖deriv f 0‖ + ‖f.deriv2Bergman‖ := by
      rw [f.norm_eq, ← diskArea_eq_diskAreaMeasure, ← f.deriv2Bergman.norm_eq_integral_norm]
    linarith [norm_nonneg (f 0), norm_nonneg (deriv f 0)]
  · rw [f.apply_of_notMem hz, norm_zero]
    positivity

/-- Canonical inclusion of `MinimalMoebiusSpace` into `Complex.DiskHInftySpace`. -/
def MinimalMoebiusSpace.toDiskHInftySpace (f : MinimalMoebiusSpace) : DiskHInftySpace :=
  DiskWeightedBanachSpace.mkOfDifferentiableOn (fun _ : ℂ ↦ (1 : ℝ)) f f.differentiableOn
    (C := 2 * ‖f‖) fun z _ ↦ by
      rw [one_mul]
      exact f.norm_apply_le_two_mul_norm z

@[simp]
theorem MinimalMoebiusSpace.toDiskHInftySpace_apply_of_mem (f : MinimalMoebiusSpace)
    {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1) :
    f.toDiskHInftySpace z = f z := by
  exact DiskWeightedBanachSpace.mkOfDifferentiableOn_apply_of_mem _ _ _ _ hz

theorem MinimalMoebiusSpace.norm_toDiskHInftySpace_le (f : MinimalMoebiusSpace) :
    ‖f.toDiskHInftySpace‖ ≤ 2 * ‖f‖ := by
  refine DiskWeightedBanachSpace.norm_le_of_forall_mem_ball _ fun z hz ↦ ?_
  rw [one_mul, f.toDiskHInftySpace_apply_of_mem hz]
  exact f.norm_apply_le_two_mul_norm z

/-- Explicit constant $C_n = 2 \cdot n! \cdot 4^n > 0$ for Lemma 2.1. -/
def lemma21Const (n : ℕ) : ℝ :=
  2 * ((n.factorial : ℝ) * (4 : ℝ) ^ n)

theorem lemma21Const_pos (n : ℕ) : 0 < lemma21Const n := by
  dsimp only [lemma21Const]
  positivity

@[simp]
theorem lemma21Const_zero : lemma21Const 0 = 2 := by
  simp [lemma21Const]

/-- Quantitative form of **Lemma 2.1** (`\label{l10}`, `main.tex:162-165`):
for every $n \in \mathbb{N}$, $f \in B_1$, and $z \in \mathbb{D}$,
$(1 - |z|^2)^n |f^{(n)}(z)| \le (2 \cdot n! \cdot 4^n) \|f\|_{B_1}$. -/
theorem lemma_2_1_explicit (n : ℕ) (f : MinimalMoebiusSpace) {z : ℂ}
    (hz : z ∈ ball (0 : ℂ) 1) :
    (1 - ‖z‖ ^ 2) ^ n * ‖iteratedDeriv n f z‖ ≤ lemma21Const n * ‖f‖ := by
  have hev : (f.toDiskHInftySpace : ℂ → ℂ) =ᶠ[𝓝 z] (f : ℂ → ℂ) := by
    filter_upwards [isOpen_ball.mem_nhds hz] with w hw
    exact f.toDiskHInftySpace_apply_of_mem hw
  have h1 := DiskHInftySpace.norm_iteratedDeriv_le f.toDiskHInftySpace n hz
  have h1z_pos : 0 < 1 - ‖z‖ ^ 2 := by nlinarith [mem_ball_zero_iff.mp hz, norm_nonneg z]
  rw [hev.iteratedDeriv_eq n, Real.rpow_neg h1z_pos.le] at h1
  norm_cast at h1
  push_cast at h1
  have hmul := mul_le_mul_of_nonneg_left h1 (pow_nonneg h1z_pos.le n)
  have hcancel : (1 - ‖z‖ ^ 2) ^ n * ((n.factorial : ℝ) * (4 : ℝ) ^ n *
      ‖f.toDiskHInftySpace‖ * ((1 - ‖z‖ ^ 2) ^ n)⁻¹) =
      (n.factorial : ℝ) * (4 : ℝ) ^ n * ‖f.toDiskHInftySpace‖ := by
    field_simp [(pow_pos h1z_pos n).ne']
  rw [hcancel] at hmul
  calc
    (1 - ‖z‖ ^ 2) ^ n * ‖iteratedDeriv n f z‖
        ≤ (n.factorial : ℝ) * (4 : ℝ) ^ n * ‖f.toDiskHInftySpace‖ := hmul
    _ ≤ (n.factorial : ℝ) * (4 : ℝ) ^ n * (2 * ‖f‖) :=
          mul_le_mul_of_nonneg_left f.norm_toDiskHInftySpace_le (by positivity)
    _ = lemma21Const n * ‖f‖ := by
          dsimp only [lemma21Const]
          ring

/-- Pointwise form of **Lemma 2.1** (`\label{l10}`, `main.tex:162-165`):
$\|f^{(n)}(z)\| \le \frac{C_n}{(1 - |z|^2)^n} \|f\|_{B_1}$ for $z \in \mathbb{D}$. -/
theorem norm_iteratedDeriv_le_div_one_sub_norm_sq_pow (n : ℕ) (f : MinimalMoebiusSpace)
    {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1) :
    ‖iteratedDeriv n f z‖ ≤ lemma21Const n * ‖f‖ / (1 - ‖z‖ ^ 2) ^ n := by
  have hpos : 0 < (1 - ‖z‖ ^ 2) ^ n :=
    pow_pos (by nlinarith [mem_ball_zero_iff.mp hz, norm_nonneg z]) n
  rw [le_div_iff₀ hpos, mul_comm]
  exact lemma_2_1_explicit n f hz

/-- **Lemma 2.1** (`\label{l10}`, `main.tex:162-165`):
For every $n \in \mathbb{N}$, there exists a positive constant $C > 0$ such that for every
$f \in B_1$ and $z \in \mathbb{D}$, $(1 - |z|^2)^n |f^{(n)}(z)| \le C \|f\|_{B_1}$. -/
theorem lemma_2_1 (n : ℕ) :
    ∃ C > 0, ∀ f : MinimalMoebiusSpace, ∀ z ∈ ball (0 : ℂ) 1,
      (1 - ‖z‖ ^ 2) ^ n * ‖iteratedDeriv n f z‖ ≤ C * ‖f‖ :=
  ⟨lemma21Const n, lemma21Const_pos n, fun f _ hz ↦ lemma_2_1_explicit n f hz⟩

/-! ### Section 2.2: Test Functions $f_{j,a}$ and Lemma 2.2 -/

/-- Rising Pochhammer product $P_k(j) = \prod_{r=0}^{k-1} (j + r)$ appearing in the $k$-th
derivative of $f_{j,a}(z) = \left(\frac{1-|a|^2}{1-\overline{a}z}\right)^j$. -/
def ascPochhammer (j k : ℕ) : ℂ :=
  ∏ r ∈ Finset.range k, ((j + r : ℕ) : ℂ)

@[simp]
theorem ascPochhammer_zero (j : ℕ) : ascPochhammer j 0 = 1 := by
  simp [ascPochhammer]

theorem ascPochhammer_succ (j k : ℕ) :
    ascPochhammer j (k + 1) = ascPochhammer j k * ((j + k : ℕ) : ℂ) := by
  simp [ascPochhammer, Finset.prod_range_succ]

@[simp]
theorem ascPochhammer_one (j : ℕ) : ascPochhammer j 1 = (j : ℂ) := by
  rw [ascPochhammer_succ, ascPochhammer_zero, add_zero, one_mul]

@[simp]
theorem ascPochhammer_two (j : ℕ) :
    ascPochhammer j 2 = (j : ℂ) * ((j + 1 : ℕ) : ℂ) := by
  rw [ascPochhammer_succ, ascPochhammer_one]

@[simp]
theorem ascPochhammer_one_left (k : ℕ) : ascPochhammer 1 k = (k.factorial : ℂ) := by
  induction k with
  | zero => simp
  | succ n ih =>
    rw [ascPochhammer_succ, ih, Nat.factorial_succ, add_comm 1 n]
    push_cast
    ring

theorem ascPochhammer_ne_zero {j : ℕ} (hj : 0 < j) (k : ℕ) : ascPochhammer j k ≠ 0 := by
  rw [ascPochhammer, Finset.prod_ne_zero_iff]
  intro r _
  exact Nat.cast_ne_zero.mpr (by omega)

theorem norm_ascPochhammer (j k : ℕ) :
    ‖ascPochhammer j k‖ = ∏ r ∈ Finset.range k, ((j + r : ℕ) : ℝ) := by
  induction k with
  | zero => simp
  | succ n ih =>
    rw [ascPochhammer_succ, norm_mul, ih, Finset.prod_range_succ, Complex.norm_natCast]

/-- Fundamental Pochhammer shift identity:
$j \cdot P_k(j + 1) = (k + j) \cdot P_k(j)$ for all $j, k \in \mathbb{N}$. -/
theorem mul_ascPochhammer_succ_left (j k : ℕ) :
    (j : ℂ) * ascPochhammer (j + 1) k = ((k + j : ℕ) : ℂ) * ascPochhammer j k := by
  induction k with
  | zero => simp
  | succ n ih =>
    rw [ascPochhammer_succ, ascPochhammer_succ, ← mul_assoc, ih]
    push_cast
    ring

/-- Degree-raising identity for `ascPochhammer`:
$P_k(j) (k - s) = j P_k(j + 1) - (s + j) P_k(j)$. -/
theorem ascPochhammer_mul_sub (j k : ℕ) (s : ℂ) :
    ascPochhammer j k * ((k : ℂ) - s) =
      (j : ℂ) * ascPochhammer (j + 1) k - (s + (j : ℂ)) * ascPochhammer j k := by
  have h := mul_ascPochhammer_succ_left j k
  push_cast at h
  calc
    ascPochhammer j k * ((k : ℂ) - s)
        = ((k : ℂ) + (j : ℂ)) * ascPochhammer j k - (s + (j : ℂ)) * ascPochhammer j k := by ring
    _ = (j : ℂ) * ascPochhammer (j + 1) k - (s + (j : ℂ)) * ascPochhammer j k := by rw [h]

/-- Raw function $f_{j,a}(z) = \left(\frac{1-|a|^2}{1-\overline{a}z}\right)^j$ (`main.tex:169`). -/
def testFunRaw (j : ℕ) (a z : ℂ) : ℂ :=
  (((1 - ‖a‖ ^ 2 : ℝ) : ℂ) / (1 - star a * z)) ^ j

theorem testFunRaw_def (j : ℕ) (a z : ℂ) :
    testFunRaw j a z = (((1 - ‖a‖ ^ 2 : ℝ) : ℂ) / (1 - star a * z)) ^ j := by
  rfl

theorem testFunRaw_eq_mul_inv (j : ℕ) (a z : ℂ) :
    testFunRaw j a z = ((1 - ‖a‖ ^ 2 : ℝ) : ℂ) ^ j * ((1 - star a * z) ^ j)⁻¹ := by
  rw [testFunRaw_def, div_eq_mul_inv, mul_pow, inv_pow]

private lemma one_sub_star_mul_ne_zero {a z : ℂ} (ha : a ∈ ball (0 : ℂ) 1)
    (hz : z ∈ ball (0 : ℂ) 1) : 1 - star a * z ≠ 0 := by
  intro h
  have h1 : (1 : ℂ) = star a * z := sub_eq_zero.mp h
  have hlt : ‖star a * z‖ < 1 := by
    rw [norm_mul, norm_star]
    calc
      ‖a‖ * ‖z‖ ≤ 1 * ‖z‖ :=
        mul_le_mul_of_nonneg_right (mem_ball_zero_iff.mp ha).le (norm_nonneg z)
      _ = ‖z‖ := one_mul _
      _ < 1 := mem_ball_zero_iff.mp hz
  rw [← h1, norm_one] at hlt
  exact lt_irrefl 1 hlt

private lemma hasDerivAt_inv_one_sub_star_mul_pow (n : ℕ) {a z : ℂ}
    (ha : a ∈ ball (0 : ℂ) 1) (hz : z ∈ ball (0 : ℂ) 1) :
    HasDerivAt (fun w : ℂ ↦ ((1 - star a * w) ^ n)⁻¹)
      ((n : ℂ) * star a * ((1 - star a * z) ^ (n + 1))⁻¹) z := by
  have hne : 1 - star a * z ≠ 0 := one_sub_star_mul_ne_zero ha hz
  have h1 : HasDerivAt (fun w : ℂ ↦ (1 - star a * w)⁻¹)
      (star a * ((1 - star a * z) ^ 2)⁻¹) z := by
    have hlin : HasDerivAt (fun w : ℂ ↦ 1 - star a * w) (-star a) z := by
      simpa using ((hasDerivAt_id z).const_mul (star a)).const_sub (1 : ℂ)
    simpa [neg_div, neg_neg, div_eq_mul_inv] using hlin.fun_inv hne
  induction n with
  | zero =>
    simpa using hasDerivAt_const z (1 : ℂ)
  | succ m ih =>
    have hfun : (fun w : ℂ ↦ ((1 - star a * w) ^ (m + 1))⁻¹) =
        fun w : ℂ ↦ ((1 - star a * w) ^ m)⁻¹ * (1 - star a * w)⁻¹ := by
      funext w
      rw [pow_succ, mul_inv]
    rw [hfun]
    refine (ih.mul h1).congr_deriv ?_
    push_cast
    rw [pow_succ _ (m + 1), pow_succ _ m, sq]
    simp only [mul_inv]
    ring

theorem differentiableOn_testFunRaw (j : ℕ) {a : ℂ} (ha : a ∈ ball (0 : ℂ) 1) :
    DifferentiableOn ℂ (testFunRaw j a) (ball (0 : ℂ) 1) := by
  intro z hz
  have hfun : testFunRaw j a =
      fun w ↦ ((1 - ‖a‖ ^ 2 : ℝ) : ℂ) ^ j * ((1 - star a * w) ^ j)⁻¹ := by
    funext w; exact testFunRaw_eq_mul_inv j a w
  rw [hfun]
  exact ((hasDerivAt_inv_one_sub_star_mul_pow j ha hz).const_mul
    (((1 - ‖a‖ ^ 2 : ℝ) : ℂ) ^ j)).differentiableAt.differentiableWithinAt

/-- Closed-form formula for the $k$-th derivative of $f_{j,a}$ on $\mathbb{D}$:
$f_{j,a}^{(k)}(z) = P_k(j) \overline{a}^k (1 - |a|^2)^j (1 - \overline{a}z)^{-(j+k)}$. -/
theorem iteratedDeriv_testFunRaw (j k : ℕ) {a z : ℂ}
    (ha : a ∈ ball (0 : ℂ) 1) (hz : z ∈ ball (0 : ℂ) 1) :
    iteratedDeriv k (testFunRaw j a) z =
      ascPochhammer j k * star a ^ k * ((1 - ‖a‖ ^ 2 : ℝ) : ℂ) ^ j *
        ((1 - star a * z) ^ (j + k))⁻¹ := by
  induction k generalizing z with
  | zero =>
    simp [testFunRaw_eq_mul_inv]
  | succ n ih =>
    rw [iteratedDeriv_succ]
    have hev : iteratedDeriv n (testFunRaw j a) =ᶠ[𝓝 z] fun w : ℂ ↦
        (ascPochhammer j n * star a ^ n * ((1 - ‖a‖ ^ 2 : ℝ) : ℂ) ^ j) *
          ((1 - star a * w) ^ (j + n))⁻¹ := by
      filter_upwards [isOpen_ball.mem_nhds hz] with w hw
      rw [ih hw]
    rw [hev.deriv_eq,
      ((hasDerivAt_inv_one_sub_star_mul_pow (j + n) ha hz).const_mul _).deriv,
      ascPochhammer_succ, pow_succ (star a) n, show j + (n + 1) = j + n + 1 by omega]
    ring

/-- Evaluation of $f_{j,a}^{(k)}$ at $z = a \in \mathbb{D}$:
$f_{j,a}^{(k)}(a) = P_k(j) \frac{\overline{a}^k}{(1 - |a|^2)^k}$. -/
theorem iteratedDeriv_testFunRaw_self (j k : ℕ) {a : ℂ} (ha : a ∈ ball (0 : ℂ) 1) :
    iteratedDeriv k (testFunRaw j a) a =
      ascPochhammer j k * star a ^ k / ((1 - ‖a‖ ^ 2 : ℝ) : ℂ) ^ k := by
  rw [iteratedDeriv_testFunRaw j k ha ha]
  have h1a : 1 - star a * a = ((1 - ‖a‖ ^ 2 : ℝ) : ℂ) := by
    rw [Complex.ofReal_sub, Complex.ofReal_one, Complex.star_def, Complex.conj_mul',
      Complex.ofReal_pow]
  have hne : ((1 - ‖a‖ ^ 2 : ℝ) : ℂ) ≠ 0 := by
    rw [Complex.ofReal_ne_zero]
    have ha_lt : ‖a‖ < 1 := mem_ball_zero_iff.mp ha
    nlinarith [norm_nonneg a]
  rw [h1a, pow_add, mul_inv, div_eq_mul_inv]
  have hcancel : ((1 - ‖a‖ ^ 2 : ℝ) : ℂ) ^ j * (((1 - ‖a‖ ^ 2 : ℝ) : ℂ) ^ j)⁻¹ = 1 :=
    mul_inv_cancel₀ (pow_ne_zero j hne)
  calc
    ascPochhammer j k * star a ^ k * ((1 - ‖a‖ ^ 2 : ℝ) : ℂ) ^ j *
        ((((1 - ‖a‖ ^ 2 : ℝ) : ℂ) ^ j)⁻¹ * (((1 - ‖a‖ ^ 2 : ℝ) : ℂ) ^ k)⁻¹)
        = ascPochhammer j k * star a ^ k *
            (((1 - ‖a‖ ^ 2 : ℝ) : ℂ) ^ j * (((1 - ‖a‖ ^ 2 : ℝ) : ℂ) ^ j)⁻¹) *
            (((1 - ‖a‖ ^ 2 : ℝ) : ℂ) ^ k)⁻¹ := by ring
    _ = ascPochhammer j k * star a ^ k * (((1 - ‖a‖ ^ 2 : ℝ) : ℂ) ^ k)⁻¹ := by
          rw [hcancel, mul_one]

private lemma norm_iteratedDeriv_two_testFunRaw_le (j : ℕ) {a z : ℂ}
    (ha : a ∈ ball (0 : ℂ) 1) (hz : z ∈ ball (0 : ℂ) 1) :
    ‖iteratedDeriv 2 (testFunRaw j a) z‖ ≤
      ((j * (j + 1) : ℕ) : ℝ) * (2 : ℝ) ^ (j - 1) * (1 - ‖a‖ ^ 2) *
        ‖1 - star a * z‖ ^ (-3 : ℝ) := by
  rw [iteratedDeriv_testFunRaw j 2 ha hz]
  cases j with
  | zero =>
    simp only [ascPochhammer_two, CharP.cast_eq_zero, zero_mul, norm_zero, zero_tsub, pow_zero,
      mul_one]
    positivity
  | succ m =>
    have ha_lt : ‖a‖ < 1 := mem_ball_zero_iff.mp ha
    have hz_lt : ‖z‖ < 1 := mem_ball_zero_iff.mp hz
    have h1a_pos : 0 < 1 - ‖a‖ ^ 2 := by nlinarith [norm_nonneg a]
    have hden_pos : 0 < ‖1 - star a * z‖ := norm_pos_iff.mpr (one_sub_star_mul_ne_zero ha hz)
    have hden_ge : 1 - ‖a‖ ≤ ‖1 - star a * z‖ := by
      have htri := norm_sub_norm_le (1 : ℂ) (star a * z)
      rw [norm_one, norm_mul, norm_star] at htri
      nlinarith [norm_nonneg a, norm_nonneg z]
    have hquot_le : (1 - ‖a‖ ^ 2) / ‖1 - star a * z‖ ≤ 2 := by
      rw [div_le_iff₀ hden_pos]
      nlinarith [hden_ge, norm_nonneg a]
    have hpow_le : ((1 - ‖a‖ ^ 2) / ‖1 - star a * z‖) ^ m ≤ (2 : ℝ) ^ m :=
      pow_le_pow_left₀ (by positivity) hquot_le m
    have hpoch : ‖ascPochhammer (m + 1) 2‖ = (((m + 1) * (m + 1 + 1) : ℕ) : ℝ) := by
      rw [ascPochhammer_two, norm_mul, Complex.norm_natCast, Complex.norm_natCast]
      push_cast
      ring
    have ha_sq : ‖a‖ ^ 2 ≤ 1 := pow_le_one₀ (norm_nonneg a) ha_lt.le
    have hrpow : ‖1 - star a * z‖ ^ (-3 : ℝ) = (‖1 - star a * z‖ ^ 3)⁻¹ := by
      rw [show (-3 : ℝ) = -((3 : ℕ) : ℝ) by norm_num, Real.rpow_neg hden_pos.le,
        Real.rpow_natCast]
    rw [norm_mul, norm_mul, norm_mul, hpoch, norm_pow, norm_star, norm_pow,
      Complex.norm_of_nonneg h1a_pos.le, norm_inv, norm_pow, Nat.succ_sub_one, hrpow]
    have hrew : (1 - ‖a‖ ^ 2) ^ (m + 1) * (‖1 - star a * z‖ ^ (m + 1 + 2))⁻¹ =
        ((1 - ‖a‖ ^ 2) / ‖1 - star a * z‖) ^ m * (1 - ‖a‖ ^ 2) *
          (‖1 - star a * z‖ ^ 3)⁻¹ := by
      rw [div_pow, show m + 1 + 2 = m + 3 by omega, pow_add ‖1 - star a * z‖ m 3,
        pow_succ (1 - ‖a‖ ^ 2) m, mul_inv]
      ring
    calc
      (((m + 1) * (m + 1 + 1) : ℕ) : ℝ) * ‖a‖ ^ 2 * (1 - ‖a‖ ^ 2) ^ (m + 1) *
          (‖1 - star a * z‖ ^ (m + 1 + 2))⁻¹
          = (((m + 1) * (m + 1 + 1) : ℕ) : ℝ) * ‖a‖ ^ 2 *
              ((1 - ‖a‖ ^ 2) ^ (m + 1) * (‖1 - star a * z‖ ^ (m + 1 + 2))⁻¹) := by ring
      _ = (((m + 1) * (m + 1 + 1) : ℕ) : ℝ) * ‖a‖ ^ 2 *
            (((1 - ‖a‖ ^ 2) / ‖1 - star a * z‖) ^ m * (1 - ‖a‖ ^ 2) *
              (‖1 - star a * z‖ ^ 3)⁻¹) := by rw [hrew]
      _ ≤ (((m + 1) * (m + 1 + 1) : ℕ) : ℝ) * 1 *
            ((2 : ℝ) ^ m * (1 - ‖a‖ ^ 2) * (‖1 - star a * z‖ ^ 3)⁻¹) := by
              refine mul_le_mul (mul_le_mul_of_nonneg_left ha_sq (by positivity)) ?_
                (by positivity) (by positivity)
              exact mul_le_mul_of_nonneg_right
                (mul_le_mul_of_nonneg_right hpow_le h1a_pos.le) (by positivity)
      _ = (((m + 1) * (m + 1 + 1) : ℕ) : ℝ) * (2 : ℝ) ^ m * (1 - ‖a‖ ^ 2) *
            (‖1 - star a * z‖ ^ 3)⁻¹ := by ring

private lemma integrable_diskArea_of_continuousOn_bdd {E : Type*} [NormedAddCommGroup E]
    {f : ℂ → E} (hf : ContinuousOn f (ball (0 : ℂ) 1)) {C : ℝ}
    (hC : ∀ z ∈ ball (0 : ℂ) 1, ‖f z‖ ≤ C) :
    Integrable f diskAreaMeasure := by
  have hmeas : AEStronglyMeasurable f diskAreaMeasure :=
    aestronglyMeasurable_diskAreaMeasure_of_continuousOn hf
  rw [← diskArea_eq_diskAreaMeasure] at hmeas ⊢
  exact Integrable.of_bound hmeas C
    (ae_mem_ball_diskAreaMeasure.mono fun z hz ↦ hC z hz)

private lemma memLp_iteratedDeriv_two_testFunRaw (j : ℕ) {a : ℂ} (ha : a ∈ ball (0 : ℂ) 1) :
    MemLp (iteratedDeriv 2 (testFunRaw j a)) (ENNReal.ofReal 1) diskAreaMeasure := by
  rw [ENNReal.ofReal_one]
  refine memLp_one_iff_integrable.mpr ?_
  have hcont : ContinuousOn (iteratedDeriv 2 (testFunRaw j a)) (ball (0 : ℂ) 1) := by
    refine ((continuousOn_const
      (c := ascPochhammer j 2 * star a ^ 2 * ((1 - ‖a‖ ^ 2 : ℝ) : ℂ) ^ j)).mul
      (ContinuousOn.inv₀
        ((continuous_const.sub (continuous_const.mul continuous_id)).pow (j + 2)).continuousOn
        fun z hz ↦ pow_ne_zero (j + 2) (one_sub_star_mul_ne_zero ha hz))).congr fun z hz ↦ ?_
    exact iteratedDeriv_testFunRaw j 2 ha hz
  have ha_lt : ‖a‖ < 1 := mem_ball_zero_iff.mp ha
  have h1a : 0 < 1 - ‖a‖ := sub_pos.mpr ha_lt
  have h1a2 : 0 ≤ 1 - ‖a‖ ^ 2 := by nlinarith [norm_nonneg a]
  refine integrable_diskArea_of_continuousOn_bdd hcont
    (C := ((j * (j + 1) : ℕ) : ℝ) * (2 : ℝ) ^ (j - 1) * (1 - ‖a‖ ^ 2) * (1 - ‖a‖) ^ (-3 : ℝ))
    fun z hz ↦ ?_
  have hden_ge : 1 - ‖a‖ ≤ ‖1 - star a * z‖ := by
    have htri := norm_sub_norm_le (1 : ℂ) (star a * z)
    rw [norm_one, norm_mul, norm_star] at htri
    nlinarith [mem_ball_zero_iff.mp hz, norm_nonneg a, norm_nonneg z]
  have hrpow : ‖1 - star a * z‖ ^ (-3 : ℝ) ≤ (1 - ‖a‖) ^ (-3 : ℝ) :=
    Real.rpow_le_rpow_of_nonpos h1a hden_ge (by norm_num)
  exact (norm_iteratedDeriv_two_testFunRaw_le j ha hz).trans
    (mul_le_mul_of_nonneg_left hrpow (by positivity))

/-- The test function $f_{j,a} \in B_1$ (`\label{l11}`, `main.tex:169-171`) for $j \in \mathbb{N}$
and $a \in \mathbb{D}$ (normalized to `0` if $a \notin \mathbb{D}$). -/
def testFun (j : ℕ) (a : ℂ) : MinimalMoebiusSpace := by
  classical
  exact if ha : a ∈ ball (0 : ℂ) 1 then
    MinimalMoebiusSpace.mkOfDifferentiableOn (testFunRaw j a)
      (differentiableOn_testFunRaw j ha) (memLp_iteratedDeriv_two_testFunRaw j ha)
  else 0

@[simp]
theorem testFun_apply_of_mem (j : ℕ) {a z : ℂ} (ha : a ∈ ball (0 : ℂ) 1)
    (hz : z ∈ ball (0 : ℂ) 1) :
    testFun j a z = (((1 - ‖a‖ ^ 2 : ℝ) : ℂ) / (1 - star a * z)) ^ j := by
  simp only [testFun, ha, ↓reduceDIte,
    MinimalMoebiusSpace.mkOfDifferentiableOn_apply_of_mem _ _ _ hz, testFunRaw_def]

theorem testFun_eq_zero_of_notMem (j : ℕ) {a : ℂ} (ha : a ∉ ball (0 : ℂ) 1) :
    testFun j a = 0 := by
  simp only [testFun, ha, ↓reduceDIte]

/-- Derivative formula for `testFun j a` on $\mathbb{D}$. -/
theorem iteratedDeriv_testFun_of_mem (j k : ℕ) {a z : ℂ}
    (ha : a ∈ ball (0 : ℂ) 1) (hz : z ∈ ball (0 : ℂ) 1) :
    iteratedDeriv k (testFun j a) z =
      ascPochhammer j k * star a ^ k * ((1 - ‖a‖ ^ 2 : ℝ) : ℂ) ^ j *
        ((1 - star a * z) ^ (j + k))⁻¹ := by
  have hev : (testFun j a : ℂ → ℂ) =ᶠ[𝓝 z] testFunRaw j a := by
    filter_upwards [isOpen_ball.mem_nhds hz] with w hw
    exact testFun_apply_of_mem j ha hw
  rw [hev.iteratedDeriv_eq k, iteratedDeriv_testFunRaw j k ha hz]

/-- Evaluation of $(f_{j,a})^{(k)}$ at $z = a \in \mathbb{D}$:
$f_{j,a}^{(k)}(a) = P_k(j) \frac{\overline{a}^k}{(1 - |a|^2)^k}$. -/
theorem iteratedDeriv_testFun_self (j k : ℕ) {a : ℂ} (ha : a ∈ ball (0 : ℂ) 1) :
    iteratedDeriv k (testFun j a) a =
      ascPochhammer j k * star a ^ k / ((1 - ‖a‖ ^ 2 : ℝ) : ℂ) ^ k := by
  have hev : (testFun j a : ℂ → ℂ) =ᶠ[𝓝 a] testFunRaw j a := by
    filter_upwards [isOpen_ball.mem_nhds ha] with w hw
    exact testFun_apply_of_mem j ha hw
  rw [hev.iteratedDeriv_eq k, iteratedDeriv_testFunRaw_self j k ha]

/-- Explicit uniform $B_1$-norm bound $B_j = 1 + j + j(j+1) 2^j$ for $f_{j,a}$. -/
def testFunNormBound (j : ℕ) : ℝ :=
  1 + (j : ℝ) + ((j * (j + 1) : ℕ) : ℝ) * (2 : ℝ) ^ j

theorem testFunNormBound_pos (j : ℕ) : 0 < testFunNormBound j := by
  dsimp only [testFunNormBound]
  positivity

/-- Uniform $B_1$-norm bound $\|f_{j,a}\|_{B_1} \le 1 + j + j(j+1) 2^j$ for all $j \in \mathbb{N}$
and $a \in \mathbb{C}$ (`\label{l11}`, `main.tex:171`). -/
theorem norm_testFun_le (j : ℕ) (a : ℂ) :
    ‖testFun j a‖ ≤ testFunNormBound j := by
  by_cases ha : a ∈ ball (0 : ℂ) 1
  · rw [MinimalMoebiusSpace.norm_eq]
    have hz0 : (0 : ℂ) ∈ ball (0 : ℂ) 1 := mem_ball_self zero_lt_one
    have ha_lt : ‖a‖ < 1 := mem_ball_zero_iff.mp ha
    have h1a_pos : 0 < 1 - ‖a‖ ^ 2 := by nlinarith [norm_nonneg a]
    have h1a_le : 1 - ‖a‖ ^ 2 ≤ 1 := by nlinarith [sq_nonneg ‖a‖]
    have hf0 : ‖testFun j a 0‖ ≤ 1 := by
      rw [testFun_apply_of_mem j ha hz0]
      simp only [mul_zero, sub_zero, div_one, norm_pow, Complex.norm_of_nonneg h1a_pos.le]
      exact pow_le_one₀ h1a_pos.le h1a_le
    have hdf0 : ‖deriv (testFun j a) 0‖ ≤ (j : ℝ) := by
      have hd1 := iteratedDeriv_testFun_of_mem j 1 ha hz0
      rw [iteratedDeriv_one] at hd1
      rw [hd1]
      simp only [ascPochhammer_one, pow_one, mul_zero, sub_zero, one_pow, inv_one, mul_one,
        norm_mul, norm_pow, Complex.norm_natCast, norm_star, Complex.norm_of_nonneg h1a_pos.le]
      calc
        (j : ℝ) * ‖a‖ * (1 - ‖a‖ ^ 2) ^ j ≤ (j : ℝ) * 1 * 1 := by
          refine mul_le_mul (mul_le_mul_of_nonneg_left ha_lt.le (Nat.cast_nonneg j))
            (pow_le_one₀ h1a_pos.le h1a_le) (by positivity) (by positivity)
        _ = (j : ℝ) := by ring
    have hint : ∫ z, ‖(testFun j a).deriv2Bergman z‖ ∂diskAreaMeasure ≤
        ((j * (j + 1) : ℕ) : ℝ) * (2 : ℝ) ^ j := by
      have hpt : ∀ᵐ z ∂diskAreaMeasure,
          ‖(testFun j a).deriv2Bergman z‖ ≤
            (((j * (j + 1) : ℕ) : ℝ) * (2 : ℝ) ^ (j - 1) * (1 - ‖a‖ ^ 2)) *
              ‖1 - star a * z‖ ^ (-3 : ℝ) := by
        filter_upwards [ae_mem_ball_diskAreaMeasure] with z hz
        rw [← (testFun j a).iteratedDeriv_two_eq_deriv2Bergman hz]
        have hev : (testFun j a : ℂ → ℂ) =ᶠ[𝓝 z] testFunRaw j a := by
          filter_upwards [isOpen_ball.mem_nhds hz] with w hw
          exact testFun_apply_of_mem j ha hw
        rw [hev.iteratedDeriv_eq 2]
        exact norm_iteratedDeriv_two_testFunRaw_le j ha hz
      have hint3 : Integrable (fun z : ℂ ↦ ‖1 - star a * z‖ ^ (-3 : ℝ)) diskAreaMeasure := by
        have hcont : ContinuousOn (fun z : ℂ ↦ ‖1 - star a * z‖ ^ (-3 : ℝ)) (ball (0 : ℂ) 1) := by
          refine ContinuousOn.rpow_const
            (continuous_const.sub (continuous_const.mul continuous_id)).norm.continuousOn
            fun z hz ↦ Or.inl (norm_pos_iff.mpr (one_sub_star_mul_ne_zero ha hz)).ne'
        have h1a : 0 < 1 - ‖a‖ := sub_pos.mpr ha_lt
        refine integrable_diskArea_of_continuousOn_bdd hcont
          (C := (1 - ‖a‖) ^ (-3 : ℝ)) fun z hz ↦ ?_
        have hden_ge : 1 - ‖a‖ ≤ ‖1 - star a * z‖ := by
          have htri := norm_sub_norm_le (1 : ℂ) (star a * z)
          rw [norm_one, norm_mul, norm_star] at htri
          nlinarith [mem_ball_zero_iff.mp hz, norm_nonneg a, norm_nonneg z]
        rw [Real.norm_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _)]
        exact Real.rpow_le_rpow_of_nonpos h1a hden_ge (by norm_num)
      have hle1 : ∫ z, ‖(testFun j a).deriv2Bergman z‖ ∂diskAreaMeasure ≤
          (((j * (j + 1) : ℕ) : ℝ) * (2 : ℝ) ^ (j - 1) * (1 - ‖a‖ ^ 2)) *
            ∫ z, ‖1 - star a * z‖ ^ (-3 : ℝ) ∂diskAreaMeasure := by
        rw [← integral_const_mul]
        rw [← diskArea_eq_diskAreaMeasure]
        exact integral_mono_ae (testFun j a).deriv2Bergman.integrable_diskArea.norm
          (hint3.const_mul _) hpt
      have hle2 : ∫ z, ‖1 - star a * z‖ ^ (-3 : ℝ) ∂diskAreaMeasure ≤ 2 / (1 - ‖a‖ ^ 2) := by
        rw [← diskArea_eq_diskAreaMeasure]
        exact integral_norm_one_sub_star_mul_rpow_neg_three_le ha
      calc
        ∫ z, ‖(testFun j a).deriv2Bergman z‖ ∂diskAreaMeasure
            ≤ (((j * (j + 1) : ℕ) : ℝ) * (2 : ℝ) ^ (j - 1) * (1 - ‖a‖ ^ 2)) *
                (2 / (1 - ‖a‖ ^ 2)) :=
              hle1.trans (mul_le_mul_of_nonneg_left hle2 (by positivity))
        _ = ((j * (j + 1) : ℕ) : ℝ) * ((2 : ℝ) ^ (j - 1) * 2) := by
              field_simp [h1a_pos.ne']
        _ ≤ ((j * (j + 1) : ℕ) : ℝ) * (2 : ℝ) ^ j := by
              cases j with
              | zero => simp
              | succ m =>
                rw [Nat.succ_sub_one, ← pow_succ]
    dsimp only [testFunNormBound]
    linarith
  · rw [testFun_eq_zero_of_notMem j ha, norm_zero]
    exact (testFunNormBound_pos j).le

/-- Uniform $B_1$-norm boundedness $\sup_{a \in \mathbb{D}} \|f_{j,a}\|_{B_1} < \infty$
(`main.tex:171`). -/
theorem bddAbove_norm_testFun (j : ℕ) :
    BddAbove (range fun a : ball (0 : ℂ) 1 ↦ ‖testFun j (a : ℂ)‖) :=
  ⟨testFunNormBound j, by rintro _ ⟨a, rfl⟩; exact norm_testFun_le j (a : ℂ)⟩

/-- Uniform derivative bound on closed subdiscs $\overline{B}(0, r) \subset \mathbb{D}$ ($r < 1$)
for `testFun j a` as $|a| \to 1^-$:
$\|f_{j,a}^{(k)}(z)\| \le \|P_k(j)\| (1 - |a|^2)^j / (1 - r)^{j + k}$. -/
theorem norm_iteratedDeriv_testFun_le_of_mem_closedBall (j k : ℕ) {r : ℝ}
    (hr1 : r < 1) {a z : ℂ} (ha : a ∈ ball (0 : ℂ) 1)
    (hz : z ∈ closedBall (0 : ℂ) r) :
    ‖iteratedDeriv k (testFun j a) z‖ ≤
      ‖ascPochhammer j k‖ * (1 - ‖a‖ ^ 2) ^ j / (1 - r) ^ (j + k) := by
  have hz_ball : z ∈ ball (0 : ℂ) 1 :=
    closedBall_subset_ball hr1 hz
  rw [iteratedDeriv_testFun_of_mem j k ha hz_ball]
  have ha_lt : ‖a‖ < 1 := mem_ball_zero_iff.mp ha
  have hz_le : ‖z‖ ≤ r := mem_closedBall_zero_iff.mp hz
  have h1a_pos : 0 < 1 - ‖a‖ ^ 2 := by nlinarith [norm_nonneg a]
  have h1r_pos : 0 < 1 - r := sub_pos.mpr hr1
  have hden_ge : 1 - r ≤ ‖1 - star a * z‖ := by
    have htri := norm_sub_norm_le (1 : ℂ) (star a * z)
    rw [norm_one, norm_mul, norm_star] at htri
    nlinarith [norm_nonneg a, norm_nonneg z]
  rw [norm_mul, norm_mul, norm_mul, norm_pow, norm_star, norm_pow,
    Complex.norm_of_nonneg h1a_pos.le, norm_inv, norm_pow, ← div_eq_mul_inv]
  refine div_le_div₀ (by positivity) ?_ (pow_pos h1r_pos (j + k))
    (pow_le_pow_left₀ h1r_pos.le hden_ge (j + k))
  calc
    ‖ascPochhammer j k‖ * ‖a‖ ^ k * (1 - ‖a‖ ^ 2) ^ j
        ≤ ‖ascPochhammer j k‖ * 1 * (1 - ‖a‖ ^ 2) ^ j := by
          refine mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left (pow_le_one₀ (norm_nonneg a) ha_lt.le) (norm_nonneg _))
            (by positivity)
    _ = ‖ascPochhammer j k‖ * (1 - ‖a‖ ^ 2) ^ j := by ring

/-- **Lemma 2.2** (`\label{l11}`, `main.tex:167-173`):
1. For every $j \in \mathbb{N}$ and $a \in \mathbb{D}$, $f_{j,a} \in B_1$ and
   $\|f_{j,a}\|_{B_1} \le 1 + j + j(j+1) 2^j$;
2. For $j \ge 1$ and any compact $K \subseteq \mathbb{D}$,
   $\sup_{z \in K} |f_{j,a}(z)| \to 0$ as $|a| \to 1^-$. -/
theorem lemma_2_2 (j : ℕ) :
    (∀ a ∈ ball (0 : ℂ) 1, ‖testFun j a‖ ≤ testFunNormBound j) ∧
    (0 < j → ∀ {K : Set ℂ}, IsCompact K → K ⊆ ball (0 : ℂ) 1 →
      ∀ ε > 0, ∃ δ > 0, ∀ a ∈ ball (0 : ℂ) 1, 1 - δ < ‖a‖ →
        ∀ z ∈ K, ‖testFun j a z‖ < ε) := by
  refine ⟨fun a _ ↦ norm_testFun_le j a, fun hj K hK hK_sub ε hε ↦ ?_⟩
  rcases K.eq_empty_or_nonempty with rfl | hKne
  · exact ⟨1, zero_lt_one, fun _ _ _ _ hz ↦ False.elim hz⟩
  · obtain ⟨z₀, hz₀K, hz₀_max⟩ := hK.exists_isMaxOn hKne continuous_norm.continuousOn
    let r : ℝ := ‖z₀‖
    have hr1 : r < 1 := mem_ball_zero_iff.mp (hK_sub hz₀K)
    have hK_r : K ⊆ closedBall (0 : ℂ) r := fun z hz ↦
      mem_closedBall_zero_iff.mpr (isMaxOn_iff.mp hz₀_max z hz)
    have h1r_pos : 0 < (1 - r) ^ j := pow_pos (sub_pos.mpr hr1) j
    let η : ℝ := min 1 (ε * (1 - r) ^ j / 4)
    have hη_pos : 0 < η := lt_min zero_lt_one (by positivity)
    refine ⟨η, hη_pos, fun a ha ha_gt z hzK ↦ ?_⟩
    have ha_lt : ‖a‖ < 1 := mem_ball_zero_iff.mp ha
    have h1a_pos : 0 < 1 - ‖a‖ ^ 2 := by nlinarith [norm_nonneg a]
    have h1a_lt : 1 - ‖a‖ ^ 2 < 2 * η := by
      have h1 : 1 - ‖a‖ < η := by linarith
      have h2 : 1 + ‖a‖ < 2 := by linarith
      calc
        1 - ‖a‖ ^ 2 = (1 + ‖a‖) * (1 - ‖a‖) := by ring
        _ < 2 * η := mul_lt_mul'' h2 h1 (by positivity) (sub_pos.mpr ha_lt).le
    have hpow_lt : (1 - ‖a‖ ^ 2) ^ j ≤ 2 * η := by
      cases j with
      | zero => omega
      | succ m =>
        rw [pow_succ']
        have hm_le : (1 - ‖a‖ ^ 2) ^ m ≤ 1 :=
          pow_le_one₀ h1a_pos.le (by nlinarith [sq_nonneg ‖a‖])
        calc
          (1 - ‖a‖ ^ 2) * (1 - ‖a‖ ^ 2) ^ m ≤ (2 * η) * 1 :=
            mul_le_mul h1a_lt.le hm_le (by positivity) (by positivity)
          _ = 2 * η := mul_one _
    have hbd := norm_iteratedDeriv_testFun_le_of_mem_closedBall j 0 hr1 ha (hK_r hzK)
    simp only [iteratedDeriv_zero, ascPochhammer_zero, norm_one, one_mul, add_zero] at hbd
    have hη_eps : 2 * η / (1 - r) ^ j < ε := by
      rw [div_lt_iff₀ h1r_pos]
      have hle : η ≤ ε * (1 - r) ^ j / 4 := min_le_right 1 _
      linarith [mul_pos hε h1r_pos]
    exact (hbd.trans (div_le_div_of_nonneg_right hpow_lt h1r_pos.le)).trans_lt hη_eps

/-! ### Section 2.3: Pochhammer–Lagrange Interpolation, Lemmas 2.3 and 2.4 -/

private lemma exists_ascPochhammer_comb_prod (j₀ : ℕ) (T : Finset ℕ) :
    ∃ d : ℕ → ℂ, ∀ k : ℕ,
      ∑ r ∈ Finset.range (T.card + 1), d r * ascPochhammer (j₀ + r) k =
        ascPochhammer j₀ k * ∏ s ∈ T, ((k : ℂ) - (s : ℂ)) := by
  classical
  induction T using Finset.induction_on with
  | empty =>
    refine ⟨fun _ ↦ 1, fun k ↦ ?_⟩
    simp
  | @insert s₀ T hs₀ ih =>
    obtain ⟨d, hd⟩ := ih
    let N : ℕ := T.card + 1
    let d' : ℕ → ℂ := fun r ↦
      (if 0 < r ∧ r ≤ N then d (r - 1) * ((j₀ + (r - 1) : ℕ) : ℂ) else 0) -
        (if r < N then d r * ((s₀ : ℂ) + ((j₀ + r : ℕ) : ℂ)) else 0)
    refine ⟨d', fun k ↦ ?_⟩
    rw [Finset.card_insert_of_notMem hs₀, Finset.prod_insert hs₀,
      show ((k : ℂ) - (s₀ : ℂ)) * ∏ s ∈ T, ((k : ℂ) - (s : ℂ)) =
        (∏ s ∈ T, ((k : ℂ) - (s : ℂ))) * ((k : ℂ) - (s₀ : ℂ)) by ring,
      ← mul_assoc, ← hd k, Finset.sum_mul]
    have hterm : ∀ r : ℕ,
        d r * ascPochhammer (j₀ + r) k * ((k : ℂ) - (s₀ : ℂ)) =
          d r * ((j₀ + r : ℕ) : ℂ) * ascPochhammer (j₀ + (r + 1)) k -
            d r * ((s₀ : ℂ) + ((j₀ + r : ℕ) : ℂ)) * ascPochhammer (j₀ + r) k := fun r ↦ by
      rw [mul_assoc (d r), ascPochhammer_mul_sub (j₀ + r) k (s₀ : ℂ), Nat.add_assoc]
      ring
    simp_rw [hterm, Finset.sum_sub_distrib]
    change ∑ r ∈ Finset.range (N + 1), d' r * ascPochhammer (j₀ + r) k =
      (∑ r ∈ Finset.range N, d r * ((j₀ + r : ℕ) : ℂ) * ascPochhammer (j₀ + (r + 1)) k) -
        ∑ r ∈ Finset.range N, d r * ((s₀ : ℂ) + ((j₀ + r : ℕ) : ℂ)) * ascPochhammer (j₀ + r) k
    dsimp only [d']
    simp_rw [sub_mul]
    rw [Finset.sum_sub_distrib]
    congr 1
    · rw [Finset.sum_range_succ']
      simp only [lt_irrefl, false_and, ↓reduceIte, zero_mul, add_zero, Nat.succ_pos',
        true_and, Nat.add_sub_cancel]
      refine Finset.sum_congr rfl fun r hr ↦ ?_
      rw [Finset.mem_range] at hr
      rw [ite_eq_left (Nat.succ_le_of_lt hr)]
    · rw [Finset.sum_range_succ]
      simp only [lt_irrefl, ↓reduceIte, zero_mul, add_zero]
      refine Finset.sum_congr rfl fun r hr ↦ ?_
      rw [Finset.mem_range] at hr
      rw [ite_eq_left hr]

/-- General Pochhammer–Lagrange interpolation theorem: for any starting index $j_0 \ge 1$, any
finite index set $S \subset \mathbb{N}$, and any $i \in \mathbb{N}$, there exist complex
coefficients $c_0, \dots, c_{|S \setminus \{i\}|} \in \mathbb{C}$ (independent of $a$) such that
$\sum_{r=0}^{|S \setminus \{i\}|} c_r P_k(j_0 + r) = \delta_{i,k}$ for all $k \in S$. -/
theorem exists_ascPochhammer_kronecker {j₀ : ℕ} (hj₀ : 0 < j₀) (S : Finset ℕ) (i : ℕ) :
    ∃ c : ℕ → ℂ, ∀ k ∈ S,
      ∑ r ∈ Finset.range ((S.erase i).card + 1), c r * ascPochhammer (j₀ + r) k =
        if i = k then 1 else 0 := by
  classical
  obtain ⟨d, hd⟩ := exists_ascPochhammer_comb_prod j₀ (S.erase i)
  let Z : ℂ := ascPochhammer j₀ i * ∏ s ∈ S.erase i, ((i : ℂ) - (s : ℂ))
  have hZ : Z ≠ 0 := by
    refine mul_ne_zero (ascPochhammer_ne_zero hj₀ i) ?_
    rw [Finset.prod_ne_zero_iff]
    intro s hs
    have hsi : s ≠ i := (Finset.mem_erase.mp hs).1
    exact sub_ne_zero.mpr (Nat.cast_injective.ne hsi.symm)
  refine ⟨fun r ↦ Z⁻¹ * d r, fun k hkS ↦ ?_⟩
  simp_rw [mul_assoc]
  rw [← Finset.mul_sum, hd k]
  split_ifs with hik
  · subst hik
    exact inv_mul_cancel₀ hZ
  · have hk_mem : k ∈ S.erase i := Finset.mem_erase.mpr ⟨Ne.symm hik, hkS⟩
    have hprod0 : ∏ s ∈ S.erase i, ((k : ℂ) - (s : ℂ)) = 0 :=
      Finset.prod_eq_zero hk_mem (sub_self _)
    rw [hprod0, mul_zero, mul_zero]

/-- Canonical Pochhammer–Lagrange interpolation coefficients $c_r^{S, j_0, i} \in \mathbb{C}$
for starting index $j_0 \ge 1$, index set $S \subset \mathbb{N}$, and target $i \in \mathbb{N}$. -/
def interpCoeff {j₀ : ℕ} (hj₀ : 0 < j₀) (S : Finset ℕ) (i : ℕ) : ℕ → ℂ :=
  Classical.choose (exists_ascPochhammer_kronecker hj₀ S i)

theorem sum_interpCoeff_ascPochhammer {j₀ : ℕ} (hj₀ : 0 < j₀) (S : Finset ℕ) (i : ℕ)
    {k : ℕ} (hk : k ∈ S) :
    ∑ r ∈ Finset.range ((S.erase i).card + 1),
      interpCoeff hj₀ S i r * ascPochhammer (j₀ + r) k =
        if i = k then 1 else 0 :=
  Classical.choose_spec (exists_ascPochhammer_kronecker hj₀ S i) k hk

/-- Canonical interpolated test function
$g_{S, j_0, i, a} = \sum_{r=0}^{|S \setminus \{i\}|} c_r f_{j_0 + r, a} \in B_1$. -/
def interpTestFun {j₀ : ℕ} (hj₀ : 0 < j₀) (S : Finset ℕ) (i : ℕ) (a : ℂ) :
    MinimalMoebiusSpace :=
  ∑ r ∈ Finset.range ((S.erase i).card + 1),
    interpCoeff hj₀ S i r • testFun (j₀ + r) a

theorem interpTestFun_apply {j₀ : ℕ} (hj₀ : 0 < j₀) (S : Finset ℕ) (i : ℕ) (a z : ℂ) :
    interpTestFun hj₀ S i a z =
      ∑ r ∈ Finset.range ((S.erase i).card + 1),
        interpCoeff hj₀ S i r * testFun (j₀ + r) a z := by
  dsimp only [interpTestFun]
  induction (Finset.range ((S.erase i).card + 1)) using Finset.induction_on with
  | empty => simp
  | @insert r s hr ih =>
    rw [Finset.sum_insert hr, Finset.sum_insert hr, MinimalMoebiusSpace.add_apply,
      MinimalMoebiusSpace.smul_apply, ih]

theorem iteratedDeriv_interpTestFun {j₀ : ℕ} (hj₀ : 0 < j₀) (S : Finset ℕ) (i k : ℕ)
    (a : ℂ) {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1) :
    iteratedDeriv k (interpTestFun hj₀ S i a) z =
      ∑ r ∈ Finset.range ((S.erase i).card + 1),
        interpCoeff hj₀ S i r * iteratedDeriv k (testFun (j₀ + r) a) z := by
  have hfun : (interpTestFun hj₀ S i a : ℂ → ℂ) =
      fun w ↦ ∑ r ∈ Finset.range ((S.erase i).card + 1),
        interpCoeff hj₀ S i r * testFun (j₀ + r) a w := by
    funext w; exact interpTestFun_apply hj₀ S i a w
  rw [hfun]
  induction (Finset.range ((S.erase i).card + 1)) using Finset.induction_on with
  | empty =>
    simp
  | @insert r s hr ih =>
    simp_rw [Finset.sum_insert hr]
    have h0 : ContDiffAt ℂ k (testFun (j₀ + r) a : ℂ → ℂ) z :=
      ((testFun (j₀ + r) a).analyticOnNhd z hz).contDiffAt
    have h1 : ContDiffAt ℂ k (fun w ↦ interpCoeff hj₀ S i r * testFun (j₀ + r) a w) z :=
      contDiffAt_const.mul h0
    have h2 : ContDiffAt ℂ k
        (fun w ↦ ∑ x ∈ s, interpCoeff hj₀ S i x * testFun (j₀ + x) a w) z := by
      clear hr ih h0 h1
      induction s using Finset.induction_on with
      | empty =>
        simpa using (contDiffAt_const (c := (0 : ℂ)))
      | @insert x s' hx ihs =>
        simp_rw [Finset.sum_insert hx]
        exact (contDiffAt_const.mul (((testFun (j₀ + x) a).analyticOnNhd z hz).contDiffAt)).add ihs
    change iteratedDeriv k ((fun w ↦ interpCoeff hj₀ S i r * testFun (j₀ + r) a w) +
      (fun w ↦ ∑ x ∈ s, interpCoeff hj₀ S i x * testFun (j₀ + x) a w)) z = _
    rw [iteratedDeriv_add h1 h2, ih, iteratedDeriv_const_mul (interpCoeff hj₀ S i r) h0]

/-- Kronecker-delta evaluation property at $z = a$ for `interpTestFun`:
$(g_{S, j_0, i, a})^{(k)}(a) = \delta_{i,k} \frac{\overline{a}^k}{(1 - |a|^2)^k}$ for all
$k \in S$ and $a \in \mathbb{D}$. -/
theorem iteratedDeriv_interpTestFun_self {j₀ : ℕ} (hj₀ : 0 < j₀) (S : Finset ℕ) (i : ℕ)
    {k : ℕ} (hk : k ∈ S) {a : ℂ} (ha : a ∈ ball (0 : ℂ) 1) :
    iteratedDeriv k (interpTestFun hj₀ S i a) a =
      (if i = k then (1 : ℂ) else 0) * star a ^ k / ((1 - ‖a‖ ^ 2 : ℝ) : ℂ) ^ k := by
  rw [iteratedDeriv_interpTestFun hj₀ S i k a ha]
  simp_rw [iteratedDeriv_testFun_self _ k ha, ← mul_div_assoc, ← mul_assoc]
  rw [← Finset.sum_div, ← Finset.sum_mul, sum_interpCoeff_ascPochhammer hj₀ S i hk]

/-- Explicit uniform $B_1$-norm bound for `interpTestFun hj₀ S i a` (independent of $a$). -/
def interpTestFunNormBound {j₀ : ℕ} (hj₀ : 0 < j₀) (S : Finset ℕ) (i : ℕ) : ℝ :=
  1 + ∑ r ∈ Finset.range ((S.erase i).card + 1),
    ‖interpCoeff hj₀ S i r‖ * testFunNormBound (j₀ + r)

theorem interpTestFunNormBound_pos {j₀ : ℕ} (hj₀ : 0 < j₀) (S : Finset ℕ) (i : ℕ) :
    0 < interpTestFunNormBound hj₀ S i := by
  dsimp only [interpTestFunNormBound]
  have hsum : 0 ≤ ∑ r ∈ Finset.range ((S.erase i).card + 1),
      ‖interpCoeff hj₀ S i r‖ * testFunNormBound (j₀ + r) :=
    Finset.sum_nonneg fun r _ ↦ mul_nonneg (norm_nonneg _) (testFunNormBound_pos _).le
  linarith

theorem norm_interpTestFun_le {j₀ : ℕ} (hj₀ : 0 < j₀) (S : Finset ℕ) (i : ℕ) (a : ℂ) :
    ‖interpTestFun hj₀ S i a‖ ≤ interpTestFunNormBound hj₀ S i := by
  dsimp only [interpTestFun, interpTestFunNormBound]
  calc
    ‖∑ r ∈ Finset.range ((S.erase i).card + 1),
        interpCoeff hj₀ S i r • testFun (j₀ + r) a‖
        ≤ ∑ r ∈ Finset.range ((S.erase i).card + 1),
            ‖interpCoeff hj₀ S i r • testFun (j₀ + r) a‖ := norm_sum_le _ _
    _ ≤ ∑ r ∈ Finset.range ((S.erase i).card + 1),
          ‖interpCoeff hj₀ S i r‖ * testFunNormBound (j₀ + r) := by
          refine Finset.sum_le_sum fun r _ ↦ ?_
          rw [norm_smul]
          exact mul_le_mul_of_nonneg_left (norm_testFun_le (j₀ + r) a) (norm_nonneg _)
    _ ≤ 1 + ∑ r ∈ Finset.range ((S.erase i).card + 1),
          ‖interpCoeff hj₀ S i r‖ * testFunNormBound (j₀ + r) := by linarith

/-- Uniform derivative decay on closed subdiscs $\overline{B}(0, r) \subset \mathbb{D}$ for
`interpTestFun hj₀ S i a` as $|a| \to 1^-$. -/
theorem tendsto_iteratedDeriv_interpTestFun_zero_of_lt_one {j₀ : ℕ} (hj₀ : 0 < j₀)
    (S : Finset ℕ) (i k : ℕ) {r : ℝ} (hr1 : r < 1) :
    ∀ ε > 0, ∃ δ > 0, ∀ a ∈ ball (0 : ℂ) 1, 1 - δ < ‖a‖ →
      ∀ z ∈ closedBall (0 : ℂ) r,
        ‖iteratedDeriv k (interpTestFun hj₀ S i a) z‖ < ε := by
  intro ε hε
  let M : ℝ := 1 + ∑ n ∈ Finset.range ((S.erase i).card + 1),
    ‖interpCoeff hj₀ S i n‖ * (‖ascPochhammer (j₀ + n) k‖ / (1 - r) ^ (j₀ + n + k))
  have hM_pos : 0 < M := by
    dsimp only [M]
    have hsum : 0 ≤ ∑ n ∈ Finset.range ((S.erase i).card + 1),
        ‖interpCoeff hj₀ S i n‖ * (‖ascPochhammer (j₀ + n) k‖ / (1 - r) ^ (j₀ + n + k)) :=
      Finset.sum_nonneg fun n _ ↦
        mul_nonneg (norm_nonneg _) (div_nonneg (norm_nonneg _) (pow_nonneg (sub_pos.mpr hr1).le _))
    linarith
  let δ : ℝ := min 1 (ε / (2 * M))
  have hδ_pos : 0 < δ := lt_min zero_lt_one (div_pos hε (by positivity))
  refine ⟨δ, hδ_pos, fun a ha ha_gt z hz ↦ ?_⟩
  have hz_ball : z ∈ ball (0 : ℂ) 1 := closedBall_subset_ball hr1 hz
  have ha_lt : ‖a‖ < 1 := mem_ball_zero_iff.mp ha
  have h1a_pos : 0 < 1 - ‖a‖ ^ 2 := by nlinarith [norm_nonneg a]
  have h1a_le : 1 - ‖a‖ ^ 2 ≤ 1 := by nlinarith [sq_nonneg ‖a‖]
  have h1a_lt : 1 - ‖a‖ ^ 2 < 2 * δ := by
    have h1 : 1 - ‖a‖ < δ := by linarith
    have h2 : 1 + ‖a‖ < 2 := by linarith
    calc
      1 - ‖a‖ ^ 2 = (1 + ‖a‖) * (1 - ‖a‖) := by ring
      _ < 2 * δ := mul_lt_mul'' h2 h1 (by positivity) (sub_pos.mpr ha_lt).le
  rw [iteratedDeriv_interpTestFun hj₀ S i k a hz_ball]
  have hsum_le : ‖∑ n ∈ Finset.range ((S.erase i).card + 1),
      interpCoeff hj₀ S i n * iteratedDeriv k (testFun (j₀ + n) a) z‖ ≤
        (1 - ‖a‖ ^ 2) * ∑ n ∈ Finset.range ((S.erase i).card + 1),
          ‖interpCoeff hj₀ S i n‖ * (‖ascPochhammer (j₀ + n) k‖ / (1 - r) ^ (j₀ + n + k)) := by
    rw [Finset.mul_sum]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun n _ ↦ ?_)
    rw [norm_mul]
    have hbd := norm_iteratedDeriv_testFun_le_of_mem_closedBall (j₀ + n) k hr1 ha hz
    have hpow_le : (1 - ‖a‖ ^ 2) ^ (j₀ + n) ≤ 1 - ‖a‖ ^ 2 := by
      have hpos_jn : 0 < j₀ + n := by omega
      cases hjn : j₀ + n with
      | zero => omega
      | succ m =>
        rw [pow_succ']
        exact (mul_le_mul_of_nonneg_left (pow_le_one₀ h1a_pos.le h1a_le) h1a_pos.le).trans_eq
          (mul_one _)
    calc
      ‖interpCoeff hj₀ S i n‖ * ‖iteratedDeriv k (testFun (j₀ + n) a) z‖
          ≤ ‖interpCoeff hj₀ S i n‖ *
              (‖ascPochhammer (j₀ + n) k‖ * (1 - ‖a‖ ^ 2) ^ (j₀ + n) /
                (1 - r) ^ (j₀ + n + k)) :=
            mul_le_mul_of_nonneg_left hbd (norm_nonneg _)
      _ ≤ ‖interpCoeff hj₀ S i n‖ *
            (‖ascPochhammer (j₀ + n) k‖ * (1 - ‖a‖ ^ 2) / (1 - r) ^ (j₀ + n + k)) := by
            refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
            exact div_le_div_of_nonneg_right
              (mul_le_mul_of_nonneg_left hpow_le (norm_nonneg _))
              (pow_nonneg (sub_pos.mpr hr1).le _)
      _ = (1 - ‖a‖ ^ 2) *
            (‖interpCoeff hj₀ S i n‖ *
              (‖ascPochhammer (j₀ + n) k‖ / (1 - r) ^ (j₀ + n + k))) := by ring
  have hsum_lt_M : (∑ n ∈ Finset.range ((S.erase i).card + 1),
      ‖interpCoeff hj₀ S i n‖ * (‖ascPochhammer (j₀ + n) k‖ / (1 - r) ^ (j₀ + n + k))) < M := by
    dsimp only [M]
    linarith
  have h2δM : 2 * δ * M ≤ ε := by
    have hle : δ ≤ ε / (2 * M) := min_le_right 1 _
    calc
      2 * δ * M ≤ 2 * (ε / (2 * M)) * M :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hle zero_le_two) hM_pos.le
      _ = ε := by field_simp [hM_pos.ne']
  calc
    ‖∑ n ∈ Finset.range ((S.erase i).card + 1),
        interpCoeff hj₀ S i n * iteratedDeriv k (testFun (j₀ + n) a) z‖
        ≤ (1 - ‖a‖ ^ 2) * ∑ n ∈ Finset.range ((S.erase i).card + 1),
            ‖interpCoeff hj₀ S i n‖ * (‖ascPochhammer (j₀ + n) k‖ / (1 - r) ^ (j₀ + n + k)) :=
          hsum_le
    _ < (2 * δ) * M :=
        mul_lt_mul'' h1a_lt hsum_lt_M h1a_pos.le
          (Finset.sum_nonneg fun n _ ↦
            mul_nonneg (norm_nonneg _)
              (div_nonneg (norm_nonneg _) (pow_nonneg (sub_pos.mpr hr1).le _)))
    _ ≤ ε := h2δM

/-- **Source Discrepancy Counterexample for Lemma 2.3** (`\label{l12}`, `main.tex:175-184`):
For every integer $m > 2$ and every $a \in \mathbb{D}$ with $a \ne 0$, no 3-term linear combination
$g(z) = \sum_{j=1}^3 c_j f_{j,a}(z)$ can satisfy
$g^{(k)}(a) = \delta_{0,k} \frac{\overline{a}^k}{(1 - |a|^2)^k}$ across all six indices
$k \in \mathfrak{Q} = \{0, 1, 2, m, m+1, m+2\}$ simultaneously (since $k \in \{0, 1, 2\}$ uniquely
forces $(c_1, c_2, c_3) = (3, -3, 1)$, for which
$g^{(m)}(a) = m! \frac{(m-1)(m-2)}{2} \frac{\overline{a}^m}{(1-|a|^2)^m} \ne 0$). -/
theorem lemma_2_3_three_term_counterexample {m : ℕ} (hm : 2 < m) {a : ℂ}
    (ha : a ∈ ball (0 : ℂ) 1) (ha0 : a ≠ 0) :
    ¬ ∃ c₁ c₂ c₃ : ℂ, ∀ k ∈ indexSetQ m,
      iteratedDeriv k (c₁ • testFun 1 a + c₂ • testFun 2 a + c₃ • testFun 3 a) a =
        (if 0 = k then (1 : ℂ) else 0) * star a ^ k / ((1 - ‖a‖ ^ 2 : ℝ) : ℂ) ^ k := by
  rintro ⟨c₁, c₂, c₃, hc⟩
  let g₁₂ : MinimalMoebiusSpace := c₁ • testFun 1 a + c₂ • testFun 2 a
  let g : MinimalMoebiusSpace := g₁₂ + c₃ • testFun 3 a
  have hderiv : ∀ k : ℕ,
      iteratedDeriv k g a =
        (c₁ * ascPochhammer 1 k + c₂ * ascPochhammer 2 k + c₃ * ascPochhammer 3 k) *
          star a ^ k / ((1 - ‖a‖ ^ 2 : ℝ) : ℂ) ^ k := fun k ↦ by
    have h1 : ContDiffAt ℂ k (c₁ • testFun 1 a : MinimalMoebiusSpace) a :=
      ((c₁ • testFun 1 a : MinimalMoebiusSpace).analyticOnNhd a ha).contDiffAt
    have h2 : ContDiffAt ℂ k (c₂ • testFun 2 a : MinimalMoebiusSpace) a :=
      ((c₂ • testFun 2 a : MinimalMoebiusSpace).analyticOnNhd a ha).contDiffAt
    have h12 : ContDiffAt ℂ k g₁₂ a :=
      (g₁₂.analyticOnNhd a ha).contDiffAt
    have h3 : ContDiffAt ℂ k (c₃ • testFun 3 a : MinimalMoebiusSpace) a :=
      ((c₃ • testFun 3 a : MinimalMoebiusSpace).analyticOnNhd a ha).contDiffAt
    have hg_add : iteratedDeriv k g a =
        iteratedDeriv k g₁₂ a + iteratedDeriv k (c₃ • testFun 3 a : MinimalMoebiusSpace) a :=
      iteratedDeriv_add h12 h3
    have hg12_add : iteratedDeriv k g₁₂ a =
        iteratedDeriv k (c₁ • testFun 1 a : MinimalMoebiusSpace) a +
          iteratedDeriv k (c₂ • testFun 2 a : MinimalMoebiusSpace) a :=
      iteratedDeriv_add h1 h2
    have hs1 : iteratedDeriv k (c₁ • testFun 1 a : MinimalMoebiusSpace) a =
        c₁ * iteratedDeriv k (testFun 1 a) a :=
      iteratedDeriv_const_smul (((testFun 1 a).analyticOnNhd a ha).contDiffAt) c₁
    have hs2 : iteratedDeriv k (c₂ • testFun 2 a : MinimalMoebiusSpace) a =
        c₂ * iteratedDeriv k (testFun 2 a) a :=
      iteratedDeriv_const_smul (((testFun 2 a).analyticOnNhd a ha).contDiffAt) c₂
    have hs3 : iteratedDeriv k (c₃ • testFun 3 a : MinimalMoebiusSpace) a =
        c₃ * iteratedDeriv k (testFun 3 a) a :=
      iteratedDeriv_const_smul (((testFun 3 a).analyticOnNhd a ha).contDiffAt) c₃
    rw [hg_add, hg12_add, hs1, hs2, hs3,
      iteratedDeriv_testFun_self 1 k ha, iteratedDeriv_testFun_self 2 k ha,
      iteratedDeriv_testFun_self 3 k ha]
    ring
  have hfac_ne : ∀ k : ℕ, star a ^ k / ((1 - ‖a‖ ^ 2 : ℝ) : ℂ) ^ k ≠ 0 := fun k ↦ by
    refine div_ne_zero (pow_ne_zero k (star_ne_zero.mpr ha0)) (pow_ne_zero k ?_)
    rw [Complex.ofReal_ne_zero]
    have ha_lt : ‖a‖ < 1 := mem_ball_zero_iff.mp ha
    nlinarith [norm_nonneg a]
  have hk0 := hc 0 (by simp)
  rw [hderiv 0] at hk0
  simp only [ascPochhammer_zero, mul_one, ↓reduceIte, pow_zero, div_one] at hk0
  have hk1 := hc 1 (by simp)
  rw [hderiv 1, ite_eq_right (by decide : (0 : ℕ) ≠ 1), zero_mul, zero_div, mul_div_assoc] at hk1
  have hc1_eq : c₁ + c₂ * 2 + c₃ * 3 = 0 := by
    simpa [ascPochhammer_one] using (mul_eq_zero.mp hk1).resolve_right (hfac_ne 1)
  have hk2 := hc 2 (by simp)
  rw [hderiv 2, ite_eq_right (by decide : (0 : ℕ) ≠ 2), zero_mul, zero_div, mul_div_assoc] at hk2
  have hc2_eq : c₁ * (1 * 2) + c₂ * (2 * 3) + c₃ * (3 * 4) = 0 := by
    simpa [ascPochhammer_two] using (mul_eq_zero.mp hk2).resolve_right (hfac_ne 2)
  have hkm := hc m (by simp)
  rw [hderiv m, ite_eq_right (by omega : 0 ≠ m), zero_mul, zero_div, mul_div_assoc] at hkm
  have hcm_eq : c₁ * ascPochhammer 1 m + c₂ * ascPochhammer 2 m + c₃ * ascPochhammer 3 m = 0 :=
    (mul_eq_zero.mp hkm).resolve_right (hfac_ne m)
  have hc3_val : c₃ = 1 := by
    linear_combination hk0 - 2 * hc1_eq + (1 / 2 : ℂ) * hc2_eq
  have hc2_val : c₂ = -3 := by
    linear_combination hc1_eq - hk0 - 2 * hc3_val
  have hc1_val : c₁ = 3 := by
    linear_combination hk0 - hc2_val - hc3_val
  have hp2 : ascPochhammer 2 m = ((m : ℂ) + 1) * (m.factorial : ℂ) := by
    have h := mul_ascPochhammer_succ_left 1 m
    push_cast at h
    simpa using h
  have hp3 : (2 : ℂ) * ascPochhammer 3 m =
      ((m : ℂ) + 2) * (((m : ℂ) + 1) * (m.factorial : ℂ)) := by
    have h := mul_ascPochhammer_succ_left 2 m
    push_cast at h
    rw [hp2] at h
    exact h
  have hpoly : ((m : ℂ) - 1) * ((m : ℂ) - 2) * (m.factorial : ℂ) = 0 := by
    have h1 := ascPochhammer_one_left m
    rw [hc1_val, hc2_val, hc3_val, h1, hp2] at hcm_eq
    linear_combination 2 * hcm_eq - hp3
  have hm1_ne : (m : ℂ) - 1 ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast (by omega : m ≠ 1))
  have hm2_ne : (m : ℂ) - 2 ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast (by omega : m ≠ 2))
  have hmf_ne : (m.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero m)
  exact mul_ne_zero (mul_ne_zero hm1_ne hm2_ne) hmf_ne hpoly

/-- Non-vacuity witness for `lemma_2_3_three_term_counterexample` ($m = 3$, $a = 1/2$). -/
theorem lemma_2_3_three_term_counterexample_nonvacuous :
    ¬ ∃ c₁ c₂ c₃ : ℂ, ∀ k ∈ indexSetQ 3,
      iteratedDeriv k
        (c₁ • testFun 1 (1 / 2 : ℂ) + c₂ • testFun 2 (1 / 2 : ℂ) +
          c₃ • testFun 3 (1 / 2 : ℂ)) (1 / 2 : ℂ) =
        (if 0 = k then (1 : ℂ) else 0) * star (1 / 2 : ℂ) ^ k /
          ((1 - ‖(1 / 2 : ℂ)‖ ^ 2 : ℝ) : ℂ) ^ k := by
  refine lemma_2_3_three_term_counterexample (by decide) ?_ (by norm_num)
  rw [mem_ball_zero_iff]
  norm_num

/-- **Block-local 3-term Lemma 2.3 (First Block $\{0, 1, 2\}$)** (`main.tex:180-182`):
For each $i \in \{0, 1, 2\}$, the 3-term linear combination
$g_{i,a}(z) = \sum_{j=1}^3 c_j^i f_{j,a}(z)$ (with coefficients $c_j^i$ independent of $a$)
satisfies $g_{i,a}^{(k)}(a) = \delta_{i,k} \frac{\overline{a}^k}{(1 - |a|^2)^k}$ for all
$k \in \{0, 1, 2\}$ and $a \in \mathbb{D}$. -/
theorem lemma_2_3_block_first {i : ℕ} (hi : i ∈ ({0, 1, 2} : Finset ℕ)) :
    ∃ c : ℕ → ℂ, ∀ a ∈ ball (0 : ℂ) 1, ∀ k ∈ ({0, 1, 2} : Finset ℕ),
      iteratedDeriv k
        ((∑ r ∈ Finset.range 3, c r • testFun (1 + r) a : MinimalMoebiusSpace) : ℂ → ℂ) a =
        (if i = k then (1 : ℂ) else 0) * star a ^ k / ((1 - ‖a‖ ^ 2 : ℝ) : ℂ) ^ k := by
  have hcard : (({0, 1, 2} : Finset ℕ).erase i).card + 1 = 3 := by
    rw [Finset.card_erase_add_one hi]
    decide
  refine ⟨interpCoeff zero_lt_one {0, 1, 2} i, fun a ha k hk ↦ ?_⟩
  have h := iteratedDeriv_interpTestFun_self zero_lt_one {0, 1, 2} i hk ha
  dsimp only [interpTestFun] at h
  rwa [hcard] at h

/-- **Block-local 3-term Lemma 2.3 (Second Block $\{m, m+1, m+2\}$)** (`main.tex:180-182`):
For each $m \in \mathbb{N}$ and $i \in \{m, m+1, m+2\}$, the 3-term linear combination
$g_{i,a}(z) = \sum_{j=m+1}^{m+3} c_j^i f_{j,a}(z)$ (with coefficients $c_j^i$ independent of $a$)
satisfies $g_{i,a}^{(k)}(a) = \delta_{i,k} \frac{\overline{a}^k}{(1 - |a|^2)^k}$ for all
$k \in \{m, m+1, m+2\}$ and $a \in \mathbb{D}$. -/
theorem lemma_2_3_block_second (m : ℕ) {i : ℕ}
    (hi : i ∈ ({m, m + 1, m + 2} : Finset ℕ)) :
    ∃ c : ℕ → ℂ, ∀ a ∈ ball (0 : ℂ) 1, ∀ k ∈ ({m, m + 1, m + 2} : Finset ℕ),
      iteratedDeriv k
        ((∑ r ∈ Finset.range 3, c r • testFun (m + 1 + r) a : MinimalMoebiusSpace) : ℂ → ℂ) a =
        (if i = k then (1 : ℂ) else 0) * star a ^ k / ((1 - ‖a‖ ^ 2 : ℝ) : ℂ) ^ k := by
  have hcard : (({m, m + 1, m + 2} : Finset ℕ).erase i).card + 1 = 3 := by
    rw [Finset.card_erase_add_one hi]
    have hdisj1 : m ∉ ({m + 1, m + 2} : Finset ℕ) := by simp
    have hdisj2 : m + 1 ∉ ({m + 2} : Finset ℕ) := by simp
    rw [Finset.card_insert_of_notMem hdisj1, Finset.card_insert_of_notMem hdisj2,
      Finset.card_singleton]
  refine ⟨interpCoeff (Nat.succ_pos m) {m, m + 1, m + 2} i, fun a ha k hk ↦ ?_⟩
  have h := iteratedDeriv_interpTestFun_self (Nat.succ_pos m) {m, m + 1, m + 2} i hk ha
  dsimp only [interpTestFun] at h
  rwa [hcard] at h

/-- **Sharp 6-term Repair of Lemma 2.3** (`\label{l12}`, `main.tex:175-184, 389`):
For every integer $m > 2$ and $i \in \mathfrak{Q} = \{0, 1, 2, m, m+1, m+2\}$, the 6-term linear
combination $g_{i,a} = \sum_{j=1}^6 c_j^i f_{j,a} \in B_1$
(`interpTestFun zero_lt_one (indexSetQ m) i a`, with coefficients independent of $a$) satisfies
$g_{i,a}^{(k)}(a) = \delta_{i,k} \frac{\overline{a}^k}{(1 - |a|^2)^k}$ for all
$k \in \mathfrak{Q}$ and $a \in \mathbb{D}$, together with the uniform $B_1$-norm bound
$\sup_{a \in \mathbb{D}} \|g_{i,a}\|_{B_1} < \infty$. -/
theorem lemma_2_3 {m : ℕ} (hm : 2 < m) {i : ℕ} (hi : i ∈ indexSetQ m) :
    ∃ c : ℕ → ℂ,
      (∀ a ∈ ball (0 : ℂ) 1, ∀ k ∈ indexSetQ m,
        iteratedDeriv k
          ((∑ r ∈ Finset.range 6, c r • testFun (1 + r) a : MinimalMoebiusSpace) : ℂ → ℂ) a =
            (if i = k then (1 : ℂ) else 0) * star a ^ k / ((1 - ‖a‖ ^ 2 : ℝ) : ℂ) ^ k) ∧
      (∃ M > 0, ∀ a : ℂ,
        ‖∑ r ∈ Finset.range 6, c r • testFun (1 + r) a‖ ≤ M) := by
  have hcard : ((indexSetQ m).erase i).card + 1 = 6 := by
    rw [Finset.card_erase_add_one hi, indexSetQ_def]
    have hdisj : (0 : ℕ) ∉ ({1, 2, m, m + 1, m + 2} : Finset ℕ) ∧
        (1 : ℕ) ∉ ({2, m, m + 1, m + 2} : Finset ℕ) ∧
        (2 : ℕ) ∉ ({m, m + 1, m + 2} : Finset ℕ) ∧
        m ∉ ({m + 1, m + 2} : Finset ℕ) ∧
        m + 1 ∉ ({m + 2} : Finset ℕ) := by
      simp only [Finset.mem_insert, Finset.mem_singleton]
      omega
    rw [Finset.card_insert_of_notMem hdisj.1, Finset.card_insert_of_notMem hdisj.2.1,
      Finset.card_insert_of_notMem hdisj.2.2.1, Finset.card_insert_of_notMem hdisj.2.2.2.1,
      Finset.card_insert_of_notMem hdisj.2.2.2.2, Finset.card_singleton]
  refine ⟨interpCoeff zero_lt_one (indexSetQ m) i, ⟨fun a ha k hk ↦ ?_, ?_⟩⟩
  · have h := iteratedDeriv_interpTestFun_self zero_lt_one (indexSetQ m) i hk ha
    dsimp only [interpTestFun] at h
    rwa [hcard] at h
  · refine ⟨interpTestFunNormBound zero_lt_one (indexSetQ m) i,
      interpTestFunNormBound_pos zero_lt_one (indexSetQ m) i, fun a ↦ ?_⟩
    have h := norm_interpTestFun_le zero_lt_one (indexSetQ m) i a
    dsimp only [interpTestFun] at h
    rwa [hcard] at h

/-- **Lemma 2.4** (`\label{m123}`, `main.tex:185-189`):
For $m \in \{1, 2\}$ (and in fact any $m \in \mathbb{N}$) and any
$i \in \{0, 1, \dots, m + 2\} = \mathrm{Finset.range}(m + 3)$, the linear combination
$g_{i,a} = \sum_{j=1}^{m+3} c_j^i f_{j,a} \in B_1$
(`interpTestFun zero_lt_one (Finset.range (m + 3)) i a`, with coefficients independent of $a$)
satisfies $g_{i,a}^{(k)}(a) = \delta_{i,k} \frac{\overline{a}^k}{(1 - |a|^2)^k}$ for all
$k \in \{0, 1, \dots, m + 2\}$ and $a \in \mathbb{D}$, together with
$\sup_{a \in \mathbb{D}} \|g_{i,a}\|_{B_1} < \infty$. -/
theorem lemma_2_4 (m : ℕ) {i : ℕ} (hi : i ∈ Finset.range (m + 3)) :
    ∃ c : ℕ → ℂ,
      (∀ a ∈ ball (0 : ℂ) 1, ∀ k ∈ Finset.range (m + 3),
        iteratedDeriv k
          ((∑ r ∈ Finset.range (m + 3),
            c r • testFun (1 + r) a : MinimalMoebiusSpace) : ℂ → ℂ) a =
          (if i = k then (1 : ℂ) else 0) * star a ^ k / ((1 - ‖a‖ ^ 2 : ℝ) : ℂ) ^ k) ∧
      (∃ M > 0, ∀ a : ℂ,
        ‖∑ r ∈ Finset.range (m + 3), c r • testFun (1 + r) a‖ ≤ M) := by
  have hcard : ((Finset.range (m + 3)).erase i).card + 1 = m + 3 := by
    rw [Finset.card_erase_add_one hi, Finset.card_range]
  refine ⟨interpCoeff zero_lt_one (Finset.range (m + 3)) i, ⟨fun a ha k hk ↦ ?_, ?_⟩⟩
  · have h := iteratedDeriv_interpTestFun_self zero_lt_one (Finset.range (m + 3)) i hk ha
    dsimp only [interpTestFun] at h
    rwa [hcard] at h
  · refine ⟨interpTestFunNormBound zero_lt_one (Finset.range (m + 3)) i,
      interpTestFunNormBound_pos zero_lt_one (Finset.range (m + 3)) i, fun a ↦ ?_⟩
    have h := norm_interpTestFun_le zero_lt_one (Finset.range (m + 3)) i a
    dsimp only [interpTestFun] at h
    rwa [hcard] at h

end Papers.arxiv_2210_04336

end
