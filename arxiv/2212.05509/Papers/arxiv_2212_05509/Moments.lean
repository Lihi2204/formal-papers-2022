module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Maryna Ilienko, Anastasiia Polishchuk, "On
   the convergence of Baum-Katz series for sums of linear 2-nd order autoregressive sequences of
   random variables", arXiv:2212.05509, https://arxiv.org/abs/2212.05509, DOI:
   https://doi.org/10.24144/2616-7700. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.Probability.IdentDistrib
public import Mathlib.Probability.Independence.Basic

import PaperLib.Probability.Independence.HoffmannJorgensen
import PaperLib.Probability.Moments.Rosenthal
import Mathlib.Analysis.MeanInequalitiesPow
import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp
import Mathlib.MeasureTheory.Function.LpSeminorm.Defs
import TauCeti.Probability.Distributions.Rademacher.Basic

/-!
# Tail and Moment Inequalities for Weighted Sums of Independent Random Variables

This module formalizes the probabilistic tail and moment inequalities used in the proof of the
Baum--Katz convergence theorem for linear second-order autoregressive sums:

- **Iterated symmetric Hoffmann--Jørgensen tail inequality**: for mutually independent symmetric
  real-valued random variables $X_0, \dots, X_{n-1}$ and integer $j \ge 1$,
  $\mathbb{P}(|\sum_i X_i| > 3^j t) \le C_j \sum_i \mathbb{P}(|X_i| > t) +
  D_j \mathbb{P}(|\sum_i X_i| > t)^{2^j}$.
- **$c_r$-inequality weighted moment bound ($0 < r \le 1$)**:
  $\mathbb{E}|\sum_{k=1}^n w_k \theta_k|^r \le \mathbb{E}|\theta|^r L^r n$ whenever $|w_k| \le L$
  and $\theta_k \stackrel{d}{=} \theta$.
- **Power-mean inequality**: $(\sum_{i \in s} a_i^2)^{r/2} \le
  |s|^{\max(0,\, r/2 - 1)} \sum_{i \in s} a_i^r$ for $a_i \ge 0$ and $r > 0$.
- **Marcinkiewicz--Zygmund weighted moment bound ($r > 1$)**:
  $\mathbb{E}|\sum_{k=1}^n w_k \theta_k|^r \le b_r\, n^{\max(1,\, r/2)} \mathbb{E}|\theta|^r L^r$
  for centered i.i.d. $(\theta_k)$ with $|w_k| \le L$, proved via Rademacher symmetrization for
  $1 < r < 2$ and Rosenthal's inequality for $r \ge 2$.
- **Unified weighted moment bound ($r > 0$)**:
  $\mathbb{E}|\sum_{k=1}^n w_k \theta_k|^r \le C(r) \mathbb{E}|\theta|^r n^{\max(1,\, r/2)}$.

## Main declarations

- `Papers.arxiv_2212_05509.iterated_hoffmann_jorgensen_symm`
- `Papers.arxiv_2212_05509.integral_rpow_weighted_sum_le_of_le_one`
- `Papers.arxiv_2212_05509.power_mean_sq_sum_rpow_le`
- `Papers.arxiv_2212_05509.integral_rpow_weighted_sum_le_of_gt_one`
- `Papers.arxiv_2212_05509.integral_rpow_weighted_sum_le`

## Source correspondence

- `IlienkoPolishchuk2022.tex` (`arXiv:2212.05509`, Section
  `Proof`, lines 258–309):
  - Iterated Hoffmann--Jørgensen inequality (`\eqref{HJ1}`, lines 260–263):
    `iterated_hoffmann_jorgensen_symm`.
  - Case 1 ($0 < r \le 1$) $c_r$-moment bound (lines 280–286):
    `integral_rpow_weighted_sum_le_of_le_one`.
  - Power-mean bound $(a_1^2 + \dots + a_n^2)^{r/2} \le n^{0 \vee (r/2 - 1)} \sum_{i=1}^n a_i^r$
    (line 290): `power_mean_sq_sum_rpow_le`.
  - Case 2 ($r > 1$) Marcinkiewicz--Zygmund weighted moment bound (lines 288–301):
    `integral_rpow_weighted_sum_le_of_gt_one`.
  - Combined moment bound $\mathbb{E}|S_n|^r \le C(r)\mathbb{E}|\theta|^r n^{1 \vee (r/2)}$
    (lines 305–308): `integral_rpow_weighted_sum_le`.
-/

public section

namespace Papers.arxiv_2212_05509

open MeasureTheory ProbabilityTheory Real Set Filter TauCeti.Probability
open scoped ENNReal NNReal BigOperators Topology

/-! ### Iterated symmetric Hoffmann--Jørgensen inequality -/

private lemma iterated_hoffmann_jorgensen_symm_max {j : ℕ} (hj : 1 ≤ j) :
    ∃ C D : ℝ, 0 < C ∧ 0 < D ∧ ∀ {n : ℕ} {Ω : Type*} [MeasurableSpace Ω]
      {P : Measure Ω} [IsProbabilityMeasure P] {X : Fin n → Ω → ℝ},
      (∀ i, Measurable (X i)) → iIndepFun X P →
      (∀ i, P.map (X i) = P.map (-X i)) → ∀ t : ℝ, 0 < t →
        P.real {ω | t * (3 : ℝ) ^ j < |∑ i : Fin n, X i ω|} ≤
          C * P.real {ω | t < maxSingleNorm X ω} +
            D * (P.real {ω | t < |∑ i : Fin n, X i ω|}) ^ (2 ^ j) := by
  induction j, hj using Nat.le_induction with
  | base =>
    refine ⟨1, 8, zero_lt_one, by norm_num, fun hX hind hsymm t _ ↦ ?_⟩
    rw [show t * (3 : ℝ) ^ 1 = 2 * t + t by ring, show (2 : ℕ) ^ 1 = 2 by norm_num, one_mul]
    have h1 := measureReal_norm_sum_gt_two_mul_add_le_of_symm
      (fun i ↦ (hX i).aemeasurable) hind hsymm t t
    simpa only [Real.norm_eq_abs] using h1
  | succ k hk ih =>
    obtain ⟨C, D, hC, hD, hIH⟩ := ih
    refine ⟨1 + 16 * C ^ 2, 16 * D ^ 2, by positivity, by positivity,
      fun {n} {Ω} _ {P} _ {X} hX hind hsymm t ht ↦ ?_⟩
    set M₀ : ℝ := P.real {ω | t < maxSingleNorm X ω}
    set p0 : ℝ := P.real {ω | t < |∑ i : Fin n, X i ω|}
    set pk : ℝ := P.real {ω | t * (3 : ℝ) ^ k < |∑ i : Fin n, X i ω|}
    have hM₀_nn : 0 ≤ M₀ := measureReal_nonneg
    have hM₀_le : M₀ ≤ 1 := (measureReal_mono (Set.subset_univ _)).trans_eq probReal_univ
    have hpk_nn : 0 ≤ pk := measureReal_nonneg
    have hpk_le : pk ≤ C * M₀ + D * p0 ^ (2 ^ k) := hIH hX hind hsymm t ht
    have h3_ge1 : (1 : ℝ) ≤ (3 : ℝ) ^ k := one_le_pow₀ (by norm_num)
    have hmono : P.real {ω | t * (3 : ℝ) ^ (k + 1) < |∑ i : Fin n, X i ω|} ≤
        P.real {ω | 2 * (t * (3 : ℝ) ^ k) + t < |∑ i : Fin n, X i ω|} :=
      measureReal_mono fun ω hω ↦ by
        simp only [mem_ofPred_eq] at hω ⊢
        have h3k : t * (3 : ℝ) ^ (k + 1) = 2 * (t * (3 : ℝ) ^ k) + t * (3 : ℝ) ^ k := by
          rw [pow_succ]; ring
        nlinarith
    have hstep := measureReal_norm_sum_gt_two_mul_add_le_of_symm
      (fun i ↦ (hX i).aemeasurable) hind hsymm (t * (3 : ℝ) ^ k) t
    simp only [Real.norm_eq_abs] at hstep
    have h1 : P.real {ω | t * (3 : ℝ) ^ (k + 1) < |∑ i : Fin n, X i ω|} ≤ M₀ + 8 * pk ^ 2 :=
      hmono.trans hstep
    have hsq1 : pk ^ 2 ≤ (C * M₀ + D * p0 ^ (2 ^ k)) ^ 2 := by gcongr
    have hsq2 : (C * M₀ + D * p0 ^ (2 ^ k)) ^ 2 ≤
        2 * C ^ 2 * M₀ ^ 2 + 2 * D ^ 2 * (p0 ^ (2 ^ k)) ^ 2 := by
      nlinarith [sq_nonneg (C * M₀ - D * p0 ^ (2 ^ k))]
    have hM₀_sq : M₀ ^ 2 ≤ M₀ := by nlinarith
    have hpow : (p0 ^ (2 ^ k)) ^ 2 = p0 ^ (2 ^ (k + 1)) := by rw [← pow_mul, ← pow_succ]
    have hC2_nn : 0 ≤ C ^ 2 := sq_nonneg C
    calc P.real {ω | t * (3 : ℝ) ^ (k + 1) < |∑ i : Fin n, X i ω|}
        ≤ M₀ + 8 * pk ^ 2 := h1
      _ ≤ M₀ + 8 * (2 * C ^ 2 * M₀ + 2 * D ^ 2 * p0 ^ (2 ^ (k + 1))) := by nlinarith
      _ = (1 + 16 * C ^ 2) * M₀ + (16 * D ^ 2) * p0 ^ (2 ^ (k + 1)) := by ring

/-- **Iterated symmetric Hoffmann--Jørgensen tail inequality**: for every integer $j \ge 1$, there
exist positive constants $C, D > 0$ depending only on $j$ (independent of $n$, the probability
space $(\Omega, P)$, and the variables) such that for all mutually independent symmetric
real-valued random variables $X_0, \dots, X_{n-1}$ on $(\Omega, P)$ and all $t > 0$,
$P_{\mathbb{R}}(\{|\sum_{i < n} X_i| > 3^j t\}) \le C \sum_{i < n} P_{\mathbb{R}}(\{|X_i| > t\}) +
D P_{\mathbb{R}}(\{|\sum_{i < n} X_i| > t\})^{2^j}$. -/
theorem iterated_hoffmann_jorgensen_symm {j : ℕ} (hj : 1 ≤ j) :
    ∃ C D : ℝ, 0 < C ∧ 0 < D ∧ ∀ {n : ℕ} {Ω : Type*} [MeasurableSpace Ω]
      {P : Measure Ω} [IsProbabilityMeasure P] {X : Fin n → Ω → ℝ},
      (∀ i, Measurable (X i)) → iIndepFun X P →
      (∀ i, P.map (X i) = P.map (-X i)) → ∀ t : ℝ, 0 < t →
        P.real {ω | t * (3 : ℝ) ^ j < |∑ i : Fin n, X i ω|} ≤
          C * (∑ i : Fin n, P.real {ω | t < |X i ω|}) +
            D * (P.real {ω | t < |∑ i : Fin n, X i ω|}) ^ (2 ^ j) := by
  obtain ⟨C, D, hC, hD, hbound⟩ := iterated_hoffmann_jorgensen_symm_max hj
  refine ⟨C, D, hC, hD, fun {n} {Ω} _ {P} _ {X} hX hind hsymm t ht ↦ ?_⟩
  have hmax : P.real {ω | t < maxSingleNorm X ω} ≤ ∑ i : Fin n, P.real {ω | t < |X i ω|} := by
    have hsub : {ω | t < maxSingleNorm X ω} = ⋃ i : Fin n, {ω | t < |X i ω|} := by
      ext ω; simp [lt_maxSingleNorm_iff ht.le]
    rw [hsub]
    exact (measureReal_iUnion_fintype_le fun i ↦ {ω | t < |X i ω|}).trans_eq (by simp)
  exact (hbound hX hind hsymm t ht).trans (by gcongr)

/-! ### Moment bounds for weighted sums (`0 < r ≤ 1` and `1 < r`) -/

private lemma finset_sum_rpow_le_sum_rpow {ι : Type*} (s : Finset ι) {f : ι → ℝ}
    (hf : ∀ i ∈ s, 0 ≤ f i) {r : ℝ} (hr0 : 0 < r) (hr1 : r ≤ 1) :
    (∑ i ∈ s, f i) ^ r ≤ ∑ i ∈ s, f i ^ r := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [Real.zero_rpow hr0.ne']
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    exact (Real.rpow_add_le_add_rpow (hf a (Finset.mem_insert_self a s))
      (Finset.sum_nonneg fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)) hr0.le hr1).trans
      (add_le_add le_rfl (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)))

private lemma identDistrib_abs_rpow {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X θ : Ω → ℝ} (hident : IdentDistrib X θ P P) (r : ℝ) :
    IdentDistrib (fun ω ↦ |X ω| ^ r) (fun ω ↦ |θ ω| ^ r) P P :=
  hident.comp (continuous_abs.measurable.pow_const r)

/-- **Weighted $c_r$-moment bound ($0 < r \le 1$)**: for identically distributed variables
$(\theta_k)$ with $\mathbb{E}|\theta|^r < \infty$ and deterministic weights $|w_k| \le L$
($L \ge 0$), $|\sum_{k=1}^n w_k \theta_k|^r$ is integrable and
$\mathbb{E}|\sum_{k=1}^n w_k \theta_k|^r \le \mathbb{E}|\theta|^r L^r n$. -/
theorem integral_rpow_weighted_sum_le_of_le_one (n : ℕ) {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {θ : Ω → ℝ} {θSeq : ℕ → Ω → ℝ}
    (hθ : Measurable θ) (hθSeq : ∀ k, Measurable (θSeq k))
    (hident : ∀ k, IdentDistrib (θSeq k) θ P P) {r L : ℝ} (hr0 : 0 < r) (hr1 : r ≤ 1)
    (hL : 0 ≤ L) (h_mom : Integrable (fun ω ↦ |θ ω| ^ r) P) {w : ℕ → ℝ}
    (hw : ∀ k ∈ Finset.Icc 1 n, |w k| ≤ L) :
    Integrable (fun ω ↦ |∑ k ∈ Finset.Icc 1 n, w k * θSeq k ω| ^ r) P ∧
      ∫ ω, |∑ k ∈ Finset.Icc 1 n, w k * θSeq k ω| ^ r ∂P ≤
        (∫ ω, |θ ω| ^ r ∂P) * L ^ r * (n : ℝ) := by
  let s : Finset ℕ := Finset.Icc 1 n
  have hterm_int : ∀ k, Integrable (fun ω ↦ L ^ r * |θSeq k ω| ^ r) P := fun k ↦
    ((identDistrib_abs_rpow (hident k) r).integrable_iff.mpr
      ⟨(hθ.norm.pow_const r).aestronglyMeasurable, h_mom.2⟩).const_mul (L ^ r)
  have hsum_int : Integrable (fun ω ↦ ∑ k ∈ s, L ^ r * |θSeq k ω| ^ r) P :=
    integrable_finsetSum s fun k _ ↦ hterm_int k
  have hpt : ∀ ω, |∑ k ∈ s, w k * θSeq k ω| ^ r ≤ ∑ k ∈ s, L ^ r * |θSeq k ω| ^ r := fun ω ↦
    ((Real.rpow_le_rpow (abs_nonneg _) (Finset.abs_sum_le_sum_abs _ _) hr0.le).trans
      (finset_sum_rpow_le_sum_rpow s (fun _ _ ↦ abs_nonneg _) hr0 hr1)).trans
      (Finset.sum_le_sum fun k hk ↦ by
        rw [← Real.mul_rpow hL (abs_nonneg _), abs_mul]
        exact Real.rpow_le_rpow (mul_nonneg (abs_nonneg _) (abs_nonneg _))
          (mul_le_mul_of_nonneg_right (hw k hk) (abs_nonneg _)) hr0.le)
  have hlhs_int : Integrable (fun ω ↦ |∑ k ∈ s, w k * θSeq k ω| ^ r) P :=
    hsum_int.mono' ((Finset.measurable_sum s fun k _ ↦
      measurable_const.mul (hθSeq k)).norm.pow_const r).aestronglyMeasurable
      (Eventually.of_forall fun ω ↦ by
        rw [Real.norm_of_nonneg (Real.rpow_nonneg (abs_nonneg _) r)]; exact hpt ω)
  refine ⟨hlhs_int, ?_⟩
  calc ∫ ω, |∑ k ∈ s, w k * θSeq k ω| ^ r ∂P
      ≤ ∫ ω, ∑ k ∈ s, L ^ r * |θSeq k ω| ^ r ∂P := integral_mono hlhs_int hsum_int hpt
    _ = ∑ _k ∈ s, L ^ r * ∫ ω, |θ ω| ^ r ∂P := by
        rw [integral_finsetSum s fun k _ ↦ hterm_int k]
        exact Finset.sum_congr rfl fun k _ ↦ by
          rw [integral_const_mul, (identDistrib_abs_rpow (hident k) r).integral_eq]
    _ = (∫ ω, |θ ω| ^ r ∂P) * L ^ r * (n : ℝ) := by
        have hcard : (s.card : ℝ) = (n : ℝ) := by simp [s]
        rw [Finset.sum_const, nsmul_eq_mul, hcard]; ring

/-- **Power-mean inequality comparing $\ell^2$ and $\ell^r$ sums**: for any finite index set $s$,
nonnegative reals $(a_i)_{i \in s}$, and $r > 0$,
$(\sum_{i \in s} a_i^2)^{r/2} \le |s|^{\max(0,\, r/2 - 1)} \sum_{i \in s} a_i^r$. -/
theorem power_mean_sq_sum_rpow_le {ι : Type*} (s : Finset ι) {a : ι → ℝ}
    (ha : ∀ i ∈ s, 0 ≤ a i) {r : ℝ} (hr : 0 < r) :
    (∑ i ∈ s, (a i) ^ 2) ^ (r / 2) ≤
      ((s.card : ℝ) ^ max 0 (r / 2 - 1)) * ∑ i ∈ s, (a i) ^ r := by
  have hsq_rpow : ∀ i ∈ s, ((a i) ^ 2) ^ (r / 2) = (a i) ^ r := fun i hi ↦ by
    rw [← Real.rpow_natCast (a i) 2, ← Real.rpow_mul (ha i hi)]; congr 1; ring
  by_cases hr2 : r ≤ 2
  · rw [max_eq_left (by linarith : r / 2 - 1 ≤ 0), Real.rpow_zero, one_mul]
    exact (finset_sum_rpow_le_sum_rpow s (fun _ _ ↦ sq_nonneg _) (by positivity)
      (by linarith)).trans_eq (Finset.sum_congr rfl hsq_rpow)
  · push Not at hr2
    rw [max_eq_right (by linarith : 0 ≤ r / 2 - 1)]
    exact (Real.rpow_sum_le_const_mul_sum_rpow_of_nonneg s (by linarith)
      fun _ _ ↦ sq_nonneg _).trans_eq (by rw [Finset.sum_congr rfl hsq_rpow])

/-! ### `L^r` helpers, Rademacher symmetrization, and Marcinkiewicz--Zygmund bound (`1 < r`) -/

private lemma rpow_abs_add_le {x y r : ℝ} (hr : 1 ≤ r) :
    |x + y| ^ r ≤ 2 ^ r * (|x| ^ r + |y| ^ r) := by
  have h1 : |x + y| ≤ 2 * max |x| |y| := by
    linarith [abs_add_le x y, le_max_left |x| |y|, le_max_right |x| |y|]
  have h2 : (max |x| |y|) ^ r ≤ |x| ^ r + |y| ^ r := by
    rcases le_total |x| |y| with h | h
    · rw [max_eq_right h]; linarith [Real.rpow_nonneg (abs_nonneg x) r]
    · rw [max_eq_left h]; linarith [Real.rpow_nonneg (abs_nonneg y) r]
  calc |x + y| ^ r ≤ (2 * max |x| |y|) ^ r := Real.rpow_le_rpow (abs_nonneg _) h1 (by linarith)
    _ = 2 ^ r * (max |x| |y|) ^ r := Real.mul_rpow (by norm_num) (le_max_of_le_left (abs_nonneg x))
    _ ≤ 2 ^ r * (|x| ^ r + |y| ^ r) := by gcongr

private lemma memLp_of_integrable_abs_rpow {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {f : Ω → ℝ} (hf : Measurable f) {r : ℝ} (hr0 : 0 < r)
    (hint : Integrable (fun ω ↦ |f ω| ^ r) P) : MemLp f (ENNReal.ofReal r) P := by
  rw [memLp_iff,
    eLpNorm_lt_top_iff_lintegral_rpow_eNorm_lt_top (by simp [hr0]) ENNReal.ofReal_ne_top,
    ENNReal.toReal_ofReal hr0.le, lintegral_congr fun ω ↦ by
      rw [Real.eNorm_eq_ofReal_abs, ENNReal.ofReal_rpow_of_nonneg (abs_nonneg _) hr0.le],
    ← ofReal_integral_eq_lintegral_ofReal hint
      (Eventually.of_forall fun _ ↦ Real.rpow_nonneg (abs_nonneg _) r)]
  · exact ENNReal.ofReal_lt_top
  · exact hf.aestronglyMeasurable

private lemma integrable_abs_rpow_and_eLpNorm_rpow {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {f : Ω → ℝ} (hf : Measurable f) {r : ℝ} (hr0 : 0 < r)
    (hLp : MemLp f (ENNReal.ofReal r) P) :
    Integrable (fun ω ↦ |f ω| ^ r) P ∧
      (eLpNorm f (ENNReal.ofReal r) P) ^ r = ENNReal.ofReal (∫ ω, |f ω| ^ r ∂P) := by
  have hint : Integrable (fun ω ↦ |f ω| ^ r) P := by
    simpa only [Real.norm_eq_abs, ENNReal.toReal_ofReal hr0.le] using
      hLp.integrable_norm_rpow (by simp [hr0]) ENNReal.ofReal_ne_top
  refine ⟨hint, ?_⟩
  rw [eLpNorm_eq_eLpNorm' (by simp [hr0]) ENNReal.ofReal_ne_top hf.aestronglyMeasurable,
    eLpNorm'_eq_lintegral_eNorm, ENNReal.toReal_ofReal hr0.le, ← ENNReal.rpow_mul,
    one_div_mul_cancel hr0.ne', ENNReal.rpow_one, ofReal_integral_eq_lintegral_ofReal hint
      (Eventually.of_forall fun _ ↦ Real.rpow_nonneg (abs_nonneg _) r)]
  exact lintegral_congr fun ω ↦ by
    rw [Real.eNorm_eq_ofReal_abs, ENNReal.ofReal_rpow_of_nonneg (abs_nonneg _) hr0.le]

private lemma integral_rpow_weighted_sum_le_of_two_le {r : ℝ} (hr : 2 ≤ r) (n : ℕ)
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {θ : Ω → ℝ} {θSeq : ℕ → Ω → ℝ} (hθ : Measurable θ) (hθSeq : ∀ k, Measurable (θSeq k))
    (hind : iIndepFun θSeq P) (hident : ∀ k, IdentDistrib (θSeq k) θ P P)
    (h_mom : Integrable (fun ω ↦ |θ ω| ^ r) P) (h_mean : ∫ ω, θ ω ∂P = 0)
    {L : ℝ} (hL : 0 ≤ L) {w : ℕ → ℝ} (hw : ∀ k ∈ Finset.Icc 1 n, |w k| ≤ L) :
    Integrable (fun ω ↦ |∑ k ∈ Finset.Icc 1 n, w k * θSeq k ω| ^ r) P ∧
      ∫ ω, |∑ k ∈ Finset.Icc 1 n, w k * θSeq k ω| ^ r ∂P ≤
        (rosenthalExplicitConst * rosenthalOrderScale r) ^ r *
          ((n : ℝ) ^ max 1 (r / 2)) * (∫ ω, |θ ω| ^ r ∂P) * L ^ r := by
  have hr0 : 0 < r := by linarith
  have h2le : (2 : ℝ≥0∞) ≤ ENNReal.ofReal r := by simpa using ENNReal.ofReal_le_ofReal hr
  let s : Finset ℕ := Finset.Icc 1 n
  let X : ℕ → Ω → ℝ := fun k ω ↦ w k * θSeq k ω
  have hX_meas : ∀ k, Measurable (X k) := fun k ↦ measurable_const.mul (hθSeq k)
  have hX_Lp : ∀ k, MemLp (X k) (ENNReal.ofReal r) P := fun k ↦
    (memLp_of_integrable_abs_rpow (hθSeq k) hr0
      ((identDistrib_abs_rpow (hident k) r).integrable_iff.mpr
        ⟨(hθ.norm.pow_const r).aestronglyMeasurable, h_mom.2⟩)).const_mul (w k)
  have hX_indep : iIndepFun X P :=
    hind.comp (fun k x ↦ w k * x) fun _ ↦ measurable_const.mul measurable_id
  have hX_mean : ∀ k, ∫ ω, X k ω ∂P = 0 := fun k ↦ by
    dsimp only [X]; rw [integral_const_mul, (hident k).integral_eq, h_mean, mul_zero]
  obtain ⟨hS_int, hS_norm_rpow⟩ := integrable_abs_rpow_and_eLpNorm_rpow
    (Finset.measurable_sum s fun k _ ↦ hX_meas k) hr0 (memLp_finsetSum s fun k _ ↦ hX_Lp k)
  refine ⟨hS_int, ?_⟩
  have hros_r := ENNReal.rpow_le_rpow
    (eLpNorm_sum_le_explicit_rosenthal (s := s) hr hX_indep (fun k _ ↦ hX_mean k)
      (fun k _ ↦ hX_Lp k)) hr0.le
  have hc_nn : 0 ≤ rosenthalExplicitConst * rosenthalOrderScale r :=
    mul_nonneg rosenthalExplicitConst_pos.le (rosenthalOrderScale_pos hr).le
  rw [ENNReal.mul_rpow_of_nonneg _ _ hr0.le, ENNReal.ofReal_rpow_of_nonneg hc_nn hr0.le,
    hS_norm_rpow, (ENNReal.monotone_rpow_of_nonneg hr0.le).map_max, ← ENNReal.rpow_mul,
    one_div_mul_cancel hr0.ne', ENNReal.rpow_one] at hros_r
  have hterm_rpow : ∀ k, (eLpNorm (X k) (ENNReal.ofReal r) P) ^ r =
      ENNReal.ofReal (|w k| ^ r * ∫ ω, |θ ω| ^ r ∂P) := fun k ↦ by
    rw [(integrable_abs_rpow_and_eLpNorm_rpow (hX_meas k) hr0 (hX_Lp k)).2]
    congr 1; have hpt : (fun ω ↦ |X k ω| ^ r) = fun ω ↦ |w k| ^ r * |θSeq k ω| ^ r := by
      ext ω; dsimp only [X]; rw [abs_mul, Real.mul_rpow (abs_nonneg _) (abs_nonneg _)]
    rw [hpt, integral_const_mul, (identDistrib_abs_rpow (hident k) r).integral_eq]
  have hmom_nn : 0 ≤ ∫ ω, |θ ω| ^ r ∂P := integral_nonneg fun _ ↦ Real.rpow_nonneg (abs_nonneg _) r
  have hcard : (s.card : ℝ) = (n : ℝ) := by simp [s]
  have hsum_bound : ∑ k ∈ s, |w k| ^ r * ∫ ω, |θ ω| ^ r ∂P ≤
      (n : ℝ) * L ^ r * ∫ ω, |θ ω| ^ r ∂P :=
    (Finset.sum_le_sum fun k hk ↦ mul_le_mul_of_nonneg_right
      (Real.rpow_le_rpow (abs_nonneg _) (hw k hk) hr0.le) hmom_nn).trans_eq
      (by rw [Finset.sum_const, nsmul_eq_mul, hcard]; ring)
  have hmax1 : max (1 : ℝ) (r / 2) = r / 2 := max_eq_right (by linarith)
  have hbranch2 : ∑ k ∈ s, (eLpNorm (X k) (ENNReal.ofReal r) P) ^ r ≤
      ENNReal.ofReal ((n : ℝ) ^ max 1 (r / 2) * (∫ ω, |θ ω| ^ r ∂P) * L ^ r) := by
    simp_rw [hterm_rpow]
    rw [← ENNReal.ofReal_sum_of_nonneg fun _ _ ↦ mul_nonneg (Real.rpow_nonneg (abs_nonneg _) r)
      hmom_nn]
    refine ENNReal.ofReal_le_ofReal (hsum_bound.trans ?_); rw [hmax1]
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · simp [Real.zero_rpow (by positivity : r / 2 ≠ 0)]
    · have hn_le : (n : ℝ) ≤ (n : ℝ) ^ (r / 2) := by
        simpa using Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hn)
          (by linarith : (1 : ℝ) ≤ r / 2)
      nlinarith [mul_nonneg hmom_nn (Real.rpow_nonneg hL r)]
  have hbranch1 : (eLpNorm (fun ω ↦ ∑ k ∈ s, X k ω) 2 P) ^ r ≤
      ENNReal.ofReal ((n : ℝ) ^ max 1 (r / 2) * (∫ ω, |θ ω| ^ r ∂P) * L ^ r) := by
    have hL2 : ∀ k ∈ s, MemLp (X k) 2 P := fun k _ ↦ (hX_Lp k).mono_exponent h2le
    rw [hX_indep.eLpNorm_sum_two_eq (fun k _ ↦ hX_mean k) hL2, ← ENNReal.rpow_mul,
      one_div_mul_eq_div]
    have hfin : ∀ k ∈ s, (eLpNorm (X k) 2 P) ^ (2 : ℝ) =
        ENNReal.ofReal ((eLpNorm (X k) 2 P).toReal ^ 2) := fun k hk ↦ by
      nth_rw 1 [← ENNReal.ofReal_toReal (hL2 k hk).eLpNorm_lt_top.ne]
      rw [ENNReal.ofReal_rpow_of_nonneg ENNReal.toReal_nonneg (by norm_num : (0 : ℝ) ≤ 2),
        Real.rpow_two]
    rw [Finset.sum_congr rfl hfin, ← ENNReal.ofReal_sum_of_nonneg fun _ _ ↦ sq_nonneg _,
      ENNReal.ofReal_rpow_of_nonneg (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
        (by positivity : 0 ≤ r / 2)]
    refine ENNReal.ofReal_le_ofReal ?_
    have hpm := power_mean_sq_sum_rpow_le s (a := fun k ↦ (eLpNorm (X k) 2 P).toReal)
      (fun _ _ ↦ ENNReal.toReal_nonneg) hr0
    rw [max_eq_right (by linarith : 0 ≤ r / 2 - 1), hcard] at hpm
    rw [hmax1]
    have hcomp : ∑ k ∈ s, (eLpNorm (X k) 2 P).toReal ^ r ≤ (n : ℝ) * L ^ r * ∫ ω, |θ ω| ^ r ∂P := by
      refine (Finset.sum_le_sum fun k _ ↦ ?_).trans hsum_bound
      have hrp := congr_arg ENNReal.toReal (hterm_rpow k)
      rw [← ENNReal.toReal_rpow, ENNReal.toReal_ofReal
        (mul_nonneg (Real.rpow_nonneg (abs_nonneg _) r) hmom_nn)] at hrp
      exact (Real.rpow_le_rpow ENNReal.toReal_nonneg
        (ENNReal.toReal_mono (hX_Lp k).eLpNorm_lt_top.ne
          (eLpNorm_le_eLpNorm_of_exponent_le h2le)) hr0.le).trans_eq hrp
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · simp [s, Real.zero_rpow (by positivity : r / 2 ≠ 0)]
    · have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
      have hnpow : (n : ℝ) ^ (r / 2 - 1) * (n : ℝ) = (n : ℝ) ^ (r / 2) := by
        rw [← Real.rpow_add_one hn_pos.ne']; congr 1; ring
      calc (∑ k ∈ s, (eLpNorm (X k) 2 P).toReal ^ 2) ^ (r / 2)
          ≤ (n : ℝ) ^ (r / 2 - 1) * ((n : ℝ) * L ^ r * ∫ ω, |θ ω| ^ r ∂P) :=
            hpm.trans (mul_le_mul_of_nonneg_left hcomp (Real.rpow_nonneg hn_pos.le (r / 2 - 1)))
        _ = ((n : ℝ) ^ (r / 2 - 1) * (n : ℝ)) * (∫ ω, |θ ω| ^ r ∂P) * L ^ r := by ring
        _ = (n : ℝ) ^ (r / 2) * (∫ ω, |θ ω| ^ r ∂P) * L ^ r := by rw [hnpow]
  have hboth := hros_r.trans (mul_le_mul_of_nonneg_left (max_le hbranch1 hbranch2) bot_le)
  rw [← ENNReal.ofReal_mul (Real.rpow_nonneg hc_nn r)] at hboth
  have hrhs_nn : 0 ≤ (n : ℝ) ^ max 1 (r / 2) * (∫ ω, |θ ω| ^ r ∂P) * L ^ r :=
    mul_nonneg (mul_nonneg (Real.rpow_nonneg (Nat.cast_nonneg _) _) hmom_nn) (Real.rpow_nonneg hL r)
  exact ((ENNReal.ofReal_le_ofReal_iff (mul_nonneg (Real.rpow_nonneg hc_nn r)
    hrhs_nn)).mp hboth).trans_eq (by ring)

private noncomputable abbrev rademacherPi (n : ℕ) : Measure (Fin n → ℝ) :=
  Measure.pi (fun _ : Fin n ↦ TauCeti.Probability.rademacherMeasure)

private lemma rademacher_pi_rpow_le {n : ℕ} (c : Fin n → ℝ) {r : ℝ} (hr0 : 0 < r) (hr2 : r ≤ 2) :
    ∫ ε, |∑ i : Fin n, ε i * c i| ^ r ∂rademacherPi n ≤ ∑ i : Fin n, |c i| ^ r := by
  let Z : Fin n → (Fin n → ℝ) → ℝ := fun i ε ↦ ε i * c i
  have hZ_meas : ∀ i, Measurable (Z i) := fun i ↦ (measurable_pi_apply i).mul_const _
  have hZ_indep : iIndepFun Z (rademacherPi n) :=
    (iIndepFun_pi fun _ ↦ measurable_id.aemeasurable).comp (fun i x ↦ x * c i)
      fun _ ↦ measurable_id.mul_const _
  have hmp : ∀ i : Fin n, MeasurePreserving (fun ε : Fin n → ℝ ↦ ε i) (rademacherPi n)
      TauCeti.Probability.rademacherMeasure :=
    fun i ↦ measurePreserving_eval (fun _ : Fin n ↦ TauCeti.Probability.rademacherMeasure) i
  have hZ_mean : ∀ i, ∫ ε, Z i ε ∂rademacherPi n = 0 := fun i ↦ by
    have him := integral_map (hmp i).measurable.aemeasurable
      (measurable_id.mul_const (c i)).aestronglyMeasurable (μ := rademacherPi n)
    simp only [id_eq] at him
    rw [(hmp i).map_eq, integral_mul_const, integral_id_rademacherMeasure, zero_mul] at him
    exact him.symm
  have hZ_sq_int : ∀ i, ∫ ε, |Z i ε| ^ (2 : ℝ) ∂rademacherPi n = (c i) ^ 2 := fun i ↦ by
    have heq : (fun ε : Fin n → ℝ ↦ |Z i ε| ^ (2 : ℝ)) =
        fun ε ↦ (fun x : ℝ ↦ x ^ 2 * (c i) ^ 2) (ε i) := by ext ε; simp [Z, mul_pow, sq_abs]
    have him := integral_map (hmp i).measurable.aemeasurable
      ((measurable_id.pow_const 2).mul_const ((c i) ^ 2)).aestronglyMeasurable (μ := rademacherPi n)
    simp only [id_eq] at him
    rw [(hmp i).map_eq, integral_mul_const, integral_pow_rademacherMeasure 2] at him
    rw [heq, ← him]; simp
  have hZ_L2 : ∀ i, MemLp (Z i) 2 (rademacherPi n) := fun i ↦
    MemLp.of_bound (hZ_meas i).aestronglyMeasurable |c i| (by
      filter_upwards [ae_eq_one_or_eq_neg_one_of_map_eq_rademacherMeasure (hmp i).map_eq] with ε hε
      dsimp only [Z]; rw [Real.norm_eq_abs, abs_mul]
      rcases hε with h1 | hm1
      · simp [h1]
      · simp [hm1])
  have hS_meas : Measurable (fun ε ↦ ∑ i : Fin n, Z i ε) :=
    Finset.measurable_sum Finset.univ fun i _ ↦ hZ_meas i
  have hS_L2 : MemLp (fun ε ↦ ∑ i : Fin n, Z i ε) 2 (rademacherPi n) :=
    memLp_finsetSum Finset.univ fun i _ ↦ hZ_L2 i
  have h2_eq : (eLpNorm (fun ε ↦ ∑ i : Fin n, Z i ε) 2 (rademacherPi n)) ^ (2 : ℝ) =
      ENNReal.ofReal (∑ i : Fin n, (c i) ^ 2) := by
    rw [hZ_indep.eLpNorm_sum_two_eq (fun i _ ↦ hZ_mean i) (fun i _ ↦ hZ_L2 i), ← ENNReal.rpow_mul,
      one_div_mul_cancel (by norm_num : (2 : ℝ) ≠ 0), ENNReal.rpow_one]
    have hterm : ∀ i, (eLpNorm (Z i) 2 (rademacherPi n)) ^ (2 : ℝ) = ENNReal.ofReal ((c i) ^ 2) :=
      fun i ↦ by
        have h2 := (integrable_abs_rpow_and_eLpNorm_rpow (hZ_meas i) (by norm_num)
          (by simpa using hZ_L2 i : MemLp (Z i) (ENNReal.ofReal 2) (rademacherPi n))).2
        rw [← hZ_sq_int i]; convert h2 using 2; norm_num
    simp_rw [hterm, ← ENNReal.ofReal_sum_of_nonneg fun _ _ ↦ sq_nonneg _]
  have hr_le2 : ENNReal.ofReal r ≤ 2 := by simpa using ENNReal.ofReal_le_ofReal hr2
  have hcomp := ENNReal.rpow_le_rpow
    (eLpNorm_le_eLpNorm_of_exponent_le (μ := rademacherPi n) (f := fun ε ↦ ∑ i : Fin n, Z i ε)
      hr_le2) hr0.le
  rw [(integrable_abs_rpow_and_eLpNorm_rpow hS_meas hr0 (hS_L2.mono_exponent hr_le2)).2,
    show r = (2 : ℝ) * (r / 2) by ring, ENNReal.rpow_mul, h2_eq,
    ENNReal.ofReal_rpow_of_nonneg (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) (by positivity)]
    at hcomp
  have hreal := (ENNReal.ofReal_le_ofReal_iff (Real.rpow_nonneg
    (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) (r / 2))).mp hcomp
  have hpm := power_mean_sq_sum_rpow_le (Finset.univ : Finset (Fin n)) (a := fun i ↦ |c i|)
    (fun _ _ ↦ abs_nonneg _) hr0
  simp only [sq_abs, max_eq_left (by linarith : r / 2 - 1 ≤ 0), Real.rpow_zero, one_mul] at hpm
  rw [show (2 : ℝ) * (r / 2) = r by ring] at hreal
  exact hreal.trans hpm

private lemma symmetrization_rpow_le {n : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {Y : Fin n → Ω → ℝ} (hY_meas : ∀ i, Measurable (Y i))
    (hind_Y : iIndepFun Y P) (hY_mean : ∀ i, ∫ ω, Y i ω ∂P = 0) {r : ℝ} (hr1 : 1 ≤ r)
    (hY_Lp : ∀ i, MemLp (Y i) (ENNReal.ofReal r) P) :
    ∫ ω, |∑ i : Fin n, Y i ω| ^ r ∂P ≤
      2 ^ (r + 1) * ∫ ω, (∫ ε, |∑ i : Fin n, ε i * Y i ω| ^ r ∂rademacherPi n) ∂P := by
  have hr0 : 0 < r := by linarith
  have h1le : (1 : ℝ≥0∞) ≤ ENNReal.ofReal r := by simpa using ENNReal.ofReal_le_ofReal hr1
  have hY_int : ∀ i, Integrable (Y i) P := fun i ↦ (hY_Lp i).integrable h1le
  let μY : Fin n → Measure ℝ := fun i ↦ P.map (Y i)
  have hμY_prob : ∀ i, IsProbabilityMeasure (μY i) := fun i ↦
    ⟨by rw [Measure.map_apply (hY_meas i) MeasurableSet.univ, preimage_univ, measure_univ]⟩
  let Q : Measure (Bool × Fin n → ℝ) := Measure.pi (fun p : Bool × Fin n ↦ μY p.2)
  have hpi_eq : P.map (fun ω (i : Fin n) ↦ Y i ω) = Measure.pi μY :=
    hind_Y.map_fun_eq_pi_map fun i ↦ (hY_meas i).aemeasurable
  have hproj_m (b : Bool) : Measurable (fun (z : Bool × Fin n → ℝ) (i : Fin n) ↦ z (b, i)) :=
    measurable_pi_iff.mpr fun i ↦ measurable_pi_apply (b, i)
  have hQ_proj (b : Bool) :
      MeasurePreserving (fun (z : Bool × Fin n → ℝ) (i : Fin n) ↦ z (b, i)) Q
        (P.map (fun ω i ↦ Y i ω)) := by
    refine ⟨hproj_m b, ?_⟩
    rw [hpi_eq]; symm; refine Measure.pi_eq fun s hs ↦ ?_
    rw [Measure.map_apply (hproj_m b) (.univ_pi hs)]
    have hpre : (fun (z : Bool × Fin n → ℝ) (i : Fin n) ↦ z (b, i)) ⁻¹' Set.univ.pi s =
        Set.univ.pi (fun p : Bool × Fin n ↦ if p.1 = b then s p.2 else Set.univ) := by
      ext z; simp only [mem_preimage, mem_univ_pi, Prod.forall, Bool.forall_bool]; cases b <;> simp
    rw [hpre, Measure.pi_pi, Fintype.prod_prod_type]; cases b <;> simp [μY]
  have hpull (b : Bool) {g : (Fin n → ℝ) → ℝ} (hg : Measurable g)
      (hint : Integrable (fun ω ↦ g (fun i ↦ Y i ω)) P) :
      Integrable (fun z : Bool × Fin n → ℝ ↦ g (fun i ↦ z (b, i))) Q ∧
        ∫ z : Bool × Fin n → ℝ, g (fun i ↦ z (b, i)) ∂Q = ∫ ω, g (fun i ↦ Y i ω) ∂P := by
    have hg_pi : Integrable g (P.map (fun ω (i : Fin n) ↦ Y i ω)) :=
      (integrable_map_measure hg.aestronglyMeasurable
        (Measurable.of_eval hY_meas).aemeasurable).mpr hint
    refine ⟨(hQ_proj b).integrable_comp_of_integrable hg_pi, ?_⟩
    rw [← integral_map (hproj_m b).aemeasurable hg.aestronglyMeasurable, (hQ_proj b).map_eq,
      integral_map (Measurable.of_eval hY_meas).aemeasurable hg.aestronglyMeasurable]
  have hdom_P : Integrable (fun ω ↦ (∑ i : Fin n, |Y i ω|) ^ r) P := by
    have h1 := (integrable_abs_rpow_and_eLpNorm_rpow
      (Finset.measurable_sum Finset.univ fun i _ ↦ (hY_meas i).norm) hr0
      (memLp_finsetSum Finset.univ fun i _ ↦ (hY_Lp i).norm)).1
    refine h1.congr (Eventually.of_forall fun ω ↦ ?_)
    dsimp only
    rw [abs_of_nonneg (Finset.sum_nonneg fun _ _ ↦ norm_nonneg _)]
    simp only [Real.norm_eq_abs]
  let φ : Ω × Ω → Bool × Fin n → ℝ := fun w p ↦ if p.1 then Y p.2 w.1 else Y p.2 w.2
  have hφ_m : Measurable φ := measurable_pi_iff.mpr fun p ↦ by
    cases hb : p.1 <;> simp only [φ, hb, Bool.false_eq_true, ↓reduceIte]
    · exact (hY_meas p.2).comp measurable_snd
    · exact (hY_meas p.2).comp measurable_fst
  have hprod_map : (P.prod P).map φ = Q := by
    symm; refine Measure.pi_eq fun t ht ↦ ?_
    rw [Measure.map_apply hφ_m (.univ_pi ht)]
    have hpre : φ ⁻¹' Set.univ.pi t =
        ((fun ω (i : Fin n) ↦ Y i ω) ⁻¹' Set.univ.pi (fun i ↦ t (true, i))) ×ˢ
          ((fun ω (i : Fin n) ↦ Y i ω) ⁻¹' Set.univ.pi (fun i ↦ t (false, i))) := by
      ext ⟨w₁, w₂⟩
      simp only [φ, mem_preimage, mem_univ_pi, mem_prod, Prod.forall, Bool.forall_bool]; tauto
    rw [hpre, Measure.prod_prod,
      ← Measure.map_apply (Measurable.of_eval hY_meas) (.univ_pi fun i ↦ ht (true, i)),
      ← Measure.map_apply (Measurable.of_eval hY_meas) (.univ_pi fun i ↦ ht (false, i)),
      hpi_eq, Measure.pi_pi, Measure.pi_pi, Fintype.prod_prod_type]
    simp [mul_comm, μY]
  have hdiff_le : ∀ (ε : Fin n → ℝ) (z : Bool × Fin n → ℝ),
      |∑ i : Fin n, ε i * (z (true, i) - z (false, i))| ^ r ≤
        2 ^ r * (|∑ i : Fin n, ε i * z (true, i)| ^ r + |∑ i : Fin n, ε i * z (false, i)| ^ r) := by
    intro ε z
    have hsplit : ∑ i : Fin n, ε i * (z (true, i) - z (false, i)) =
        (∑ i : Fin n, ε i * z (true, i)) + -(∑ i : Fin n, ε i * z (false, i)) := by
      rw [← Finset.sum_neg_distrib, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun i _ ↦ by ring
    rw [hsplit]; exact (rpow_abs_add_le hr1).trans_eq (by simp [abs_neg])
  have hdiff_m : Measurable (fun z : Bool × Fin n → ℝ ↦
      |∑ i : Fin n, (z (true, i) - z (false, i))| ^ r) :=
    ((Finset.measurable_sum Finset.univ fun i _ ↦
      Measurable.sub (f := fun z : Bool × Fin n → ℝ ↦ z (true, i))
        (g := fun z : Bool × Fin n → ℝ ↦ z (false, i))
        (measurable_pi_apply (true, i)) (measurable_pi_apply (false, i))).norm.pow_const r)
  have hstep1 : ∫ ω, |∑ i : Fin n, Y i ω| ^ r ∂P ≤
      ∫ z, |∑ i : Fin n, (z (true, i) - z (false, i))| ^ r ∂Q := by
    have hpt1 : ∀ ω₁, |∑ i : Fin n, Y i ω₁| ^ r ≤
        ∫ ω₂, |∑ i : Fin n, (Y i ω₁ - Y i ω₂)| ^ r ∂P := fun ω₁ ↦ by
      let d : Ω → ℝ := fun ω₂ ↦ ∑ i ∈ Finset.univ, (Y i ω₁ - Y i ω₂)
      have heq : ∑ i : Fin n, Y i ω₁ = ∫ ω₂, d ω₂ ∂P := by
        dsimp only [d]
        rw [integral_finsetSum Finset.univ (f := fun i ω₂ ↦ Y i ω₁ - Y i ω₂)
          fun i _ ↦ (integrable_const _).sub (hY_int i)]
        exact Finset.sum_congr rfl fun i _ ↦ by
          rw [integral_sub (integrable_const _) (hY_int i), integral_const, probReal_univ,
            one_smul, hY_mean i, sub_zero]
      have hd_m : Measurable d := Finset.measurable_sum Finset.univ fun i _ ↦
        Measurable.sub (f := fun _ : Ω ↦ Y i ω₁) (g := Y i) measurable_const (hY_meas i)
      have hd_Lp : MemLp d (ENNReal.ofReal r) P :=
        memLp_finsetSum Finset.univ fun i _ ↦ (memLp_const _).sub (hY_Lp i)
      have h1r := ENNReal.rpow_le_rpow (eLpNorm_le_eLpNorm_of_exponent_le (μ := P) (f := d) h1le)
        hr0.le
      rw [eLpNorm_one_eq_lintegral_eNorm hd_m.aestronglyMeasurable,
        (integrable_abs_rpow_and_eLpNorm_rpow hd_m hr0 hd_Lp).2] at h1r
      have hle_l1 : ENNReal.ofReal |∑ i : Fin n, Y i ω₁| ≤ ∫⁻ ω₂, ‖d ω₂‖ₑ ∂P := by
        rw [heq, ← Real.eNorm_eq_ofReal_abs]; exact eNorm_integral_le_lintegral_eNorm (μ := P) d
      have hpow_l1 := (ENNReal.rpow_le_rpow hle_l1 hr0.le).trans h1r
      rw [ENNReal.ofReal_rpow_of_nonneg (abs_nonneg _) hr0.le] at hpow_l1
      dsimp only [d] at hpow_l1
      exact (ENNReal.ofReal_le_ofReal_iff (integral_nonneg fun _ ↦
        Real.rpow_nonneg (abs_nonneg _) r)).mp hpow_l1
    have hdiff_Q : Integrable (fun z : Bool × Fin n → ℝ ↦
        |∑ i : Fin n, (z (true, i) - z (false, i))| ^ r) Q := by
      have hg_s : Measurable (fun x : Fin n → ℝ ↦ (∑ i : Fin n, |x i|) ^ r) :=
        (Finset.measurable_sum Finset.univ fun i _ ↦ (measurable_pi_apply i).norm).pow_const r
      refine (((hpull true hg_s hdom_P).1.add (hpull false hg_s hdom_P).1).const_mul (2 ^ r)).mono'
        hdiff_m.aestronglyMeasurable (Eventually.of_forall fun z ↦ ?_)
      rw [Real.norm_of_nonneg (Real.rpow_nonneg (abs_nonneg _) r)]
      have h1 := hdiff_le (fun _ ↦ 1) z; simp only [one_mul] at h1
      exact h1.trans (mul_le_mul_of_nonneg_left (add_le_add
        (Real.rpow_le_rpow (abs_nonneg _) (Finset.abs_sum_le_sum_abs _ _) hr0.le)
        (Real.rpow_le_rpow (abs_nonneg _) (Finset.abs_sum_le_sum_abs _ _) hr0.le)) (by positivity))
    have hprod_int : Integrable (fun w : Ω × Ω ↦ |∑ i : Fin n, (Y i w.1 - Y i w.2)| ^ r)
        (P.prod P) := by
      have hcomp : (fun z : Bool × Fin n → ℝ ↦
          |∑ i : Fin n, (z (true, i) - z (false, i))| ^ r) ∘ φ =
          fun w : Ω × Ω ↦ |∑ i : Fin n, (Y i w.1 - Y i w.2)| ^ r := by ext w; simp [φ]
      rw [← hcomp]; exact (integrable_map_measure hdiff_m.aestronglyMeasurable
        hφ_m.aemeasurable).mp (hprod_map.symm ▸ hdiff_Q)
    have hsum_int : Integrable (fun ω ↦ |∑ i : Fin n, Y i ω| ^ r) P :=
      (integrable_abs_rpow_and_eLpNorm_rpow (Finset.measurable_sum Finset.univ fun i _ ↦ hY_meas i)
        hr0 (memLp_finsetSum Finset.univ fun i _ ↦ hY_Lp i)).1
    calc ∫ ω, |∑ i : Fin n, Y i ω| ^ r ∂P
        ≤ ∫ ω₁, (∫ ω₂, |∑ i : Fin n, (Y i ω₁ - Y i ω₂)| ^ r ∂P) ∂P :=
          integral_mono hsum_int hprod_int.integral_prod_left hpt1
      _ = ∫ w : Ω × Ω, |∑ i : Fin n, (Y i w.1 - Y i w.2)| ^ r ∂(P.prod P) :=
          (integral_prod _ hprod_int).symm
      _ = ∫ z, |∑ i : Fin n, (z (true, i) - z (false, i))| ^ r ∂Q := by
          rw [← hprod_map, integral_map hφ_m.aemeasurable hdiff_m.aestronglyMeasurable]; simp [φ]
  have hε_ae : ∀ᵐ ε ∂rademacherPi n, ∀ i : Fin n, ε i = 1 ∨ ε i = -1 :=
    ae_all_iff.mpr fun i ↦ ae_eq_one_or_eq_neg_one_of_map_eq_rademacherMeasure
      (measurePreserving_eval (fun _ : Fin n ↦ TauCeti.Probability.rademacherMeasure) i).map_eq
  have hsymm_Q : ∀ ε : Fin n → ℝ, (∀ i, ε i = 1 ∨ ε i = -1) →
      ∫ z, |∑ i : Fin n, (z (true, i) - z (false, i))| ^ r ∂Q =
        ∫ z, |∑ i : Fin n, ε i * (z (true, i) - z (false, i))| ^ r ∂Q := by
    intro ε hε; classical
    let σ : Bool × Fin n ≃ Bool × Fin n :=
      { toFun := fun p ↦ (if ε p.2 = 1 then p.1 else !p.1, p.2)
        invFun := fun p ↦ (if ε p.2 = 1 then p.1 else !p.1, p.2)
        left_inv := fun ⟨b, i⟩ ↦ by dsimp; split_ifs <;> simp
        right_inv := fun ⟨b, i⟩ ↦ by dsimp; split_ifs <;> simp }
    have hQ_σ : Q.map (fun z p ↦ z (σ p)) = Q := by
      symm; refine Measure.pi_eq fun t ht ↦ ?_
      rw [Measure.map_apply (measurable_pi_iff.mpr fun p ↦ measurable_pi_apply (σ p)) (.univ_pi ht)]
      have hpre : (fun z : Bool × Fin n → ℝ ↦ fun p ↦ z (σ p)) ⁻¹' Set.univ.pi t =
          Set.univ.pi (fun p ↦ t (σ.symm p)) := by
        ext z; simp only [mem_preimage, mem_univ_pi]
        exact ⟨fun h p ↦ by simpa using h (σ.symm p), fun h p ↦ by simpa using h (σ p)⟩
      have h2 : ∀ p : Bool × Fin n, μY p.2 (t (σ.symm p)) = μY (σ.symm p).2 (t (σ.symm p)) :=
        fun p ↦ by simp [σ]
      rw [hpre, Measure.pi_pi]
      simp_rw [h2]
      exact σ.symm.prod_comp fun p ↦ μY p.2 (t p)
    have h_eq_z : ∀ z : Bool × Fin n → ℝ,
        |∑ i : Fin n, (z (σ (true, i)) - z (σ (false, i)))| ^ r =
          |∑ i : Fin n, ε i * (z (true, i) - z (false, i))| ^ r := fun z ↦ by
      congr 2; refine Finset.sum_congr rfl fun i _ ↦ ?_
      rcases hε i with h1 | hm1
      · simp [σ, h1]
      · simp [σ, hm1]; norm_num
    calc ∫ z, |∑ i : Fin n, (z (true, i) - z (false, i))| ^ r ∂Q
        = ∫ z, |∑ i : Fin n, (z (σ (true, i)) - z (σ (false, i)))| ^ r ∂Q := by
            nth_rw 1 [← hQ_σ]
            rw [integral_map (measurable_pi_iff.mpr fun p ↦ measurable_pi_apply (σ p)).aemeasurable
              hdiff_m.aestronglyMeasurable]
      _ = ∫ z, |∑ i : Fin n, ε i * (z (true, i) - z (false, i))| ^ r ∂Q :=
            integral_congr_ae (Eventually.of_forall h_eq_z)
  have hae_bound : ∀ᵐ ε ∂rademacherPi n,
      ∫ z, |∑ i : Fin n, (z (true, i) - z (false, i))| ^ r ∂Q ≤
        2 ^ (r + 1) * ∫ ω, |∑ i : Fin n, ε i * Y i ω| ^ r ∂P := by
    filter_upwards [hε_ae] with ε hε
    let g : (Fin n → ℝ) → ℝ := fun x ↦ |∑ i : Fin n, ε i * x i| ^ r
    have hg_m : Measurable g :=
      (Finset.measurable_sum Finset.univ fun i _ ↦ measurable_const.mul (measurable_pi_apply
        i)).norm.pow_const r
    have hg_P : Integrable (fun ω ↦ g (fun i ↦ Y i ω)) P :=
      hdom_P.mono' (hg_m.comp (Measurable.of_eval hY_meas)).aestronglyMeasurable
        (Eventually.of_forall fun ω ↦ by
          rw [Real.norm_of_nonneg (Real.rpow_nonneg (abs_nonneg _) r)]
          refine Real.rpow_le_rpow (abs_nonneg _) ((Finset.abs_sum_le_sum_abs _ _).trans
            (Finset.sum_le_sum fun i _ ↦ ?_)) hr0.le
          rcases hε i with h1 | hm1
          · simp [h1]
          · simp [hm1])
    obtain ⟨ht_int, ht_eq⟩ := hpull true hg_m hg_P
    obtain ⟨hf_int, hf_eq⟩ := hpull false hg_m hg_P
    have hdiff_int : Integrable
        (fun z : Bool × Fin n → ℝ ↦ |∑ i : Fin n, ε i * (z (true, i) - z (false, i))| ^ r) Q := by
      have hm : Measurable (fun z : Bool × Fin n → ℝ ↦
          |∑ i : Fin n, ε i * (z (true, i) - z (false, i))| ^ r) :=
        (Finset.measurable_sum Finset.univ fun i _ ↦ measurable_const.mul
          (Measurable.sub (f := fun z : Bool × Fin n → ℝ ↦ z (true, i))
            (g := fun z : Bool × Fin n → ℝ ↦ z (false, i))
            (measurable_pi_apply (true, i)) (measurable_pi_apply (false, i)))).norm.pow_const r
      refine ((ht_int.add hf_int).const_mul (2 ^ r)).mono' hm.aestronglyMeasurable
        (Eventually.of_forall fun z ↦ ?_)
      rw [Real.norm_of_nonneg (Real.rpow_nonneg (abs_nonneg _) r)]; exact hdiff_le ε z
    rw [hsymm_Q ε hε]
    calc ∫ z, |∑ i : Fin n, ε i * (z (true, i) - z (false, i))| ^ r ∂Q
        ≤ ∫ z, 2 ^ r * (g (fun i ↦ z (true, i)) + g (fun i ↦ z (false, i))) ∂Q :=
          integral_mono hdiff_int ((ht_int.add hf_int).const_mul _) (hdiff_le ε)
      _ = 2 ^ (r + 1) * ∫ ω, |∑ i : Fin n, ε i * Y i ω| ^ r ∂P := by
          rw [integral_const_mul, integral_add ht_int hf_int, ht_eq, hf_eq,
            Real.rpow_add two_pos, Real.rpow_one]; ring
  have hprod_Pν : Integrable (fun u : Ω × (Fin n → ℝ) ↦ |∑ i : Fin n, u.2 i * Y i u.1| ^ r)
      (P.prod (rademacherPi n)) := by
    have hm : Measurable (fun u : Ω × (Fin n → ℝ) ↦ |∑ i : Fin n, u.2 i * Y i u.1| ^ r) :=
      (Finset.measurable_sum Finset.univ fun i _ ↦
        ((measurable_pi_apply i).comp measurable_snd).mul
          ((hY_meas i).comp measurable_fst)).norm.pow_const r
    refine (hdom_P.comp_fst (rademacherPi n)).mono' hm.aestronglyMeasurable ?_
    filter_upwards [Measure.quasiMeasurePreserving_snd.ae hε_ae] with ⟨ω, ε⟩ hε
    dsimp only at hε
    rw [Real.norm_of_nonneg (Real.rpow_nonneg (abs_nonneg _) r)]
    refine Real.rpow_le_rpow (abs_nonneg _) ((Finset.abs_sum_le_sum_abs _ _).trans
      (Finset.sum_le_sum fun i _ ↦ ?_)) hr0.le
    rcases hε i with h1 | hm1
    · simp [h1]
    · simp [hm1]
  have hconst_int :
      ∫ _ε, (∫ z, |∑ i : Fin n, (z (true, i) - z (false, i))| ^ r ∂Q) ∂rademacherPi n =
        ∫ z, |∑ i : Fin n, (z (true, i) - z (false, i))| ^ r ∂Q := by
    rw [integral_const, probReal_univ, one_smul]
  refine hstep1.trans ?_; rw [← hconst_int]
  refine (integral_mono_ae (integrable_const _) (hprod_Pν.integral_prod_right.const_mul _)
    hae_bound).trans_eq ?_
  rw [integral_const_mul,
    integral_integral_swap (f := fun ω (ε : Fin n → ℝ) ↦ |∑ i : Fin n, ε i * Y i ω| ^ r) hprod_Pν]

/-- **Marcinkiewicz--Zygmund weighted moment bound ($r > 1$)**: for every $r > 1$, there exists a
constant $b > 0$ depending only on $r$ such that for any centered identically distributed sequence
$(\theta_k)$ with $\mathbb{E}|\theta|^r < \infty$ and deterministic weights $|w_k| \le L$
($L \ge 0$), $|\sum_{k=1}^n w_k \theta_k|^r$ is integrable and
$\mathbb{E}|\sum_{k=1}^n w_k \theta_k|^r \le b\, n^{\max(1,\, r/2)} \mathbb{E}|\theta|^r L^r$. -/
theorem integral_rpow_weighted_sum_le_of_gt_one {r : ℝ} (hr : 1 < r) :
    ∃ b : ℝ, 0 < b ∧ ∀ (n : ℕ) {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
      [IsProbabilityMeasure P] {θ : Ω → ℝ} {θSeq : ℕ → Ω → ℝ},
      Measurable θ → (∀ k, Measurable (θSeq k)) → iIndepFun θSeq P →
      (∀ k, IdentDistrib (θSeq k) θ P P) → Integrable (fun ω ↦ |θ ω| ^ r) P →
      (∫ ω, θ ω ∂P = 0) → ∀ {L : ℝ}, 0 ≤ L → ∀ {w : ℕ → ℝ},
      (∀ k ∈ Finset.Icc 1 n, |w k| ≤ L) →
      Integrable (fun ω ↦ |∑ k ∈ Finset.Icc 1 n, w k * θSeq k ω| ^ r) P ∧
        ∫ ω, |∑ k ∈ Finset.Icc 1 n, w k * θSeq k ω| ^ r ∂P ≤
          b * ((n : ℝ) ^ max 1 (r / 2)) * (∫ ω, |θ ω| ^ r ∂P) * L ^ r := by
  by_cases hr2 : 2 ≤ r
  · refine ⟨(rosenthalExplicitConst * rosenthalOrderScale r) ^ r,
      Real.rpow_pos_of_pos (mul_pos rosenthalExplicitConst_pos (rosenthalOrderScale_pos hr2)) r,
      fun n _ _ _ _ θ θSeq hθ hθSeq hind hident h_mom h_mean L hL w hw ↦
        integral_rpow_weighted_sum_le_of_two_le hr2 n hθ hθSeq hind hident h_mom h_mean hL hw⟩
  · push Not at hr2; have hr0 : 0 < r := by linarith
    refine ⟨2 ^ (r + 1), by positivity,
      fun n _ _ {P} _ θ θSeq hθ hθSeq hind hident h_mom h_mean L hL w hw ↦ ?_⟩
    let Y : Fin n → _ → ℝ := fun i ω ↦ w (i.1 + 1) * θSeq (i.1 + 1) ω
    have hsum_reindex : ∀ ω, ∑ k ∈ Finset.Icc 1 n, w k * θSeq k ω = ∑ i : Fin n, Y i ω := fun ω ↦ by
      symm; refine Finset.sum_nbij (fun i : Fin n ↦ i.1 + 1)
        (fun i _ ↦ by have := i.isLt; exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩)
        (fun i _ j _ h ↦ Fin.ext (by dsimp only at h; omega))
        (fun k hk ↦ ⟨⟨k - 1, by have := Finset.mem_Icc.mp hk; omega⟩, Finset.mem_univ _,
          by have := Finset.mem_Icc.mp hk; dsimp only; omega⟩) (fun _ _ ↦ rfl)
    have hY_meas : ∀ i, Measurable (Y i) := fun i ↦ measurable_const.mul (hθSeq (i.1 + 1))
    have hY_indep : iIndepFun Y P := (hind.precomp (g := fun i : Fin n ↦ i.1 + 1)
      (fun i j h ↦ Fin.ext (by dsimp only at h; omega))).comp
      (g := fun (i : Fin n) (x : ℝ) ↦ w (i.1 + 1) * x) fun _ ↦ measurable_const.mul measurable_id
    have hY_mean : ∀ i, ∫ ω, Y i ω ∂P = 0 := fun i ↦ by
      dsimp only [Y]; rw [integral_const_mul, (hident (i.1 + 1)).integral_eq, h_mean, mul_zero]
    have hY_Lp : ∀ i, MemLp (Y i) (ENNReal.ofReal r) P := fun i ↦
      (memLp_of_integrable_abs_rpow (hθSeq (i.1 + 1)) hr0
        ((identDistrib_abs_rpow (hident (i.1 + 1)) r).integrable_iff.mpr
          ⟨(hθ.norm.pow_const r).aestronglyMeasurable, h_mom.2⟩)).const_mul (w (i.1 + 1))
    obtain ⟨hS_int, _⟩ := integrable_abs_rpow_and_eLpNorm_rpow
      (Finset.measurable_sum Finset.univ fun i _ ↦ hY_meas i) hr0
      (memLp_finsetSum Finset.univ fun i _ ↦ hY_Lp i)
    simp_rw [hsum_reindex]; refine ⟨hS_int, ?_⟩
    have hmom_nn : 0 ≤ ∫ ω, |θ ω| ^ r ∂P :=
      integral_nonneg fun _ ↦ Real.rpow_nonneg (abs_nonneg _) r
    have hmax1 : max (1 : ℝ) (r / 2) = 1 := max_eq_left (by linarith)
    have hinner : ∀ ω, ∫ ε, |∑ i : Fin n, ε i * Y i ω| ^ r ∂rademacherPi n ≤
        ∑ i : Fin n, |Y i ω| ^ r := fun ω ↦ rademacher_pi_rpow_le (fun i ↦ Y i ω) hr0 hr2.le
    have hY_rpow_int : ∀ i, Integrable (fun ω ↦ |Y i ω| ^ r) P := fun i ↦
      (integrable_abs_rpow_and_eLpNorm_rpow (hY_meas i) hr0 (hY_Lp i)).1
    have hinner_meas : StronglyMeasurable
        (fun ω ↦ ∫ ε, |∑ i : Fin n, ε i * Y i ω| ^ r ∂rademacherPi n) :=
      ((Finset.measurable_sum Finset.univ fun i _ ↦
        ((measurable_pi_apply i).comp measurable_snd).mul
          ((hY_meas i).comp measurable_fst)).norm.pow_const
        r).stronglyMeasurable.integral_prod_right'
    have hinner_int : Integrable
        (fun ω ↦ ∫ ε, |∑ i : Fin n, ε i * Y i ω| ^ r ∂rademacherPi n) P :=
      (integrable_finsetSum Finset.univ fun i _ ↦ hY_rpow_int i).mono'
        hinner_meas.aestronglyMeasurable (Eventually.of_forall fun ω ↦ by
          rw [Real.norm_of_nonneg (integral_nonneg fun _ ↦ Real.rpow_nonneg (abs_nonneg _) r)]
          exact hinner ω)
    calc ∫ ω, |∑ i : Fin n, Y i ω| ^ r ∂P
        ≤ 2 ^ (r + 1) * ∫ ω, ∑ i : Fin n, |Y i ω| ^ r ∂P :=
          (symmetrization_rpow_le hY_meas hY_indep hY_mean hr.le hY_Lp).trans
            (mul_le_mul_of_nonneg_left (integral_mono hinner_int
              (integrable_finsetSum Finset.univ fun i _ ↦ hY_rpow_int i) hinner) (by positivity))
      _ = 2 ^ (r + 1) * ∑ i : Fin n, |w (i.1 + 1)| ^ r * ∫ ω, |θ ω| ^ r ∂P := by
          rw [integral_finsetSum Finset.univ fun i _ ↦ hY_rpow_int i]; congr 1
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          have hpt : (fun ω ↦ |Y i ω| ^ r) =
              fun ω ↦ |w (i.1 + 1)| ^ r * |θSeq (i.1 + 1) ω| ^ r := by
            ext ω; dsimp only [Y]; rw [abs_mul, Real.mul_rpow (abs_nonneg _) (abs_nonneg _)]
          rw [hpt, integral_const_mul, (identDistrib_abs_rpow (hident (i.1 + 1)) r).integral_eq]
      _ ≤ 2 ^ (r + 1) * ∑ _i : Fin n, L ^ r * ∫ ω, |θ ω| ^ r ∂P :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ ↦
            mul_le_mul_of_nonneg_right (Real.rpow_le_rpow (abs_nonneg _)
              (hw (i.1 + 1) (Finset.mem_Icc.mpr ⟨by omega, by omega⟩)) hr0.le) hmom_nn)
            (by positivity)
      _ = 2 ^ (r + 1) * ((n : ℝ) ^ max 1 (r / 2)) * (∫ ω, |θ ω| ^ r ∂P) * L ^ r := by
          rw [hmax1, Real.rpow_one, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
            nsmul_eq_mul]; nlinarith [mul_nonneg hmom_nn (Real.rpow_nonneg hL r)]

/-- **Unified weighted moment bound (`0 < r`)**: combining Cases 1 (`0 < r ≤ 1`) and 2 (`r > 1`),
for every $r > 0$ and $L \ge 0$, there exists $C(r, L) > 0$ such that
$\mathbb{E}|\sum_{k=1}^n w_k \theta_k|^r \le C(r, L) \mathbb{E}|\theta|^r n^{\max(1,\, r/2)}$
for all $n \ge 1$ whenever $|w_k| \le L$ and $\mathbb{E}\theta = 0$ when $r > 1$. -/
theorem integral_rpow_weighted_sum_le {r L : ℝ} (hr0 : 0 < r) (hL : 0 ≤ L) :
    ∃ C : ℝ, 0 < C ∧ ∀ {n : ℕ}, 1 ≤ n → ∀ {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
      [IsProbabilityMeasure P] {θ : Ω → ℝ} {θSeq : ℕ → Ω → ℝ},
      Measurable θ → (∀ k, Measurable (θSeq k)) → iIndepFun θSeq P →
      (∀ k, IdentDistrib (θSeq k) θ P P) → Integrable (fun ω ↦ |θ ω| ^ r) P →
      (1 < r → ∫ ω, θ ω ∂P = 0) → ∀ {w : ℕ → ℝ},
      (∀ k ∈ Finset.Icc 1 n, |w k| ≤ L) →
      Integrable (fun ω ↦ |∑ k ∈ Finset.Icc 1 n, w k * θSeq k ω| ^ r) P ∧
        ∫ ω, |∑ k ∈ Finset.Icc 1 n, w k * θSeq k ω| ^ r ∂P ≤
          C * (∫ ω, |θ ω| ^ r ∂P) * ((n : ℝ) ^ max 1 (r / 2)) := by
  by_cases hr1 : r ≤ 1
  · refine ⟨max 1 (L ^ r), by positivity,
      fun {n} _ _ _ {P} _ θ θSeq hθ hθSeq _ hident h_mom _ w hw ↦ ?_⟩
    obtain ⟨hint, hle⟩ :=
      integral_rpow_weighted_sum_le_of_le_one n hθ hθSeq hident hr0 hr1 hL h_mom hw
    refine ⟨hint, hle.trans ?_⟩
    have hmax1 : max (1 : ℝ) (r / 2) = 1 := max_eq_left (by linarith)
    have hmom_nn : 0 ≤ ∫ ω, |θ ω| ^ r ∂P :=
      integral_nonneg fun _ ↦ Real.rpow_nonneg (abs_nonneg _) r
    rw [hmax1, Real.rpow_one]
    have hL_le : L ^ r ≤ max 1 (L ^ r) := le_max_right _ _
    calc (∫ ω, |θ ω| ^ r ∂P) * L ^ r * (n : ℝ)
        ≤ (∫ ω, |θ ω| ^ r ∂P) * max 1 (L ^ r) * (n : ℝ) := by gcongr
      _ = max 1 (L ^ r) * (∫ ω, |θ ω| ^ r ∂P) * (n : ℝ) := by ring
  · push Not at hr1
    obtain ⟨b, hb, hmz⟩ := integral_rpow_weighted_sum_le_of_gt_one hr1
    refine ⟨b * max 1 (L ^ r), by positivity,
      fun {n} _ _ _ {P} _ θ θSeq hθ hθSeq hind hident h_mom h_mean w hw ↦ ?_⟩
    obtain ⟨hint, hle⟩ := hmz n hθ hθSeq hind hident h_mom (h_mean hr1) hL hw
    refine ⟨hint, hle.trans ?_⟩
    have hmom_nn : 0 ≤ ∫ ω, |θ ω| ^ r ∂P :=
      integral_nonneg fun _ ↦ Real.rpow_nonneg (abs_nonneg _) r
    have hn_nn : 0 ≤ (n : ℝ) ^ max 1 (r / 2) := Real.rpow_nonneg (Nat.cast_nonneg _) _
    have hL_le : L ^ r ≤ max 1 (L ^ r) := le_max_right _ _
    calc b * ((n : ℝ) ^ max 1 (r / 2)) * (∫ ω, |θ ω| ^ r ∂P) * L ^ r
        ≤ b * ((n : ℝ) ^ max 1 (r / 2)) * (∫ ω, |θ ω| ^ r ∂P) * max 1 (L ^ r) := by gcongr
      _ = b * max 1 (L ^ r) * (∫ ω, |θ ω| ^ r ∂P) * ((n : ℝ) ^ max 1 (r / 2)) := by ring

end Papers.arxiv_2212_05509
