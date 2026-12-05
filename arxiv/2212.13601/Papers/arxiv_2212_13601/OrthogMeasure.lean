module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Othmane El Moize, Zouhaïr Mouayn, Khalid
   Ahbli, "$q$-deformed coherent states associated with the sequence $x_n^{q,\alpha }=(1+\alpha
   q^{n-1})[n]_q$", arXiv:2212.13601 (v1), https://arxiv.org/abs/2212.13601. Original paper
   copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2212_13601.AlSalamChihara
public import Papers.arxiv_2212_13601.AskeyWilsonBeta
public import PaperLib.Analysis.QCalculus.QGauss

import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Function.JacobianOneDim
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Orthogonality Weight and Measure for the Al--Salam--Chihara Polynomials

Formalization of the orthogonality interval $\mathcal{I}_q$, weight function
$\omega_{q,\alpha}(x)$, $\alpha = 0$ specialization, and trigonometric change of variables in
Section 3 (Eqs. (295)--(306)) of El Moize, Mouayn, and Ahbli (`arXiv:2212.13601v1`).

## Main declarations

* `Papers.arxiv_2212_13601.orthogInterval`, `Papers.arxiv_2212_13601.orthogPairFactor`,
  `Papers.arxiv_2212_13601.orthogPairProd`, `Papers.arxiv_2212_13601.orthogWeight`,
  `Papers.arxiv_2212_13601.orthogMeasure`.
* `Papers.arxiv_2212_13601.orthogWeight_pos`, `Papers.arxiv_2212_13601.orthogWeight_zero`.
* `Papers.arxiv_2212_13601.integrableOn_orthogWeight`,
  `Papers.arxiv_2212_13601.isFiniteMeasure_orthogMeasure`,
  `Papers.arxiv_2212_13601.integral_orthogMeasure_eq_trig`.
-/

@[expose] public section

namespace Papers.arxiv_2212_13601

open MeasureTheory Filter Topology
open scoped BigOperators ENNReal

/-! ### Orthogonality interval and weight function (Eqs. (295)--(304)) -/

section OrthogWeight

/-- The open orthogonality interval $\mathcal{I}_q = (-2/\sqrt{1-q}, 2/\sqrt{1-q})$
(Eq. (297)). -/
noncomputable def orthogInterval (q : ℝ) : Set ℝ :=
  Set.Ioo (-2 / Real.sqrt (1 - q)) (2 / Real.sqrt (1 - q))

/-- Definitional unfolding of `orthogInterval`. -/
theorem orthogInterval_def (q : ℝ) :
    orthogInterval q = Set.Ioo (-2 / Real.sqrt (1 - q)) (2 / Real.sqrt (1 - q)) := rfl

/-- The $k$-th paired infinite-product factor
$(1 + \gamma^2 q^{2k})^2 - \gamma^2 x^2 (1 - q) q^{2k} =
(1 - \gamma x \sqrt{1-q}\,q^k + \gamma^2 q^{2k})(1 + \gamma x \sqrt{1-q}\,q^k + \gamma^2 q^{2k})$
appearing in Eq. (299), parameterized by $\gamma^2 \in \mathbb{R}$ so it remains real-valued
for both $\alpha \ge 0$ and $-1 < \alpha < 0$. -/
noncomputable def orthogPairFactor (γSq x q : ℝ) (k : ℕ) : ℝ :=
  (1 + γSq * q ^ (2 * k)) ^ 2 - γSq * x ^ 2 * (1 - q) * q ^ (2 * k)

/-- The paired infinite product
$g(x, \gamma; q)\,g(x, -\gamma; q) = \prod_{k=0}^\infty \bigl((1 + \gamma^2 q^{2k})^2 -
\gamma^2 x^2 (1 - q) q^{2k}\bigr)$ (Eq. (299)). -/
noncomputable def orthogPairProd (γSq x q : ℝ) : ℝ :=
  ∏' k : ℕ, orthogPairFactor γSq x q k

/-- The orthogonality weight $\omega_{q,\alpha}(x)$ on $\mathcal{I}_q$ (Eq. (295)). -/
noncomputable def orthogWeight (q α x : ℝ) : ℝ :=
  (TauCeti.qPochhammerInf q q * TauCeti.qPochhammerInf (-α) q / (2 * Real.pi)) *
    Real.sqrt ((1 - q) / (4 - (1 - q) * x ^ 2)) *
    (orthogPairProd 1 x q * orthogPairProd q x q / orthogPairProd α x q)

/-- The orthogonality measure $\omega_{q,\alpha}(x)\,dx$ supported on $\mathcal{I}_q$. -/
noncomputable def orthogMeasure (q α : ℝ) : Measure ℝ :=
  (volume.restrict (orthogInterval q)).withDensity (fun x ↦ ENNReal.ofReal (orthogWeight q α x))

/-- Definitional unfolding of `orthogMeasure`. -/
theorem orthogMeasure_def (q α : ℝ) :
    orthogMeasure q α =
      (volume.restrict (orthogInterval q)).withDensity
        (fun x ↦ ENNReal.ofReal (orthogWeight q α x)) := rfl

theorem mem_orthogInterval_iff {q x : ℝ} (hq : 0 < q) (hq1 : q < 1) :
    x ∈ orthogInterval q ↔ (1 - q) * x ^ 2 < 4 := by
  have h1q : 0 < 1 - q := sub_pos.mpr hq1
  have hs : 0 < Real.sqrt (1 - q) := Real.sqrt_pos.mpr h1q
  rw [orthogInterval, Set.mem_Ioo, neg_div, ← abs_lt]
  constructor
  · intro hx
    have hsq : |x| ^ 2 < (2 / Real.sqrt (1 - q)) ^ 2 :=
      sq_lt_sq.mpr (by rw [abs_of_pos (div_pos two_pos hs), abs_abs]; exact hx)
    rw [sq_abs, div_pow, Real.sq_sqrt h1q.le] at hsq
    have := (lt_div_iff₀ h1q).mp hsq
    linarith
  · intro hx
    have hsq : |x| ^ 2 < (2 / Real.sqrt (1 - q)) ^ 2 := by
      rw [sq_abs, div_pow, Real.sq_sqrt h1q.le, lt_div_iff₀ h1q]
      linarith
    nlinarith [abs_nonneg x, div_pos two_pos hs]

theorem four_sub_mul_sq_pos_of_mem_orthogInterval {q x : ℝ} (hq : 0 < q) (hq1 : q < 1)
    (hx : x ∈ orthogInterval q) :
    0 < 4 - (1 - q) * x ^ 2 :=
  sub_pos.mpr ((mem_orthogInterval_iff hq hq1).mp hx)

private lemma orthogPairFactor_sub_one (γSq x q : ℝ) (k : ℕ) :
    orthogPairFactor γSq x q k - 1 =
      (2 * γSq - γSq * x ^ 2 * (1 - q)) * q ^ (2 * k) + γSq ^ 2 * q ^ (4 * k) := by
  unfold orthogPairFactor
  rw [show 4 * k = 2 * k + 2 * k by omega, pow_add]
  ring

private lemma summable_orthogPairFactor_sub_one {q : ℝ} (hq : 0 < q) (hq1 : q < 1)
    (γSq x : ℝ) :
    Summable fun k : ℕ ↦ orthogPairFactor γSq x q k - 1 := by
  have hq2 : 0 ≤ q ^ 2 := sq_nonneg q
  have hq2_lt : q ^ 2 < 1 := pow_lt_one₀ hq.le hq1 (by norm_num)
  have hq4 : 0 ≤ q ^ 4 := pow_nonneg hq.le 4
  have hq4_lt : q ^ 4 < 1 := pow_lt_one₀ hq.le hq1 (by norm_num)
  let C1 : ℝ := |2 * γSq - γSq * x ^ 2 * (1 - q)|
  let C2 : ℝ := γSq ^ 2
  have hs1 : Summable fun k : ℕ ↦ C1 * (q ^ 2) ^ k :=
    (summable_geometric_of_lt_one hq2 hq2_lt).mul_left C1
  have hs2 : Summable fun k : ℕ ↦ C2 * (q ^ 4) ^ k :=
    (summable_geometric_of_lt_one hq4 hq4_lt).mul_left C2
  refine (Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun k ↦ ?_) (hs1.add hs2)).of_norm
  rw [Real.norm_eq_abs, orthogPairFactor_sub_one]
  refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
  · rw [abs_mul, abs_of_nonneg (pow_nonneg hq.le _), pow_mul]
  · rw [abs_of_nonneg (mul_nonneg (sq_nonneg _) (pow_nonneg hq.le _)), pow_mul]

private lemma multipliable_orthogPairFactor {q : ℝ} (hq : 0 < q) (hq1 : q < 1)
    (γSq x : ℝ) :
    Multipliable (orthogPairFactor γSq x q) := by
  have hrew : orthogPairFactor γSq x q = fun k ↦ 1 + (orthogPairFactor γSq x q k - 1) := by
    ext k; ring
  rw [hrew]
  exact Real.multipliable_one_add_of_summable (summable_orthogPairFactor_sub_one hq hq1 γSq x)

private lemma hasProd_ofReal {f : ℕ → ℝ} (hf : Multipliable f) :
    HasProd (fun k : ℕ ↦ (f k : ℂ)) ((∏' k : ℕ, f k : ℝ) : ℂ) := by
  have ht := (Complex.continuous_ofReal.tendsto (∏' k : ℕ, f k)).comp hf.hasProd
  refine ht.congr fun s ↦ ?_
  simp [Complex.ofReal_prod]

private lemma orthogPairFactor_eq_complex_mul (γSq : ℝ) (θ : ℝ) {q : ℝ} (hq1 : q < 1) (k : ℕ) :
    (orthogPairFactor γSq (2 * Real.cos θ / Real.sqrt (1 - q)) q k : ℂ) =
      (1 - (γSq : ℂ) * Complex.exp (2 * (θ : ℂ) * Complex.I) * ((q : ℂ) ^ 2) ^ k) *
        (1 - (γSq : ℂ) * Complex.exp (-2 * (θ : ℂ) * Complex.I) * ((q : ℂ) ^ 2) ^ k) := by
  have h1q : 0 < 1 - q := sub_pos.mpr hq1
  have hsq : Real.sqrt (1 - q) ^ 2 = 1 - q := Real.sq_sqrt h1q.le
  have h1q_ne : (1 - (q : ℂ)) ≠ 0 := by exact_mod_cast h1q.ne'
  have hexp : Complex.exp (2 * (θ : ℂ) * Complex.I) *
      Complex.exp (-2 * (θ : ℂ) * Complex.I) = 1 := by
    rw [← Complex.exp_add, show 2 * (θ : ℂ) * Complex.I + -2 * (θ : ℂ) * Complex.I = 0 by ring,
      Complex.exp_zero]
  have hsum : Complex.exp (2 * (θ : ℂ) * Complex.I) +
      Complex.exp (-2 * (θ : ℂ) * Complex.I) = 2 * (Real.cos (2 * θ) : ℂ) := by
    rw [show -2 * (θ : ℂ) * Complex.I = ((-(2 * θ) : ℝ) : ℂ) * Complex.I by push_cast; ring,
      show 2 * (θ : ℂ) * Complex.I = ((2 * θ : ℝ) : ℂ) * Complex.I by push_cast; ring,
      Complex.exp_mul_I, Complex.exp_mul_I,
      ← Complex.ofReal_cos, ← Complex.ofReal_sin, ← Complex.ofReal_cos, ← Complex.ofReal_sin,
      Real.cos_neg, Real.sin_neg]
    push_cast; ring
  have hxsq : (((2 * Real.cos θ / Real.sqrt (1 - q) : ℝ) : ℂ)) ^ 2 * (1 - (q : ℂ)) =
      (2 : ℂ) + (2 : ℂ) * (Real.cos (2 * θ) : ℂ) := by
    have hc : (Real.cos (2 * θ) : ℂ) = 2 * (Real.cos θ : ℂ) ^ 2 - 1 := by
      exact_mod_cast Real.cos_two_mul θ
    rw [Complex.ofReal_div, div_pow, Complex.ofReal_mul, Complex.ofReal_ofNat, ← Complex.ofReal_pow,
      hsq, Complex.ofReal_sub, Complex.ofReal_one]
    field_simp [h1q_ne]
    rw [hc]; ring
  unfold orthogPairFactor
  simp only [Complex.ofReal_sub, Complex.ofReal_add, Complex.ofReal_mul, Complex.ofReal_pow,
    Complex.ofReal_one]
  rw [mul_assoc (γSq : ℂ), hxsq, ← pow_mul, mul_comm 2 k]
  calc (1 + (γSq : ℂ) * (q : ℂ) ^ (k * 2)) ^ 2 -
        (γSq : ℂ) * (2 + 2 * (Real.cos (2 * θ) : ℂ)) * (q : ℂ) ^ (k * 2)
      = 1 - (γSq : ℂ) * (2 * (Real.cos (2 * θ) : ℂ)) * (q : ℂ) ^ (k * 2) +
          (γSq : ℂ) ^ 2 * ((q : ℂ) ^ (k * 2)) ^ 2 := by ring
    _ = 1 - (γSq : ℂ) * (Complex.exp (2 * (θ : ℂ) * Complex.I) +
            Complex.exp (-2 * (θ : ℂ) * Complex.I)) * (q : ℂ) ^ (k * 2) +
          (γSq : ℂ) ^ 2 * (Complex.exp (2 * (θ : ℂ) * Complex.I) *
            Complex.exp (-2 * (θ : ℂ) * Complex.I)) * ((q : ℂ) ^ (k * 2)) ^ 2 := by
        rw [hsum, hexp]; ring
    _ = (1 - (γSq : ℂ) * Complex.exp (2 * (θ : ℂ) * Complex.I) * (q : ℂ) ^ (k * 2)) *
          (1 - (γSq : ℂ) * Complex.exp (-2 * (θ : ℂ) * Complex.I) * (q : ℂ) ^ (k * 2)) := by
        ring

private lemma orthogPairProd_eq_qPochhammerInf_mul (γSq : ℝ) (θ : ℝ) {q : ℝ}
    (hq : 0 < q) (hq1 : q < 1) :
    (orthogPairProd γSq (2 * Real.cos θ / Real.sqrt (1 - q)) q : ℂ) =
      TauCeti.qPochhammerInf ((γSq : ℂ) * Complex.exp (2 * (θ : ℂ) * Complex.I)) ((q : ℂ) ^ 2) *
        TauCeti.qPochhammerInf ((γSq : ℂ) * Complex.exp (-2 * (θ : ℂ) * Complex.I))
          ((q : ℂ) ^ 2) := by
  have hnormq : ‖(q : ℂ)‖ < 1 := by
    rw [Complex.norm_real, Real.norm_of_nonneg hq.le]; exact hq1
  have hnormq2 : ‖(q : ℂ) ^ 2‖ < 1 := by
    rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg _) hnormq two_ne_zero
  have hm := multipliable_orthogPairFactor hq hq1 γSq (2 * Real.cos θ / Real.sqrt (1 - q))
  have hmC := hasProd_ofReal hm
  have ht1 := TauCeti.tendsto_qPochhammer hnormq2
    ((γSq : ℂ) * Complex.exp (2 * (θ : ℂ) * Complex.I))
  have ht2 := TauCeti.tendsto_qPochhammer hnormq2
    ((γSq : ℂ) * Complex.exp (-2 * (θ : ℂ) * Complex.I))
  have hprod : Filter.Tendsto (fun N : ℕ ↦
      ∏ k ∈ Finset.range N, (orthogPairFactor γSq (2 * Real.cos θ / Real.sqrt (1 - q)) q k : ℂ))
      Filter.atTop (nhds
        (TauCeti.qPochhammerInf ((γSq : ℂ) * Complex.exp (2 * (θ : ℂ) * Complex.I))
            ((q : ℂ) ^ 2) *
          TauCeti.qPochhammerInf ((γSq : ℂ) * Complex.exp (-2 * (θ : ℂ) * Complex.I))
            ((q : ℂ) ^ 2))) := by
    refine (ht1.mul ht2).congr fun N ↦ ?_
    rw [TauCeti.qPochhammer_def, TauCeti.qPochhammer_def, ← Finset.prod_mul_distrib]
    exact Finset.prod_congr rfl fun k _ ↦ (orthogPairFactor_eq_complex_mul γSq θ hq1 k).symm
  rw [orthogPairProd]
  exact tendsto_nhds_unique hmC.tendsto_prod_nat hprod

private lemma orthogPairFactor_pos_of_mem_orthogInterval {q α x : ℝ} (h : IsValidParam q α)
    (hx : x ∈ orthogInterval q) (γSq : ℝ) (hγ : γSq = 1 ∨ γSq = q ∨ γSq = α) (k : ℕ) :
    0 < orthogPairFactor γSq x q k := by
  have hx4 : (1 - q) * x ^ 2 < 4 := (mem_orthogInterval_iff h.q_pos h.q_lt_one).mp hx
  have hqk0 : 0 < q ^ (2 * k) := pow_pos h.q_pos (2 * k)
  unfold orthogPairFactor
  rcases hγ with hγ1 | hγq | hγα
  · rw [hγ1]
    have hdiff : 0 < (4 - (1 - q) * x ^ 2) * q ^ (2 * k) :=
      mul_pos (sub_pos.mpr hx4) hqk0
    nlinarith [sq_nonneg (1 - q ^ (2 * k))]
  · rw [hγq]
    have hq0 : 0 < q * q ^ (2 * k) := mul_pos h.q_pos hqk0
    have hdiff : 0 < (4 - (1 - q) * x ^ 2) * (q * q ^ (2 * k)) :=
      mul_pos (sub_pos.mpr hx4) hq0
    nlinarith [sq_nonneg (1 - q * q ^ (2 * k))]
  · rw [hγα]
    rcases le_or_gt 0 α with hα0 | hα0
    · by_cases hαz : α = 0
      · subst hαz; simp
      · have hαpos : 0 < α := lt_of_le_of_ne hα0 (Ne.symm hαz)
        have haq : 0 < α * q ^ (2 * k) := mul_pos hαpos hqk0
        have hdiff : 0 < (4 - (1 - q) * x ^ 2) * (α * q ^ (2 * k)) :=
          mul_pos (sub_pos.mpr hx4) haq
        nlinarith [sq_nonneg (1 - α * q ^ (2 * k))]
    · have h1 : 0 < 1 + α * q ^ (2 * k) := h.one_add_alpha_mul_pow_pos (2 * k)
      have h2 : 0 ≤ -α * (x ^ 2 * (1 - q) * q ^ (2 * k)) :=
        mul_nonneg (by linarith) (mul_nonneg (mul_nonneg (sq_nonneg x) h.one_sub_q_pos.le) hqk0.le)
      nlinarith [sq_pos_of_pos h1]

private lemma orthogPairProd_pos_of_mem_orthogInterval {q α x : ℝ} (h : IsValidParam q α)
    (hx : x ∈ orthogInterval q) (γSq : ℝ) (hγ : γSq = 1 ∨ γSq = q ∨ γSq = α) :
    0 < orthogPairProd γSq x q := by
  have hsub := summable_orthogPairFactor_sub_one h.q_pos h.q_lt_one γSq x
  have hlog : Summable fun k : ℕ ↦ Real.log (orthogPairFactor γSq x q k) := by
    have heq : (fun k : ℕ ↦ Real.log (orthogPairFactor γSq x q k)) =
        fun k : ℕ ↦ Real.log (1 + (orthogPairFactor γSq x q k - 1)) := by
      ext k; ring_nf
    rw [heq]
    exact Real.summable_log_one_add_of_summable hsub
  rw [orthogPairProd, ← Real.rexp_tsum_eq_tprod
    (orthogPairFactor_pos_of_mem_orthogInterval h hx γSq hγ) hlog]
  exact Real.exp_pos _

/-- Strict positivity $\omega_{q,\alpha}(x) > 0$ on the open orthogonality interval
$\mathcal{I}_q = (-2/\sqrt{1-q}, 2/\sqrt{1-q})$ for $0 < q < 1$ and $-1 < \alpha < q$. -/
theorem orthogWeight_pos {q α x : ℝ} (h : IsValidParam q α) (hx : x ∈ orthogInterval q) :
    0 < orthogWeight q α x := by
  have hnormq : ‖q‖ < 1 := h.norm_q_lt_one
  have hq_inf : 0 < TauCeti.qPochhammerInf q q := by
    have hne := TauCeti.qPochhammerInf_ne_zero_of_norm_lt_one hnormq hnormq
    have hnn := ge_of_tendsto' (TauCeti.tendsto_qPochhammer hnormq q) fun m ↦
      (TauCeti.qPochhammer_pos h.q_lt_one h.q_pos.le h.q_lt_one.le m).le
    exact lt_of_le_of_ne hnn hne.symm
  have hα_inf : 0 < TauCeti.qPochhammerInf (-α) q := by
    have hnorma : ‖-α‖ < 1 := by simpa using h.norm_alpha_lt_one
    have hne := TauCeti.qPochhammerInf_ne_zero_of_norm_lt_one hnormq hnorma
    have hnn := ge_of_tendsto' (TauCeti.tendsto_qPochhammer hnormq (-α)) fun m ↦
      (TauCeti.qPochhammer_pos h.neg_alpha_lt_one h.q_pos.le h.q_lt_one.le m).le
    exact lt_of_le_of_ne hnn hne.symm
  have hsq : 0 < Real.sqrt ((1 - q) / (4 - (1 - q) * x ^ 2)) :=
    Real.sqrt_pos.mpr (div_pos h.one_sub_q_pos
      (four_sub_mul_sq_pos_of_mem_orthogInterval h.q_pos h.q_lt_one hx))
  have hp1 := orthogPairProd_pos_of_mem_orthogInterval h hx 1 (Or.inl rfl)
  have hpq := orthogPairProd_pos_of_mem_orthogInterval h hx q (Or.inr (Or.inl rfl))
  have hpα := orthogPairProd_pos_of_mem_orthogInterval h hx α (Or.inr (Or.inr rfl))
  unfold orthogWeight
  positivity

/-- Reduction of the orthogonality weight at $\alpha = 0$ to the continuous $q$-Hermite weight
(Eq. (304)): for $0 < q < 1$ and $\theta \in (0, \pi)$ with $x = \frac{2}{\sqrt{1-q}}\cos\theta$,
$$\omega_{q,0}(x) = \frac{\sqrt{1-q}}{\pi}\sin\theta \prod_{n=1}^\infty (1 - q^n)\,
\lVert 1 - q^n e^{2i\theta} \rVert^2.$$ -/
theorem orthogWeight_zero {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) {θ : ℝ}
    (hθ0 : 0 < θ) (hθπ : θ < Real.pi) :
    orthogWeight q 0 (2 * Real.cos θ / Real.sqrt (1 - q)) =
      (Real.sqrt (1 - q) / Real.pi) * Real.sin θ *
        (TauCeti.qPochhammerInf q q *
          (∏' n : ℕ, ‖1 - (q : ℂ) ^ (n + 1) * Complex.exp (2 * (θ : ℂ) * Complex.I)‖ ^ 2)) := by
  have h1q : 0 < 1 - q := sub_pos.mpr hq1
  have hsin : 0 < Real.sin θ := Real.sin_pos_of_pos_of_lt_pi hθ0 hθπ
  have hnormq : ‖(q : ℂ)‖ < 1 := by
    rw [Complex.norm_real, Real.norm_of_nonneg hq0.le]; exact hq1
  have hsq_x : 4 - (1 - q) * (2 * Real.cos θ / Real.sqrt (1 - q)) ^ 2 = 4 * Real.sin θ ^ 2 := by
    rw [div_pow, Real.sq_sqrt h1q.le]
    have h1q_ne : 1 - q ≠ 0 := h1q.ne'
    field_simp [h1q_ne]
    nlinarith [Real.sin_sq_add_cos_sq θ]
  have hsqrt_x : Real.sqrt ((1 - q) / (4 - (1 - q) * (2 * Real.cos θ / Real.sqrt (1 - q)) ^ 2)) =
      Real.sqrt (1 - q) / (2 * Real.sin θ) := by
    rw [hsq_x, Real.sqrt_div h1q.le,
      show 4 * Real.sin θ ^ 2 = (2 * Real.sin θ) ^ 2 by ring,
      Real.sqrt_sq (by positivity)]
  have hprod0 : orthogPairProd 0 (2 * Real.cos θ / Real.sqrt (1 - q)) q = 1 := by
    unfold orthogPairProd orthogPairFactor
    simp
  have hprod1q :
      ((orthogPairProd 1 (2 * Real.cos θ / Real.sqrt (1 - q)) q : ℝ) : ℂ) *
        ((orthogPairProd q (2 * Real.cos θ / Real.sqrt (1 - q)) q : ℝ) : ℂ) =
        TauCeti.qPochhammerInf (Complex.exp (2 * (θ : ℂ) * Complex.I)) (q : ℂ) *
          TauCeti.qPochhammerInf (Complex.exp (-2 * (θ : ℂ) * Complex.I)) (q : ℂ) := by
    rw [orthogPairProd_eq_qPochhammerInf_mul 1 θ hq0 hq1,
      orthogPairProd_eq_qPochhammerInf_mul q θ hq0 hq1]
    simp only [Complex.ofReal_one, one_mul]
    have he1 := QCalculus.qPochhammerInf_eq_mul_even_odd
      (Complex.exp (2 * (θ : ℂ) * Complex.I)) hnormq
    have he2 := QCalculus.qPochhammerInf_eq_mul_even_odd
      (Complex.exp (-2 * (θ : ℂ) * Complex.I)) hnormq
    rw [he1, he2]
    ring
  have hshift1 : TauCeti.qPochhammerInf (Complex.exp (2 * (θ : ℂ) * Complex.I)) (q : ℂ) =
      (1 - Complex.exp (2 * (θ : ℂ) * Complex.I)) *
        TauCeti.qPochhammerInf (Complex.exp (2 * (θ : ℂ) * Complex.I) * (q : ℂ)) (q : ℂ) :=
    TauCeti.qPochhammerInf_eq_mul_shift hnormq _
  have hshift2 : TauCeti.qPochhammerInf (Complex.exp (-2 * (θ : ℂ) * Complex.I)) (q : ℂ) =
      (1 - Complex.exp (-2 * (θ : ℂ) * Complex.I)) *
        TauCeti.qPochhammerInf (Complex.exp (-2 * (θ : ℂ) * Complex.I) * (q : ℂ)) (q : ℂ) :=
    TauCeti.qPochhammerInf_eq_mul_shift hnormq _
  have hsin_prod : (1 - Complex.exp (2 * (θ : ℂ) * Complex.I)) *
      (1 - Complex.exp (-2 * (θ : ℂ) * Complex.I)) = ((4 * Real.sin θ ^ 2 : ℝ) : ℂ) := by
    have hexp : Complex.exp (2 * (θ : ℂ) * Complex.I) *
        Complex.exp (-2 * (θ : ℂ) * Complex.I) = 1 := by
      rw [← Complex.exp_add, show 2 * (θ : ℂ) * Complex.I + -2 * (θ : ℂ) * Complex.I = 0 by ring,
        Complex.exp_zero]
    have hsum : Complex.exp (2 * (θ : ℂ) * Complex.I) +
        Complex.exp (-2 * (θ : ℂ) * Complex.I) = 2 * (Real.cos (2 * θ) : ℂ) := by
      rw [show -2 * (θ : ℂ) * Complex.I = ((-(2 * θ) : ℝ) : ℂ) * Complex.I by push_cast; ring,
        show 2 * (θ : ℂ) * Complex.I = ((2 * θ : ℝ) : ℂ) * Complex.I by push_cast; ring,
        Complex.exp_mul_I, Complex.exp_mul_I,
        ← Complex.ofReal_cos, ← Complex.ofReal_sin, ← Complex.ofReal_cos, ← Complex.ofReal_sin,
        Real.cos_neg, Real.sin_neg]
      push_cast; ring
    have hcos2 : 2 - 2 * (Real.cos (2 * θ) : ℂ) = ((4 * Real.sin θ ^ 2 : ℝ) : ℂ) := by
      have hr : Real.cos (2 * θ) = 1 - 2 * Real.sin θ ^ 2 := by
        linarith [Real.cos_two_mul θ, Real.sin_sq_add_cos_sq θ]
      have hc : (Real.cos (2 * θ) : ℂ) = 1 - 2 * (Real.sin θ : ℂ) ^ 2 := by exact_mod_cast hr
      have h4 : ((4 * Real.sin θ ^ 2 : ℝ) : ℂ) = 4 * (Real.sin θ : ℂ) ^ 2 := by
        rw [Complex.ofReal_mul, Complex.ofReal_pow, Complex.ofReal_ofNat]
      rw [h4]
      linear_combination -2 * hc
    calc (1 - Complex.exp (2 * (θ : ℂ) * Complex.I)) *
          (1 - Complex.exp (-2 * (θ : ℂ) * Complex.I))
        = 1 - (Complex.exp (2 * (θ : ℂ) * Complex.I) +
            Complex.exp (-2 * (θ : ℂ) * Complex.I)) +
          Complex.exp (2 * (θ : ℂ) * Complex.I) * Complex.exp (-2 * (θ : ℂ) * Complex.I) := by ring
      _ = 2 - 2 * (Real.cos (2 * θ) : ℂ) := by rw [hsum, hexp]; ring
      _ = ((4 * Real.sin θ ^ 2 : ℝ) : ℂ) := hcos2
  have htail_prod :
      TauCeti.qPochhammerInf (Complex.exp (2 * (θ : ℂ) * Complex.I) * (q : ℂ)) (q : ℂ) *
        TauCeti.qPochhammerInf (Complex.exp (-2 * (θ : ℂ) * Complex.I) * (q : ℂ)) (q : ℂ) =
      ((∏' n : ℕ,
        ‖1 - (q : ℂ) ^ (n + 1) * Complex.exp (2 * (θ : ℂ) * Complex.I)‖ ^ 2 : ℝ) : ℂ) := by
    have ht1 := TauCeti.tendsto_qPochhammer hnormq
      (Complex.exp (2 * (θ : ℂ) * Complex.I) * (q : ℂ))
    have ht2 := TauCeti.tendsto_qPochhammer hnormq
      (Complex.exp (-2 * (θ : ℂ) * Complex.I) * (q : ℂ))
    have hnorm_eq : ∀ n : ℕ,
        (1 - Complex.exp (2 * (θ : ℂ) * Complex.I) * (q : ℂ) * (q : ℂ) ^ n) *
          (1 - Complex.exp (-2 * (θ : ℂ) * Complex.I) * (q : ℂ) * (q : ℂ) ^ n) =
        ((‖1 - (q : ℂ) ^ (n + 1) * Complex.exp (2 * (θ : ℂ) * Complex.I)‖ ^ 2 : ℝ) : ℂ) := by
      intro n
      have hconj : starRingEnd ℂ (1 - (q : ℂ) ^ (n + 1) * Complex.exp (2 * (θ : ℂ) * Complex.I)) =
          1 - Complex.exp (-2 * (θ : ℂ) * Complex.I) * (q : ℂ) * (q : ℂ) ^ n := by
        rw [map_sub, map_one, map_mul, map_pow, Complex.conj_ofReal, ← Complex.exp_conj,
          map_mul, map_mul, map_ofNat, Complex.conj_ofReal, Complex.conj_I, pow_succ']
        ring
      rw [← Complex.normSq_eq_norm_sq, Complex.normSq_eq_conj_mul_self, hconj, pow_succ']
      ring
    have hm_real : Multipliable fun n : ℕ ↦
        ‖1 - (q : ℂ) ^ (n + 1) * Complex.exp (2 * (θ : ℂ) * Complex.I)‖ ^ 2 := by
      have hrew :
          (fun n : ℕ ↦ ‖1 - (q : ℂ) ^ (n + 1) * Complex.exp (2 * (θ : ℂ) * Complex.I)‖ ^ 2) =
          fun n : ℕ ↦
            1 + (‖1 - (q : ℂ) ^ (n + 1) * Complex.exp (2 * (θ : ℂ) * Complex.I)‖ ^ 2 - 1) := by
        ext n; ring
      rw [hrew]
      refine Real.multipliable_one_add_of_summable ?_
      have hs := (summable_geometric_of_lt_one hq0.le hq1).mul_left (4 * q)
      refine (Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun n ↦ ?_) hs).of_norm
      rw [Real.norm_eq_abs, ← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
      have h4q : 4 * q * q ^ n = 4 * q ^ (n + 1) := by rw [pow_succ']; ring
      rw [h4q]
      set z : ℂ := (q : ℂ) ^ (n + 1) * Complex.exp (2 * (θ : ℂ) * Complex.I)
      have hz_norm : ‖z‖ = q ^ (n + 1) := by
        dsimp only [z]
        rw [norm_mul, norm_pow, Complex.norm_real, Real.norm_of_nonneg hq0.le,
          show 2 * (θ : ℂ) * Complex.I = ((2 * θ : ℝ) : ℂ) * Complex.I by push_cast; ring,
          Complex.norm_exp_ofReal_mul_I, mul_one]
      have hre : |z.re| ≤ q ^ (n + 1) := hz_norm ▸ Complex.abs_re_le_norm z
      have him : |z.im| ≤ q ^ (n + 1) := hz_norm ▸ Complex.abs_im_le_norm z
      have hq_le : q ^ (n + 1) ≤ 1 := pow_le_one₀ hq0.le hq1.le
      have hre2 : z.re ^ 2 ≤ q ^ (n + 1) := by nlinarith [sq_abs z.re, abs_nonneg z.re]
      have him2 : z.im ^ 2 ≤ q ^ (n + 1) := by nlinarith [sq_abs z.im, abs_nonneg z.im]
      simp only [Complex.sub_re, Complex.one_re, Complex.sub_im, Complex.one_im, zero_sub]
      rw [abs_le]
      constructor <;> nlinarith [abs_le.mp hre]
    have hmC := hasProd_ofReal hm_real
    have hlim : Filter.Tendsto (fun N : ℕ ↦
        ∏ n ∈ Finset.range N,
          ((‖1 - (q : ℂ) ^ (n + 1) * Complex.exp (2 * (θ : ℂ) * Complex.I)‖ ^ 2 : ℝ) : ℂ))
        Filter.atTop (nhds
          (TauCeti.qPochhammerInf (Complex.exp (2 * (θ : ℂ) * Complex.I) * (q : ℂ)) (q : ℂ) *
            TauCeti.qPochhammerInf
              (Complex.exp (-2 * (θ : ℂ) * Complex.I) * (q : ℂ)) (q : ℂ))) := by
      refine (ht1.mul ht2).congr fun N ↦ ?_
      rw [TauCeti.qPochhammer_def, TauCeti.qPochhammer_def, ← Finset.prod_mul_distrib]
      exact Finset.prod_congr rfl fun n _ ↦ hnorm_eq n
    exact tendsto_nhds_unique hlim hmC.tendsto_prod_nat
  have hreal_prod :
      orthogPairProd 1 (2 * Real.cos θ / Real.sqrt (1 - q)) q *
        orthogPairProd q (2 * Real.cos θ / Real.sqrt (1 - q)) q =
      4 * Real.sin θ ^ 2 *
        ∏' n : ℕ, ‖1 - (q : ℂ) ^ (n + 1) * Complex.exp (2 * (θ : ℂ) * Complex.I)‖ ^ 2 := by
    apply Complex.ofReal_injective
    rw [Complex.ofReal_mul, hprod1q, hshift1, hshift2]
    calc (1 - Complex.exp (2 * (θ : ℂ) * Complex.I)) *
          TauCeti.qPochhammerInf (Complex.exp (2 * (θ : ℂ) * Complex.I) * (q : ℂ)) (q : ℂ) *
          ((1 - Complex.exp (-2 * (θ : ℂ) * Complex.I)) *
            TauCeti.qPochhammerInf (Complex.exp (-2 * (θ : ℂ) * Complex.I) * (q : ℂ)) (q : ℂ))
        = ((1 - Complex.exp (2 * (θ : ℂ) * Complex.I)) *
            (1 - Complex.exp (-2 * (θ : ℂ) * Complex.I))) *
          (TauCeti.qPochhammerInf (Complex.exp (2 * (θ : ℂ) * Complex.I) * (q : ℂ)) (q : ℂ) *
            TauCeti.qPochhammerInf (Complex.exp (-2 * (θ : ℂ) * Complex.I) * (q : ℂ)) (q : ℂ)) := by
          ring
      _ = ((4 * Real.sin θ ^ 2 : ℝ) : ℂ) *
            ((∏' n : ℕ,
              ‖1 - (q : ℂ) ^ (n + 1) * Complex.exp (2 * (θ : ℂ) * Complex.I)‖ ^ 2 : ℝ) : ℂ) := by
          rw [hsin_prod, htail_prod]
      _ = _ := by push_cast; ring
  unfold orthogWeight
  rw [neg_zero, TauCeti.qPochhammerInf_zero_left, mul_one, hsqrt_x, hprod0, div_one, hreal_prod]
  field_simp [Real.pi_ne_zero, hsin.ne']
  ring

end OrthogWeight

/-! ### Trigonometric change of variables on $\mathcal{I}_q$ -/

section TrigBridge

/-- The trigonometric parameterization $x(\theta) = \frac{2\cos\theta}{\sqrt{1-q}}$ of
$\mathcal{I}_q$. -/
noncomputable def xOfTheta (q θ : ℝ) : ℝ :=
  2 * Real.cos θ / Real.sqrt (1 - q)

/-- Definitional unfolding of `xOfTheta`. -/
theorem xOfTheta_def (q θ : ℝ) :
    xOfTheta q θ = 2 * Real.cos θ / Real.sqrt (1 - q) := rfl

/-- The trigonometric Askey--Wilson weight factor
$\frac{(q, e^{2i\theta}, e^{-2i\theta}; q)_\infty}
{(\alpha e^{2i\theta}, \alpha e^{-2i\theta}; q^2)_\infty}$. -/
noncomputable def trigAskeyWilsonRatio (q α : ℝ) (θ : ℝ) : ℂ :=
  (TauCeti.qPochhammerInf (q : ℂ) (q : ℂ) *
      TauCeti.qPochhammerInf (Complex.exp (2 * (θ : ℂ) * Complex.I)) (q : ℂ) *
      TauCeti.qPochhammerInf (Complex.exp (-2 * (θ : ℂ) * Complex.I)) (q : ℂ)) /
    (TauCeti.qPochhammerInf ((α : ℂ) * Complex.exp (2 * (θ : ℂ) * Complex.I)) ((q : ℂ) ^ 2) *
      TauCeti.qPochhammerInf ((α : ℂ) * Complex.exp (-2 * (θ : ℂ) * Complex.I)) ((q : ℂ) ^ 2))

/-- Definitional unfolding of `trigAskeyWilsonRatio`. -/
theorem trigAskeyWilsonRatio_def (q α : ℝ) (θ : ℝ) :
    trigAskeyWilsonRatio q α θ =
      (TauCeti.qPochhammerInf (q : ℂ) (q : ℂ) *
          TauCeti.qPochhammerInf (Complex.exp (2 * (θ : ℂ) * Complex.I)) (q : ℂ) *
          TauCeti.qPochhammerInf (Complex.exp (-2 * (θ : ℂ) * Complex.I)) (q : ℂ)) /
        (TauCeti.qPochhammerInf ((α : ℂ) * Complex.exp (2 * (θ : ℂ) * Complex.I)) ((q : ℂ) ^ 2) *
          TauCeti.qPochhammerInf
            ((α : ℂ) * Complex.exp (-2 * (θ : ℂ) * Complex.I)) ((q : ℂ) ^ 2)) := rfl

/-- Continuity of $z \mapsto (z; q)_\infty$ for $\lVert q \rVert < 1$. -/
theorem continuous_qPochhammerInf_left {q : ℂ} (hq : ‖q‖ < 1) :
    Continuous fun z : ℂ ↦ TauCeti.qPochhammerInf z q := by
  rw [continuous_iff_continuousAt]
  intro z₀
  let R : ℝ := ‖z₀‖ + 1
  have hR_pos : 0 < R := by dsimp only [R]; positivity
  obtain ⟨c, hc_pos, hc_le⟩ : ∃ c : ℝ, 0 < c ∧ ∀ k : ℕ, c ≤ ‖TauCeti.qPochhammer q q k‖ := by
    have hinf_ne := TauCeti.qPochhammerInf_ne_zero_of_norm_lt_one hq hq
    have hlim : Filter.Tendsto (fun k : ℕ ↦ ‖TauCeti.qPochhammer q q k‖) Filter.atTop
        (nhds ‖TauCeti.qPochhammerInf q q‖) :=
      (TauCeti.tendsto_qPochhammer hq q).norm
    obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp hlim (‖TauCeti.qPochhammerInf q q‖ / 2)
      (half_pos (norm_pos_iff.mpr hinf_ne))
    let s := (Finset.range (N + 1)).image (fun k ↦ ‖TauCeti.qPochhammer q q k‖)
    have hs_ne : s.Nonempty := ⟨‖TauCeti.qPochhammer q q 0‖,
      Finset.mem_image.mpr ⟨0, Finset.mem_range.mpr (Nat.zero_lt_succ N), rfl⟩⟩
    refine ⟨min (‖TauCeti.qPochhammerInf q q‖ / 2) (s.min' hs_ne), ?_, ?_⟩
    · refine lt_min (half_pos (norm_pos_iff.mpr hinf_ne)) ?_
      rw [Finset.lt_min'_iff]
      intro y hy
      obtain ⟨k, _, rfl⟩ := Finset.mem_image.mp hy
      exact norm_pos_iff.mpr (QCalculus.qPochhammer_self_ne_zero_of_norm_lt_one hq k)
    · intro k
      by_cases hk : k ≤ N
      · exact (min_le_right _ _).trans (Finset.min'_le _ _
          (Finset.mem_image.mpr ⟨k, Finset.mem_range.mpr (Nat.lt_succ_of_le hk), rfl⟩))
      · have hdist := hN k (by omega)
        rw [Real.dist_eq, abs_lt] at hdist
        exact (min_le_left _ _).trans (by linarith)
  have hu : TendstoUniformlyOn
      (fun N : ℕ ↦ fun z : ℂ ↦
        ∑ k ∈ Finset.range N, (-1 : ℂ) ^ k * q ^ (k.choose 2) * z ^ k / TauCeti.qPochhammer q q k)
      (fun z : ℂ ↦ TauCeti.qPochhammerInf z q)
      Filter.atTop (Metric.ball z₀ 1) := by
    have hm : Summable fun k : ℕ ↦ ‖q‖ ^ k.choose 2 * R ^ k / c := by
      have ht := (tendsto_pow_atTop_nhds_zero_of_lt_one (norm_nonneg q) hq).mul_const R
      rw [zero_mul] at ht
      obtain ⟨M, hM⟩ := Metric.tendsto_atTop.mp ht (1 / 2 : ℝ) (by norm_num)
      have hM_le : ‖q‖ ^ M * R ≤ 1 / 2 := by
        have := hM M le_rfl
        rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)] at this
        exact this.le
      rw [← summable_nat_add_iff (2 * M + 1)]
      refine Summable.of_nonneg_of_le (fun _ ↦ by positivity) (fun n ↦ ?_)
        (((summable_geometric_of_lt_one (by norm_num)
          (by norm_num : (1 / 2 : ℝ) < 1)).comp_injective
            (add_left_injective (2 * M + 1))).div_const c)
      refine div_le_div_of_nonneg_right ?_ hc_pos.le
      have hch : M * (n + (2 * M + 1)) ≤ (n + (2 * M + 1)).choose 2 := by
        rw [Nat.choose_two_right]
        have hsub : n + (2 * M + 1) - 1 = n + 2 * M := by omega
        rw [hsub]
        have h1 : 2 * (M * (n + (2 * M + 1))) ≤ (n + (2 * M + 1)) * (n + 2 * M) := by nlinarith
        have h2 : 2 * ((n + (2 * M + 1)) * (n + 2 * M) / 2) = (n + (2 * M + 1)) * (n + 2 * M) :=
          Nat.mul_div_cancel' (Nat.even_mul_pred_self (n + (2 * M + 1))).two_dvd
        omega
      calc ‖q‖ ^ (n + (2 * M + 1)).choose 2 * R ^ (n + (2 * M + 1))
          ≤ ‖q‖ ^ (M * (n + (2 * M + 1))) * R ^ (n + (2 * M + 1)) :=
            mul_le_mul_of_nonneg_right (pow_le_pow_of_le_one (norm_nonneg q) hq.le hch)
              (pow_nonneg hR_pos.le _)
        _ = (‖q‖ ^ M * R) ^ (n + (2 * M + 1)) := by rw [pow_mul, mul_pow]
        _ ≤ (1 / 2 : ℝ) ^ (n + (2 * M + 1)) :=
            pow_le_pow_left₀ (by positivity) hM_le _
    have htsum_eq :
        (fun z : ℂ ↦
          ∑' k : ℕ, (-1 : ℂ) ^ k * q ^ (k.choose 2) * z ^ k / TauCeti.qPochhammer q q k) =
        fun z : ℂ ↦ TauCeti.qPochhammerInf z q :=
      funext fun z ↦ (QCalculus.hasSum_euler_qPochhammerInf hq z).tsum_eq
    rw [← htsum_eq]
    refine tendstoUniformlyOn_tsum_nat hm fun k z hz ↦ ?_
    have hz_norm : ‖z‖ ≤ R := by
      have hdist : ‖z - z₀‖ < 1 := by simpa [dist_eq_norm] using hz
      have htri : ‖z‖ ≤ ‖z₀‖ + ‖z - z₀‖ := norm_le_insert' z z₀
      dsimp only [R]; linarith
    rw [norm_div, norm_mul, norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul,
      norm_pow, norm_pow]
    exact div_le_div₀ (by positivity)
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg z) hz_norm k)
        (pow_nonneg (norm_nonneg q) _))
      hc_pos (hc_le k)
  have hcontN : ∀ N : ℕ, Continuous fun z : ℂ ↦
      ∑ k ∈ Finset.range N,
        (-1 : ℂ) ^ k * q ^ (k.choose 2) * z ^ k / TauCeti.qPochhammer q q k := by
    intro N
    induction N with
    | zero => simp only [Finset.range_zero, Finset.sum_empty]; exact continuous_const
    | succ N ih =>
      simp only [Finset.sum_range_succ]
      exact ih.add (by fun_prop)
  exact (hu.continuousOn
    (Filter.Frequently.of_forall fun N ↦ (hcontN N).continuousOn)).continuousAt
      (Metric.ball_mem_nhds z₀ zero_lt_one)

/-- Continuity of `trigAskeyWilsonRatio q α`. -/
theorem continuous_trigAskeyWilsonRatio {q α : ℝ} (h : IsValidParam q α) :
    Continuous (trigAskeyWilsonRatio q α) := by
  have hnormq : ‖(q : ℂ)‖ < 1 := by
    rw [Complex.norm_real, Real.norm_of_nonneg h.q_pos.le]; exact h.q_lt_one
  have hnormq2 : ‖(q : ℂ) ^ 2‖ < 1 := by
    rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg _) hnormq two_ne_zero
  unfold trigAskeyWilsonRatio
  refine Continuous.div ?_ ?_ fun θ ↦ ?_
  · exact ((continuous_const.mul ((continuous_qPochhammerInf_left hnormq).comp
      (Complex.continuous_exp.comp (by fun_prop)))).mul
      ((continuous_qPochhammerInf_left hnormq).comp (Complex.continuous_exp.comp (by fun_prop))))
  · exact (((continuous_qPochhammerInf_left hnormq2).comp
      (continuous_const.mul (Complex.continuous_exp.comp (by fun_prop)))).mul
      ((continuous_qPochhammerInf_left hnormq2).comp
        (continuous_const.mul (Complex.continuous_exp.comp (by fun_prop)))))
  · refine mul_ne_zero ?_ ?_
    · refine TauCeti.qPochhammerInf_ne_zero_of_norm_lt_one hnormq2 ?_
      rw [norm_mul, Complex.norm_real,
        show 2 * (θ : ℂ) * Complex.I = ((2 * θ : ℝ) : ℂ) * Complex.I by push_cast; ring,
        Complex.norm_exp_ofReal_mul_I, mul_one]
      exact h.norm_alpha_lt_one
    · refine TauCeti.qPochhammerInf_ne_zero_of_norm_lt_one hnormq2 ?_
      rw [norm_mul, Complex.norm_real,
        show -2 * (θ : ℂ) * Complex.I = ((-2 * θ : ℝ) : ℂ) * Complex.I by push_cast; ring,
        Complex.norm_exp_ofReal_mul_I, mul_one]
      exact h.norm_alpha_lt_one

private lemma orthogWeight_mul_jacobi_eq_re {q α : ℝ} (h : IsValidParam q α) {θ : ℝ}
    (hθ0 : 0 < θ) (hθπ : θ < Real.pi) :
    ((orthogWeight q α (xOfTheta q θ) * (2 * Real.sin θ / Real.sqrt (1 - q)) : ℝ) : ℂ) =
      (((TauCeti.qPochhammerInf (-α) q : ℝ) : ℂ) / (2 * Real.pi)) *
        trigAskeyWilsonRatio q α θ := by
  have h1q : 0 < 1 - q := h.one_sub_q_pos
  have hsin : 0 < Real.sin θ := Real.sin_pos_of_pos_of_lt_pi hθ0 hθπ
  have hnormq : ‖(q : ℂ)‖ < 1 := by
    rw [Complex.norm_real, Real.norm_of_nonneg h.q_pos.le]; exact h.q_lt_one
  have hsq_x : 4 - (1 - q) * (xOfTheta q θ) ^ 2 = 4 * Real.sin θ ^ 2 := by
    unfold xOfTheta
    rw [div_pow, Real.sq_sqrt h1q.le]
    have h1q_ne : 1 - q ≠ 0 := h1q.ne'
    field_simp [h1q_ne]
    nlinarith [Real.sin_sq_add_cos_sq θ]
  have hsqrt_x : Real.sqrt ((1 - q) / (4 - (1 - q) * (xOfTheta q θ) ^ 2)) =
      Real.sqrt (1 - q) / (2 * Real.sin θ) := by
    rw [hsq_x, Real.sqrt_div h1q.le,
      show 4 * Real.sin θ ^ 2 = (2 * Real.sin θ) ^ 2 by ring,
      Real.sqrt_sq (by positivity)]
  have hprod1q :
      ((orthogPairProd 1 (xOfTheta q θ) q : ℝ) : ℂ) *
        ((orthogPairProd q (xOfTheta q θ) q : ℝ) : ℂ) =
        TauCeti.qPochhammerInf (Complex.exp (2 * (θ : ℂ) * Complex.I)) (q : ℂ) *
          TauCeti.qPochhammerInf (Complex.exp (-2 * (θ : ℂ) * Complex.I)) (q : ℂ) := by
    unfold xOfTheta
    rw [orthogPairProd_eq_qPochhammerInf_mul 1 θ h.q_pos h.q_lt_one,
      orthogPairProd_eq_qPochhammerInf_mul q θ h.q_pos h.q_lt_one]
    simp only [Complex.ofReal_one, one_mul]
    rw [QCalculus.qPochhammerInf_eq_mul_even_odd (Complex.exp (2 * (θ : ℂ) * Complex.I)) hnormq,
      QCalculus.qPochhammerInf_eq_mul_even_odd (Complex.exp (-2 * (θ : ℂ) * Complex.I)) hnormq]
    ring
  have hprodα : ((orthogPairProd α (xOfTheta q θ) q : ℝ) : ℂ) =
      TauCeti.qPochhammerInf ((α : ℂ) * Complex.exp (2 * (θ : ℂ) * Complex.I)) ((q : ℂ) ^ 2) *
        TauCeti.qPochhammerInf ((α : ℂ) * Complex.exp (-2 * (θ : ℂ) * Complex.I)) ((q : ℂ) ^ 2) :=
    orthogPairProd_eq_qPochhammerInf_mul α θ h.q_pos h.q_lt_one
  have hcancel : Real.sqrt ((1 - q) / (4 - (1 - q) * (xOfTheta q θ) ^ 2)) *
      (2 * Real.sin θ / Real.sqrt (1 - q)) = 1 := by
    rw [hsqrt_x]
    field_simp [hsin.ne', (Real.sqrt_pos.mpr h1q).ne']
  have hstep : orthogWeight q α (xOfTheta q θ) * (2 * Real.sin θ / Real.sqrt (1 - q)) =
      (TauCeti.qPochhammerInf (-α) q / (2 * Real.pi)) *
        (TauCeti.qPochhammerInf q q *
          (orthogPairProd 1 (xOfTheta q θ) q * orthogPairProd q (xOfTheta q θ) q /
            orthogPairProd α (xOfTheta q θ) q)) := by
    unfold orthogWeight
    calc (TauCeti.qPochhammerInf q q * TauCeti.qPochhammerInf (-α) q / (2 * Real.pi)) *
          Real.sqrt ((1 - q) / (4 - (1 - q) * (xOfTheta q θ) ^ 2)) *
          (orthogPairProd 1 (xOfTheta q θ) q * orthogPairProd q (xOfTheta q θ) q /
            orthogPairProd α (xOfTheta q θ) q) *
          (2 * Real.sin θ / Real.sqrt (1 - q))
        = (TauCeti.qPochhammerInf (-α) q / (2 * Real.pi)) *
            (TauCeti.qPochhammerInf q q *
              (orthogPairProd 1 (xOfTheta q θ) q * orthogPairProd q (xOfTheta q θ) q /
                orthogPairProd α (xOfTheta q θ) q)) *
            (Real.sqrt ((1 - q) / (4 - (1 - q) * (xOfTheta q θ) ^ 2)) *
              (2 * Real.sin θ / Real.sqrt (1 - q))) := by ring
      _ = _ := by rw [hcancel, mul_one]
  have hcast_q : ((TauCeti.qPochhammerInf q q : ℝ) : ℂ) =
      TauCeti.qPochhammerInf (q : ℂ) (q : ℂ) := by
    have ht : Filter.Tendsto (fun N : ℕ ↦ TauCeti.qPochhammer (q : ℂ) (q : ℂ) N)
        Filter.atTop (nhds ((TauCeti.qPochhammerInf q q : ℝ) : ℂ)) :=
      ((Complex.continuous_ofReal.tendsto _).comp
        (TauCeti.tendsto_qPochhammer h.norm_q_lt_one q)).congr fun N ↦ by
        simp [TauCeti.qPochhammer_def]
    exact tendsto_nhds_unique ht (TauCeti.tendsto_qPochhammer hnormq (q : ℂ))
  rw [hstep, Complex.ofReal_mul, Complex.ofReal_mul, Complex.ofReal_div, Complex.ofReal_mul,
    Complex.ofReal_div, Complex.ofReal_mul, Complex.ofReal_ofNat, hprod1q, hprodα, hcast_q]
  unfold trigAskeyWilsonRatio
  ring

private lemma xOfTheta_image_Ioo {q : ℝ} (hq : 0 < q) (hq1 : q < 1) :
    xOfTheta q '' Set.Ioo 0 Real.pi = orthogInterval q := by
  ext x
  simp only [Set.mem_image, Set.mem_Ioo]
  constructor
  · rintro ⟨θ, ⟨hθ0, hθπ⟩, rfl⟩
    rw [mem_orthogInterval_iff hq hq1]
    unfold xOfTheta
    have h1q : 0 < 1 - q := sub_pos.mpr hq1
    rw [div_pow, Real.sq_sqrt h1q.le, mul_div_cancel₀ _ h1q.ne']
    have hsin : 0 < Real.sin θ := Real.sin_pos_of_pos_of_lt_pi hθ0 hθπ
    nlinarith [Real.sin_sq_add_cos_sq θ, sq_pos_of_pos hsin]
  · intro hx
    rw [mem_orthogInterval_iff hq hq1] at hx
    have h1q : 0 < 1 - q := sub_pos.mpr hq1
    have hs : 0 < Real.sqrt (1 - q) := Real.sqrt_pos.mpr h1q
    let u : ℝ := x * Real.sqrt (1 - q) / 2
    have hu_sq : u ^ 2 < 1 := by
      dsimp only [u]
      rw [div_pow, mul_pow, Real.sq_sqrt h1q.le]
      linarith
    have hu_lt : u < 1 := by nlinarith [sq_nonneg (u - 1)]
    have hu_gt : -1 < u := by nlinarith [sq_nonneg (u + 1)]
    refine ⟨Real.arccos u, ⟨Real.arccos_pos.mpr hu_lt, Real.arccos_lt_pi.mpr hu_gt⟩, ?_⟩
    unfold xOfTheta
    rw [Real.cos_arccos hu_gt.le hu_lt.le]
    dsimp only [u]
    field_simp [hs.ne']

/-- Integrability of $\omega_{q,\alpha}$ on $\mathcal{I}_q$. -/
theorem integrableOn_orthogWeight {q α : ℝ} (h : IsValidParam q α) :
    IntegrableOn (orthogWeight q α) (orthogInterval q) := by
  rw [← xOfTheta_image_Ioo h.q_pos h.q_lt_one]
  refine (MeasureTheory.integrableOn_image_iff_integrableOn_abs_deriv_smul measurableSet_Ioo
    (fun θ _ ↦ by
      have hd : HasDerivAt (xOfTheta q) (-2 * Real.sin θ / Real.sqrt (1 - q)) θ := by
        unfold xOfTheta
        convert ((Real.hasDerivAt_cos θ).const_mul 2).div_const (Real.sqrt (1 - q)) using 1
        ring
      exact hd.hasDerivWithinAt)
    (fun θ₁ hθ₁ θ₂ hθ₂ heq ↦ by
      unfold xOfTheta at heq
      have hs : Real.sqrt (1 - q) ≠ 0 := (Real.sqrt_pos.mpr h.one_sub_q_pos).ne'
      have hcos : Real.cos θ₁ = Real.cos θ₂ := by
        have := congrArg (· * Real.sqrt (1 - q) / 2) heq
        simpa [hs] using this
      exact Real.injOn_cos (Set.Ioo_subset_Icc_self hθ₁) (Set.Ioo_subset_Icc_self hθ₂) hcos)
    (orthogWeight q α)).mpr ?_
  let g : ℝ → ℝ := fun θ ↦
    ((((TauCeti.qPochhammerInf (-α) q : ℝ) : ℂ) / (2 * Real.pi)) *
      trigAskeyWilsonRatio q α θ).re
  have hg_cont : Continuous g :=
    Complex.continuous_re.comp (continuous_const.mul (continuous_trigAskeyWilsonRatio h))
  refine (hg_cont.integrableOn_Icc.mono_set Set.Ioo_subset_Icc_self).congr_fun
    (fun θ hθ ↦ ?_) measurableSet_Ioo
  have hsin : 0 < Real.sin θ := Real.sin_pos_of_pos_of_lt_pi hθ.1 hθ.2
  have hs : 0 < Real.sqrt (1 - q) := Real.sqrt_pos.mpr h.one_sub_q_pos
  have habs : |-2 * Real.sin θ / Real.sqrt (1 - q)| = 2 * Real.sin θ / Real.sqrt (1 - q) := by
    rw [abs_div, abs_mul, abs_neg, abs_of_pos two_pos, abs_of_pos hsin, abs_of_pos hs]
  rw [smul_eq_mul, habs, mul_comm]
  have hre := congrArg Complex.re (orthogWeight_mul_jacobi_eq_re h hθ.1 hθ.2)
  simpa [g, Complex.sin_ofReal_re] using hre.symm

/-- Finiteness of the orthogonality measure `orthogMeasure q α`. -/
theorem isFiniteMeasure_orthogMeasure {q α : ℝ} (h : IsValidParam q α) :
    IsFiniteMeasure (orthogMeasure q α) := by
  rw [isFiniteMeasure_iff, orthogMeasure, withDensity_apply _ MeasurableSet.univ,
    MeasureTheory.setLIntegral_univ]
  exact (integrableOn_orthogWeight h).lintegral_lt_top

/-- Trigonometric change of variables expressing
$\int_{\mathcal{I}_q} f(x)\,\omega_{q,\alpha}(x)\,dx$ as an integral over $[-\pi, \pi]$. -/
theorem integral_orthogMeasure_eq_trig {q α : ℝ} (h : IsValidParam q α)
    {f : ℝ → ℝ} (hf : Continuous f) :
    ((∫ x, f x ∂(orthogMeasure q α) : ℝ) : ℂ) =
      (((TauCeti.qPochhammerInf (-α) q : ℝ) : ℂ) / (4 * Real.pi)) *
        ∫ θ in (-Real.pi)..Real.pi, trigAskeyWilsonRatio q α θ * (f (xOfTheta q θ) : ℂ) := by
  have hwnn : ∀ᵐ x ∂(volume.restrict (orthogInterval q)), 0 ≤ orthogWeight q α x := by
    rw [orthogInterval, ae_restrict_iff' measurableSet_Ioo]
    exact Filter.Eventually.of_forall fun x hx ↦ (orthogWeight_pos h hx).le
  have hwm : AEMeasurable (orthogWeight q α) (volume.restrict (orthogInterval q)) :=
    (integrableOn_orthogWeight h).aemeasurable
  rw [orthogMeasure, integral_withDensity_eq_integral_toReal_smul₀ hwm.ennreal_ofReal
    (Filter.Eventually.of_forall fun _ ↦ ENNReal.ofReal_lt_top)]
  have h1 : (∫ x in orthogInterval q,
      (ENNReal.ofReal (orthogWeight q α x)).toReal • f x) =
      ∫ x in orthogInterval q, f x * orthogWeight q α x := by
    refine integral_congr_ae ?_
    filter_upwards [hwnn] with x hx
    rw [ENNReal.toReal_ofReal hx, smul_eq_mul, mul_comm]
  rw [h1, ← xOfTheta_image_Ioo h.q_pos h.q_lt_one,
    MeasureTheory.integral_image_eq_integral_abs_deriv_smul measurableSet_Ioo
      (fun θ _ ↦ by
        have hd : HasDerivAt (xOfTheta q) (-2 * Real.sin θ / Real.sqrt (1 - q)) θ := by
          unfold xOfTheta
          convert ((Real.hasDerivAt_cos θ).const_mul 2).div_const (Real.sqrt (1 - q)) using 1
          ring
        exact hd.hasDerivWithinAt)
      (fun θ₁ hθ₁ θ₂ hθ₂ heq ↦ by
        unfold xOfTheta at heq
        have hs : Real.sqrt (1 - q) ≠ 0 := (Real.sqrt_pos.mpr h.one_sub_q_pos).ne'
        have hcos : Real.cos θ₁ = Real.cos θ₂ := by
          have := congrArg (· * Real.sqrt (1 - q) / 2) heq
          simpa [hs] using this
        exact Real.injOn_cos (Set.Ioo_subset_Icc_self hθ₁) (Set.Ioo_subset_Icc_self hθ₂) hcos)]
  let G : ℝ → ℂ := fun θ ↦
    (((TauCeti.qPochhammerInf (-α) q : ℝ) : ℂ) / (2 * Real.pi)) *
      (trigAskeyWilsonRatio q α θ * (f (xOfTheta q θ) : ℂ))
  have hG_cont : Continuous G :=
    continuous_const.mul ((continuous_trigAskeyWilsonRatio h).mul
      (Complex.continuous_ofReal.comp (hf.comp (by unfold xOfTheta; fun_prop))))
  have hIoo : ((∫ θ in Set.Ioo 0 Real.pi,
      |-2 * Real.sin θ / Real.sqrt (1 - q)| • (f (xOfTheta q θ) * orthogWeight q α (xOfTheta q θ)) :
        ℝ) : ℂ) =
      ∫ θ in (0 : ℝ)..Real.pi, G θ := by
    have hcongr : (∫ θ in Set.Ioo 0 Real.pi,
        |-2 * Real.sin θ / Real.sqrt (1 - q)| •
          (f (xOfTheta q θ) * orthogWeight q α (xOfTheta q θ))) =
        ∫ θ in Set.Ioo 0 Real.pi, (G θ).re := by
      refine setIntegral_congr_fun measurableSet_Ioo fun θ hθ ↦ ?_
      have hsin : 0 < Real.sin θ := Real.sin_pos_of_pos_of_lt_pi hθ.1 hθ.2
      have hs : 0 < Real.sqrt (1 - q) := Real.sqrt_pos.mpr h.one_sub_q_pos
      have habs : |-2 * Real.sin θ / Real.sqrt (1 - q)| = 2 * Real.sin θ / Real.sqrt (1 - q) := by
        rw [abs_div, abs_mul, abs_neg, abs_of_pos two_pos, abs_of_pos hsin, abs_of_pos hs]
      rw [smul_eq_mul, habs]
      have hmul : (2 * Real.sin θ / Real.sqrt (1 - q)) *
          (f (xOfTheta q θ) * orthogWeight q α (xOfTheta q θ)) =
          (orthogWeight q α (xOfTheta q θ) * (2 * Real.sin θ / Real.sqrt (1 - q))) *
            f (xOfTheta q θ) := by ring
      rw [hmul]
      have hG_eq : G θ =
          ((orthogWeight q α (xOfTheta q θ) * (2 * Real.sin θ / Real.sqrt (1 - q)) : ℝ) : ℂ) *
            (f (xOfTheta q θ) : ℂ) := by
        dsimp only [G]
        rw [orthogWeight_mul_jacobi_eq_re h hθ.1 hθ.2]
        ring
      rw [hG_eq, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero,
        Complex.ofReal_re]
    have him_zero : ∀ θ ∈ Set.Icc (0 : ℝ) Real.pi, (G θ).im = 0 := by
      have hclosed : IsClosed {θ : ℝ | (G θ).im = 0} :=
        isClosed_singleton.preimage (Complex.continuous_im.comp hG_cont)
      have hsub_eq : Set.Ioo (0 : ℝ) Real.pi ⊆ {θ : ℝ | (G θ).im = 0} := by
        intro θ hθ
        have hG_eq : G θ =
            ((orthogWeight q α (xOfTheta q θ) * (2 * Real.sin θ / Real.sqrt (1 - q)) : ℝ) : ℂ) *
              (f (xOfTheta q θ) : ℂ) := by
          dsimp only [G]
          rw [orthogWeight_mul_jacobi_eq_re h hθ.1 hθ.2]
          ring
        change (G θ).im = 0
        rw [hG_eq, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.ofReal_im,
          mul_zero, zero_mul, add_zero]
      intro θ hθ
      exact (hclosed.closure_subset_iff.mpr hsub_eq)
        (by rw [closure_Ioo Real.pi_ne_zero.symm]; exact hθ)
    have hre_int : ((∫ θ in (0 : ℝ)..Real.pi, (G θ).re : ℝ) : ℂ) =
        ∫ θ in (0 : ℝ)..Real.pi, G θ := by
      have hre_c := Complex.reCLM.intervalIntegral_comp_comm
        (hG_cont.intervalIntegrable (μ := volume) 0 Real.pi)
      have him_c := Complex.imCLM.intervalIntegral_comp_comm
        (hG_cont.intervalIntegrable (μ := volume) 0 Real.pi)
      simp only [Complex.reCLM_apply, Complex.imCLM_apply] at hre_c him_c
      apply Complex.ext
      · rw [Complex.ofReal_re, ← hre_c]
      · rw [Complex.ofReal_im, ← him_c, intervalIntegral.integral_of_le Real.pi_pos.le,
          MeasureTheory.setIntegral_eq_zero_of_forall_eq_zero fun θ hθ ↦
            him_zero θ (Set.Ioc_subset_Icc_self hθ)]
    rw [hcongr, ← MeasureTheory.integral_Ioc_eq_integral_Ioo,
      ← intervalIntegral.integral_of_le Real.pi_pos.le, hre_int]
  have hG_even : ∀ θ : ℝ, G (-θ) = G θ := by
    intro θ
    dsimp only [G, trigAskeyWilsonRatio, xOfTheta]
    rw [Real.cos_neg]
    push_cast
    have he1 : 2 * -(θ : ℂ) * Complex.I = -2 * (θ : ℂ) * Complex.I := by ring
    have he2 : -2 * -(θ : ℂ) * Complex.I = 2 * (θ : ℂ) * Complex.I := by ring
    rw [he1, he2]
    ring
  have hneg_int : (∫ θ in (-Real.pi)..0, G θ) = ∫ θ in (0 : ℝ)..Real.pi, G θ := by
    have hcomp := intervalIntegral.integral_comp_neg (a := (0 : ℝ)) (b := Real.pi) G
    simp only [neg_zero] at hcomp
    rw [← hcomp]
    exact intervalIntegral.integral_congr fun θ _ ↦ hG_even θ
  have hfull : (∫ θ in (-Real.pi)..Real.pi, G θ) = 2 * ∫ θ in (0 : ℝ)..Real.pi, G θ := by
    rw [← intervalIntegral.integral_add_adjacent_intervals
      (hG_cont.intervalIntegrable (-Real.pi) 0) (hG_cont.intervalIntegrable 0 Real.pi),
      hneg_int, two_mul]
  rw [hIoo]
  have hhalf : (∫ θ in (0 : ℝ)..Real.pi, G θ) =
      (1 / 2 : ℂ) * ∫ θ in (-Real.pi)..Real.pi, G θ := by
    rw [hfull]; ring
  rw [hhalf]
  dsimp only [G]
  rw [intervalIntegral.integral_const_mul]
  ring

end TrigBridge

end Papers.arxiv_2212_13601
