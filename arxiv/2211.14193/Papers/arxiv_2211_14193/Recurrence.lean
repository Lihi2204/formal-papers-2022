module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Luiz Renato Fontes, Fabio P. Machado,
   Rinaldo B. Schinazi, "Null recurrence and transience for a binomial catastrophe model in
   random environment", arXiv:2211.14193v1, https://arxiv.org/abs/2211.14193. Original paper
   copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/
public import Papers.arxiv_2211_14193.Defs
public import Mathlib.Analysis.Convex.Integral
public import Mathlib.Analysis.Convex.SpecificFunctions.Basic
public import Mathlib.Analysis.PSeries
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
public import Mathlib.Probability.Independence.Integration
/-!
# Section 4.1: Proof of Theorem 1 (Recurrence Criterion, Lemmas 2 and 3)
Formalizes Section 4.1 (`main.tex:236-398`) and Theorem 1 (`main.tex:83-90`) of Fontes, Machado,
and Schinazi (`arXiv:2211.14193v1`): Lemma 2 (`laplace_transform_nat_eq_one_sub_tsum`), Lemma 3
(`lemma3_series_tail_le`, `limsup_full_series_le`), the lower-tail Chernoff and Harris-FKG steps
(`exists_lowerTail_meanLogSurvival_bound`, `returnIntegral_ge_setIntegral_mul_tail`), and Theorem 1
(`thm1_not_summable_returnIntegral`, `thm1_isRecurrent`) under standard Lean axioms.
-/
public section
namespace Papers.arxiv_2211_14193
open MeasureTheory ProbabilityTheory TauCeti.Probability Filter
open scoped ENNReal Topology unitInterval
/-! ### Section 4.1.1: Lemma 2 — Laplace transform summation by parts (`main.tex:294-307`) -/
/-- Decomposition of a point probability `P(Z = k) = P(Z ≥ k) - P(Z ≥ k + 1)` (`main.tex:303`). -/
theorem measureReal_eq_sub_measureReal_ge {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
  [IsFiniteMeasure P] {Z : Ω → ℕ} (hZ : Measurable Z) (k : ℕ) : P.real {ω | Z ω = k} = P.real {ω |
  k ≤ Z ω} - P.real {ω | k + 1 ≤ Z ω} := by
  have hsub : {ω | k + 1 ≤ Z ω} ⊆ {ω | k ≤ Z ω} := fun _ hω ↦ Nat.le_of_succ_le hω
  have hdiff : {ω | k ≤ Z ω} \ {ω | k + 1 ≤ Z ω} = {ω | Z ω = k} := by
    ext ω; simp only [Set.mem_sdiff]; change k ≤ Z ω ∧ ¬(k + 1 ≤ Z ω) ↔ Z ω = k; omega
  rw [← hdiff, measureReal_sdiff hsub (measurableSet_Ici.preimage hZ)]
private lemma summable_exp_neg_mul_nat {lam : ℝ} (hlam : 0 < lam) : Summable (fun k : ℕ ↦ Real.exp
  (-lam * (k : ℝ))) := by
  have h : (fun k : ℕ ↦ Real.exp (-lam * (k : ℝ))) = fun k : ℕ ↦ (Real.exp (-lam)) ^ k :=
    (by ext k; rw [← Real.exp_nat_mul, mul_comm]); rw [h]; exact summable_geometric_of_lt_one
    (Real.exp_pos _).le (Real.exp_lt_one_iff.mpr (by linarith))
private lemma summable_exp_neg_mul_measureReal {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
  [IsProbabilityMeasure P] (A : ℕ → Set Ω) {lam : ℝ} (hlam : 0 < lam) : Summable (fun k : ℕ ↦
    Real.exp (-lam * (k : ℝ)) * P.real (A k)) := Summable.of_nonneg_of_le (fun _ ↦ mul_nonneg
    (Real.exp_pos _).le measureReal_nonneg) (fun _ ↦ mul_le_of_le_one_right (Real.exp_pos _).le
  measureReal_le_one) (summable_exp_neg_mul_nat hlam)
/-- Expansion of `E[e^{-λ Z}]` as the series `∑_{k ≥ 0} e^{-λ k} P(Z = k)` (`main.tex:302`). -/
theorem integral_exp_neg_mul_nat_eq_tsum {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
  [IsProbabilityMeasure P] {Z : Ω → ℕ} (hZ : Measurable Z) {lam : ℝ} (hlam : 0 < lam) : ∫ ω,
  Real.exp (-lam * (Z ω : ℝ)) ∂P = ∑' k : ℕ, Real.exp (-lam * (k : ℝ)) * P.real {ω | Z ω = k} :=
  by
  have hpgf : ∫ ω, Real.exp (-lam * (Z ω : ℝ)) ∂P = pgf Z P (Real.exp (-lam)) := by
    rw [pgf_def]; refine integral_congr_ae (Filter.Eventually.of_forall fun ω ↦ ?_); dsimp only;
      rw [mul_comm (-lam), Real.exp_nat_mul]
  have habs : |Real.exp (-lam)| ≤ 1 :=
    (by rw [abs_of_pos (Real.exp_pos _), Real.exp_le_one_iff]; linarith)
  rw [hpgf, ← pgf_map hZ.aemeasurable, pgf_eq_tsum (P.map Z) habs]; refine tsum_congr fun k ↦ ?_
  rw [mul_comm, ← Real.exp_nat_mul, mul_comm (k : ℝ) (-lam)]; congr 1; simp only [Measure.real,
    Measure.map_apply hZ (measurableSet_singleton k)]; rfl
/-- **Lemma 2** (`\label{Laplace}`, `main.tex:294-307`): Laplace transform summation by parts. -/
theorem laplace_transform_nat_eq_one_sub_tsum {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
  [IsProbabilityMeasure P] {Z : Ω → ℕ} (hZ : Measurable Z) {lam : ℝ} (hlam : 0 < lam) : ∫ ω,
  Real.exp (-lam * (Z ω : ℝ)) ∂P = 1 - (Real.exp lam - 1) * ∑' k : ℕ, Real.exp (-lam * ((k + 1 :
  ℕ) : ℝ)) * P.real {ω | k + 1 ≤ Z ω} := by
  rw [integral_exp_neg_mul_nat_eq_tsum P hZ hlam]; have hstep : (fun k : ℕ ↦ Real.exp (-lam * (k :
    ℝ)) * P.real {ω | Z ω = k}) = fun k : ℕ ↦ Real.exp (-lam * (k : ℝ)) * P.real {ω | k ≤ Z ω} -
    Real.exp (-lam * (k : ℝ)) * P.real {ω | k + 1 ≤ Z ω} :=
    (by ext k; rw [measureReal_eq_sub_measureReal_ge P hZ k, mul_sub]); have hS1 :=
    summable_exp_neg_mul_measureReal P (fun k ↦ {ω | k ≤ Z ω}) hlam; have hS2 :=
    summable_exp_neg_mul_measureReal P (fun k ↦ {ω | k + 1 ≤ Z ω}) hlam; rw [hstep, hS1.tsum_sub
    hS2, hS1.tsum_eq_zero_add]; have h0 : Real.exp (-lam * ((0 : ℕ) : ℝ)) * P.real {ω | 0 ≤ Z ω} =
    1 := (by simp)
  have hshift : (∑' k : ℕ, Real.exp (-lam * (k : ℝ)) * P.real {ω | k + 1 ≤ Z ω}) = Real.exp lam *
    ∑' k : ℕ, Real.exp (-lam * ((k + 1 : ℕ) : ℝ)) * P.real {ω | k + 1 ≤ Z ω} := by
    rw [← tsum_mul_left]; refine tsum_congr fun k ↦ ?_
    rw [← mul_assoc, ← Real.exp_add]; congr 2; push_cast; ring
  rw [h0, hshift]; ring
/-! ### Section 4.1.2: Lemma 3 and series estimates (`main.tex:320-369`) -/
/-- The constant `k_1 = e^{-1} / (1 - e^{-1})` appearing in Lemma 3 (`main.tex:350`). -/
noncomputable def seriesConstK1 : ℝ := Real.exp (-1) / (1 - Real.exp (-1))
/-- Definitional unfolding of `seriesConstK1`. -/
theorem seriesConstK1_def : seriesConstK1 = Real.exp (-1) / (1 - Real.exp (-1)) := by rfl
/-- Positivity `0 < seriesConstK1` (`k_1 > 0`). -/
theorem seriesConstK1_pos : 0 < seriesConstK1 := by
  rw [seriesConstK1_def]; exact div_pos (Real.exp_pos _)
    (by linarith [Real.exp_lt_one_iff.mpr (by norm_num : (-1 : ℝ) < 0)])
/-- Strict upper bound `seriesConstK1 < 1` (`k_1 = 1 / (e - 1) < 1`, `main.tex:382-383`). -/
theorem seriesConstK1_lt_one : seriesConstK1 < 1 := by
  rw [seriesConstK1_def, div_lt_one
    (by linarith [Real.exp_lt_one_iff.mpr (by norm_num : (-1 : ℝ) < 0)])]; have h2 : (2 : ℝ) <
    Real.exp 1 := by linarith [Real.add_one_lt_exp (by norm_num : (1 : ℝ) ≠ 0)]
  have hinv : Real.exp (-1) < 1 / 2 :=
    (by rw [Real.exp_neg, one_div]; exact inv_strictAnti₀ (by norm_num) h2); linarith
private lemma mul_sum_Icc_exp_neg (x : ℝ) (k₀ : ℕ) : (Real.exp x - 1) * ∑ k ∈ Finset.Icc 1 k₀,
  Real.exp (-x * (k : ℝ)) = 1 - Real.exp (-x * (k₀ : ℝ)) := by
  induction k₀ with
  | zero => simp
  | succ m ih =>
    have hIcc : Finset.Icc 1 (m + 1) = insert (m + 1) (Finset.Icc 1 m) :=
      (by ext j; simp only [Finset.mem_Icc, Finset.mem_insert]; omega); rw [hIcc,
      Finset.sum_insert (by simp), mul_add, ih]; have hterm : (Real.exp x - 1) * Real.exp (-x *
      ((m + 1 : ℕ) : ℝ)) = Real.exp (-x * (m : ℝ)) - Real.exp (-x * ((m + 1 : ℕ) : ℝ)) :=
      (by rw [sub_mul, one_mul, ← Real.exp_add]; congr 2; push_cast; ring); linarith
/-- Finite-sum geometric bound (`main.tex:327-331`) on `∑_{k=1}^{k₀} e^{-c^i k} P(Z ≥ k)`. -/
theorem finite_sum_exp_tail_le {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
  [IsProbabilityMeasure P] (Z : Ω → ℕ) {c : ℝ} (hc : 0 < c) (i k₀ : ℕ) : (Real.exp (c ^ i) - 1) *
  ∑ k ∈ Finset.Icc 1 k₀, Real.exp (-(c ^ i) * (k : ℝ)) * P.real {ω | k ≤ Z ω} ≤ 1 - Real.exp (-(c
  ^ i) * (k₀ : ℝ)) := by
  have hci : 0 ≤ Real.exp (c ^ i) - 1 := (by linarith [Real.one_le_exp (pow_nonneg hc.le i)]);
    exact (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun k _ ↦ mul_le_of_le_one_right
    (Real.exp_pos _).le measureReal_le_one) hci).trans_eq (mul_sum_Icc_exp_neg (c ^ i) k₀)
private lemma tsum_ite_ge_exp_neg {x : ℝ} (hx : 0 < x) (m : ℕ) : (∑' k : ℕ, if m ≤ k then Real.exp
  (-x * (k : ℝ)) else 0) = Real.exp (-x * (m : ℝ)) / (1 - Real.exp (-x)) := by
  let f : ℕ → ℝ := fun k ↦ if m ≤ k then Real.exp (-x * (k : ℝ)) else 0; have hf : Summable f :=
    Summable.of_nonneg_of_le (fun k ↦ by dsimp [f]; split_ifs <;> positivity) (fun k ↦
    by dsimp [f]; split_ifs <;> simp [(Real.exp_pos _).le]) (summable_exp_neg_mul_nat hx); rw [←
    hf.sum_add_tsum_nat_add m]; have hrange : ∑ k ∈ Finset.range m, f k = 0 := Finset.sum_eq_zero
    fun k hk ↦ ite_eq_right_iff.mpr fun h ↦ absurd h (by rw [Finset.mem_range] at hk; omega)
  have htail : (fun k : ℕ ↦ f (k + m)) = fun k : ℕ ↦ Real.exp (-x * (m : ℝ)) * (Real.exp (-x)) ^ k
    := by
    ext k; dsimp [f]; rw [ite_eq_left_iff.mpr fun h ↦ absurd (Nat.le_add_left m k) h, ←
      Real.exp_nat_mul, ← Real.exp_add]; congr 1; push_cast; ring
  rw [hrange, zero_add, htail, tsum_mul_left, tsum_geometric_of_lt_one (Real.exp_pos _).le
    (Real.exp_lt_one_iff.mpr (by linarith)), div_eq_mul_inv]
private lemma one_sub_exp_neg_One_mul_le {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1) : (1 - Real.exp (-1))
  * x ≤ 1 - Real.exp (-x) := by
  have hconv := convexOn_exp.2 (Set.mem_univ (0 : ℝ)) (Set.mem_univ (-1 : ℝ)) (sub_nonneg.mpr hx1)
    hx0 (sub_add_cancel 1 x); simp only [smul_eq_mul, mul_zero, zero_add, mul_neg, mul_one,
    Real.exp_zero] at hconv; linarith
private lemma exp_one_le_four : Real.exp 1 ≤ 4 := by
  have hhalf : (1 / 2 : ℝ) ≤ Real.exp (-1 / 2) := (by linarith [Real.add_one_le_exp (-1 / 2)]);
    have hprod : Real.exp (1 / 2) * Real.exp (-1 / 2) = 1 := (by rw [← Real.exp_add]; norm_num);
    have hsq : Real.exp 1 = Real.exp (1 / 2) * Real.exp (1 / 2) :=
    (by rw [← Real.exp_add]; norm_num); nlinarith [Real.exp_pos (1 / 2)]
private lemma summable_log_inv_exp_neg_ite {x : ℝ} (hx : 0 < x) (P : ℕ → Prop) [DecidablePred P] :
  Summable (fun k : ℕ ↦ if P k then (1 / Real.log (k : ℝ)) * Real.exp (-x * (k : ℝ)) else 0) := by
  refine Summable.of_norm_bounded_eventually_nat (summable_exp_neg_mul_nat hx)
    (eventually_atTop.mpr ⟨4, fun k hk ↦ ?_⟩); split_ifs
  · have h1 : (1 : ℝ) ≤ Real.log (k : ℝ) := by
      rw [← Real.log_exp 1]; exact Real.log_le_log (Real.exp_pos 1) (exp_one_le_four.trans
        (by exact_mod_cast hk))
    rw [Real.norm_of_nonneg (mul_nonneg (by positivity) (Real.exp_pos _).le)]; exact
      mul_le_of_le_one_left (Real.exp_pos _).le (div_le_one_of_le₀ h1 (by linarith))
  · simp [(Real.exp_pos _).le]
/-- **Lemma 3** (`\label{series}`, `main.tex:346-362`): upper bound on the series tail `k ≥ d^i`. -/
theorem lemma3_series_tail_le {c : ℝ} (hc0 : 0 < c) (hc1 : c < 1) {d : ℝ} (hd : d = 1 / c) {i : ℕ}
  (hi : 1 ≤ i) : c ^ i * (∑' k : ℕ, if d ^ i ≤ (k : ℝ) then (1 / Real.log (k : ℝ)) * Real.exp (-(c
  ^ i) * (k : ℝ)) else 0) ≤ seriesConstK1 / ((i : ℝ) * Real.log d) := by
  have hd1 : 1 < d := (by rw [hd]; exact (one_lt_div hc0).mpr hc1); have hlogd : 0 < Real.log d :=
    Real.log_pos hd1; have hi_pos : (0 : ℝ) < (i : ℝ) := (by exact_mod_cast hi); have hilogd : 0 <
    (i : ℝ) * Real.log d := mul_pos hi_pos hlogd; have hci_pos : 0 < c ^ i := pow_pos hc0 i; let m
    : ℕ := Nat.ceil (d ^ i); have hdi_pos : 0 < d ^ i := pow_pos (by linarith) i
  have hterm_le : ∀ k : ℕ, (if d ^ i ≤ (k : ℝ) then (1 / Real.log (k : ℝ)) * Real.exp (-(c ^ i) *
    (k : ℝ)) else 0) ≤ (1 / ((i : ℝ) * Real.log d)) * (if m ≤ k then Real.exp (-(c ^ i) * (k : ℝ))
    else 0) := fun k ↦ by
    by_cases hdk : d ^ i ≤ (k : ℝ)
    · have hmk : m ≤ k := Nat.ceil_le.mpr hdk
      rw [ite_eq_left_iff.mpr fun h ↦ absurd hdk h, ite_eq_left_iff.mpr fun h ↦ absurd hmk h];
        refine mul_le_mul_of_nonneg_right (one_div_le_one_div_of_le hilogd ?_) (Real.exp_pos
        _).le; rw [← Real.log_pow]; exact Real.log_le_log hdi_pos hdk
    · have hmk : ¬(m ≤ k) := fun h ↦ hdk ((Nat.le_ceil (d ^ i)).trans (by exact_mod_cast h))
      rw [ite_eq_right_iff.mpr fun h ↦ absurd h hdk, ite_eq_right_iff.mpr fun h ↦ absurd h hmk,
        mul_zero]
  have hS1 := summable_log_inv_exp_neg_ite hci_pos (fun k : ℕ ↦ d ^ i ≤ (k : ℝ)); have hS2 :
    Summable (fun k : ℕ ↦ (1 / ((i : ℝ) * Real.log d)) * (if m ≤ k then Real.exp (-(c ^ i) * (k :
    ℝ)) else 0)) := (Summable.of_nonneg_of_le (fun _ ↦ by split_ifs <;> positivity) (fun _ ↦
    by split_ifs <;> simp [(Real.exp_pos _).le]) (summable_exp_neg_mul_nat hci_pos)).mul_left _;
    have htsum_le := hS1.tsum_le_tsum hterm_le hS2; rw [tsum_mul_left, tsum_ite_ge_exp_neg hci_pos
    m] at htsum_le
  have hm_ge : 1 ≤ c ^ i * (m : ℝ) := by
    have hcd : c ^ i * d ^ i = 1 := (by rw [hd, ← mul_pow, mul_one_div_cancel hc0.ne', one_pow]);
      exact hcd.symm.trans_le (mul_le_mul_of_nonneg_left (Nat.le_ceil (d ^ i)) hci_pos.le)
  have hexp_m : Real.exp (-(c ^ i) * (m : ℝ)) ≤ Real.exp (-1) := Real.exp_le_exp.mpr (by linarith)
  have hratio : c ^ i * (Real.exp (-(c ^ i) * (m : ℝ)) / (1 - Real.exp (-(c ^ i)))) ≤
    seriesConstK1 := by
    have h1 : 0 < 1 - Real.exp (-(c ^ i)) :=
      (by linarith [Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hci_pos)]); have h2 : 0 < 1 -
      Real.exp (-1) := (by linarith [Real.exp_lt_one_iff.mpr (by norm_num : (-1 : ℝ) < 0)]); rw
      [seriesConstK1_def]
    calc c ^ i * (Real.exp (-(c ^ i) * (m : ℝ)) / (1 - Real.exp (-(c ^ i)))) ≤ (c ^ i * Real.exp
      (-1)) / (1 - Real.exp (-(c ^ i))) := by
          rw [← mul_div_assoc']; exact mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right
            hexp_m h1.le) hci_pos.le
      _ ≤ (c ^ i * Real.exp (-1)) / ((1 - Real.exp (-1)) * c ^ i) := div_le_div_of_nonneg_left
        (mul_nonneg hci_pos.le (Real.exp_pos _).le) (mul_pos h2 hci_pos)
        (one_sub_exp_neg_One_mul_le hci_pos.le (pow_le_one₀ hc0.le hc1.le))
      _ = Real.exp (-1) / (1 - Real.exp (-1)) := by
        rw [mul_comm (1 - Real.exp (-1)) (c ^ i), mul_div_mul_left _ _ hci_pos.ne']
  calc c ^ i * (∑' k : ℕ, if d ^ i ≤ (k : ℝ) then (1 / Real.log (k : ℝ)) * Real.exp (-(c ^ i) * (k
    : ℝ)) else 0) ≤ c ^ i * ((1 / ((i : ℝ) * Real.log d)) * (Real.exp (-(c ^ i) * (m : ℝ)) / (1 -
      Real.exp (-(c ^ i))))) := mul_le_mul_of_nonneg_left htsum_le hci_pos.le
    _ = (c ^ i * (Real.exp (-(c ^ i) * (m : ℝ)) / (1 - Real.exp (-(c ^ i))))) / ((i : ℝ) *
      Real.log d) := by
      ring
    _ ≤ seriesConstK1 / ((i : ℝ) * Real.log d) := div_le_div_of_nonneg_right hratio hilogd.le
private lemma div_one_sub_exp_neg_le_one_add {x : ℝ} (hx : 0 < x) : x / (1 - Real.exp (-x)) ≤ 1 +
  x := by
  rw [div_le_iff₀ (by linarith [Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hx)])]
  have hexp : (1 + x) * Real.exp (-x) ≤ 1 := by
    calc (1 + x) * Real.exp (-x) ≤ Real.exp x * Real.exp (-x) :=
          mul_le_mul_of_nonneg_right (by linarith [Real.add_one_le_exp x]) (Real.exp_pos _).le
      _ = 1 := by rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
  linarith
private lemma tendsto_nat_mul_pow_atTop_nhds_zero {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1) : Tendsto
  (fun i : ℕ ↦ (i : ℝ) * r ^ i) atTop (𝓝 0) := (tendsto_pow_const_div_const_pow_of_one_lt 1
  ((one_lt_inv₀ hr0).mpr hr1)).congr fun _ ↦ by
    rw [pow_one, inv_pow, div_inv_eq_mul]
/-- Eventual upper bound on the full series in equation (10) (`\label{delta}`, `main.tex:340`). -/
theorem eventually_full_series_le {c : ℝ} (hc0 : 0 < c) (hc1 : c < 1) {d : ℝ} (hd : d = 1 / c) {k₀
  : ℕ} (hk₀ : 2 ≤ k₀) {θ : ℝ} (hθ0 : 0 < θ) (hθ1 : θ < 1) {ε : ℝ} (hε : 0 < ε) : ∀ᶠ i : ℕ in
  atTop, (i : ℝ) * c ^ i * (∑' k : ℕ, if k₀ + 1 ≤ k then (1 / Real.log (k : ℝ)) * Real.exp (-(c ^
  i) * (k : ℝ)) else 0) ≤ 1 / (θ * Real.log d) + ε := by
  have hd1 : 1 < d := (by rw [hd]; exact (one_lt_div hc0).mpr hc1); have hlogd : 0 < Real.log d :=
    Real.log_pos hd1; let s : ℝ := d ^ θ; have hs1 : 1 < s := Real.one_lt_rpow hd1 hθ0
  have hcs_pos : 0 < c * s := mul_pos hc0 (by linarith); have hcs_lt : c * s < 1 := by
    have hcd : c * d = 1 := (by rw [hd, mul_one_div_cancel hc0.ne']); nlinarith [show s < d
      by simpa using Real.rpow_lt_rpow_of_exponent_lt hd1 hθ1]
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num); have hlogs : Real.log s = θ *
    Real.log d := Real.log_rpow (by linarith) θ; have hθlogd : 0 < θ * Real.log d := mul_pos hθ0
    hlogd
  have h_tend1 : Tendsto (fun i : ℕ ↦ ((i : ℝ) * (c * s) ^ i + (i : ℝ) * c ^ i) / Real.log 2)
    atTop (𝓝 0) := by
    simpa using ((tendsto_nat_mul_pow_atTop_nhds_zero hcs_pos hcs_lt).add
      (tendsto_nat_mul_pow_atTop_nhds_zero hc0 hc1)).div_const (Real.log 2)
  have h_tend2 : Tendsto (fun i : ℕ ↦ c ^ i / (θ * Real.log d)) atTop (𝓝 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hc0.le hc1).div_const (θ * Real.log d)
  filter_upwards [(tendsto_order.mp h_tend1).2 (ε / 2) (half_pos hε), (tendsto_order.mp h_tend2).2
    (ε / 2) (half_pos hε), eventually_ge_atTop 1] with i hi1 hi2 hi_ge; have hci_pos : 0 < c ^ i
    := pow_pos hc0 i; have hi_pos : (0 : ℝ) < (i : ℝ) := (by exact_mod_cast hi_ge); let m : ℕ :=
    Nat.ceil (s ^ i); let f : ℕ → ℝ := fun k ↦ if k₀ + 1 ≤ k then (1 / Real.log (k : ℝ)) *
    Real.exp (-(c ^ i) * (k : ℝ)) else 0; have hf_sum : Summable f := summable_log_inv_exp_neg_ite
    hci_pos (fun k ↦ k₀ + 1 ≤ k); change (i : ℝ) * c ^ i * (∑' k : ℕ, f k) ≤ 1 / (θ * Real.log d)
    + ε; rw [← hf_sum.sum_add_tsum_nat_add m, mul_add]
  have hfin : (i : ℝ) * c ^ i * ∑ k ∈ Finset.range m, f k ≤ ((i : ℝ) * (c * s) ^ i + (i : ℝ) * c ^
    i) / Real.log 2 := by
    have hfk : ∀ k : ℕ, f k ≤ 1 / Real.log 2 := fun k ↦ by
      dsimp [f]; split_ifs with hk
      · exact (mul_le_of_le_one_right (by positivity) (Real.exp_le_one_iff.mpr
          (mul_nonpos_of_nonpos_of_nonneg (by linarith) (Nat.cast_nonneg k)))).trans
          (one_div_le_one_div_of_le hlog2 (Real.log_le_log (by norm_num)
          (by exact_mod_cast (by omega : 2 ≤ k))))
      · positivity
    have hsum_le : ∑ k ∈ Finset.range m, f k ≤ (m : ℝ) * (1 / Real.log 2) := (Finset.sum_le_sum
      fun k _ ↦ hfk k).trans_eq (by simp); have hm_le : (m : ℝ) ≤ s ^ i + 1 :=
      (Nat.ceil_lt_add_one (pow_nonneg (by linarith) i)).le
    calc (i : ℝ) * c ^ i * ∑ k ∈ Finset.range m, f k ≤ (i : ℝ) * c ^ i * ((s ^ i + 1) * (1 /
      Real.log 2)) := mul_le_mul_of_nonneg_left (hsum_le.trans (mul_le_mul_of_nonneg_right hm_le
        (by positivity))) (mul_nonneg hi_pos.le hci_pos.le)
      _ = ((i : ℝ) * (c ^ i * s ^ i) + (i : ℝ) * c ^ i) / Real.log 2 := by ring
      _ = ((i : ℝ) * (c * s) ^ i + (i : ℝ) * c ^ i) / Real.log 2 := by rw [← mul_pow]
  have htail : (i : ℝ) * c ^ i * (∑' k : ℕ, f (k + m)) ≤ 1 / (θ * Real.log d) + c ^ i / (θ *
    Real.log d) := by
    have hsi_pos : 0 < s ^ i := pow_pos (by linarith) i; have hilogs : 0 < (i : ℝ) * (θ * Real.log
      d) := mul_pos hi_pos hθlogd
    have hle_each : ∀ k : ℕ, f (k + m) ≤ (1 / ((i : ℝ) * (θ * Real.log d))) * Real.exp (-(c ^ i) *
      (k : ℝ)) := fun k ↦ by
      dsimp [f]; split_ifs with hk
      · have hkm : s ^ i ≤ ((k + m : ℕ) : ℝ) := (Nat.le_ceil (s ^ i)).trans
          (by exact_mod_cast Nat.le_add_left m k)
        have hlog_km : (i : ℝ) * (θ * Real.log d) ≤ Real.log ((k + m : ℕ) : ℝ) :=
          (by rw [← hlogs, ← Real.log_pow]; exact Real.log_le_log hsi_pos hkm); have hexp_km :
          Real.exp (-(c ^ i) * ((k + m : ℕ) : ℝ)) ≤ Real.exp (-(c ^ i) * (k : ℝ)) :=
          Real.exp_le_exp.mpr (mul_le_mul_of_nonpos_left (by exact_mod_cast Nat.le_add_right k m)
          (by linarith)); exact mul_le_mul (one_div_le_one_div_of_le hilogs hlog_km) hexp_km
          (Real.exp_pos _).le (by positivity)
      · positivity
    have htsum := (hf_sum.comp_injective (add_left_injective m)).tsum_le_tsum hle_each
      ((summable_exp_neg_mul_nat hci_pos).mul_left _); have hgeom : (∑' k : ℕ, Real.exp (-(c ^ i)
      * (k : ℝ))) = 1 / (1 - Real.exp (-(c ^ i))) :=
      (by simpa using tsum_ite_ge_exp_neg hci_pos 0); rw [tsum_mul_left, hgeom] at htsum
    calc (i : ℝ) * c ^ i * (∑' k : ℕ, f (k + m)) ≤ (i : ℝ) * c ^ i * ((1 / ((i : ℝ) * (θ *
          Real.log d))) * (1 / (1 - Real.exp (-(c ^ i))))) := mul_le_mul_of_nonneg_left htsum
            (mul_nonneg hi_pos.le hci_pos.le)
      _ = (c ^ i / (1 - Real.exp (-(c ^ i)))) / (θ * Real.log d) := by
        field_simp [hi_pos.ne', hθlogd.ne']
      _ ≤ (1 + c ^ i) / (θ * Real.log d) := div_le_div_of_nonneg_right
        (div_one_sub_exp_neg_le_one_add hci_pos) hθlogd.le
      _ = 1 / (θ * Real.log d) + c ^ i / (θ * Real.log d) := add_div _ _ _
  linarith
/-- Asymptotic `limsup` bound on the full series in equation (10) (`main.tex:340-369`). -/
theorem limsup_full_series_le {c : ℝ} (hc0 : 0 < c) (hc1 : c < 1) {d : ℝ} (hd : d = 1 / c) {k₀ :
  ℕ} (hk₀ : 2 ≤ k₀) : limsup (fun i : ℕ ↦ (i : ℝ) * c ^ i * ∑' k : ℕ, if k₀ + 1 ≤ k then (1 /
  Real.log (k : ℝ)) * Real.exp (-(c ^ i) * (k : ℝ)) else 0) atTop ≤ 1 / Real.log d := by
  have hlogd : 0 < Real.log d := Real.log_pos (by rw [hd]; exact (one_lt_div hc0).mpr hc1); let A
    : ℕ → ℝ := fun i ↦ (i : ℝ) * c ^ i * ∑' k : ℕ, if k₀ + 1 ≤ k then (1 / Real.log (k : ℝ)) *
    Real.exp (-(c ^ i) * (k : ℝ)) else 0
  have hθ : ∀ θ ∈ Set.Ioo (0 : ℝ) 1, limsup A atTop ≤ 1 / (θ * Real.log d) := fun θ ⟨hθ0, hθ1⟩ ↦
    by
    refine le_of_forall_pos_le_add fun ε hε ↦ csInf_le ⟨0, fun y hy ↦ ?_⟩
      (eventually_full_series_le hc0 hc1 hd hk₀ hθ0 hθ1 hε); rcases eventually_atTop.mp hy with
      ⟨N, hN⟩; refine le_trans (mul_nonneg (mul_nonneg (Nat.cast_nonneg N) (pow_nonneg hc0.le N))
      (tsum_nonneg fun k ↦ ?_)) (hN N le_rfl); split_ifs with hk
    · exact mul_nonneg (one_div_nonneg.mpr (Real.log_nonneg
      (by exact_mod_cast (by omega : 1 ≤ k)))) (Real.exp_pos _).le
    · exact le_rfl
  have h1 : Tendsto (fun n : ℕ ↦ (1 : ℝ) - 1 / ((n : ℝ) + 1)) atTop (𝓝 (1 - 0)) :=
    tendsto_const_nhds.sub tendsto_one_div_add_atTop_nhds_zero_nat; rw [sub_zero] at h1; have hlim
    : Tendsto (fun n : ℕ ↦ 1 / ((1 - 1 / ((n : ℝ) + 1)) * Real.log d)) atTop (𝓝 (1 / Real.log d))
    := tendsto_const_nhds.div (by simpa [one_mul] using h1.mul tendsto_const_nhds) hlogd.ne';
    refine ge_of_tendsto hlim (eventually_atTop.mpr ⟨1, fun n hn ↦ hθ _ ⟨?_, ?_⟩⟩)
  · have hn1 : (1 : ℝ) ≤ (n : ℝ) := (by exact_mod_cast hn)
    linarith [one_div_le_one_div_of_le (by norm_num : (0 : ℝ) < 2)
      (by linarith : (2 : ℝ) ≤ n + 1)]
  · linarith [show (0 : ℝ) < 1 / ((n : ℝ) + 1) by positivity]
/-! ### Section 4.1.3: Lower-tail Chernoff bound and Harris-FKG step (`main.tex:240-269`) -/
/-- The high-catastrophe event `A_N = {W̄_i ≥ μ - ε ∀ i > N}` (`main.tex:247`). -/
def eventA {Ω : Type*} (β : ℕ → Ω → ℝ) (μ ε : ℝ) (N : ℕ) : Set Ω := {ω | ∀ i : ℕ, N < i → μ - ε ≤
  meanLogSurvival β i ω}
/-- Definitional unfolding of `eventA`. -/
theorem eventA_def {Ω : Type*} (β : ℕ → Ω → ℝ) (μ ε : ℝ) (N : ℕ) : eventA β μ ε N = {ω | ∀ i : ℕ,
  N < i → μ - ε ≤ meanLogSurvival β i ω} := by rfl
/-- Membership characterization for `eventA`. -/
@[simp]
theorem mem_eventA_iff {Ω : Type*} (β : ℕ → Ω → ℝ) (μ ε : ℝ) (N : ℕ) (ω : Ω) : ω ∈ eventA β μ ε N
  ↔ ∀ i : ℕ, N < i → μ - ε ≤ meanLogSurvival β i ω := by rfl
private lemma exp_sub_one_div_le_of_convex {θ t y : ℝ} (ht0 : 0 < t) (htθ : t ≤ θ) : (Real.exp (t
  * y) - 1) / t ≤ (Real.exp (θ * y) - 1) / θ := by
  have hθ0 : 0 < θ := ht0.trans_le htθ; have hconv := convexOn_exp.2 (Set.mem_univ (0 : ℝ))
    (Set.mem_univ (θ * y)) (sub_nonneg.mpr ((div_le_one hθ0).mpr htθ)) (div_nonneg ht0.le hθ0.le)
    (sub_add_cancel 1 (t / θ))
  have hcomb : (1 - t / θ) • (0 : ℝ) + (t / θ) • (θ * y) = t * y := by
    simp only [smul_eq_mul, mul_zero, zero_add]; rw [← mul_assoc, div_mul_cancel₀ _ hθ0.ne']
  rw [hcomb, Real.exp_zero] at hconv; simp only [smul_eq_mul, mul_one] at hconv; rw [div_le_iff₀
    ht0]
  calc Real.exp (t * y) - 1 ≤ (t / θ) * (Real.exp (θ * y) - 1) := by linarith
    _ = (Real.exp (θ * y) - 1) / θ * t := by ring
private lemma le_exp_sub_one_div {t y : ℝ} (ht0 : 0 < t) : y ≤ (Real.exp (t * y) - 1) / t := by
  rw [le_div_iff₀ ht0]; linarith [Real.add_one_le_exp (t * y)]
private lemma exp_mul_le_one_add_exp {θ t y : ℝ} (ht0 : 0 ≤ t) (htθ : t ≤ θ) : Real.exp (t * y) ≤
  1 + Real.exp (θ * y) := by
  rcases le_total y 0 with hy | hy
  · linarith [Real.exp_le_one_iff.mpr (mul_nonpos_of_nonneg_of_nonpos ht0 hy), (Real.exp_pos (θ *
    y)).le]
  · linarith [Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right htθ hy)]
private lemma integral_finset_prod_indep {Ω α : Type*} [MeasurableSpace Ω] [MeasurableSpace α] {P
  : Measure Ω} {X : ℕ → Ω → α} (hX_indep : iIndepFun X P) (hX_meas : ∀ j, Measurable (X j)) (s :
  Finset ℕ) (f : ℕ → α → ℝ) (hf : ∀ j, Measurable (f j)) (k : ℕ) : ∫ ω, ∏ j ∈ s, f j (X (j + k) ω)
  ∂P = ∏ j ∈ s, ∫ ω, f j (X (j + k) ω) ∂P := by
  have hinj : Function.Injective (fun j : s ↦ (j : ℕ) + k) := fun _ _ hab ↦ Subtype.ext
    (Nat.add_right_cancel hab); have hind : iIndepFun (fun j : s ↦ (f j) ∘ (X ((j : ℕ) + k))) P :=
    (hX_indep.precomp hinj).comp (fun j : s ↦ f j) (fun j ↦ hf j); have hprod :=
    hind.integral_fun_prod_eq_prod_integral (fun j ↦ ((hf j).comp (hX_meas ((j : ℕ) +
    k))).aestronglyMeasurable); exact (integral_congr_ae (Filter.Eventually.of_forall fun ω ↦
    (Finset.prod_coe_sort s (fun j ↦ f j (X (j + k) ω))).symm)).trans (hprod.trans
    (Finset.prod_coe_sort s (fun j ↦ ∫ ω, f j (X (j + k) ω) ∂P)))
private lemma measureReal_iUnion_le_tsum {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
  [IsFiniteMeasure P] (A : ℕ → Set Ω) (hsum : Summable (fun k : ℕ ↦ P.real (A k))) : P.real (⋃ k :
  ℕ, A k) ≤ ∑' k : ℕ, P.real (A k) := by
  have h_le : P (⋃ k : ℕ, A k) ≤ ENNReal.ofReal (∑' k : ℕ, P.real (A k)) := by
    rw [ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ measureReal_nonneg) hsum]; refine
      (measure_iUnion_le A).trans (tsum_le_tsum fun k ↦ ?_); rw [Measure.real,
      ENNReal.ofReal_toReal (measure_ne_top P (A k))]
  have h_toReal := ENNReal.toReal_mono ENNReal.ofReal_ne_top h_le; rwa [ENNReal.toReal_ofReal
    (tsum_nonneg fun _ ↦ measureReal_nonneg)] at h_toReal
/-- Lower-tail Chernoff bound (equation (5), `main.tex:242-245`) for `meanLogSurvival`. -/
theorem exists_lowerTail_meanLogSurvival_bound {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
  [IsProbabilityMeasure P] {β : ℕ → Ω → ℝ} {μ : ℝ} (hβ_meas : ∀ j, Measurable (β j)) (hβ_indep :
  iIndepFun β P) (hβ_ident : ∀ j, IdentDistrib (β j) (β 1) P P) (hβ_bounds : ∀ᵐ ω ∂P, 0 < β 1 ω ∧
  β 1 ω < 1) (hμ : HasFiniteLogEnvironmentMoment P (β 1) μ) {ε : ℝ} (hε : 0 < ε) : ∃ α : ℝ, 0 < α
  ∧ ∀ i : ℕ, 1 ≤ i → P.real {ω | meanLogSurvival β i ω < μ - ε} ≤ Real.exp (-α * (i : ℝ)) := by
  rcases (hasFiniteLogEnvironmentMoment_iff P (β 1) μ).mp hμ with ⟨hW_int, hμ_eq, _⟩; let Y : Ω →
    ℝ := fun ω ↦ (μ - ε / 2) - (-Real.log (β 1 ω)); have hY_meas : Measurable Y :=
    (by have := hβ_meas 1; fun_prop); have hY_int : Integrable Y P := (integrable_const (μ - ε /
    2)).sub hW_int
  have hexp1Y_int : Integrable (fun ω ↦ Real.exp ((1 : ℝ) * Y ω)) P := by
    refine (integrable_const (Real.exp μ)).mono' (by fun_prop) ?_
    filter_upwards [hβ_bounds] with ω ⟨h0, h1⟩; rw [Real.norm_of_nonneg (Real.exp_pos _).le,
      Real.exp_le_exp]; dsimp [Y]; linarith [Real.log_neg h0 h1]
  have hdom_int : Integrable (fun ω ↦ |Y ω| + |(Real.exp ((1 : ℝ) * Y ω) - 1) / (1 : ℝ)|) P :=
    hY_int.norm.add ((hexp1Y_int.sub (integrable_const 1)).div_const (1 : ℝ)).norm
  have hY_mean : ∫ ω, Y ω ∂P = -(ε / 2) := by
    dsimp [Y]; rw [integral_sub (integrable_const _) hW_int, ← hμ_eq, integral_const,
      probReal_univ, one_smul]; ring
  have h_tendsto : Tendsto (fun t : ℝ ↦ ∫ ω, (Real.exp (t * Y ω) - 1) / t ∂P) (𝓝[Set.Ioo (0 : ℝ)
    1] 0) (𝓝 (∫ ω, Y ω ∂P)) := by
    refine tendsto_integral_filter_of_dominated_convergence (fun ω ↦ |Y ω| + |(Real.exp ((1 : ℝ) *
      Y ω) - 1) / (1 : ℝ)|) ?_ ?_ hdom_int ?_
    · exact eventually_nhdsWithin_of_forall fun t _ ↦ (Measurable.div (Measurable.sub
      (Real.measurable_exp.comp (measurable_const.mul hY_meas)) measurable_const)
      measurable_const).aestronglyMeasurable
    · refine eventually_nhdsWithin_of_forall fun t ht ↦ Filter.Eventually.of_forall fun ω ↦ ?_
      have hlow := le_exp_sub_one_div ht.1 (y := Y ω); have hhigh := exp_sub_one_div_le_of_convex
        ht.1 ht.2.le (y := Y ω); rw [Real.norm_eq_abs, abs_le]; exact
        ⟨by linarith [neg_abs_le (Y ω), abs_nonneg ((Real.exp ((1 : ℝ) * Y ω) - 1) / 1)],
        by linarith [le_abs_self ((Real.exp ((1 : ℝ) * Y ω) - 1) / 1), abs_nonneg (Y ω)]⟩
    · refine Filter.Eventually.of_forall fun ω ↦ ?_
      have hderiv : HasDerivAt (fun t : ℝ ↦ Real.exp (t * Y ω)) (Y ω) 0 :=
        (by simpa using (HasDerivAt.exp ((hasDerivAt_id (0 : ℝ)).mul_const (Y ω)))); simpa
        [slope_def_field, div_eq_inv_mul] using hderiv.tendsto_slope_zero_right.mono_left
        (nhdsWithin_mono (0 : ℝ) (Set.Ioo_subset_Ioi_self : Set.Ioo (0 : ℝ) 1 ⊆ Set.Ioi 0))
  rw [hY_mean] at h_tendsto; have h_ev := h_tendsto.eventually (gt_mem_nhds
    (by linarith : -(ε / 2) < 0))
  have h_freq : (𝓝[Set.Ioo (0 : ℝ) 1] (0 : ℝ)).NeBot := mem_closure_iff_nhdsWithin_neBot.mp (by
      rw [closure_Ioo zero_ne_one]; exact Set.left_mem_Icc.mpr zero_le_one)
  obtain ⟨t, ht_lt, ht0, ht1⟩ := (h_ev.and self_mem_nhdsWithin).exists
  have hexptY_int : Integrable (fun ω ↦ Real.exp (t * Y ω)) P := ((integrable_const (1 : ℝ)).add
    hexp1Y_int).mono' (by fun_prop) (Filter.Eventually.of_forall fun ω ↦ by
    rw [Real.norm_of_nonneg (Real.exp_pos _).le]; exact exp_mul_le_one_add_exp ht0.le ht1.le)
  have hint_le_one : ∫ ω, Real.exp (t * Y ω) ∂P ≤ 1 := by
    have h1 : ∫ ω, (Real.exp (t * Y ω) - 1) / t ∂P = (∫ ω, Real.exp (t * Y ω) ∂P - 1) / t := by
      rw [integral_div, integral_sub hexptY_int (integrable_const 1), integral_const,
        probReal_univ, one_smul]
    linarith [(div_lt_iff₀ ht0).mp (h1 ▸ ht_lt)]
  let α : ℝ := t * (ε / 2); refine ⟨α, mul_pos ht0 (half_pos hε), fun i hi ↦ ?_⟩; let g : ℝ → ℝ :=
    fun b ↦ Real.exp (t * ((μ - ε) - (-Real.log b))); have hg_meas : Measurable g :=
    (by fun_prop); have hg1_eq : (fun ω ↦ g (β 1 ω)) = fun ω ↦ Real.exp (-α) * Real.exp (t * Y ω)
    := (by ext ω; dsimp [g, α, Y]; rw [← Real.exp_add]; ring_nf); have hg1_int : Integrable (fun ω
    ↦ g (β 1 ω)) P := (by rw [hg1_eq]; exact hexptY_int.const_mul _)
  have hg1_le : ∫ ω, g (β 1 ω) ∂P ≤ Real.exp (-α) := by
    rw [hg1_eq, integral_const_mul]; exact (mul_le_mul_of_nonneg_left hint_le_one (Real.exp_pos
      _).le).trans_eq (mul_one _)
  have hprod_int : Integrable (fun ω ↦ ∏ j ∈ Finset.Icc 1 i, g (β j ω)) P := by
    have h_ind : iIndepFun (fun j : Finset.Icc 1 i ↦ g ∘ (β j)) P := (hβ_indep.comp (fun _ ↦ g)
      (fun _ ↦ hg_meas)).precomp Subtype.val_injective; have h_each : ∀ j : Finset.Icc 1 i,
      Integrable (g ∘ (β j)) P := fun j ↦ ((hβ_ident j).comp hg_meas).integrable_iff.mpr hg1_int
    have h_fintype : Integrable (∏ j : Finset.Icc 1 i, g ∘ β j) P := by
      clear hg1_le
      induction (Finset.univ : Finset (Finset.Icc 1 i)) using Finset.induction_on with
      | empty => rw [Finset.prod_empty]; exact integrable_const 1
      | insert a s ha ih =>
        rw [Finset.prod_insert ha]; exact ((h_ind.indepFun_finsetProd_of_notMem (fun j ↦
          hg_meas.comp (hβ_meas j)) ha).symm).integrable_mul (h_each a) ih
    refine h_fintype.congr (Filter.Eventually.of_forall fun ω ↦ ?_); rw [Finset.prod_apply]; exact
      Finset.prod_coe_sort (Finset.Icc 1 i) (fun j ↦ g (β j ω))
  have hmarkov : P.real {ω | meanLogSurvival β i ω < μ - ε} ≤ ∫ ω, ∏ j ∈ Finset.Icc 1 i, g (β j ω)
    ∂P := by
    have hset : MeasurableSet {ω | meanLogSurvival β i ω < μ - ε} := by
      refine (measurableSet_Iio (a := μ - ε)).preimage ?_
      rw [funext (meanLogSurvival_def β i)]; refine measurable_const.mul (Finset.measurable_sum _
        fun j _ ↦ ?_); rw [funext (logSurvival_apply β j)]; exact (Real.measurable_log.comp
        (hβ_meas j)).neg
    rw [← integral_indicator_one hset]
    refine integral_mono ((integrable_indicator_iff hset).mpr integrableOn_const) hprod_int fun ω
      ↦ ?_
    by_cases hω : ω ∈ {ω | meanLogSurvival β i ω < μ - ε}
    · rw [Set.indicator_of_mem hω, Pi.one_apply]
      have hi_pos : (0 : ℝ) < (i : ℝ) := Nat.cast_pos.mpr (by omega); have h1 : (i : ℝ)⁻¹ * ∑ j ∈
        Finset.Icc 1 i, logSurvival β j ω < μ - ε :=
        (by change meanLogSurvival β i ω < μ - ε at hω; rwa [meanLogSurvival_def] at hω)
      have hsum_lt : ∑ j ∈ Finset.Icc 1 i, logSurvival β j ω < (i : ℝ) * (μ - ε) := by
        linarith [(mul_lt_mul_iff_right₀ hi_pos).mpr h1, mul_inv_cancel_left₀ hi_pos.ne' (∑ j ∈
          Finset.Icc 1 i, logSurvival β j ω)]
      have hprod_eq : ∏ j ∈ Finset.Icc 1 i, g (β j ω) = Real.exp (t * ((i : ℝ) * (μ - ε) - ∑ j ∈
        Finset.Icc 1 i, logSurvival β j ω)) := by
        dsimp [g]; rw [← Real.exp_sum, ← Finset.mul_sum, Finset.sum_sub_distrib]; refine congrArg
          Real.exp (congrArg (t * ·) ?_); simp [logSurvival_apply]; ring
      rw [hprod_eq, Real.one_le_exp_iff]; exact mul_nonneg ht0.le (sub_nonneg.mpr hsum_lt.le)
    · rw [Set.indicator_of_notMem hω]; exact Finset.prod_nonneg fun j _ ↦ (Real.exp_pos _).le
  calc P.real {ω | meanLogSurvival β i ω < μ - ε} ≤ ∫ ω, ∏ j ∈ Finset.Icc 1 i, g (β j ω) ∂P :=
    hmarkov
    _ = ∏ j ∈ Finset.Icc 1 i, ∫ ω, g (β j ω) ∂P := by
      simpa using integral_finset_prod_indep hβ_indep hβ_meas (Finset.Icc 1 i) (fun _ ↦ g) (fun _
        ↦ hg_meas) 0
    _ = ∏ _j ∈ Finset.Icc 1 i, ∫ ω, g (β 1 ω) ∂P := Finset.prod_congr rfl fun j _ ↦ ((hβ_ident
      j).comp hg_meas).integral_eq
    _ ≤ ∏ _j ∈ Finset.Icc 1 i, Real.exp (-α) := Finset.prod_le_prod₀ (fun _ _ ↦ integral_nonneg
      fun _ ↦ (Real.exp_pos _).le) (fun _ _ ↦ hg1_le)
    _ = Real.exp (-α * (i : ℝ)) := by
      rw [Finset.prod_const, Nat.card_Icc, Nat.add_sub_cancel, ← Real.exp_nat_mul]; ring_nf
private lemma measurableSet_eventA {Ω : Type*} [MeasurableSpace Ω] {β : ℕ → Ω → ℝ} (hβ_meas : ∀ j,
  Measurable (β j)) (μ ε : ℝ) (N : ℕ) : MeasurableSet (eventA β μ ε N) := by
  have h_eq : eventA β μ ε N = ⋂ (i : ℕ) (_ : N < i), {ω | μ - ε ≤ meanLogSurvival β i ω} :=
    (by ext ω; simp [eventA_def]); rw [h_eq]
  refine MeasurableSet.iInter fun i ↦ MeasurableSet.iInter fun _ ↦ (measurableSet_Ici (a := μ -
    ε)).preimage ?_
  rw [funext (meanLogSurvival_def β i)]; refine measurable_const.mul (Finset.measurable_sum _ fun
    j _ ↦ ?_); rw [funext (logSurvival_apply β j)]; exact (Real.measurable_log.comp (hβ_meas
    j)).neg
/-- Positivity of `P.real (eventA β μ ε N)` for large `N ≥ max 1 N₀` (`main.tex:247-248`). -/
theorem exists_measureReal_eventA_pos {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
  [IsProbabilityMeasure P] {β : ℕ → Ω → ℝ} {μ : ℝ} (hβ_meas : ∀ j, Measurable (β j)) (hβ_indep :
  iIndepFun β P) (hβ_ident : ∀ j, IdentDistrib (β j) (β 1) P P) (hβ_bounds : ∀ᵐ ω ∂P, 0 < β 1 ω ∧
  β 1 ω < 1) (hμ : HasFiniteLogEnvironmentMoment P (β 1) μ) {ε : ℝ} (hε : 0 < ε) (N₀ : ℕ) : ∃ N :
  ℕ, max 1 N₀ ≤ N ∧ 0 < P.real (eventA β μ ε N) := by
  obtain ⟨α, hα, hbound⟩ := exists_lowerTail_meanLogSurvival_bound hβ_meas hβ_indep hβ_ident
    hβ_bounds hμ hε; have h_exp_lt : Real.exp (-α) < 1 := Real.exp_lt_one_iff.mpr (by linarith);
    have h_exp_nonneg : 0 ≤ Real.exp (-α) := (Real.exp_pos _).le
  have h_tend : Tendsto (fun N : ℕ ↦ Real.exp (-α * ((N + 1 : ℕ) : ℝ)) / (1 - Real.exp (-α)))
    atTop (𝓝 0) := by
    have h1 : Tendsto (fun N : ℕ ↦ (Real.exp (-α)) ^ (N + 1) / (1 - Real.exp (-α))) atTop (𝓝 0) :=
      by
      simpa using ((tendsto_pow_atTop_nhds_zero_of_lt_one h_exp_nonneg h_exp_lt).comp
        (tendsto_add_atTop_nat 1)).div_const (1 - Real.exp (-α))
    exact h1.congr fun N ↦ by rw [← Real.exp_nat_mul]; ring_nf
  rcases eventually_atTop.mp ((tendsto_order.mp h_tend).2 (1 / 2) (by norm_num)) with ⟨N₁, hN₁⟩;
    let N : ℕ := max (max 1 N₀) N₁; refine ⟨N, le_max_left _ _, ?_⟩
  have hcompl_sub : (eventA β μ ε N)ᶜ ⊆ ⋃ k : ℕ, {ω | meanLogSurvival β (N + 1 + k) ω < μ - ε} :=
    fun ω hω ↦ by
    rw [Set.mem_compl_iff, mem_eventA_iff] at hω; push Not at hω; rcases hω with ⟨i, hi_gt,
      hi_lt⟩; exact Set.mem_iUnion.mpr ⟨i - (N + 1),
      by simpa [Nat.add_sub_of_le hi_gt] using hi_lt⟩
  have heq : (fun k : ℕ ↦ Real.exp (-α * ((N + 1 + k : ℕ) : ℝ))) = fun k : ℕ ↦ Real.exp (-α * ((N
    + 1 : ℕ) : ℝ)) * (Real.exp (-α)) ^ k :=
    (by ext k; rw [← Real.exp_nat_mul, ← Real.exp_add]; push_cast; ring_nf); have h_summable :
    Summable (fun k : ℕ ↦ Real.exp (-α * ((N + 1 + k : ℕ) : ℝ))) :=
    (by rw [heq]; exact (summable_geometric_of_lt_one h_exp_nonneg h_exp_lt).mul_left _); have
    h_summable_prob : Summable (fun k : ℕ ↦ P.real {ω | meanLogSurvival β (N + 1 + k) ω < μ - ε})
    := Summable.of_nonneg_of_le (fun _ ↦ measureReal_nonneg) (fun k ↦ hbound (N + 1 + k)
    (by omega)) h_summable
  have hcompl_le : P.real (eventA β μ ε N)ᶜ ≤ Real.exp (-α * ((N + 1 : ℕ) : ℝ)) / (1 - Real.exp
    (-α)) := by
    calc P.real (eventA β μ ε N)ᶜ ≤ ∑' k : ℕ, P.real {ω | meanLogSurvival β (N + 1 + k) ω < μ - ε}
      := (measureReal_mono hcompl_sub).trans (measureReal_iUnion_le_tsum P _ h_summable_prob)
      _ ≤ ∑' k : ℕ, Real.exp (-α * ((N + 1 + k : ℕ) : ℝ)) := Summable.tsum_le_tsum (fun k ↦ hbound
        (N + 1 + k) (by omega)) h_summable_prob h_summable
      _ = Real.exp (-α * ((N + 1 : ℕ) : ℝ)) / (1 - Real.exp (-α)) := by
        rw [heq, tsum_mul_left, tsum_geometric_of_lt_one h_exp_nonneg h_exp_lt, div_eq_mul_inv]
  have hsum_one : P.real (eventA β μ ε N) + P.real (eventA β μ ε N)ᶜ = 1 :=
    (by rw [measureReal_compl (measurableSet_eventA hβ_meas μ ε N), probReal_univ]; ring);
    linarith [hN₁ N (le_max_right _ _)]
/-- Chebyshev's association inequality `(∫ f) * (∫ g) ≤ ∫ f * g` for monotone `f, g : α → ℝ`. -/
theorem chebyshev_integral_mul_ge_of_monotone {α : Type*} [LinearOrder α] [MeasurableSpace α] (μ :
  Measure α) [IsProbabilityMeasure μ] {f g : α → ℝ} (hf : Monotone f) (hg : Monotone g) (hf_int :
  Integrable f μ) (hg_int : Integrable g μ) (hfg_int : Integrable (fun x ↦ f x * g x) μ) : (∫ x, f
  x ∂μ) * (∫ x, g x ∂μ) ≤ ∫ x, f x * g x ∂μ := by
  have hpoint : ∀ x y : α, f x * g y + f y * g x ≤ f x * g x + f y * g y := fun x y ↦ by
    have h0 : 0 ≤ (f x - f y) * (g x - g y) := by
      rcases le_total x y with hxy | hyx
      · exact mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr (hf hxy)) (sub_nonpos.mpr (hg hxy))
      · exact mul_nonneg (sub_nonneg.mpr (hf hyx)) (sub_nonneg.mpr (hg hyx))
    linarith
  have hinner : ∀ x : α, f x * (∫ y, g y ∂μ) + (∫ y, f y ∂μ) * g x ≤ f x * g x + ∫ y, f y * g y ∂μ
    := fun x ↦ by
    have hle := integral_mono ((hg_int.const_mul (f x)).add (hf_int.mul_const (g x)))
      ((integrable_const (f x * g x)).add hfg_int) (hpoint x); dsimp only [Pi.add_apply] at hle;
      rwa [integral_add (hg_int.const_mul (f x)) (hf_int.mul_const (g x)), integral_const_mul,
      integral_mul_const, integral_add (integrable_const (f x * g x)) hfg_int, integral_const,
      probReal_univ, one_smul] at hle
  have houter := integral_mono ((hf_int.mul_const _).add (hg_int.const_mul _)) (hfg_int.add
    (integrable_const _)) hinner; dsimp only [Pi.add_apply] at houter; rw [integral_add
    (hf_int.mul_const _) (hg_int.const_mul _), integral_mul_const, integral_const_mul,
    integral_add hfg_int (integrable_const _), integral_const, probReal_univ, one_smul] at houter;
    linarith
/-- Chebyshev's association inequality for antitone functions `f, g : α → ℝ`. -/
theorem chebyshev_integral_mul_ge_of_antitone {α : Type*} [LinearOrder α] [MeasurableSpace α] (μ :
  Measure α) [IsProbabilityMeasure μ] {f g : α → ℝ} (hf : Antitone f) (hg : Antitone g) (hf_int :
  Integrable f μ) (hg_int : Integrable g μ) (hfg_int : Integrable (fun x ↦ f x * g x) μ) : (∫ x, f
  x ∂μ) * (∫ x, g x ∂μ) ≤ ∫ x, f x * g x ∂μ := by
  simpa only [integral_neg, neg_mul_neg] using chebyshev_integral_mul_ge_of_monotone μ hf.neg
    hg.neg hf_int.neg hg_int.neg (by simpa [neg_mul_neg] using hfg_int)
/-- Harris's inequality `(∫ f) * μ.real A ≤ ∫ x in A, f x` for antitone `f` (`main.tex:263`). -/
theorem harris_setIntegral_ge_mul_measureReal_of_antitone {α : Type*} [LinearOrder α]
  [MeasurableSpace α] (μ : Measure α) [IsProbabilityMeasure μ] {f : α → ℝ} {A : Set α} (hf :
  Antitone f) (hf_int : Integrable f μ) (hA_meas : MeasurableSet A) (hA_lower : ∀ ⦃x y : α⦄, x ≤ y
  → y ∈ A → x ∈ A) : (∫ x, f x ∂μ) * μ.real A ≤ ∫ x in A, f x ∂μ := by
  let g : α → ℝ := A.indicator (1 : α → ℝ); have hg_anti : Antitone g := fun x y hxy ↦ by
    dsimp [g]; by_cases hy : y ∈ A
    · rw [Set.indicator_of_mem hy, Set.indicator_of_mem (hA_lower hxy hy), Pi.one_apply,
      Pi.one_apply]
    · rw [Set.indicator_of_notMem hy]; exact Set.indicator_nonneg (fun _ _ ↦ zero_le_one) x
  have hg_int : Integrable g μ := (integrable_indicator_iff hA_meas).mpr integrableOn_const
  have hfg_eq : (fun x ↦ f x * g x) = A.indicator f := by
    ext x; dsimp [g]; by_cases hx : x ∈ A
    · rw [Set.indicator_of_mem hx, Set.indicator_of_mem hx, Pi.one_apply, mul_one]
    · rw [Set.indicator_of_notMem hx, Set.indicator_of_notMem hx, mul_zero]
  have hfg_int : Integrable (fun x ↦ f x * g x) μ :=
    (by rw [hfg_eq]; exact (integrable_indicator_iff hA_meas).mpr hf_int.integrableOn); have hcheb
    := chebyshev_integral_mul_ge_of_antitone μ hf hg_anti hf_int hg_int hfg_int; rwa
    [integral_indicator_one hA_meas, hfg_eq, integral_indicator hA_meas] at hcheb
private lemma forwardSurvivalProd_pos_and_le_one {Ω : Type*} (β : ℕ → Ω → ℝ) {i : ℕ} {ω : Ω} (hω :
  ∀ j ∈ Finset.Icc 1 i, 0 < β j ω ∧ β j ω < 1) : 0 < forwardSurvivalProd β i ω ∧
  forwardSurvivalProd β i ω ≤ 1 := by
  rw [forwardSurvivalProd_def]; exact ⟨Finset.prod_pos fun j hj ↦ (hω j hj).1, Finset.prod_le_one₀
    (fun j hj ↦ (hω j hj).1.le) (fun j hj ↦ (hω j hj).2.le)⟩
private lemma forwardSurvivalProd_lt_one {Ω : Type*} (β : ℕ → Ω → ℝ) {i : ℕ} (hi : 1 ≤ i) {ω : Ω}
  (hω : ∀ j ∈ Finset.Icc 1 i, 0 < β j ω ∧ β j ω < 1) : forwardSurvivalProd β i ω < 1 := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hi; rw [add_comm 1 k] at hω ⊢; rw
    [forwardSurvivalProd_succ]; have hle_k := (forwardSurvivalProd_pos_and_le_one β (i := k) (fun
    j hj ↦ hω j (Finset.Icc_subset_Icc_right (Nat.le_succ k) hj))).2; have hk1 : k + 1 ∈
    Finset.Icc 1 (k + 1) := Finset.mem_Icc.mpr ⟨by omega, le_rfl⟩; nlinarith [(hω (k + 1) hk1).1,
    (hω (k + 1) hk1).2]
private lemma returnExponent_nonpos {Ω : Type*} (β : ℕ → Ω → ℝ) (Z : ℕ → Ω → ℕ) {n : ℕ} {ω : Ω}
  (hω : ∀ j ∈ Finset.Icc 1 n, 0 < β j ω ∧ β j ω < 1) : returnExponent β Z n ω ≤ 0 := by
  rw [returnExponent_def]; refine Finset.sum_nonpos fun i hi ↦ ?_
  rcases forwardSurvivalProd_pos_and_le_one β (fun j hj ↦ hω j (Finset.Icc_subset_Icc_right
    (Finset.mem_Icc.mp hi).2 hj)) with ⟨hp, hl⟩; exact mul_nonpos_of_nonneg_of_nonpos
    (Nat.cast_nonneg _) (Real.log_nonpos (by linarith) (by linarith))
private lemma measurable_returnExponent {Ω : Type*} [MeasurableSpace Ω] {β : ℕ → Ω → ℝ} {Z : ℕ → Ω
  → ℕ} (hβ_meas : ∀ j, Measurable (β j)) (hZ_meas : ∀ i, Measurable (Z i)) (n : ℕ) : Measurable
  (returnExponent β Z n) := by
  rw [funext (returnExponent_def β Z n)]; refine Finset.measurable_sum _ fun i _ ↦ ?_
  rw [funext (forwardSurvivalProd_def β i)]; exact (measurable_from_top.comp (hZ_meas (i +
    1))).mul (Real.measurable_log.comp (measurable_const.sub (Finset.measurable_prod _ fun j _ ↦
    hβ_meas j)))
private lemma integrable_pow_mul_exp_returnExponent {Ω : Type*} [MeasurableSpace Ω] {P : Measure
  Ω} [IsProbabilityMeasure P] {β : ℕ → Ω → ℝ} {Z : ℕ → Ω → ℕ} (hβ_meas : ∀ j, Measurable (β j))
  (hβ_bounds : ∀ j, ∀ᵐ ω ∂P, 0 < β j ω ∧ β j ω < 1) (hZ_meas : ∀ i, Measurable (Z i)) (k x : ℕ) :
  Integrable (fun ω ↦ (1 - forwardSurvivalProd β (k + 1) ω) ^ x * Real.exp (returnExponent β Z k
  ω)) P := by
  have hae_β : ∀ᵐ ω ∂P, ∀ j ∈ Finset.Icc 1 (k + 1), 0 < β j ω ∧ β j ω < 1 := (ae_ball_iff
    (Finset.countable_toSet _)).mpr fun j _ ↦ hβ_bounds j
  refine (integrable_const (1 : ℝ)).mono' ?_ ?_
  · rw [funext (forwardSurvivalProd_def β (k + 1))]
    exact (((measurable_const.sub (Finset.measurable_prod _ fun j _ ↦ hβ_meas j)).pow_const x).mul
      (Real.measurable_exp.comp (measurable_returnExponent hβ_meas hZ_meas
      k))).aestronglyMeasurable
  · filter_upwards [hae_β] with ω hω
    rcases forwardSurvivalProd_pos_and_le_one β hω with ⟨hpos, hle1⟩; have hpow_nonneg : 0 ≤ (1 -
      forwardSurvivalProd β (k + 1) ω) ^ x := pow_nonneg (by linarith) x; have hexp_le : Real.exp
      (returnExponent β Z k ω) ≤ 1 := Real.exp_le_one_iff.mpr (returnExponent_nonpos β Z fun j hj
      ↦ hω j (Finset.Icc_subset_Icc_right (Nat.le_succ k) hj)); rw [Real.norm_of_nonneg
      (mul_nonneg hpow_nonneg (Real.exp_pos _).le)]; exact (mul_le_of_le_one_right hpow_nonneg
      hexp_le).trans (pow_le_one₀ (by linarith) (by linarith))
/-- Positivity of `K_N = ∫ ω in eventA β μ ε N, Real.exp (returnExponent β Z N ω) ∂P`. -/
theorem setIntegral_exp_returnExponent_eventA_pos {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
  [IsProbabilityMeasure P] {β : ℕ → Ω → ℝ} {Z : ℕ → Ω → ℕ} (hβ_meas : ∀ j, Measurable (β j))
  (hβ_bounds : ∀ j, ∀ᵐ ω ∂P, 0 < β j ω ∧ β j ω < 1) (hZ_meas : ∀ i, Measurable (Z i)) {μ ε : ℝ} {N
  : ℕ} (hA_pos : 0 < P.real (eventA β μ ε N)) : 0 < ∫ ω in eventA β μ ε N, Real.exp
  (returnExponent β Z N ω) ∂P := by
  have hA_meas : MeasurableSet (eventA β μ ε N) := measurableSet_eventA hβ_meas μ ε N; have
    hret_int : Integrable (fun ω ↦ Real.exp (returnExponent β Z N ω)) P :=
    (by simpa using integrable_pow_mul_exp_returnExponent hβ_meas hβ_bounds hZ_meas N 0); rw [←
    integral_indicator hA_meas]; have hind_int : Integrable ((eventA β μ ε N).indicator (fun ω ↦
    Real.exp (returnExponent β Z N ω))) P := (integrable_indicator_iff hA_meas).mpr
    hret_int.integrableOn
  have hind_nonneg : 0 ≤ᵐ[P] (eventA β μ ε N).indicator (fun ω ↦ Real.exp (returnExponent β Z N
    ω)) := Filter.Eventually.of_forall fun ω ↦ Set.indicator_nonneg (fun _ _ ↦ (Real.exp_pos
    _).le) ω; refine lt_of_le_of_ne (integral_nonneg_of_ae hind_nonneg) fun hzero ↦ ?_
  have hae_zero := (integral_eq_zero_iff_of_nonneg_ae hind_nonneg hind_int).mp hzero.symm
  have hA_zero : P (eventA β μ ε N) = 0 := by
    refine measure_mono_null (fun ω hω ↦ ?_) (ae_iff.mp hae_zero); change (eventA β μ ε
      N).indicator (fun ω ↦ Real.exp (returnExponent β Z N ω)) ω ≠ 0; rw [Set.indicator_of_mem
      hω]; exact (Real.exp_pos _).ne'
  simp [Measure.real, hA_zero] at hA_pos
private lemma indepFun_seq_and_finset {Ω α γ : Type*} [MeasurableSpace Ω] [MeasurableSpace α]
  [MeasurableSpace γ] {P : Measure Ω} [IsProbabilityMeasure P] {X : ℕ → Ω → α} {Y : ℕ → Ω → γ}
  (hXY : IndepFun (fun ω i ↦ X i ω) (fun ω j ↦ Y j ω) P) (hX_meas : ∀ i, Measurable (X i))
  (hY_meas : ∀ j, Measurable (Y j)) (hY_indep : iIndepFun Y P) {S T : Finset ℕ} (hST : Disjoint S
  T) : IndepFun (fun ω ↦ (fun i ↦ X i ω, fun j : S ↦ Y j ω)) (fun ω (j : T) ↦ Y j ω) P := by
  let B : Ω → ℕ → α := fun ω i ↦ X i ω; let Zall : Ω → ℕ → γ := fun ω j ↦ Y j ω; have hB_meas :
    Measurable B := Measurable.of_eval hX_meas; have hZall_meas : Measurable Zall :=
    Measurable.of_eval hY_meas; let projS : (ℕ → γ) → (S → γ) := fun z i ↦ z i; let projT : (ℕ →
    γ) → (T → γ) := fun z i ↦ z i; have hprojS_meas : Measurable projS := Measurable.of_eval fun i
    ↦ measurable_pi_apply (i : ℕ); have hprojT_meas : Measurable projT := Measurable.of_eval fun i
    ↦ measurable_pi_apply (i : ℕ); have hmap_BZ : P.map (fun ω ↦ (B ω, Zall ω)) = (P.map B).prod
    (P.map Zall) := (indepFun_iff_map_prod_eq_prod_map_map hB_meas.aemeasurable
    hZall_meas.aemeasurable).mp hXY; have hind_ZST : IndepFun (projS ∘ Zall) (projT ∘ Zall) P :=
    hY_indep.indepFun_finset S T hST hY_meas; rw [indepFun_iff_measure_inter_preimage_eq_mul]
    at hind_ZST ⊢; intro U V hU hV; let U' : Set ((ℕ → α) × (ℕ → γ)) := {p | (p.1, projS p.2) ∈
    U}; let V' : Set ((ℕ → α) × (ℕ → γ)) := Set.univ ×ˢ (projT ⁻¹' V); have hU' : MeasurableSet U'
    := hU.preimage (measurable_fst.prodMk (hprojS_meas.comp measurable_snd)); have hV' :
    MeasurableSet V' := MeasurableSet.univ.prod (hV.preimage hprojT_meas); have h1 : (fun ω ↦ (B
    ω, projS (Zall ω))) ⁻¹' U ∩ (fun ω ↦ projT (Zall ω)) ⁻¹' V = (fun ω ↦ (B ω, Zall ω)) ⁻¹' (U' ∩
    V') := (by ext ω; simp [U', V']); have h2 : (fun ω ↦ (B ω, projS (Zall ω))) ⁻¹' U = (fun ω ↦
    (B ω, Zall ω)) ⁻¹' U' := (by ext ω; simp [U']); have h3 : (fun ω ↦ projT (Zall ω)) ⁻¹' V =
    Zall ⁻¹' (projT ⁻¹' V) := rfl
  rw [h1, ← Measure.map_apply (hB_meas.prodMk hZall_meas) (hU'.inter hV'), h2, ← Measure.map_apply
    (hB_meas.prodMk hZall_meas) hU', h3, ← Measure.map_apply hZall_meas (hV.preimage hprojT_meas),
    hmap_BZ, Measure.prod_apply (hU'.inter hV'), Measure.prod_apply hU', ← lintegral_mul_const _
    (measurable_measure_prodMk_left hU')]; refine lintegral_congr fun b ↦ ?_
  have hUb : MeasurableSet (Prod.mk b ⁻¹' U) := hU.preimage measurable_prodMk_left; have hsec1 :
    Prod.mk b ⁻¹' (U' ∩ V') = (projS ⁻¹' (Prod.mk b ⁻¹' U)) ∩ (projT ⁻¹' V) :=
    (by ext z; simp [U', V']); have hsec2 : Prod.mk b ⁻¹' U' = projS ⁻¹' (Prod.mk b ⁻¹' U) :=
    (by ext z; simp [U']); rw [hsec1, hsec2, Measure.map_apply hZall_meas ((hUb.preimage
    hprojS_meas).inter (hV.preimage hprojT_meas)), Measure.map_apply hZall_meas (hUb.preimage
    hprojS_meas), Measure.map_apply hZall_meas (hV.preimage hprojT_meas)]; exact hind_ZST (Prod.mk
    b ⁻¹' U) V hUb hV
/-- Harris-FKG lower bound on `∫ (1 - forwardSurvivalProd)^x * exp(returnExponent)`. -/
theorem integral_pow_mul_exp_returnExponent_ge {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
  [IsProbabilityMeasure P] {β : ℕ → Ω → ℝ} {Z : ℕ → Ω → ℕ} (hH1 : Hypothesis1 P β Z) (hβ_meas : ∀
  j, Measurable (β j)) (hβ_bounds : ∀ j, ∀ᵐ ω ∂P, 0 < β j ω ∧ β j ω < 1) (hZ_meas : ∀ i,
  Measurable (Z i)) (hZ_indep : iIndepFun Z P) {μ ε : ℝ} (hεμ : ε < μ) {N n : ℕ} (hNn : N ≤ n) (x
  : ℕ) : (1 - Real.exp (-(μ - ε))) ^ x * (∫ ω in eventA β μ ε N, Real.exp (returnExponent β Z N ω)
  ∂P) * (∫ ω, Real.exp (∑ i ∈ Finset.Icc (N + 1) n, (Z (i + 1) ω : ℝ) * Real.log (1 - Real.exp
  (-(i : ℝ) * (μ - ε)))) ∂P) ≤ ∫ ω, (1 - forwardSurvivalProd β (n + 1) ω) ^ x * Real.exp
  (returnExponent β Z n ω) ∂P := by
  have hA_meas : MeasurableSet (eventA β μ ε N) := measurableSet_eventA hβ_meas μ ε N; have hae_β
    : ∀ᵐ ω ∂P, ∀ j ∈ Finset.Icc 1 (n + 1), 0 < β j ω ∧ β j ω < 1 := (ae_ball_iff
    (Finset.countable_toSet _)).mpr fun j _ ↦ hβ_bounds j; let S : Finset ℕ := Finset.Icc 2 (N +
    1); let T : Finset ℕ := Finset.Icc (N + 2) (n + 1); have hST : Disjoint S T :=
    Finset.disjoint_iff_ne.mpr fun a ha b hb ↦ (by rw [Finset.mem_Icc] at ha hb; omega); have
    hind_ST := indepFun_seq_and_finset ((hypothesis1_iff P β Z).mp hH1) hβ_meas hZ_meas hZ_indep
    hST
  let AB : Set (ℕ → ℝ) := {b | ∀ i : ℕ, N < i → μ - ε ≤ (i : ℝ)⁻¹ * ∑ j ∈ Finset.Icc 1 i,
    -Real.log (b j)}; have hAB_meas : MeasurableSet AB := by
    have h_eq : AB = ⋂ (i : ℕ) (_ : N < i), {b : ℕ → ℝ | μ - ε ≤ (i : ℝ)⁻¹ * ∑ j ∈ Finset.Icc 1 i,
      -Real.log (b j)} := (by ext b; simp [AB]); rw [h_eq]
    refine MeasurableSet.iInter fun i ↦ MeasurableSet.iInter fun _ ↦ (measurableSet_Ici (a := μ -
      ε)).preimage ?_
    exact measurable_const.mul (Finset.measurable_sum _ fun j _ ↦ (Real.measurable_log.comp
      (measurable_pi_apply j)).neg)
  let φ : (ℕ → ℝ) × (S → ℕ) → ℝ := fun p ↦ AB.indicator (fun b ↦ Real.exp (∑ i ∈ Finset.Icc 1 N,
    (if hi : i + 1 ∈ S then (p.2 ⟨i + 1, hi⟩ : ℝ) else 0) * Real.log (1 - ∏ j ∈ Finset.Icc 1 i, b
    j))) p.1; let ψ : (T → ℕ) → ℝ := fun v ↦ Real.exp (∑ i ∈ Finset.Icc (N + 1) n, (if hi : i + 1
    ∈ T then (v ⟨i + 1, hi⟩ : ℝ) else 0) * Real.log (1 - Real.exp (-(i : ℝ) * (μ - ε))))
  have hφ_meas : Measurable φ := by
    refine Measurable.indicator ?_ (hAB_meas.preimage measurable_fst); refine
      Real.measurable_exp.comp (Finset.measurable_sum _ fun i _ ↦ Measurable.mul ?_ ?_)
    · split_ifs with hi
      · exact measurable_from_top.comp ((measurable_pi_apply (⟨i + 1, hi⟩ : S)).comp
        measurable_snd)
      · exact measurable_const
    · exact Real.measurable_log.comp (measurable_const.sub (Finset.measurable_prod _ fun j _ ↦
      (measurable_pi_apply j).comp measurable_fst))
  have hψ_meas : Measurable ψ := by
    refine Real.measurable_exp.comp (Finset.measurable_sum _ fun i _ ↦ ?_); refine Measurable.mul
      ?_ measurable_const; split_ifs with hi
    · exact measurable_from_top.comp (measurable_pi_apply (⟨i + 1, hi⟩ : T))
    · exact measurable_const
  let X₁ : Ω → ℝ := (eventA β μ ε N).indicator (fun ω ↦ Real.exp (returnExponent β Z N ω)); let X₂
    : Ω → ℝ := fun ω ↦ Real.exp (∑ i ∈ Finset.Icc (N + 1) n, (Z (i + 1) ω : ℝ) * Real.log (1 -
    Real.exp (-(i : ℝ) * (μ - ε))))
  have hX₁_eq : X₁ = φ ∘ (fun ω ↦ (fun j ↦ β j ω, fun i : S ↦ Z i ω)) := by
    ext ω; dsimp only [X₁, φ, Function.comp_apply]; have hmem : (fun j ↦ β j ω) ∈ AB ↔ ω ∈ eventA
      β μ ε N := (by simp [AB, eventA_def, meanLogSurvival_def, logSurvival_apply])
    by_cases hω : ω ∈ eventA β μ ε N
    · rw [Set.indicator_of_mem hω, Set.indicator_of_mem (hmem.mpr hω), returnExponent_def]
      congr 1; refine Finset.sum_congr rfl fun i hi ↦ ?_
      have hiS : i + 1 ∈ S := Finset.mem_Icc.mpr ⟨by rw [Finset.mem_Icc] at hi; omega,
        by rw [Finset.mem_Icc] at hi; omega⟩; simp only [hiS, ↓reduceDIte,
        forwardSurvivalProd_def]
    · rw [Set.indicator_of_notMem hω, Set.indicator_of_notMem (fun h ↦ hω (hmem.mp h))]
  have hX₂_eq : X₂ = ψ ∘ (fun ω (i : T) ↦ Z i ω) := by
    ext ω; dsimp only [X₂, ψ, Function.comp_apply]; congr 1
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    have hiT : i + 1 ∈ T := Finset.mem_Icc.mpr ⟨by rw [Finset.mem_Icc] at hi; omega,
      by rw [Finset.mem_Icc] at hi; omega⟩; simp only [hiT, ↓reduceDIte]
  have hind_X : IndepFun X₁ X₂ P := (by rw [hX₁_eq, hX₂_eq]; exact hind_ST.comp hφ_meas hψ_meas);
    have hret_int_N : Integrable (fun ω ↦ Real.exp (returnExponent β Z N ω)) P :=
    (by simpa using integrable_pow_mul_exp_returnExponent hβ_meas hβ_bounds hZ_meas N 0); have
    hX₁_int : Integrable X₁ P := (integrable_indicator_iff hA_meas).mpr hret_int_N.integrableOn
  have hX₂_le_one : ∀ ω : Ω, X₂ ω ≤ 1 := fun ω ↦ by
    dsimp [X₂]; rw [Real.exp_le_one_iff]; refine Finset.sum_nonpos fun i hi ↦ ?_
    have hi_pos : (0 : ℝ) < (i : ℝ) := Nat.cast_pos.mpr (by rw [Finset.mem_Icc] at hi; omega);
      have hexp_lt : Real.exp (-(i : ℝ) * (μ - ε)) < 1 := Real.exp_lt_one_iff.mpr (by nlinarith);
      have hexp_pos : 0 < Real.exp (-(i : ℝ) * (μ - ε)) := Real.exp_pos _; exact
      mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg _) (Real.log_nonpos (by linarith)
      (by linarith))
  have hX₂_meas : Measurable X₂ := Real.measurable_exp.comp (Finset.measurable_sum _ fun i _ ↦
    (measurable_from_top.comp (hZ_meas (i + 1))).mul measurable_const); have hX₂_int : Integrable
    X₂ P := (integrable_const (1 : ℝ)).mono' hX₂_meas.aestronglyMeasurable
    (Filter.Eventually.of_forall fun ω ↦
    (by rw [Real.norm_of_nonneg (Real.exp_pos _).le]; exact hX₂_le_one ω)); have hX₁₂_int :
    Integrable (fun ω ↦ (1 - Real.exp (-(μ - ε))) ^ x * (X₁ ω * X₂ ω)) P := (hind_X.integrable_mul
    hX₁_int hX₂_int).const_mul _; have hrhs_int := integrable_pow_mul_exp_returnExponent hβ_meas
    hβ_bounds hZ_meas n x; rw [← integral_indicator hA_meas]; change (1 - Real.exp (-(μ - ε))) ^ x
    * (∫ ω, X₁ ω ∂P) * (∫ ω, X₂ ω ∂P) ≤ _; rw [mul_assoc, ←
    hind_X.integral_fun_mul_eq_mul_integral hX₁_int.aestronglyMeasurable
    hX₂_int.aestronglyMeasurable, ← integral_const_mul]
  refine integral_mono_ae hX₁₂_int hrhs_int ?_
  filter_upwards [hae_β] with ω hω; by_cases hA : ω ∈ eventA β μ ε N
  · dsimp [X₁, X₂]; rw [Set.indicator_of_mem hA, ← Real.exp_add]
    have hpow_le : (1 - Real.exp (-(μ - ε))) ^ x ≤ (1 - forwardSurvivalProd β (n + 1) ω) ^ x := by
      have hn1 : 1 ≤ n + 1 := (by omega); have hmean : μ - ε ≤ meanLogSurvival β (n + 1) ω := hA
        (n + 1) (by omega)
      have hfsp_eq := forwardSurvivalProd_eq_exp_neg_mul_meanLogSurvival β hn1 (fun j hj ↦ (hω j
        hj).1); have hfsp_le : forwardSurvivalProd β (n + 1) ω ≤ Real.exp (-(μ - ε)) := by
        rw [hfsp_eq, Real.exp_le_exp]; nlinarith [show (1 : ℝ) ≤ ((n + 1 : ℕ) : ℝ)
          by exact_mod_cast hn1]
      exact pow_le_pow_left₀ (by linarith [Real.exp_lt_one_iff.mpr (by linarith : -(μ - ε) < 0)])
        (by linarith) x
    refine mul_le_mul hpow_le (Real.exp_le_exp.mpr ?_) (Real.exp_pos _).le (pow_nonneg
      (sub_nonneg.mpr (forwardSurvivalProd_pos_and_le_one β hω).2) x); have hsplit : Finset.Icc 1
      n = Finset.Icc 1 N ∪ Finset.Icc (N + 1) n :=
      (by ext i; simp only [Finset.mem_union, Finset.mem_Icc]; omega)
    have hdisj : Disjoint (Finset.Icc 1 N) (Finset.Icc (N + 1) n) := Finset.disjoint_iff_ne.mpr
      fun a ha b hb ↦ by
      rw [Finset.mem_Icc] at ha hb; omega
    rw [returnExponent_def β Z n ω, hsplit, Finset.sum_union hdisj, ← returnExponent_def β Z N ω];
      refine add_le_add le_rfl (Finset.sum_le_sum fun i hi ↦ ?_); have hi_bounds : N + 1 ≤ i ∧ i ≤
      n := Finset.mem_Icc.mp hi; have hi1 : 1 ≤ i := (by omega); have hmean : μ - ε ≤
      meanLogSurvival β i ω := hA i (by omega); have hsub_i : Finset.Icc 1 i ⊆ Finset.Icc 1 (n +
      1) := Finset.Icc_subset_Icc_right (by omega); have hfsp_eq :=
      forwardSurvivalProd_eq_exp_neg_mul_meanLogSurvival β hi1 (fun j hj ↦ (hω j (hsub_i hj)).1);
      have hfsp_lt := forwardSurvivalProd_lt_one β hi1 (fun j hj ↦ hω j (hsub_i hj)); have hfsp_le
      : forwardSurvivalProd β i ω ≤ Real.exp (-(i : ℝ) * (μ - ε)) :=
      (by rw [hfsp_eq, Real.exp_le_exp]; nlinarith [Nat.cast_nonneg (α := ℝ) i]); have hexp_lt :
      Real.exp (-(i : ℝ) * (μ - ε)) < 1 :=
      (by rw [Real.exp_lt_one_iff]; nlinarith [Nat.cast_pos (α := ℝ).mpr hi1]); exact
      mul_le_mul_of_nonneg_left (Real.log_le_log (by linarith) (by linarith)) (Nat.cast_nonneg _)
  · dsimp [X₁, X₂]; rw [Set.indicator_of_notMem hA, zero_mul, mul_zero]
    exact mul_nonneg (pow_nonneg (sub_nonneg.mpr (forwardSurvivalProd_pos_and_le_one β hω).2) x)
      (Real.exp_pos _).le
/-- Lower bound on `returnIntegral P β Z n` on `eventA β μ ε N` (`main.tex:251-269`). -/
theorem returnIntegral_ge_setIntegral_mul_tail {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
  [IsProbabilityMeasure P] {β : ℕ → Ω → ℝ} {Z : ℕ → Ω → ℕ} (hH1 : Hypothesis1 P β Z) (hβ_meas : ∀
  j, Measurable (β j)) (hβ_bounds : ∀ j, ∀ᵐ ω ∂P, 0 < β j ω ∧ β j ω < 1) (hZ_meas : ∀ i,
  Measurable (Z i)) (hZ_indep : iIndepFun Z P) {μ ε : ℝ} (hεμ : ε < μ) {N n : ℕ} (hNn : N ≤ n) :
  (∫ ω in eventA β μ ε N, Real.exp (returnExponent β Z N ω) ∂P) * (∫ ω, Real.exp (∑ i ∈ Finset.Icc
  (N + 1) n, (Z (i + 1) ω : ℝ) * Real.log (1 - Real.exp (-(i : ℝ) * (μ - ε)))) ∂P) ≤
  returnIntegral P β Z n := by
  simpa [returnIntegral_def] using integral_pow_mul_exp_returnExponent_ge hH1 hβ_meas hβ_bounds
    hZ_meas hZ_indep hεμ hNn 0
/-! ### Section 4.1.4: Divergence of `∑ L̃_n`, `∑ L_n`, `∑ I_n` and Theorem 1 -/
/-- The sequence `L_n = E[exp(-(1 + ε) ∑_{i=1}^n Z_{i+1} e^{-i(μ - ε)})]` (`main.tex:275-276`). -/
noncomputable def seqL {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (Z : ℕ → Ω → ℕ) (μ ε : ℝ)
  (n : ℕ) : ℝ := ∫ ω, Real.exp (-(1 + ε) * ∑ i ∈ Finset.Icc 1 n, (Z (i + 1) ω : ℝ) * Real.exp (-(i
  : ℝ) * (μ - ε))) ∂P
/-- Definitional unfolding of `seqL`. -/
theorem seqL_def {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (Z : ℕ → Ω → ℕ) (μ ε : ℝ) (n : ℕ)
  : seqL P Z μ ε n = ∫ ω, Real.exp (-(1 + ε) * ∑ i ∈ Finset.Icc 1 n, (Z (i + 1) ω : ℝ) * Real.exp
  (-(i : ℝ) * (μ - ε))) ∂P := by rfl
/-- The sequence `L̃_n = E[exp(-∑_{i=1}^n c^i Z_i)]` (`main.tex:287`). -/
noncomputable def tildeL {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (Z : ℕ → Ω → ℕ) (c : ℝ)
  (n : ℕ) : ℝ := ∫ ω, Real.exp (-∑ i ∈ Finset.Icc 1 n, c ^ i * (Z i ω : ℝ)) ∂P
/-- Definitional unfolding of `tildeL`. -/
theorem tildeL_def {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (Z : ℕ → Ω → ℕ) (c : ℝ) (n : ℕ)
  : tildeL P Z c n = ∫ ω, Real.exp (-∑ i ∈ Finset.Icc 1 n, c ^ i * (Z i ω : ℝ)) ∂P := by rfl
/-- Factorization `L̃_n = ∏_{i=1}^n E[exp(-c^i Z_i)]` for independent `(Z_i)` (`main.tex:287`). -/
theorem tildeL_eq_prod_integral {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {Z : ℕ → Ω → ℕ}
  (hZ_meas : ∀ i, Measurable (Z i)) (hZ_indep : iIndepFun Z P) (c : ℝ) (n : ℕ) : tildeL P Z c n =
  ∏ i ∈ Finset.Icc 1 n, ∫ ω, Real.exp (-(c ^ i) * (Z i ω : ℝ)) ∂P := by
  rw [tildeL_def]
  have h1 : (fun ω ↦ Real.exp (-∑ i ∈ Finset.Icc 1 n, c ^ i * (Z i ω : ℝ))) = fun ω ↦ ∏ i ∈
    Finset.Icc 1 n, Real.exp (-(c ^ i) * (Z i ω : ℝ)) := by
    ext ω; rw [← Real.exp_sum, ← Finset.sum_neg_distrib]; exact congrArg Real.exp
      (Finset.sum_congr rfl fun i _ ↦ by ring)
  rw [h1]; simpa using integral_finset_prod_indep hZ_indep hZ_meas (Finset.Icc 1 n) (fun i z ↦
    Real.exp (-(c ^ i) * (z : ℝ))) (fun _ ↦ by fun_prop) 0
/-- For i.i.d. `(Z_i)`, `L̃_n = ∏_{i=1}^n E[exp(-c^i Z_1)]` (`main.tex:288`). -/
theorem tildeL_eq_prod_integral_one {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {Z : ℕ → Ω →
  ℕ} (hZ_meas : ∀ i, Measurable (Z i)) (hZ_indep : iIndepFun Z P) (hZ_ident : ∀ i, IdentDistrib (Z
  i) (Z 1) P P) (c : ℝ) (n : ℕ) : tildeL P Z c n = ∏ i ∈ Finset.Icc 1 n, ∫ ω, Real.exp (-(c ^ i) *
  (Z 1 ω : ℝ)) ∂P := by
  rw [tildeL_eq_prod_integral hZ_meas hZ_indep]; exact Finset.prod_congr rfl fun i _ ↦ ((hZ_ident
    i).comp (by fun_prop : Measurable fun z : ℕ ↦ Real.exp (-(c ^ i) * (z : ℝ)))).integral_eq
private lemma rpow_integral_le_integral_rpow {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
  [IsProbabilityMeasure P] {Y : Ω → ℝ} (hY_nonneg : ∀ ω, 0 ≤ Y ω) (hY_int : Integrable Y P) {p :
  ℝ} (hp : 1 ≤ p) (hYp_int : Integrable (fun ω ↦ (Y ω) ^ p) P) : (∫ ω, Y ω ∂P) ^ p ≤ ∫ ω, (Y ω) ^
  p ∂P := by
  have hm_nonneg : 0 ≤ ∫ ω, Y ω ∂P := integral_nonneg hY_nonneg; rcases eq_or_lt_of_le hm_nonneg
    with hm0 | hm_pos
  · rw [← hm0, Real.zero_rpow (by linarith)]
    exact integral_nonneg fun ω ↦ Real.rpow_nonneg (hY_nonneg ω) p
  · set m := ∫ ω, Y ω ∂P; have hmp_pos : 0 < m ^ p := Real.rpow_pos_of_pos hm_pos p
    have h_point : ∀ ω, 1 + p * (Y ω / m - 1) ≤ (Y ω) ^ p / m ^ p := fun ω ↦ by
      have h1 := one_add_mul_self_le_rpow_one_add
        (by linarith [div_nonneg (hY_nonneg ω) hm_pos.le] : -1 ≤ Y ω / m - 1) hp; have h2 : 1 + (Y
        ω / m - 1) = Y ω / m := (by ring); rwa [h2, Real.div_rpow (hY_nonneg ω) hm_pos.le] at h1
    have h_sub : Integrable (fun ω ↦ Y ω / m - 1) P := (hY_int.div_const m).sub (integrable_const
      1); have h_le := integral_mono ((integrable_const 1).add (h_sub.const_mul p))
      (hYp_int.div_const (m ^ p)) h_point; dsimp only [Pi.add_apply] at h_le; rw [integral_add
      (integrable_const 1) (h_sub.const_mul p), integral_const_mul, integral_sub (hY_int.div_const
      m) (integrable_const 1), integral_div, integral_const, probReal_univ, one_smul, div_self
      hm_pos.ne', sub_self, mul_zero, add_zero, integral_div] at h_le; exact (one_le_div
      hmp_pos).mp h_le
/-- Jensen's inequality `(L̃_n)^{1 + ε} ≤ L_n` for i.i.d. `(Z_i)` (`main.tex:384-385`). -/
theorem tildeL_rpow_le_seqL {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure
  P] {Z : ℕ → Ω → ℕ} (hZ_meas : ∀ i, Measurable (Z i)) (hZ_indep : iIndepFun Z P) (hZ_ident : ∀ i,
  IdentDistrib (Z i) (Z 1) P P) {μ ε : ℝ} (hε : 0 ≤ ε) (n : ℕ) : (tildeL P Z (Real.exp (-(μ - ε)))
  n) ^ (1 + ε) ≤ seqL P Z μ ε n := by
  let c : ℝ := Real.exp (-(μ - ε)); let Y : Ω → ℝ := fun ω ↦ Real.exp (-∑ i ∈ Finset.Icc 1 n, c ^
    i * (Z (i + 1) ω : ℝ))
  have hY_eq : ∫ ω, Y ω ∂P = tildeL P Z c n := by
    rw [tildeL_eq_prod_integral_one hZ_meas hZ_indep hZ_ident]
    have h1 : Y = fun ω ↦ ∏ i ∈ Finset.Icc 1 n, Real.exp (-(c ^ i) * (Z (i + 1) ω : ℝ)) := by
      ext ω; dsimp [Y]; rw [← Real.exp_sum, ← Finset.sum_neg_distrib]; exact congrArg Real.exp
        (Finset.sum_congr rfl fun i _ ↦ by ring)
    rw [h1, integral_finset_prod_indep hZ_indep hZ_meas (Finset.Icc 1 n) (fun i z ↦ Real.exp (-(c
      ^ i) * (z : ℝ))) (fun _ ↦ by fun_prop) 1]; exact Finset.prod_congr rfl fun i _ ↦ ((hZ_ident
      (i + 1)).comp
      (by fun_prop : Measurable fun z : ℕ ↦ Real.exp (-(c ^ i) * (z : ℝ)))).integral_eq
  have hYp_eq : (fun ω ↦ (Y ω) ^ (1 + ε)) = fun ω ↦ Real.exp (-(1 + ε) * ∑ i ∈ Finset.Icc 1 n, (Z
    (i + 1) ω : ℝ) * Real.exp (-(i : ℝ) * (μ - ε))) := by
    ext ω; dsimp [Y, c]; rw [← Real.exp_mul]; refine congrArg Real.exp ?_
    rw [mul_comm _ (1 + ε), mul_neg, neg_mul]; refine congrArg (fun s : ℝ ↦ -((1 + ε) * s))
      (Finset.sum_congr rfl fun i _ ↦ ?_); rw [← Real.exp_nat_mul]; ring_nf
  have hY_meas : Measurable Y := Real.measurable_exp.comp (Measurable.neg (Finset.measurable_sum _
    fun i _ ↦ measurable_const.mul (measurable_from_top.comp (hZ_meas (i + 1))))); have hY_le_one
    : ∀ ω, Y ω ≤ 1 := fun ω ↦ Real.exp_le_one_iff.mpr (neg_nonpos.mpr (Finset.sum_nonneg fun i _ ↦
    mul_nonneg (pow_nonneg (Real.exp_pos _).le i) (Nat.cast_nonneg _))); have hY_int : Integrable
    Y P := (integrable_const (1 : ℝ)).mono' hY_meas.aestronglyMeasurable
    (Filter.Eventually.of_forall fun ω ↦
    (by rw [Real.norm_of_nonneg (Real.exp_pos _).le]; exact hY_le_one ω))
  have hYp_int : Integrable (fun ω ↦ (Y ω) ^ (1 + ε)) P := (integrable_const (1 : ℝ)).mono'
    (hY_meas.pow_const (1 + ε)).aestronglyMeasurable (Filter.Eventually.of_forall fun ω ↦ by
    rw [Real.norm_of_nonneg (Real.rpow_nonneg (Real.exp_pos _).le _)]; exact Real.rpow_le_one
      (Real.exp_pos _).le (hY_le_one ω) (by linarith))
  rw [← hY_eq, seqL_def, ← hYp_eq]; exact rpow_integral_le_integral_rpow (fun _ ↦ (Real.exp_pos
    _).le) hY_int (by linarith) hYp_int
private lemma neg_one_add_mul_le_log_one_sub {ε x : ℝ} (hε : 0 < ε) (hx0 : 0 ≤ x) (hxe : x ≤ ε /
  (1 + ε)) : -(1 + ε) * x ≤ Real.log (1 - x) := by
  have hx1 : x < 1 := lt_of_le_of_lt hxe ((div_lt_one (by linarith)).mpr (by linarith)); have h1 :
    (1 + ε) * x ≤ ε := (le_div_iff₀' (by linarith)).mp hxe; have h2 : 1 ≤ (1 - x) * (1 + (1 + ε) *
    x) := (by nlinarith [mul_nonneg hx0 (sub_nonneg.mpr h1)]); have h3 : (1 - x) * (1 + (1 + ε) *
    x) ≤ (1 - x) * Real.exp ((1 + ε) * x) := mul_le_mul_of_nonneg_left
    (by linarith [Real.add_one_le_exp ((1 + ε) * x)]) (by linarith)
  have h4 : Real.exp (-(1 + ε) * x) ≤ 1 - x := by
    rw [neg_mul, Real.exp_neg, inv_le_iff_one_le_mul₀ (Real.exp_pos _)]; exact h2.trans h3
  rw [← Real.log_exp (-(1 + ε) * x)]; exact Real.log_le_log (Real.exp_pos _) h4
/-- Upper bound on `seqL P Z μ ε n` when `e^{-i(μ-ε)} ≤ ε / (1 + ε)` for `i > N`. -/
theorem seqL_le_tail_integral {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
  [IsProbabilityMeasure P] {Z : ℕ → Ω → ℕ} (hZ_meas : ∀ i, Measurable (Z i)) {μ ε : ℝ} (hε : 0 <
  ε) (hεμ : ε < μ) (N n : ℕ) (hN_large : ∀ i : ℕ, N < i → Real.exp (-(i : ℝ) * (μ - ε)) ≤ ε / (1 +
  ε)) : seqL P Z μ ε n ≤ ∫ ω, Real.exp (∑ i ∈ Finset.Icc (N + 1) n, (Z (i + 1) ω : ℝ) * Real.log
  (1 - Real.exp (-(i : ℝ) * (μ - ε)))) ∂P := by
  rw [seqL_def]; have h_lhs_meas : Measurable (fun ω ↦ Real.exp (-(1 + ε) * ∑ i ∈ Finset.Icc 1 n,
    (Z (i + 1) ω : ℝ) * Real.exp (-(i : ℝ) * (μ - ε)))) := Real.measurable_exp.comp
    (measurable_const.mul (Finset.measurable_sum _ fun i _ ↦ (measurable_from_top.comp (hZ_meas (i
    + 1))).mul measurable_const)); have h_rhs_meas : Measurable (fun ω ↦ Real.exp (∑ i ∈
    Finset.Icc (N + 1) n, (Z (i + 1) ω : ℝ) * Real.log (1 - Real.exp (-(i : ℝ) * (μ - ε))))) :=
    Real.measurable_exp.comp (Finset.measurable_sum _ fun i _ ↦ (measurable_from_top.comp (hZ_meas
    (i + 1))).mul measurable_const)
  have h_lhs_int : Integrable (fun ω ↦ Real.exp (-(1 + ε) * ∑ i ∈ Finset.Icc 1 n, (Z (i + 1) ω :
    ℝ) * Real.exp (-(i : ℝ) * (μ - ε)))) P := (integrable_const (1 : ℝ)).mono'
    h_lhs_meas.aestronglyMeasurable (Filter.Eventually.of_forall fun ω ↦ by
    rw [Real.norm_of_nonneg (Real.exp_pos _).le, Real.exp_le_one_iff]; exact
      mul_nonpos_of_nonpos_of_nonneg (by linarith) (Finset.sum_nonneg fun i _ ↦ mul_nonneg
      (Nat.cast_nonneg _) (Real.exp_pos _).le))
  have h_rhs_int : Integrable (fun ω ↦ Real.exp (∑ i ∈ Finset.Icc (N + 1) n, (Z (i + 1) ω : ℝ) *
    Real.log (1 - Real.exp (-(i : ℝ) * (μ - ε))))) P := by
    refine (integrable_const (1 : ℝ)).mono' h_rhs_meas.aestronglyMeasurable
      (Filter.Eventually.of_forall fun ω ↦ ?_); rw [Real.norm_of_nonneg (Real.exp_pos _).le,
      Real.exp_le_one_iff]
    refine Finset.sum_nonpos fun i hi ↦ ?_
    have hi_pos : (0 : ℝ) < (i : ℝ) := Nat.cast_pos.mpr (by rw [Finset.mem_Icc] at hi; omega);
      have hexp_lt : Real.exp (-(i : ℝ) * (μ - ε)) < 1 := Real.exp_lt_one_iff.mpr (by nlinarith);
      exact mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg _) (Real.log_nonpos (by linarith)
      (by linarith [Real.exp_pos (-(i : ℝ) * (μ - ε))]))
  refine integral_mono h_lhs_int h_rhs_int fun ω ↦ Real.exp_le_exp.mpr ?_
  have h_sub_sum : ∑ i ∈ Finset.Icc (N + 1) n, (Z (i + 1) ω : ℝ) * Real.exp (-(i : ℝ) * (μ - ε)) ≤
    ∑ i ∈ Finset.Icc 1 n, (Z (i + 1) ω : ℝ) * Real.exp (-(i : ℝ) * (μ - ε)) :=
    Finset.sum_le_sum_of_subset_of_nonneg (fun i hi ↦ Finset.mem_Icc.mpr
    ⟨by rw [Finset.mem_Icc] at hi; omega, (Finset.mem_Icc.mp hi).2⟩) (fun i _ _ ↦ mul_nonneg
    (Nat.cast_nonneg _) (Real.exp_pos _).le)
  calc -(1 + ε) * ∑ i ∈ Finset.Icc 1 n, (Z (i + 1) ω : ℝ) * Real.exp (-(i : ℝ) * (μ - ε)) ≤ -(1 +
    ε) * ∑ i ∈ Finset.Icc (N + 1) n, (Z (i + 1) ω : ℝ) * Real.exp (-(i : ℝ) * (μ - ε)) :=
      mul_le_mul_of_nonpos_left h_sub_sum (by linarith)
    _ = ∑ i ∈ Finset.Icc (N + 1) n, (Z (i + 1) ω : ℝ) * (-(1 + ε) * Real.exp (-(i : ℝ) * (μ - ε)))
      := by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ ↦ by ring
    _ ≤ ∑ i ∈ Finset.Icc (N + 1) n, (Z (i + 1) ω : ℝ) * Real.log (1 - Real.exp (-(i : ℝ) * (μ -
      ε))) := Finset.sum_le_sum fun i hi ↦ mul_le_mul_of_nonneg_left
        (neg_one_add_mul_le_log_one_sub hε (Real.exp_pos _).le (hN_large i
        (by rw [Finset.mem_Icc] at hi; omega))) (Nat.cast_nonneg _)
/-- Tail bound `P(Z ≥ k) ≤ μ' / ln k` for `k ≥ k₀` from `limsup t P(ln Z > t) < μ'`. -/
theorem exists_tail_prob_le_of_limsup_lt {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
  [IsFiniteMeasure P] {Z : Ω → ℕ} {μ' : ℝ} (hμ' : 0 < μ') (hlim : limsup (fun t : ℝ ↦ t *
  logTailProb P Z t) atTop < μ') (hbdd : IsBoundedUnder (· ≤ ·) atTop (fun t : ℝ ↦ t * logTailProb
  P Z t) := by
      isBoundedDefault) :
    ∃ k₀ : ℕ, 2 ≤ k₀ ∧ ∀ k : ℕ, k₀ ≤ k → P.real {ω | k ≤ Z ω} ≤ μ' / Real.log (k : ℝ) := by
  let m : ℝ := max (μ' / 2) ((limsup (fun t : ℝ ↦ t * logTailProb P Z t) atTop + μ') / 2); have
    hm_lt : m < μ' := max_lt (half_lt_self hμ') (by linarith); have hlim_lt : limsup (fun t : ℝ ↦
    t * logTailProb P Z t) atTop < m := lt_of_lt_of_le (by linarith) (le_max_right _ _); rcases
    eventually_atTop.mp (eventually_lt_of_limsup_lt hlim_lt hbdd) with ⟨T₀, hT₀⟩; let T₁ : ℝ :=
    max 1 (max T₀ (m / (μ' - m))); let k₀ : ℕ := max 3 (Nat.ceil (Real.exp T₁) + 2); refine ⟨k₀,
    by omega, fun k hk ↦ ?_⟩; have hk3 : 3 ≤ k := (le_max_left 3 _).trans hk; have hk_ceil :
    Nat.ceil (Real.exp T₁) + 2 ≤ k := (le_max_right 3 _).trans hk; have hk1_pos : (0 : ℝ) < ((k -
    1 : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega); have hk_pos : (0 : ℝ) < (k : ℝ) :=
    Nat.cast_pos.mpr (by omega); have hlogk_pos : 0 < Real.log (k : ℝ) := Real.log_pos
    (by exact_mod_cast (by omega : 1 < k))
  let t : ℝ := Real.log ((k - 1 : ℕ) : ℝ); have ht_ge : T₁ ≤ t := by
    rw [← Real.log_exp T₁]; exact Real.log_le_log (Real.exp_pos T₁) ((Nat.le_ceil _).trans
      (Nat.cast_le.mpr (by omega)))
  have ht1 : 1 ≤ t := (le_max_left 1 _).trans ht_ge; have ht_T₀ : T₀ ≤ t := ((le_max_left T₀
    _).trans (le_max_right 1 _)).trans ht_ge; have ht_m : m / (μ' - m) ≤ t := ((le_max_right T₀
    _).trans (le_max_right 1 _)).trans ht_ge
  have h_tail_le : P.real {ω | k ≤ Z ω} ≤ logTailProb P Z t := by
    rw [logTailProb_apply]; refine measureReal_mono fun ω hω ↦ ?_
    exact Real.log_lt_log hk1_pos (Nat.cast_lt.mpr (by change k ≤ Z ω at hω; omega))
  have hlog_le : Real.log (k : ℝ) ≤ t + 1 := by
    have he2 : (2 : ℝ) ≤ Real.exp 1 := (by linarith [Real.add_one_le_exp (1 : ℝ)])
    have hk_le : (k : ℝ) ≤ Real.exp 1 * ((k - 1 : ℕ) : ℝ) := by
      calc (k : ℝ) ≤ 2 * ((k - 1 : ℕ) : ℝ) := by
            rw [Nat.cast_sub (by omega), Nat.cast_one]; linarith [show (2 : ℝ) ≤ k
              by exact_mod_cast (by omega : 2 ≤ k)]
        _ ≤ Real.exp 1 * ((k - 1 : ℕ) : ℝ) := mul_le_mul_of_nonneg_right he2 hk1_pos.le
    calc Real.log (k : ℝ) ≤ Real.log (Real.exp 1 * ((k - 1 : ℕ) : ℝ)) :=
          Real.log_le_log hk_pos hk_le
      _ = t + 1 := by rw [Real.log_mul (Real.exp_pos 1).ne' hk1_pos.ne', Real.log_exp, add_comm]
  have h_prod_lt : t * logTailProb P Z t ≤ m := (hT₀ t ht_T₀).le; have hm_t : m * (t + 1) ≤ μ' * t
    := (by linarith [(div_le_iff₀ (sub_pos.mpr hm_lt)).mp ht_m]); rw [le_div_iff₀ hlogk_pos]; have
    ht_pos : 0 < t := zero_lt_one.trans_le ht1; refine le_of_mul_le_mul_left ?_ ht_pos
  calc t * (P.real {ω | k ≤ Z ω} * Real.log (k : ℝ)) ≤ t * (logTailProb P Z t * (t + 1)) :=
    mul_le_mul_of_nonneg_left (mul_le_mul h_tail_le hlog_le hlogk_pos.le
      (measureReal_nonneg.trans h_tail_le)) ht_pos.le
    _ = (t * logTailProb P Z t) * (t + 1) := by ring
    _ ≤ m * (t + 1) := mul_le_mul_of_nonneg_right h_prod_lt (by linarith)
    _ ≤ t * μ' := by linarith
/-- Laplace transform lower bound (equations (8)–(9), `main.tex:320-335`). -/
theorem integral_exp_neg_ge_of_tail_bound {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
  [IsProbabilityMeasure P] {Z : Ω → ℕ} (hZ : Measurable Z) {c μ' : ℝ} (hc0 : 0 < c) {k₀ : ℕ}
  (htail : ∀ k : ℕ, k₀ ≤ k → P.real {ω | k ≤ Z ω} ≤ μ' / Real.log (k : ℝ)) (i : ℕ) : Real.exp (-(c
  ^ i) * (k₀ : ℝ)) - μ' * (Real.exp (c ^ i) - 1) * (∑' k : ℕ, if k₀ + 1 ≤ k then (1 / Real.log (k
  : ℝ)) * Real.exp (-(c ^ i) * (k : ℝ)) else 0) ≤ ∫ ω, Real.exp (-(c ^ i) * (Z ω : ℝ)) ∂P := by
  have hci_pos : 0 < c ^ i := pow_pos hc0 i; have hci_exp : 0 ≤ Real.exp (c ^ i) - 1 :=
    (by linarith [Real.one_le_exp hci_pos.le]); rw [laplace_transform_nat_eq_one_sub_tsum P hZ
    hci_pos]; let g : ℕ → ℝ := fun k ↦ Real.exp (-(c ^ i) * ((k + 1 : ℕ) : ℝ)) * P.real {ω | k + 1
    ≤ Z ω}; have hg : Summable g := (summable_exp_neg_mul_measureReal P (fun k ↦ {ω | k ≤ Z ω})
    hci_pos).comp_injective Nat.succ_injective; change _ ≤ 1 - (Real.exp (c ^ i) - 1) * ∑' k : ℕ,
    g k; rw [← hg.sum_add_tsum_nat_add k₀, mul_add]
  have hfin_eq : ∑ k ∈ Finset.range k₀, g k = ∑ k ∈ Finset.Icc 1 k₀, Real.exp (-(c ^ i) * (k : ℝ))
    * P.real {ω | k ≤ Z ω} := by
    rw [← Finset.Ico_succ_right_eq_Icc, Finset.sum_Ico_eq_sum_range]; exact Finset.sum_congr rfl
      fun k _ ↦ by dsimp [g]; rw [add_comm 1 k]
  have hfin_le : (Real.exp (c ^ i) - 1) * ∑ k ∈ Finset.range k₀, g k ≤ 1 - Real.exp (-(c ^ i) *
    (k₀ : ℝ)) := (by rw [hfin_eq]; exact finite_sum_exp_tail_le P Z hc0 i k₀); let h : ℕ → ℝ :=
    fun k ↦ if k₀ + 1 ≤ k then (1 / Real.log (k : ℝ)) * Real.exp (-(c ^ i) * (k : ℝ)) else 0; have
    hh : Summable h := summable_log_inv_exp_neg_ite hci_pos (fun k ↦ k₀ + 1 ≤ k)
  have hh_shift : (∑' k : ℕ, h k) = ∑' k : ℕ, h (k + (k₀ + 1)) := by
    rw [← hh.sum_add_tsum_nat_add (k₀ + 1)]; have h0 : ∑ k ∈ Finset.range (k₀ + 1), h k = 0 :=
      Finset.sum_eq_zero fun k hk ↦ ite_eq_right_iff.mpr fun hge ↦ absurd hge
      (by rw [Finset.mem_range] at hk; omega); rw [h0, zero_add]
  have htail_le : (∑' k : ℕ, g (k + k₀)) ≤ μ' * ∑' k : ℕ, h k := by
    rw [hh_shift, ← tsum_mul_left]; refine (hg.comp_injective (add_left_injective
      k₀)).tsum_le_tsum (fun k ↦ ?_) ((hh.comp_injective (add_left_injective (k₀ + 1))).mul_left
      μ'); dsimp [g, h]; have hk_eq : k + k₀ + 1 = k + (k₀ + 1) := (by omega); rw [hk_eq,
      ite_eq_left_iff.mpr fun hge ↦ absurd (Nat.le_add_left (k₀ + 1) k) hge]
    calc Real.exp (-(c ^ i) * ((k + (k₀ + 1) : ℕ) : ℝ)) * P.real {ω | k + (k₀ + 1) ≤ Z ω} ≤
      Real.exp (-(c ^ i) * ((k + (k₀ + 1) : ℕ) : ℝ)) * (μ' / Real.log ((k + (k₀ + 1) : ℕ) : ℝ))
        := mul_le_mul_of_nonneg_left (htail (k + (k₀ + 1)) (by omega)) (Real.exp_pos _).le
      _ = μ' * (1 / Real.log ((k + (k₀ + 1) : ℕ) : ℝ) * Real.exp (-(c ^ i) * ((k + (k₀ + 1) : ℕ) :
        ℝ))) := by
        ring
  have htail_mul : (Real.exp (c ^ i) - 1) * ∑' k : ℕ, g (k + k₀) ≤ μ' * (Real.exp (c ^ i) - 1) *
    ∑' k : ℕ, h k := by
    calc (Real.exp (c ^ i) - 1) * ∑' k : ℕ, g (k + k₀) ≤ (Real.exp (c ^ i) - 1) * (μ' * ∑' k : ℕ,
      h k) := mul_le_mul_of_nonneg_left htail_le hci_exp
      _ = μ' * (Real.exp (c ^ i) - 1) * ∑' k : ℕ, h k := by ring
  linarith
private lemma prod_Icc_div_succ_rpow (α : ℝ) (i₁ n : ℕ) (h : i₁ ≤ n) : (∏ i ∈ Finset.Icc (i₁ + 1)
  n, ((i : ℝ) / ((i : ℝ) + 1)) ^ α) = (((i₁ + 1 : ℕ) : ℝ) / ((n + 1 : ℕ) : ℝ)) ^ α := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le h; clear h; induction k with
  | zero =>
    rw [add_zero, Finset.Icc_eq_empty (by omega), Finset.prod_empty, div_self
      (Nat.cast_ne_zero.mpr (by omega)), Real.one_rpow]
  | succ k ih =>
    have hIcc : Finset.Icc (i₁ + 1) (i₁ + (k + 1)) = insert (i₁ + k + 1) (Finset.Icc (i₁ + 1) (i₁
      + k)) := (by ext j; simp only [Finset.mem_Icc, Finset.mem_insert]; omega); rw [hIcc,
      Finset.prod_insert (by simp), ih, mul_comm, ← Real.mul_rpow (by positivity)
      (by positivity)]; congr 1; have h1 : ((i₁ + k + 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr
      (by omega); have h2 : ((i₁ + k + 1 : ℕ) : ℝ) + 1 = ((i₁ + (k + 1) + 1 : ℕ) : ℝ) :=
      (by push_cast; ring); rw [h2, div_mul_div_cancel₀ h1]
private lemma integral_exp_neg_mul_pos {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
  [IsProbabilityMeasure P] {Z : Ω → ℕ} (hZ : Measurable Z) {a : ℝ} (ha : 0 ≤ a) : 0 < ∫ ω,
  Real.exp (-a * (Z ω : ℝ)) ∂P ∧ ∫ ω, Real.exp (-a * (Z ω : ℝ)) ∂P ≤ 1 := by
  have h_meas : Measurable (fun ω ↦ Real.exp (-a * (Z ω : ℝ))) := Real.measurable_exp.comp
    (measurable_const.mul (measurable_from_top.comp hZ)); have h_le1 : ∀ ω, Real.exp (-a * (Z ω :
    ℝ)) ≤ 1 := fun ω ↦ Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (by linarith)
    (Nat.cast_nonneg _)); have h_int : Integrable (fun ω ↦ Real.exp (-a * (Z ω : ℝ))) P :=
    (integrable_const (1 : ℝ)).mono' h_meas.aestronglyMeasurable (Filter.Eventually.of_forall fun
    ω ↦ (by rw [Real.norm_of_nonneg (Real.exp_pos _).le]; exact h_le1 ω)); refine ⟨?_,
    (integral_mono h_int (integrable_const 1) h_le1).trans_eq
    (by rw [integral_const, probReal_univ, one_smul])⟩; rw [integral_pos_iff_support_of_nonneg_ae
    (Filter.Eventually.of_forall fun _ ↦ (Real.exp_pos _).le) h_int]; have hsupp :
    Function.support (fun ω ↦ Real.exp (-a * (Z ω : ℝ))) = Set.univ := Set.eq_univ_of_forall fun _
    ↦ (Real.exp_pos _).ne'; rw [hsupp, measure_univ]; exact zero_lt_one
/-- Polynomial lower bound `L̃_n ≥ k₂ / n^α` from step factors `1 - β₀ / i` (`main.tex:368-383`). -/
theorem exists_tildeL_ge_div_rpow {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
  [IsProbabilityMeasure P] {Z : ℕ → Ω → ℕ} (hZ_meas : ∀ i, Measurable (Z i)) (hZ_indep : iIndepFun
  Z P) (hZ_ident : ∀ i, IdentDistrib (Z i) (Z 1) P P) {c : ℝ} (hc0 : 0 < c) (hc1 : c < 1) {k₀ i₀ :
  ℕ} {β₀ α : ℝ} (hβ₀ : 0 ≤ β₀) (hβα : β₀ < α) (hα1 : α ≤ 1) (hbound : ∀ i : ℕ, i₀ ≤ i → Real.exp
  (-(c ^ i) * (k₀ : ℝ)) - β₀ / (i : ℝ) ≤ ∫ ω, Real.exp (-(c ^ i) * (Z 1 ω : ℝ)) ∂P) : ∃ k₂ : ℝ, 0
  < k₂ ∧ ∀ n : ℕ, 1 ≤ n → k₂ / (n : ℝ) ^ α ≤ tildeL P Z c n := by
  let β₁ : ℝ := (β₀ + α) / 2; have hβ₀₁ : β₀ < β₁ := (by dsimp [β₁]; linarith); have hβ₁α : β₁ < α
    := (by dsimp [β₁]; linarith); have hα_pos : 0 < α := (hβ₀.trans_lt hβ₀₁).trans hβ₁α; have
    h_tend : Tendsto (fun i : ℕ ↦ (i : ℝ) * c ^ i * (k₀ : ℝ)) atTop (𝓝 0) :=
    (by simpa using (tendsto_nat_mul_pow_atTop_nhds_zero hc0 hc1).mul_const (k₀ : ℝ)); rcases
    eventually_atTop.mp ((tendsto_order.mp h_tend).2 (β₁ - β₀) (sub_pos.mpr hβ₀₁)) with ⟨i₂, hi₂⟩;
    let i₁ : ℕ := max (max 1 i₀) (max i₂ (Nat.ceil (β₁ / (α - β₁)))); let a : ℕ → ℝ := fun i ↦ ∫
    ω, Real.exp (-(c ^ i) * (Z 1 ω : ℝ)) ∂P; have ha_bounds : ∀ i : ℕ, 0 < a i ∧ a i ≤ 1 := fun i
    ↦ integral_exp_neg_mul_pos (hZ_meas 1) (pow_nonneg hc0.le i)
  have ha_ge : ∀ i : ℕ, i₁ < i → ((i : ℝ) / ((i : ℝ) + 1)) ^ α ≤ a i := fun i hi ↦ by
    have hi_i₀ : i₀ ≤ i := ((le_max_right 1 i₀).trans (le_max_left _ _)).trans hi.le; have hi_i₂ :
      i₂ ≤ i := ((le_max_left i₂ _).trans (le_max_right _ _)).trans hi.le; have hi_ceil : Nat.ceil
      (β₁ / (α - β₁)) ≤ i := ((le_max_right i₂ _).trans (le_max_right _ _)).trans hi.le; have
      hi_pos : (0 : ℝ) < (i : ℝ) := Nat.cast_pos.mpr (by omega); have h1 : 1 - c ^ i * (k₀ : ℝ) ≤
      Real.exp (-(c ^ i) * (k₀ : ℝ)) := (by linarith [Real.add_one_le_exp (-(c ^ i) * (k₀ : ℝ))]);
      have h2 : c ^ i * (k₀ : ℝ) ≤ (β₁ - β₀) / (i : ℝ) :=
      (by rw [le_div_iff₀ hi_pos]; linarith [hi₂ i hi_i₂])
    have h3 : β₁ / (i : ℝ) ≤ α / ((i : ℝ) + 1) := by
      rw [div_le_div_iff₀ hi_pos (by positivity)]; linarith [(div_le_iff₀' (sub_pos.mpr hβ₁α)).mp
        ((Nat.le_ceil _).trans (Nat.cast_le.mpr hi_ceil))]
    have h4 : ((i : ℝ) / ((i : ℝ) + 1)) ^ α ≤ 1 - α / ((i : ℝ) + 1) := by
      have h_eq : (i : ℝ) / ((i : ℝ) + 1) = 1 + (-1 / ((i : ℝ) + 1)) :=
        (by field_simp [show (i : ℝ) + 1 ≠ 0 by positivity]; ring)
      have hs : -1 ≤ -1 / ((i : ℝ) + 1) := by
        rw [neg_div, neg_le_neg_iff]; exact div_le_one_of_le₀ (by linarith) (by positivity)
      have hbern := rpow_one_add_le_one_add_mul_self hs hα_pos.le hα1; rw [h_eq]; exact
        hbern.trans_eq (by ring)
    calc ((i : ℝ) / ((i : ℝ) + 1)) ^ α ≤ 1 - α / ((i : ℝ) + 1) := h4
      _ ≤ 1 - β₁ / (i : ℝ) := by linarith
      _ = 1 - (β₁ - β₀) / (i : ℝ) - β₀ / (i : ℝ) := by ring
      _ ≤ Real.exp (-(c ^ i) * (k₀ : ℝ)) - β₀ / (i : ℝ) := by linarith
      _ ≤ a i := hbound i hi_i₀
  let P₁ : ℝ := ∏ i ∈ Finset.Icc 1 i₁, a i; have hP₁_pos : 0 < P₁ := Finset.prod_pos fun i _ ↦
    (ha_bounds i).1; let k₂ : ℝ := P₁ * (1 / 2 : ℝ) ^ α; refine ⟨k₂, mul_pos hP₁_pos
    (Real.rpow_pos_of_pos (by norm_num) α), fun n hn ↦ ?_⟩; rw [tildeL_eq_prod_integral_one
    hZ_meas hZ_indep hZ_ident]; change k₂ / (n : ℝ) ^ α ≤ ∏ i ∈ Finset.Icc 1 n, a i; have hn_pos :
    (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega); rcases le_or_gt n i₁ with hni₁ | hi₁n
  · have hsplit : Finset.Icc 1 i₁ = Finset.Icc 1 n ∪ Finset.Icc (n + 1) i₁ := by
      ext i; simp only [Finset.mem_union, Finset.mem_Icc]; omega
    have hdisj : Disjoint (Finset.Icc 1 n) (Finset.Icc (n + 1) i₁) := Finset.disjoint_iff_ne.mpr
      fun x hx y hy ↦ by
      rw [Finset.mem_Icc] at hx hy; omega
    have h_prod_le : P₁ ≤ ∏ i ∈ Finset.Icc 1 n, a i := by
      dsimp [P₁]; rw [hsplit, Finset.prod_union hdisj]; exact mul_le_of_le_one_right
        (Finset.prod_nonneg fun i _ ↦ (ha_bounds i).1.le) (Finset.prod_le_one₀ (fun i _ ↦
        (ha_bounds i).1.le) (fun i _ ↦ (ha_bounds i).2))
    have h_ratio_le : (1 / 2 : ℝ) ^ α / (n : ℝ) ^ α ≤ 1 := by
      rw [← Real.div_rpow (by norm_num) hn_pos.le]; exact Real.rpow_le_one (by positivity)
        (div_le_one_of_le₀ (by linarith [show (1 : ℝ) ≤ n by exact_mod_cast hn]) hn_pos.le)
        hα_pos.le
    calc k₂ / (n : ℝ) ^ α = P₁ * ((1 / 2 : ℝ) ^ α / (n : ℝ) ^ α) := mul_div_assoc _ _ _
      _ ≤ P₁ * 1 := mul_le_mul_of_nonneg_left h_ratio_le hP₁_pos.le
      _ ≤ ∏ i ∈ Finset.Icc 1 n, a i := by linarith
  · have hsplit : Finset.Icc 1 n = Finset.Icc 1 i₁ ∪ Finset.Icc (i₁ + 1) n := by
      ext i; simp only [Finset.mem_union, Finset.mem_Icc]; omega
    have hdisj : Disjoint (Finset.Icc 1 i₁) (Finset.Icc (i₁ + 1) n) := Finset.disjoint_iff_ne.mpr
      fun x hx y hy ↦ by
      rw [Finset.mem_Icc] at hx hy; omega
    rw [hsplit, Finset.prod_union hdisj]
    have h_tail : (1 / 2 : ℝ) ^ α / (n : ℝ) ^ α ≤ ∏ i ∈ Finset.Icc (i₁ + 1) n, a i := by
      calc (1 / 2 : ℝ) ^ α / (n : ℝ) ^ α = (1 / (2 * (n : ℝ))) ^ α := by
            rw [← Real.div_rpow (by norm_num) hn_pos.le, div_div]
        _ ≤ (((i₁ + 1 : ℕ) : ℝ) / ((n + 1 : ℕ) : ℝ)) ^ α := by
            refine Real.rpow_le_rpow (by positivity) ?_ hα_pos.le; rw [div_le_div_iff₀
              (by positivity) (by positivity)]; have h1 : (1 : ℝ) ≤ (n : ℝ) :=
              (by exact_mod_cast hn); have h2 : (1 : ℝ) ≤ ((i₁ + 1 : ℕ) : ℝ) :=
              (by exact_mod_cast (by omega : 1 ≤ i₁ + 1)); have h3 : ((n + 1 : ℕ) : ℝ) = (n : ℝ) +
              1 := (by push_cast; ring); rw [h3]; nlinarith
        _ = ∏ i ∈ Finset.Icc (i₁ + 1) n, ((i : ℝ) / ((i : ℝ) + 1)) ^ α := (prod_Icc_div_succ_rpow
          α i₁ n hi₁n.le).symm
        _ ≤ ∏ i ∈ Finset.Icc (i₁ + 1) n, a i := Finset.prod_le_prod₀ (fun i _ ↦ Real.rpow_nonneg
          (by positivity) α) (fun i hi ↦ ha_ge i (by rw [Finset.mem_Icc] at hi; omega))
    calc k₂ / (n : ℝ) ^ α = P₁ * ((1 / 2 : ℝ) ^ α / (n : ℝ) ^ α) := mul_div_assoc _ _ _
      _ ≤ P₁ * ∏ i ∈ Finset.Icc (i₁ + 1) n, a i := mul_le_mul_of_nonneg_left h_tail hP₁_pos.le
/-- Polynomial lower bound `L̃_n ≥ k₂ / n^α` from `P(Z_1 ≥ k) ≤ μ' / ln k` (`main.tex:364-383`). -/
theorem exists_tildeL_ge_div_rpow_of_tail_bound {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
  [IsProbabilityMeasure P] {Z : ℕ → Ω → ℕ} (hZ_meas : ∀ i, Measurable (Z i)) (hZ_indep : iIndepFun
  Z P) (hZ_ident : ∀ i, IdentDistrib (Z i) (Z 1) P P) {μ ε μ' α : ℝ} (hμ' : 0 < μ') (hμ'_lt : μ' <
  μ - ε) (hα_gt : μ' / (μ - ε) < α) (hα1 : α ≤ 1) {k₀ : ℕ} (hk₀ : 2 ≤ k₀) (htail : ∀ k : ℕ, k₀ ≤ k
  → P.real {ω | k ≤ Z 1 ω} ≤ μ' / Real.log (k : ℝ)) : ∃ k₂ : ℝ, 0 < k₂ ∧ ∀ n : ℕ, 1 ≤ n → k₂ / (n
  : ℝ) ^ α ≤ tildeL P Z (Real.exp (-(μ - ε))) n := by
  let c : ℝ := Real.exp (-(μ - ε)); let d : ℝ := 1 / c; have hμε_pos : 0 < μ - ε := hμ'.trans
    hμ'_lt; have hc0 : 0 < c := Real.exp_pos _; have hc1 : c < 1 := Real.exp_lt_one_iff.mpr
    (by linarith); have hlogd : Real.log d = μ - ε :=
    (by dsimp [d, c]; rw [one_div, ← Real.exp_neg, neg_neg, Real.log_exp]); let r : ℝ := μ' / (μ -
    ε); have hr_pos : 0 < r := div_pos hμ' hμε_pos; let β₀ : ℝ := (r + α) / 2; have hrβ₀ : r < β₀
    := (by dsimp [β₀]; linarith); have hβ₀α : β₀ < α := (by dsimp [β₀]; linarith); let m₁ : ℝ :=
    (r + β₀) / 2; let m₂ : ℝ := (m₁ + β₀) / 2; have hrm₁ : r < m₁ := (by dsimp [m₁]; linarith);
    have hm₁_pos : 0 < m₁ := hr_pos.trans hrm₁; have hm₁m₂ : m₁ < m₂ :=
    (by dsimp [m₂, m₁]; linarith); have hm₂_pos : 0 < m₂ := hm₁_pos.trans hm₁m₂; have hm₂β₀ : m₂ <
    β₀ := (by dsimp [m₂, m₁]; linarith); let θ : ℝ := r / m₁; have h_ser :=
    eventually_full_series_le hc0 hc1 (d := d) rfl hk₀ (div_pos hr_pos hm₁_pos) ((div_lt_one
    hm₁_pos).mpr hrm₁) (ε := (m₂ - m₁) / μ') (div_pos (sub_pos.mpr hm₁m₂) hμ')
  have h_exp_tend : Tendsto (fun i : ℕ ↦ Real.exp (c ^ i)) atTop (𝓝 1) := by
    rw [← Real.exp_zero]; exact Real.continuous_exp.tendsto 0 |>.comp
      (tendsto_pow_atTop_nhds_zero_of_lt_one hc0.le hc1)
  have h_exp_ev := (tendsto_order.mp h_exp_tend).2 (β₀ / m₂) ((one_lt_div hm₂_pos).mpr hm₂β₀);
    rcases eventually_atTop.mp (h_ser.and (h_exp_ev.and (eventually_ge_atTop 1))) with ⟨i₀, hi₀⟩
  refine exists_tildeL_ge_div_rpow hZ_meas hZ_indep hZ_ident hc0 hc1 (k₀ := k₀) (i₀ := i₀) (β₀ :=
    β₀) (hr_pos.trans hrβ₀).le hβ₀α hα1 fun i hi ↦ ?_
  rcases hi₀ i hi with ⟨hi_ser, hi_exp, hi1⟩; have hi_pos : (0 : ℝ) < (i : ℝ) := Nat.cast_pos.mpr
    hi1; have hci_pos : 0 < c ^ i := pow_pos hc0 i; have h_base :=
    integral_exp_neg_ge_of_tail_bound (hZ_meas 1) hc0 htail i
  let S : ℝ := ∑' k : ℕ, if k₀ + 1 ≤ k then (1 / Real.log (k : ℝ)) * Real.exp (-(c ^ i) * (k : ℝ))
    else 0; have hS_nonneg : 0 ≤ S := tsum_nonneg fun k ↦ by
    split_ifs with hk
    · exact mul_nonneg (one_div_nonneg.mpr (Real.log_nonneg
      (by exact_mod_cast (by omega : 1 ≤ k)))) (Real.exp_pos _).le
    · exact le_rfl
  have h_θd : 1 / (θ * Real.log d) + (m₂ - m₁) / μ' = m₂ / μ' := by
    rw [hlogd]; dsimp [θ, r]; have h1 : μ' / (μ - ε) / m₁ * (μ - ε) = μ' / m₁ :=
      (by rw [div_right_comm, div_mul_cancel₀ _ hμε_pos.ne']); rw [h1, one_div_div]; ring
  rw [h_θd] at hi_ser; have h_exp_sub : Real.exp (c ^ i) - 1 ≤ (β₀ / m₂) * c ^ i := by
    have h1 : 1 - Real.exp (-(c ^ i)) ≤ c ^ i := (by linarith [Real.add_one_le_exp (-(c ^ i))]);
      have h2 : Real.exp (c ^ i) - 1 = Real.exp (c ^ i) * (1 - Real.exp (-(c ^ i))) :=
      (by rw [mul_sub, mul_one, ← Real.exp_add, add_neg_cancel, Real.exp_zero])
    calc Real.exp (c ^ i) - 1 ≤ Real.exp (c ^ i) * c ^ i := by
          rw [h2]; exact mul_le_mul_of_nonneg_left h1 (Real.exp_pos _).le
      _ ≤ (β₀ / m₂) * c ^ i := mul_le_mul_of_nonneg_right hi_exp.le hci_pos.le
  have h_prod_le : μ' * (Real.exp (c ^ i) - 1) * S ≤ β₀ / (i : ℝ) := by
    rw [le_div_iff₀ hi_pos]
    calc μ' * (Real.exp (c ^ i) - 1) * S * (i : ℝ) ≤ μ' * ((β₀ / m₂) * c ^ i) * S * (i : ℝ) :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h_exp_sub
        hμ'.le) hS_nonneg) hi_pos.le
      _ = (β₀ / m₂) * μ' * ((i : ℝ) * c ^ i * S) := by ring
      _ ≤ (β₀ / m₂) * μ' * (m₂ / μ') := mul_le_mul_of_nonneg_left hi_ser (mul_nonneg (div_nonneg
        (by linarith) hm₂_pos.le) hμ'.le)
      _ = β₀ := by field_simp [hm₂_pos.ne', hμ'.ne']
  linarith
private lemma not_summable_integral_pow_mul_exp_returnExponent {Ω : Type*} [MeasurableSpace Ω] {P
  : Measure Ω} [IsProbabilityMeasure P] {β : ℕ → Ω → ℝ} {Z : ℕ → Ω → ℕ} {μ : ℝ} (hH1 : Hypothesis1
  P β Z) (hβ_meas : ∀ j, Measurable (β j)) (hβ_indep : iIndepFun β P) (hβ_ident : ∀ j,
  IdentDistrib (β j) (β 1) P P) (hβ_bounds : ∀ j, ∀ᵐ ω ∂P, 0 < β j ω ∧ β j ω < 1) (hZ_meas : ∀ i,
  Measurable (Z i)) (hZ_indep : iIndepFun Z P) (hZ_ident : ∀ i, IdentDistrib (Z i) (Z 1) P P) (hμ
  : HasFiniteLogEnvironmentMoment P (β 1) μ) (hlim : limsup (fun t : ℝ ↦ t * logTailProb P (Z 1)
  t) atTop < μ) (hbdd : IsBoundedUnder (· ≤ ·) atTop (fun t : ℝ ↦ t * logTailProb P (Z 1) t)) (x :
  ℕ) : ¬ Summable (fun n : ℕ ↦ ∫ ω, (1 - forwardSurvivalProd β (n + 1) ω) ^ x * Real.exp
  (returnExponent β Z n ω) ∂P) := by
  have hμ_pos : 0 < μ := ((hasFiniteLogEnvironmentMoment_iff P (β 1) μ).mp hμ).2.2; let L : ℝ :=
    max 0 (limsup (fun t : ℝ ↦ t * logTailProb P (Z 1) t) atTop)
  have hL_lt : L < μ := max_lt hμ_pos hlim; let μ' : ℝ := (L + μ) / 2; have hμ'_pos : 0 < μ' := by
    dsimp [μ']; linarith [le_max_left 0 (limsup (fun t : ℝ ↦ t * logTailProb P (Z 1) t) atTop)]
  have hμ'_lt_μ : μ' < μ := (by dsimp [μ']; linarith)
  have hlim_lt_μ' : limsup (fun t : ℝ ↦ t * logTailProb P (Z 1) t) atTop < μ' := by
    dsimp [μ']; linarith [le_max_right 0 (limsup (fun t : ℝ ↦ t * logTailProb P (Z 1) t) atTop)]
  obtain ⟨k₀, hk₀, htail⟩ := exists_tail_prob_le_of_limsup_lt hμ'_pos hlim_lt_μ' hbdd; let α₁ : ℝ
    := 2 * μ' / (μ + μ'); have hα₁_pos : 0 < α₁ := div_pos (by linarith) (by linarith); have
    hα₁_lt : α₁ < 1 := (div_lt_one (by linarith)).mpr (by linarith); let α : ℝ := (α₁ + 1) / 2;
    have hα₁α : α₁ < α := (by dsimp [α]; linarith); have hα_lt : α < 1 :=
    (by dsimp [α]; linarith); let ε : ℝ := min ((μ - μ') / 2) ((1 - α) / 2); have hε_pos : 0 < ε
    := lt_min (by linarith) (by linarith); have hε_lt_half : ε ≤ (μ - μ') / 2 := min_le_left _ _;
    have hε_lt_α : ε ≤ (1 - α) / 2 := min_le_right _ _; have hμ'_lt_με : μ' < μ - ε :=
    (by linarith); have hεμ : ε < μ := (by linarith); have hr_le_α₁ : μ' / (μ - ε) ≤ α₁ :=
    (by dsimp [α₁]; rw [div_le_div_iff₀ (by linarith) (by linarith)]; nlinarith); obtain ⟨k₂,
    hk₂_pos, htilde⟩ := exists_tildeL_ge_div_rpow_of_tail_bound hZ_meas hZ_indep hZ_ident hμ'_pos
    hμ'_lt_με (hr_le_α₁.trans_lt hα₁α) hα_lt.le hk₀ htail; let N₀ : ℕ := Nat.ceil (-Real.log (ε /
    (1 + ε)) / (μ - ε)); obtain ⟨N, hN_ge, hA_pos⟩ := exists_measureReal_eventA_pos hβ_meas
    hβ_indep hβ_ident (hβ_bounds 1) hμ hε_pos N₀; have hK_pos : 0 < ∫ ω in eventA β μ ε N,
    Real.exp (returnExponent β Z N ω) ∂P := setIntegral_exp_returnExponent_eventA_pos hβ_meas
    hβ_bounds hZ_meas hA_pos
  have hN_large : ∀ i : ℕ, N < i → Real.exp (-(i : ℝ) * (μ - ε)) ≤ ε / (1 + ε) := fun i hi ↦ by
    have hN₀_le : (N₀ : ℝ) ≤ (i : ℝ) := Nat.cast_le.mpr (((le_max_right 1 N₀).trans hN_ge).trans
      hi.le); have h1 : -Real.log (ε / (1 + ε)) ≤ (i : ℝ) * (μ - ε) := (div_le_iff₀
      (by linarith)).mp ((Nat.le_ceil _).trans hN₀_le); rw [← Real.exp_log (div_pos hε_pos
      (by linarith) : 0 < ε / (1 + ε)), Real.exp_le_exp]; linarith
  let p : ℝ := (1 + ε) * α; have hp_le_one : p ≤ 1 :=
    (by dsimp [p]; linarith [mul_le_of_le_one_right hε_pos.le hα_lt.le]); have hpow_pos : 0 < (1 -
    Real.exp (-(μ - ε))) ^ x := pow_pos (sub_pos.mpr (Real.exp_lt_one_iff.mpr (by linarith))) x;
    let C : ℝ := (1 - Real.exp (-(μ - ε))) ^ x * (∫ ω in eventA β μ ε N, Real.exp (returnExponent
    β Z N ω) ∂P) * k₂ ^ (1 + ε); have hC_pos : 0 < C := mul_pos (mul_pos hpow_pos hK_pos)
    (Real.rpow_pos_of_pos hk₂_pos _); intro hsum; have h_not_p : ¬ Summable (fun n : ℕ ↦ 1 / (n :
    ℝ) ^ p) := (by rw [Real.summable_one_div_nat_rpow]; exact not_lt.mpr hp_le_one); apply
    h_not_p; rw [← summable_nat_add_iff (N + 1), ← summable_mul_left_iff hC_pos.ne']; refine
    Summable.of_nonneg_of_le (fun m ↦ mul_nonneg hC_pos.le (one_div_nonneg.mpr (Real.rpow_nonneg
    (Nat.cast_nonneg _) p))) (fun m ↦ ?_) (hsum.comp_injective (add_left_injective (N + 1))); let
    n : ℕ := m + (N + 1); have hn1 : 1 ≤ n := (by omega); have hNn : N ≤ n := (by omega); have
    hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn1
  have h_rpow : k₂ ^ (1 + ε) * (1 / (n : ℝ) ^ p) ≤ seqL P Z μ ε n := by
    calc k₂ ^ (1 + ε) * (1 / (n : ℝ) ^ p) = (k₂ / (n : ℝ) ^ α) ^ (1 + ε) := by
          dsimp [p]; rw [mul_one_div, Real.div_rpow hk₂_pos.le (Real.rpow_nonneg hn_pos.le α), ←
            Real.rpow_mul hn_pos.le, mul_comm α (1 + ε)]
      _ ≤ (tildeL P Z (Real.exp (-(μ - ε))) n) ^ (1 + ε) := Real.rpow_le_rpow (by positivity)
        (htilde n hn1) (by linarith)
      _ ≤ seqL P Z μ ε n := tildeL_rpow_le_seqL hZ_meas hZ_indep hZ_ident hε_pos.le n
  calc C * (1 / ((m + (N + 1) : ℕ) : ℝ) ^ p) = (1 - Real.exp (-(μ - ε))) ^ x * (∫ ω in eventA β μ
        ε N, Real.exp (returnExponent β Z N ω) ∂P) * (k₂ ^ (1 + ε) * (1 / (n : ℝ) ^ p)) := by
        dsimp [C, n]; ring
    _ ≤ (1 - Real.exp (-(μ - ε))) ^ x * (∫ ω in eventA β μ ε N, Real.exp (returnExponent β Z N ω)
      ∂P) * seqL P Z μ ε n := mul_le_mul_of_nonneg_left h_rpow (mul_nonneg hpow_pos.le hK_pos.le)
    _ ≤ (1 - Real.exp (-(μ - ε))) ^ x * (∫ ω in eventA β μ ε N, Real.exp (returnExponent β Z N ω)
      ∂P) * (∫ ω, Real.exp (∑ i ∈ Finset.Icc (N + 1) n, (Z (i + 1) ω : ℝ) * Real.log (1 -
        Real.exp (-(i : ℝ) * (μ - ε)))) ∂P) := mul_le_mul_of_nonneg_left (seqL_le_tail_integral
        hZ_meas hε_pos hεμ N n hN_large) (mul_nonneg hpow_pos.le hK_pos.le)
    _ ≤ ∫ ω, (1 - forwardSurvivalProd β (n + 1) ω) ^ x * Real.exp (returnExponent β Z n ω) ∂P :=
      integral_pow_mul_exp_returnExponent_ge hH1 hβ_meas hβ_bounds hZ_meas hZ_indep hεμ hNn x
/-- **Theorem 1 (Divergence of the Return Integral Series)** (`main.tex:83-90, 238-387`). -/
theorem thm1_not_summable_returnIntegral {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
  [IsProbabilityMeasure P] {β : ℕ → Ω → ℝ} {Z : ℕ → Ω → ℕ} {μ : ℝ} (hH1 : Hypothesis1 P β Z)
  (hβ_meas : ∀ j, Measurable (β j)) (hβ_indep : iIndepFun β P) (hβ_ident : ∀ j, IdentDistrib (β j)
  (β 1) P P) (hβ_bounds : ∀ j, ∀ᵐ ω ∂P, 0 < β j ω ∧ β j ω < 1) (hZ_meas : ∀ i, Measurable (Z i))
  (hZ_indep : iIndepFun Z P) (hZ_ident : ∀ i, IdentDistrib (Z i) (Z 1) P P) (hμ :
  HasFiniteLogEnvironmentMoment P (β 1) μ) (hlim : limsup (fun t : ℝ ↦ t * logTailProb P (Z 1) t)
  atTop < μ) (hbdd : IsBoundedUnder (· ≤ ·) atTop (fun t : ℝ ↦ t * logTailProb P (Z 1) t) :=
  by isBoundedDefault) : ¬ Summable (fun n : ℕ ↦ returnIntegral P β Z n) := by
  simpa [returnIntegral_def] using not_summable_integral_pow_mul_exp_returnExponent hH1 hβ_meas
    hβ_indep hβ_ident hβ_bounds hZ_meas hZ_indep hZ_ident hμ hlim hbdd 0
private lemma catastropheKernel_real_singleton_eq_integral {Ω : Type*} [MeasurableSpace Ω] {P :
  Measure Ω} [IsProbabilityMeasure P] {ν : Measure (unitInterval × ℕ)} {q : Ω → unitInterval × ℕ}
  (hq_meas : Measurable q) (hq_law : P.map q = ν) (x y : ℕ) : (catastropheKernel ν x).real {y} = ∫
  ω, (catastropheStepMeasure x (q ω)).real {y} ∂P := by
  have h_meas_enn := measurable_catastropheStepMeasure_singleton x y; have h_meas_real :=
    ENNReal.measurable_toReal.comp (h_meas_enn.comp hq_meas)
  have h_int : Integrable (fun ω : Ω ↦ (catastropheStepMeasure x (q ω)).real {y}) P :=
    (integrable_const (1 : ℝ)).mono' h_meas_real.aestronglyMeasurable (Filter.Eventually.of_forall
    fun ω ↦ by
    rw [Real.norm_of_nonneg measureReal_nonneg]; exact (measureReal_mono (Set.subset_univ
      _)).trans_eq probReal_univ)
  have h_ofReal : ENNReal.ofReal (∫ ω, (catastropheStepMeasure x (q ω)).real {y} ∂P) =
    catastropheKernel ν x {y} := by
    rw [ofReal_integral_eq_lintegral_ofReal h_int (Filter.Eventually.of_forall fun _ ↦
      measureReal_nonneg), catastropheKernel_apply, ← hq_law, lintegral_map h_meas_enn hq_meas];
      exact lintegral_congr fun _ ↦
      by rw [Measure.real, ENNReal.ofReal_toReal (measure_ne_top _ _)]
  rw [Measure.real, ← h_ofReal, ENNReal.toReal_ofReal (integral_nonneg fun _ ↦
    measureReal_nonneg)]
private lemma catastropheKernel_pow_real_singleton_ge {Ω : Type*} [MeasurableSpace Ω] {P : Measure
  Ω} [IsProbabilityMeasure P] {ν : Measure (unitInterval × ℕ)} [IsProbabilityMeasure ν] {q : ℕ → Ω
  → unitInterval × ℕ} (hq_meas : ∀ i, Measurable (q i)) (hq_indep : iIndepFun q P) (hq_law : ∀ i,
  P.map (q i) = ν) (hH1 : Hypothesis1 P (fun i ω ↦ ((q i ω).1 : ℝ)) (fun i ω ↦ (q i ω).2)) {k₀ :
  ℕ} (hβ_bounds : ∀ i, ∀ᵐ ω ∂P, 0 < ((q i ω).1 : ℝ) ∧ ((q i ω).1 : ℝ) < 1) (m : ℕ) : ∀ x : ℕ,
  P.real {ω | (q 1 ω).2 = k₀} * ∫ ω, (1 - forwardSurvivalProd (fun i ω ↦ ((q i ω).1 : ℝ)) (m + 1)
  ω) ^ x * Real.exp (returnExponent (fun i ω ↦ ((q i ω).1 : ℝ)) (fun i ω ↦ (q i ω).2) m ω) ∂P ≤
  (((catastropheKernel ν) ^ (m + 1)) x).real {k₀} := by
  let β : ℕ → Ω → ℝ := fun i ω ↦ ((q i ω).1 : ℝ); let Z : ℕ → Ω → ℕ := fun i ω ↦ (q i ω).2; have
    hβ_meas : ∀ j, Measurable (β j) := fun j ↦ measurable_subtype_coe.comp (measurable_fst.comp
    (hq_meas j)); have hZ_meas : ∀ i, Measurable (Z i) := fun i ↦ measurable_snd.comp (hq_meas i);
    change ∀ x : ℕ, P.real {ω | Z 1 ω = k₀} * ∫ ω, (1 - forwardSurvivalProd β (m + 1) ω) ^ x *
    Real.exp (returnExponent β Z m ω) ∂P ≤ (((catastropheKernel ν) ^ (m + 1)) x).real {k₀}
  induction m with
  | zero =>
    intro x; rw [zero_add, pow_one, catastropheKernel_real_singleton_eq_integral (hq_meas 1)
      (hq_law 1) x k₀]; have h_fsp : ∀ ω, forwardSurvivalProd β 1 ω = β 1 ω := fun ω ↦
      (by rw [forwardSurvivalProd_def, Finset.Icc_self, Finset.prod_singleton]); simp only [h_fsp,
      returnExponent_zero, Real.exp_zero, mul_one]; have hset : MeasurableSet {ω | Z 1 ω = k₀} :=
      (measurableSet_singleton k₀).preimage (hZ_meas 1); let I_Z : Ω → ℝ := {ω | Z 1 ω =
      k₀}.indicator 1; have hIZ_eq : I_Z = ((({k₀} : Set ℕ).indicator (1 : ℕ → ℝ)) ∘ Z 1) :=
      (by ext ω; by_cases h : Z 1 ω = k₀ <;> simp [I_Z, h])
    have hind_1 : IndepFun I_Z (fun ω ↦ (1 - β 1 ω) ^ x) P := by
      rw [hIZ_eq]; exact (((hypothesis1_iff P β Z).mp hH1).symm.comp ((measurable_const.indicator
        (measurableSet_singleton k₀)).comp (measurable_pi_apply 1)) (((measurable_const.sub
        measurable_id).pow_const x).comp (measurable_pi_apply 1)))
    have hIZ_int : Integrable I_Z P := (integrable_indicator_iff hset).mpr integrableOn_const
    have hβx_int : Integrable (fun ω ↦ (1 - β 1 ω) ^ x) P := by
      simpa [h_fsp, returnExponent_zero] using integrable_pow_mul_exp_returnExponent hβ_meas
        hβ_bounds hZ_meas 0 x
    have h_ind_eq : P.real {ω | Z 1 ω = k₀} * ∫ ω, (1 - β 1 ω) ^ x ∂P = ∫ ω, I_Z ω * (1 - β 1 ω) ^
      x ∂P := by
      rw [← integral_indicator_one hset, ← hind_1.integral_fun_mul_eq_mul_integral
        hIZ_int.aestronglyMeasurable hβx_int.aestronglyMeasurable]
    rw [h_ind_eq]; refine integral_mono (hind_1.integrable_mul hIZ_int hβx_int) (by
      have h_meas_real := ENNReal.measurable_toReal.comp
        ((measurable_catastropheStepMeasure_singleton x k₀).comp (hq_meas 1))
      exact (integrable_const (1 : ℝ)).mono' h_meas_real.aestronglyMeasurable
        (Filter.Eventually.of_forall fun ω ↦ by
          rw [Real.norm_of_nonneg measureReal_nonneg]
          exact (measureReal_mono (Set.subset_univ _)).trans_eq probReal_univ)) fun ω ↦ ?_
    dsimp [I_Z]; by_cases h : Z 1 ω = k₀
    · have hmem : ω ∈ {ω | Z 1 ω = k₀} := h
      rw [Set.indicator_of_mem hmem, Pi.one_apply, one_mul,
        catastropheStepMeasure_real_singleton]; change (1 - β 1 ω) ^ x ≤ if Z 1 ω ≤ k₀ then
        (binomial x (q 1 ω).1).real {k₀ - Z 1 ω} else 0; rw [h]; simp [Measure.real,
        binomial_singleton, β, ENNReal.toReal_ofReal (pow_nonneg (unitInterval.one_sub_nonneg (q 1
        ω).1) x)]
    · rw [Set.indicator_of_notMem h, zero_mul]; exact measureReal_nonneg
  | succ m ih =>
    intro x
    have h_ck : ((catastropheKernel ν) ^ (m + 2)) x {k₀} = ∑' y : ℕ, ((catastropheKernel ν) ^ (m +
      1)) y {k₀} * catastropheKernel ν x {y} := by
      have h1 : m + 2 = 1 + (m + 1) := (by omega); rw [h1, Kernel.pow_add_apply_eq_lintegral
        (catastropheKernel ν) 1 (m + 1) x (measurableSet_singleton k₀), pow_one,
        lintegral_countable']
    let X : ℕ → Ω → ℝ := fun y ω ↦ (catastropheStepMeasure x (q (m + 2) ω)).real {y}
    let Y : ℕ → Ω → ℝ := fun y ω ↦ (1 - forwardSurvivalProd β (m + 1) ω) ^ y * Real.exp
      (returnExponent β Z m ω); have hXY_indep : ∀ y : ℕ, IndepFun (X y) (Y y) P := fun y ↦ by
      let S : Finset ℕ := {m + 2}; let T : Finset ℕ := Finset.Icc 1 (m + 1); have hST : Disjoint S
        T := (by rw [Finset.disjoint_singleton_left, Finset.mem_Icc]; omega); have hind_ST :=
        hq_indep.indepFun_finset S T hST hq_meas; let evalT : ℕ → (T → unitInterval × ℕ) →
        unitInterval × ℕ := fun j v ↦ if hj : j ∈ T then v ⟨j, hj⟩ else ((0 : unitInterval), 0)
      have hevalT_meas : ∀ j : ℕ, Measurable (evalT j) := fun j ↦ by
        dsimp [evalT]; split_ifs with hj
        · exact measurable_pi_apply (⟨j, hj⟩ : T)
        · exact measurable_const
      let β' : ℕ → (T → unitInterval × ℕ) → ℝ := fun j v ↦ ((evalT j v).1 : ℝ); let Z' : ℕ → (T →
        unitInterval × ℕ) → ℕ := fun j v ↦ (evalT j v).2; let iS : S := ⟨m + 2,
        Finset.mem_singleton_self _⟩; let fS : (S → unitInterval × ℕ) → ℝ := fun u ↦
        (catastropheStepMeasure x (u iS)).real {y}; let fT : (T → unitInterval × ℕ) → ℝ := fun v ↦
        (1 - forwardSurvivalProd β' (m + 1) v) ^ y * Real.exp (returnExponent β' Z' m v); have
        hfS_meas : Measurable fS := ENNReal.measurable_toReal.comp
        ((measurable_catastropheStepMeasure_singleton x y).comp (measurable_pi_apply iS))
      have hfT_meas : Measurable fT := by
        have hβ'_meas : ∀ j, Measurable (β' j) := fun j ↦ measurable_subtype_coe.comp
          (measurable_fst.comp (hevalT_meas j)); have hZ'_meas : ∀ i, Measurable (Z' i) := fun i ↦
          measurable_snd.comp (hevalT_meas i); dsimp [fT]; rw [funext (forwardSurvivalProd_def β'
          (m + 1))]; exact ((measurable_const.sub (Finset.measurable_prod _ fun j _ ↦ hβ'_meas
          j)).pow_const y).mul (Real.measurable_exp.comp (measurable_returnExponent hβ'_meas
          hZ'_meas m))
      have hX_eq : X y = fS ∘ (fun ω (i : S) ↦ q i ω) := rfl
      have hY_eq : Y y = fT ∘ (fun ω (j : T) ↦ q j ω) := by
        ext ω; dsimp [Y, fT, Function.comp_apply]
        have hfsp_eq : ∀ i ≤ m + 1, forwardSurvivalProd β' i (fun j : T ↦ q j ω) =
          forwardSurvivalProd β i ω := by
          intro i hi; rw [forwardSurvivalProd_def, forwardSurvivalProd_def]
          refine Finset.prod_congr rfl fun j hj ↦ ?_
          dsimp [β', evalT, β]; rw [ite_eq_left_iff.mpr fun h ↦ (h (Finset.Icc_subset_Icc_right hi
            hj)).elim]
        rw [hfsp_eq (m + 1) le_rfl]; congr 2; rw [returnExponent_def, returnExponent_def]
        refine Finset.sum_congr rfl fun i hi ↦ ?_
        have hi1T : i + 1 ∈ T := Finset.mem_Icc.mpr ⟨by rw [Finset.mem_Icc] at hi; omega,
          by rw [Finset.mem_Icc] at hi; omega⟩; have hZ_eq : Z' (i + 1) (fun j : T ↦ q j ω) = Z (i
          + 1) ω := (by dsimp [Z', evalT, Z]; rw [ite_eq_left_iff.mpr fun h ↦ (h hi1T).elim]); rw
          [hZ_eq, hfsp_eq i (by rw [Finset.mem_Icc] at hi; omega)]
      rw [hX_eq, hY_eq]; exact hind_ST.comp hfS_meas hfT_meas
    have hX_int : ∀ y : ℕ, Integrable (X y) P := fun y ↦ (integrable_const (1 : ℝ)).mono'
      (ENNReal.measurable_toReal.comp ((measurable_catastropheStepMeasure_singleton x y).comp
      (hq_meas (m + 2)))).aestronglyMeasurable (Filter.Eventually.of_forall fun ω ↦ by
      rw [Real.norm_of_nonneg measureReal_nonneg]; exact (measureReal_mono (Set.subset_univ
        _)).trans_eq probReal_univ)
    have hY_int : ∀ y : ℕ, Integrable (Y y) P := integrable_pow_mul_exp_returnExponent hβ_meas
      hβ_bounds hZ_meas m; have hXY_int : ∀ y : ℕ, Integrable (fun ω ↦ X y ω * Y y ω) P := fun y ↦
      (hXY_indep y).integrable_mul (hX_int y) (hY_int y)
    have h_sum_kernel : Summable (fun y : ℕ ↦ (catastropheKernel ν x).real {y}) := by
      have h_eq : (fun y : ℕ ↦ (catastropheKernel ν x).real {y}) = fun y : ℕ ↦ (catastropheKernel
        ν x).real {y} * (1 : ℝ) ^ y := (by ext y; simp); rw [h_eq]; exact (hasSum_pgf
        (catastropheKernel ν x) (by norm_num)).summable
    have h_norm_sum : Summable (fun y : ℕ ↦ ∫ ω, ‖X y ω * Y y ω‖ ∂P) := by
      have hae_β : ∀ᵐ ω ∂P, ∀ j ∈ Finset.Icc 1 (m + 1), 0 < β j ω ∧ β j ω < 1 := (ae_ball_iff
        (Finset.countable_toSet _)).mpr fun j _ ↦ hβ_bounds j; refine Summable.of_nonneg_of_le
        (fun y ↦ integral_nonneg fun _ ↦ norm_nonneg _) (fun y ↦ ?_) h_sum_kernel; rw
        [catastropheKernel_real_singleton_eq_integral (hq_meas (m + 2)) (hq_law (m + 2)) x y]
      refine integral_mono_ae (hXY_int y).norm (hX_int y) ?_
      filter_upwards [hae_β] with ω hω; rcases forwardSurvivalProd_pos_and_le_one β hω with ⟨hpos,
        hle1⟩; have hpow_nonneg : 0 ≤ (1 - forwardSurvivalProd β (m + 1) ω) ^ y := pow_nonneg
        (by linarith) y; have hexp_le : Real.exp (returnExponent β Z m ω) ≤ 1 :=
        Real.exp_le_one_iff.mpr (returnExponent_nonpos β Z fun j hj ↦ hω j
        (Finset.Icc_subset_Icc_right (Nat.le_succ m) hj)); have hY_nonneg : 0 ≤ Y y ω :=
        mul_nonneg hpow_nonneg (Real.exp_pos _).le; have hY_le : Y y ω ≤ 1 :=
        (mul_le_of_le_one_right hpow_nonneg hexp_le).trans (pow_le_one₀ (by linarith)
        (by linarith)); rw [Real.norm_of_nonneg (mul_nonneg measureReal_nonneg hY_nonneg)]; exact
        mul_le_of_le_one_right measureReal_nonneg hY_le
    have h_mul_int : ∀ y : ℕ, (catastropheKernel ν x).real {y} * ∫ ω, Y y ω ∂P = ∫ ω, X y ω * Y y
      ω ∂P := fun y ↦ by
      rw [catastropheKernel_real_singleton_eq_integral (hq_meas (m + 2)) (hq_law (m + 2)) x y];
        exact ((hXY_indep y).integral_fun_mul_eq_mul_integral (hX_int y).aestronglyMeasurable
        (hY_int y).aestronglyMeasurable).symm
    have h_tsum_eq : (∑' y : ℕ, (catastropheKernel ν x).real {y} * ∫ ω, Y y ω ∂P) = ∫ ω, (1 -
      forwardSurvivalProd β (m + 2) ω) ^ x * Real.exp (returnExponent β Z (m + 1) ω) ∂P := by
      simp_rw [h_mul_int]; rw [integral_tsum_of_summable_integral_norm hXY_int h_norm_sum]
      have hae_β : ∀ᵐ ω ∂P, ∀ j ∈ Finset.Icc 1 (m + 2), 0 < β j ω ∧ β j ω < 1 := (ae_ball_iff
        (Finset.countable_toSet _)).mpr fun j _ ↦ hβ_bounds j; refine integral_congr_ae ?_
      filter_upwards [hae_β] with ω hω; have h_factor : (∑' y : ℕ, X y ω * Y y ω) = (∑' y : ℕ, X y
        ω * (1 - forwardSurvivalProd β (m + 1) ω) ^ y) * Real.exp (returnExponent β Z m ω) :=
        (by simp_rw [Y, ← mul_assoc]; exact tsum_mul_right); rw [h_factor]; have hsub_m1 :
        Finset.Icc 1 (m + 1) ⊆ Finset.Icc 1 (m + 2) := Finset.Icc_subset_Icc_right (Nat.le_succ
        _); have hfsp_pos : 0 < forwardSurvivalProd β (m + 1) ω :=
        (forwardSurvivalProd_pos_and_le_one β (fun j hj ↦ hω j (hsub_m1 hj))).1; have hfsp_lt :
        forwardSurvivalProd β (m + 1) ω < 1 := forwardSurvivalProd_lt_one β (by omega) (fun j hj ↦
        hω j (hsub_m1 hj)); have h_abs : |1 - forwardSurvivalProd β (m + 1) ω| ≤ 1 :=
        (by rw [abs_of_pos (by linarith)]; linarith); have h_pgf := (pgf_eq_tsum
        (catastropheStepMeasure x (q (m + 2) ω)) h_abs).symm; dsimp [X]; rw [h_pgf,
        pgf_catastropheStepMeasure]; have h_step : 1 - ((q (m + 2) ω).1 : ℝ) + ((q (m + 2) ω).1 :
        ℝ) * (1 - forwardSurvivalProd β (m + 1) ω) = 1 - forwardSurvivalProd β (m + 2) ω :=
        (by rw [forwardSurvivalProd_succ β (m + 1) ω]; dsimp [β]; ring)
      have h_pow_exp : (1 - forwardSurvivalProd β (m + 1) ω) ^ (q (m + 2) ω).2 = Real.exp ((Z (m +
        2) ω : ℝ) * Real.log (1 - forwardSurvivalProd β (m + 1) ω)) := by
        dsimp [Z]; rw [← Real.rpow_natCast, Real.rpow_def_of_pos (by linarith), mul_comm]
      have h_ret_succ : returnExponent β Z (m + 1) ω = returnExponent β Z m ω + (Z (m + 2) ω : ℝ)
        * Real.log (1 - forwardSurvivalProd β (m + 1) ω) := by
        rw [returnExponent_def, returnExponent_def]; have hIcc : Finset.Icc 1 (m + 1) = insert (m
          + 1) (Finset.Icc 1 m) :=
          (by ext i; simp only [Finset.mem_Icc, Finset.mem_insert]; omega); rw [hIcc,
          Finset.sum_insert (by simp), add_comm]
      rw [h_step, h_pow_exp, h_ret_succ, Real.exp_add]; ring
    have h_sum_rhs : Summable (fun y : ℕ ↦ (catastropheKernel ν x).real {y} * ∫ ω, Y y ω ∂P) := by
      simp_rw [h_mul_int]; exact (hasSum_integral_of_summable_integral_norm hXY_int
        h_norm_sum).summable
    have hY_nonneg : ∀ y : ℕ, 0 ≤ ∫ ω, Y y ω ∂P := fun y ↦ by
      rw [← mul_nonneg_iff_of_pos_right (show 0 < (1 : ℝ) by norm_num)]
      have hae_β : ∀ᵐ ω ∂P, ∀ j ∈ Finset.Icc 1 (m + 1), 0 < β j ω ∧ β j ω < 1 := (ae_ball_iff
        (Finset.countable_toSet _)).mpr fun j _ ↦ hβ_bounds j; have : 0 ≤ᵐ[P] Y y := by
        filter_upwards [hae_β] with ω hω; exact mul_nonneg (pow_nonneg (sub_nonneg.mpr
          (forwardSurvivalProd_pos_and_le_one β hω).2) y) (Real.exp_pos _).le
      linarith [integral_nonneg_of_ae this]
    have h_enn_ge : ENNReal.ofReal (P.real {ω | Z 1 ω = k₀} * ∫ ω, (1 - forwardSurvivalProd β (m +
      2) ω) ^ x * Real.exp (returnExponent β Z (m + 1) ω) ∂P) ≤ ((catastropheKernel ν) ^ (m + 2))
      x {k₀} := by
      rw [h_ck, ← h_tsum_eq, ← tsum_mul_left, ENNReal.ofReal_tsum_of_nonneg (fun y ↦ mul_nonneg
        measureReal_nonneg (mul_nonneg measureReal_nonneg (hY_nonneg y))) (h_sum_rhs.mul_left _)]
      refine tsum_le_tsum fun y ↦ ?_
      rw [← mul_assoc, mul_comm (P.real {ω | Z 1 ω = k₀}) ((catastropheKernel ν x).real {y}),
        mul_assoc, mul_comm ((catastropheKernel ν x).real {y}), ENNReal.ofReal_mul (mul_nonneg
        measureReal_nonneg (hY_nonneg y)), Measure.real_def (catastropheKernel ν x),
        ENNReal.ofReal_toReal (measure_ne_top _ _)]; refine mul_le_mul_of_nonneg_right ?_ zero_le;
        rw [← ENNReal.ofReal_toReal (measure_ne_top (((catastropheKernel ν) ^ (m + 1)) y) {k₀})];
        exact ENNReal.ofReal_le_ofReal (ih y)
    have h_toReal := ENNReal.toReal_mono (measure_ne_top _ _) h_enn_ge
    have h_nonneg : 0 ≤ P.real {ω | Z 1 ω = k₀} * ∫ ω, (1 - forwardSurvivalProd β (m + 2) ω) ^ x *
      Real.exp (returnExponent β Z (m + 1) ω) ∂P := by
      rw [← h_tsum_eq]; exact mul_nonneg measureReal_nonneg (tsum_nonneg fun y ↦ mul_nonneg
        measureReal_nonneg (hY_nonneg y))
    rwa [ENNReal.toReal_ofReal h_nonneg, ← Measure.real] at h_toReal
/-- **Theorem 1 (Recurrence of the Binomial Catastrophe Model)** (`main.tex:83-90, 238-387`). -/
theorem thm1_isRecurrent {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {ν : Measure (unitInterval × ℕ)} [IsProbabilityMeasure ν] {q : ℕ → Ω → unitInterval × ℕ} {μ : ℝ}
  {k₀ : ℕ} (hk₀ : 1 ≤ k₀) (hν_pos : 0 < ν {r : unitInterval × ℕ | (r.1 : ℝ) ∈ Set.Ioo (0 : ℝ) 1 ∧
  r.2 = k₀}) (hq_meas : ∀ i, Measurable (q i)) (hq_indep : iIndepFun q P) (hq_law : ∀ i, P.map (q
  i) = ν) (hH1 : Hypothesis1 P (fun i ω ↦ ((q i ω).1 : ℝ)) (fun i ω ↦ (q i ω).2)) (hβ_bounds : ∀
  i, ∀ᵐ ω ∂P, 0 < ((q i ω).1 : ℝ) ∧ ((q i ω).1 : ℝ) < 1) (hμ : HasFiniteLogEnvironmentMoment P
  (fun ω ↦ ((q 1 ω).1 : ℝ)) μ) (hlim : limsup (fun t : ℝ ↦ t * logTailProb P (fun ω ↦ (q 1 ω).2) t)
  atTop < μ) (hbdd : IsBoundedUnder (· ≤ ·) atTop (fun t : ℝ ↦ t * logTailProb P (fun ω ↦ (q 1
  ω).2) t) := by isBoundedDefault) {x : ℕ} (hx : k₀ ≤ x) : (catastropheKernel ν).IsRecurrent x := by
  have hZ_k₀_pos : 0 < P.real {ω | (q 1 ω).2 = k₀} := by
    rw [Measure.real]; refine ENNReal.toReal_pos ((lt_of_lt_of_le hν_pos ?_).ne') (measure_ne_top P
      _); rw [← hq_law 1]; exact (measure_mono (s := {r | (r.1 : ℝ) ∈ Set.Ioo (0 : ℝ) 1 ∧ r.2 = k₀})
      (t := Prod.snd ⁻¹' {k₀}) fun _ hr ↦ Set.mem_singleton_iff.mpr hr.2).trans_eq
      (Measure.map_apply (hq_meas 1) ((measurableSet_singleton k₀).preimage measurable_snd))
  rw [isRecurrent_catastropheKernel_iff_base hk₀ hν_pos hx, Kernel.isRecurrent_iff_tsum_eq_top];
    let β : ℕ → Ω → ℝ := fun i ω ↦ ((q i ω).1 : ℝ); let Z : ℕ → Ω → ℕ := fun i ω ↦ (q i ω).2; have
    hβ_meas : ∀ j, Measurable (β j) := fun j ↦ measurable_subtype_coe.comp (measurable_fst.comp
    (hq_meas j)); have hZ_meas : ∀ i, Measurable (Z i) := fun i ↦ measurable_snd.comp (hq_meas i);
    have hβ_indep : iIndepFun β P := hq_indep.comp (fun _ r ↦ (r.1 : ℝ)) (fun _ ↦
    measurable_subtype_coe.comp measurable_fst); have hZ_indep : iIndepFun Z P := hq_indep.comp
    (fun _ r ↦ r.2) (fun _ ↦ measurable_snd); have hq_ident : ∀ i, IdentDistrib (q i) (q 1) P P :=
    fun i ↦ ⟨(hq_meas i).aemeasurable, (hq_meas 1).aemeasurable, (hq_law i).trans (hq_law
    1).symm⟩; have hβ_ident : ∀ j, IdentDistrib (β j) (β 1) P P := fun j ↦ (hq_ident j).comp
    (measurable_subtype_coe.comp measurable_fst); have hZ_ident : ∀ i, IdentDistrib (Z i) (Z 1) P
    P := fun i ↦ (hq_ident i).comp measurable_snd; have hnot_sum :=
    not_summable_integral_pow_mul_exp_returnExponent hH1 hβ_meas hβ_indep hβ_ident hβ_bounds
    hZ_meas hZ_indep hZ_ident hμ hlim hbdd k₀; by_contra h_ne_top; apply hnot_sum; have h_sum_real
    : Summable (fun n : ℕ ↦ (((catastropheKernel ν) ^ n) k₀).real {k₀}) := ENNReal.summable_toReal
    h_ne_top; rw [← summable_mul_left_iff hZ_k₀_pos.ne']; refine Summable.of_nonneg_of_le (fun m ↦
    mul_nonneg hZ_k₀_pos.le ?_) (fun m ↦ catastropheKernel_pow_real_singleton_ge hq_meas hq_indep
    hq_law hH1 hβ_bounds m k₀) (h_sum_real.comp_injective (add_left_injective 1))
  have hae_β : ∀ᵐ ω ∂P, ∀ j ∈ Finset.Icc 1 (m + 1), 0 < β j ω ∧ β j ω < 1 := (ae_ball_iff
    (Finset.countable_toSet _)).mpr fun j _ ↦ hβ_bounds j; refine integral_nonneg_of_ae ?_
  filter_upwards [hae_β] with ω hω; exact mul_nonneg (pow_nonneg (sub_nonneg.mpr
    (forwardSurvivalProd_pos_and_le_one β hω).2) k₀) (Real.exp_pos _).le
end Papers.arxiv_2211_14193
