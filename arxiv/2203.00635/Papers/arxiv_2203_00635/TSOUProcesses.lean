module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Michael Grabchak, Piergiacomo Sabino,
   "Efficient Simulation of $p$-Tempered $\alpha$-Stable OU Processes", arXiv:2203.00635,
   https://arxiv.org/abs/2203.00635. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2203_00635.OUProcesses
public import Papers.arxiv_2203_00635.IncompleteGammaMix

import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# TSOU Process Transition Distribution (Theorem 4.1)

Formalization under standard Lean axioms of Theorem 4.1 (, eq. (16), L552–577)
and the $\alpha = 0$ remark (L579) of `arXiv:2203.00635v1`.
-/

public section
noncomputable section

namespace Papers.arxiv_2203_00635

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal Real InnerProductSpace Topology ProbabilityTheory

private abbrev Euc (d : ℕ) := EuclideanSpace ℝ (Fin d)

/-! ### Theorem 4.1 (, L552–577) & $\alpha = 0$ Remark (L579) -/

/-- Iterated convolution of a finite list of measures on $\mathbb{R}^d$. -/
@[expose] def convMeasureList {d : ℕ} : List (Measure (EuclideanSpace ℝ (Fin d))) →
    Measure (EuclideanSpace ℝ (Fin d))
  | [] => Measure.dirac 0
  | μ :: ms => μ ∗ convMeasureList ms

theorem isProbabilityMeasure_convMeasureList {d : ℕ}
    (ms : List (Measure (EuclideanSpace ℝ (Fin d))))
    (h : ∀ μ ∈ ms, IsProbabilityMeasure μ) : IsProbabilityMeasure (convMeasureList ms) := by
  induction ms with
  | nil => rw [convMeasureList]; infer_instance
  | cons μ ms ih =>
    have := h μ List.mem_cons_self
    have := ih fun ν hν ↦ h ν (List.mem_cons_of_mem _ hν)
    rw [convMeasureList]; infer_instance

theorem charFun_convMeasureList {d : ℕ} (ms : List (Measure (EuclideanSpace ℝ (Fin d))))
    (h : ∀ μ ∈ ms, IsProbabilityMeasure μ) (z : EuclideanSpace ℝ (Fin d)) :
    charFun (convMeasureList ms) z = (ms.map (fun μ ↦ charFun μ z)).prod := by
  induction ms with
  | nil => simp [convMeasureList, charFun_dirac]
  | cons μ ms ih =>
    have h1 := h μ List.mem_cons_self
    have h2 : ∀ ν ∈ ms, IsProbabilityMeasure ν := fun ν hν ↦ h ν (List.mem_cons_of_mem _ hν)
    have := isProbabilityMeasure_convMeasureList ms h2
    rw [convMeasureList, charFun_conv, ih h2, List.map_cons, List.prod_cons]

/-- Truncation index $\gamma = 1 + \lfloor \alpha / p \rfloor$ for Theorem 4.1 ($\alpha \ge 0$). -/
@[expose] def tsouGamma (α p : ℝ) : ℕ := 1 + ⌊α / p⌋₊

theorem tsouGamma_def (α p : ℝ) : tsouGamma α p = 1 + ⌊α / p⌋₊ := rfl

theorem one_le_tsouGamma (α p : ℝ) : 1 ≤ tsouGamma α p := Nat.le_add_right 1 _

theorem alpha_lt_mul_tsouGamma {α p : ℝ} (hp : 0 < p) : α < p * (tsouGamma α p : ℝ) := by
  rw [tsouGamma_def, Nat.cast_add, Nat.cast_one, add_comm 1, mul_comm, ← div_lt_iff₀ hp]
  exact Nat.lt_floor_add_one (α / p)

/-- Scaled Rosiński measure $R_0(dx) = (1 - e^{-\alpha\lambda t}) R(dx)$ in Theorem 4.1. -/
@[expose] def tsouRosinski0 {d : ℕ} (lam α t : ℝ) (R : Measure (EuclideanSpace ℝ (Fin d))) :
    Measure (EuclideanSpace ℝ (Fin d)) :=
  ENNReal.ofReal (1 - Real.exp (-α * lam * t)) • R

/-- Scaled Rosiński measure $R_n(dx) = \frac{1}{n!}(1 - e^{-p\lambda t})^n R(dx)$ in Theorem 4.1. -/
@[expose] def tsouRosinskiN {d : ℕ} (lam p t : ℝ) (R : Measure (EuclideanSpace ℝ (Fin d))) (n : ℕ) :
    Measure (EuclideanSpace ℝ (Fin d)) :=
  ENNReal.ofReal ((1 - Real.exp (-p * lam * t)) ^ n / (Nat.factorial n : ℝ)) • R

/-- Compound Poisson jump law of $V_1 \cdot W_1$ with $V_1 \sim R^1$ and
$W_1 \sim \mathrm{IGa}(\alpha, \gamma, p, e^{p\lambda t})$ in Theorem 4.1. -/
@[expose] def tsouJumpMeasure {d : ℕ} (lam α p t : ℝ) (R : Measure (EuclideanSpace ℝ (Fin d))) :
    Measure (EuclideanSpace ℝ (Fin d)) :=
  ((normalizedMeasure R).prod
    (igaMeasure α (tsouGamma α p : ℝ) p (Real.exp (p * lam * t)))).map fun q ↦ q.2 • q.1

/-- Deterministic drift correction $b_0$ in Theorem 4.1. -/
@[expose] def tsouDriftShift0 {d : ℕ} (lam α p t : ℝ) (R : Measure (EuclideanSpace ℝ (Fin d))) :
    EuclideanSpace ℝ (Fin d) :=
  if 1 ≤ α then
    (Real.exp (-α * lam * t) *
      igaConstK (α - 1) (tsouGamma α p : ℝ) p (Real.exp (p * lam * t))) • ∫ x, x ∂R
  else 0

/-- Deterministic drift correction $b_n$ ($1 \le n \le \gamma - 1$) in Theorem 4.1. -/
@[expose] def tsouDriftShiftN {d : ℕ} (lam α p t : ℝ) (R : Measure (EuclideanSpace ℝ (Fin d)))
  (n : ℕ) :
    EuclideanSpace ℝ (Fin d) :=
  if 1 ≤ α ∧ α < 1 + (n : ℝ) * p then
    (Real.exp (-lam * t) * p⁻¹ * Real.Gamma ((1 - α + (n : ℝ) * p) / p)) •
      ∫ x, x ∂(tsouRosinskiN lam p t R n)
  else 0

/-- Exact transition distribution (16) of a $d$-dimensional TSOU
process in Theorem 4.1. -/
@[expose] def tsouTransitionDecompMeasure {d : ℕ} (lam α p : ℝ)
    (R : Measure (EuclideanSpace ℝ (Fin d))) (b : EuclideanSpace ℝ (Fin d))
    (t : ℝ) (y : EuclideanSpace ℝ (Fin d)) :
    Measure (EuclideanSpace ℝ (Fin d)) :=
  let γ := tsouGamma α p
  let shift : EuclideanSpace ℝ (Fin d) :=
    Real.exp (-lam * t) • y + (1 - Real.exp (-lam * t)) • b -
      tsouDriftShift0 lam α p t R - ∑ n ∈ Finset.Icc 1 (γ - 1), tsouDriftShiftN lam α p t R n
  let rate : ℝ≥0 := Real.toNNReal (Real.exp (-α * lam * t) * R.real univ *
    igaConstK α (γ : ℝ) p (Real.exp (p * lam * t)))
  let seriesPart : Measure (EuclideanSpace ℝ (Fin d)) :=
    convMeasureList ((List.range (γ - 1)).map fun i ↦
      (tsMeasure (α - ((i + 1 : ℕ) : ℝ) * p) p (tsouRosinskiN lam p t R (i + 1)) 0).map
        (fun x ↦ Real.exp (-lam * t) • x))
  Measure.dirac shift ∗ tsMeasure α p (tsouRosinski0 lam α t R) 0 ∗ seriesPart ∗
    TauCeti.Probability.compoundPoissonMeasure rate (tsouJumpMeasure lam α p t R)

private lemma setIntegral_Ioo_rpow_mul_exp_neg : ∀ (n : ℕ) (x : ℝ), 0 ≤ x →
    ∫ u in Ioo (0 : ℝ) x, u ^ n * Real.exp (-u) =
      (Nat.factorial n : ℝ) * (1 - Real.exp (-x) * ∑ j ∈ Finset.range (n + 1),
        x ^ j / (Nat.factorial j : ℝ))
  | 0, x, hx => by
    have hd : ∀ u ∈ uIcc (0 : ℝ) x,
        HasDerivAt (fun t : ℝ ↦ -(Real.exp (-t))) (u ^ 0 * Real.exp (-u)) u := fun u _ ↦ by
      have h : HasDerivAt (fun t : ℝ ↦ -Real.exp (-t)) (-(Real.exp (-u) * -1)) u :=
        ((hasDerivAt_id u).neg.exp).neg
      simpa using h
    rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hx,
      intervalIntegral.integral_eq_sub_of_hasDerivAt hd
        ((by fun_prop : Continuous fun t : ℝ ↦ t ^ 0 * Real.exp (-t)).intervalIntegrable 0 x)]
    simp; ring
  | n + 1, x, hx => by
    have hd : ∀ u ∈ uIcc (0 : ℝ) x,
        HasDerivAt (fun t : ℝ ↦ -t ^ (n + 1) * Real.exp (-t))
          (u ^ (n + 1) * Real.exp (-u) - ((n + 1 : ℕ) : ℝ) * (u ^ n * Real.exp (-u))) u :=
            fun u _ ↦ by
      have hd1 : HasDerivAt (fun t : ℝ ↦ -(t ^ (n + 1))) (-((n + 1 : ℕ) : ℝ) * u ^ n) u := by
        have h : HasDerivAt (fun t : ℝ ↦ -(t ^ (n + 1)))
            (-(((n + 1 : ℕ) : ℝ) * u ^ (n + 1 - 1))) u := (hasDerivAt_pow (n + 1) u).neg
        exact h.congr_deriv (by rw [Nat.add_sub_cancel]; ring)
      have hd2 : HasDerivAt (fun t : ℝ ↦ Real.exp (-t)) (-Real.exp (-u)) u := by
        have h := (hasDerivAt_id u).neg.exp
        simpa using h
      convert hd1.mul hd2 using 1; ring
    have hint1 : IntervalIntegrable (fun u : ℝ ↦ u ^ (n + 1) * Real.exp (-u)) volume 0 x :=
      (by fun_prop : Continuous fun u : ℝ ↦ u ^ (n + 1) * Real.exp (-u)).intervalIntegrable 0 x
    have hint2 : IntervalIntegrable (fun u : ℝ ↦ ((n + 1 : ℕ) : ℝ) * (u ^ n * Real.exp (-u)))
        volume 0 x :=
      (by fun_prop : Continuous fun u : ℝ ↦
        ((n + 1 : ℕ) : ℝ) * (u ^ n * Real.exp (-u))).intervalIntegrable 0 x
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hd (hint1.sub hint2)
    have hih := setIntegral_Ioo_rpow_mul_exp_neg n x hx
    rw [intervalIntegral.integral_sub hint1 hint2, intervalIntegral.integral_const_mul] at hftc
    simp only [intervalIntegral.integral_of_le hx, integral_Ioc_eq_integral_Ioo, hih,
      ne_eq, Nat.add_eq_zero_iff, one_ne_zero, and_false, not_false_eq_true, zero_pow,
      neg_zero, zero_mul, sub_zero] at hftc
    rw [show ∫ u in Ioo (0 : ℝ) x, u ^ (n + 1) * Real.exp (-u) =
        -x ^ (n + 1) * Real.exp (-x) + ((n + 1 : ℕ) : ℝ) *
          ((Nat.factorial n : ℝ) * (1 - Real.exp (-x) *
            ∑ j ∈ Finset.range (n + 1), x ^ j / (Nat.factorial j : ℝ))) by linarith,
      Finset.sum_range_succ _ (n + 1)]
    have hfac1 : ((n + 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero n)
    have hfac2 : (Nat.factorial n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
    simp only [Nat.factorial_succ, Nat.cast_mul]
    field_simp [hfac1, hfac2]; ring

private lemma exp_sub_exp_mul_eq_sum {a η : ℝ} (ha : 0 ≤ a) (hη : 1 ≤ η) {γ : ℕ} (hγ : 1 ≤ γ) :
    Real.exp (-a) - Real.exp (-(a * η)) =
      (∑ n ∈ Finset.Icc 1 (γ - 1), (η - 1) ^ n / (Nat.factorial n : ℝ) * a ^ n *
        Real.exp (-(a * η))) +
      (Nat.factorial (γ - 1) : ℝ)⁻¹ *
        ∫ u in Ioo (0 : ℝ) (a * (η - 1)), u ^ (γ - 1) * Real.exp (-u - a) := by
  have hint : ∫ u in Ioo (0 : ℝ) (a * (η - 1)), u ^ (γ - 1) * Real.exp (-u - a) =
      Real.exp (-a) * ∫ u in Ioo (0 : ℝ) (a * (η - 1)), u ^ (γ - 1) * Real.exp (-u) := by
    rw [← integral_const_mul]; refine setIntegral_congr_fun measurableSet_Ioo fun u _ ↦ ?_
    rw [show -u - a = -a + -u by ring, Real.exp_add]; ring
  rw [hint, setIntegral_Ioo_rpow_mul_exp_neg (γ - 1) (a * (η - 1))
    (mul_nonneg ha (sub_nonneg.mpr hη)), show γ - 1 + 1 = γ by omega]
  have hfac : (Nat.factorial (γ - 1) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  have hexp : Real.exp (-a) * Real.exp (-(a * (η - 1))) = Real.exp (-(a * η)) := by
    rw [← Real.exp_add]; congr 1; ring
  have hsum_eq : ∑ j ∈ Finset.range γ, (a * (η - 1)) ^ j / (Nat.factorial j : ℝ) =
      1 + ∑ n ∈ Finset.Icc 1 (γ - 1), (η - 1) ^ n / (Nat.factorial n : ℝ) * a ^ n := by
    obtain ⟨m, rfl⟩ : ∃ m, γ = m + 1 := ⟨γ - 1, by omega⟩
    rw [Finset.sum_range_succ', Nat.add_sub_cancel, Finset.range_eq_Ico, add_comm]
    simp only [pow_zero, Nat.factorial_zero, Nat.cast_one, div_one]; congr 1
    refine Finset.sum_bij (fun k _ ↦ k + 1)
      (fun k hk ↦ Finset.mem_Icc.mpr ⟨by omega, by have := Finset.mem_Ico.mp hk; omega⟩)
      (fun _ _ _ _ h ↦ by omega)
      (fun n hn ↦ ⟨n - 1, Finset.mem_Ico.mpr ⟨Nat.zero_le _, by
        have := Finset.mem_Icc.mp hn; omega⟩, by have := Finset.mem_Icc.mp hn; omega⟩)
      (fun k _ ↦ by rw [mul_pow]; ring)
  rw [hsum_eq, ← hexp]
  have hcancel : (Nat.factorial (γ - 1) : ℝ)⁻¹ * (Real.exp (-a) *
      ((Nat.factorial (γ - 1) : ℝ) * (1 - Real.exp (-(a * (η - 1))) *
        (1 + ∑ n ∈ Finset.Icc 1 (γ - 1), (η - 1) ^ n / (Nat.factorial n : ℝ) * a ^ n)))) =
      Real.exp (-a) * (1 - Real.exp (-(a * (η - 1))) *
        (1 + ∑ n ∈ Finset.Icc 1 (γ - 1), (η - 1) ^ n / (Nat.factorial n : ℝ) * a ^ n)) := by
    field_simp [hfac]
  rw [hcancel, ← Finset.sum_mul]; ring

private lemma radial_tsou_decomp {α p lam t : ℝ} (hlam : 0 < lam) (hp : 0 < p) (ht : 0 < t)
    {v : ℝ} (hv : 0 < v) :
    let γ := tsouGamma α p
    let η := Real.exp (p * lam * t)
    v ^ (-1 - α) * (Real.exp (-(v ^ p)) - Real.exp (-α * lam * t) * Real.exp (-(v ^ p * η))) =
      (1 - Real.exp (-α * lam * t)) * (v ^ (-1 - α) * Real.exp (-(v ^ p))) +
      (∑ n ∈ Finset.Icc 1 (γ - 1),
        Real.exp (-α * lam * t) * ((η - 1) ^ n / (Nat.factorial n : ℝ)) *
          (v ^ ((n : ℝ) * p - 1 - α) * Real.exp (-(v ^ p * η)))) +
      Real.exp (-α * lam * t) * igaConstK α (γ : ℝ) p η * igaPDF α (γ : ℝ) p η v := by
  intro γ η
  have hγ1 : 1 ≤ γ := one_le_tsouGamma α p
  have hγpos : (0 : ℝ) < (γ : ℝ) := Nat.cast_pos.mpr (by omega)
  have hη1 : 1 < η := Real.one_lt_exp_iff.mpr (by positivity)
  have hβ : α < p * (γ : ℝ) := alpha_lt_mul_tsouGamma hp
  have hKpos : 0 < igaConstK α (γ : ℝ) p η := igaConstK_pos hγpos hp hη1 hβ
  have hfac_eq : (Nat.factorial (γ - 1) : ℝ) = Real.Gamma (γ : ℝ) := by
    rw [← Real.Gamma_nat_eq_factorial (γ - 1), Nat.cast_sub hγ1, Nat.cast_one, sub_add_cancel]
  have higa : igaConstK α (γ : ℝ) p η * igaPDF α (γ : ℝ) p η v =
      (Nat.factorial (γ - 1) : ℝ)⁻¹ *
        (∫ u in Ioo (0 : ℝ) (v ^ p * (η - 1)), u ^ (γ - 1) * Real.exp (-u - v ^ p)) *
          v ^ (-1 - α) := by
    rw [igaPDF_apply, ite_eq_left_iff.mpr fun hn ↦ (hn ⟨hγpos, hp, hη1, hβ, hv⟩).elim,
      regularizedGamma_eq_setIntegral_Ioo (γ : ℝ) (mul_nonneg (Real.rpow_nonneg hv.le p)
        (sub_nonneg.mpr hη1.le)), hfac_eq]
    have hcongr : ∫ u in Ioo (0 : ℝ) (v ^ p * (η - 1)),
        u ^ ((γ : ℝ) - 1) * Real.exp (-u) * Real.exp (-(v ^ p)) =
        ∫ u in Ioo (0 : ℝ) (v ^ p * (η - 1)), u ^ (γ - 1) * Real.exp (-u - v ^ p) := by
      refine setIntegral_congr_fun measurableSet_Ioo fun u _ ↦ ?_
      rw [show (γ : ℝ) - 1 = ((γ - 1 : ℕ) : ℝ) by rw [Nat.cast_sub hγ1, Nat.cast_one],
        Real.rpow_natCast, show -u - v ^ p = -u + -(v ^ p) by ring, Real.exp_add]; ring
    rw [← hcongr, integral_mul_const]; field_simp [hKpos.ne', (Real.Gamma_pos_of_pos hγpos).ne']
  have hsplit : Real.exp (-(v ^ p)) - Real.exp (-α * lam * t) * Real.exp (-(v ^ p * η)) =
      (1 - Real.exp (-α * lam * t)) * Real.exp (-(v ^ p)) +
        Real.exp (-α * lam * t) * (Real.exp (-(v ^ p)) - Real.exp (-(v ^ p * η))) := by ring
  rw [hsplit, exp_sub_exp_mul_eq_sum (Real.rpow_nonneg hv.le p) hη1.le hγ1, mul_assoc (Real.exp _),
    higa]
  have hsum_v : (Real.exp (-α * lam * t) *
      ∑ n ∈ Finset.Icc 1 (γ - 1), (η - 1) ^ n / (Nat.factorial n : ℝ) * (v ^ p) ^ n *
        Real.exp (-(v ^ p * η))) * v ^ (-1 - α) =
      ∑ n ∈ Finset.Icc 1 (γ - 1),
        Real.exp (-α * lam * t) * ((η - 1) ^ n / (Nat.factorial n : ℝ)) *
          (v ^ ((n : ℝ) * p - 1 - α) * Real.exp (-(v ^ p * η))) := by
    rw [mul_comm (Real.exp (-α * lam * t)), mul_assoc, Finset.sum_mul]
    refine Finset.sum_congr rfl fun n _ ↦ ?_
    have hvp : v ^ (-1 - α) * (v ^ p) ^ n = v ^ ((n : ℝ) * p - 1 - α) := by
      rw [← Real.rpow_natCast (v ^ p) n, ← Real.rpow_mul hv.le, ← Real.rpow_add hv]; congr 1; ring
    calc (η - 1) ^ n / (Nat.factorial n : ℝ) * (v ^ p) ^ n * Real.exp (-(v ^ p * η)) *
          (Real.exp (-α * lam * t) * v ^ (-1 - α))
        = Real.exp (-α * lam * t) * ((η - 1) ^ n / (Nat.factorial n : ℝ)) *
            ((v ^ (-1 - α) * (v ^ p) ^ n) * Real.exp (-(v ^ p * η))) := by ring
      _ = _ := by rw [hvp]
  calc v ^ (-1 - α) * ((1 - Real.exp (-α * lam * t)) * Real.exp (-(v ^ p)) +
        Real.exp (-α * lam * t) *
          ((∑ n ∈ Finset.Icc 1 (γ - 1), (η - 1) ^ n / (Nat.factorial n : ℝ) * (v ^ p) ^ n *
            Real.exp (-(v ^ p * η))) +
          (Nat.factorial (γ - 1) : ℝ)⁻¹ *
            ∫ u in Ioo (0 : ℝ) (v ^ p * (η - 1)), u ^ (γ - 1) * Real.exp (-u - v ^ p)))
      = (1 - Real.exp (-α * lam * t)) * (v ^ (-1 - α) * Real.exp (-(v ^ p))) +
        (Real.exp (-α * lam * t) *
          ∑ n ∈ Finset.Icc 1 (γ - 1), (η - 1) ^ n / (Nat.factorial n : ℝ) * (v ^ p) ^ n *
            Real.exp (-(v ^ p * η))) * v ^ (-1 - α) +
        Real.exp (-α * lam * t) * (((Nat.factorial (γ - 1) : ℝ)⁻¹ *
          ∫ u in Ioo (0 : ℝ) (v ^ p * (η - 1)), u ^ (γ - 1) * Real.exp (-u - v ^ p)) *
            v ^ (-1 - α)) := by ring
    _ = _ := by rw [hsum_v]

private lemma integrableOn_tsPsi_rpow_exp_shift {d : ℕ} {α s p : ℝ} (hα : α < 2) (hp : 0 < p)
    (hs : 0 ≤ s) (z x : Euc d) :
    IntegrableOn (fun v : ℝ ↦ tsPsi α z (v • x) *
      ((v ^ (s - 1 - α) * Real.exp (-(v ^ p)) : ℝ) : ℂ)) (Ioi 0) := by
  set q : ℝ := if α < 1 then 1 else 2
  have hqα : 0 < q + s - α := by dsimp [q]; split_ifs <;> linarith
  have h2α : 0 < 2 + s - α := by linarith
  have hI_q : IntegrableOn (fun v : ℝ ↦ v ^ ((q + s - α) - 1) * Real.exp (-(v ^ p))) (Ioi 0) := by
    by_contra hni
    exact (mul_pos (inv_pos.mpr hp) (Real.Gamma_pos_of_pos (div_pos hqα hp))).ne'
      (integral_rpow_sub_one_mul_exp_neg_rpow hp hqα ▸ MeasureTheory.integral_undef hni)
  have hI_2 : IntegrableOn (fun v : ℝ ↦ v ^ ((2 + s - α) - 1) * Real.exp (-(v ^ p))) (Ioi 0) := by
    by_contra hni
    exact (mul_pos (inv_pos.mpr hp) (Real.Gamma_pos_of_pos (div_pos h2α hp))).ne'
      (integral_rpow_sub_one_mul_exp_neg_rpow hp h2α ▸ MeasureTheory.integral_undef hni)
  set C : ℝ := 4 * (‖z‖ * ‖x‖ + ‖z‖ ^ 2 * ‖x‖ ^ 2 + 1)
  have haes : AEStronglyMeasurable (fun v : ℝ ↦ tsPsi α z (v • x) *
      ((v ^ (s - 1 - α) * Real.exp (-(v ^ p)) : ℝ) : ℂ)) (volume.restrict (Ioi 0)) :=
    ((by simp only [tsPsi_apply]; split_ifs <;> fun_prop :
        Continuous fun v : ℝ ↦ tsPsi α z (v • x)).measurable.mul
      (Complex.measurable_ofReal.comp (by fun_prop))).aestronglyMeasurable
  refine ((hI_q.add hI_2).const_mul C).mono' haes
    ((ae_restrict_iff' measurableSet_Ioi).mpr (Eventually.of_forall fun v (hv : 0 < v) ↦ ?_))
  rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg
    (mul_nonneg (Real.rpow_nonneg hv.le _) (Real.exp_nonneg _))]
  have hθ : |⟪z, v • x⟫_ℝ| ≤ v * (‖z‖ * ‖x‖) := by
    rw [real_inner_smul_right, abs_mul, abs_of_pos hv]
    exact mul_le_mul_of_nonneg_left (abs_real_inner_le_norm z x) hv.le
  have hpsi_bd : ‖tsPsi α z (v • x)‖ ≤ C * (v ^ q + v ^ (2 : ℝ)) := by
    have h1 : ‖Complex.exp ((⟪z, v • x⟫_ℝ : ℂ) * Complex.I) - 1‖ ≤ 2 :=
      (norm_sub_le _ _).trans (by rw [Complex.norm_exp_ofReal_mul_I, norm_one]; norm_num)
    by_cases h1α : 1 ≤ α
    · dsimp [q]; simp only [not_lt.mpr h1α, tsPsi_apply, h1α, ↓reduceIte]
      have hquad : ‖Complex.exp ((⟪z, v • x⟫_ℝ : ℂ) * Complex.I) - 1 -
          (⟪z, v • x⟫_ℝ : ℂ) * Complex.I‖ ≤ 3 * (v * (‖z‖ * ‖x‖)) ^ 2 := by
        by_cases hle1 : ‖(⟪z, v • x⟫_ℝ : ℂ) * Complex.I‖ ≤ 1
        · have hb := Complex.norm_exp_sub_one_sub_id_le hle1
          rw [norm_mul, Complex.norm_real, Complex.norm_I, mul_one, Real.norm_eq_abs] at hb
          have hsq : |⟪z, v • x⟫_ℝ| ^ 2 ≤ (v * (‖z‖ * ‖x‖)) ^ 2 :=
            pow_le_pow_left₀ (abs_nonneg _) hθ 2
          nlinarith [sq_nonneg (v * (‖z‖ * ‖x‖))]
        · push Not at hle1; rw [norm_mul, Complex.norm_real, Complex.norm_I, mul_one,
            Real.norm_eq_abs] at hle1
          have h2 : ‖Complex.exp ((⟪z, v • x⟫_ℝ : ℂ) * Complex.I) - 1 -
              (⟪z, v • x⟫_ℝ : ℂ) * Complex.I‖ ≤ 2 + |⟪z, v • x⟫_ℝ| :=
            (norm_sub_le _ _).trans (add_le_add h1 (by simp))
          have hsq1 : 1 ≤ v * (‖z‖ * ‖x‖) := hle1.le.trans hθ
          have hsq2 : v * (‖z‖ * ‖x‖) ≤ (v * (‖z‖ * ‖x‖)) ^ 2 := by nlinarith
          nlinarith
      calc ‖Complex.exp ((⟪z, v • x⟫_ℝ : ℂ) * Complex.I) - 1 -
            (⟪z, v • x⟫_ℝ : ℂ) * Complex.I‖ ≤ (3 * (‖z‖ ^ 2 * ‖x‖ ^ 2)) * v ^ (2 : ℝ) := by
              rw [Real.rpow_two]; linarith [show (v * (‖z‖ * ‖x‖)) ^ 2 =
                (‖z‖ ^ 2 * ‖x‖ ^ 2) * v ^ 2 by ring]
        _ ≤ C * (v ^ (2 : ℝ) + v ^ (2 : ℝ)) := by
            have h1 : 3 * (‖z‖ ^ 2 * ‖x‖ ^ 2) ≤ C := by
              dsimp [C]
              nlinarith [mul_nonneg (norm_nonneg z) (norm_nonneg x),
                mul_nonneg (sq_nonneg ‖z‖) (sq_nonneg ‖x‖)]
            have h2 : v ^ (2 : ℝ) ≤ v ^ (2 : ℝ) + v ^ (2 : ℝ) := by
              linarith [Real.rpow_nonneg hv.le 2]
            exact mul_le_mul h1 h2 (Real.rpow_nonneg hv.le 2) (by dsimp [C]; positivity)
    · push Not at h1α; dsimp [q]; rw [ite_eq_left_iff.mpr fun h ↦ (h h1α).elim]
      simp only [tsPsi_apply, not_le.mpr h1α, ↓reduceIte, sub_zero]
      have hlin : ‖Complex.exp ((⟪z, v • x⟫_ℝ : ℂ) * Complex.I) - 1‖ ≤ 2 * (v * (‖z‖ * ‖x‖)) := by
        by_cases hle1 : ‖(⟪z, v • x⟫_ℝ : ℂ) * Complex.I‖ ≤ 1
        · have hb := Complex.norm_exp_sub_one_le hle1
          rw [norm_mul, Complex.norm_real, Complex.norm_I, mul_one, Real.norm_eq_abs] at hb
          exact hb.trans (mul_le_mul_of_nonneg_left hθ (by norm_num))
        · push Not at hle1; rw [norm_mul, Complex.norm_real, Complex.norm_I, mul_one,
            Real.norm_eq_abs] at hle1
          linarith [hle1.trans_le hθ]
      calc ‖Complex.exp ((⟪z, v • x⟫_ℝ : ℂ) * Complex.I) - 1‖
          ≤ (2 * (‖z‖ * ‖x‖)) * v ^ (1 : ℝ) := by rw [Real.rpow_one]; linarith
        _ ≤ C * (v ^ (1 : ℝ) + v ^ (2 : ℝ)) := by
            have h1 : 2 * (‖z‖ * ‖x‖) ≤ C := by
              dsimp [C]
              nlinarith [mul_nonneg (norm_nonneg z) (norm_nonneg x),
                mul_nonneg (sq_nonneg ‖z‖) (sq_nonneg ‖x‖)]
            have h2 : v ^ (1 : ℝ) ≤ v ^ (1 : ℝ) + v ^ (2 : ℝ) := by
              linarith [Real.rpow_nonneg hv.le 2]
            exact mul_le_mul h1 h2 (Real.rpow_nonneg hv.le 1) (by dsimp [C]; positivity)
  have hpq : v ^ q * v ^ (s - 1 - α) = v ^ ((q + s - α) - 1) := by
    rw [← Real.rpow_add hv]; congr 1; ring
  have hp2 : v ^ (2 : ℝ) * v ^ (s - 1 - α) = v ^ ((2 + s - α) - 1) := by
    rw [← Real.rpow_add hv]; congr 1; ring
  calc ‖tsPsi α z (v • x)‖ * (v ^ (s - 1 - α) * Real.exp (-(v ^ p)))
      ≤ (C * (v ^ q + v ^ (2 : ℝ))) * (v ^ (s - 1 - α) * Real.exp (-(v ^ p))) :=
        mul_le_mul_of_nonneg_right hpsi_bd
          (mul_nonneg (Real.rpow_nonneg hv.le _) (Real.exp_nonneg _))
    _ = C * (v ^ ((q + s - α) - 1) * Real.exp (-(v ^ p)) +
          v ^ ((2 + s - α) - 1) * Real.exp (-(v ^ p))) := by rw [← hpq, ← hp2]; ring

private lemma measurable_tsRadialWeight (α p : ℝ) :
    Measurable fun t : ℝ ↦ t ^ (-1 - α) * Real.exp (-(t ^ p)) :=
  (measurable_id.pow_const (-1 - α)).mul (measurable_id.pow_const p).neg.exp

/-- Characteristic function of `tsouTransitionDecompMeasure` equals
$\exp(i\langle e^{-\lambda t} y, z\rangle + c_{\mathrm{TS}^p_\alpha(R, b)}(z) -
c_{\mathrm{TS}^p_\alpha(R, b)}(e^{-\lambda t} z))$. -/
theorem charFun_tsouTransitionDecompMeasure {d : ℕ} {lam α p : ℝ} (hlam : 0 < lam)
    (hα0 : 0 ≤ α) (hα2 : α < 2) (hp : 0 < p) {R : Measure (EuclideanSpace ℝ (Fin d))}
    (hR : IsRosinskiMeasure α R) (hR0 : R ≠ 0) (b : EuclideanSpace ℝ (Fin d))
    {t : ℝ} (ht : 0 < t) (y z : EuclideanSpace ℝ (Fin d)) :
    charFun (tsouTransitionDecompMeasure lam α p R b t y) z =
      Complex.exp ((⟪Real.exp (-lam * t) • y, z⟫_ℝ : ℂ) * Complex.I +
        tsCharExp α p R b z - tsCharExp α p R b (Real.exp (-lam * t) • z)) := by
  have := hR.isFiniteMeasure
  set γ := tsouGamma α p; set η := Real.exp (p * lam * t)
  have hγ1 : 1 ≤ γ := one_le_tsouGamma α p
  have hγpos : (0 : ℝ) < (γ : ℝ) := Nat.cast_pos.mpr (by omega)
  have hη1 : 1 < η := Real.one_lt_exp_iff.mpr (by positivity)
  have hβ : α < p * (γ : ℝ) := alpha_lt_mul_tsouGamma hp
  have : IsProbabilityMeasure (normalizedMeasure R) := isProbabilityMeasure_normalizedMeasure R hR0
  have : IsProbabilityMeasure (igaMeasure α (γ : ℝ) p η) :=
    isProbabilityMeasure_igaMeasure hγpos hp hη1 hβ
  have hmeas : Measurable (fun q : Euc d × ℝ ↦ q.2 • q.1) :=
    (continuous_snd.smul continuous_fst).measurable
  have : IsProbabilityMeasure (tsouJumpMeasure lam α p t R) :=
    (Measure.isProbabilityMeasure_map_iff hmeas.aemeasurable).mpr
      inferInstance
  have hR₀_ros : IsRosinskiMeasure α (tsouRosinski0 lam α t R) := hR.ofReal_smul _
  have hRₙ_ros : ∀ n ∈ Finset.Icc 1 (γ - 1),
      IsRosinskiMeasure (α - (n : ℝ) * p) (tsouRosinskiN lam p t R n) := fun n hn ↦ by
    have h1 : n ≤ ⌊α / p⌋₊ := by
      have := (Finset.mem_Icc.mp hn).2; simp only [γ, tsouGamma_def] at this; omega
    have hn_le : (n : ℝ) * p ≤ α :=
      (le_div_iff₀ hp).mp ((Nat.cast_le.mpr h1).trans (Nat.floor_le (div_nonneg hα0 hp.le)))
    have hnp : 0 ≤ (n : ℝ) * p := by positivity
    exact (hR.mono (by linarith)).ofReal_smul _
  have hRₙ_lt : ∀ n ∈ Finset.Icc 1 (γ - 1), α - (n : ℝ) * p < 2 := fun n hn ↦ by
    have hn1 : 1 ≤ (n : ℝ) := by exact_mod_cast (Finset.mem_Icc.mp hn).1
    have hnp : 0 ≤ (n : ℝ) * p := by positivity
    linarith
  set rate : ℝ≥0 :=
    Real.toNNReal (Real.exp (-α * lam * t) * R.real univ * igaConstK α (γ : ℝ) p η)
  have hrate_nonneg : 0 ≤ Real.exp (-α * lam * t) * R.real univ * igaConstK α (γ : ℝ) p η :=
    mul_nonneg (mul_nonneg (Real.exp_nonneg _) ENNReal.toReal_nonneg)
      (igaConstK_pos hγpos hp hη1 hβ).le
  have hlist_prob : ∀ μ ∈ ((List.range (γ - 1)).map fun i ↦
      (tsMeasure (α - ((i + 1 : ℕ) : ℝ) * p) p (tsouRosinskiN lam p t R (i + 1)) 0).map
        (fun x ↦ Real.exp (-lam * t) • x)), IsProbabilityMeasure μ := by
    intro μ hμ; obtain ⟨i, _, rfl⟩ := List.mem_map.mp hμ
    exact (Measure.isProbabilityMeasure_map_iff (by fun_prop : Measurable _).aemeasurable).mpr
      inferInstance
  have := isProbabilityMeasure_convMeasureList _ hlist_prob
  rw [tsouTransitionDecompMeasure, charFun_conv, charFun_conv, charFun_conv, charFun_dirac,
    charFun_tsMeasure hα2 hp hR₀_ros, charFun_convMeasureList _ hlist_prob,
    TauCeti.Probability.charFun_compoundPoissonMeasure, List.map_map]
  have hlist_cf : (((List.range (γ - 1)).map ((fun μ ↦ charFun μ z) ∘ fun i ↦
      (tsMeasure (α - ((i + 1 : ℕ) : ℝ) * p) p (tsouRosinskiN lam p t R (i + 1)) 0).map
        (fun x ↦ Real.exp (-lam * t) • x)))).prod =
      Complex.exp (∑ n ∈ Finset.Icc 1 (γ - 1),
        tsCharExp (α - (n : ℝ) * p) p (tsouRosinskiN lam p t R n) 0
          (Real.exp (-lam * t) • z)) := by
    have hrange_icc : ((List.range (γ - 1)).map fun i ↦
        tsCharExp (α - ((i + 1 : ℕ) : ℝ) * p) p (tsouRosinskiN lam p t R (i + 1)) 0
          (Real.exp (-lam * t) • z)).sum =
        ∑ n ∈ Finset.Icc 1 (γ - 1),
          tsCharExp (α - (n : ℝ) * p) p (tsouRosinskiN lam p t R n) 0
            (Real.exp (-lam * t) • z) := by
      rw [← List.sum_toFinset _ List.nodup_range]
      refine Finset.sum_bij (fun i _ ↦ i + 1)
        (fun i hi ↦ Finset.mem_Icc.mpr ⟨by omega, by
          have := List.mem_range.mp (List.mem_toFinset.mp hi); omega⟩)
        (fun _ _ _ _ h ↦ by omega)
        (fun n hn ↦ ⟨n - 1, List.mem_toFinset.mpr (List.mem_range.mpr (by
          have := Finset.mem_Icc.mp hn; omega)), by have := Finset.mem_Icc.mp hn; omega⟩)
        (fun _ _ ↦ rfl)
    rw [← hrange_icc, Complex.exp_list_sum, List.map_map]; congr 1
    refine List.map_congr_left fun i hi ↦ ?_
    have hn_icc : i + 1 ∈ Finset.Icc 1 (γ - 1) :=
      Finset.mem_Icc.mpr ⟨by omega, by have := List.mem_range.mp hi; omega⟩
    simp only [Function.comp_apply, charFun_map_smul,
      charFun_tsMeasure (hRₙ_lt (i + 1) hn_icc) hp (hRₙ_ros (i + 1) hn_icc) 0]
  rw [hlist_cf, ← Complex.exp_add, ← Complex.exp_add, ← Complex.exp_add]; congr 1
  have hi_pdf : IntegrableOn (igaPDF α (γ : ℝ) p η) (Ioi (0 : ℝ)) :=
    (integrable_of_integral_eq_one
      (integral_igaPDF_eq_one hγpos hp hη1 hβ)).integrableOn
  have h1_pdf_c : (∫ v in Ioi (0 : ℝ), ((igaPDF α (γ : ℝ) p η v : ℝ) : ℂ)) = 1 := by
    rw [integral_complex_ofReal,
      setIntegral_eq_integral_of_forall_compl_eq_zero fun v hv ↦ by
        rw [igaPDF_apply, ite_eq_right_iff.mpr fun hh ↦ (hv hh.2.2.2.2).elim],
      integral_igaPDF_eq_one hγpos hp hη1 hβ, Complex.ofReal_one]
  have hm_exp : Measurable (Function.uncurry fun (x : Euc d) (v : ℝ) ↦
      Complex.exp ((⟪z, v • x⟫_ℝ : ℂ) * Complex.I)) :=
    (Complex.continuous_exp.comp ((Complex.continuous_ofReal.comp
      (continuous_const.inner (continuous_snd.smul continuous_fst))).mul
        continuous_const)).measurable
  have hm_iga : Measurable (igaPDF α (γ : ℝ) p η) := measurable_igaPDF _ _ _ _
  have hcp_int : (rate : ℂ) * (charFun (tsouJumpMeasure lam α p t R) z - 1) =
      (Real.exp (-α * lam * t) * igaConstK α (γ : ℝ) p η : ℝ) •
        ∫ x, (∫ v in Ioi (0 : ℝ),
          (Complex.exp ((⟪z, v • x⟫_ℝ : ℂ) * Complex.I) - 1) *
            ((igaPDF α (γ : ℝ) p η v : ℝ) : ℂ)) ∂R := by
    rw [charFun_apply, tsouJumpMeasure,
      integral_map hmeas.aemeasurable
        (by fun_prop : Measurable fun y : Euc d ↦
          Complex.exp ((⟪y, z⟫_ℝ : ℂ) * Complex.I)).aestronglyMeasurable,
      integral_prod _ (Integrable.of_bound (by fun_prop) 1
        (Eventually.of_forall fun _ ↦ (Complex.norm_exp_ofReal_mul_I _).le))]
    have hinner_w : ∀ x : Euc d,
        (∫ w, Complex.exp ((⟪w • x, z⟫_ℝ : ℂ) * Complex.I) ∂igaMeasure α (γ : ℝ) p η) - 1 =
        ∫ v in Ioi (0 : ℝ), (Complex.exp ((⟪z, v • x⟫_ℝ : ℂ) * Complex.I) - 1) *
          ((igaPDF α (γ : ℝ) p η v : ℝ) : ℂ) := fun x ↦ by
      have hint1 : Integrable (fun v : ℝ ↦
          Complex.exp ((⟪z, v • x⟫_ℝ : ℂ) * Complex.I) * ((igaPDF α (γ : ℝ) p η v : ℝ) : ℂ))
          (volume.restrict (Ioi 0)) := by
        have hm1 : Measurable fun v : ℝ ↦
            Complex.exp ((⟪z, v • x⟫_ℝ : ℂ) * Complex.I) *
              ((igaPDF α (γ : ℝ) p η v : ℝ) : ℂ) :=
          (hm_exp.comp (measurable_const.prodMk measurable_id)).mul
            (Complex.continuous_ofReal.measurable.comp hm_iga)
        refine Integrable.mono' hi_pdf hm1.aestronglyMeasurable
          (Eventually.of_forall fun v ↦ ?_)
        rw [norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul, Complex.norm_real,
          Real.norm_of_nonneg (igaPDF_nonneg _ _ _ _ v)]
      rw [igaMeasure_def, TauCeti.Probability.integral_withDensity_ofReal
        hm_iga.aemeasurable (ae_of_all _ (igaPDF_nonneg _ _ _ _)),
        ← setIntegral_eq_integral_of_forall_compl_eq_zero (s := Ioi (0 : ℝ)) fun v hv ↦ by
          rw [igaPDF_apply, ite_eq_right_iff.mpr fun hh ↦ (hv hh.2.2.2.2).elim]; simp]
      have hrew1 : (∫ v in Ioi (0 : ℝ),
          igaPDF α (γ : ℝ) p η v • Complex.exp ((⟪v • x, z⟫_ℝ : ℂ) * Complex.I)) =
          ∫ v in Ioi (0 : ℝ),
            Complex.exp ((⟪z, v • x⟫_ℝ : ℂ) * Complex.I) * ((igaPDF α (γ : ℝ) p η v : ℝ) : ℂ) :=
        setIntegral_congr_fun measurableSet_Ioi fun v _ ↦ by
          rw [Complex.real_smul, real_inner_comm]; ring
      have hi_pdf_c : Integrable (fun v : ℝ ↦ ((igaPDF α (γ : ℝ) p η v : ℝ) : ℂ))
          (volume.restrict (Ioi 0)) := hi_pdf.ofReal (𝕜 := ℂ)
      rw [hrew1]; conv_lhs => rhs; rw [← h1_pdf_c]
      rw [← integral_sub hint1 hi_pdf_c]
      refine setIntegral_congr_fun measurableSet_Ioi fun v _ ↦ by ring
    have hint_f : Integrable (fun x : Euc d ↦
        ∫ w, Complex.exp ((⟪w • x, z⟫_ℝ : ℂ) * Complex.I) ∂igaMeasure α (γ : ℝ) p η)
        (normalizedMeasure R) := by
      have hm_f : Measurable (Function.uncurry fun (x : Euc d) (w : ℝ) ↦
          Complex.exp ((⟪w • x, z⟫_ℝ : ℂ) * Complex.I)) :=
        (Complex.continuous_exp.comp ((Complex.continuous_ofReal.comp
          ((continuous_snd.smul continuous_fst).inner continuous_const)).mul
            continuous_const)).measurable
      exact Integrable.of_bound
        (hm_f.stronglyMeasurable.integral_prod_right
          (ν := igaMeasure α (γ : ℝ) p η)).aestronglyMeasurable
        1 (Eventually.of_forall fun _ ↦
          (norm_integral_le_of_norm_le_const (Eventually.of_forall fun _ ↦
            (Complex.norm_exp_ofReal_mul_I _).le)).trans (by simp))
    have h1_norm : (1 : ℂ) = ∫ _x : Euc d, (1 : ℂ) ∂normalizedMeasure R := by
      rw [integral_const, measureReal_def, measure_univ, ENNReal.toReal_one, one_smul]
    conv_lhs =>
      rhs
      rw [h1_norm, ← integral_sub hint_f (integrable_const 1)]
    dsimp only [rate]
    rw [Real.coe_toNNReal _ hrate_nonneg, measureReal_def]
    simp_rw [hinner_w, normalizedMeasure_def, integral_smul_measure,
      ENNReal.toReal_inv, Complex.real_smul]
    have hRuniv : (R univ).toReal ≠ 0 :=
      (ENNReal.toReal_pos (Measure.measure_univ_ne_zero.mpr hR0) (measure_ne_top R univ)).ne'
    push_cast
    have hcancel : ∀ (a b c d : ℂ), b ≠ 0 → (a * b * c) * (b⁻¹ * d) = (a * c) * d :=
      fun a b c d hb ↦ by field_simp [hb]
    exact hcancel _ _ _ _ (Complex.ofReal_ne_zero.mpr hRuniv)
  rw [hcp_int]; simp only [tsCharExp_apply, inner_zero_left, Complex.ofReal_zero, zero_mul,
    zero_add]
  have hshift_inner : (⟪Real.exp (-lam * t) • y + (1 - Real.exp (-lam * t)) • b -
      tsouDriftShift0 lam α p t R -
      ∑ n ∈ Finset.Icc 1 (γ - 1), tsouDriftShiftN lam α p t R n, z⟫_ℝ : ℂ) * Complex.I =
      (⟪Real.exp (-lam * t) • y, z⟫_ℝ : ℂ) * Complex.I +
        ((⟪b, z⟫_ℝ : ℂ) * Complex.I - (⟪b, Real.exp (-lam * t) • z⟫_ℝ : ℂ) * Complex.I) -
        (⟪tsouDriftShift0 lam α p t R, z⟫_ℝ : ℂ) * Complex.I -
        ∑ n ∈ Finset.Icc 1 (γ - 1), (⟪tsouDriftShiftN lam α p t R n, z⟫_ℝ : ℂ) * Complex.I := by
    simp only [inner_sub_left, inner_add_left, sum_inner, real_inner_smul_left,
      real_inner_smul_right]; push_cast; simp only [sub_mul, add_mul, Finset.sum_mul]; ring
  rw [hshift_inner]
  have hR0_term : (∫ x, (∫ v in Ioi (0 : ℝ), tsPsi α z (v • x) *
      ((v ^ (-1 - α) * Real.exp (-(v ^ p)) : ℝ) : ℂ)) ∂tsouRosinski0 lam α t R) =
      ∫ x, ((1 - Real.exp (-α * lam * t) : ℝ) : ℂ) * (∫ v in Ioi (0 : ℝ),
        tsPsi α z (v • x) * ((v ^ (-1 - α) * Real.exp (-(v ^ p)) : ℝ) : ℂ)) ∂R := by
    have hcoeff0 : 0 ≤ 1 - Real.exp (-α * lam * t) :=
      sub_nonneg.mpr (Real.exp_le_one_iff.mpr (by
        rw [neg_mul, neg_mul]; exact neg_nonpos.mpr (by positivity)))
    rw [tsouRosinski0, integral_smul_measure, ENNReal.toReal_ofReal hcoeff0,
      Complex.real_smul, ← integral_const_mul]
  have hb0_inner : (⟪tsouDriftShift0 lam α p t R, z⟫_ℝ : ℂ) * Complex.I =
      if 1 ≤ α then
        (Real.exp (-α * lam * t) * igaConstK α (γ : ℝ) p η : ℝ) •
          ∫ x, (∫ v in Ioi (0 : ℝ), ((⟪z, v • x⟫_ℝ : ℂ) * Complex.I) *
            ((igaPDF α (γ : ℝ) p η v : ℝ) : ℂ)) ∂R
      else 0 := by
    by_cases h1 : 1 ≤ α
    · simp only [tsouDriftShift0, h1, ↓reduceIte, real_inner_smul_left, Complex.real_smul]
      have hcomm : ⟪∫ x, x ∂R, z⟫_ℝ = ∫ x, ⟪z, x⟫_ℝ ∂R := by
        rw [real_inner_comm]; exact ((innerSL ℝ z).integral_comp_comm (hR.integrable_id h1)).symm
      rw [hcomm]; push_cast; rw [← integral_complex_ofReal]
      have h1_mom := integral_rpow_igaMeasure hγpos hp hη1 hβ (ξ := 1) (by linarith)
      rw [igaMeasure_def, TauCeti.Probability.integral_withDensity_ofReal
        hm_iga.aemeasurable (ae_of_all _ (igaPDF_nonneg _ _ _ _)),
        ← setIntegral_eq_integral_of_forall_compl_eq_zero (s := Ioi (0 : ℝ)) fun v hv ↦ by
          rw [igaPDF_apply, ite_eq_right_iff.mpr fun hh ↦ (hv hh.2.2.2.2).elim, zero_smul]]
        at h1_mom
      have hmom_eq : (∫ v in Ioi (0 : ℝ), v * igaPDF α (γ : ℝ) p η v) =
          igaConstK (α - 1) (γ : ℝ) p η / igaConstK α (γ : ℝ) p η := by
        simpa [Real.rpow_one, mul_comm] using h1_mom
      have hinner_v : ∀ x : Euc d, (∫ v in Ioi (0 : ℝ), ((⟪z, v • x⟫_ℝ : ℂ) * Complex.I) *
          ((igaPDF α (γ : ℝ) p η v : ℝ) : ℂ)) =
          (((igaConstK (α - 1) (γ : ℝ) p η / igaConstK α (γ : ℝ) p η : ℝ) : ℂ)) *
            ((⟪z, x⟫_ℝ : ℂ) * Complex.I) := fun x ↦ by
        have hrew : (fun v : ℝ ↦ ((⟪z, v • x⟫_ℝ : ℂ) * Complex.I) *
            ((igaPDF α (γ : ℝ) p η v : ℝ) : ℂ)) =
            fun v : ℝ ↦ ((v * igaPDF α (γ : ℝ) p η v : ℝ) : ℂ) *
              ((⟪z, x⟫_ℝ : ℂ) * Complex.I) := by
          ext v; rw [real_inner_smul_right]; push_cast; ring
        rw [hrew, integral_mul_const, integral_complex_ofReal, hmom_eq]
      simp_rw [hinner_v, integral_const_mul]; push_cast
      field_simp [Complex.ofReal_ne_zero.mpr (igaConstK_pos hγpos hp hη1 hβ).ne']
      rw [mul_assoc, ← integral_mul_const]
      congr 1; exact integral_congr_ae (Eventually.of_forall fun a ↦ by ring)
    · simp [tsouDriftShift0, h1]
  have hRn_pointwise : ∀ n ∈ Finset.Icc 1 (γ - 1), ∀ x : Euc d,
      (((1 - Real.exp (-p * lam * t)) ^ n / (Nat.factorial n : ℝ) : ℝ) : ℂ) *
        ((∫ w in Ioi (0 : ℝ), tsPsi (α - (n : ℝ) * p) (Real.exp (-lam * t) • z) (w • x) *
          ((w ^ (-1 - (α - (n : ℝ) * p)) * Real.exp (-(w ^ p)) : ℝ) : ℂ)) -
        (if 1 ≤ α ∧ α < 1 + (n : ℝ) * p then
          ((Real.exp (-lam * t) * p⁻¹ * Real.Gamma ((1 - α + (n : ℝ) * p) / p) : ℝ) : ℂ) *
            ((⟪z, x⟫_ℝ : ℂ) * Complex.I)
        else 0)) =
      ((Real.exp (-α * lam * t) * ((η - 1) ^ n / (Nat.factorial n : ℝ)) : ℝ) : ℂ) *
        ∫ v in Ioi (0 : ℝ), tsPsi α z (v • x) *
          ((v ^ ((n : ℝ) * p - 1 - α) * Real.exp (-(v ^ p * η)) : ℝ) : ℂ) := by
    intro n hn x
    have hscale : (1 - Real.exp (-p * lam * t)) ^ n / (Nat.factorial n : ℝ) *
        Real.exp (lam * t * ((n : ℝ) * p - α)) =
        Real.exp (-α * lam * t) * ((η - 1) ^ n / (Nat.factorial n : ℝ)) := by
      have h1 : 1 - Real.exp (-p * lam * t) = (η - 1) * Real.exp (-p * lam * t) := by
        dsimp [η]; rw [sub_mul, ← Real.exp_add, show p * lam * t + -p * lam * t = 0 by ring,
          Real.exp_zero, one_mul]
      rw [h1, mul_pow, ← Real.exp_nat_mul]
      have he : Real.exp ((n : ℝ) * (-p * lam * t)) * Real.exp (lam * t * ((n : ℝ) * p - α)) =
          Real.exp (-α * lam * t) := by rw [← Real.exp_add]; congr 1; ring
      calc (η - 1) ^ n * Real.exp ((n : ℝ) * (-p * lam * t)) / (Nat.factorial n : ℝ) *
            Real.exp (lam * t * ((n : ℝ) * p - α))
          = (Real.exp ((n : ℝ) * (-p * lam * t)) * Real.exp (lam * t * ((n : ℝ) * p - α))) *
              ((η - 1) ^ n / (Nat.factorial n : ℝ)) := by ring
        _ = _ := by rw [he]
    have hsub_w : (∫ w in Ioi (0 : ℝ), tsPsi α z ((Real.exp (-lam * t) * w) • x) *
          ((w ^ (-1 - (α - (n : ℝ) * p)) * Real.exp (-(w ^ p)) : ℝ) : ℂ)) =
        ((Real.exp (lam * t * ((n : ℝ) * p - α)) : ℝ) : ℂ) *
          ∫ v in Ioi (0 : ℝ), tsPsi α z (v • x) *
            ((v ^ ((n : ℝ) * p - 1 - α) * Real.exp (-(v ^ p * η)) : ℝ) : ℂ) := by
      have hsub := integral_comp_mul_left_Ioi'
        (fun w : ℝ ↦ tsPsi α z ((Real.exp (-lam * t) * w) • x) *
          ((w ^ (-1 - (α - (n : ℝ) * p)) * Real.exp (-(w ^ p)) : ℝ) : ℂ))
        0 (Real.exp_pos (lam * t))
      rw [mul_zero, Complex.real_smul] at hsub
      rw [← hsub,
        ← integral_const_mul (r := ((Real.exp (lam * t) : ℝ) : ℂ)),
        ← integral_const_mul (r := ((Real.exp (lam * t * ((n : ℝ) * p - α)) : ℝ) : ℂ))]
      refine setIntegral_congr_fun measurableSet_Ioi fun v (hv : 0 < v) ↦ ?_
      have hpsi_eq : tsPsi α z ((Real.exp (-lam * t) * (Real.exp (lam * t) * v)) • x) =
          tsPsi α z (v • x) := by
        rw [← mul_assoc, ← Real.exp_add, show -lam * t + lam * t = 0 by ring,
          Real.exp_zero, one_mul]
      have hpow_eq : Real.exp (lam * t) *
          ((Real.exp (lam * t) * v) ^ (-1 - (α - (n : ℝ) * p)) *
            Real.exp (-((Real.exp (lam * t) * v) ^ p))) =
          Real.exp (lam * t * ((n : ℝ) * p - α)) *
            (v ^ ((n : ℝ) * p - 1 - α) * Real.exp (-(v ^ p * η))) := by
        rw [Real.mul_rpow (Real.exp_nonneg _) hv.le, Real.mul_rpow (Real.exp_nonneg _) hv.le,
          ← Real.exp_mul, ← Real.exp_mul]
        have he1 : Real.exp (lam * t) * Real.exp (lam * t * (-1 - (α - (n : ℝ) * p))) =
            Real.exp (lam * t * ((n : ℝ) * p - α)) := by rw [← Real.exp_add]; congr 1; ring
        have he2 : Real.exp (lam * t * p) = η := by dsimp [η]; congr 1; ring
        have hv_eq : v ^ (-1 - (α - (n : ℝ) * p)) = v ^ ((n : ℝ) * p - 1 - α) := by
          congr 1; ring
        rw [he2, hv_eq, ← he1, mul_comm η (v ^ p)]; ring
      rw [hpsi_eq, ← mul_assoc, mul_comm ((Real.exp (lam * t) : ℝ) : ℂ), mul_assoc,
        ← Complex.ofReal_mul, hpow_eq, Complex.ofReal_mul, ← mul_assoc,
        mul_comm (tsPsi α z (v • x)), mul_assoc]
    have hψ_diff : ∀ w : ℝ, 0 < w →
        tsPsi (α - (n : ℝ) * p) (Real.exp (-lam * t) • z) (w • x) *
          ((w ^ (-1 - (α - (n : ℝ) * p)) * Real.exp (-(w ^ p)) : ℝ) : ℂ) -
        (if 1 ≤ α ∧ α < 1 + (n : ℝ) * p then
          ((⟪Real.exp (-lam * t) • z, w • x⟫_ℝ : ℂ) * Complex.I) *
            ((w ^ (-1 - (α - (n : ℝ) * p)) * Real.exp (-(w ^ p)) : ℝ) : ℂ)
        else 0) =
        tsPsi α z ((Real.exp (-lam * t) * w) • x) *
          ((w ^ (-1 - (α - (n : ℝ) * p)) * Real.exp (-(w ^ p)) : ℝ) : ℂ) := by
      intro w _
      rw [← tsPsi_smul, smul_smul]; simp only [tsPsi_apply]
      have hn1 : 1 ≤ (n : ℝ) := by exact_mod_cast (Finset.mem_Icc.mp hn).1
      have hnp : 0 < (n : ℝ) * p := mul_pos (by linarith) hp
      by_cases h1 : 1 ≤ α
      · by_cases hlt : α < 1 + (n : ℝ) * p
        · simp only [h1, hlt, and_self, ↓reduceIte, show ¬ 1 ≤ α - (n : ℝ) * p by linarith,
            sub_zero, real_inner_smul_left, real_inner_smul_right]; push_cast; ring
        · push Not at hlt
          simp only [h1, not_lt.mpr hlt, and_false, ↓reduceIte,
            show 1 ≤ α - (n : ℝ) * p by linarith, sub_zero,
            real_inner_smul_left, real_inner_smul_right, mul_comm w]
      · simp only [h1, false_and, ↓reduceIte, show ¬ 1 ≤ α - (n : ℝ) * p by linarith, sub_zero,
          real_inner_smul_left, real_inner_smul_right, mul_comm w]
    by_cases h1 : 1 ≤ α ∧ α < 1 + (n : ℝ) * p
    · have hspos : 0 < 1 - α + (n : ℝ) * p := by linarith [h1.2]
      have hgam := integral_rpow_sub_one_mul_exp_neg_rpow hp hspos
      have h2_eq : ((Real.exp (-lam * t) * p⁻¹ * Real.Gamma ((1 - α + (n : ℝ) * p) / p) : ℝ) : ℂ) *
          ((⟪z, x⟫_ℝ : ℂ) * Complex.I) =
          ∫ w in Ioi (0 : ℝ), ((⟪Real.exp (-lam * t) • z, w • x⟫_ℝ : ℂ) * Complex.I) *
            ((w ^ (-1 - (α - (n : ℝ) * p)) * Real.exp (-(w ^ p)) : ℝ) : ℂ) := by
        have hcongr : ∫ w in Ioi (0 : ℝ), ((⟪Real.exp (-lam * t) • z, w • x⟫_ℝ : ℂ) * Complex.I) *
            ((w ^ (-1 - (α - (n : ℝ) * p)) * Real.exp (-(w ^ p)) : ℝ) : ℂ) =
            ∫ w in Ioi (0 : ℝ), ((w ^ ((1 - α + (n : ℝ) * p) - 1) * Real.exp (-(w ^ p)) : ℝ) : ℂ) *
              (((Real.exp (-lam * t) : ℝ) : ℂ) * ((⟪z, x⟫_ℝ : ℂ) * Complex.I)) := by
          refine setIntegral_congr_fun measurableSet_Ioi fun w (hw : 0 < w) ↦ ?_
          have hp1 : w * w ^ (-1 - (α - (n : ℝ) * p)) = w ^ ((1 - α + (n : ℝ) * p) - 1) := by
            conv_lhs => lhs; rw [← Real.rpow_one w]
            rw [← Real.rpow_add hw]; congr 1; ring
          rw [real_inner_smul_left, real_inner_smul_right, ← hp1]
          push_cast; ring
        rw [hcongr, integral_mul_const, integral_complex_ofReal, hgam]; push_cast; ring
      have hint_w1 : IntegrableOn (fun w : ℝ ↦
          tsPsi (α - (n : ℝ) * p) (Real.exp (-lam * t) • z) (w • x) *
            ((w ^ (-1 - (α - (n : ℝ) * p)) * Real.exp (-(w ^ p)) : ℝ) : ℂ)) (Ioi 0) := by
        simpa only [zero_sub] using integrableOn_tsPsi_rpow_exp_shift (hRₙ_lt n hn) hp le_rfl
          (Real.exp (-lam * t) • z) x
      have hint_w2 : IntegrableOn (fun w : ℝ ↦
          ((⟪Real.exp (-lam * t) • z, w • x⟫_ℝ : ℂ) * Complex.I) *
            ((w ^ (-1 - (α - (n : ℝ) * p)) * Real.exp (-(w ^ p)) : ℝ) : ℂ)) (Ioi 0) := by
        have hi : IntegrableOn (fun w : ℝ ↦ w ^ ((1 - α + (n : ℝ) * p) - 1) *
            Real.exp (-(w ^ p))) (Ioi 0) := by
          by_contra hni
          exact (mul_pos (inv_pos.mpr hp) (Real.Gamma_pos_of_pos (div_pos hspos hp))).ne'
            (hgam ▸ MeasureTheory.integral_undef hni)
        refine (hi.const_mul (‖Real.exp (-lam * t) • z‖ * ‖x‖)).mono'
          (by fun_prop : Measurable _).aestronglyMeasurable
          ((ae_restrict_iff' measurableSet_Ioi).mpr (Eventually.of_forall fun w (hw : 0 < w) ↦ ?_))
        rw [norm_mul, norm_mul, Complex.norm_real, Complex.norm_I, mul_one, Complex.norm_real,
          Real.norm_of_nonneg (mul_nonneg (Real.rpow_nonneg hw.le _) (Real.exp_nonneg _)),
          Real.norm_eq_abs, real_inner_smul_right, abs_mul, abs_of_pos hw]
        have hp1 : w * w ^ (-1 - (α - (n : ℝ) * p)) = w ^ ((1 - α + (n : ℝ) * p) - 1) := by
          conv_lhs => lhs; rw [← Real.rpow_one w]
          rw [← Real.rpow_add hw]; congr 1; ring
        calc w * |⟪Real.exp (-lam * t) • z, x⟫_ℝ| *
              (w ^ (-1 - (α - (n : ℝ) * p)) * Real.exp (-(w ^ p)))
            ≤ w * (‖Real.exp (-lam * t) • z‖ * ‖x‖) *
                (w ^ (-1 - (α - (n : ℝ) * p)) * Real.exp (-(w ^ p))) :=
              mul_le_mul_of_nonneg_right
                (mul_le_mul_of_nonneg_left (abs_real_inner_le_norm _ _) hw.le)
                (mul_nonneg (Real.rpow_nonneg hw.le _) (Real.exp_nonneg _))
          _ = _ := by rw [← hp1]; ring
      simp only [h1, and_self, ↓reduceIte]
      rw [h2_eq, ← integral_sub hint_w1 hint_w2,
        setIntegral_congr_fun measurableSet_Ioi fun w hw ↦ by
          have h := hψ_diff w hw; simp only [h1, and_self, ↓reduceIte] at h; exact h,
        hsub_w, ← mul_assoc, ← Complex.ofReal_mul, hscale]
    · simp only [h1, ↓reduceIte, sub_zero]
      rw [setIntegral_congr_fun measurableSet_Ioi fun w hw ↦ by
        have h := hψ_diff w hw; simp only [h1, ↓reduceIte, sub_zero] at h; exact h,
        hsub_w, ← mul_assoc, ← Complex.ofReal_mul, hscale]
  have hRn_both : ∀ n ∈ Finset.Icc 1 (γ - 1),
      Integrable (fun x : Euc d ↦
        ((Real.exp (-α * lam * t) * ((η - 1) ^ n / (Nat.factorial n : ℝ)) : ℝ) : ℂ) *
          ∫ v in Ioi (0 : ℝ), tsPsi α z (v • x) *
            ((v ^ ((n : ℝ) * p - 1 - α) * Real.exp (-(v ^ p * η)) : ℝ) : ℂ)) R ∧
      ((∫ x, (∫ w in Ioi (0 : ℝ), tsPsi (α - (n : ℝ) * p) (Real.exp (-lam * t) • z) (w • x) *
          ((w ^ (-1 - (α - (n : ℝ) * p)) * Real.exp (-(w ^ p)) : ℝ) : ℂ))
            ∂tsouRosinskiN lam p t R n) -
        (⟪tsouDriftShiftN lam α p t R n, z⟫_ℝ : ℂ) * Complex.I =
        ∫ x, ((Real.exp (-α * lam * t) * ((η - 1) ^ n / (Nat.factorial n : ℝ)) : ℝ) : ℂ) *
          (∫ v in Ioi (0 : ℝ), tsPsi α z (v • x) *
            ((v ^ ((n : ℝ) * p - 1 - α) * Real.exp (-(v ^ p * η)) : ℝ) : ℂ)) ∂R) := by
    intro n hn
    have hcoeff_nn : 0 ≤ (1 - Real.exp (-p * lam * t)) ^ n / (Nat.factorial n : ℝ) :=
      div_nonneg (pow_nonneg (sub_nonneg.mpr (Real.exp_le_one_iff.mpr
        (by rw [neg_mul, neg_mul]; exact neg_nonpos.mpr (by positivity)))) n)
        (Nat.cast_nonneg _)
    have hnp : 0 ≤ (n : ℝ) * p := by positivity
    have hi_base := integrable_tsPsi_tsLevyMeasure (hRₙ_lt n hn) hp (hR.mono (by linarith))
      (Real.exp (-lam * t) • z)
    rw [tsLevyMeasure_def, integrable_map_measure hi_base.aestronglyMeasurable
      hmeas.aemeasurable] at hi_base
    have h1_int : Integrable (fun x : Euc d ↦
        ∫ w in Ioi (0 : ℝ), tsPsi (α - (n : ℝ) * p) (Real.exp (-lam * t) • z) (w • x) *
          ((w ^ (-1 - (α - (n : ℝ) * p)) * Real.exp (-(w ^ p)) : ℝ) : ℂ)) R := by
      refine hi_base.integral_prod_left.congr (Eventually.of_forall fun x ↦ ?_); dsimp only
      rw [tsRadialMeasure_def, TauCeti.Probability.integral_withDensity_ofReal
        (measurable_tsRadialWeight _ _).aemeasurable]
      · exact setIntegral_congr_fun measurableSet_Ioi fun w _ ↦ by
          rw [Complex.real_smul, mul_comm, Function.comp_apply]
      · filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu using
          mul_nonneg (Real.rpow_nonneg hu.le _) (Real.exp_nonneg _)
    have h2_int : Integrable (fun x : Euc d ↦
        if 1 ≤ α ∧ α < 1 + (n : ℝ) * p then
          ((Real.exp (-lam * t) * p⁻¹ * Real.Gamma ((1 - α + (n : ℝ) * p) / p) : ℝ) : ℂ) *
            ((⟪z, x⟫_ℝ : ℂ) * Complex.I)
        else 0) R := by
      by_cases h1 : 1 ≤ α ∧ α < 1 + (n : ℝ) * p
      · simp only [h1, and_self, ↓reduceIte]
        exact ((((innerSL ℝ z).integrable_comp (hR.integrable_id h1.1)).ofReal).mul_const
          Complex.I).const_mul _
      · simp [h1]
    have hdrift_eq : (⟪tsouDriftShiftN lam α p t R n, z⟫_ℝ : ℂ) * Complex.I =
        (((1 - Real.exp (-p * lam * t)) ^ n / (Nat.factorial n : ℝ) : ℝ) : ℂ) *
          ∫ x, (if 1 ≤ α ∧ α < 1 + (n : ℝ) * p then
            ((Real.exp (-lam * t) * p⁻¹ * Real.Gamma ((1 - α + (n : ℝ) * p) / p) : ℝ) : ℂ) *
              ((⟪z, x⟫_ℝ : ℂ) * Complex.I)
          else 0) ∂R := by
      by_cases h1 : 1 ≤ α ∧ α < 1 + (n : ℝ) * p
      · simp only [tsouDriftShiftN, h1, and_self, ↓reduceIte, real_inner_smul_left,
          tsouRosinskiN, integral_smul_measure, ENNReal.toReal_ofReal hcoeff_nn]
        have hcomm : ⟪∫ x, x ∂R, z⟫_ℝ = ∫ x, ⟪z, x⟫_ℝ ∂R := by
          rw [real_inner_comm]
          exact ((innerSL ℝ z).integral_comp_comm (hR.integrable_id h1.1)).symm
        rw [hcomm, integral_const_mul, integral_mul_const, integral_complex_ofReal]; push_cast; ring
      · simp [tsouDriftShiftN, h1]
    refine ⟨(((h1_int.sub h2_int).const_mul
        (((1 - Real.exp (-p * lam * t)) ^ n / (Nat.factorial n : ℝ) : ℝ) : ℂ))).congr
        (Eventually.of_forall fun x ↦ by dsimp only [Pi.sub_apply]; exact hRn_pointwise n hn x),
      ?_⟩
    rw [tsouRosinskiN, integral_smul_measure, ENNReal.toReal_ofReal hcoeff_nn, Complex.real_smul,
      hdrift_eq, ← mul_sub, ← integral_sub h1_int h2_int, ← integral_const_mul]
    exact integral_congr_ae (Eventually.of_forall fun x ↦ by
      dsimp only [Pi.sub_apply]; exact hRn_pointwise n hn x)
  have hcp_both : Integrable (fun x : Euc d ↦
      ((Real.exp (-α * lam * t) * igaConstK α (γ : ℝ) p η : ℝ) : ℂ) *
        ∫ v in Ioi (0 : ℝ), tsPsi α z (v • x) * ((igaPDF α (γ : ℝ) p η v : ℝ) : ℂ)) R ∧
      ((Real.exp (-α * lam * t) * igaConstK α (γ : ℝ) p η : ℝ) •
        (∫ x, (∫ v in Ioi (0 : ℝ),
          (Complex.exp ((⟪z, v • x⟫_ℝ : ℂ) * Complex.I) - 1) *
            ((igaPDF α (γ : ℝ) p η v : ℝ) : ℂ)) ∂R) -
        (if 1 ≤ α then
          (Real.exp (-α * lam * t) * igaConstK α (γ : ℝ) p η : ℝ) •
            ∫ x, (∫ v in Ioi (0 : ℝ), ((⟪z, v • x⟫_ℝ : ℂ) * Complex.I) *
              ((igaPDF α (γ : ℝ) p η v : ℝ) : ℂ)) ∂R
        else 0) =
        ∫ x, ((Real.exp (-α * lam * t) * igaConstK α (γ : ℝ) p η : ℝ) : ℂ) *
          (∫ v in Ioi (0 : ℝ), tsPsi α z (v • x) * ((igaPDF α (γ : ℝ) p η v : ℝ) : ℂ)) ∂R) := by
    have hint1 : Integrable (fun x : Euc d ↦ ∫ v in Ioi (0 : ℝ),
        (Complex.exp ((⟪z, v • x⟫_ℝ : ℂ) * Complex.I) - 1) *
          ((igaPDF α (γ : ℝ) p η v : ℝ) : ℂ)) R := by
      have hm1 : Measurable (Function.uncurry fun (x : Euc d) (v : ℝ) ↦
          (Complex.exp ((⟪z, v • x⟫_ℝ : ℂ) * Complex.I) - 1) *
            ((igaPDF α (γ : ℝ) p η v : ℝ) : ℂ)) :=
        ((hm_exp.sub measurable_const).mul
          ((Complex.continuous_ofReal.measurable.comp hm_iga).comp measurable_snd))
      refine Integrable.of_bound
        (hm1.stronglyMeasurable.integral_prod_right
          (ν := volume.restrict (Ioi (0 : ℝ)))).aestronglyMeasurable
        2 (Eventually.of_forall fun x ↦ ?_)
      refine (norm_integral_le_of_norm_le (hi_pdf.const_mul 2)
        ((ae_restrict_iff' measurableSet_Ioi).mpr (Eventually.of_forall fun v _ ↦ ?_))).trans ?_
      · rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (igaPDF_nonneg _ _ _ _ v)]
        exact mul_le_mul_of_nonneg_right
          ((norm_sub_le _ _).trans (by rw [Complex.norm_exp_ofReal_mul_I, norm_one]; norm_num))
          (igaPDF_nonneg _ _ _ _ v)
      · rw [integral_const_mul,
          setIntegral_eq_integral_of_forall_compl_eq_zero fun v hv ↦ by
            rw [igaPDF_apply, ite_eq_right_iff.mpr fun hh ↦ (hv hh.2.2.2.2).elim],
          integral_igaPDF_eq_one hγpos hp hη1 hβ, mul_one]
    by_cases h1 : 1 ≤ α
    · have h1_mom := integral_rpow_igaMeasure hγpos hp hη1 hβ (ξ := 1) (by linarith)
      rw [igaMeasure_def, TauCeti.Probability.integral_withDensity_ofReal
        hm_iga.aemeasurable (ae_of_all _ (igaPDF_nonneg _ _ _ _)),
        ← setIntegral_eq_integral_of_forall_compl_eq_zero (s := Ioi (0 : ℝ)) fun v hv ↦ by
          rw [igaPDF_apply, ite_eq_right_iff.mpr fun hh ↦ (hv hh.2.2.2.2).elim, zero_smul]]
        at h1_mom
      have hint2 : Integrable (fun x : Euc d ↦ ∫ v in Ioi (0 : ℝ),
          ((⟪z, v • x⟫_ℝ : ℂ) * Complex.I) * ((igaPDF α (γ : ℝ) p η v : ℝ) : ℂ)) R := by
        have hdom := (((innerSL ℝ z).integrable_comp (hR.integrable_id h1)).norm).const_mul
          (igaConstK (α - 1) (γ : ℝ) p η / igaConstK α (γ : ℝ) p η)
        have hm2 : Measurable (Function.uncurry fun (x : Euc d) (v : ℝ) ↦
            ((⟪z, v • x⟫_ℝ : ℂ) * Complex.I) * ((igaPDF α (γ : ℝ) p η v : ℝ) : ℂ)) :=
          (((Complex.continuous_ofReal.comp
              (continuous_const.inner (continuous_snd.smul continuous_fst))).mul
                continuous_const).measurable).mul
            ((Complex.continuous_ofReal.measurable.comp hm_iga).comp measurable_snd)
        refine hdom.mono'
          (hm2.stronglyMeasurable.integral_prod_right
            (ν := volume.restrict (Ioi (0 : ℝ)))).aestronglyMeasurable
          (Eventually.of_forall fun x ↦ ?_)
        have hrew : (fun v : ℝ ↦ ((⟪z, v • x⟫_ℝ : ℂ) * Complex.I) *
            ((igaPDF α (γ : ℝ) p η v : ℝ) : ℂ)) =
            fun v : ℝ ↦ ((v * igaPDF α (γ : ℝ) p η v : ℝ) : ℂ) *
              ((⟪z, x⟫_ℝ : ℂ) * Complex.I) := by
          ext v; rw [real_inner_smul_right]; push_cast; ring
        rw [hrew, integral_mul_const, integral_complex_ofReal, norm_mul, Complex.norm_real,
          norm_mul, Complex.norm_real, Complex.norm_I, mul_one,
          Real.norm_of_nonneg (setIntegral_nonneg measurableSet_Ioi fun v hv ↦
            mul_nonneg (le_of_lt hv) (igaPDF_nonneg _ _ _ _ v))]
        have hmom : ∫ v in Ioi (0 : ℝ), v * igaPDF α (γ : ℝ) p η v =
            igaConstK (α - 1) (γ : ℝ) p η / igaConstK α (γ : ℝ) p η := by
          simpa [Real.rpow_one, mul_comm] using h1_mom
        rw [hmom]
        exact mul_le_mul_of_nonneg_left le_rfl
          (div_nonneg (igaConstK_pos hγpos hp hη1 (by linarith)).le
            (igaConstK_pos hγpos hp hη1 hβ).le)
      have hsub_v : ∀ x : Euc d,
          (∫ v in Ioi (0 : ℝ), (Complex.exp ((⟪z, v • x⟫_ℝ : ℂ) * Complex.I) - 1) *
            ((igaPDF α (γ : ℝ) p η v : ℝ) : ℂ)) -
          (∫ v in Ioi (0 : ℝ), ((⟪z, v • x⟫_ℝ : ℂ) * Complex.I) *
            ((igaPDF α (γ : ℝ) p η v : ℝ) : ℂ)) =
          ∫ v in Ioi (0 : ℝ), tsPsi α z (v • x) * ((igaPDF α (γ : ℝ) p η v : ℝ) : ℂ) := fun x ↦ by
        have hv1 : IntegrableOn (fun v : ℝ ↦ (Complex.exp ((⟪z, v • x⟫_ℝ : ℂ) * Complex.I) - 1) *
            ((igaPDF α (γ : ℝ) p η v : ℝ) : ℂ)) (Ioi 0) := by
          have hm1 : Measurable fun v : ℝ ↦
              (Complex.exp ((⟪z, v • x⟫_ℝ : ℂ) * Complex.I) - 1) *
                ((igaPDF α (γ : ℝ) p η v : ℝ) : ℂ) :=
            (((hm_exp.comp (measurable_const.prodMk measurable_id)).sub measurable_const).mul
              (Complex.continuous_ofReal.measurable.comp hm_iga))
          refine (hi_pdf.const_mul 2).mono' hm1.aestronglyMeasurable
            ((ae_restrict_iff' measurableSet_Ioi).mpr (Eventually.of_forall fun v _ ↦ ?_))
          rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (igaPDF_nonneg _ _ _ _ v)]
          have hbd : ‖Complex.exp ((⟪z, v • x⟫_ℝ : ℂ) * Complex.I) - 1‖ ≤ 2 :=
            (norm_sub_le _ _).trans (by rw [Complex.norm_exp_ofReal_mul_I, norm_one]; norm_num)
          exact mul_le_mul_of_nonneg_right hbd (igaPDF_nonneg _ _ _ _ v)
        have hv2 : IntegrableOn (fun v : ℝ ↦ ((⟪z, v • x⟫_ℝ : ℂ) * Complex.I) *
            ((igaPDF α (γ : ℝ) p η v : ℝ) : ℂ)) (Ioi 0) := by
          have h1i := integrable_rpow_igaMeasure hγpos hp hη1 hβ (ξ := 1) (by linarith)
          rw [igaMeasure_def, TauCeti.Probability.integrable_withDensity_ofReal_iff
            hm_iga.aemeasurable (ae_of_all _ (igaPDF_nonneg _ _ _ _))] at h1i
          have hrew : (fun v : ℝ ↦ ((⟪z, v • x⟫_ℝ : ℂ) * Complex.I) *
              ((igaPDF α (γ : ℝ) p η v : ℝ) : ℂ)) =
              fun v : ℝ ↦ ((igaPDF α (γ : ℝ) p η v * v ^ (1 : ℝ) : ℝ) : ℂ) *
                ((⟪z, x⟫_ℝ : ℂ) * Complex.I) := by
            ext v; rw [real_inner_smul_right, Real.rpow_one]; push_cast; ring
          rw [hrew]; exact (h1i.integrableOn.ofReal (𝕜 := ℂ)).mul_const _
        rw [← integral_sub hv1 hv2]
        refine setIntegral_congr_fun measurableSet_Ioi fun v _ ↦ ?_
        simp only [tsPsi_apply, h1, ↓reduceIte]; ring
      refine ⟨(((hint1.sub hint2).const_mul
          ((Real.exp (-α * lam * t) * igaConstK α (γ : ℝ) p η : ℝ) : ℂ))).congr
          (Eventually.of_forall fun x ↦ by dsimp only [Pi.sub_apply]; rw [hsub_v]), ?_⟩
      simp only [h1, ↓reduceIte, Complex.real_smul]
      rw [← mul_sub, ← integral_sub hint1 hint2, ← integral_const_mul]
      exact integral_congr_ae (Eventually.of_forall fun x ↦ by
        dsimp only [Pi.sub_apply]; rw [hsub_v])
    · have hsub_v : ∀ x : Euc d,
          (∫ v in Ioi (0 : ℝ), (Complex.exp ((⟪z, v • x⟫_ℝ : ℂ) * Complex.I) - 1) *
            ((igaPDF α (γ : ℝ) p η v : ℝ) : ℂ)) =
          ∫ v in Ioi (0 : ℝ), tsPsi α z (v • x) * ((igaPDF α (γ : ℝ) p η v : ℝ) : ℂ) := fun x ↦
        setIntegral_congr_fun measurableSet_Ioi fun v _ ↦ by
          simp only [tsPsi_apply, h1, ↓reduceIte, sub_zero]
      refine ⟨(hint1.const_mul
          ((Real.exp (-α * lam * t) * igaConstK α (γ : ℝ) p η : ℝ) : ℂ)).congr
          (Eventually.of_forall fun x ↦ by dsimp only; rw [hsub_v]), ?_⟩
      simp only [h1, ↓reduceIte, sub_zero, Complex.real_smul]
      rw [integral_congr_ae (Eventually.of_forall fun x ↦ hsub_v x), ← integral_const_mul]
  have hi_ts_z := integrable_tsPsi_tsLevyMeasure hα2 hp hR z
  rw [tsLevyMeasure_def, integrable_map_measure hi_ts_z.aestronglyMeasurable
    hmeas.aemeasurable] at hi_ts_z
  have hint_ts_z : Integrable (fun x : Euc d ↦
      ∫ v in Ioi (0 : ℝ), tsPsi α z (v • x) *
        ((v ^ (-1 - α) * Real.exp (-(v ^ p)) : ℝ) : ℂ)) R := by
    refine hi_ts_z.integral_prod_left.congr (Eventually.of_forall fun x ↦ ?_); dsimp only
    rw [tsRadialMeasure_def, TauCeti.Probability.integral_withDensity_ofReal
      (measurable_tsRadialWeight _ _).aemeasurable]
    · exact setIntegral_congr_fun measurableSet_Ioi fun v _ ↦ by
        rw [Complex.real_smul, mul_comm, Function.comp_apply]
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu using
        mul_nonneg (Real.rpow_nonneg hu.le _) (Real.exp_nonneg _)
  have hi_ts_ez := integrable_tsPsi_tsLevyMeasure hα2 hp hR (Real.exp (-lam * t) • z)
  rw [tsLevyMeasure_def, integrable_map_measure hi_ts_ez.aestronglyMeasurable
    hmeas.aemeasurable] at hi_ts_ez
  have hint_ts_ez : Integrable (fun x : Euc d ↦
      ∫ v in Ioi (0 : ℝ), tsPsi α (Real.exp (-lam * t) • z) (v • x) *
        ((v ^ (-1 - α) * Real.exp (-(v ^ p)) : ℝ) : ℂ)) R := by
    refine hi_ts_ez.integral_prod_left.congr (Eventually.of_forall fun x ↦ ?_); dsimp only
    rw [tsRadialMeasure_def, TauCeti.Probability.integral_withDensity_ofReal
      (measurable_tsRadialWeight _ _).aemeasurable]
    · exact setIntegral_congr_fun measurableSet_Ioi fun v _ ↦ by
        rw [Complex.real_smul, mul_comm, Function.comp_apply]
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu using
        mul_nonneg (Real.rpow_nonneg hu.le _) (Real.exp_nonneg _)
  have hts_diff : (∫ x, ((1 - Real.exp (-α * lam * t) : ℝ) : ℂ) * (∫ v in Ioi (0 : ℝ),
        tsPsi α z (v • x) * ((v ^ (-1 - α) * Real.exp (-(v ^ p)) : ℝ) : ℂ)) ∂R) +
      (∑ n ∈ Finset.Icc 1 (γ - 1),
        ∫ x, ((Real.exp (-α * lam * t) * ((η - 1) ^ n / (Nat.factorial n : ℝ)) : ℝ) : ℂ) *
          (∫ v in Ioi (0 : ℝ), tsPsi α z (v • x) *
            ((v ^ ((n : ℝ) * p - 1 - α) * Real.exp (-(v ^ p * η)) : ℝ) : ℂ)) ∂R) +
      (∫ x, ((Real.exp (-α * lam * t) * igaConstK α (γ : ℝ) p η : ℝ) : ℂ) *
        (∫ v in Ioi (0 : ℝ), tsPsi α z (v • x) * ((igaPDF α (γ : ℝ) p η v : ℝ) : ℂ)) ∂R) =
      (∫ x, (∫ v in Ioi (0 : ℝ), tsPsi α z (v • x) *
        ((v ^ (-1 - α) * Real.exp (-(v ^ p)) : ℝ) : ℂ)) ∂R) -
      (∫ x, (∫ v in Ioi (0 : ℝ), tsPsi α (Real.exp (-lam * t) • z) (v • x) *
        ((v ^ (-1 - α) * Real.exp (-(v ^ p)) : ℝ) : ℂ)) ∂R) := by
    have hint_lhs12 : Integrable (fun x : Euc d ↦
        ((1 - Real.exp (-α * lam * t) : ℝ) : ℂ) * (∫ v in Ioi (0 : ℝ),
          tsPsi α z (v • x) * ((v ^ (-1 - α) * Real.exp (-(v ^ p)) : ℝ) : ℂ)) +
        ∑ n ∈ Finset.Icc 1 (γ - 1),
          ((Real.exp (-α * lam * t) * ((η - 1) ^ n / (Nat.factorial n : ℝ)) : ℝ) : ℂ) *
            (∫ v in Ioi (0 : ℝ), tsPsi α z (v • x) *
              ((v ^ ((n : ℝ) * p - 1 - α) * Real.exp (-(v ^ p * η)) : ℝ) : ℂ))) R :=
      (hint_ts_z.const_mul _).add (integrable_finsetSum _ fun n hn ↦ (hRn_both n hn).1)
    rw [← integral_finsetSum _ fun n hn ↦ (hRn_both n hn).1,
      ← integral_add (hint_ts_z.const_mul _)
        (integrable_finsetSum _ fun n hn ↦ (hRn_both n hn).1),
      ← integral_add hint_lhs12 hcp_both.1,
      ← integral_sub hint_ts_z hint_ts_ez]
    refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
    dsimp only [Pi.add_apply, Pi.sub_apply, Finset.sum_apply]
    have hm_psi_v : Measurable fun v : ℝ ↦ tsPsi α z (v • x) := by
      simp only [tsPsi_apply]
      have hm_in : Measurable fun v : ℝ ↦ ((⟪z, v • x⟫_ℝ : ℂ) * Complex.I) :=
        (Complex.continuous_ofReal.comp
          (continuous_const.inner (continuous_id.smul continuous_const))).measurable.mul
          measurable_const
      split_ifs
      · exact ((Complex.continuous_exp.measurable.comp hm_in).sub measurable_const).sub hm_in
      · exact ((Complex.continuous_exp.measurable.comp hm_in).sub measurable_const).sub
          measurable_const
    have hv_z : IntegrableOn (fun v : ℝ ↦ tsPsi α z (v • x) *
        ((v ^ (-1 - α) * Real.exp (-(v ^ p)) : ℝ) : ℂ)) (Ioi 0) := by
      simpa only [zero_sub] using integrableOn_tsPsi_rpow_exp_shift hα2 hp le_rfl z x
    have hv_0 : IntegrableOn (fun v : ℝ ↦ ((1 - Real.exp (-α * lam * t) : ℝ) : ℂ) *
        (tsPsi α z (v • x) * ((v ^ (-1 - α) * Real.exp (-(v ^ p)) : ℝ) : ℂ))) (Ioi 0) :=
      hv_z.const_mul _
    have hv_n : ∀ n ∈ Finset.Icc 1 (γ - 1), IntegrableOn (fun v : ℝ ↦
        ((Real.exp (-α * lam * t) * ((η - 1) ^ n / (Nat.factorial n : ℝ)) : ℝ) : ℂ) *
          (tsPsi α z (v • x) *
            ((v ^ ((n : ℝ) * p - 1 - α) * Real.exp (-(v ^ p * η)) : ℝ) : ℂ))) (Ioi 0) :=
      fun n hn ↦ by
        have hnp : 0 ≤ (n : ℝ) * p := by positivity
        have haes_n : AEStronglyMeasurable (fun v : ℝ ↦ tsPsi α z (v • x) *
            ((v ^ ((n : ℝ) * p - 1 - α) * Real.exp (-(v ^ p * η)) : ℝ) : ℂ))
            (volume.restrict (Ioi 0)) :=
          (hm_psi_v.mul (Complex.continuous_ofReal.measurable.comp
            ((measurable_id.pow_const _).mul
              (((measurable_id.pow_const _).mul measurable_const).neg.exp)))).aestronglyMeasurable
        refine (Integrable.mono (integrableOn_tsPsi_rpow_exp_shift hα2 hp hnp z x) haes_n
          ((ae_restrict_iff' measurableSet_Ioi).mpr (Eventually.of_forall fun v (hv : 0 < v) ↦
            ?_))).const_mul _
        simp only [norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.rpow_nonneg hv.le _),
          Real.norm_of_nonneg (Real.exp_nonneg _)]
        exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
          (Real.exp_le_exp.mpr (by nlinarith [Real.rpow_nonneg hv.le p]))
          (Real.rpow_nonneg hv.le _)) (norm_nonneg _)
    have hv_cp : IntegrableOn (fun v : ℝ ↦
        ((Real.exp (-α * lam * t) * igaConstK α (γ : ℝ) p η : ℝ) : ℂ) *
          (tsPsi α z (v • x) * ((igaPDF α (γ : ℝ) p η v : ℝ) : ℂ))) (Ioi 0) := by
      have hdom_v1 : IntegrableOn (fun v : ℝ ↦
          (Complex.exp ((⟪z, v • x⟫_ℝ : ℂ) * Complex.I) - 1) *
            ((igaPDF α (γ : ℝ) p η v : ℝ) : ℂ)) (Ioi 0) := by
        have hm1 : Measurable fun v : ℝ ↦
            (Complex.exp ((⟪z, v • x⟫_ℝ : ℂ) * Complex.I) - 1) *
              ((igaPDF α (γ : ℝ) p η v : ℝ) : ℂ) :=
          (((hm_exp.comp (measurable_const.prodMk measurable_id)).sub measurable_const).mul
            (Complex.continuous_ofReal.measurable.comp hm_iga))
        refine Integrable.mono' (hi_pdf.const_mul 2) hm1.aestronglyMeasurable
          ((ae_restrict_iff' measurableSet_Ioi).mpr (Eventually.of_forall fun v _ ↦ ?_))
        rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (igaPDF_nonneg _ _ _ _ v)]
        exact mul_le_mul_of_nonneg_right
          ((norm_sub_le _ _).trans (by rw [Complex.norm_exp_ofReal_mul_I, norm_one]; norm_num))
          (igaPDF_nonneg _ _ _ _ v)
      by_cases h1 : 1 ≤ α
      · have hdom_v2 : IntegrableOn (fun v : ℝ ↦
            ((⟪z, v • x⟫_ℝ : ℂ) * Complex.I) * ((igaPDF α (γ : ℝ) p η v : ℝ) : ℂ)) (Ioi 0) := by
          have h1i := integrable_rpow_igaMeasure hγpos hp hη1 hβ (ξ := 1) (by linarith)
          rw [igaMeasure_def, TauCeti.Probability.integrable_withDensity_ofReal_iff
            hm_iga.aemeasurable (ae_of_all _ (igaPDF_nonneg _ _ _ _))] at h1i
          have hrew : (fun v : ℝ ↦ ((⟪z, v • x⟫_ℝ : ℂ) * Complex.I) *
              ((igaPDF α (γ : ℝ) p η v : ℝ) : ℂ)) =
              fun v : ℝ ↦ ((igaPDF α (γ : ℝ) p η v * v ^ (1 : ℝ) : ℝ) : ℂ) *
                ((⟪z, x⟫_ℝ : ℂ) * Complex.I) := by
            ext v; rw [real_inner_smul_right, Real.rpow_one]; push_cast; ring
          rw [hrew]; exact (h1i.integrableOn.ofReal (𝕜 := ℂ)).mul_const _
        refine IntegrableOn.congr_fun
          ((hdom_v1.sub hdom_v2).const_mul
            ((Real.exp (-α * lam * t) * igaConstK α (γ : ℝ) p η : ℝ) : ℂ))
          (fun v _ ↦ ?_) measurableSet_Ioi
        dsimp only [Pi.sub_apply]; simp only [tsPsi_apply, h1, ↓reduceIte]; ring
      · refine IntegrableOn.congr_fun
          (hdom_v1.const_mul ((Real.exp (-α * lam * t) * igaConstK α (γ : ℝ) p η : ℝ) : ℂ))
          (fun v _ ↦ ?_) measurableSet_Ioi
        simp only [tsPsi_apply, h1, ↓reduceIte, sub_zero]
    have hsub_v := integral_comp_mul_left_Ioi'
      (fun w : ℝ ↦ tsPsi α (Real.exp (-lam * t) • z) (w • x) *
        ((w ^ (-1 - α) * Real.exp (-(w ^ p)) : ℝ) : ℂ)) 0 (Real.exp_pos (lam * t))
    rw [mul_zero, Complex.real_smul] at hsub_v
    have hcongr2 : (∫ v in Ioi (0 : ℝ),
        ((Real.exp (lam * t) : ℝ) : ℂ) *
          (tsPsi α (Real.exp (-lam * t) • z) ((Real.exp (lam * t) * v) • x) *
            (((Real.exp (lam * t) * v) ^ (-1 - α) *
              Real.exp (-((Real.exp (lam * t) * v) ^ p)) : ℝ) : ℂ))) =
        ∫ v in Ioi (0 : ℝ), tsPsi α z (v • x) *
          ((Real.exp (-α * lam * t) * (v ^ (-1 - α) * Real.exp (-(v ^ p * η))) : ℝ) : ℂ) := by
      refine setIntegral_congr_fun measurableSet_Ioi fun v (hv : 0 < v) ↦ ?_
      have hpsi_eq : tsPsi α (Real.exp (-lam * t) • z) ((Real.exp (lam * t) * v) • x) =
          tsPsi α z (v • x) := by
        rw [tsPsi_smul, smul_smul, ← mul_assoc, ← Real.exp_add,
          show -lam * t + lam * t = 0 by ring, Real.exp_zero, one_mul]
      have hpow_eq : Real.exp (lam * t) * ((Real.exp (lam * t) * v) ^ (-1 - α) *
          Real.exp (-((Real.exp (lam * t) * v) ^ p))) =
          Real.exp (-α * lam * t) * (v ^ (-1 - α) * Real.exp (-(v ^ p * η))) := by
        rw [Real.mul_rpow (Real.exp_nonneg _) hv.le, Real.mul_rpow (Real.exp_nonneg _) hv.le,
          ← Real.exp_mul, ← Real.exp_mul]
        have he1 : Real.exp (lam * t) * Real.exp ((lam * t) * (-1 - α)) =
          Real.exp (-α * lam * t) := by
          rw [← Real.exp_add]; congr 1; ring
        have he2 : Real.exp ((lam * t) * p) = η := by dsimp [η]; congr 1; ring
        rw [he2, ← he1, mul_comm η (v ^ p)]; ring
      rw [hpsi_eq, ← mul_left_comm, ← Complex.ofReal_mul, hpow_eq]
    have hv_ez : IntegrableOn (fun v : ℝ ↦ tsPsi α z (v • x) *
        ((Real.exp (-α * lam * t) * (v ^ (-1 -
          α) * Real.exp (-(v ^ p * η))) : ℝ) : ℂ)) (Ioi 0) := by
      have haes_ez : AEStronglyMeasurable (fun v : ℝ ↦ tsPsi α z (v • x) *
          ((Real.exp (-α * lam * t) * (v ^ (-1 - α) * Real.exp (-(v ^ p * η))) : ℝ) : ℂ))
          (volume.restrict (Ioi 0)) :=
        (hm_psi_v.mul (Complex.continuous_ofReal.measurable.comp
          (measurable_const.mul ((measurable_id.pow_const _).mul
            (((measurable_id.pow_const _).mul measurable_const).neg.exp))))).aestronglyMeasurable
      have hv_z_mul : Integrable (fun v : ℝ ↦ ((Real.exp (-α * lam * t) : ℝ) : ℂ) *
          (tsPsi α z (v • x) * ((v ^ (-1 - α) * Real.exp (-(v ^ p)) : ℝ) : ℂ)))
          (volume.restrict (Ioi 0)) := hv_z.const_mul _
      refine Integrable.mono hv_z_mul haes_ez
        ((ae_restrict_iff' measurableSet_Ioi).mpr (Eventually.of_forall fun v (hv : 0 < v) ↦ ?_))
      simp only [norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.exp_nonneg _),
        Real.norm_of_nonneg (mul_nonneg (Real.rpow_nonneg hv.le _) (Real.exp_nonneg _)),
        Real.norm_of_nonneg (mul_nonneg (Real.exp_nonneg _)
          (mul_nonneg (Real.rpow_nonneg hv.le _) (Real.exp_nonneg _)))]
      rw [mul_left_comm]
      exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
        (Real.exp_le_exp.mpr (by nlinarith [Real.rpow_nonneg hv.le p]))
        (Real.rpow_nonneg hv.le _)) (norm_nonneg _)) (Real.exp_nonneg _)
    have hv_0n : IntegrableOn (fun v : ℝ ↦
        ((1 - Real.exp (-α * lam * t) : ℝ) : ℂ) *
          (tsPsi α z (v • x) * ((v ^ (-1 - α) * Real.exp (-(v ^ p)) : ℝ) : ℂ)) +
        ∑ n ∈ Finset.Icc 1 (γ - 1),
          ((Real.exp (-α * lam * t) * ((η - 1) ^ n / (Nat.factorial n : ℝ)) : ℝ) : ℂ) *
            (tsPsi α z (v • x) *
              ((v ^ ((n : ℝ) * p - 1 - α) * Real.exp (-(v ^ p * η)) : ℝ) : ℂ))) (Ioi 0) :=
      hv_0.add (integrable_finsetSum _ hv_n)
    simp_rw [← integral_const_mul]
    rw [← integral_finsetSum _ hv_n, ← integral_add hv_0 (integrable_finsetSum _ hv_n),
      ← integral_add hv_0n hv_cp, ← hsub_v,
      ← integral_const_mul (r := ((Real.exp (lam * t) : ℝ) : ℂ)),
      hcongr2, ← integral_sub hv_z hv_ez]
    refine setIntegral_congr_fun measurableSet_Ioi fun v (hv : 0 < v) ↦ ?_
    have hr := radial_tsou_decomp (α := α) hlam hp ht hv
    dsimp only [γ, η] at hr
    have hrad_c : ((v ^ (-1 - α) * (Real.exp (-(v ^ p)) -
          Real.exp (-α * lam * t) * Real.exp (-(v ^ p * η))) : ℝ) : ℂ) =
        (((1 - Real.exp (-α * lam * t)) * (v ^ (-1 - α) * Real.exp (-(v ^ p))) +
          (∑ n ∈ Finset.Icc 1 (γ - 1),
            Real.exp (-α * lam * t) * ((η - 1) ^ n / (Nat.factorial n : ℝ)) *
              (v ^ ((n : ℝ) * p - 1 - α) * Real.exp (-(v ^ p * η)))) +
          Real.exp (-α * lam * t) * igaConstK α (γ : ℝ) p η * igaPDF α (γ : ℝ) p η v : ℝ) : ℂ) :=
      congrArg Complex.ofReal hr
    have hmain : tsPsi α z (v • x) * ((v ^ (-1 - α) * Real.exp (-(v ^ p)) : ℝ) : ℂ) -
          tsPsi α z (v • x) *
            ((Real.exp (-α * lam * t) * (v ^ (-1 - α) * Real.exp (-(v ^ p * η))) : ℝ) : ℂ) =
        ((1 - Real.exp (-α * lam * t) : ℝ) : ℂ) *
            (tsPsi α z (v • x) * ((v ^ (-1 - α) * Real.exp (-(v ^ p)) : ℝ) : ℂ)) +
          (∑ n ∈ Finset.Icc 1 (γ - 1),
            ((Real.exp (-α * lam * t) * ((η - 1) ^ n / (Nat.factorial n : ℝ)) : ℝ) : ℂ) *
              (tsPsi α z (v • x) *
                ((v ^ ((n : ℝ) * p - 1 - α) * Real.exp (-(v ^ p * η)) : ℝ) : ℂ))) +
          ((Real.exp (-α * lam * t) * igaConstK α (γ : ℝ) p η : ℝ) : ℂ) *
            (tsPsi α z (v • x) * ((igaPDF α (γ : ℝ) p η v : ℝ) : ℂ)) := by
      have h1 : tsPsi α z (v • x) * ((v ^ (-1 - α) * Real.exp (-(v ^ p)) : ℝ) : ℂ) -
            tsPsi α z (v • x) *
              ((Real.exp (-α * lam * t) * (v ^ (-1 - α) * Real.exp (-(v ^ p * η))) : ℝ) : ℂ) =
          tsPsi α z (v • x) * ((v ^ (-1 - α) * (Real.exp (-(v ^ p)) -
            Real.exp (-α * lam * t) * Real.exp (-(v ^ p * η))) : ℝ) : ℂ) := by
        simp only [Complex.ofReal_mul, Complex.ofReal_sub]; ring
      rw [h1, hrad_c, Complex.ofReal_add, Complex.ofReal_add, Complex.ofReal_sum,
        mul_add, mul_add, Finset.mul_sum]
      congr 1
      · congr 1
        · simp only [Complex.ofReal_mul]; ring
        · refine Finset.sum_congr rfl fun n _ ↦ ?_
          simp only [Complex.ofReal_mul]; ring
      · simp only [Complex.ofReal_mul]; ring
    exact hmain.symm
  have hsum_Rn : (∑ n ∈ Finset.Icc 1 (γ - 1),
      ∫ x, (∫ w in Ioi (0 : ℝ), tsPsi (α - (n : ℝ) * p) (Real.exp (-lam * t) • z) (w • x) *
        ((w ^ (-1 - (α - (n : ℝ) * p)) * Real.exp (-(w ^ p)) : ℝ) : ℂ))
          ∂tsouRosinskiN lam p t R n) -
      ∑ n ∈ Finset.Icc 1 (γ - 1), (⟪tsouDriftShiftN lam α p t R n, z⟫_ℝ : ℂ) * Complex.I =
      ∑ n ∈ Finset.Icc 1 (γ - 1),
        ∫ x, ((Real.exp (-α * lam * t) * ((η - 1) ^ n / (Nat.factorial n : ℝ)) : ℝ) : ℂ) *
          (∫ v in Ioi (0 : ℝ), tsPsi α z (v • x) *
            ((v ^ ((n : ℝ) * p - 1 - α) * Real.exp (-(v ^ p * η)) : ℝ) : ℂ)) ∂R := by
    rw [← Finset.sum_sub_distrib]; exact Finset.sum_congr rfl fun n hn ↦ (hRn_both n hn).2
  rw [hR0_term, hb0_inner]
  rw [show ∀ a1 a2 a3 a4 a5 a6 a7 : ℂ,
      a1 + a2 - a3 - a4 + (a5 + (a6 + a7)) =
      a1 + a2 + (a5 + (a6 - a4) + (a7 - a3)) from fun _ _ _ _ _ _ _ ↦ by ring]
  rw [hsum_Rn, hcp_both.2, hts_diff]; ring

/-- **Theorem 4.1 (, L552–577)**: If $Y = \{Y_t : t \ge 0\}$ is a TSOU
process with parameter $\lambda > 0$ and stationary distribution $\mathrm{TS}^p_\alpha(R, b)$
($p > 0$, $\alpha \in [0, 2)$, $R \ne 0$), then for all $s \ge 0$ and $t > 0$:
(i) the Markov transition kernel $P_t(y, \cdot)$ equals
`tsouTransitionDecompMeasure lam α p R b t y` for every $y \in \mathbb{R}^d$,
(ii) the regular conditional distribution of $Y_{s+t}$ given $Y_s = y$ equals
`tsouTransitionDecompMeasure lam α p R b t y` for $(P \circ Y_s^{-1})$-almost every $y$, and
(iii) the marginal distribution of $Y_{s+t}$ is the kernel pushforward of $P \circ Y_s^{-1}$
along `tsouTransitionDecompMeasure lam α p R b t`. -/
theorem theorem_4_1 {Ω : Type*} [MeasurableSpace Ω] {d : ℕ} {P : Measure Ω}
    [IsProbabilityMeasure P] {lam α p : ℝ}
    {R : Measure (EuclideanSpace ℝ (Fin d))} {b : EuclideanSpace ℝ (Fin d)}
    {Y₀ : Ω → EuclideanSpace ℝ (Fin d)} {L Y : ℝ → Ω → EuclideanSpace ℝ (Fin d)}
    (hTS : IsTSOUProcess P lam α p R b Y₀ L Y) (hR0 : R ≠ 0)
    {s t : ℝ} (hs : 0 ≤ s) (ht : 0 < t) :
    (∀ y : EuclideanSpace ℝ (Fin d),
      levyOUTransitionKernel lam (P.map (L 1)) t y =
        tsouTransitionDecompMeasure lam α p R b t y) ∧
    (∀ᵐ y ∂(P.map (Y s)),
      condDistrib (Y (s + t)) (Y s) P y =
        tsouTransitionDecompMeasure lam α p R b t y) ∧
    P.map (Y (s + t)) =
      (P.map (Y s)).bind (tsouTransitionDecompMeasure lam α p R b t) := by
  have hRfin := hTS.rosinski.isFiniteMeasure
  have hγpos : 0 < (tsouGamma α p : ℝ) := Nat.cast_pos.mpr (one_le_tsouGamma α p)
  have hη1 : 1 < Real.exp (p * lam * t) :=
    Real.one_lt_exp_iff.mpr (by have := hTS.p_pos; have := hTS.lam_pos; positivity)
  have : IsProbabilityMeasure (normalizedMeasure R) := isProbabilityMeasure_normalizedMeasure R hR0
  have : IsProbabilityMeasure (igaMeasure α (tsouGamma α p : ℝ) p (Real.exp (p * lam * t))) :=
    isProbabilityMeasure_igaMeasure hγpos hTS.p_pos hη1 (alpha_lt_mul_tsouGamma hTS.p_pos)
  have : IsProbabilityMeasure (tsouJumpMeasure lam α p t R) :=
    (Measure.isProbabilityMeasure_map_iff (by fun_prop : Measurable _).aemeasurable).mpr
      inferInstance
  have : IsProbabilityMeasure (convMeasureList ((List.range (tsouGamma α p - 1)).map fun i ↦
      (tsMeasure (α - ((i + 1 : ℕ) : ℝ) * p) p (tsouRosinskiN lam p t R (i + 1)) 0).map
        (fun x ↦ Real.exp (-lam * t) • x))) :=
    isProbabilityMeasure_convMeasureList _ fun μ hμ ↦ by
      obtain ⟨i, _, rfl⟩ := List.mem_map.mp hμ
      exact (Measure.isProbabilityMeasure_map_iff (by fun_prop : Measurable _).aemeasurable).mpr
        inferInstance
  have heq : ∀ y : EuclideanSpace ℝ (Fin d),
      levyOUTransitionKernel lam (P.map (L 1)) t y =
        tsouTransitionDecompMeasure lam α p R b t y := fun y ↦ by
    have : IsProbabilityMeasure (tsouTransitionDecompMeasure lam α p R b t y) := by
      rw [tsouTransitionDecompMeasure]; infer_instance
    refine Measure.ext_of_charFun <| funext fun z ↦ ?_
    rw [hTS.charFun_transitionKernel ht y z,
      charFun_tsouTransitionDecompMeasure hTS.lam_pos hTS.alpha_mem.1 hTS.alpha_mem.2
        hTS.p_pos hTS.rosinski hR0 b ht y z]
  refine ⟨heq, ?_, ?_⟩
  · filter_upwards [hTS.toIsOUProcess.condDistrib_add_ae_eq hs ht.le] with y hy
    rw [hy, heq y]
  · rw [hTS.toIsOUProcess.map_add_eq_bind hs ht.le]
    congr 1
    exact funext heq

/-- Remark on $\alpha = 0$ (L579): when $\alpha = 0$, $\gamma = 1$, $b_0 = 0$, and
$X_0 \sim \delta_0$, so the TSOU transition law reduces to a deterministic shift plus a compound
Poisson distribution. -/
theorem tsouTransitionDecompMeasure_alpha_zero {d : ℕ} (lam p : ℝ)
    (R : Measure (EuclideanSpace ℝ (Fin d))) (b : EuclideanSpace ℝ (Fin d))
    (t : ℝ) (y : EuclideanSpace ℝ (Fin d)) :
    tsouGamma 0 p = 1 ∧
      tsouDriftShift0 lam 0 p t R = 0 ∧
      tsMeasure 0 p (tsouRosinski0 lam 0 t R) 0 = Measure.dirac 0 ∧
      tsouTransitionDecompMeasure lam 0 p R b t y =
        (TauCeti.Probability.compoundPoissonMeasure
          (Real.toNNReal (R.real univ * igaConstK 0 1 p (Real.exp (p * lam * t))))
          (tsouJumpMeasure lam 0 p t R)).map
          (fun w ↦ Real.exp (-lam * t) • y + (1 - Real.exp (-lam * t)) • b + w) := by
  have hγ : tsouGamma 0 p = 1 := by simp [tsouGamma_def]
  have hb0 : tsouDriftShift0 lam 0 p t R = 0 := by simp [tsouDriftShift0]
  have hR0 : tsouRosinski0 lam 0 t R = 0 := by simp [tsouRosinski0]
  have hX0 : tsMeasure 0 p (tsouRosinski0 lam 0 t R) 0 = Measure.dirac 0 := by
    rw [hR0, tsMeasure_zero_measure]
  refine ⟨hγ, hb0, hX0, ?_⟩
  have hnorm_le : normalizedMeasure R univ ≤ 1 := by
    rw [normalizedMeasure_def, smul_apply, smul_eq_mul]
    exact ENNReal.inv_mul_le_one (R univ)
  have higa_le : igaMeasure 0 (tsouGamma 0 p : ℝ) p (Real.exp (p * lam * t)) univ ≤ 1 := by
    rw [hγ, Nat.cast_one]
    by_cases hcond : 0 < p ∧ 1 < Real.exp (p * lam * t)
    · have : IsProbabilityMeasure (igaMeasure 0 1 p (Real.exp (p * lam * t))) :=
        isProbabilityMeasure_igaMeasure one_pos hcond.1 hcond.2 (by linarith)
      rw [measure_univ]
    · have hzero : igaMeasure 0 1 p (Real.exp (p * lam * t)) = 0 := by
        rw [igaMeasure_def]
        have hpdf0 : (fun u ↦ ENNReal.ofReal (igaPDF 0 1 p (Real.exp (p * lam * t)) u)) = 0 := by
          ext u; simp only [Pi.zero_apply, igaPDF_apply]
          have hn : ¬(0 < (1 : ℝ) ∧ 0 < p ∧ 1 < Real.exp (p * lam * t) ∧ 0 < p * 1 ∧ 0 < u) :=
            fun hh ↦ hcond ⟨hh.2.1, hh.2.2.1⟩
          rw [ite_eq_right_iff.mpr fun hh ↦ (hn hh).elim, ENNReal.ofReal_zero]
        rw [hpdf0, withDensity_zero]
      rw [hzero]; simp
  have : IsFiniteMeasure (normalizedMeasure R) := ⟨hnorm_le.trans_lt ENNReal.one_lt_top⟩
  have : IsFiniteMeasure (igaMeasure 0 (tsouGamma 0 p : ℝ) p (Real.exp (p * lam * t))) :=
    ⟨higa_le.trans_lt ENNReal.one_lt_top⟩
  have hjump_le : tsouJumpMeasure lam 0 p t R univ ≤ 1 := by
    rw [tsouJumpMeasure, Measure.map_apply
      (by fun_prop : Measurable fun q : Euc d × ℝ ↦ q.2 • q.1) MeasurableSet.univ,
      Set.preimage_univ, ← Set.univ_prod_univ, Measure.prod_prod]
    exact mul_le_one' hnorm_le higa_le
  have : IsFiniteMeasure (tsouJumpMeasure lam 0 p t R) := ⟨hjump_le.trans_lt ENNReal.one_lt_top⟩
  have hpow_le : ∀ n : ℕ, (tsouJumpMeasure lam 0 p t R).convolutionPower n univ ≤ 1 := by
    intro n; induction n with
    | zero => simp [Measure.convolutionPower_zero]
    | succ n ih =>
      have : IsFiniteMeasure ((tsouJumpMeasure lam 0 p t R).convolutionPower n) :=
        ⟨ih.trans_lt ENNReal.one_lt_top⟩
      rw [Measure.convolutionPower_succ, Measure.conv,
        Measure.map_apply measurable_add MeasurableSet.univ, Set.preimage_univ,
        ← Set.univ_prod_univ, Measure.prod_prod]
      exact mul_le_one' ih hjump_le
  have : IsFiniteMeasure (TauCeti.Probability.compoundPoissonMeasure
      (Real.toNNReal (R.real univ * igaConstK 0 1 p (Real.exp (p * lam * t))))
      (tsouJumpMeasure lam 0 p t R)) := by
    refine ⟨?_⟩
    rw [TauCeti.Probability.compoundPoissonMeasure_apply]
    calc ∫⁻ n, (tsouJumpMeasure lam 0 p t R).convolutionPower n univ ∂poissonMeasure _
        ≤ ∫⁻ _n, (1 : ℝ≥0∞) ∂poissonMeasure _ := lintegral_mono hpow_le
      _ = 1 := by simp
      _ < ⊤ := ENNReal.one_lt_top
  rw [tsouTransitionDecompMeasure, hγ, hb0, hX0]
  simp only [Nat.sub_self, Finset.Icc_eq_empty_of_lt zero_lt_one, Finset.sum_empty,
    List.range_zero, List.map_nil, convMeasureList, sub_zero, neg_zero, zero_mul, Real.exp_zero,
    one_mul, Nat.cast_one, Measure.dirac_conv, zero_add, Measure.map_id']

end Papers.arxiv_2203_00635
