module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hongwu Liu, Kyeong Jin Kim, Theodoros A.
   Tsiftsis, Bruno Clerckx, Kyung Sup Kwak, and H. Vincent Poor, "Cognitive Radio-Inspired
   Rate-Splitting Multiple Access for Semi-Grant-Free Transmissions", arXiv:2208.07155 (v1),
   https://arxiv.org/abs/2208.07155. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2208_07155.OutageDecomposition

import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Data.Nat.Choose.Sum

/-!
# Exact Closed-Form Outage Probability: Theorem 1 and Corollary 2 (`arXiv:2208.07155v1`)

This module formalizes the exact closed-form outage probability analysis of Section III and
Appendix A of Hongwu Liu, Kyeong Jin Kim, Theodoros A. Tsiftsis, Bruno Clerckx, Kyung Sup Kwak,
and H. Vincent Poor, *"Cognitive Radio-Inspired Rate-Splitting Multiple Access for Semi-Grant-Free
Transmissions"* (`arXiv:2208.07155v1`).

## Main declarations
* `nuTerm`, `phiZero`, `phiK`, `muOne`, `muTwo`, `muThree`, `muFour`, `muFive`, `muSix` — exact
  auxiliary coefficients and the piecewise exponential integral `ν(n, μ)` from Theorem 1 and
  Appendix A (`ap:nu_term`).
* `outageProbFormula` — exact closed-form right-hand side of Theorem 1 (`eq:Pout_GFU`) for `K ≥ 2`.
* `outageProbSingleFormula` — exact closed-form right-hand side of Corollary 2 for `K = 1`.
* `outageProbIIZero_eq`, `outageProbIIk_eq`, `outageProbIIKSubOne_eq`, `outageProbI_eq`,
  `outageProbIII_eq` — Appendix A closed-form evaluations for every outage branch.
* `theorem_one_exact_outage` — Theorem 1 (`eq:Pout_GFU`), unconditional for all `K ≥ 2` and all
  `P₀, P_s, R_hat_0, R_hat_s > 0` (confirming Remark 4: no `ε₀ ε_s < 1` restriction is needed).
* `corollary_two_exact_outage` — exact part of Corollary 2 (`K = 1`).
* `theorem_one_witness_K2` — intended-domain non-vacuity witness instantiating Theorem 1 on the
  canonical Rayleigh probability space `TauCeti.Probability.properComplexGaussianMeasure 0 1`
  with `K = 2`, `P₀ = 10`, `P_s = 5`, `R_hat_0 = 1`, `R_hat_s = 1`.

## Source correspondence
* `SGF_NOMA_RS_v4.2_-_Arxiv.tex` §III (Theorem 1 `eq:Pout_GFU`, Remark 4, Corollary 2 exact part)
  and Appendix A (`ap:nu_term` through `eq:Pout_GFU`). Minor intermediate typos in Appendix A
  (such as `η_0` vs `ε_0` in `ap:S0`'s `μ̃_5` and `e^y` vs `e^{-y}` in `ap:PDF_3`) do not affect the
  final closed-form expressions, and are noted in `README.md#formalization-notes`.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Real Set
open scoped BigOperators ComplexOrder

namespace Papers.arxiv_2208_07155

section ExactCoefficients

/-- The piecewise exponential integral
`ν(n, μ) = ∫_{η₀}^{η₀(1 + ε_s)} exp(-(n/(P_s η₀) + μ + 1) x) dx` from Theorem 1 and
Appendix A (`ap:nu_term`). -/
def nuTerm (P₀ P_s R_hat_0 R_hat_s : ℝ) (n : ℕ) (μ : ℝ) : ℝ :=
  let η₀ := eta₀ P₀ R_hat_0
  let εs := epsilonS R_hat_s
  if μ = -1 - (n : ℝ) / (P_s * η₀) then
    εs * η₀
  else
    let c := (n : ℝ) / (P_s * η₀) + μ + 1
    (Real.exp (-η₀ * c) - Real.exp (-η₀ * (1 + εs) * c)) / c

/-- Combinatorial prefactor `φ₀ = K! / (K - 2)!` (equal to `K (K - 1)` for `K ≥ 2`). -/
def phiZero (K : ℕ) : ℝ :=
  (Nat.factorial K : ℝ) / (Nat.factorial (K - 2) : ℝ)

/-- Binomial prefactor `φ_k = K! / (k! (K - k)!) = C(K, k)`. -/
def phiK (K k : ℕ) : ℝ :=
  (Nat.factorial K : ℝ) / ((Nat.factorial k : ℝ) * (Nat.factorial (K - k) : ℝ))

/-- Coefficient `μ₁ = exp((K - n (1 + ε₀)(1 + ε_s)) / P_s)` in Theorem 1. -/
def muOne (K : ℕ) (P_s R_hat_0 R_hat_s : ℝ) (n : ℕ) : ℝ :=
  Real.exp (((K : ℝ) - (n : ℝ) * (1 + epsilon₀ R_hat_0) * (1 + epsilonS R_hat_s)) / P_s)

/-- Coefficient `μ₂ = (K - n) / (P_s η₀) - n P₀ / P_s` in Theorem 1. -/
def muTwo (K : ℕ) (P₀ P_s R_hat_0 : ℝ) (n : ℕ) : ℝ :=
  ((K - n : ℕ) : ℝ) / (P_s * eta₀ P₀ R_hat_0) - (n : ℝ) * P₀ / P_s

/-- Coefficient `μ₃ = exp((K - k - m (1 + ε₀)(1 + ε_s)) / P_s)` in Theorem 1. -/
def muThree (K k : ℕ) (P_s R_hat_0 R_hat_s : ℝ) (m : ℕ) : ℝ :=
  Real.exp (((K - k : ℕ) - (m : ℝ) * (1 + epsilon₀ R_hat_0) * (1 + epsilonS R_hat_s)) / P_s)

/-- Coefficient `μ₄ = (K - k - m) / (P_s η₀) - m P₀ / P_s` in Theorem 1. -/
def muFour (K k : ℕ) (P₀ P_s R_hat_0 : ℝ) (m : ℕ) : ℝ :=
  ((K - k - m : ℕ) : ℝ) / (P_s * eta₀ P₀ R_hat_0) - (m : ℝ) * P₀ / P_s

/-- Coefficient `μ₅ = 1 / (P_s η₀)` in Theorem 1. -/
def muFive (P₀ P_s R_hat_0 : ℝ) : ℝ :=
  1 / (P_s * eta₀ P₀ R_hat_0)

/-- Coefficient `μ₆ = -P₀ / P_s` in Theorem 1 and Corollary 2. -/
def muSix (P₀ P_s : ℝ) : ℝ :=
  -P₀ / P_s

/-- Closed-form right-hand side of Theorem 1 (`eq:Pout_GFU`) for `K ≥ 2`. -/
def outageProbFormula (K : ℕ) (P₀ P_s R_hat_0 R_hat_s : ℝ) : ℝ :=
  let ε₀ := epsilon₀ R_hat_0
  let εs := epsilonS R_hat_s
  let η₀ := eta₀ P₀ R_hat_0
  let ηs := etaS P_s R_hat_s
  (phiZero K / ((K : ℝ) * ((K : ℝ) - 1))) *
      ∑ n ∈ Finset.range (K + 1),
        (Nat.choose K n : ℝ) * (-1 : ℝ) ^ n *
          muOne K P_s R_hat_0 R_hat_s n * nuTerm P₀ P_s R_hat_0 R_hat_s 0 (muTwo K P₀ P_s R_hat_0 n)
  + ∑ k ∈ Finset.Icc 1 (K - 2),
      phiK K k *
        ∑ m ∈ Finset.range (K - k + 1),
          (Nat.choose (K - k) m : ℝ) * (-1 : ℝ) ^ m *
            ∑ n ∈ Finset.range (k + 1),
              (Nat.choose k n : ℝ) * (-1 : ℝ) ^ n * Real.exp ((n : ℝ) / P_s) *
                muThree K k P_s R_hat_0 R_hat_s m *
                  nuTerm P₀ P_s R_hat_0 R_hat_s n (muFour K k P₀ P_s R_hat_0 m)
  + (phiZero K / ((K : ℝ) - 1)) *
      ∑ n ∈ Finset.range K,
        (Nat.choose (K - 1) n : ℝ) * (-1 : ℝ) ^ n * Real.exp ((n : ℝ) / P_s) *
          (Real.exp (1 / P_s) * nuTerm P₀ P_s R_hat_0 R_hat_s n (muFive P₀ P_s R_hat_0) -
            Real.exp (-(ε₀ + εs + ε₀ * εs) / P_s) *
              nuTerm P₀ P_s R_hat_0 R_hat_s n (muSix P₀ P_s))
  + ∑ n ∈ Finset.range (K + 1),
      (Nat.choose K n : ℝ) * (-1 : ℝ) ^ n * Real.exp ((n : ℝ) / P_s) *
        nuTerm P₀ P_s R_hat_0 R_hat_s n 0
  + (1 - Real.exp (-ηs)) ^ K * Real.exp (-η₀ * (1 + εs))
  + ∑ n ∈ Finset.range (K + 1),
      (Nat.choose K n : ℝ) * (-1 : ℝ) ^ n * Real.exp (-(n : ℝ) * ηs) *
        ((1 - Real.exp (-(1 + (n : ℝ) * ηs * P₀) * η₀)) / (1 + (n : ℝ) * ηs * P₀))

/-- Closed-form right-hand side of Corollary 2 for `K = 1`. -/
def outageProbSingleFormula (P₀ P_s R_hat_0 R_hat_s : ℝ) : ℝ :=
  let ε₀ := epsilon₀ R_hat_0
  let εs := epsilonS R_hat_s
  let η₀ := eta₀ P₀ R_hat_0
  let ηs := etaS P_s R_hat_s
  1 - Real.exp (-(ε₀ + εs + ε₀ * εs) / P_s) * nuTerm P₀ P_s R_hat_0 R_hat_s 0 (muSix P₀ P_s)
    - Real.exp (-ηs - η₀ * (1 + εs))
    - (Real.exp (-ηs) * (1 - Real.exp (-η₀ - ε₀ * ηs))) / (1 + P₀ * ηs)

theorem nuTerm_def (P₀ P_s R_hat_0 R_hat_s : ℝ) (n : ℕ) (μ : ℝ) :
    nuTerm P₀ P_s R_hat_0 R_hat_s n μ =
      if μ = -1 - (n : ℝ) / (P_s * eta₀ P₀ R_hat_0) then
        epsilonS R_hat_s * eta₀ P₀ R_hat_0
      else
        (Real.exp (-eta₀ P₀ R_hat_0 * ((n : ℝ) / (P_s * eta₀ P₀ R_hat_0) + μ + 1)) -
          Real.exp (-eta₀ P₀ R_hat_0 * (1 + epsilonS R_hat_s) *
            ((n : ℝ) / (P_s * eta₀ P₀ R_hat_0) + μ + 1))) /
          ((n : ℝ) / (P_s * eta₀ P₀ R_hat_0) + μ + 1) := (rfl)

theorem phiZero_eq {K : ℕ} (hK : 2 ≤ K) :
    phiZero K = (K : ℝ) * ((K : ℝ) - 1) := by
  simp only [phiZero]
  obtain ⟨m, rfl⟩ : ∃ m, K = m + 2 := ⟨K - 2, by omega⟩
  have hfac : (Nat.factorial (m + 2) : ℝ) = ((m + 2 : ℕ) : ℝ) * ((m + 1 : ℕ) : ℝ) *
      (Nat.factorial m : ℝ) := by
    simp [Nat.factorial_succ]
    ring
  have hne : (Nat.factorial m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero m)
  rw [show m + 2 - 2 = m by omega, hfac]
  field_simp [hne]
  push_cast
  ring

theorem phiK_eq_choose {K k : ℕ} (hk : k ≤ K) :
    phiK K k = (Nat.choose K k : ℝ) := by
  simp only [phiK]
  have h := Nat.choose_mul_factorial_mul_factorial hk
  have hcast : (Nat.choose K k : ℝ) * (Nat.factorial k : ℝ) * (Nat.factorial (K - k) : ℝ) =
      (Nat.factorial K : ℝ) := by
    exact_mod_cast h
  have hne1 : (Nat.factorial k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
  have hne2 : (Nat.factorial (K - k) : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (K - k))
  rw [div_eq_iff (mul_ne_zero hne1 hne2)]
  linarith

end ExactCoefficients

section IntegralLemmas

private lemma integral_Ioo_eq_intervalIntegral {a b : ℝ} (hab : a ≤ b) (f : ℝ → ℝ) :
    (∫ x in Set.Ioo a b, f x) = ∫ x in a..b, f x := by
  rw [intervalIntegral.integral_of_le hab, MeasureTheory.integral_Ioc_eq_integral_Ioo]

/-- Exact evaluation of `∫_{a}^{b} exp(-c x) dx` on an open interval `(a, b)` with `a ≤ b`. -/
private lemma integral_Ioo_exp_neg_mul {a b c : ℝ} (hab : a ≤ b) :
    (∫ x in Set.Ioo a b, Real.exp (-c * x)) =
      if c = 0 then b - a else (Real.exp (-c * a) - Real.exp (-c * b)) / c := by
  rw [integral_Ioo_eq_intervalIntegral hab]
  split_ifs with hc
  · simp [hc]
  · have hsub := intervalIntegral.mul_integral_comp_mul_left (a := a) (b := b)
      (c := -c) (f := Real.exp)
    rw [integral_exp] at hsub
    have hneg : -c ≠ 0 := neg_ne_zero.mpr hc
    have hmul : (∫ x in a..b, Real.exp (-c * x)) =
        (Real.exp (-c * b) - Real.exp (-c * a)) / (-c) := by
      rw [eq_div_iff hneg, mul_comm]
      exact hsub
    rw [hmul]
    field_simp [hc]
    ring

/-- Evaluation of the exponential integral `ν(n, μ)` from Appendix A (`ap:nu_term`). -/
theorem integral_Ioo_exp_eq_nuTerm {P₀ P_s R_hat_0 R_hat_s : ℝ} (hP₀ : 0 < P₀) (hR₀ : 0 < R_hat_0)
    (hRs : 0 < R_hat_s) (n : ℕ) (μ : ℝ) :
    (∫ x in Set.Ioo (eta₀ P₀ R_hat_0) (eta₀ P₀ R_hat_0 * (1 + epsilonS R_hat_s)),
      Real.exp (-((n : ℝ) / (P_s * eta₀ P₀ R_hat_0) + μ + 1) * x)) =
      nuTerm P₀ P_s R_hat_0 R_hat_s n μ := by
  have ha_pos : 0 < eta₀ P₀ R_hat_0 := eta₀_pos hP₀ hR₀
  have hab : eta₀ P₀ R_hat_0 ≤ eta₀ P₀ R_hat_0 * (1 + epsilonS R_hat_s) :=
    le_mul_of_one_le_right ha_pos.le (by linarith [epsilonS_pos hRs])
  rw [integral_Ioo_exp_neg_mul hab, nuTerm_def]
  have hiff : ((n : ℝ) / (P_s * eta₀ P₀ R_hat_0) + μ + 1 = 0) ↔
      (μ = -1 - (n : ℝ) / (P_s * eta₀ P₀ R_hat_0)) := by
    constructor <;> intro h <;> linarith
  split_ifs with h1 h2 h2
  · ring
  · exact absurd (hiff.mp h1) h2
  · exact absurd (hiff.mpr h2) h1
  · congr 1
    ring_nf

private lemma integrableOn_exp_affine {a b α β : ℝ} :
    IntegrableOn (fun x ↦ Real.exp (α + β * x)) (Set.Ioo a b) volume := by
  have hcont : Continuous (fun x : ℝ ↦ Real.exp (α + β * x)) := by fun_prop
  exact hcont.integrableOn_Icc.mono_set Set.Ioo_subset_Icc_self

private lemma integrableOn_const_mul_exp_affine {a b d α β : ℝ} :
    IntegrableOn (fun x ↦ d * Real.exp (α + β * x)) (Set.Ioo a b) volume :=
  integrableOn_exp_affine.const_mul d

/-- Unified evaluation of the Case II integral for any `k : Fin K` directly from the binomial
expansion of `(1 - e^{-low})^k * (e^{-low} - e^{-high})^{K - k} * e^{-x}` over `(η₀, η₀(1+ε_s))`. -/
private lemma integral_caseII_expanded {K : ℕ} {P₀ P_s R_hat_0 R_hat_s : ℝ}
    (hP₀ : 0 < P₀) (hPs : 0 < P_s) (hR₀ : 0 < R_hat_0) (hRs : 0 < R_hat_s) (k : Fin K) :
    (∫ x in Set.Ioo (eta₀ P₀ R_hat_0) (eta₀ P₀ R_hat_0 * (1 + epsilonS R_hat_s)),
      (Nat.choose K k.1 : ℝ) *
        (1 - Real.exp (-((P₀ * (epsilon₀ R_hat_0)⁻¹ * x - 1) / P_s))) ^ k.1 *
        (Real.exp (-((P₀ * (epsilon₀ R_hat_0)⁻¹ * x - 1) / P_s)) -
          Real.exp (-(((1 + epsilonS R_hat_s) * (1 + epsilon₀ R_hat_0) -
            (1 + P₀ * x)) / P_s))) ^ (K - k.1) *
        Real.exp (-x)) =
    (Nat.choose K k.1 : ℝ) *
      ∑ m ∈ Finset.range (K - k.1 + 1),
        (Nat.choose (K - k.1) m : ℝ) * (-1 : ℝ) ^ m *
          ∑ n ∈ Finset.range (k.1 + 1),
            (Nat.choose k.1 n : ℝ) * (-1 : ℝ) ^ n * Real.exp ((n : ℝ) / P_s) *
              muThree K k.1 P_s R_hat_0 R_hat_s m *
                nuTerm P₀ P_s R_hat_0 R_hat_s n (muFour K k.1 P₀ P_s R_hat_0 m) := by
  let a := eta₀ P₀ R_hat_0
  let b := eta₀ P₀ R_hat_0 * (1 + epsilonS R_hat_s)
  have hη₀_pos : 0 < eta₀ P₀ R_hat_0 := eta₀_pos hP₀ hR₀
  have heps₀_pos : 0 < epsilon₀ R_hat_0 := epsilon₀_pos hR₀
  have hinv_eta : P₀ * (epsilon₀ R_hat_0)⁻¹ = (eta₀ P₀ R_hat_0)⁻¹ := by
    rw [eta₀_def]; field_simp [hP₀.ne', heps₀_pos.ne']
  have hpw : ∀ x : ℝ,
      (Nat.choose K k.1 : ℝ) *
        (1 - Real.exp (-((P₀ * (epsilon₀ R_hat_0)⁻¹ * x - 1) / P_s))) ^ k.1 *
        (Real.exp (-((P₀ * (epsilon₀ R_hat_0)⁻¹ * x - 1) / P_s)) -
          Real.exp (-(((1 + epsilonS R_hat_s) * (1 + epsilon₀ R_hat_0) -
            (1 + P₀ * x)) / P_s))) ^ (K - k.1) *
        Real.exp (-x) =
      (Nat.choose K k.1 : ℝ) *
        ∑ m ∈ Finset.range (K - k.1 + 1),
          ∑ n ∈ Finset.range (k.1 + 1),
            ((Nat.choose (K - k.1) m : ℝ) * (-1 : ℝ) ^ m *
              (Nat.choose k.1 n : ℝ) * (-1 : ℝ) ^ n * Real.exp ((n : ℝ) / P_s) *
              muThree K k.1 P_s R_hat_0 R_hat_s m) *
              Real.exp (-((n : ℝ) / (P_s * eta₀ P₀ R_hat_0) +
                muFour K k.1 P₀ P_s R_hat_0 m + 1) * x) := by
    intro x
    let A := Real.exp (-((P₀ * (epsilon₀ R_hat_0)⁻¹ * x - 1) / P_s))
    let B := Real.exp (-(((1 + epsilonS R_hat_s) * (1 + epsilon₀ R_hat_0) - (1 + P₀ * x)) / P_s))
    have hpow1 : (1 - A) ^ k.1 =
        ∑ n ∈ Finset.range (k.1 + 1), (Nat.choose k.1 n : ℝ) * (-1 : ℝ) ^ n * A ^ n := by
      have h := add_pow (-A) (1 : ℝ) k.1
      rw [show (-A) + 1 = 1 - A by ring] at h
      rw [h]
      refine Finset.sum_congr rfl (fun n _ ↦ ?_)
      rw [one_pow, mul_one, neg_eq_neg_one_mul, mul_pow]
      ring
    have hpow2 : (A - B) ^ (K - k.1) =
        ∑ m ∈ Finset.range (K - k.1 + 1),
          (Nat.choose (K - k.1) m : ℝ) * (-1 : ℝ) ^ m * A ^ (K - k.1 - m) * B ^ m := by
      have h := add_pow (-B) A (K - k.1)
      rw [show (-B) + A = A - B by ring] at h
      rw [h]
      refine Finset.sum_congr rfl (fun m _ ↦ ?_)
      rw [neg_eq_neg_one_mul, mul_pow]
      ring
    change (Nat.choose K k.1 : ℝ) * (1 - A) ^ k.1 * (A - B) ^ (K - k.1) * Real.exp (-x) = _
    rw [hpow1, hpow2, mul_assoc (Nat.choose K k.1 : ℝ), mul_assoc (Nat.choose K k.1 : ℝ)]
    congr 1
    rw [Finset.sum_mul, Finset.sum_mul]
    simp_rw [Finset.mul_sum, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl (fun m hm ↦ ?_)
    refine Finset.sum_congr rfl (fun n _ ↦ ?_)
    have hm_le : m ≤ K - k.1 := Nat.lt_succ_iff.mp (Finset.mem_range.mp hm)
    have hcast_sub : ((K - k.1 - m : ℕ) : ℝ) = ((K - k.1 : ℕ) : ℝ) - (m : ℝ) :=
      Nat.cast_sub hm_le
    have hexp_eq : A ^ n * (A ^ (K - k.1 - m) * B ^ m) * Real.exp (-x) =
        Real.exp ((n : ℝ) / P_s) * muThree K k.1 P_s R_hat_0 R_hat_s m *
          Real.exp (-((n : ℝ) / (P_s * eta₀ P₀ R_hat_0) +
            muFour K k.1 P₀ P_s R_hat_0 m + 1) * x) := by
      simp only [A, B, ← Real.exp_nat_mul, ← Real.exp_add, muThree, muFour]
      congr 1
      rw [hinv_eta, hcast_sub]
      field_simp [hPs.ne', hη₀_pos.ne']
      ring
    calc
      (Nat.choose k.1 n : ℝ) * (-1 : ℝ) ^ n * A ^ n *
          ((Nat.choose (K - k.1) m : ℝ) * (-1 : ℝ) ^ m * A ^ (K - k.1 - m) * B ^ m) *
          Real.exp (-x)
        = (Nat.choose (K - k.1) m : ℝ) * (-1 : ℝ) ^ m *
            (Nat.choose k.1 n : ℝ) * (-1 : ℝ) ^ n *
            (A ^ n * (A ^ (K - k.1 - m) * B ^ m) * Real.exp (-x)) := by ring
      _ = _ := by rw [hexp_eq]; ring
  simp_rw [hpw]
  rw [MeasureTheory.integral_const_mul]
  congr 1
  have hint_inner : ∀ m ∈ Finset.range (K - k.1 + 1), ∀ n ∈ Finset.range (k.1 + 1),
      IntegrableOn (fun x ↦
        ((Nat.choose (K - k.1) m : ℝ) * (-1 : ℝ) ^ m *
          (Nat.choose k.1 n : ℝ) * (-1 : ℝ) ^ n * Real.exp ((n : ℝ) / P_s) *
          muThree K k.1 P_s R_hat_0 R_hat_s m) *
          Real.exp (-((n : ℝ) / (P_s * eta₀ P₀ R_hat_0) +
            muFour K k.1 P₀ P_s R_hat_0 m + 1) * x)) (Set.Ioo a b) volume := by
    intro m _ n _
    simpa [zero_add] using
      (integrableOn_const_mul_exp_affine (a := a) (b := b) (α := 0)
        (β := -((n : ℝ) / (P_s * eta₀ P₀ R_hat_0) + muFour K k.1 P₀ P_s R_hat_0 m + 1))
        (d := (Nat.choose (K - k.1) m : ℝ) * (-1 : ℝ) ^ m *
          (Nat.choose k.1 n : ℝ) * (-1 : ℝ) ^ n * Real.exp ((n : ℝ) / P_s) *
          muThree K k.1 P_s R_hat_0 R_hat_s m))
  rw [MeasureTheory.integral_finsetSum _ (fun m _ ↦ by
    have hcont : Continuous (fun x : ℝ ↦
        ∑ n ∈ Finset.range (k.1 + 1),
          ((Nat.choose (K - k.1) m : ℝ) * (-1 : ℝ) ^ m *
            (Nat.choose k.1 n : ℝ) * (-1 : ℝ) ^ n * Real.exp ((n : ℝ) / P_s) *
            muThree K k.1 P_s R_hat_0 R_hat_s m) *
            Real.exp (-((n : ℝ) / (P_s * eta₀ P₀ R_hat_0) +
              muFour K k.1 P₀ P_s R_hat_0 m + 1) * x)) := by fun_prop
    exact hcont.integrableOn_Icc.mono_set Set.Ioo_subset_Icc_self)]
  refine Finset.sum_congr rfl (fun m hm ↦ ?_)
  rw [MeasureTheory.integral_finsetSum _ (fun n hn ↦ hint_inner m hm n hn)]
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl (fun n _ ↦ ?_)
  rw [MeasureTheory.integral_const_mul, integral_Ioo_exp_eq_nuTerm hP₀ hR₀ hRs]
  ring

end IntegralLemmas

section AppendixAEvaluations

/-- Appendix A.1 (`ap:Q_0_5`): exact closed form for `P_out^{(II, 0)}` when `K ≥ 2`. -/
theorem outageProbIIZero_eq {K : ℕ} (hK : 2 ≤ K) {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {h₀ : Ω → ℂ} {hGFU : Ω → Fin K → ℂ}
    (hh : HasLaw (fun ω ↦ Option.elim' (h₀ ω) (hGFU ω))
      (TauCeti.Probability.properComplexGaussianMeasure 0
        (1 : Matrix (Option (Fin K)) (Option (Fin K)) ℂ)) P)
    {P₀ P_s R_hat_0 R_hat_s : ℝ} (hP₀ : 0 < P₀) (hPs : 0 < P_s) (hR₀ : 0 < R_hat_0)
    (hRs : 0 < R_hat_s) :
    outageProbIIPart P h₀ hGFU P₀ P_s R_hat_0 R_hat_s ⟨0, by omega⟩ =
      (phiZero K / ((K : ℝ) * ((K : ℝ) - 1))) *
        ∑ n ∈ Finset.range (K + 1),
          (Nat.choose K n : ℝ) * (-1 : ℝ) ^ n *
            muOne K P_s R_hat_0 R_hat_s n *
              nuTerm P₀ P_s R_hat_0 R_hat_s 0 (muTwo K P₀ P_s R_hat_0 n) := by
  rw [outageProbIIPart_eq_integral hh hP₀ hPs hR₀ hRs,
    integral_caseII_expanded hP₀ hPs hR₀ hRs ⟨0, by omega⟩]
  have hK0 : (K : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hK1 : ((K : ℝ) - 1) ≠ 0 := by
    have : (2 : ℝ) ≤ K := by exact_mod_cast hK
    linarith
  rw [phiZero_eq hK, div_self (mul_ne_zero hK0 hK1), one_mul]
  simp only [Nat.choose_zero_right, Nat.cast_one, one_mul, Nat.sub_zero]
  refine Finset.sum_congr rfl (fun n _ ↦ ?_)
  rw [show (0 : ℕ) + 1 = 1 from rfl, Finset.sum_range_one]
  simp only [Nat.choose_zero_right, Nat.cast_one, pow_zero, Nat.cast_zero, zero_div, Real.exp_zero,
    mul_one, one_mul, muOne, muTwo, muThree, muFour, Nat.sub_zero]
  ring

/-- Appendix A.2 (`ap:S_k_3`): exact closed form for `P_out^{(II, k)}` with `1 ≤ k ≤ K - 2`. -/
theorem outageProbIIk_eq {K : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {h₀ : Ω → ℂ} {hGFU : Ω → Fin K → ℂ}
    (hh : HasLaw (fun ω ↦ Option.elim' (h₀ ω) (hGFU ω))
      (TauCeti.Probability.properComplexGaussianMeasure 0
        (1 : Matrix (Option (Fin K)) (Option (Fin K)) ℂ)) P)
    {P₀ P_s R_hat_0 R_hat_s : ℝ} (hP₀ : 0 < P₀) (hPs : 0 < P_s) (hR₀ : 0 < R_hat_0)
    (hRs : 0 < R_hat_s) (k : Fin K) :
    outageProbIIPart P h₀ hGFU P₀ P_s R_hat_0 R_hat_s k =
      phiK K k.1 *
        ∑ m ∈ Finset.range (K - k.1 + 1),
          (Nat.choose (K - k.1) m : ℝ) * (-1 : ℝ) ^ m *
            ∑ n ∈ Finset.range (k.1 + 1),
              (Nat.choose k.1 n : ℝ) * (-1 : ℝ) ^ n * Real.exp ((n : ℝ) / P_s) *
                muThree K k.1 P_s R_hat_0 R_hat_s m *
                  nuTerm P₀ P_s R_hat_0 R_hat_s n (muFour K k.1 P₀ P_s R_hat_0 m) := by
  rw [outageProbIIPart_eq_integral hh hP₀ hPs hR₀ hRs k,
    integral_caseII_expanded hP₀ hPs hR₀ hRs k, phiK_eq_choose k.isLt.le]

/-- Appendix A.3 (`ap:Q_k_11`): exact closed form for `P_out^{(II, K - 1)}` when `K ≥ 2`. -/
theorem outageProbIIKSubOne_eq {K : ℕ} (hK : 2 ≤ K) {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {h₀ : Ω → ℂ} {hGFU : Ω → Fin K → ℂ}
    (hh : HasLaw (fun ω ↦ Option.elim' (h₀ ω) (hGFU ω))
      (TauCeti.Probability.properComplexGaussianMeasure 0
        (1 : Matrix (Option (Fin K)) (Option (Fin K)) ℂ)) P)
    {P₀ P_s R_hat_0 R_hat_s : ℝ} (hP₀ : 0 < P₀) (hPs : 0 < P_s) (hR₀ : 0 < R_hat_0)
    (hRs : 0 < R_hat_s) :
    outageProbIIPart P h₀ hGFU P₀ P_s R_hat_0 R_hat_s ⟨K - 1, by omega⟩ =
      (phiZero K / ((K : ℝ) - 1)) *
        ∑ n ∈ Finset.range K,
          (Nat.choose (K - 1) n : ℝ) * (-1 : ℝ) ^ n * Real.exp ((n : ℝ) / P_s) *
            (Real.exp (1 / P_s) * nuTerm P₀ P_s R_hat_0 R_hat_s n (muFive P₀ P_s R_hat_0) -
              Real.exp (-(epsilon₀ R_hat_0 + epsilonS R_hat_s +
                epsilon₀ R_hat_0 * epsilonS R_hat_s) / P_s) *
                nuTerm P₀ P_s R_hat_0 R_hat_s n (muSix P₀ P_s)) := by
  rw [outageProbIIPart_eq_integral hh hP₀ hPs hR₀ hRs,
    integral_caseII_expanded hP₀ hPs hR₀ hRs ⟨K - 1, by omega⟩]
  have hK1 : ((K : ℝ) - 1) ≠ 0 := by
    have : (2 : ℝ) ≤ K := by exact_mod_cast hK
    linarith
  have hphi : phiZero K / ((K : ℝ) - 1) = (K : ℝ) := by
    rw [phiZero_eq hK, mul_div_cancel_right₀ _ hK1]
  have hchoose : (Nat.choose K (K - 1) : ℝ) = (K : ℝ) := by
    have h1 : Nat.choose K (K - 1) = K := by
      rw [← Nat.choose_symm (by omega : K - 1 ≤ K), show K - (K - 1) = 1 by omega,
        Nat.choose_one_right]
    exact_mod_cast h1
  rw [hphi, hchoose]
  congr 1
  have hsub1 : K - (K - 1) = 1 := by omega
  have hadd1 : K - 1 + 1 = K := by omega
  rw [hsub1, hadd1, Finset.sum_range_succ, Finset.sum_range_one]
  simp only [Nat.choose_zero_right, Nat.choose_self, Nat.cast_one, pow_zero, pow_one, one_mul,
    neg_one_mul, sub_eq_add_neg]
  rw [← Finset.sum_neg_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl (fun n _ ↦ ?_)
  have hmu3_0 : muThree K (K - 1) P_s R_hat_0 R_hat_s 0 = Real.exp (1 / P_s) := by
    simp [muThree, hsub1]
  have hmu4_0 : muFour K (K - 1) P₀ P_s R_hat_0 0 = muFive P₀ P_s R_hat_0 := by
    simp [muFour, muFive, hsub1]
  have hmu3_1 : muThree K (K - 1) P_s R_hat_0 R_hat_s 1 =
      Real.exp (-(epsilon₀ R_hat_0 + epsilonS R_hat_s +
        epsilon₀ R_hat_0 * epsilonS R_hat_s) / P_s) := by
    simp only [muThree, hsub1, Nat.cast_one, one_mul]
    congr 1
    ring
  have hmu4_1 : muFour K (K - 1) P₀ P_s R_hat_0 1 = muSix P₀ P_s := by
    simp [muFour, muSix, hsub1, neg_div]
  rw [hmu3_0, hmu4_0, hmu3_1, hmu4_1]
  ring

/-- Appendix A.4 (Case I): exact closed form for `P_out^{(I)}` for all `K ≥ 1`. -/
theorem outageProbI_eq {K : ℕ} (hK : 1 ≤ K) {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {h₀ : Ω → ℂ} {hGFU : Ω → Fin K → ℂ}
    (hh : HasLaw (fun ω ↦ Option.elim' (h₀ ω) (hGFU ω))
      (TauCeti.Probability.properComplexGaussianMeasure 0
        (1 : Matrix (Option (Fin K)) (Option (Fin K)) ℂ)) P)
    {P₀ P_s R_hat_0 R_hat_s : ℝ} (hP₀ : 0 < P₀) (hPs : 0 < P_s) (hR₀ : 0 < R_hat_0)
    (hRs : 0 < R_hat_s) :
    outageProbI hK P h₀ hGFU P₀ P_s R_hat_0 R_hat_s =
      (∑ n ∈ Finset.range (K + 1),
        (Nat.choose K n : ℝ) * (-1 : ℝ) ^ n * Real.exp ((n : ℝ) / P_s) *
          nuTerm P₀ P_s R_hat_0 R_hat_s n 0) +
      (1 - Real.exp (-etaS P_s R_hat_s)) ^ K *
        Real.exp (-eta₀ P₀ R_hat_0 * (1 + epsilonS R_hat_s)) := by
  rw [outageProbI_eq_integral hK hh hP₀ hPs hR₀ hRs]
  have hexp_neg : Real.exp (-(eta₀ P₀ R_hat_0 * (1 + epsilonS R_hat_s))) =
      Real.exp (-eta₀ P₀ R_hat_0 * (1 + epsilonS R_hat_s)) := by congr 1; ring
  rw [hexp_neg]
  congr 1
  have hη₀_pos : 0 < eta₀ P₀ R_hat_0 := eta₀_pos hP₀ hR₀
  have heps₀_pos : 0 < epsilon₀ R_hat_0 := epsilon₀_pos hR₀
  have hinv_eta : P₀ * (epsilon₀ R_hat_0)⁻¹ = (eta₀ P₀ R_hat_0)⁻¹ := by
    rw [eta₀_def]; field_simp [hP₀.ne', heps₀_pos.ne']
  have hpw : ∀ x : ℝ,
      (1 - Real.exp (-((P₀ * (epsilon₀ R_hat_0)⁻¹ * x - 1) / P_s))) ^ K * Real.exp (-x) =
      ∑ n ∈ Finset.range (K + 1),
        ((Nat.choose K n : ℝ) * (-1 : ℝ) ^ n * Real.exp ((n : ℝ) / P_s)) *
          Real.exp (-((n : ℝ) / (P_s * eta₀ P₀ R_hat_0) + 0 + 1) * x) := by
    intro x
    let A := Real.exp (-((P₀ * (epsilon₀ R_hat_0)⁻¹ * x - 1) / P_s))
    have hpow := add_pow (-A) (1 : ℝ) K
    rw [show (-A) + 1 = 1 - A by ring] at hpow
    change (1 - A) ^ K * Real.exp (-x) = _
    rw [hpow, Finset.sum_mul]
    refine Finset.sum_congr rfl (fun n _ ↦ ?_)
    rw [one_pow, mul_one, neg_eq_neg_one_mul, mul_pow]
    have hexp : A ^ n * Real.exp (-x) =
        Real.exp ((n : ℝ) / P_s) *
          Real.exp (-((n : ℝ) / (P_s * eta₀ P₀ R_hat_0) + 0 + 1) * x) := by
      simp only [A, ← Real.exp_nat_mul, ← Real.exp_add]
      congr 1
      rw [hinv_eta]
      field_simp [hPs.ne', hη₀_pos.ne']
      ring
    calc
      (-1 : ℝ) ^ n * A ^ n * (Nat.choose K n : ℝ) * Real.exp (-x)
        = (Nat.choose K n : ℝ) * (-1 : ℝ) ^ n * (A ^ n * Real.exp (-x)) := by ring
      _ = _ := by rw [hexp]; ring
  simp_rw [hpw]
  rw [MeasureTheory.integral_finsetSum _ (fun n _ ↦ by
    change IntegrableOn _ (Set.Ioo (eta₀ P₀ R_hat_0) (eta₀ P₀ R_hat_0 * (1 + epsilonS R_hat_s)))
      volume
    simpa [zero_add] using
      (integrableOn_const_mul_exp_affine (a := eta₀ P₀ R_hat_0)
        (b := eta₀ P₀ R_hat_0 * (1 + epsilonS R_hat_s)) (α := 0)
        (β := -((n : ℝ) / (P_s * eta₀ P₀ R_hat_0) + 0 + 1))
        (d := (Nat.choose K n : ℝ) * (-1 : ℝ) ^ n * Real.exp ((n : ℝ) / P_s))))]
  refine Finset.sum_congr rfl (fun n _ ↦ ?_)
  rw [MeasureTheory.integral_const_mul, integral_Ioo_exp_eq_nuTerm hP₀ hR₀ hRs]

/-- Appendix A.4 (Case III): exact closed form for `P_out^{(III)}` for all `K ≥ 1`. -/
theorem outageProbIII_eq {K : ℕ} (hK : 1 ≤ K) {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {h₀ : Ω → ℂ} {hGFU : Ω → Fin K → ℂ}
    (hh : HasLaw (fun ω ↦ Option.elim' (h₀ ω) (hGFU ω))
      (TauCeti.Probability.properComplexGaussianMeasure 0
        (1 : Matrix (Option (Fin K)) (Option (Fin K)) ℂ)) P)
    {P₀ P_s R_hat_0 R_hat_s : ℝ} (hP₀ : 0 < P₀) (hPs : 0 < P_s) (hR₀ : 0 < R_hat_0)
    (hRs : 0 < R_hat_s) :
    outageProbIII hK P h₀ hGFU P₀ P_s R_hat_0 R_hat_s =
      ∑ n ∈ Finset.range (K + 1),
        (Nat.choose K n : ℝ) * (-1 : ℝ) ^ n * Real.exp (-(n : ℝ) * etaS P_s R_hat_s) *
          ((1 - Real.exp (-(1 + (n : ℝ) * etaS P_s R_hat_s * P₀) * eta₀ P₀ R_hat_0)) /
            (1 + (n : ℝ) * etaS P_s R_hat_s * P₀)) := by
  rw [outageProbIII_eq_integral hK hh hP₀ hPs hR₀ hRs]
  have hη₀_pos : 0 < eta₀ P₀ R_hat_0 := eta₀_pos hP₀ hR₀
  have hηs_pos : 0 < etaS P_s R_hat_s := etaS_pos hPs hRs
  have hpw : ∀ x : ℝ,
      (1 - Real.exp (-(etaS P_s R_hat_s * (P₀ * x + 1)))) ^ K * Real.exp (-x) =
      ∑ n ∈ Finset.range (K + 1),
        ((Nat.choose K n : ℝ) * (-1 : ℝ) ^ n * Real.exp (-(n : ℝ) * etaS P_s R_hat_s)) *
          Real.exp (-(1 + (n : ℝ) * etaS P_s R_hat_s * P₀) * x) := by
    intro x
    let A := Real.exp (-(etaS P_s R_hat_s * (P₀ * x + 1)))
    have hpow := add_pow (-A) (1 : ℝ) K
    rw [show (-A) + 1 = 1 - A by ring] at hpow
    change (1 - A) ^ K * Real.exp (-x) = _
    rw [hpow, Finset.sum_mul]
    refine Finset.sum_congr rfl (fun n _ ↦ ?_)
    rw [one_pow, mul_one, neg_eq_neg_one_mul, mul_pow]
    have hexp : A ^ n * Real.exp (-x) =
        Real.exp (-(n : ℝ) * etaS P_s R_hat_s) *
          Real.exp (-(1 + (n : ℝ) * etaS P_s R_hat_s * P₀) * x) := by
      simp only [A, ← Real.exp_nat_mul, ← Real.exp_add]
      congr 1
      ring
    calc
      (-1 : ℝ) ^ n * A ^ n * (Nat.choose K n : ℝ) * Real.exp (-x)
        = (Nat.choose K n : ℝ) * (-1 : ℝ) ^ n * (A ^ n * Real.exp (-x)) := by ring
      _ = _ := by rw [hexp]; ring
  simp_rw [hpw]
  rw [MeasureTheory.integral_finsetSum _ (fun n _ ↦ by
    change IntegrableOn _ (Set.Ioo 0 (eta₀ P₀ R_hat_0)) volume
    simpa [zero_add] using
      (integrableOn_const_mul_exp_affine (a := 0) (b := eta₀ P₀ R_hat_0) (α := 0)
        (β := -(1 + (n : ℝ) * etaS P_s R_hat_s * P₀))
        (d := (Nat.choose K n : ℝ) * (-1 : ℝ) ^ n * Real.exp (-(n : ℝ) * etaS P_s R_hat_s))))]
  refine Finset.sum_congr rfl (fun n _ ↦ ?_)
  rw [MeasureTheory.integral_const_mul, integral_Ioo_exp_neg_mul hη₀_pos.le]
  have hc_pos : 0 < 1 + (n : ℝ) * etaS P_s R_hat_s * P₀ := by positivity
  simp [hc_pos.ne']

end AppendixAEvaluations

section MainExactTheorems

/-- Helper splitting `∑ k : Fin K, f k` into `k = 0`, `1 ≤ k ≤ K - 2`, and `k = K - 1`
for `K ≥ 2`. -/
private lemma sum_fin_split_ends {K : ℕ} (hK : 2 ≤ K) (f : Fin K → ℝ) (g : ℕ → ℝ)
    (hg : ∀ k : Fin K, k.1 ∈ Finset.Icc 1 (K - 2) → f k = g k.1) :
    (∑ k : Fin K, f k) =
      f ⟨0, by omega⟩ + (∑ k ∈ Finset.Icc 1 (K - 2), g k) + f ⟨K - 1, by omega⟩ := by
  have h1 : (∑ k : Fin K, f k) =
      ∑ i ∈ Finset.range K, if hi : i < K then f ⟨i, hi⟩ else 0 := by
    rw [← Fin.sum_univ_eq_sum_range (fun i ↦ if hi : i < K then f ⟨i, hi⟩ else 0)]
    refine Finset.sum_congr rfl (fun k _ ↦ ?_)
    simp [k.isLt]
  rw [h1]
  have hrange : Finset.range K =
      insert 0 (insert (K - 1) (Finset.Icc 1 (K - 2))) := by
    ext i
    simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Icc]
    omega
  have hnot0 : (0 : ℕ) ∉ insert (K - 1) (Finset.Icc 1 (K - 2)) := by
    simp only [Finset.mem_insert, Finset.mem_Icc]
    omega
  have hnotK1 : K - 1 ∉ Finset.Icc 1 (K - 2) := by
    simp only [Finset.mem_Icc]
    omega
  rw [hrange, Finset.sum_insert hnot0, Finset.sum_insert hnotK1]
  have h0 : (if hi : 0 < K then f ⟨0, hi⟩ else 0) = f ⟨0, by omega⟩ := by
    simp [show 0 < K by omega]
  have hK1 : (if hi : K - 1 < K then f ⟨K - 1, hi⟩ else 0) = f ⟨K - 1, by omega⟩ := by
    simp [show K - 1 < K by omega]
  rw [h0, hK1]
  have hmid : (∑ i ∈ Finset.Icc 1 (K - 2), if hi : i < K then f ⟨i, hi⟩ else 0) =
      ∑ i ∈ Finset.Icc 1 (K - 2), g i := by
    refine Finset.sum_congr rfl (fun i hi ↦ ?_)
    have hlt : i < K := by
      have := (Finset.mem_Icc.mp hi).2
      omega
    simp only [hlt, ↓reduceDIte]
    exact hg ⟨i, hlt⟩ hi
  rw [hmid]
  ring

/-- **Theorem 1** (`eq:Pout_GFU` of `arXiv:2208.07155v1`): for `K ≥ 2` i.i.d. Rayleigh fading GFUs
and an independent Rayleigh fading GBU (`properComplexGaussianMeasure 0 1`), the exact outage
probability of the admitted GFU equals `outageProbFormula K P₀ P_s R_hat_0 R_hat_s`, unconditionally
for all `P₀, P_s, R_hat_0, R_hat_s > 0` (confirming Remark 4). -/
theorem theorem_one_exact_outage {K : ℕ} (hK : 2 ≤ K) {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {h₀ : Ω → ℂ} {hGFU : Ω → Fin K → ℂ}
    (hh : HasLaw (fun ω ↦ Option.elim' (h₀ ω) (hGFU ω))
      (TauCeti.Probability.properComplexGaussianMeasure 0
        (1 : Matrix (Option (Fin K)) (Option (Fin K)) ℂ)) P)
    {P₀ P_s R_hat_0 R_hat_s : ℝ} (hP₀ : 0 < P₀) (hPs : 0 < P_s) (hR₀ : 0 < R_hat_0)
    (hRs : 0 < R_hat_s) :
    outageProb (by omega : 1 ≤ K) P h₀ hGFU P₀ P_s R_hat_0 R_hat_s =
      outageProbFormula K P₀ P_s R_hat_0 R_hat_s := by
  rw [outageProb_eq_sum (by omega : 1 ≤ K) hh hPs,
    outageProbI_eq (by omega : 1 ≤ K) hh hP₀ hPs hR₀ hRs,
    outageProbIII_eq (by omega : 1 ≤ K) hh hP₀ hPs hR₀ hRs,
    outageProbII_def]
  let g : ℕ → ℝ := fun k ↦
    phiK K k *
      ∑ m ∈ Finset.range (K - k + 1),
        (Nat.choose (K - k) m : ℝ) * (-1 : ℝ) ^ m *
          ∑ n ∈ Finset.range (k + 1),
            (Nat.choose k n : ℝ) * (-1 : ℝ) ^ n * Real.exp ((n : ℝ) / P_s) *
              muThree K k P_s R_hat_0 R_hat_s m *
                nuTerm P₀ P_s R_hat_0 R_hat_s n (muFour K k P₀ P_s R_hat_0 m)
  have hII_split := sum_fin_split_ends hK (outageProbIIPart P h₀ hGFU P₀ P_s R_hat_0 R_hat_s) g
    (fun k _ ↦ outageProbIIk_eq hh hP₀ hPs hR₀ hRs k)
  rw [hII_split,
    outageProbIIZero_eq hK hh hP₀ hPs hR₀ hRs,
    outageProbIIKSubOne_eq hK hh hP₀ hPs hR₀ hRs]
  simp only [outageProbFormula, g]
  ring

/-- **Corollary 2 (exact formula)** of `arXiv:2208.07155v1`: for a single GFU (`K = 1`), the exact
outage probability equals `outageProbSingleFormula P₀ P_s R_hat_0 R_hat_s`. -/
theorem corollary_two_exact_outage {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {h₀ : Ω → ℂ} {hGFU : Ω → Fin 1 → ℂ}
    (hh : HasLaw (fun ω ↦ Option.elim' (h₀ ω) (hGFU ω))
      (TauCeti.Probability.properComplexGaussianMeasure 0
        (1 : Matrix (Option (Fin 1)) (Option (Fin 1)) ℂ)) P)
    {P₀ P_s R_hat_0 R_hat_s : ℝ} (hP₀ : 0 < P₀) (hPs : 0 < P_s) (hR₀ : 0 < R_hat_0)
    (hRs : 0 < R_hat_s) :
    outageProb le_rfl P h₀ hGFU P₀ P_s R_hat_0 R_hat_s =
      outageProbSingleFormula P₀ P_s R_hat_0 R_hat_s := by
  rw [outageProb_eq_sum le_rfl hh hPs,
    outageProbI_eq le_rfl hh hP₀ hPs hR₀ hRs,
    outageProbIII_eq le_rfl hh hP₀ hPs hR₀ hRs,
    outageProbII_def, Fin.sum_univ_one,
    outageProbIIk_eq hh hP₀ hPs hR₀ hRs 0]
  have hη₀_pos : 0 < eta₀ P₀ R_hat_0 := eta₀_pos hP₀ hR₀
  have hηs_pos : 0 < etaS P_s R_hat_s := etaS_pos hPs hRs
  have hnu00 : nuTerm P₀ P_s R_hat_0 R_hat_s 0 0 =
      Real.exp (-eta₀ P₀ R_hat_0) - Real.exp (-eta₀ P₀ R_hat_0 * (1 + epsilonS R_hat_s)) := by
    simp [nuTerm_def]
  have hnu_cancel : nuTerm P₀ P_s R_hat_0 R_hat_s 1 0 =
      nuTerm P₀ P_s R_hat_0 R_hat_s 0 (muFive P₀ P_s R_hat_0) := by
    simp only [nuTerm_def, muFive, Nat.cast_one, Nat.cast_zero, zero_div, zero_add]
    have hpos : 0 < 1 / (P_s * eta₀ P₀ R_hat_0) := by positivity
    have hne1 : (0 : ℝ) ≠ -1 - 1 / (P_s * eta₀ P₀ R_hat_0) := by linarith
    have hne2 : 1 / (P_s * eta₀ P₀ R_hat_0) ≠ -1 - 0 := by linarith
    simp only [hne1, hne2, ↓reduceIte]
    ring_nf
  have hmu3_0 : muThree 1 0 P_s R_hat_0 R_hat_s 0 = Real.exp (1 / P_s) := by
    simp [muThree]
  have hmu4_0 : muFour 1 0 P₀ P_s R_hat_0 0 = muFive P₀ P_s R_hat_0 := by
    simp [muFour, muFive]
  have hmu3_1 : muThree 1 0 P_s R_hat_0 R_hat_s 1 =
      Real.exp (-(epsilon₀ R_hat_0 + epsilonS R_hat_s +
        epsilon₀ R_hat_0 * epsilonS R_hat_s) / P_s) := by
    simp only [muThree, Nat.sub_zero, Nat.cast_one, one_mul]
    congr 1
    ring
  have hmu4_1 : muFour 1 0 P₀ P_s R_hat_0 1 = muSix P₀ P_s := by
    simp [muFour, muSix, neg_div]
  have hexp_comb : Real.exp (-etaS P_s R_hat_s) *
      Real.exp (-eta₀ P₀ R_hat_0 * (1 + epsilonS R_hat_s)) =
      Real.exp (-etaS P_s R_hat_s - eta₀ P₀ R_hat_0 * (1 + epsilonS R_hat_s)) := by
    rw [← Real.exp_add]
    congr 1
    ring
  have hprod_eta : etaS P_s R_hat_s * P₀ * eta₀ P₀ R_hat_0 =
      epsilon₀ R_hat_0 * etaS P_s R_hat_s := by
    rw [eta₀_def]
    field_simp [hP₀.ne']
  have hexp_iii : Real.exp (-(1 + etaS P_s R_hat_s * P₀) * eta₀ P₀ R_hat_0) =
      Real.exp (-eta₀ P₀ R_hat_0 - epsilon₀ R_hat_0 * etaS P_s R_hat_s) := by
    congr 1
    linarith [hprod_eta]
  simp only [Fin.val_zero, phiK_eq_choose (Nat.zero_le 1), Nat.choose_zero_right, Nat.sub_zero,
    Finset.sum_range_succ, Nat.choose_self, Nat.cast_one, Nat.cast_zero, pow_zero, pow_one,
    zero_div, Real.exp_zero, zero_mul, neg_zero, add_zero, one_mul, mul_one, neg_one_mul,
    zero_add, Finset.sum_range_zero]
  rw [hnu00, hmu3_0, hmu4_0, hmu3_1, hmu4_1, hnu_cancel, hexp_iii]
  simp only [outageProbSingleFormula]
  have hden : 1 + etaS P_s R_hat_s * P₀ = 1 + P₀ * etaS P_s R_hat_s := by ring
  rw [hden, ← hexp_comb]
  ring

/-- Intended-domain non-vacuity witness for Theorem 1: constructs a concrete Rayleigh fading space
`Ω = Option (Fin 2) → ℂ` equipped with `TauCeti.Probability.properComplexGaussianMeasure 0 1`,
`K = 2`, `P₀ = 10`, `P_s = 5`, `R_hat_0 = 1`, `R_hat_s = 1`, and instantiates
`theorem_one_exact_outage`. -/
theorem theorem_one_witness_K2 :
    let P := TauCeti.Probability.properComplexGaussianMeasure 0
      (1 : Matrix (Option (Fin 2)) (Option (Fin 2)) ℂ)
    let h₀ : (Option (Fin 2) → ℂ) → ℂ := fun z ↦ z none
    let hGFU : (Option (Fin 2) → ℂ) → Fin 2 → ℂ := fun z i ↦ z (some i)
    outageProb (by decide : 1 ≤ 2) P h₀ hGFU 10 5 1 1 =
      outageProbFormula 2 10 5 1 1 := by
  intro P h₀ hGFU
  have hh : HasLaw (fun z : Option (Fin 2) → ℂ ↦ Option.elim' (h₀ z) (hGFU z)) P P := by
    have hid : (fun z : Option (Fin 2) → ℂ ↦ Option.elim' (h₀ z) (hGFU z)) = id := by
      funext z idx
      cases idx <;> rfl
    rw [hid]
    have := TauCeti.Probability.isProbabilityMeasure_properComplexGaussianMeasure
      (m := (0 : Option (Fin 2) → ℂ))
      (C := (1 : Matrix (Option (Fin 2)) (Option (Fin 2)) ℂ))
    exact HasLaw.id
  exact theorem_one_exact_outage (by decide : 2 ≤ 2) hh (by norm_num) (by norm_num)
    (by norm_num) (by norm_num)

end MainExactTheorems

end Papers.arxiv_2208_07155
