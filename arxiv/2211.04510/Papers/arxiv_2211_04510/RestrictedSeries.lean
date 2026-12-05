module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ruihua Fan, Pengfei Zhang, Yingfei Gu,
   "Generalized Real-space Chern Number Formula and Entanglement Hamiltonian", arXiv:2211.04510
   (v1), https://arxiv.org/abs/2211.04510, DOI: https://doi.org/10.21468/SciPostPhys.15.6.249.
   Original paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Normed.Group.Tannery
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Basic.Complex.Basic
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import Mathlib.NumberTheory.ZetaValues
import TauCeti.Analysis.SpecialFunctions.Log.NegLogOneSub

/-!
# Combinatorial Beta, Reflection, and Basel Series Identities (Section 3 & Appendix C)

Proves the binomial Beta-integral identity (Eq. C.9), binomial reflection sign-reversal
coefficients (Eq. 3.2), and the harmonic and Basel series identities underlying the single- and
double-logarithm commutator formulas (Eq. 3.3).

## Main declarations

- `binomial_beta_sum_identity`: exact combinatorial sum identity (Eq. C.9).
- `binomial_reflection_coeff_real`, `restricted_commutator_reflection_left_coeff`,
  `restricted_commutator_reflection_right_coeff`: reflection sign-reversal coefficients (Eq. 3.2).
- `log_commutator_coeff_single`, `log_commutator_coeff_double`: $3$ and $\pi^2$ series
  identities (Eq. 3.3).
-/

public section

noncomputable section

open Filter Topology

namespace Papers.arxiv_2211_04510

/-! ### Section 2: Combinatorial Beta-integral, reflection, and Basel series identities -/

section CombinatorialIdentities

private lemma intervalIntegrable_sum {ι : Type*} (s : Finset ι) (f : ι → ℝ → ℝ) {a b : ℝ}
    (hf : ∀ i ∈ s, IntervalIntegrable (f i) MeasureTheory.volume a b) :
    IntervalIntegrable (fun x ↦ ∑ i ∈ s, f i x) MeasureTheory.volume a b := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i₀ s hi₀ ih =>
      have h := (hf i₀ (Finset.mem_insert_self i₀ s)).add
        (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))
      convert h using 1
      ext x
      simp [Finset.sum_insert hi₀]

private lemma intervalIntegral_sum {ι : Type*} (s : Finset ι) (f : ι → ℝ → ℝ) {a b : ℝ}
    (hf : ∀ i ∈ s, IntervalIntegrable (f i) MeasureTheory.volume a b) :
    ∫ x in a..b, (∑ i ∈ s, f i x) = ∑ i ∈ s, ∫ x in a..b, f i x := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i₀ s hi₀ ih =>
      simp_rw [Finset.sum_insert hi₀]
      rw [intervalIntegral.integral_add (hf i₀ (Finset.mem_insert_self i₀ s))
        (intervalIntegrable_sum s f fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)),
        ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)]

private lemma beta_intervalIntegral (p q : ℕ) :
    ∫ x in (0 : ℝ)..1, x ^ p * (1 - x) ^ q =
      (p.factorial * q.factorial : ℝ) / ((p + q + 1).factorial : ℝ) := by
  induction q generalizing p with
  | zero =>
      simp only [pow_zero, mul_one, Nat.factorial_zero, Nat.cast_one, add_zero]
      rw [integral_pow]
      simp only [one_pow, zero_pow (Nat.succ_ne_zero p), sub_zero, Nat.factorial_succ,
        Nat.cast_mul, Nat.cast_add, Nat.cast_one]
      have hp : (p.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero p)
      have hp1 : (p + 1 : ℝ) ≠ 0 := by positivity
      field_simp [hp, hp1]
  | succ q ih =>
      let u : ℝ → ℝ := fun x ↦ (1 - x) ^ (q + 1)
      let u' : ℝ → ℝ := fun x ↦ -((q + 1 : ℝ) * (1 - x) ^ q)
      let v : ℝ → ℝ := fun x ↦ x ^ (p + 1) / (p + 1 : ℝ)
      let v' : ℝ → ℝ := fun x ↦ x ^ p
      have hp1_ne : (p + 1 : ℝ) ≠ 0 := by positivity
      have hu : ∀ x ∈ Set.uIcc (0 : ℝ) 1, HasDerivAt u (u' x) x := by
        intro x _
        have h1 : HasDerivAt (fun y : ℝ ↦ 1 - y) (-1) x := by
          simpa using (hasDerivAt_id x).const_sub (1 : ℝ)
        refine ((hasDerivAt_pow (q + 1) (1 - x)).comp x h1).congr_deriv ?_
        dsimp [u']; push_cast; ring
      have hv : ∀ x ∈ Set.uIcc (0 : ℝ) 1, HasDerivAt v (v' x) x := by
        intro x _
        refine ((hasDerivAt_pow (p + 1) x).div_const (p + 1 : ℝ)).congr_deriv ?_
        dsimp [v']; push_cast; field_simp [hp1_ne]
      have hibp := intervalIntegral.integral_mul_deriv_eq_deriv_mul hu hv
        ((by fun_prop : Continuous u').intervalIntegrable 0 1)
        ((by fun_prop : Continuous v').intervalIntegrable 0 1)
      have hcomm : ∫ x in (0 : ℝ)..1, x ^ p * (1 - x) ^ (q + 1) =
          ∫ x in (0 : ℝ)..1, u x * v' x :=
        intervalIntegral.integral_congr fun x _ ↦ by dsimp [u, v']; ring
      have hbnd : u 1 * v 1 - u 0 * v 0 = 0 := by dsimp [u, v]; simp
      have hrhs : -(∫ x in (0 : ℝ)..1, u' x * v x) =
          ((q + 1 : ℝ) / (p + 1 : ℝ)) * ∫ x in (0 : ℝ)..1, x ^ (p + 1) * (1 - x) ^ q := by
        have heq : (fun x : ℝ ↦ u' x * v x) =
            fun x ↦ -(((q + 1 : ℝ) / (p + 1 : ℝ)) * (x ^ (p + 1) * (1 - x) ^ q)) := by
          ext x; dsimp [u', v]; ring
        simp_rw [heq, intervalIntegral.integral_neg, neg_neg, intervalIntegral.integral_const_mul]
      rw [hcomm, hibp, hbnd, zero_sub, hrhs, ih (p + 1)]
      have heq_fac : p + 1 + q + 1 = p + (q + 1) + 1 := by omega
      rw [heq_fac, Nat.factorial_succ p, Nat.factorial_succ q]
      push_cast
      have hfac_ne : ((p + (q + 1) + 1).factorial : ℝ) ≠ 0 :=
        Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
      field_simp [hp1_ne, hfac_ne]

private lemma binomial_one_sub_pow (m : ℕ) (x : ℝ) :
    (1 - x) ^ m = ∑ m' ∈ Finset.range (m + 1), (-1 : ℝ) ^ m' * (m.choose m' : ℝ) * x ^ m' := by
  calc (1 - x) ^ m = ((-x) + 1) ^ m := by ring
    _ = ∑ m' ∈ Finset.range (m + 1), (-x) ^ m' * (1 : ℝ) ^ (m - m') * (m.choose m' : ℝ) :=
        add_pow (-x) 1 m
    _ = ∑ m' ∈ Finset.range (m + 1), (-1 : ℝ) ^ m' * (m.choose m' : ℝ) * x ^ m' := by
        refine Finset.sum_congr rfl fun m' _ ↦ ?_
        rw [one_pow, mul_one, neg_eq_neg_one_mul, mul_pow]; ring

/-- Exact combinatorial Beta-binomial sum identity (Appendix C, Eq. C.9): for $m \ge 1$ and
$n \ge 0$, the alternating double sum in Step 5 of Appendix C evaluates to
$\frac{m! n!}{(m + n + 1)!} - \frac{1}{m + n + 1}$. -/
theorem binomial_beta_sum_identity {m : ℕ} (hm : 1 ≤ m) (n : ℕ) :
    (∑ m' ∈ Finset.range m, ∑ n' ∈ Finset.range (n + 1),
        (-1 : ℝ) ^ (m' + n') * ((m - 1).choose m' : ℝ) * (n.choose n' : ℝ) *
          ((m'.factorial * (n' + 1).factorial : ℝ) / ((m' + n' + 2).factorial : ℝ))) -
      (∑ m' ∈ Finset.range m,
        (-1 : ℝ) ^ m' * ((m - 1).choose m' : ℝ) *
          ((m'.factorial * (n + 1).factorial : ℝ) / ((m' + n + 2).factorial : ℝ))) =
      (m.factorial * n.factorial : ℝ) / ((m + n + 1).factorial : ℝ) -
        1 / (m + n + 1 : ℝ) := by
  have hm_eq : m - 1 + 1 = m := Nat.sub_add_cancel hm
  have hterm1 :
      ∑ m' ∈ Finset.range m, ∑ n' ∈ Finset.range (n + 1),
        (-1 : ℝ) ^ (m' + n') * ((m - 1).choose m' : ℝ) * (n.choose n' : ℝ) *
          ((m'.factorial * (n' + 1).factorial : ℝ) / ((m' + n' + 2).factorial : ℝ)) =
      (n.factorial * m.factorial : ℝ) / ((n + m + 1).factorial : ℝ) := by
    have hint (m' n' : ℕ) : IntervalIntegrable (fun x : ℝ ↦
        (-1 : ℝ) ^ (m' + n') * ((m - 1).choose m' : ℝ) * (n.choose n' : ℝ) *
          (x ^ m' * (1 - x) ^ (n' + 1))) MeasureTheory.volume 0 1 :=
      (by fun_prop : Continuous _).intervalIntegrable 0 1
    have hrew :
        ∑ m' ∈ Finset.range m, ∑ n' ∈ Finset.range (n + 1),
          (-1 : ℝ) ^ (m' + n') * ((m - 1).choose m' : ℝ) * (n.choose n' : ℝ) *
            ((m'.factorial * (n' + 1).factorial : ℝ) / ((m' + n' + 2).factorial : ℝ)) =
        ∫ x in (0 : ℝ)..1,
          (∑ m' ∈ Finset.range m, ∑ n' ∈ Finset.range (n + 1),
            (-1 : ℝ) ^ (m' + n') * ((m - 1).choose m' : ℝ) * (n.choose n' : ℝ) *
              (x ^ m' * (1 - x) ^ (n' + 1))) := by
      rw [intervalIntegral_sum _ _ fun m' _ ↦ intervalIntegrable_sum _ _ fun n' _ ↦ hint m' n']
      refine Finset.sum_congr rfl fun m' _ ↦ ?_
      rw [intervalIntegral_sum _ _ fun n' _ ↦ hint m' n']
      refine Finset.sum_congr rfl fun n' _ ↦ ?_
      rw [intervalIntegral.integral_const_mul, beta_intervalIntegral m' (n' + 1)]
      have hidx : m' + (n' + 1) + 1 = m' + n' + 2 := by omega
      rw [hidx]
    have hpoly : ∀ x : ℝ,
        (∑ m' ∈ Finset.range m, ∑ n' ∈ Finset.range (n + 1),
          (-1 : ℝ) ^ (m' + n') * ((m - 1).choose m' : ℝ) * (n.choose n' : ℝ) *
            (x ^ m' * (1 - x) ^ (n' + 1))) = x ^ n * (1 - x) ^ m := by
      intro x
      have hx1 : (1 - x) ^ (m - 1) =
          ∑ m' ∈ Finset.range m, (-1 : ℝ) ^ m' * ((m - 1).choose m' : ℝ) * x ^ m' := by
        simpa only [hm_eq] using binomial_one_sub_pow (m - 1) x
      have hx2 : x ^ n =
          ∑ n' ∈ Finset.range (n + 1), (-1 : ℝ) ^ n' * (n.choose n' : ℝ) * (1 - x) ^ n' := by
        simpa using binomial_one_sub_pow n (1 - x)
      calc (∑ m' ∈ Finset.range m, ∑ n' ∈ Finset.range (n + 1),
              (-1 : ℝ) ^ (m' + n') * ((m - 1).choose m' : ℝ) * (n.choose n' : ℝ) *
                (x ^ m' * (1 - x) ^ (n' + 1)))
          = (∑ m' ∈ Finset.range m, (-1 : ℝ) ^ m' * ((m - 1).choose m' : ℝ) * x ^ m') *
            ((∑ n' ∈ Finset.range (n + 1), (-1 : ℝ) ^ n' * (n.choose n' : ℝ) * (1 - x) ^ n') *
              (1 - x)) := by
            rw [Finset.sum_mul]
            refine Finset.sum_congr rfl fun m' _ ↦ ?_
            rw [Finset.sum_mul, Finset.mul_sum]
            refine Finset.sum_congr rfl fun n' _ ↦ ?_
            rw [pow_add, pow_succ]; ring
        _ = (1 - x) ^ (m - 1) * (x ^ n * (1 - x)) := by rw [← hx1, ← hx2]
        _ = x ^ n * ((1 - x) ^ (m - 1) * (1 - x)) := by ring
        _ = x ^ n * (1 - x) ^ m := by rw [← pow_succ, hm_eq]
    rw [hrew]
    simp_rw [hpoly]
    exact beta_intervalIntegral n m
  have hterm2 :
      ∑ m' ∈ Finset.range m,
        (-1 : ℝ) ^ m' * ((m - 1).choose m' : ℝ) *
          ((m'.factorial * (n + 1).factorial : ℝ) / ((m' + n + 2).factorial : ℝ)) =
      1 / (m + n + 1 : ℝ) := by
    have hrew :
        ∑ m' ∈ Finset.range m,
          (-1 : ℝ) ^ m' * ((m - 1).choose m' : ℝ) *
            ((m'.factorial * (n + 1).factorial : ℝ) / ((m' + n + 2).factorial : ℝ)) =
        ∫ x in (0 : ℝ)..1,
          (∑ m' ∈ Finset.range m,
            (-1 : ℝ) ^ m' * ((m - 1).choose m' : ℝ) * (x ^ m' * (1 - x) ^ (n + 1))) := by
      rw [intervalIntegral_sum _ _ fun m' _ ↦ (by fun_prop : Continuous _).intervalIntegrable 0 1]
      refine Finset.sum_congr rfl fun m' _ ↦ ?_
      rw [intervalIntegral.integral_const_mul, beta_intervalIntegral m' (n + 1)]
      have hidx : m' + (n + 1) + 1 = m' + n + 2 := by omega
      rw [hidx]
    have hpoly : ∀ x : ℝ,
        (∑ m' ∈ Finset.range m,
          (-1 : ℝ) ^ m' * ((m - 1).choose m' : ℝ) * (x ^ m' * (1 - x) ^ (n + 1))) =
        x ^ 0 * (1 - x) ^ (m + n) := by
      intro x
      have hx1 : (1 - x) ^ (m - 1) =
          ∑ m' ∈ Finset.range m, (-1 : ℝ) ^ m' * ((m - 1).choose m' : ℝ) * x ^ m' := by
        simpa only [hm_eq] using binomial_one_sub_pow (m - 1) x
      have hexp : m - 1 + (n + 1) = m + n := by omega
      calc (∑ m' ∈ Finset.range m,
              (-1 : ℝ) ^ m' * ((m - 1).choose m' : ℝ) * (x ^ m' * (1 - x) ^ (n + 1)))
          = (∑ m' ∈ Finset.range m, (-1 : ℝ) ^ m' * ((m - 1).choose m' : ℝ) * x ^ m') *
              (1 - x) ^ (n + 1) := by
            rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun m' _ ↦ by ring
        _ = (1 - x) ^ (m - 1) * (1 - x) ^ (n + 1) := by rw [← hx1]
        _ = x ^ 0 * (1 - x) ^ (m + n) := by rw [← pow_add, hexp, pow_zero, one_mul]
    rw [hrew]
    simp_rw [hpoly]
    rw [beta_intervalIntegral 0 (m + n)]
    simp only [Nat.factorial_zero, Nat.cast_one, one_mul, zero_add, Nat.factorial_succ]
    push_cast
    have hfac : ((m + n).factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
    have hmn1 : (m + n + 1 : ℝ) ≠ 0 := by positivity
    field_simp [hfac, hmn1]
  rw [hterm1, hterm2]
  have hcomm_add : n + m + 1 = m + n + 1 := by omega
  rw [hcomm_add, mul_comm (n.factorial : ℝ)]

/-- Binomial reflection identity for the restricted commutator coefficient (Section 3, Eq. 3.2):
for $m \ge 1$ and $n \ge 0$,
$\sum_{m'=0}^m (-1)^{m'} \binom{m}{m'} \left(\frac{1}{m'+n+1} - \frac{m'! n!}{(m'+n+1)!}\right)
= -\left(\frac{1}{m+n+1} - \frac{m! n!}{(m+n+1)!}\right)$. -/
theorem binomial_reflection_coeff_real {m : ℕ} (hm : 1 ≤ m) (n : ℕ) :
    ∑ m' ∈ Finset.range (m + 1),
      (-1 : ℝ) ^ m' * (m.choose m' : ℝ) *
        (1 / (m' + n + 1 : ℝ) -
          (m'.factorial * n.factorial : ℝ) / ((m' + n + 1).factorial : ℝ)) =
      -(1 / (m + n + 1 : ℝ) -
        (m.factorial * n.factorial : ℝ) / ((m + n + 1).factorial : ℝ)) := by
  have hs1 :
      ∑ m' ∈ Finset.range (m + 1),
        (-1 : ℝ) ^ m' * (m.choose m' : ℝ) * (1 / (m' + n + 1 : ℝ)) =
      (n.factorial * m.factorial : ℝ) / ((n + m + 1).factorial : ℝ) := by
    have hrew :
        ∑ m' ∈ Finset.range (m + 1),
          (-1 : ℝ) ^ m' * (m.choose m' : ℝ) * (1 / (m' + n + 1 : ℝ)) =
        ∫ x in (0 : ℝ)..1,
          (∑ m' ∈ Finset.range (m + 1), (-1 : ℝ) ^ m' * (m.choose m' : ℝ) * x ^ (m' + n)) := by
      rw [intervalIntegral_sum _ _ fun m' _ ↦ (by fun_prop : Continuous _).intervalIntegrable 0 1]
      refine Finset.sum_congr rfl fun m' _ ↦ ?_
      rw [intervalIntegral.integral_const_mul, integral_pow]
      simp only [one_pow, zero_pow (Nat.succ_ne_zero _), sub_zero]; push_cast; ring
    have hpoly : ∀ x : ℝ,
        (∑ m' ∈ Finset.range (m + 1), (-1 : ℝ) ^ m' * (m.choose m' : ℝ) * x ^ (m' + n)) =
        x ^ n * (1 - x) ^ m := by
      intro x
      calc (∑ m' ∈ Finset.range (m + 1), (-1 : ℝ) ^ m' * (m.choose m' : ℝ) * x ^ (m' + n))
          = x ^ n * (∑ m' ∈ Finset.range (m + 1), (-1 : ℝ) ^ m' * (m.choose m' : ℝ) * x ^ m') := by
            rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun m' _ ↦ by rw [pow_add]; ring
        _ = x ^ n * (1 - x) ^ m := by rw [← binomial_one_sub_pow]
    rw [hrew]; simp_rw [hpoly]; exact beta_intervalIntegral n m
  have hs2 :
      ∑ m' ∈ Finset.range (m + 1),
        (-1 : ℝ) ^ m' * (m.choose m' : ℝ) *
          ((m'.factorial * n.factorial : ℝ) / ((m' + n + 1).factorial : ℝ)) =
      1 / (m + n + 1 : ℝ) := by
    rcases eq_or_ne n 0 with rfl | hn
    · have hterm (m' : ℕ) :
          (m'.factorial * (0 : ℕ).factorial : ℝ) / ((m' + 0 + 1).factorial : ℝ) =
            1 / (m' + 1 : ℝ) := by
        simp only [Nat.factorial_zero, Nat.cast_one, mul_one, add_zero, Nat.factorial_succ]
        push_cast
        have hfac : (m'.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
        have hm1 : (m' + 1 : ℝ) ≠ 0 := by positivity
        field_simp [hfac, hm1]
      simp_rw [hterm]
      rw [show (∑ m' ∈ Finset.range (m + 1),
            (-1 : ℝ) ^ m' * (m.choose m' : ℝ) * (1 / (m' + 1 : ℝ))) =
          ∫ x in (0 : ℝ)..1,
            (∑ m' ∈ Finset.range (m + 1), (-1 : ℝ) ^ m' * (m.choose m' : ℝ) * x ^ m') by
          rw [intervalIntegral_sum _ _ fun m' _ ↦
            (by fun_prop : Continuous _).intervalIntegrable 0 1]
          refine Finset.sum_congr rfl fun m' _ ↦ ?_
          rw [intervalIntegral.integral_const_mul, integral_pow]; simp]
      simp_rw [← binomial_one_sub_pow m]
      have h1 : (fun x : ℝ ↦ (1 - x) ^ m) = fun x : ℝ ↦ x ^ 0 * (1 - x) ^ m := by ext x; simp
      rw [h1, beta_intervalIntegral 0 m]
      simp only [Nat.factorial_zero, Nat.cast_one, one_mul, zero_add, Nat.factorial_succ]
      push_cast
      have hfac : (m.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
      have hm1 : (m + 1 : ℝ) ≠ 0 := by positivity
      field_simp [hfac, hm1]; ring
    · have hrew :
          ∑ m' ∈ Finset.range (m + 1),
            (-1 : ℝ) ^ m' * (m.choose m' : ℝ) *
              ((m'.factorial * n.factorial : ℝ) / ((m' + n + 1).factorial : ℝ)) =
          ∫ x in (0 : ℝ)..1,
            (∑ m' ∈ Finset.range (m + 1),
              (-1 : ℝ) ^ m' * (m.choose m' : ℝ) * (x ^ m' * (1 - x) ^ n)) := by
        rw [intervalIntegral_sum _ _ fun m' _ ↦ (by fun_prop : Continuous _).intervalIntegrable 0 1]
        refine Finset.sum_congr rfl fun m' _ ↦ ?_
        rw [intervalIntegral.integral_const_mul, beta_intervalIntegral m' n]
      have hpoly : ∀ x : ℝ,
          (∑ m' ∈ Finset.range (m + 1),
            (-1 : ℝ) ^ m' * (m.choose m' : ℝ) * (x ^ m' * (1 - x) ^ n)) =
          x ^ 0 * (1 - x) ^ (m + n) := by
        intro x
        calc (∑ m' ∈ Finset.range (m + 1),
                (-1 : ℝ) ^ m' * (m.choose m' : ℝ) * (x ^ m' * (1 - x) ^ n))
            = (∑ m' ∈ Finset.range (m + 1), (-1 : ℝ) ^ m' * (m.choose m' : ℝ) * x ^ m') *
                (1 - x) ^ n := by
              rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun m' _ ↦ by ring
          _ = (1 - x) ^ m * (1 - x) ^ n := by rw [← binomial_one_sub_pow]
          _ = x ^ 0 * (1 - x) ^ (m + n) := by rw [← pow_add, pow_zero, one_mul]
      rw [hrew]; simp_rw [hpoly]; rw [beta_intervalIntegral 0 (m + n)]
      simp only [Nat.factorial_zero, Nat.cast_one, one_mul, zero_add, Nat.factorial_succ]
      push_cast
      have hfac : ((m + n).factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
      have hmn1 : (m + n + 1 : ℝ) ≠ 0 := by positivity
      field_simp [hfac, hmn1]
  have hsplit :
      ∑ m' ∈ Finset.range (m + 1),
        (-1 : ℝ) ^ m' * (m.choose m' : ℝ) *
          (1 / (m' + n + 1 : ℝ) -
            (m'.factorial * n.factorial : ℝ) / ((m' + n + 1).factorial : ℝ)) =
      (∑ m' ∈ Finset.range (m + 1),
        (-1 : ℝ) ^ m' * (m.choose m' : ℝ) * (1 / (m' + n + 1 : ℝ))) -
      (∑ m' ∈ Finset.range (m + 1),
        (-1 : ℝ) ^ m' * (m.choose m' : ℝ) *
          ((m'.factorial * n.factorial : ℝ) / ((m' + n + 1).factorial : ℝ))) := by
    rw [← Finset.sum_sub_distrib]; refine Finset.sum_congr rfl fun m' _ ↦ by ring
  rw [hsplit, hs1, hs2]
  have hcomm_add : n + m + 1 = m + n + 1 := by omega
  rw [hcomm_add, mul_comm (n.factorial : ℝ)]; ring

/-- Complex reflection formula for the restricted commutator power series (Section 3, Eq. 3.2):
replacing $P_{AB}$ by $1 - P_{AB}$ flips the sign of the commutator invariant. -/
theorem restricted_commutator_reflection_left_coeff {m : ℕ} (hm : 1 ≤ m) (n : ℕ) (ν : ℂ) :
    ∑ m' ∈ Finset.range (m + 1),
      (-1 : ℂ) ^ m' * (m.choose m' : ℂ) *
        (6 * (1 / (m' + n + 1 : ℂ) -
          ((m'.factorial : ℂ) * (n.factorial : ℂ)) / ((m' + n + 1).factorial : ℂ)) * ν) =
      -6 * (1 / (m + n + 1 : ℂ) -
        ((m.factorial : ℂ) * (n.factorial : ℂ)) / ((m + n + 1).factorial : ℂ)) * ν := by
  have hreal := congrArg (fun r : ℝ ↦ (6 : ℂ) * (r : ℂ) * ν) (binomial_reflection_coeff_real hm n)
  push_cast at hreal
  calc ∑ m' ∈ Finset.range (m + 1),
        (-1 : ℂ) ^ m' * (m.choose m' : ℂ) *
          (6 * (1 / (m' + n + 1 : ℂ) -
            ((m'.factorial : ℂ) * (n.factorial : ℂ)) / ((m' + n + 1).factorial : ℂ)) * ν)
      = (6 : ℂ) * (∑ m' ∈ Finset.range (m + 1),
          (-1 : ℂ) ^ m' * (m.choose m' : ℂ) *
            (1 / (m' + n + 1 : ℂ) -
              ((m'.factorial : ℂ) * (n.factorial : ℂ)) / ((m' + n + 1).factorial : ℂ))) * ν := by
        rw [Finset.mul_sum, Finset.sum_mul]; refine Finset.sum_congr rfl fun m' _ ↦ by ring
    _ = _ := by convert hreal using 1; ring

/-- Complex right-reflection formula for the restricted commutator power series (Section 3,
Eq. 3.2): replacing $P_{BC}$ by $1 - P_{BC}$ flips the sign of the commutator invariant. -/
theorem restricted_commutator_reflection_right_coeff (m : ℕ) {n : ℕ} (hn : 1 ≤ n) (ν : ℂ) :
    ∑ n' ∈ Finset.range (n + 1),
      (-1 : ℂ) ^ n' * (n.choose n' : ℂ) *
        (6 * (1 / (m + n' + 1 : ℂ) -
          ((m.factorial : ℂ) * (n'.factorial : ℂ)) / ((m + n' + 1).factorial : ℂ)) * ν) =
      -6 * (1 / (m + n + 1 : ℂ) -
        ((m.factorial : ℂ) * (n.factorial : ℂ)) / ((m + n + 1).factorial : ℂ)) * ν := by
  have h := restricted_commutator_reflection_left_coeff hn m ν
  have hswap (a b : ℕ) : (a + b + 1 : ℂ) = (b + a + 1 : ℂ) := by norm_cast; omega
  have hswap_fac (a b : ℕ) : ((a + b + 1).factorial : ℂ) = ((b + a + 1).factorial : ℂ) := by
    congr 2; omega
  calc ∑ n' ∈ Finset.range (n + 1),
        (-1 : ℂ) ^ n' * (n.choose n' : ℂ) *
          (6 * (1 / (m + n' + 1 : ℂ) -
            ((m.factorial : ℂ) * (n'.factorial : ℂ)) / ((m + n' + 1).factorial : ℂ)) * ν)
      = ∑ n' ∈ Finset.range (n + 1),
          (-1 : ℂ) ^ n' * (n.choose n' : ℂ) *
            (6 * (1 / (n' + m + 1 : ℂ) -
              ((n'.factorial : ℂ) * (m.factorial : ℂ)) / ((n' + m + 1).factorial : ℂ)) * ν) := by
        refine Finset.sum_congr rfl fun n' _ ↦ ?_
        rw [hswap m n', hswap_fac m n', mul_comm (m.factorial : ℂ)]
    _ = -6 * (1 / (n + m + 1 : ℂ) -
          ((n.factorial : ℂ) * (m.factorial : ℂ)) / ((n + m + 1).factorial : ℂ)) * ν := h
    _ = -6 * (1 / (m + n + 1 : ℂ) -
          ((m.factorial : ℂ) * (n.factorial : ℂ)) / ((m + n + 1).factorial : ℂ)) * ν := by
        rw [hswap n m, hswap_fac n m, mul_comm (n.factorial : ℂ)]

private lemma hasSum_telescoping_shift (a : ℕ) :
    HasSum (fun k : ℕ ↦ (1 : ℝ) / ((k + a + 1 : ℝ) * (k + a + 2 : ℝ)))
      (1 / (a + 1 : ℝ)) := by
  rw [hasSum_iff_tendsto_nat_of_nonneg fun k ↦ by positivity]
  have hpart : ∀ N : ℕ,
      ∑ k ∈ Finset.range N, (1 : ℝ) / ((k + a + 1 : ℝ) * (k + a + 2 : ℝ)) =
        1 / (a + 1 : ℝ) - 1 / (N + a + 1 : ℝ) := by
    intro N
    induction N with
    | zero => simp
    | succ N ih =>
        rw [Finset.sum_range_succ, ih]
        have h1 : (N + a + 1 : ℝ) ≠ 0 := by positivity
        have h2 : (N + a + 2 : ℝ) ≠ 0 := by positivity
        have h3 : (a + 1 : ℝ) ≠ 0 := by positivity
        push_cast; field_simp [h1, h2, h3]; ring
  simp_rw [hpart]
  have htend : Tendsto (fun N : ℕ ↦ (1 : ℝ) / (N + a + 1 : ℝ)) atTop (𝓝 0) := by
    have h1 : Tendsto (fun N : ℕ ↦ (N : ℝ) + ((a : ℝ) + 1)) atTop atTop :=
      tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds
    refine (tendsto_inv_atTop_zero.comp h1).congr fun N ↦ ?_
    dsimp only [Function.comp_apply]; rw [one_div, add_assoc]
  simpa using tendsto_const_nhds.sub htend

/-- Single-logarithm telescoping series identity (Section 3, Eq. 3.3):
$-\sum_{k=0}^\infty \frac{1}{k+1} \cdot 6 \left(\frac{1}{k+3} - \frac{1}{(k+2)(k+3)}\right) = -3$,
corresponding to $12\pi i \mathrm{Tr}(P_{ABC}[\ln P_{AB}, P_{BC}]) = 3\nu(P)$ after combining with
the minus sign of the Mercator series $\ln P_{AB} = -\sum_{k=1}^\infty (1 - P_{AB})^k / k$ and the
reflection sign flip. -/
theorem log_commutator_coeff_single :
    -(∑' k : ℕ, (1 : ℝ) / (k + 1 : ℝ) *
      (6 * (1 / (k + 3 : ℝ) - 1 / ((k + 2 : ℝ) * (k + 3 : ℝ))))) = -3 := by
  have hterm : (fun k : ℕ ↦ (1 : ℝ) / (k + 1 : ℝ) *
        (6 * (1 / (k + 3 : ℝ) - 1 / ((k + 2 : ℝ) * (k + 3 : ℝ))))) =
      fun k : ℕ ↦ (6 : ℝ) * (1 / ((k + 1 + 1 : ℝ) * (k + 1 + 2 : ℝ))) := by
    ext k
    have h1 : (k + 1 : ℝ) ≠ 0 := by positivity
    have h2 : (k + 2 : ℝ) ≠ 0 := by positivity
    have h3 : (k + 3 : ℝ) ≠ 0 := by positivity
    field_simp [h1, h2, h3]; ring
  rw [hterm]
  have hs := (hasSum_telescoping_shift 1).mul_left (6 : ℝ)
  have heq : ∑' k : ℕ, (6 : ℝ) * (1 / ((k + 1 + 1 : ℝ) * (k + 1 + 2 : ℝ))) =
      (6 : ℝ) * (1 / ((1 : ℕ) + 1 : ℝ)) := by
    convert hs.tsum_eq using 2
    push_cast; rfl
  rw [heq]; norm_num

private lemma hasSum_one_div_succ_sq :
    HasSum (fun j : ℕ ↦ (1 : ℝ) / (j + 1 : ℝ) ^ 2) (Real.pi ^ 2 / 6) := by
  have h0 : HasSum (fun n : ℕ ↦ (1 : ℝ) / (n : ℝ) ^ 2)
      (Real.pi ^ 2 / 6 + ∑ i ∈ Finset.range 1, (1 : ℝ) / (i : ℝ) ^ 2) := by
    simpa using hasSum_zeta_two
  have h : HasSum (fun j : ℕ ↦ (1 : ℝ) / ((j + 1 : ℕ) : ℝ) ^ 2) (Real.pi ^ 2 / 6) :=
    (hasSum_nat_add_iff 1).mpr h0
  refine h.congr_fun fun j ↦ ?_
  push_cast; simp

private lemma hasSum_factorial_ratio (j : ℕ) :
    HasSum (fun k : ℕ ↦ ((j + 1).factorial * k.factorial : ℝ) / ((j + k + 3).factorial : ℝ))
      (1 / ((j + 2 : ℝ) ^ 2)) := by
  rw [hasSum_iff_tendsto_nat_of_nonneg fun k ↦ by positivity]
  have hpart : ∀ N : ℕ,
      ∑ k ∈ Finset.range N,
        ((j + 1).factorial * k.factorial : ℝ) / ((j + k + 3).factorial : ℝ) =
      (1 / (j + 2 : ℝ)) *
        (((j + 1).factorial : ℝ) / ((j + 2).factorial : ℝ) -
          ((j + 1).factorial * N.factorial : ℝ) / ((j + N + 2).factorial : ℝ)) := by
    intro N
    induction N with
    | zero => simp
    | succ N ih =>
        rw [Finset.sum_range_succ, ih]
        have hj2 : (j + 2 : ℝ) ≠ 0 := by positivity
        have hfac1 : ((j + N + 2).factorial : ℝ) ≠ 0 :=
          Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
        have hidx : j + (N + 1) + 2 = j + N + 3 := by omega
        have hstep : ((j + N + 3).factorial : ℝ) =
            (j + N + 3 : ℝ) * ((j + N + 2).factorial : ℝ) := by
          rw [Nat.factorial_succ]; push_cast; ring
        have hNstep : ((N + 1).factorial : ℝ) = (N + 1 : ℝ) * (N.factorial : ℝ) := by
          rw [Nat.factorial_succ]; push_cast; ring
        rw [hidx, hstep, hNstep]
        have hjN3 : (j + N + 3 : ℝ) ≠ 0 := by positivity
        field_simp [hj2, hfac1, hjN3]; ring
  simp_rw [hpart]
  have hhead : ((j + 1).factorial : ℝ) / ((j + 2).factorial : ℝ) = 1 / (j + 2 : ℝ) := by
    have hstep : ((j + 2).factorial : ℝ) = (j + 2 : ℝ) * ((j + 1).factorial : ℝ) := by
      rw [Nat.factorial_succ]; push_cast; ring
    have hfac : ((j + 1).factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
    have hj2 : (j + 2 : ℝ) ≠ 0 := by positivity
    rw [hstep]; field_simp [hfac, hj2]
  have htail : Tendsto (fun N : ℕ ↦
      ((j + 1).factorial * N.factorial : ℝ) / ((j + N + 2).factorial : ℝ)) atTop (𝓝 0) := by
    refine squeeze_zero (g := fun N : ℕ ↦ ((j + 1).factorial : ℝ) * (1 / (N + 1 : ℝ)))
      (fun N ↦ by positivity) (fun N ↦ ?_) ?_
    · have hle_nat : (N + 1) * N.factorial ≤ (j + N + 2).factorial := by
        calc (N + 1) * N.factorial = (N + 1).factorial := (Nat.factorial_succ N).symm
          _ ≤ (j + N + 2).factorial := Nat.factorial_le (by omega)
      have hle_real : ((N + 1 : ℝ) * (N.factorial : ℝ)) ≤ ((j + N + 2).factorial : ℝ) := by
        exact_mod_cast hle_nat
      rw [mul_one_div, div_le_div_iff₀ (by positivity) (by positivity)]
      calc ((j + 1).factorial * N.factorial : ℝ) * (N + 1 : ℝ)
          = ((j + 1).factorial : ℝ) * ((N + 1 : ℝ) * (N.factorial : ℝ)) := by ring
        _ ≤ ((j + 1).factorial : ℝ) * ((j + N + 2).factorial : ℝ) := by gcongr
    · have ht : Tendsto (fun N : ℕ ↦ (N : ℝ) + 1) atTop atTop :=
        tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds
      simpa [one_div] using (tendsto_inv_atTop_zero.comp ht).const_mul ((j + 1).factorial : ℝ)
  have hlim : Tendsto (fun n : ℕ ↦
      (1 / (j + 2 : ℝ)) *
        (((j + 1).factorial : ℝ) / ((j + 2).factorial : ℝ) -
          ((j + 1).factorial * n.factorial : ℝ) / ((j + n + 2).factorial : ℝ)))
      atTop (𝓝 ((1 / (j + 2 : ℝ)) * (((j + 1).factorial : ℝ) / ((j + 2).factorial : ℝ) - 0))) :=
    (tendsto_const_nhds.sub htail).const_mul (1 / (j + 2 : ℝ))
  simp_rw [hhead, sub_zero] at hlim
  have hj2 : (j + 2 : ℝ) ≠ 0 := by positivity
  have hsq : (1 / (j + 2 : ℝ)) * (1 / (j + 2 : ℝ)) = 1 / ((j + 2 : ℝ) ^ 2) := by
    field_simp [hj2]
  simp_rw [hhead]
  rwa [hsq] at hlim

private lemma tendsto_finset_sum_zero {ι : Type*} (s : Finset ι) (f : ι → ℕ → ℝ)
    (hf : ∀ i ∈ s, Tendsto (f i) atTop (𝓝 0)) :
    Tendsto (fun N : ℕ ↦ ∑ i ∈ s, f i N) atTop (𝓝 0) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s has ih =>
      simp_rw [Finset.sum_insert has]
      simpa using (hf a (Finset.mem_insert_self a s)).add
        (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma inner_double_log_hasSum (j : ℕ) :
    HasSum (fun k : ℕ ↦ (1 : ℝ) / ((j + 1 : ℝ) * (k + 1 : ℝ)) *
      (6 * (1 / (j + k + 3 : ℝ) -
        ((j + 1).factorial * (k + 1).factorial : ℝ) / ((j + k + 3).factorial : ℝ))))
      ((6 / ((j + 1 : ℝ) * (j + 2 : ℝ))) *
        (∑ r ∈ Finset.range (j + 2), (1 : ℝ) / (r + 1 : ℝ)) -
        6 / ((j + 1 : ℝ) * (j + 2 : ℝ) ^ 2)) := by
  have hsplit : ∀ k : ℕ,
      (1 : ℝ) / ((j + 1 : ℝ) * (k + 1 : ℝ)) *
        (6 * (1 / (j + k + 3 : ℝ) -
          ((j + 1).factorial * (k + 1).factorial : ℝ) / ((j + k + 3).factorial : ℝ))) =
      (6 / ((j + 1 : ℝ) * (j + 2 : ℝ))) *
        (1 / (k + 1 : ℝ) - 1 / (k + j + 3 : ℝ)) -
      (6 / (j + 1 : ℝ)) *
        (((j + 1).factorial * k.factorial : ℝ) / ((j + k + 3).factorial : ℝ)) := by
    intro k
    have hj1 : (j + 1 : ℝ) ≠ 0 := by positivity
    have hj2 : (j + 2 : ℝ) ≠ 0 := by positivity
    have hk1 : (k + 1 : ℝ) ≠ 0 := by positivity
    have hjk3 : (j + k + 3 : ℝ) ≠ 0 := by positivity
    have hk1_fac : ((k + 1).factorial : ℝ) = (k + 1 : ℝ) * (k.factorial : ℝ) := by
      rw [Nat.factorial_succ]; push_cast; ring
    rw [hk1_fac]
    have hcomm : (k + j + 3 : ℝ) = (j + k + 3 : ℝ) := by ring
    rw [hcomm]; field_simp [hj1, hj2, hk1, hjk3]; ring
  simp_rw [hsplit]
  have h1 : HasSum (fun k : ℕ ↦ (1 : ℝ) / (k + 1 : ℝ) - 1 / (k + j + 3 : ℝ))
      (∑ r ∈ Finset.range (j + 2), (1 : ℝ) / (r + 1 : ℝ)) := by
    rw [hasSum_iff_tendsto_nat_of_nonneg]
    · have hpart : ∀ N : ℕ,
          ∑ k ∈ Finset.range N, ((1 : ℝ) / (k + 1 : ℝ) - 1 / (k + j + 3 : ℝ)) =
            (∑ r ∈ Finset.range (j + 2), (1 : ℝ) / (r + 1 : ℝ)) -
              (∑ r ∈ Finset.range (j + 2), (1 : ℝ) / (N + r + 1 : ℝ)) := by
        intro N
        induction N with
        | zero => simp
        | succ N ih =>
            rw [Finset.sum_range_succ, ih]
            have hshift :
                ∑ r ∈ Finset.range (j + 2), (1 : ℝ) / ((N + 1 : ℕ) + r + 1 : ℝ) =
                (∑ r ∈ Finset.range (j + 1), (1 : ℝ) / (N + (r + 1) + 1 : ℝ)) +
                  1 / ((N + 1 : ℕ) + (j + 1) + 1 : ℝ) := by
              rw [Finset.sum_range_succ]
              congr 1
              · refine Finset.sum_congr rfl fun r _ ↦ ?_
                push_cast; ring
              · push_cast; ring
            have hprev :
                ∑ r ∈ Finset.range (j + 2), (1 : ℝ) / (N + r + 1 : ℝ) =
                1 / (N + 1 : ℝ) +
                  ∑ r ∈ Finset.range (j + 1), (1 : ℝ) / (N + (r + 1) + 1 : ℝ) := by
              rw [Finset.sum_range_succ']; simp [add_comm]
            rw [hshift, hprev]
            have hlast : (1 : ℝ) / ((N + 1 : ℕ) + (j + 1) + 1 : ℝ) =
                1 / (N + j + 3 : ℝ) := by push_cast; ring
            rw [hlast]; ring
      simp_rw [hpart]
      have htail : Tendsto (fun N : ℕ ↦ ∑ r ∈ Finset.range (j + 2), (1 : ℝ) / (N + r + 1 : ℝ))
          atTop (𝓝 0) := by
        refine tendsto_finset_sum_zero (Finset.range (j + 2)) _ fun r _ ↦ ?_
        have ht : Tendsto (fun N : ℕ ↦ (N : ℝ) + ((r : ℝ) + 1)) atTop atTop :=
          tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds
        refine (tendsto_inv_atTop_zero.comp ht).congr fun N ↦ ?_
        dsimp only [Function.comp_apply]; rw [one_div, add_assoc]
      simpa using tendsto_const_nhds.sub htail
    · intro k
      apply sub_nonneg.mpr
      exact one_div_le_one_div_of_le (by positivity) (by linarith [Nat.cast_nonneg (α := ℝ) j])
  have hs := (h1.mul_left (6 / ((j + 1 : ℝ) * (j + 2 : ℝ)))).sub
    ((hasSum_factorial_ratio j).mul_left (6 / (j + 1 : ℝ)))
  refine hs.congr_fun (fun _ ↦ rfl) |>.trans_eq ?_
  have hj1 : (j + 1 : ℝ) ≠ 0 := by positivity
  have hj2 : (j + 2 : ℝ) ≠ 0 := by positivity
  field_simp [hj1, hj2]

/-- Double-logarithm Basel series identity (Section 3, Eq. 3.3):
$\sum_{j=0}^\infty \sum_{k=0}^\infty \frac{1}{(j+1)(k+1)} \cdot 6 \left(\frac{1}{j+k+3} -
\frac{(j+1)!(k+1)!}{(j+k+3)!}\right) = \pi^2$,
corresponding to $12\pi i \mathrm{Tr}(P_{ABC}[\ln P_{AB}, \ln P_{BC}]) = \pi^2 \nu(P)$. -/
theorem log_commutator_coeff_double :
    ∑' j : ℕ, ∑' k : ℕ,
      ((1 : ℝ) / ((j + 1 : ℝ) * (k + 1 : ℝ))) *
        (6 * (1 / (j + k + 3 : ℝ) -
          ((j + 1).factorial * (k + 1).factorial : ℝ) / ((j + k + 3).factorial : ℝ))) =
      Real.pi ^ 2 := by
  simp_rw [(inner_double_log_hasSum _).tsum_eq]
  have hnonneg : ∀ j : ℕ,
      0 ≤ (6 / ((j + 1 : ℝ) * (j + 2 : ℝ))) *
          (∑ r ∈ Finset.range (j + 2), (1 : ℝ) / (r + 1 : ℝ)) -
          6 / ((j + 1 : ℝ) * (j + 2 : ℝ) ^ 2) := by
    intro j
    rw [← (inner_double_log_hasSum j).tsum_eq]
    refine tsum_nonneg fun k ↦ ?_
    refine mul_nonneg (by positivity) (mul_nonneg (by norm_num) (sub_nonneg.mpr ?_))
    have hle_nat : (j + k + 3) * ((j + 1).factorial * (k + 1).factorial) ≤
        (j + k + 3).factorial := by
      calc (j + k + 3) * ((j + 1).factorial * (k + 1).factorial)
          ≤ (j + k + 3) * (j + k + 2).factorial := by
            gcongr
            have hchoose := Nat.factorial_mul_factorial_dvd_factorial_add (j + 1) (k + 1)
            have hadd : j + 1 + (k + 1) = j + k + 2 := by omega
            rw [hadd] at hchoose
            exact Nat.le_of_dvd (Nat.factorial_pos _) hchoose
        _ = (j + k + 3).factorial := (Nat.factorial_succ (j + k + 2)).symm
    have hle_real :
        (j + k + 3 : ℝ) * (((j + 1).factorial * (k + 1).factorial : ℝ)) ≤
          ((j + k + 3).factorial : ℝ) := by
      exact_mod_cast hle_nat
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    linarith
  have hpart : ∀ N : ℕ,
      ∑ j ∈ Finset.range N,
        ((6 / ((j + 1 : ℝ) * (j + 2 : ℝ))) *
          (∑ r ∈ Finset.range (j + 2), (1 : ℝ) / (r + 1 : ℝ)) -
          6 / ((j + 1 : ℝ) * (j + 2 : ℝ) ^ 2)) =
      (∑ r ∈ Finset.range (N + 1), 6 / (r + 1 : ℝ) ^ 2) -
        (6 / (N + 1 : ℝ)) * (∑ r ∈ Finset.range (N + 1), (1 : ℝ) / (r + 1 : ℝ)) := by
    intro N
    induction N with
    | zero => simp
    | succ N ih =>
        rw [Finset.sum_range_succ, ih, Finset.sum_range_succ _ (N + 1),
          Finset.sum_range_succ _ (N + 1)]
        set H : ℝ := ∑ r ∈ Finset.range (N + 1), (1 : ℝ) / (r + 1 : ℝ)
        have h1 : (N + 1 : ℝ) ≠ 0 := by positivity
        have h2 : (N + 2 : ℝ) ≠ 0 := by positivity
        push_cast; field_simp [h1, h2]; ring
  have htail : Tendsto (fun N : ℕ ↦
      (6 / (N + 1 : ℝ)) * (∑ r ∈ Finset.range (N + 1), (1 : ℝ) / (r + 1 : ℝ)))
      atTop (𝓝 0) := by
    have hH_le : ∀ M : ℕ,
        ∑ r ∈ Finset.range M, (1 : ℝ) / (r + 1 : ℝ) ≤ 2 * Real.sqrt M := by
      intro M
      induction M with
      | zero => simp
      | succ M ih =>
          rw [Finset.sum_range_succ]
          have hstep : 1 / (M + 1 : ℝ) ≤ 2 * (Real.sqrt (M + 1 : ℝ) - Real.sqrt M) := by
            have hprod : (Real.sqrt (M + 1 : ℝ) - Real.sqrt M) *
                (Real.sqrt (M + 1 : ℝ) + Real.sqrt M) = 1 := by
              calc (Real.sqrt (M + 1 : ℝ) - Real.sqrt M) *
                    (Real.sqrt (M + 1 : ℝ) + Real.sqrt M)
                  = Real.sqrt (M + 1 : ℝ) ^ 2 - Real.sqrt M ^ 2 := by ring
                _ = (M + 1 : ℝ) - M := by
                    rw [Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity)]
                _ = 1 := by ring
            have hle_sum : Real.sqrt (M + 1 : ℝ) + Real.sqrt M ≤ 2 * Real.sqrt (M + 1 : ℝ) := by
              linarith [Real.sqrt_le_sqrt (show (M : ℝ) ≤ M + 1 by linarith)]
            have hle_sq : Real.sqrt (M + 1 : ℝ) ≤ M + 1 := by
              have hsq : Real.sqrt (M + 1 : ℝ) ^ 2 ≤ (M + 1 : ℝ) ^ 2 := by
                rw [Real.sq_sqrt (by positivity)]; nlinarith [Nat.cast_nonneg (α := ℝ) M]
              exact le_of_pow_le_pow_left₀ (by norm_num) (by positivity) hsq
            rw [div_le_iff₀ (by positivity)]
            calc (1 : ℝ) = (Real.sqrt (M + 1 : ℝ) - Real.sqrt M) *
                  (Real.sqrt (M + 1 : ℝ) + Real.sqrt M) := hprod.symm
              _ ≤ (Real.sqrt (M + 1 : ℝ) - Real.sqrt M) * (2 * Real.sqrt (M + 1 : ℝ)) := by
                  gcongr; exact sub_nonneg.mpr (Real.sqrt_le_sqrt (by linarith))
              _ ≤ (Real.sqrt (M + 1 : ℝ) - Real.sqrt M) * (2 * (M + 1 : ℝ)) := by
                  gcongr; exact sub_nonneg.mpr (Real.sqrt_le_sqrt (by linarith))
              _ = 2 * (Real.sqrt (M + 1 : ℝ) - Real.sqrt M) * (M + 1 : ℝ) := by ring
          push_cast; linarith
    refine squeeze_zero (g := fun N : ℕ ↦ 12 * (1 / Real.sqrt (N + 1 : ℝ)))
      (fun N ↦ mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ ↦ by positivity))
      (fun N ↦ ?_) ?_
    · have hb := hH_le (N + 1)
      push_cast at hb
      have hpos : (0 : ℝ) < Real.sqrt (N + 1 : ℝ) := by positivity
      calc (6 / (N + 1 : ℝ)) * (∑ r ∈ Finset.range (N + 1), (1 : ℝ) / (r + 1 : ℝ))
          ≤ (6 / (N + 1 : ℝ)) * (2 * Real.sqrt (N + 1 : ℝ)) := by gcongr
        _ = 12 * (Real.sqrt (N + 1 : ℝ) / (N + 1 : ℝ)) := by ring
        _ = 12 * (Real.sqrt (N + 1 : ℝ) / Real.sqrt (N + 1 : ℝ) ^ 2) := by
            rw [Real.sq_sqrt (by positivity)]
        _ = 12 * (1 / Real.sqrt (N + 1 : ℝ)) := by field_simp [hpos.ne']
    · have ht1 : Tendsto (fun N : ℕ ↦ (N : ℝ) + 1) atTop atTop :=
        tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds
      have ht2 : Tendsto (fun N : ℕ ↦ Real.sqrt ((N : ℝ) + 1)) atTop atTop :=
        Real.tendsto_sqrt_atTop.comp ht1
      simpa [one_div] using (tendsto_inv_atTop_zero.comp ht2).const_mul (12 : ℝ)
  have hhead : Tendsto (fun N : ℕ ↦ ∑ r ∈ Finset.range (N + 1), 6 / (r + 1 : ℝ) ^ 2)
      atTop (𝓝 (Real.pi ^ 2)) := by
    have hs := (hasSum_one_div_succ_sq.mul_left 6)
    have h6 : 6 * (Real.pi ^ 2 / 6) = Real.pi ^ 2 := by ring
    rw [h6] at hs
    have ht := hs.tendsto_sum_nat.comp (tendsto_add_atTop_nat 1)
    refine ht.congr fun N ↦ ?_
    dsimp only [Function.comp_apply]
    refine Finset.sum_congr rfl fun r _ ↦ by ring
  have hsum : HasSum (fun j : ℕ ↦
      (6 / ((j + 1 : ℝ) * (j + 2 : ℝ))) *
        (∑ r ∈ Finset.range (j + 2), (1 : ℝ) / (r + 1 : ℝ)) -
        6 / ((j + 1 : ℝ) * (j + 2 : ℝ) ^ 2)) (Real.pi ^ 2) := by
    rw [hasSum_iff_tendsto_nat_of_nonneg hnonneg]
    simp_rw [hpart]
    simpa using hhead.sub htail
  exact hsum.tsum_eq

end CombinatorialIdentities


end Papers.arxiv_2211_04510
