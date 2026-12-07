module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: K. Castillo, D. Mbouna, "Proof of two
   conjectures on Askey-Wilson polynomials", arXiv:2202.02637v3, https://arxiv.org/abs/2202.02637,
   DOI: https://doi.org/10.1090/proc/16250. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Mathlib.Algebra.Polynomial.AlgebraMap
public import Mathlib.Algebra.Polynomial.Derivative

import Mathlib.Algebra.Polynomial.BigOperators
import Mathlib.Algebra.Polynomial.Degree.Lemmas
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination

/-!
# Hahn Difference Operator and Limiting Calculus (`arXiv:2202.02637v3`)

Algebraic theory of the division-free Hahn difference / `q`-difference / derivative operator
`hahnDeriv q ω` on `K[X]` over any field `K` (`q ≠ 0`, `∀ m ≥ 1, qInt q m ≠ 0`), unifying the
limiting cases of the Askey–Wilson operator `awDeriv`:

* `q = 1, ω = 0`: ordinary polynomial derivative `Polynomial.derivative` (`d/dx`, $q \to 1$ limit),
* `q = 1, ω ≠ 0`: forward/backward difference operators (`Δ`, `∇`),
* `ω = 0, q ^ m ≠ 1`: Jackson `q`-derivative (`D_q`),
* general `q, ω`: Hahn difference operator `D_{q,ω}`.
-/

public section

namespace Papers.arxiv_2202_02637

open Polynomial
open scoped Polynomial

section HahnOperator

variable {K : Type*} [Field K]

/-- Symmetric-free `q`-integer `[n]_q = ∑_{j < n} q ^ j`. Equals `n` when `q = 1`. -/
def qInt (q : K) (n : ℕ) : K := ∑ j ∈ Finset.range n, q ^ j

theorem qInt_def (q : K) (n : ℕ) : qInt q n = ∑ j ∈ Finset.range n, q ^ j := by rfl

/-- `q`-factorial `[n]_q! = ∏_{j < n} [j + 1]_q`. -/
def qFact (q : K) (n : ℕ) : K := ∏ j ∈ Finset.range n, qInt q (j + 1)

theorem qFact_def (q : K) (n : ℕ) : qFact q n = ∏ j ∈ Finset.range n, qInt q (j + 1) := by rfl

theorem qInt_zero (q : K) : qInt q 0 = 0 := by simp [qInt]
theorem qInt_one (q : K) : qInt q 1 = 1 := by simp [qInt]

theorem qInt_succ (q : K) (n : ℕ) : qInt q (n + 1) = qInt q n + q ^ n := by
  simp [qInt, Finset.sum_range_succ]

theorem qInt_succ' (q : K) (n : ℕ) : qInt q (n + 1) = 1 + q * qInt q n := by
  simp only [qInt, Finset.sum_range_succ', pow_zero, Finset.mul_sum]
  rw [add_comm _ (1 : K)]
  congr 1
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [← pow_succ']

theorem qInt_one_left (n : ℕ) : qInt (1 : K) n = (n : K) := by
  simp [qInt]

theorem qInt_add (q : K) (m n : ℕ) : qInt q (m + n) = qInt q m + q ^ m * qInt q n := by
  simp only [qInt, Finset.sum_range_add, Finset.mul_sum]
  congr 1; refine Finset.sum_congr rfl fun j _ ↦ by rw [pow_add]

theorem qInt_add_sub (q : K) (m k : ℕ) : qInt q (m + k) - q ^ k * qInt q m = qInt q k := by
  rw [add_comm m k, qInt_add]; ring

theorem qInt_sub_one (q : K) {n : ℕ} (hn : 1 ≤ n) : qInt q n - 1 = q * qInt q (n - 1) := by
  rcases n with _ | n
  · omega
  · rw [qInt_succ', Nat.add_sub_cancel]; ring

theorem mul_sub_one_qInt (q : K) (k : ℕ) : (q - 1) * qInt q k = q ^ k - 1 := by
  induction k with
  | zero => simp [qInt_zero]
  | succ k ih => rw [qInt_succ, mul_add, ih, pow_succ']; ring

theorem qFact_zero (q : K) : qFact q 0 = 1 := by simp [qFact]

theorem qFact_succ (q : K) (n : ℕ) : qFact q (n + 1) = qFact q n * qInt q (n + 1) := by
  simp [qFact, Finset.prod_range_succ]

theorem qFact_ne_zero {q : K} (hq : ∀ m : ℕ, 1 ≤ m → qInt q m ≠ 0) (n : ℕ) :
    qFact q n ≠ 0 := by
  induction n with
  | zero => simp [qFact]
  | succ n ih => rw [qFact_succ]; exact mul_ne_zero ih (hq (n + 1) (by omega))

/-- Affine shift operator `p(X) ↦ p(q X + ω)` on `K[X]`. -/
noncomputable def hahnShift (q ω : K) (p : K[X]) : K[X] := p.comp (C q * X + C ω)

theorem hahnShift_def (q ω : K) (p : K[X]) : hahnShift q ω p = p.comp (C q * X + C ω) := by rfl

/-- Inverse affine shift `p(X) ↦ p(q⁻¹ (X - ω))` on `K[X]`. -/
noncomputable def hahnInvShift (q ω : K) (p : K[X]) : K[X] :=
  p.comp (C q⁻¹ * X - C (q⁻¹ * ω))

theorem hahnInvShift_def (q ω : K) (p : K[X]) :
    hahnInvShift q ω p = p.comp (C q⁻¹ * X - C (q⁻¹ * ω)) := by rfl

@[simp] theorem hahnShift_C (q ω a : K) : hahnShift q ω (C a) = C a := by simp [hahnShift]
@[simp] theorem hahnShift_zero (q ω : K) : hahnShift q ω 0 = 0 := by simp [hahnShift]
@[simp] theorem hahnShift_one (q ω : K) : hahnShift q ω 1 = 1 := by simp [hahnShift]
@[simp] theorem hahnShift_X (q ω : K) : hahnShift q ω X = C q * X + C ω := by simp [hahnShift]

theorem hahnShift_add (q ω : K) (f g : K[X]) :
    hahnShift q ω (f + g) = hahnShift q ω f + hahnShift q ω g := by
  simp [hahnShift, add_comp]

theorem hahnShift_sub (q ω : K) (f g : K[X]) :
    hahnShift q ω (f - g) = hahnShift q ω f - hahnShift q ω g := by
  simp [hahnShift, sub_comp]

theorem hahnShift_mul (q ω : K) (f g : K[X]) :
    hahnShift q ω (f * g) = hahnShift q ω f * hahnShift q ω g := by
  simp [hahnShift, mul_comp]

theorem hahnShift_neg (q ω : K) (f : K[X]) :
    hahnShift q ω (-f) = -hahnShift q ω f := by
  simp [hahnShift, neg_comp]

theorem hahnShift_smul (q ω c : K) (f : K[X]) :
    hahnShift q ω (c • f) = c • hahnShift q ω f := by
  simp [hahnShift, smul_eq_C_mul, mul_comp]

theorem hahnShift_one_zero (p : K[X]) : hahnShift (1 : K) 0 p = p := by
  simp [hahnShift]

theorem hahnInvShift_one_zero (p : K[X]) : hahnInvShift (1 : K) 0 p = p := by
  simp [hahnInvShift]

theorem hahnShift_invShift {q : K} (hq : q ≠ 0) (ω : K) (p : K[X]) :
    hahnShift q ω (hahnInvShift q ω p) = p := by
  rw [hahnShift, hahnInvShift, comp_assoc]
  simp only [sub_comp, mul_comp, C_comp, X_comp]
  rw [show C q⁻¹ * (C q * X + C ω) - C (q⁻¹ * ω) = X by
    simp only [mul_add, ← mul_assoc, ← map_mul, inv_mul_cancel₀ hq, map_one, one_mul]; ring,
    comp_X]

theorem hahnInvShift_shift {q : K} (hq : q ≠ 0) (ω : K) (p : K[X]) :
    hahnInvShift q ω (hahnShift q ω p) = p := by
  rw [hahnInvShift, hahnShift, comp_assoc]
  simp only [add_comp, mul_comp, C_comp, X_comp]
  rw [show C q * (C q⁻¹ * X - C (q⁻¹ * ω)) + C ω = X by
    simp only [mul_sub, ← mul_assoc, ← map_mul, mul_inv_cancel₀ hq, map_one, one_mul]; ring,
    comp_X]

@[simp] theorem hahnInvShift_C (q ω a : K) : hahnInvShift q ω (C a) = C a := by
  simp [hahnInvShift]
@[simp] theorem hahnInvShift_zero (q ω : K) : hahnInvShift q ω 0 = 0 := by simp [hahnInvShift]
@[simp] theorem hahnInvShift_one (q ω : K) : hahnInvShift q ω 1 = 1 := by simp [hahnInvShift]
@[simp] theorem hahnInvShift_X (q ω : K) :
    hahnInvShift q ω X = C q⁻¹ * X - C (q⁻¹ * ω) := by
  simp [hahnInvShift]

theorem hahnInvShift_add (q ω : K) (f g : K[X]) :
    hahnInvShift q ω (f + g) = hahnInvShift q ω f + hahnInvShift q ω g := by
  simp [hahnInvShift, add_comp]

theorem hahnInvShift_sub (q ω : K) (f g : K[X]) :
    hahnInvShift q ω (f - g) = hahnInvShift q ω f - hahnInvShift q ω g := by
  simp [hahnInvShift, sub_comp]

theorem hahnInvShift_mul (q ω : K) (f g : K[X]) :
    hahnInvShift q ω (f * g) = hahnInvShift q ω f * hahnInvShift q ω g := by
  simp [hahnInvShift, mul_comp]

theorem hahnInvShift_pow (q ω : K) (f : K[X]) (n : ℕ) :
    hahnInvShift q ω (f ^ n) = (hahnInvShift q ω f) ^ n := by
  simp [hahnInvShift, pow_comp]

theorem hahnInvShift_sum {ι : Type*} (s : Finset ι) (q ω : K) (f : ι → K[X]) :
    hahnInvShift q ω (∑ i ∈ s, f i) = ∑ i ∈ s, hahnInvShift q ω (f i) := by
  simp [hahnInvShift, sum_comp]

theorem hahnShift_natDegree {q : K} (hq : q ≠ 0) (ω : K) (p : K[X]) :
    (hahnShift q ω p).natDegree = p.natDegree := by
  rw [hahnShift, natDegree_comp]
  have hd : (C q * X + C ω).natDegree = 1 := by
    rw [natDegree_add_C, natDegree_C_mul_X _ hq]
  rw [hd, mul_one]

theorem hahnInvShift_natDegree {q : K} (hq : q ≠ 0) (ω : K) (p : K[X]) :
    (hahnInvShift q ω p).natDegree = p.natDegree := by
  rw [hahnInvShift, natDegree_comp]
  have hd : (C q⁻¹ * X - C (q⁻¹ * ω)).natDegree = 1 := by
    rw [natDegree_sub_C, natDegree_C_mul_X _ (inv_ne_zero hq)]
  rw [hd, mul_one]

theorem hahnShift_injective {q : K} (hq : q ≠ 0) (ω : K) :
    Function.Injective (hahnShift q ω) :=
  fun _ _ h ↦ by have := congrArg (hahnInvShift q ω) h; simpa [hahnInvShift_shift hq] using this

theorem hahnInvShift_injective {q : K} (hq : q ≠ 0) (ω : K) :
    Function.Injective (hahnInvShift q ω) :=
  fun _ _ h ↦ by have := congrArg (hahnShift q ω) h; simpa [hahnShift_invShift hq] using this

/-- The division-free Hahn difference operator on `K[X]`:
`D_{q,ω}(X^n) = ∑_{j < n} (q X + ω)^j X^{n - 1 - j}`.
Specializes to `Polynomial.derivative` at `(q, ω) = (1, 0)`, forward/backward difference at
`q = 1, ω ≠ 0`, and Jackson `q`-derivative at `ω = 0`. -/
noncomputable def hahnDeriv (q ω : K) : K[X] →ₗ[K] K[X] where
  toFun p := ∑ n ∈ p.support,
    C (p.coeff n) * ∑ j ∈ Finset.range n, (C q * X + C ω) ^ j * X ^ (n - 1 - j)
  map_add' f g := by
    classical
    have hcoeff0 : ∀ (p : K[X]) n, n ∉ p.support →
        C (p.coeff n) * ∑ j ∈ Finset.range n, (C q * X + C ω) ^ j * X ^ (n - 1 - j) = 0 :=
      fun p n hn ↦ by rw [notMem_support_iff.mp hn, map_zero, zero_mul]
    have hf := Finset.sum_subset (Finset.subset_union_left (s₁ := f.support) (s₂ := g.support))
      (fun n _ hn ↦ hcoeff0 f n hn)
    have hg := Finset.sum_subset (Finset.subset_union_right (s₁ := f.support) (s₂ := g.support))
      (fun n _ hn ↦ hcoeff0 g n hn)
    have hfg := Finset.sum_subset (support_add (p := f) (q := g))
      (fun n _ hn ↦ hcoeff0 (f + g) n hn)
    rw [hfg, hf, hg, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun n _ ↦ ?_
    simp only [coeff_add, map_add, add_mul]
  map_smul' c f := by
    classical
    have hcf : (∑ n ∈ (c • f).support, C ((c • f).coeff n) *
          ∑ j ∈ Finset.range n, (C q * X + C ω) ^ j * X ^ (n - 1 - j)) =
        ∑ n ∈ f.support, C ((c • f).coeff n) *
          ∑ j ∈ Finset.range n, (C q * X + C ω) ^ j * X ^ (n - 1 - j) :=
      Finset.sum_subset (support_smul c f) fun n _ hn ↦ by
        rw [notMem_support_iff.mp hn, map_zero, zero_mul]
    rw [hcf, RingHom.id_apply, Finset.smul_sum]
    refine Finset.sum_congr rfl fun n _ ↦ ?_
    rw [smul_eq_C_mul, coeff_C_mul, map_mul, mul_assoc, ← smul_eq_C_mul]

theorem hahnDeriv_apply (q ω : K) (p : K[X]) :
    hahnDeriv q ω p = ∑ n ∈ p.support,
      C (p.coeff n) * ∑ j ∈ Finset.range n, (C q * X + C ω) ^ j * X ^ (n - 1 - j) := by rfl

theorem hahnDeriv_X_pow (q ω : K) (n : ℕ) :
    hahnDeriv q ω (X ^ n) = ∑ j ∈ Finset.range n, (C q * X + C ω) ^ j * X ^ (n - 1 - j) := by
  change ∑ m ∈ (X ^ n : K[X]).support, _ = _
  rw [← one_mul (X ^ n : K[X]), ← map_one (C : K →+* K[X]), C_mul_X_pow_eq_monomial,
    support_monomial n one_ne_zero]
  simp

@[simp] theorem hahnDeriv_C (q ω a : K) : hahnDeriv q ω (C a) = 0 := by
  rw [← mul_one (C a), ← smul_eq_C_mul, map_smul, show (1 : K[X]) = X ^ 0 from rfl,
    hahnDeriv_X_pow]
  simp

@[simp] theorem hahnDeriv_one (q ω : K) : hahnDeriv q ω 1 = 0 := by
  simpa using hahnDeriv_C q ω 1

@[simp] theorem hahnDeriv_X (q ω : K) : hahnDeriv q ω X = 1 := by
  simpa using hahnDeriv_X_pow q ω 1

theorem hahnDeriv_C_mul (q ω a : K) (p : K[X]) :
    hahnDeriv q ω (C a * p) = C a * hahnDeriv q ω p := by
  rw [← smul_eq_C_mul, map_smul, smul_eq_C_mul]

theorem hahnDeriv_one_zero (p : K[X]) : hahnDeriv (1 : K) 0 p = p.derivative := by
  induction p using Polynomial.induction_on' with
  | add f g hf hg => simp [map_add, hf, hg]
  | monomial n a =>
      rw [← C_mul_X_pow_eq_monomial, hahnDeriv_C_mul, hahnDeriv_X_pow, derivative_C_mul,
        derivative_X_pow]
      simp only [map_one, one_mul, map_zero, add_zero]
      have hs : ∑ j ∈ Finset.range n, (X : K[X]) ^ j * X ^ (n - 1 - j) =
          (n : K[X]) * X ^ (n - 1) := by
        rcases n with _ | n
        · simp
        · simp only [Nat.add_sub_cancel]
          calc ∑ j ∈ Finset.range (n + 1), (X : K[X]) ^ j * X ^ (n - j)
              = ∑ j ∈ Finset.range (n + 1), (X : K[X]) ^ n := by
                refine Finset.sum_congr rfl fun j hj ↦ ?_
                rw [← pow_add, Nat.add_sub_of_le (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj))]
            _ = ((n + 1 : ℕ) : K[X]) * X ^ n := by simp [Finset.sum_const, nsmul_eq_mul]
      rw [hs, show ((n : ℕ) : K[X]) = C (n : K) from map_natCast C n]

theorem mul_hahnDeriv_eq (q ω : K) (p : K[X]) :
    (C (q - 1) * X + C ω) * hahnDeriv q ω p = hahnShift q ω p - p := by
  induction p using Polynomial.induction_on' with
  | add f g hf hg =>
      simp only [map_add, mul_add, hahnShift_add]; linear_combination hf + hg
  | monomial n a =>
      rw [← C_mul_X_pow_eq_monomial, hahnDeriv_C_mul, hahnDeriv_X_pow, hahnShift, mul_comp,
        C_comp, X_pow_comp]
      have hsub : (C (q - 1) * X + C ω) = (C q * X + C ω) - X := by
        simp only [map_sub, map_one]; ring
      rw [mul_left_comm, hsub]
      have hg : ((C q * X + C ω) - X) *
          ∑ j ∈ Finset.range n, (C q * X + C ω) ^ j * X ^ (n - 1 - j) =
          (C q * X + C ω) ^ n - X ^ n := by
        clear a
        induction n with
        | zero => simp
        | succ m ih =>
            rcases m with _ | m
            · simp
            · rw [Finset.sum_range_succ, mul_add]
              simp only [Nat.add_sub_cancel, Nat.sub_self, pow_zero, mul_one]
              have hsh : ∑ j ∈ Finset.range (m + 1), (C q * X + C ω) ^ j * X ^ (m + 1 - j) =
                  (∑ j ∈ Finset.range (m + 1), (C q * X + C ω) ^ j * X ^ (m - j)) * X := by
                rw [Finset.sum_mul]
                refine Finset.sum_congr rfl fun j hj ↦ ?_
                have hjm := Finset.mem_range.mp hj
                rw [mul_assoc, ← pow_succ, show m + 1 - j = (m - j) + 1 by omega]
              simp only [Nat.add_sub_cancel] at ih
              rw [hsh, ← mul_assoc, ih]
              ring
      rw [hg]; ring

theorem hahnDeriv_mul (q ω : K) (f g : K[X]) :
    hahnDeriv q ω (f * g) = hahnDeriv q ω f * g + hahnShift q ω f * hahnDeriv q ω g := by
  induction f using Polynomial.induction_on' with
  | add f₁ f₂ hf₁ hf₂ =>
      simp only [add_mul, map_add, hahnShift_add]; linear_combination hf₁ + hf₂
  | monomial a ca =>
      induction g using Polynomial.induction_on' with
      | add g₁ g₂ hg₁ hg₂ =>
          simp only [mul_add, map_add]; linear_combination hg₁ + hg₂
      | monomial b cb =>
          simp only [← C_mul_X_pow_eq_monomial]
          rw [show (C ca * X ^ a) * (C cb * X ^ b) = C (ca * cb) * X ^ (a + b) by
              simp only [map_mul]; ring,
            hahnDeriv_C_mul, hahnDeriv_C_mul, hahnDeriv_C_mul, hahnDeriv_X_pow, hahnDeriv_X_pow,
            hahnDeriv_X_pow, hahnShift_mul, hahnShift_C, hahnShift, X_pow_comp]
          set Y : K[X] := C q * X + C ω
          have hsplit : ∑ j ∈ Finset.range (a + b), Y ^ j * X ^ (a + b - 1 - j) =
              (∑ j ∈ Finset.range a, Y ^ j * X ^ (a - 1 - j)) * X ^ b +
                Y ^ a * ∑ k ∈ Finset.range b, Y ^ k * X ^ (b - 1 - k) := by
            rw [Finset.sum_range_add, Finset.sum_mul, Finset.mul_sum]
            congr 1
            · refine Finset.sum_congr rfl fun j hj ↦ ?_
              have hja : j < a := Finset.mem_range.mp hj
              rw [mul_assoc, ← pow_add, show a + b - 1 - j = (a - 1 - j) + b by omega]
            · refine Finset.sum_congr rfl fun k _ ↦ ?_
              rw [← mul_assoc, ← pow_add, show a + b - 1 - (a + k) = b - 1 - k by omega]
          rw [hsplit, mul_add, map_mul]; ring

theorem hahnDeriv_X_mul (q ω : K) (p : K[X]) :
    hahnDeriv q ω (X * p) = p + (C q * X + C ω) * hahnDeriv q ω p := by
  rw [hahnDeriv_mul, hahnDeriv_X, one_mul, hahnShift_X]

theorem hahnDeriv_hahnShift (q ω : K) (p : K[X]) :
    hahnDeriv q ω (hahnShift q ω p) = C q * hahnShift q ω (hahnDeriv q ω p) := by
  induction p using Polynomial.induction_on' with
  | add f g hf hg =>
      simp only [hahnShift_add, map_add, mul_add]; linear_combination hf + hg
  | monomial n a =>
      simp only [← C_mul_X_pow_eq_monomial, hahnShift_mul, hahnShift_C, hahnDeriv_C_mul,
        ← mul_assoc (C q), mul_comm (C q) (C a), mul_assoc (C a)]
      congr 1
      induction n with
      | zero => simp
      | succ n ih =>
          rw [pow_succ', hahnShift_mul, hahnShift_X, hahnDeriv_mul, hahnDeriv_X_mul]
          have h1 : hahnDeriv q ω (C q * X + C ω) = C q := by
            rw [map_add, hahnDeriv_C_mul, hahnDeriv_X, hahnDeriv_C, mul_one, add_zero]
          have h2 : hahnShift q ω (C q * X + C ω) = C q * (C q * X + C ω) + C ω := by
            simp only [hahnShift_add, hahnShift_mul, hahnShift_C, hahnShift_X]
          rw [h1, h2, ih]
          simp only [hahnShift_add, hahnShift_mul, hahnShift_C, hahnShift_X]
          ring

theorem hahnDeriv_iterate_X_mul (q ω : K) : ∀ k : ℕ, 1 ≤ k → ∀ p : K[X],
    (hahnDeriv q ω)^[k] (X * p) =
      C (qInt q k) * (hahnDeriv q ω)^[k - 1] p +
        (C (q ^ k) * X + C (qInt q k * ω)) * (hahnDeriv q ω)^[k] p
  | 0, hk, _ => by omega
  | 1, _, p => by
      simp only [Function.iterate_one, Nat.sub_self, Function.iterate_zero_apply, qInt_one,
        map_one, pow_one, one_mul, hahnDeriv_X_mul]
  | k + 2, _, p => by
      have ih := hahnDeriv_iterate_X_mul q ω (k + 1) (by omega) p
      rw [Nat.add_sub_cancel] at ih
      rw [show k + 2 - 1 = k + 1 by omega]
      rw [Function.iterate_succ_apply', ih, map_add, hahnDeriv_C_mul, hahnDeriv_mul]
      have hd : hahnDeriv q ω (C (q ^ (k + 1)) * X + C (qInt q (k + 1) * ω)) =
          C (q ^ (k + 1)) := by
        rw [map_add, hahnDeriv_C_mul, hahnDeriv_X, hahnDeriv_C, mul_one, add_zero]
      have hs : hahnShift q ω (C (q ^ (k + 1)) * X + C (qInt q (k + 1) * ω)) =
          C (q ^ (k + 2)) * X + C (qInt q (k + 2) * ω) := by
        simp only [hahnShift_add, hahnShift_mul, hahnShift_C, hahnShift_X]
        rw [qInt_succ q (k + 1), pow_succ' q (k + 1)]
        simp only [map_add, map_mul]; ring
      rw [hd, hs, ← Function.iterate_succ_apply' (hahnDeriv q ω) k,
        ← Function.iterate_succ_apply' (hahnDeriv q ω) (k + 1), qInt_succ q (k + 1), map_add]
      ring

theorem hahnDeriv_C_mul_iterate (q ω c : K) (p : K[X]) (m : ℕ) :
    (hahnDeriv q ω)^[m] (C c * p) = C c * (hahnDeriv q ω)^[m] p := by
  induction m with
  | zero => rfl
  | succ m ih => simp [Function.iterate_succ_apply', ih, hahnDeriv_C_mul]

theorem hahnDeriv_add_iterate (q ω : K) (f g : K[X]) (m : ℕ) :
    (hahnDeriv q ω)^[m] (f + g) = (hahnDeriv q ω)^[m] f + (hahnDeriv q ω)^[m] g := by
  induction m with
  | zero => rfl
  | succ m ih => simp [Function.iterate_succ_apply', ih]

theorem hahnDeriv_sub_iterate (q ω : K) (f g : K[X]) (m : ℕ) :
    (hahnDeriv q ω)^[m] (f - g) = (hahnDeriv q ω)^[m] f - (hahnDeriv q ω)^[m] g := by
  induction m with
  | zero => rfl
  | succ m ih => simp [Function.iterate_succ_apply', ih]

private lemma finset_sum_coeff' {ι : Type*} (s : Finset ι) (f : ι → K[X]) (k : ℕ) :
    (∑ i ∈ s, f i).coeff k = ∑ i ∈ s, (f i).coeff k := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => simp [Finset.sum_insert ha]

lemma coeff_hahnDeriv_X_pow_pred (q ω : K) (n : ℕ) (hn : 1 ≤ n) :
    (hahnDeriv q ω (X ^ n)).natDegree ≤ n - 1 ∧
      (hahnDeriv q ω (X ^ n)).coeff (n - 1) = qInt q n := by
  rw [hahnDeriv_X_pow]
  have hterm : ∀ j ∈ Finset.range n,
      ((C q * X + C ω) ^ j * X ^ (n - 1 - j)).natDegree ≤ n - 1 ∧
        ((C q * X + C ω) ^ j * X ^ (n - 1 - j)).coeff (n - 1) = q ^ j := fun j hj ↦ by
    have hjlt : j < n := Finset.mem_range.mp hj
    have hd1 : ((C q * X + C ω) ^ j).natDegree ≤ j :=
      (natDegree_pow_le).trans (by
        have hlin : (C q * X + C ω).natDegree ≤ 1 :=
          (natDegree_add_le _ _).trans
            (max_le ((natDegree_C_mul_le _ _).trans natDegree_X_le)
              ((natDegree_C _).le.trans (Nat.zero_le 1)))
        nlinarith)
    have hc1 : ((C q * X + C ω) ^ j).coeff j = q ^ j := by
      have hm : (C q * X + C ω) ^ j = (C q * X) ^ j +
          ((C q * X + C ω) ^ j - (C q * X) ^ j) := by ring
      have hdeg_rem : ((C q * X + C ω) ^ j - (C q * X) ^ j).natDegree < j ∨ j = 0 := by
        rcases j with _ | j
        · exact Or.inr rfl
        · left
          rw [add_pow]
          have hsub : (∑ m ∈ Finset.range (j + 2), (C q * X) ^ m * C ω ^ (j + 1 - m) *
              (((j + 1).choose m : ℕ) : K[X])) - (C q * X) ^ (j + 1) =
              ∑ m ∈ Finset.range (j + 1), (C q * X) ^ m * C ω ^ (j + 1 - m) *
                (((j + 1).choose m : ℕ) : K[X]) := by
            rw [Finset.sum_range_succ]; simp
          rw [hsub]
          refine (natDegree_sum_le_of_forall_le _ _ (n := j) fun m hm ↦ ?_).trans_lt
            (Nat.lt_succ_self j)
          have hmm : m < j + 1 := Finset.mem_range.mp hm
          have h1 : ((C q * X) ^ m * C ω ^ (j + 1 - m) *
              (((j + 1).choose m : ℕ) : K[X])).natDegree ≤ m := by
            rw [show (C q * X) ^ m * C ω ^ (j + 1 - m) * (((j + 1).choose m : ℕ) : K[X]) =
                C (q ^ m * ω ^ (j + 1 - m) * ((j + 1).choose m : K)) * X ^ m by
              simp only [mul_pow, ← map_pow, ← map_natCast C, map_mul]; ring]
            exact (natDegree_C_mul_le _ _).trans (natDegree_X_pow_le _)
          omega
      rcases hdeg_rem with hlt | rfl
      · rw [hm, coeff_add, coeff_eq_zero_of_natDegree_lt hlt, add_zero, mul_pow, ← map_pow,
          coeff_C_mul_X_pow]; simp
      · simp
    have hdeg_p : ((C q * X + C ω) ^ j * X ^ (n - 1 - j)).natDegree ≤ n - 1 := by
      refine (natDegree_mul_le).trans ?_
      rw [natDegree_X_pow]; omega
    have hcoeff_p : ((C q * X + C ω) ^ j * X ^ (n - 1 - j)).coeff (n - 1) = q ^ j := by
      have h1 := coeff_mul_X_pow ((C q * X + C ω) ^ j) (n - 1 - j) j
      rwa [show j + (n - 1 - j) = n - 1 by omega, hc1] at h1
    exact ⟨hdeg_p, hcoeff_p⟩
  constructor
  · exact natDegree_sum_le_of_forall_le _ _ fun j hj ↦ (hterm j hj).1
  · rw [finset_sum_coeff']
    rw [Finset.sum_congr rfl fun j hj ↦ (hterm j hj).2]
    rfl

theorem natDegree_hahnDeriv_le (q ω : K) (p : K[X]) :
    (hahnDeriv q ω p).natDegree ≤ p.natDegree - 1 := by
  change natDegree (∑ n ∈ p.support,
    C (p.coeff n) * ∑ j ∈ Finset.range n, (C q * X + C ω) ^ j * X ^ (n - 1 - j)) ≤ _
  refine natDegree_sum_le_of_forall_le _ _ fun n hn ↦ ?_
  have hnle : n ≤ p.natDegree := le_natDegree_of_mem_supp n hn
  rcases n with _ | n
  · simp
  · refine (natDegree_C_mul_le _ _).trans ?_
    rw [← hahnDeriv_X_pow]
    exact (coeff_hahnDeriv_X_pow_pred q ω (n + 1) (by omega)).1.trans (by omega)

theorem natDegree_hahnDeriv {q ω : K} {p : K[X]} (hp : 1 ≤ p.natDegree)
    (hqn : qInt q p.natDegree ≠ 0) :
    (hahnDeriv q ω p).natDegree = p.natDegree - 1 ∧
      (hahnDeriv q ω p).leadingCoeff = qInt q p.natDegree * p.leadingCoeff := by
  set d := p.natDegree
  have hp_ne : p ≠ 0 := fun h0 ↦ by
    dsimp only [d] at hp; rw [h0, natDegree_zero] at hp; exact absurd hp (by omega)
  have hlc_ne : p.leadingCoeff ≠ 0 := leadingCoeff_ne_zero.mpr hp_ne
  have hc : (hahnDeriv q ω p).coeff (d - 1) = qInt q d * p.leadingCoeff := by
    have hdef : hahnDeriv q ω p =
        ∑ n ∈ p.support, C (p.coeff n) * hahnDeriv q ω (X ^ n) := by
      change ∑ n ∈ p.support, _ = _
      refine Finset.sum_congr rfl fun n _ ↦ ?_
      rw [hahnDeriv_X_pow]
    rw [hdef, finset_sum_coeff']
    have hsplit : ∀ n ∈ p.support,
        (C (p.coeff n) * hahnDeriv q ω (X ^ n)).coeff (d - 1) =
          if n = d then qInt q d * p.leadingCoeff else 0 := fun n hn ↦ by
      have hnle : n ≤ d := le_natDegree_of_mem_supp n hn
      split_ifs with hnd
      · subst hnd
        rw [coeff_C_mul, (coeff_hahnDeriv_X_pow_pred q ω d hp).2, leadingCoeff, mul_comm]
      · rcases n with _ | n
        · simp
        · rw [coeff_C_mul, coeff_eq_zero_of_natDegree_lt
              ((coeff_hahnDeriv_X_pow_pred q ω (n + 1) (by omega)).1.trans_lt (by omega)),
            mul_zero]
    rw [Finset.sum_congr rfl hsplit, Finset.sum_ite_eq']
    have hd_mem : d ∈ p.support := mem_support_iff.mpr (by rw [← leadingCoeff]; exact hlc_ne)
    simp [hd_mem]
  have hne : (hahnDeriv q ω p).coeff (d - 1) ≠ 0 := by rw [hc]; exact mul_ne_zero hqn hlc_ne
  have hdeg : (hahnDeriv q ω p).natDegree = d - 1 :=
    le_antisymm (natDegree_hahnDeriv_le q ω p) (le_natDegree_of_ne_zero hne)
  exact ⟨hdeg, by rw [leadingCoeff, hdeg, hc]⟩

theorem hahnDeriv_ne_zero {q ω : K} {p : K[X]} (hp : 1 ≤ p.natDegree)
    (hqn : qInt q p.natDegree ≠ 0) : hahnDeriv q ω p ≠ 0 := fun h0 ↦ by
  have hc := (natDegree_hahnDeriv (q := q) (ω := ω) hp hqn).2
  rw [h0, leadingCoeff_zero] at hc
  exact mul_ne_zero hqn
    (leadingCoeff_ne_zero.mpr fun hp0 ↦ by rw [hp0, natDegree_zero] at hp; omega) hc.symm

theorem hahnDeriv_iterate_eq_zero_imp_deg_lt {q : K}
    (hq : ∀ m : ℕ, 1 ≤ m → qInt q m ≠ 0) (ω : K) :
    ∀ (m : ℕ) {p : K[X]}, (hahnDeriv q ω)^[m] p = 0 → p = 0 ∨ p.natDegree < m
  | 0, p, h => Or.inl h
  | m + 1, p, h => by
      rw [Function.iterate_succ_apply] at h
      rcases hahnDeriv_iterate_eq_zero_imp_deg_lt hq ω m h with hD | hlt
      · by_cases hdeg : 1 ≤ p.natDegree
        · exact absurd hD (hahnDeriv_ne_zero hdeg (hq _ hdeg))
        · right; omega
      · right
        by_cases hdeg : 1 ≤ p.natDegree
        · have hd := (natDegree_hahnDeriv (q := q) (ω := ω) hdeg (hq _ hdeg)).1
          omega
        · omega

theorem map_hahnShift {L : Type*} [Field L] (φ : K →+* L) (q ω : K) (p : K[X]) :
    (hahnShift q ω p).map φ = hahnShift (φ q) (φ ω) (p.map φ) := by
  rw [hahnShift, hahnShift, map_comp]
  simp [Polynomial.map_add, Polynomial.map_mul]

theorem map_hahnDeriv {L : Type*} [Field L] (φ : K →+* L) (q ω : K) (p : K[X]) :
    (hahnDeriv q ω p).map φ = hahnDeriv (φ q) (φ ω) (p.map φ) := by
  induction p using Polynomial.induction_on' with
  | add f g hf hg => simp [map_add, Polynomial.map_add, hf, hg]
  | monomial n a =>
      rw [← C_mul_X_pow_eq_monomial, hahnDeriv_C_mul, Polynomial.map_mul, map_C, Polynomial.map_mul,
        map_C, Polynomial.map_pow, map_X, hahnDeriv_C_mul]
      congr 1
      rw [hahnDeriv_X_pow, hahnDeriv_X_pow, Polynomial.map_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      simp [Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_add]

end HahnOperator

end Papers.arxiv_2202_02637
