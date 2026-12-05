module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Henri Cohen, "Elementary Continued
   Fractions for Linear Combinations of Zeta and L Values", arXiv:2212.01095,
   https://arxiv.org/abs/2212.01095v1. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2212_01095.Basic

import Mathlib.Algebra.Polynomial.FieldDivision
import Mathlib.Algebra.Polynomial.PartialFractions
import Mathlib.Analysis.Complex.Norm
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Analysis.PSeries
import Mathlib.Basic.Complex.BigOperators
import Mathlib.NumberTheory.LSeries.RiemannZeta
import Mathlib.Tactic.ComputeDegree

/-!
# Polynomial Multipliers, Bogdanov Symmetry, and Partial Fractions (Section 2)

Algebraic and complex-analytic theory of polynomial multipliers for Henri Cohen, *Elementary
Continued Fractions for Linear Combinations of Zeta and $L$ Values* (`arXiv:2212.01095v1`),
Section 2 (Propositions 2.1 & 2.2 algebraic core, Remarks 1 & 2), formalized in Lean with standard
axioms.

## Main declarations

- `IsPolyMultiplier`, `multiplierQuot`: the polynomial-multiplier divisibility condition
  $P \neq 0$ and $P \mid X^k P(X + 1) + \varepsilon (X - 1)^k P(X - 1)$ over $\mathbb{Q}[X]$ and
  the associated quotient polynomial $R(X)$.
- `IsPolyMultiplier.eval_one_ne_zero`, `IsPolyMultiplier.eval_zero_ne_zero`,
  `IsPolyMultiplier.eval_int_ne_zero`, `IsPolyMultiplier.isCoprime_comp_X_add_one`:
  nonvanishing of $P$ on all integers $\mathbb{Z}$ and unconditional coprimality of $P(X)$ and
  $P(X + 1)$ (Remark 1).
- `IsPolyMultiplier.re_eq_one_half_of_mem_roots`, `IsPolyMultiplier.comp_one_sub_X`,
  `IsPolyMultiplier.comp_X_add_one_eq`, `IsPolyMultiplier.eval_zero_sq_eq_eval_one_sq`:
  every complex root of $P$ lies on the critical line $\mathrm{Re}(z) = 1 / 2$ and Bogdanov's
  symmetry $P(1 - X) = (-1)^{\deg P} P(X)$ (Remark 2), yielding $P(0)^2 = P(1)^2$.
- `IsPolyMultiplier.partialFraction_decomp`, `IsPolyMultiplier.partialFraction_eval_pos`,
  `IsPolyMultiplier.partialFraction_eval_alt`, `tendsto_poly_div_poly_zero`:
  exact algebraic partial-fraction decomposition with $V(X) = -\varepsilon U(X - 1)$ and pointwise
  telescoping identities.
- `natDegree_multiplierQuot_le`, `natDegree_multiplierQuot_neg_one_le`: degree bounds
  $\deg R \le k$ in general and $\deg R \le k - 1$ when $\varepsilon = -1$.

## Source correspondence

- `main.tex` lines 216–248 (Section 2, Proposition 2.1 algebraic structure): `IsPolyMultiplier`,
  `multiplierQuot`, `IsPolyMultiplier.eval_one_ne_zero`, `IsPolyMultiplier.eval_zero_ne_zero`,
  `IsPolyMultiplier.partialFraction_decomp`, `IsPolyMultiplier.partialFraction_eval_pos`,
  `natDegree_multiplierQuot_le`.
- `main.tex` lines 256–260 (Section 2, Remarks 1 & 2):
  `IsPolyMultiplier.isCoprime_comp_X_add_one`, `IsPolyMultiplier.re_eq_one_half_of_mem_roots`,
  `IsPolyMultiplier.eval_int_ne_zero`, `IsPolyMultiplier.comp_one_sub_X`,
  `IsPolyMultiplier.comp_X_add_one_eq`, `IsPolyMultiplier.eval_zero_sq_eq_eval_one_sq`.
- `main.tex` lines 267–277 (Section 2, Proposition 2.2 sharp degree bound):
  `IsPolyMultiplier.partialFraction_eval_alt`, `natDegree_multiplierQuot_neg_one_le`.

## Formalization Notes

None.
-/

public section

open Filter Finset Polynomial
open scoped Topology

namespace Papers.arxiv_2212_01095

/-! ### 1. Polynomial-Multiplier Predicate and Quotient API -/

/-- The polynomial-multiplier divisibility condition for $k \in \mathbb{N}$,
$\varepsilon \in \mathbb{Q}$, and $P \in \mathbb{Q}[X]$:
$P \neq 0$ and $P \mid X^k P(X + 1) + \varepsilon (X - 1)^k P(X - 1)$. -/
def IsPolyMultiplier (k : ℕ) (ε : ℚ) (P : Polynomial ℚ) : Prop :=
  P ≠ 0 ∧ P ∣ X ^ k * P.comp (X + 1) + C ε * (X - 1) ^ k * P.comp (X - 1)

/-- Definitional unfolding of `IsPolyMultiplier`. -/
theorem isPolyMultiplier_def (k : ℕ) (ε : ℚ) (P : Polynomial ℚ) :
    IsPolyMultiplier k ε P =
      (P ≠ 0 ∧ P ∣ X ^ k * P.comp (X + 1) + C ε * (X - 1) ^ k * P.comp (X - 1)) := by rfl

/-- Characterization of `IsPolyMultiplier`. -/
theorem isPolyMultiplier_iff {k : ℕ} {ε : ℚ} {P : Polynomial ℚ} :
    IsPolyMultiplier k ε P ↔
      P ≠ 0 ∧ P ∣ X ^ k * P.comp (X + 1) + C ε * (X - 1) ^ k * P.comp (X - 1) := by rfl

/-- Multiplier quotient polynomial
$R(X) = (X^k P(X + 1) + \varepsilon (X - 1)^k P(X - 1)) / P(X)$. -/
noncomputable def multiplierQuot (k : ℕ) (ε : ℚ) (P : Polynomial ℚ) : Polynomial ℚ :=
  (X ^ k * P.comp (X + 1) + C ε * (X - 1) ^ k * P.comp (X - 1)) / P

/-- Definitional unfolding of `multiplierQuot`. -/
theorem multiplierQuot_def (k : ℕ) (ε : ℚ) (P : Polynomial ℚ) :
    multiplierQuot k ε P =
      (X ^ k * P.comp (X + 1) + C ε * (X - 1) ^ k * P.comp (X - 1)) / P := by rfl

theorem IsPolyMultiplier.ne_zero {k : ℕ} {ε : ℚ} {P : Polynomial ℚ}
    (h : IsPolyMultiplier k ε P) : P ≠ 0 := h.1

theorem IsPolyMultiplier.dvd {k : ℕ} {ε : ℚ} {P : Polynomial ℚ}
    (h : IsPolyMultiplier k ε P) :
    P ∣ X ^ k * P.comp (X + 1) + C ε * (X - 1) ^ k * P.comp (X - 1) := h.2

theorem IsPolyMultiplier.mul_multiplierQuot {k : ℕ} {ε : ℚ} {P : Polynomial ℚ}
    (h : IsPolyMultiplier k ε P) :
    P * multiplierQuot k ε P =
      X ^ k * P.comp (X + 1) + C ε * (X - 1) ^ k * P.comp (X - 1) := by
  rw [multiplierQuot_def, EuclideanDomain.mul_div_cancel' h.1 h.2]

theorem IsPolyMultiplier.eval_mul_multiplierQuot {k : ℕ} {ε : ℚ} {P : Polynomial ℚ}
    (h : IsPolyMultiplier k ε P) (x : ℚ) :
    P.eval x * (multiplierQuot k ε P).eval x =
      x ^ k * P.eval (x + 1) + ε * (x - 1) ^ k * P.eval (x - 1) := by
  have hq := congrArg (Polynomial.eval x) h.mul_multiplierQuot
  simpa [Polynomial.eval_comp] using hq

theorem IsPolyMultiplier.eval_complex_mul_multiplierQuot {k : ℕ} {ε : ℚ} {P : Polynomial ℚ}
    (h : IsPolyMultiplier k ε P) (z : ℂ) :
    (P.map (algebraMap ℚ ℂ)).eval z * ((multiplierQuot k ε P).map (algebraMap ℚ ℂ)).eval z =
      z ^ k * (P.map (algebraMap ℚ ℂ)).eval (z + 1) +
        (ε : ℂ) * (z - 1) ^ k * (P.map (algebraMap ℚ ℂ)).eval (z - 1) := by
  have hm := congrArg (Polynomial.map (algebraMap ℚ ℂ)) h.mul_multiplierQuot
  have he := congrArg (Polynomial.eval z) hm
  simpa [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_sub,
    Polynomial.map_X, Polynomial.map_C, Polynomial.map_one, Polynomial.map_comp,
    Polynomial.eval_comp] using he

/-! ### 2. Integer Nonvanishing and Unconditional Coprimality (Remark 1) -/

private lemma infinite_eval_nat_eq_zero_absurd {P : Polynomial ℚ} (hP : P ≠ 0)
    (hz : ∀ n : ℕ, 1 ≤ n → P.eval (n : ℚ) = 0) : False := by
  let S : Finset ℚ := (Finset.Icc 1 (P.natDegree + 1)).image (fun n : ℕ ↦ (n : ℚ))
  have hsub : S ⊆ P.roots.toFinset := by
    intro x hx
    obtain ⟨n, hn, rfl⟩ := Finset.mem_image.mp hx
    exact Multiset.mem_toFinset.mpr ((Polynomial.mem_roots hP).mpr (hz n (Finset.mem_Icc.mp hn).1))
  have hcard : S.card = P.natDegree + 1 := by
    rw [Finset.card_image_of_injective _ Nat.cast_injective, Nat.card_Icc]; omega
  have hle : S.card ≤ P.natDegree :=
    (Finset.card_le_card hsub).trans
      ((Multiset.toFinset_card_le _).trans (Polynomial.card_roots' P))
  omega

private lemma infinite_eval_neg_nat_eq_zero_absurd {P : Polynomial ℚ} (hP : P ≠ 0)
    (hz : ∀ n : ℕ, P.eval (-(n : ℚ)) = 0) : False := by
  let S : Finset ℚ := (Finset.range (P.natDegree + 1)).image (fun n : ℕ ↦ -(n : ℚ))
  have hsub : S ⊆ P.roots.toFinset := by
    intro x hx
    obtain ⟨n, _, rfl⟩ := Finset.mem_image.mp hx
    exact Multiset.mem_toFinset.mpr ((Polynomial.mem_roots hP).mpr (hz n))
  have hcard : S.card = P.natDegree + 1 := by
    rw [Finset.card_image_of_injective _ (fun a b hab ↦
      Nat.cast_injective (neg_inj.mp hab)), Finset.card_range]
  have hle : S.card ≤ P.natDegree :=
    (Finset.card_le_card hsub).trans
      ((Multiset.toFinset_card_le _).trans (Polynomial.card_roots' P))
  omega

/-- If `P ≠ 0` satisfies `IsPolyMultiplier k ε P` with $k \ge 1$, then $P(1) \neq 0$. -/
theorem IsPolyMultiplier.eval_one_ne_zero {k : ℕ} (hk : 1 ≤ k) {ε : ℚ} {P : Polynomial ℚ}
    (h : IsPolyMultiplier k ε P) : P.eval 1 ≠ 0 := by
  intro h1
  have hf : ∀ n : ℕ, 1 ≤ n → P.eval (n : ℚ) = 0 := by
    intro n hn
    induction n using Nat.strong_induction_on with
    | ind n ih =>
      rcases n with _ | _ | m
      · omega
      · simpa using h1
      · have hm1 := ih (m + 1) (by omega) (by omega)
        have hrec := h.eval_mul_multiplierQuot ((m + 1 : ℕ) : ℚ)
        rw [hm1, zero_mul] at hrec
        have hm0 : ((m + 1 : ℕ) : ℚ) ≠ 0 := by positivity
        have hpow : ((m + 1 : ℕ) : ℚ) ^ k ≠ 0 := pow_ne_zero k hm0
        rcases m with _ | m'
        · have hsub : ((1 : ℕ) : ℚ) - 1 = 0 := by norm_num
          rw [hsub, zero_pow (by omega : k ≠ 0), mul_zero, zero_mul, add_zero] at hrec
          have h2 : P.eval ((1 : ℚ) + 1) = 0 :=
            eq_zero_of_ne_zero_of_mul_left_eq_zero hpow hrec.symm
          simpa [show ((1 : ℚ) + 1) = ((2 : ℕ) : ℚ) by norm_num] using h2
        · have hm' := ih (m' + 1) (by omega) (by omega)
          have hsub : ((m' + 2 : ℕ) : ℚ) - 1 = ((m' + 1 : ℕ) : ℚ) := by push_cast; ring
          rw [hsub, hm', mul_zero, add_zero] at hrec
          have heval := eq_zero_of_ne_zero_of_mul_left_eq_zero hpow hrec.symm
          simpa [show ((m' + 2 : ℕ) : ℚ) + 1 = ((m' + 3 : ℕ) : ℚ) by push_cast; ring] using heval
  exact infinite_eval_nat_eq_zero_absurd h.ne_zero hf

/-- If `P ≠ 0` satisfies `IsPolyMultiplier k ε P` with $k \ge 1$ and $\varepsilon \neq 0$, then
$P(0) \neq 0$. -/
theorem IsPolyMultiplier.eval_zero_ne_zero {k : ℕ} (hk : 1 ≤ k) {ε : ℚ} (hε : ε ≠ 0)
    {P : Polynomial ℚ} (h : IsPolyMultiplier k ε P) : P.eval 0 ≠ 0 := by
  intro h0
  have hb : ∀ n : ℕ, P.eval (-(n : ℚ)) = 0 := by
    intro n
    induction n using Nat.strong_induction_on with
    | ind n ih =>
      rcases n with _ | m
      · simpa using h0
      · have hm := ih m (by omega)
        have hrec := h.eval_mul_multiplierQuot (-(m : ℚ))
        rw [hm, zero_mul] at hrec
        have hpow : (-(m : ℚ) - 1) ^ k ≠ 0 := pow_ne_zero k (by
          have : (0 : ℚ) ≤ m := Nat.cast_nonneg m
          linarith)
        have hmul : ε * (-(m : ℚ) - 1) ^ k ≠ 0 := mul_ne_zero hε hpow
        rcases m with _ | m'
        · simp only [Nat.cast_zero, neg_zero, zero_pow (by omega : k ≠ 0), zero_mul, zero_add]
            at hrec
          have heval := eq_zero_of_ne_zero_of_mul_left_eq_zero hmul hrec.symm
          simpa using heval
        · have hm' := ih m' (by omega)
          have hadd : -((m' + 1 : ℕ) : ℚ) + 1 = -(m' : ℚ) := by push_cast; ring
          rw [hadd, hm', mul_zero, zero_add] at hrec
          have heval := eq_zero_of_ne_zero_of_mul_left_eq_zero hmul hrec.symm
          have hsub : -((m' + 1 : ℕ) : ℚ) - 1 = -((m' + 2 : ℕ) : ℚ) := by push_cast; ring
          rw [hsub] at heval
          rwa [show -((m' + 1 + 1 : ℕ) : ℚ) = -((m' + 2 : ℕ) : ℚ) by push_cast; ring]
  exact infinite_eval_neg_nat_eq_zero_absurd h.ne_zero hb

private lemma exists_min_root_shift_right_pos {P : Polynomial ℂ} (hP : P ≠ 0) {β : ℂ}
    (hβ : P.eval β = 0) :
    ∃ m : ℕ, 1 ≤ m ∧ (∀ j : ℕ, j < m → P.eval (β + (j : ℂ)) = 0) ∧
      P.eval (β + (m : ℂ)) ≠ 0 := by
  classical
  have hex : ∃ m : ℕ, 1 ≤ m ∧ P.eval (β + (m : ℂ)) ≠ 0 := by
    by_contra! hall
    let S : Finset ℂ := (Finset.Icc 1 (P.natDegree + 1)).image (fun m : ℕ ↦ β + m)
    have hsub : S ⊆ P.roots.toFinset := by
      intro z hz
      obtain ⟨m, hm, rfl⟩ := Finset.mem_image.mp hz
      exact Multiset.mem_toFinset.mpr
        ((Polynomial.mem_roots hP).mpr (hall m (Finset.mem_Icc.mp hm).1))
    have hcard : S.card = P.natDegree + 1 := by
      rw [Finset.card_image_of_injective _ (fun a b hab ↦
        Nat.cast_injective (add_left_cancel hab)), Nat.card_Icc]; omega
    have hle : S.card ≤ P.natDegree :=
      (Finset.card_le_card hsub).trans
        ((Multiset.toFinset_card_le _).trans (Polynomial.card_roots' P))
    omega
  let m := Nat.find hex
  obtain ⟨hm1, hm_ne⟩ := Nat.find_spec hex
  have hprev : ∀ j : ℕ, j < m → P.eval (β + (j : ℂ)) = 0 := by
    intro j hj
    rcases j with _ | j
    · simpa using hβ
    · by_contra hne
      exact Nat.find_min hex hj ⟨by omega, hne⟩
  exact ⟨m, hm1, hprev, hm_ne⟩

/-- **Remark 1 (Unconditional coprimality)**: For any $k \ge 1$, $\varepsilon \neq 0$, and $P$
satisfying `IsPolyMultiplier k ε P`, the polynomials $P(X)$ and $P(X + 1)$ are automatically
coprime in $\mathbb{Q}[X]$. -/
theorem IsPolyMultiplier.isCoprime_comp_X_add_one {k : ℕ} (hk : 1 ≤ k) {ε : ℚ} (hε : ε ≠ 0)
    {P : Polynomial ℚ} (h : IsPolyMultiplier k ε P) : IsCoprime P (P.comp (X + 1)) := by
  let P_C : Polynomial ℂ := P.map (algebraMap ℚ ℂ)
  have hP_C0 : P_C ≠ 0 := Polynomial.map_ne_zero h.ne_zero
  rw [← Polynomial.isCoprime_map (R := ℚ) (k := ℂ) (algebraMap ℚ ℂ)]
  change IsCoprime P_C ((P.comp (X + 1)).map (algebraMap ℚ ℂ))
  rw [Polynomial.map_comp, Polynomial.map_add, Polynomial.map_X, Polynomial.map_one]
  by_contra hncop
  rw [← EuclideanDomain.gcd_isUnit_iff] at hncop
  let g : Polynomial ℂ := EuclideanDomain.gcd P_C (P_C.comp (X + 1))
  have hg_deg : g.degree ≠ 0 := fun hd ↦ hncop (Polynomial.isUnit_iff_degree_eq_zero.mpr hd)
  obtain ⟨β, hβ⟩ := IsAlgClosed.exists_root g hg_deg
  have hPβ : P_C.eval β = 0 := Polynomial.root_left_of_root_gcd hβ
  have hPβ1 : P_C.eval (β + 1) = 0 := by
    have hrt := Polynomial.root_right_of_root_gcd hβ
    change (P_C.comp (X + 1)).eval β = 0 at hrt
    rwa [Polynomial.eval_comp, Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_one] at hrt
  obtain ⟨m, hm1, hprev, hm_ne⟩ := exists_min_root_shift_right_pos hP_C0 hPβ1
  let z : ℂ := β + 1 + ((m - 1 : ℕ) : ℂ)
  have hz_root : P_C.eval z = 0 := hprev (m - 1) (by omega)
  have hz_add1_ne : P_C.eval (z + 1) ≠ 0 := by
    have hz1 : z + 1 = β + 1 + (m : ℂ) := by
      dsimp [z]; rw [add_assoc, ← Nat.cast_add_one, Nat.sub_add_cancel hm1]
    rwa [hz1]
  have hz_sub1_root : P_C.eval (z - 1) = 0 := by
    rcases m with _ | _ | m'
    · omega
    · simpa [z] using hPβ
    · have hp := hprev m' (by omega)
      have hzm : z - 1 = β + 1 + (m' : ℂ) := by
        dsimp [z]; push_cast; ring
      rwa [hzm]
  have hrec := h.eval_complex_mul_multiplierQuot z
  rw [hz_root, zero_mul, hz_sub1_root, mul_zero, add_zero] at hrec
  have hz_pow0 : z ^ k = 0 := by
    by_contra hpow
    exact hz_add1_ne (eq_zero_of_ne_zero_of_mul_left_eq_zero hpow hrec.symm)
  have hz0 : z = 0 := eq_zero_of_pow_eq_zero hz_pow0
  rw [hz0] at hz_root
  have hP0 : P.eval 0 = 0 := (algebraMap ℚ ℂ).injective (by
    rw [← Polynomial.eval_map_apply, map_zero]; exact hz_root)
  exact h.eval_zero_ne_zero hk hε hP0

/-! ### 3. Critical-Line Root Theorem and Bogdanov Symmetry (Remark 2) -/

private lemma complex_norm_sq_sub_one (z : ℂ) : ‖z‖ ^ 2 - ‖z - 1‖ ^ 2 = 2 * z.re - 1 := by
  rw [Complex.sq_norm, Complex.sq_norm, Complex.normSq_apply, Complex.normSq_apply]
  simp only [Complex.sub_re, Complex.one_re, Complex.sub_im, Complex.one_im, sub_zero]
  ring

private lemma complex_norm_sq_add_one_sub_sub_one (z : ℂ) :
    ‖z + 1‖ ^ 2 - ‖z - 1‖ ^ 2 = 4 * z.re := by
  rw [Complex.sq_norm, Complex.sq_norm, Complex.normSq_apply, Complex.normSq_apply]
  simp only [Complex.add_re, Complex.sub_re, Complex.one_re, Complex.add_im, Complex.sub_im,
    Complex.one_im, add_zero, sub_zero]
  ring

private lemma prod_norm_eval_complex_roots (P : Polynomial ℂ) (z : ℂ) :
    ‖P.eval z‖ = ‖P.leadingCoeff‖ * (P.roots.map fun w ↦ ‖z - w‖).prod := by
  have hs : P.Splits := IsAlgClosed.splits P
  conv_lhs => rw [hs.eval_eq_prod_roots z]
  rw [norm_mul, Multiset.norm_prod_map]

private lemma norm_eval_add_one_eq_norm_eval_sub_one {k : ℕ} {ε : ℚ} (hε : ε = 1 ∨ ε = -1)
    {P : Polynomial ℚ} (h : IsPolyMultiplier k ε P) {z : ℂ}
    (hz : (P.map (algebraMap ℚ ℂ)).eval z = 0) :
    ‖z‖ ^ k * ‖(P.map (algebraMap ℚ ℂ)).eval (z + 1)‖ =
      ‖z - 1‖ ^ k * ‖(P.map (algebraMap ℚ ℂ)).eval (z - 1)‖ := by
  have hrec := h.eval_complex_mul_multiplierQuot z
  rw [hz, zero_mul] at hrec
  have heq : z ^ k * (P.map (algebraMap ℚ ℂ)).eval (z + 1) =
      -((ε : ℂ) * (z - 1) ^ k * (P.map (algebraMap ℚ ℂ)).eval (z - 1)) := by
    linear_combination -hrec
  have hnorm := congrArg norm heq
  have hε_norm : ‖(ε : ℂ)‖ = 1 := by
    rcases hε with rfl | rfl <;> simp
  rw [norm_mul, norm_pow, norm_neg, norm_mul, norm_mul, norm_pow, hε_norm, one_mul] at hnorm
  exact hnorm

private lemma multiset_prod_swap_norm_add_one (S : Multiset ℂ) :
    (S.map fun z ↦ (S.map fun w ↦ ‖z + 1 - w‖).prod).prod =
      (S.map fun z ↦ (S.map fun w ↦ ‖z - 1 - w‖).prod).prod := by
  have hswap : ∀ z w : ℂ, ‖z + 1 - w‖ = ‖w - 1 - z‖ := fun z w ↦ by
    rw [show z + 1 - w = -(w - 1 - z) by ring, norm_neg]
  calc
    (S.map fun z ↦ (S.map fun w ↦ ‖z + 1 - w‖).prod).prod
        = (S.map fun z ↦ (S.map fun w ↦ ‖w - 1 - z‖).prod).prod := by
          congr 1; refine Multiset.map_congr rfl fun z _ ↦ ?_
          congr 1; exact Multiset.map_congr rfl fun w _ ↦ hswap z w
    _ = (S.map fun w ↦ (S.map fun z ↦ ‖w - 1 - z‖).prod).prod :=
          Multiset.prod_map_prod_map S S

private lemma multiset_prod_strict_lt_of_lt {α : Type*} (S : Multiset α) (f g : α → ℝ)
    (hS : S ≠ 0) (hf_pos : ∀ x ∈ S, 0 < f x) (hg_nonneg : ∀ x ∈ S, 0 ≤ g x)
    (hlt : ∀ x ∈ S, g x < f x) :
    (S.map g).prod < (S.map f).prod := by
  induction S using Multiset.induction with
  | empty => contradiction
  | @cons a s ih =>
    by_cases hs : s = 0
    · simp [hs, hlt a (by simp)]
    · have ha_lt : g a < f a := hlt a (by simp)
      have ha_pos : 0 < f a := hf_pos a (by simp)
      have hs_lt : (s.map g).prod < (s.map f).prod :=
        ih hs (fun x hx ↦ hf_pos x (Multiset.mem_cons_of_mem hx))
          (fun x hx ↦ hg_nonneg x (Multiset.mem_cons_of_mem hx))
          (fun x hx ↦ hlt x (Multiset.mem_cons_of_mem hx))
      have hs_g_nonneg : 0 ≤ (s.map g).prod :=
        Multiset.prod_nonneg fun r hr ↦ by
          obtain ⟨x, hx, rfl⟩ := Multiset.mem_map.mp hr
          exact hg_nonneg x (Multiset.mem_cons_of_mem hx)
      have ha_g_nonneg : 0 ≤ g a := hg_nonneg a (by simp)
      have hs_pos : 0 < (s.map f).prod := Multiset.prod_pos fun r hr ↦ by
        obtain ⟨x, hx, rfl⟩ := Multiset.mem_map.mp hr
        exact hf_pos x (Multiset.mem_cons_of_mem hx)
      simp only [Multiset.map_cons, Multiset.prod_cons]
      exact mul_lt_mul'' ha_lt hs_lt ha_g_nonneg hs_g_nonneg

private lemma multiset_prod_le_of_le {α : Type*} (S : Multiset α) (f g : α → ℝ)
    (hf : ∀ x ∈ S, 0 ≤ f x) (hle : ∀ x ∈ S, f x ≤ g x) :
    (S.map f).prod ≤ (S.map g).prod :=
  Multiset.prod_map_le_prod_map₀ f g hf hle

private lemma multiset_prod_const_real (S : Multiset ℂ) (c : ℝ) :
    (S.map fun _ ↦ c).prod = c ^ S.card := by
  rw [Multiset.map_const', Multiset.prod_replicate]

private lemma prod_eval_split_roots (P_C : Polynomial ℂ) (S₁ S₂ : Multiset ℂ)
    (hsplit : P_C.roots = S₁ + S₂) (S : Multiset ℂ) (shift : ℂ) :
    (S.map fun w ↦ ‖P_C.eval (w + shift)‖).prod =
      ‖P_C.leadingCoeff‖ ^ S.card *
        ((S.map fun w ↦ (S₁.map fun u ↦ ‖w + shift - u‖).prod).prod *
          (S.map fun w ↦ (S₂.map fun u ↦ ‖w + shift - u‖).prod).prod) := by
  have hsub : ∀ w : ℂ, ‖P_C.eval (w + shift)‖ = ‖P_C.leadingCoeff‖ *
      ((S₁.map fun u ↦ ‖w + shift - u‖).prod * (S₂.map fun u ↦ ‖w + shift - u‖).prod) := by
    intro w
    rw [prod_norm_eval_complex_roots P_C (w + shift)]
    congr 1
    conv_lhs => rw [hsplit, Multiset.map_add, Multiset.prod_add]
  simp_rw [hsub, Multiset.prod_map_mul, multiset_prod_const_real]

/-- **Critical-Line Root Theorem**: For any $k \ge 1$, $\varepsilon \in \{1, -1\}$, and $P \neq 0$
satisfying `IsPolyMultiplier k ε P`, every complex root $z$ of $P$ lies on the critical line
$\mathrm{Re}(z) = 1 / 2$. -/
theorem IsPolyMultiplier.re_eq_one_half_of_mem_roots {k : ℕ} (hk : 1 ≤ k) {ε : ℚ}
    (hε : ε = 1 ∨ ε = -1) {P : Polynomial ℚ} (h : IsPolyMultiplier k ε P) {z : ℂ}
    (hz : z ∈ (P.map (algebraMap ℚ ℂ)).roots) : z.re = 1 / 2 := by
  have hε0 : ε ≠ 0 := by rcases hε with rfl | rfl <;> norm_num
  have hcop : IsCoprime P (P.comp (X + 1)) := h.isCoprime_comp_X_add_one hk hε0
  let P_C : Polynomial ℂ := P.map (algebraMap ℚ ℂ)
  have hP_C0 : P_C ≠ 0 := Polynomial.map_ne_zero h.ne_zero
  let R_m : Multiset ℂ := P_C.roots
  have hc_pos : 0 < ‖P_C.leadingCoeff‖ :=
    norm_pos_iff.mpr (Polynomial.leadingCoeff_ne_zero.mpr hP_C0)
  have hcop_eval : ∀ w : ℂ, P_C.eval w = 0 → P_C.eval (w + 1) ≠ 0 := by
    intro w hw h1
    have hcop_C : IsCoprime P_C (P_C.comp (X + 1)) := by
      have hm := (Polynomial.isCoprime_map (R := ℚ) (k := ℂ) (algebraMap ℚ ℂ)).mpr hcop
      simpa [P_C, Polynomial.map_comp, Polynomial.map_add, Polynomial.map_X, Polynomial.map_one]
        using hm
    obtain ⟨u, v, huv⟩ := hcop_C
    have he := congrArg (Polynomial.eval w) huv
    simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_comp, Polynomial.eval_X,
      Polynomial.eval_one, hw, h1, mul_zero, add_zero] at he
    exact one_ne_zero he.symm
  have hcop_eval_sub : ∀ w : ℂ, P_C.eval w = 0 → P_C.eval (w - 1) ≠ 0 := fun w hw h1 ↦
    hcop_eval (w - 1) h1 (by simpa using hw)
  -- Case 1: forbid z.re > 1/2
  have hle : z.re ≤ 1 / 2 := by
    by_contra hgt
    push Not at hgt
    let S_p : Multiset ℂ := R_m.filter (fun w ↦ 1 / 2 < w.re)
    let S_0 : Multiset ℂ := R_m.filter (fun w ↦ ¬ 1 / 2 < w.re)
    have hSp_ne0 : S_p ≠ 0 := by
      intro h0
      have hz_mem : z ∈ S_p := Multiset.mem_filter.mpr ⟨hz, hgt⟩
      rw [h0] at hz_mem; exact Multiset.notMem_zero z hz_mem
    have hR_split : P_C.roots = S_p + S_0 :=
      (Multiset.filter_add_not (fun w : ℂ ↦ 1 / 2 < w.re) P_C.roots).symm
    have hLHS : (S_p.map fun w ↦ ‖w‖ ^ k * ‖P_C.eval (w + 1)‖).prod =
        (S_p.map fun w ↦ ‖w‖ ^ k).prod *
          (‖P_C.leadingCoeff‖ ^ S_p.card *
            ((S_p.map fun w ↦ (S_p.map fun u ↦ ‖w + 1 - u‖).prod).prod *
              (S_p.map fun w ↦ (S_0.map fun u ↦ ‖w + 1 - u‖).prod).prod)) := by
      rw [Multiset.prod_map_mul, prod_eval_split_roots P_C S_p S_0 hR_split S_p 1]
    have hRHS : (S_p.map fun w ↦ ‖w - 1‖ ^ k * ‖P_C.eval (w - 1)‖).prod =
        (S_p.map fun w ↦ ‖w - 1‖ ^ k).prod *
          (‖P_C.leadingCoeff‖ ^ S_p.card *
            ((S_p.map fun w ↦ (S_p.map fun u ↦ ‖w - 1 - u‖).prod).prod *
              (S_p.map fun w ↦ (S_0.map fun u ↦ ‖w - 1 - u‖).prod).prod)) := by
      rw [Multiset.prod_map_mul]
      congr 1
      have hs := prod_eval_split_roots P_C S_p S_0 hR_split S_p (-1)
      simpa [sub_eq_add_neg] using hs
    have hpow_lt : (S_p.map fun w ↦ ‖w - 1‖ ^ k).prod < (S_p.map fun w ↦ ‖w‖ ^ k).prod := by
      refine multiset_prod_strict_lt_of_lt S_p (fun w ↦ ‖w‖ ^ k) (fun w ↦ ‖w - 1‖ ^ k) hSp_ne0
        (fun w hw ↦ by
          have hwre : 1 / 2 < w.re := (Multiset.mem_filter.mp hw).2
          have hw0 : w ≠ 0 := fun h0 ↦ by rw [h0, Complex.zero_re] at hwre; linarith
          exact pow_pos (norm_pos_iff.mpr hw0) k)
        (fun _ _ ↦ by positivity) (fun w hw ↦ ?_)
      have hwre : 1 / 2 < w.re := (Multiset.mem_filter.mp hw).2
      have hsq : ‖w - 1‖ ^ 2 < ‖w‖ ^ 2 := by linarith [complex_norm_sq_sub_one w]
      have hlt_norm : ‖w - 1‖ < ‖w‖ := by nlinarith [norm_nonneg w, norm_nonneg (w - 1)]
      exact pow_lt_pow_left₀ hlt_norm (norm_nonneg _) (by omega)
    have hS0_le : (S_p.map fun w ↦ (S_0.map fun u ↦ ‖w - 1 - u‖).prod).prod ≤
        (S_p.map fun w ↦ (S_0.map fun u ↦ ‖w + 1 - u‖).prod).prod := by
      refine multiset_prod_le_of_le S_p _ _ (fun _ _ ↦ Multiset.prod_nonneg fun _ hr ↦ by
        obtain ⟨_, _, rfl⟩ := Multiset.mem_map.mp hr; exact norm_nonneg _) (fun w hw ↦ ?_)
      refine multiset_prod_le_of_le S_0 _ _ (fun _ _ ↦ norm_nonneg _) (fun u hu ↦ ?_)
      have hwre : 1 / 2 < w.re := (Multiset.mem_filter.mp hw).2
      have hure : u.re ≤ 1 / 2 := by simpa using (Multiset.mem_filter.mp hu).2
      have hdiff_re : 0 < (w - u).re := by simp; linarith
      have hsq : ‖(w - u) - 1‖ ^ 2 ≤ ‖(w - u) + 1‖ ^ 2 := by
        linarith [complex_norm_sq_add_one_sub_sub_one (w - u)]
      have h1 : w + 1 - u = (w - u) + 1 := by ring
      have h2 : w - 1 - u = (w - u) - 1 := by ring
      rw [h1, h2]
      nlinarith [norm_nonneg ((w - u) + 1), norm_nonneg ((w - u) - 1)]
    have hL_pos : 0 < (S_p.map fun w ↦ ‖P_C.eval (w + 1)‖).prod := by
      refine Multiset.prod_pos fun r hr ↦ ?_
      obtain ⟨w, hw, rfl⟩ := Multiset.mem_map.mp hr
      have hw_eval : P_C.eval w = 0 :=
        (Polynomial.mem_roots hP_C0).mp (Multiset.mem_filter.mp hw).1
      exact norm_pos_iff.mpr (hcop_eval w hw_eval)
    have hpos_prod : 0 < ‖P_C.leadingCoeff‖ ^ S_p.card *
        ((S_p.map fun w ↦ (S_p.map fun u ↦ ‖w + 1 - u‖).prod).prod *
          (S_p.map fun w ↦ (S_0.map fun u ↦ ‖w + 1 - u‖).prod).prod) := by
      rwa [← prod_eval_split_roots P_C S_p S_0 hR_split S_p 1]
    have hS0_pos : 0 < ‖P_C.leadingCoeff‖ ^ S_p.card *
        (S_p.map fun w ↦ (S_p.map fun u ↦ ‖w - 1 - u‖).prod).prod := by
      have hswap := multiset_prod_swap_norm_add_one S_p
      have hpos1 : 0 < ‖P_C.leadingCoeff‖ ^ S_p.card := pow_pos hc_pos _
      have hpos2 : 0 < (S_p.map fun w ↦ (S_p.map fun u ↦ ‖w + 1 - u‖).prod).prod := by
        refine Multiset.prod_pos fun r hr ↦ ?_
        obtain ⟨w, hw, rfl⟩ := Multiset.mem_map.mp hr
        refine Multiset.prod_pos fun r' hr' ↦ ?_
        obtain ⟨u, hu, rfl⟩ := Multiset.mem_map.mp hr'
        have hw_eval : P_C.eval w = 0 :=
          (Polynomial.mem_roots hP_C0).mp (Multiset.mem_filter.mp hw).1
        have hu_eval : P_C.eval u = 0 :=
          (Polynomial.mem_roots hP_C0).mp (Multiset.mem_filter.mp hu).1
        refine norm_pos_iff.mpr fun h0 ↦ ?_
        have hwu : w + 1 = u := sub_eq_zero.mp h0
        exact hcop_eval w hw_eval (hwu ▸ hu_eval)
      rw [← hswap]
      exact mul_pos hpos1 hpos2
    have hEq : (S_p.map fun w ↦ ‖w‖ ^ k * ‖P_C.eval (w + 1)‖).prod =
        (S_p.map fun w ↦ ‖w - 1‖ ^ k * ‖P_C.eval (w - 1)‖).prod := by
      congr 1
      refine Multiset.map_congr rfl fun w hw ↦ ?_
      have hw_eval : P_C.eval w = 0 :=
        (Polynomial.mem_roots hP_C0).mp (Multiset.mem_filter.mp hw).1
      exact norm_eval_add_one_eq_norm_eval_sub_one hε h hw_eval
    have hStrict : (S_p.map fun w ↦ ‖w - 1‖ ^ k * ‖P_C.eval (w - 1)‖).prod <
        (S_p.map fun w ↦ ‖w‖ ^ k * ‖P_C.eval (w + 1)‖).prod := by
      rw [hLHS, hRHS, multiset_prod_swap_norm_add_one S_p]
      have h1 : (S_p.map fun w ↦ ‖w - 1‖ ^ k).prod *
          (‖P_C.leadingCoeff‖ ^ S_p.card *
            ((S_p.map fun w ↦ (S_p.map fun u ↦ ‖w - 1 - u‖).prod).prod *
              (S_p.map fun w ↦ (S_0.map fun u ↦ ‖w - 1 - u‖).prod).prod)) ≤
          (S_p.map fun w ↦ ‖w - 1‖ ^ k).prod *
            (‖P_C.leadingCoeff‖ ^ S_p.card *
              ((S_p.map fun w ↦ (S_p.map fun u ↦ ‖w - 1 - u‖).prod).prod *
                (S_p.map fun w ↦ (S_0.map fun u ↦ ‖w + 1 - u‖).prod).prod)) := by
        refine mul_le_mul_of_nonneg_left ?_ (Multiset.prod_nonneg fun _ hr ↦ by
          obtain ⟨_, _, rfl⟩ := Multiset.mem_map.mp hr; positivity)
        rw [← mul_assoc, ← mul_assoc]
        exact mul_le_mul_of_nonneg_left hS0_le hS0_pos.le
      have h2 : (S_p.map fun w ↦ ‖w - 1‖ ^ k).prod *
          (‖P_C.leadingCoeff‖ ^ S_p.card *
            ((S_p.map fun w ↦ (S_p.map fun u ↦ ‖w - 1 - u‖).prod).prod *
              (S_p.map fun w ↦ (S_0.map fun u ↦ ‖w + 1 - u‖).prod).prod)) <
          (S_p.map fun w ↦ ‖w‖ ^ k).prod *
            (‖P_C.leadingCoeff‖ ^ S_p.card *
              ((S_p.map fun w ↦ (S_p.map fun u ↦ ‖w - 1 - u‖).prod).prod *
                (S_p.map fun w ↦ (S_0.map fun u ↦ ‖w + 1 - u‖).prod).prod)) := by
        refine mul_lt_mul_of_pos_right hpow_lt ?_
        rwa [← multiset_prod_swap_norm_add_one S_p]
      exact h1.trans_lt h2
    linarith
  -- Case 2: forbid z.re < 1/2 symmetrically
  have hge : 1 / 2 ≤ z.re := by
    by_contra hlt
    push Not at hlt
    let S_m : Multiset ℂ := R_m.filter (fun w ↦ w.re < 1 / 2)
    let S_0 : Multiset ℂ := R_m.filter (fun w ↦ ¬ w.re < 1 / 2)
    have hSm_ne0 : S_m ≠ 0 := by
      intro h0
      have hz_mem : z ∈ S_m := Multiset.mem_filter.mpr ⟨hz, hlt⟩
      rw [h0] at hz_mem; exact Multiset.notMem_zero z hz_mem
    have hR_split : P_C.roots = S_m + S_0 :=
      (Multiset.filter_add_not (fun w : ℂ ↦ w.re < 1 / 2) P_C.roots).symm
    have hLHS : (S_m.map fun w ↦ ‖w‖ ^ k * ‖P_C.eval (w + 1)‖).prod =
        (S_m.map fun w ↦ ‖w‖ ^ k).prod *
          (‖P_C.leadingCoeff‖ ^ S_m.card *
            ((S_m.map fun w ↦ (S_m.map fun u ↦ ‖w + 1 - u‖).prod).prod *
              (S_m.map fun w ↦ (S_0.map fun u ↦ ‖w + 1 - u‖).prod).prod)) := by
      rw [Multiset.prod_map_mul, prod_eval_split_roots P_C S_m S_0 hR_split S_m 1]
    have hRHS : (S_m.map fun w ↦ ‖w - 1‖ ^ k * ‖P_C.eval (w - 1)‖).prod =
        (S_m.map fun w ↦ ‖w - 1‖ ^ k).prod *
          (‖P_C.leadingCoeff‖ ^ S_m.card *
            ((S_m.map fun w ↦ (S_m.map fun u ↦ ‖w - 1 - u‖).prod).prod *
              (S_m.map fun w ↦ (S_0.map fun u ↦ ‖w - 1 - u‖).prod).prod)) := by
      rw [Multiset.prod_map_mul]
      congr 1
      have hs := prod_eval_split_roots P_C S_m S_0 hR_split S_m (-1)
      simpa [sub_eq_add_neg] using hs
    have hpow_lt : (S_m.map fun w ↦ ‖w‖ ^ k).prod < (S_m.map fun w ↦ ‖w - 1‖ ^ k).prod := by
      refine multiset_prod_strict_lt_of_lt S_m (fun w ↦ ‖w - 1‖ ^ k) (fun w ↦ ‖w‖ ^ k) hSm_ne0
        (fun w hw ↦ by
          have hwre : w.re < 1 / 2 := (Multiset.mem_filter.mp hw).2
          have hw1 : w - 1 ≠ 0 := fun h0 ↦ by
            have := congrArg Complex.re h0
            simp only [Complex.sub_re, Complex.one_re, Complex.zero_re] at this
            linarith
          exact pow_pos (norm_pos_iff.mpr hw1) k)
        (fun _ _ ↦ by positivity) (fun w hw ↦ ?_)
      have hwre : w.re < 1 / 2 := (Multiset.mem_filter.mp hw).2
      have hsq : ‖w‖ ^ 2 < ‖w - 1‖ ^ 2 := by linarith [complex_norm_sq_sub_one w]
      have hlt_norm : ‖w‖ < ‖w - 1‖ := by nlinarith [norm_nonneg w, norm_nonneg (w - 1)]
      exact pow_lt_pow_left₀ hlt_norm (norm_nonneg _) (by omega)
    have hS0_le : (S_m.map fun w ↦ (S_0.map fun u ↦ ‖w + 1 - u‖).prod).prod ≤
        (S_m.map fun w ↦ (S_0.map fun u ↦ ‖w - 1 - u‖).prod).prod := by
      refine multiset_prod_le_of_le S_m _ _ (fun _ _ ↦ Multiset.prod_nonneg fun _ hr ↦ by
        obtain ⟨_, _, rfl⟩ := Multiset.mem_map.mp hr; exact norm_nonneg _) (fun w hw ↦ ?_)
      refine multiset_prod_le_of_le S_0 _ _ (fun _ _ ↦ norm_nonneg _) (fun u hu ↦ ?_)
      have hwre : w.re < 1 / 2 := (Multiset.mem_filter.mp hw).2
      have hure : 1 / 2 ≤ u.re := by simpa using (Multiset.mem_filter.mp hu).2
      have hdiff_re : (w - u).re < 0 := by simp; linarith
      have hsq : ‖(w - u) + 1‖ ^ 2 ≤ ‖(w - u) - 1‖ ^ 2 := by
        linarith [complex_norm_sq_add_one_sub_sub_one (w - u)]
      have h1 : w + 1 - u = (w - u) + 1 := by ring
      have h2 : w - 1 - u = (w - u) - 1 := by ring
      rw [h1, h2]
      nlinarith [norm_nonneg ((w - u) + 1), norm_nonneg ((w - u) - 1)]
    have hR_pos : 0 < (S_m.map fun w ↦ ‖P_C.eval (w - 1)‖).prod := by
      refine Multiset.prod_pos fun r hr ↦ ?_
      obtain ⟨w, hw, rfl⟩ := Multiset.mem_map.mp hr
      have hw_eval : P_C.eval w = 0 :=
        (Polynomial.mem_roots hP_C0).mp (Multiset.mem_filter.mp hw).1
      exact norm_pos_iff.mpr (hcop_eval_sub w hw_eval)
    have hpos_prod : 0 < ‖P_C.leadingCoeff‖ ^ S_m.card *
        ((S_m.map fun w ↦ (S_m.map fun u ↦ ‖w - 1 - u‖).prod).prod *
          (S_m.map fun w ↦ (S_0.map fun u ↦ ‖w - 1 - u‖).prod).prod) := by
      have hs := prod_eval_split_roots P_C S_m S_0 hR_split S_m (-1)
      simpa [sub_eq_add_neg] using hs.symm.trans_gt hR_pos
    have hS0_pos : 0 < ‖P_C.leadingCoeff‖ ^ S_m.card *
        (S_m.map fun w ↦ (S_m.map fun u ↦ ‖w - 1 - u‖).prod).prod := by
      have hpos1 : 0 < ‖P_C.leadingCoeff‖ ^ S_m.card := pow_pos hc_pos _
      have hpos2 : 0 < (S_m.map fun w ↦ (S_m.map fun u ↦ ‖w - 1 - u‖).prod).prod := by
        refine Multiset.prod_pos fun r hr ↦ ?_
        obtain ⟨w, hw, rfl⟩ := Multiset.mem_map.mp hr
        refine Multiset.prod_pos fun r' hr' ↦ ?_
        obtain ⟨u, hu, rfl⟩ := Multiset.mem_map.mp hr'
        have hw_eval : P_C.eval w = 0 :=
          (Polynomial.mem_roots hP_C0).mp (Multiset.mem_filter.mp hw).1
        have hu_eval : P_C.eval u = 0 :=
          (Polynomial.mem_roots hP_C0).mp (Multiset.mem_filter.mp hu).1
        refine norm_pos_iff.mpr fun h0 ↦ ?_
        have hwu : w - 1 = u := sub_eq_zero.mp h0
        exact hcop_eval_sub w hw_eval (hwu ▸ hu_eval)
      exact mul_pos hpos1 hpos2
    have hEq : (S_m.map fun w ↦ ‖w‖ ^ k * ‖P_C.eval (w + 1)‖).prod =
        (S_m.map fun w ↦ ‖w - 1‖ ^ k * ‖P_C.eval (w - 1)‖).prod := by
      congr 1
      refine Multiset.map_congr rfl fun w hw ↦ ?_
      have hw_eval : P_C.eval w = 0 :=
        (Polynomial.mem_roots hP_C0).mp (Multiset.mem_filter.mp hw).1
      exact norm_eval_add_one_eq_norm_eval_sub_one hε h hw_eval
    have hStrict : (S_m.map fun w ↦ ‖w‖ ^ k * ‖P_C.eval (w + 1)‖).prod <
        (S_m.map fun w ↦ ‖w - 1‖ ^ k * ‖P_C.eval (w - 1)‖).prod := by
      rw [hLHS, hRHS, multiset_prod_swap_norm_add_one S_m]
      have h1 : (S_m.map fun w ↦ ‖w‖ ^ k).prod *
          (‖P_C.leadingCoeff‖ ^ S_m.card *
            ((S_m.map fun w ↦ (S_m.map fun u ↦ ‖w - 1 - u‖).prod).prod *
              (S_m.map fun w ↦ (S_0.map fun u ↦ ‖w + 1 - u‖).prod).prod)) ≤
          (S_m.map fun w ↦ ‖w‖ ^ k).prod *
            (‖P_C.leadingCoeff‖ ^ S_m.card *
              ((S_m.map fun w ↦ (S_m.map fun u ↦ ‖w - 1 - u‖).prod).prod *
                (S_m.map fun w ↦ (S_0.map fun u ↦ ‖w - 1 - u‖).prod).prod)) := by
        refine mul_le_mul_of_nonneg_left ?_ (Multiset.prod_nonneg fun _ hr ↦ by
          obtain ⟨_, _, rfl⟩ := Multiset.mem_map.mp hr; positivity)
        rw [← mul_assoc, ← mul_assoc]
        exact mul_le_mul_of_nonneg_left hS0_le hS0_pos.le
      have h2 : (S_m.map fun w ↦ ‖w‖ ^ k).prod *
          (‖P_C.leadingCoeff‖ ^ S_m.card *
            ((S_m.map fun w ↦ (S_m.map fun u ↦ ‖w - 1 - u‖).prod).prod *
              (S_m.map fun w ↦ (S_0.map fun u ↦ ‖w - 1 - u‖).prod).prod)) <
          (S_m.map fun w ↦ ‖w - 1‖ ^ k).prod *
            (‖P_C.leadingCoeff‖ ^ S_m.card *
              ((S_m.map fun w ↦ (S_m.map fun u ↦ ‖w - 1 - u‖).prod).prod *
                (S_m.map fun w ↦ (S_0.map fun u ↦ ‖w - 1 - u‖).prod).prod)) :=
        mul_lt_mul_of_pos_right hpow_lt hpos_prod
      exact h1.trans_lt h2
    linarith
  exact le_antisymm hle hge

/-- **Integer nonvanishing**: For any $k \ge 1$, $\varepsilon \in \{1, -1\}$, and $P \neq 0$
satisfying `IsPolyMultiplier k ε P`, $P(m) \neq 0$ for every integer $m \in \mathbb{Z}$. -/
theorem IsPolyMultiplier.eval_int_ne_zero {k : ℕ} (hk : 1 ≤ k) {ε : ℚ} (hε : ε = 1 ∨ ε = -1)
    {P : Polynomial ℚ} (h : IsPolyMultiplier k ε P) (m : ℤ) : P.eval (m : ℚ) ≠ 0 := by
  intro hm
  let P_C : Polynomial ℂ := P.map (algebraMap ℚ ℂ)
  have hP_C0 : P_C ≠ 0 := Polynomial.map_ne_zero h.ne_zero
  have hm_C : P_C.eval (m : ℂ) = 0 := by
    have h1 : P_C.eval ((algebraMap ℚ ℂ) (m : ℚ)) = (algebraMap ℚ ℂ) (P.eval (m : ℚ)) :=
      Polynomial.eval_map_apply (algebraMap ℚ ℂ) (m : ℚ)
    rw [hm, map_zero] at h1
    simpa using h1
  have hmem : (m : ℂ) ∈ P_C.roots := (Polynomial.mem_roots hP_C0).mpr hm_C
  have hre : ((m : ℂ)).re = 1 / 2 := h.re_eq_one_half_of_mem_roots hk hε hmem
  rw [Complex.intCast_re] at hre
  have h2 : (2 : ℝ) * (m : ℝ) = 1 := by linarith
  have h2z : (2 : ℤ) * m = 1 := by exact_mod_cast h2
  omega

/-- **Remark 2 (Bogdanov symmetry)**: For any $k \ge 1$, $\varepsilon \in \{1, -1\}$, and
`IsPolyMultiplier k ε P`, $P$ satisfies $P(1 - X) = (-1)^{\deg P} P(X)$. -/
theorem IsPolyMultiplier.comp_one_sub_X {k : ℕ} (hk : 1 ≤ k) {ε : ℚ} (hε : ε = 1 ∨ ε = -1)
    {P : Polynomial ℚ} (h : IsPolyMultiplier k ε P) :
    P.comp (1 - X) = (-1) ^ P.natDegree * P := by
  let P_C : Polynomial ℂ := P.map (algebraMap ℚ ℂ)
  have hconj : P_C.map (starRingEnd ℂ) = P_C := by
    ext n
    rw [Polynomial.coeff_map, Polynomial.coeff_map]
    exact Complex.conj_ofReal _
  have hroots_conj : P_C.roots.map (starRingEnd ℂ) = P_C.roots := by
    have hsp : P_C.Splits := IsAlgClosed.splits P_C
    have hrm := hsp.roots_map_of_injective (starRingEnd ℂ).injective
    rw [hconj] at hrm
    exact hrm.symm
  have hmap_one_sub : P_C.roots.map (fun w : ℂ ↦ 1 - w) = P_C.roots := by
    calc P_C.roots.map (fun w : ℂ ↦ 1 - w)
        = P_C.roots.map (starRingEnd ℂ) := by
          refine Multiset.map_congr rfl fun w hw ↦ ?_
          have hre : w.re = 1 / 2 := h.re_eq_one_half_of_mem_roots hk hε hw
          apply Complex.ext
          · simp [hre]; norm_num
          · simp
      _ = P_C.roots := hroots_conj
  have hsp : P_C.Splits := IsAlgClosed.splits P_C
  have hdeg_C : P_C.natDegree = P.natDegree :=
    Polynomial.natDegree_map_eq_of_injective (algebraMap ℚ ℂ).injective P
  have hcard_roots : P_C.roots.card = P_C.natDegree := hsp.natDegree_eq_card_roots.symm
  have hcomp_C : P_C.comp (1 - X) = (-1) ^ P.natDegree * P_C := by
    conv_lhs => rw [hsp.eq_prod_roots]
    rw [Polynomial.mul_comp, Polynomial.C_comp, Polynomial.multiset_prod_comp, Multiset.map_map]
    have hswap_fac : (P_C.roots.map ((fun p : Polynomial ℂ ↦ p.comp (1 - X)) ∘
        (fun w : ℂ ↦ X - C w))) =
        (P_C.roots.map fun w : ℂ ↦ (-1 : Polynomial ℂ) * (X - C (1 - w))) := by
      refine Multiset.map_congr rfl fun w _ ↦ ?_
      simp only [Function.comp_apply, Polynomial.sub_comp, Polynomial.X_comp, Polynomial.C_comp]
      rw [show (1 : Polynomial ℂ) - X - C w = (-1 : Polynomial ℂ) * (X - (1 - C w)) by ring,
        ← C_1, ← map_sub]
    rw [hswap_fac, Multiset.prod_map_mul, Multiset.map_const', Multiset.prod_replicate,
      hcard_roots, hdeg_C]
    have hprod_roots : (P_C.roots.map fun w : ℂ ↦ X - C (1 - w)).prod =
        (P_C.roots.map fun w : ℂ ↦ X - C w).prod := by
      have h1 : (P_C.roots.map fun w : ℂ ↦ X - C (1 - w)) =
          ((P_C.roots.map fun w : ℂ ↦ 1 - w).map fun w : ℂ ↦ X - C w) := by
        rw [Multiset.map_map]; rfl
      rw [h1, hmap_one_sub]
    rw [hprod_roots]
    conv_rhs => rw [hsp.eq_prod_roots]
    ring
  refine Polynomial.map_injective (algebraMap ℚ ℂ) (algebraMap ℚ ℂ).injective ?_
  simpa [P_C, Polynomial.map_comp, Polynomial.map_sub, Polynomial.map_one, Polynomial.map_X,
    Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_neg] using hcomp_C

/-- Equivalent Bogdanov symmetry $P(X + 1) = (-1)^{\deg P} P(-X)$. -/
theorem IsPolyMultiplier.comp_X_add_one_eq {k : ℕ} (hk : 1 ≤ k) {ε : ℚ} (hε : ε = 1 ∨ ε = -1)
    {P : Polynomial ℚ} (h : IsPolyMultiplier k ε P) :
    P.comp (X + 1) = (-1) ^ P.natDegree * P.comp (-X) := by
  have hc := congrArg (fun Q : Polynomial ℚ ↦ Q.comp (X + 1)) (h.comp_one_sub_X hk hε)
  rw [Polynomial.comp_assoc] at hc
  have h1 : (1 - X : Polynomial ℚ).comp (X + 1) = -X := by
    simp only [Polynomial.sub_comp, Polynomial.one_comp, Polynomial.X_comp]; ring
  rw [h1, Polynomial.mul_comp, Polynomial.pow_comp, Polynomial.neg_comp,
    Polynomial.one_comp] at hc
  have hsq : ((-1 : Polynomial ℚ) ^ P.natDegree) * ((-1 : Polynomial ℚ) ^ P.natDegree) = 1 := by
    rw [← pow_add, ← two_mul, pow_mul]; norm_num
  calc P.comp (X + 1) = 1 * P.comp (X + 1) := (one_mul _).symm
    _ = ((-1 : Polynomial ℚ) ^ P.natDegree) *
          ((-1 : Polynomial ℚ) ^ P.natDegree * P.comp (X + 1)) := by rw [← mul_assoc, hsq]
    _ = (-1 : Polynomial ℚ) ^ P.natDegree * P.comp (-X) := by rw [← hc]

/-- From Bogdanov symmetry, $P(0)^2 = P(1)^2$. -/
theorem IsPolyMultiplier.eval_zero_sq_eq_eval_one_sq {k : ℕ} (hk : 1 ≤ k) {ε : ℚ}
    (hε : ε = 1 ∨ ε = -1) {P : Polynomial ℚ} (h : IsPolyMultiplier k ε P) :
    (P.eval 0) ^ 2 = (P.eval 1) ^ 2 := by
  have he := congrArg (Polynomial.eval (0 : ℚ)) (h.comp_one_sub_X hk hε)
  simp only [Polynomial.eval_comp, Polynomial.eval_sub, Polynomial.eval_one, Polynomial.eval_X,
    sub_zero, Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_neg] at he
  rw [he]
  have hsq : ((-1 : ℚ) ^ P.natDegree) ^ 2 = 1 := by
    rw [← pow_mul, mul_comm, pow_mul, neg_one_sq, one_pow]
  calc (P.eval 0) ^ 2 = 1 * (P.eval 0) ^ 2 := (one_mul _).symm
    _ = ((-1 : ℚ) ^ P.natDegree) ^ 2 * (P.eval 0) ^ 2 := by rw [hsq]
    _ = ((-1 : ℚ) ^ P.natDegree * P.eval 0) ^ 2 := by ring

/-! ### 4. Partial-Fraction Decomposition and Telescoping Evaluation -/

private lemma isCoprime_X_pow_of_eval_zero_ne_zero {Q : Polynomial ℚ} (k : ℕ)
    (hQ0 : Q.eval 0 ≠ 0) : IsCoprime (X ^ k) Q := by
  have hx : IsCoprime (X : Polynomial ℚ) Q := by
    refine Or.resolve_left (EuclideanDomain.dvd_or_coprime X Q
      (Polynomial.irreducible_of_degree_eq_one Polynomial.degree_X)) ?_
    intro hdvd
    exact hQ0 (Polynomial.eval_eq_zero_of_dvd_of_eval_eq_zero hdvd (by simp))
  exact hx.pow_left

private lemma poly_degree_lt_of_eq_or_natDegree_lt {U P : Polynomial ℚ} (hP : P ≠ 0)
    (hU : U = 0 ∨ U.natDegree < P.natDegree) : U.degree < P.degree := by
  rcases hU with rfl | hlt
  · rw [Polynomial.degree_zero, Polynomial.degree_eq_natDegree hP]
    exact WithBot.bot_lt_coe _
  · exact Polynomial.degree_lt_degree hlt

private lemma eq_or_natDegree_lt_of_degree_lt {U P : Polynomial ℚ} (hU : U.degree < P.degree) :
    U = 0 ∨ U.natDegree < P.natDegree := by
  by_cases hU0 : U = 0
  · exact Or.inl hU0
  · refine Or.inr (Polynomial.natDegree_lt_natDegree hU0 hU)

/-- **Algebraic partial-fraction decomposition**: For $k \ge 1$, $\varepsilon \in \{1, -1\}$, and
$P \in \mathbb{Q}[X]$ satisfying `IsPolyMultiplier k ε P`, there exist
coefficients $c : \mathbb{N} \to \mathbb{Q}$ and $U \in \mathbb{Q}[X]$ with
`U = 0 ∨ U.natDegree < P.natDegree` such that
$1 = P(X) P(X + 1) \sum_{j = 1}^k c_j X^{k - j} + X^k (U(X) P(X) - \varepsilon U(X - 1) P(X + 1))$.
In particular, $V = -\varepsilon U(X - 1)$ holds automatically. -/
theorem IsPolyMultiplier.partialFraction_decomp {k : ℕ} (hk : 1 ≤ k) {ε : ℚ}
    (hε : ε = 1 ∨ ε = -1) {P : Polynomial ℚ} (h : IsPolyMultiplier k ε P) :
    ∃ (c : ℕ → ℚ) (U : Polynomial ℚ),
      (U = 0 ∨ U.natDegree < P.natDegree) ∧
        1 = P * P.comp (X + 1) * (∑ j ∈ Finset.Icc 1 k, C (c j) * X ^ (k - j)) +
          X ^ k * (U * P - C ε * U.comp (X - 1) * P.comp (X + 1)) := by
  have hε0 : ε ≠ 0 := by rcases hε with rfl | rfl <;> norm_num
  have hP0 : P.eval 0 ≠ 0 := h.eval_zero_ne_zero hk hε0
  have hP1 : P.eval 1 ≠ 0 := h.eval_one_ne_zero hk
  have hcop_P : IsCoprime P (P.comp (X + 1)) := h.isCoprime_comp_X_add_one hk hε0
  have hcop_PP1 : IsCoprime (X ^ k) (P * P.comp (X + 1)) := by
    refine IsCoprime.mul_right (isCoprime_X_pow_of_eval_zero_ne_zero k hP0)
      (isCoprime_X_pow_of_eval_zero_ne_zero k ?_)
    simpa [Polynomial.eval_comp] using hP1
  obtain ⟨A, B, hAB⟩ := hcop_PP1
  let Q := P * P.comp (X + 1)
  have hP1_ne0 : P.comp (X + 1) ≠ 0 := by
    intro h0
    have he := congrArg (Polynomial.eval 0) h0
    rw [Polynomial.eval_comp, Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_one,
      zero_add, Polynomial.eval_zero] at he
    exact hP1 he
  have hQ0 : Q ≠ 0 := mul_ne_zero h.ne_zero hP1_ne0
  let N := A % Q
  let M := (B + (A / Q) * X ^ k)
  have hNM : 1 = Q * M + X ^ k * N := by
    have hdiv : A = Q * (A / Q) + N := (EuclideanDomain.div_add_mod A Q).symm
    calc (1 : Polynomial ℚ) = A * X ^ k + B * Q := hAB.symm
      _ = (Q * (A / Q) + N) * X ^ k + B * Q := by rw [← hdiv]
      _ = Q * M + X ^ k * N := by dsimp [M]; ring
  have hM_deg : M.natDegree < k := by
    by_cases hN0 : N = 0
    · by_cases hM0 : M = 0
      · rw [hM0, Polynomial.natDegree_zero]; omega
      · have h1eq : (1 : Polynomial ℚ) = Q * M := by simpa [hN0] using hNM
        have hdeg1 := congrArg Polynomial.natDegree h1eq
        rw [Polynomial.natDegree_one, Polynomial.natDegree_mul hQ0 hM0] at hdeg1
        omega
    · have hN_deg : N.degree < Q.degree := Polynomial.degree_mod_lt A hQ0
      have hQM : Q * M = 1 - X ^ k * N := by linear_combination -hNM
      have hQM_deg : (Q * M).degree < Q.degree + k := by
        rw [hQM]
        refine (Polynomial.degree_sub_le _ _).trans_lt (max_lt ?_ ?_)
        · rw [Polynomial.degree_one]
          have : (k : WithBot ℕ) ≤ Q.degree + k := by
            have hQ0_deg : 0 ≤ Q.degree := Polynomial.zero_le_degree_iff.mpr hQ0
            exact le_add_of_nonneg_left hQ0_deg
          exact lt_of_lt_of_le (WithBot.coe_lt_coe.mpr hk) this
        · rw [Polynomial.degree_mul, Polynomial.degree_X_pow]
          rw [add_comm (k : WithBot ℕ) N.degree]
          exact WithBot.add_lt_add_right (WithBot.natCast_ne_bot k) hN_deg
      by_cases hM0 : M = 0
      · rw [hM0, Polynomial.natDegree_zero]; omega
      · rw [Polynomial.degree_mul, add_comm Q.degree M.degree] at hQM_deg
        have hM_lt : M.degree < (k : WithBot ℕ) := by
          by_contra hle
          push Not at hle
          have h1 : (k : WithBot ℕ) + Q.degree ≤ M.degree + Q.degree :=
            add_le_add_left hle Q.degree
          rw [add_comm Q.degree (k : WithBot ℕ)] at hQM_deg
          exact not_lt_of_ge h1 hQM_deg
        rw [Polynomial.degree_eq_natDegree hM0] at hM_lt
        exact WithBot.coe_lt_coe.mp hM_lt
  let c : ℕ → ℚ := fun j ↦ if 1 ≤ j ∧ j ≤ k then M.coeff (k - j) else 0
  have hM_eq : M = ∑ j ∈ Finset.Icc 1 k, C (c j) * X ^ (k - j) := by
    have h1 : M = ∑ i ∈ Finset.range k, C (M.coeff i) * X ^ i := by
      conv_lhs => rw [Polynomial.as_sum_range' M k hM_deg]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [Polynomial.C_mul_X_pow_eq_monomial]
    rw [h1]
    refine Finset.sum_bij (fun i _ ↦ k - i) (fun i hi ↦ ?_) (fun i₁ hi₁ i₂ hi₂ heq ↦ ?_)
      (fun j hj ↦ ?_) (fun i hi ↦ ?_)
    · rw [Finset.mem_range] at hi; rw [Finset.mem_Icc]; omega
    · rw [Finset.mem_range] at hi₁ hi₂; omega
    · rw [Finset.mem_Icc] at hj
      refine ⟨k - j, Finset.mem_range.mpr (by omega), by omega⟩
    · rw [Finset.mem_range] at hi
      have hmem : 1 ≤ k - i ∧ k - i ≤ k := by omega
      simp [c, hmem, show k - (k - i) = i by omega]
  obtain ⟨u₀, v₀, huv₀⟩ := hcop_P.symm
  let V := (N * u₀) % P
  let U := N * v₀ + ((N * u₀) / P) * P.comp (X + 1)
  have hN_eq : N = U * P + V * P.comp (X + 1) := by
    have hdiv : N * u₀ = P * ((N * u₀) / P) + V := (EuclideanDomain.div_add_mod (N * u₀) P).symm
    calc N = N * 1 := (mul_one N).symm
      _ = N * (u₀ * P.comp (X + 1) + v₀ * P) := by rw [huv₀]
      _ = (N * u₀) * P.comp (X + 1) + (N * v₀) * P := by ring
      _ = (P * ((N * u₀) / P) + V) * P.comp (X + 1) + (N * v₀) * P := by rw [← hdiv]
      _ = U * P + V * P.comp (X + 1) := by dsimp [U]; ring
  have hV_deg : V = 0 ∨ V.natDegree < P.natDegree := by
    by_cases hP_deg0 : P.natDegree = 0
    · obtain ⟨a, ha⟩ := Polynomial.natDegree_eq_zero.mp hP_deg0
      have ha0 : a ≠ 0 := fun h0 ↦ h.ne_zero (by rw [← ha, h0, Polynomial.C_0])
      have hmod0 : V = 0 := by
        dsimp [V]; rw [← ha]
        exact EuclideanDomain.mod_eq_zero.mpr (Polynomial.isUnit_C.mpr ha0.isUnit).dvd
      exact Or.inl hmod0
    · exact Or.inr (Polynomial.natDegree_mod_lt (N * u₀) hP_deg0)
  have hU_deg : U = 0 ∨ U.natDegree < P.natDegree := by
    by_cases hP_deg0 : P.natDegree = 0
    · have hQ_deg0 : Q.natDegree = 0 := by
        dsimp [Q]
        have hP1_deg0 : (P.comp (X + 1)).natDegree = 0 := by
          obtain ⟨a, ha⟩ := Polynomial.natDegree_eq_zero.mp hP_deg0
          rw [← ha, Polynomial.C_comp, Polynomial.natDegree_C]
        rw [Polynomial.natDegree_mul h.ne_zero hP1_ne0, hP_deg0, hP1_deg0]
      have hN0 : N = 0 := by
        dsimp [N]
        obtain ⟨a, ha⟩ := Polynomial.natDegree_eq_zero.mp hQ_deg0
        have ha0 : a ≠ 0 := fun h0 ↦ hQ0 (by rw [← ha, h0, Polynomial.C_0])
        rw [← ha]
        exact EuclideanDomain.mod_eq_zero.mpr (Polynomial.isUnit_C.mpr ha0.isUnit).dvd
      have hV0 : V = 0 := by simp [V, hN0]
      have hU0 : U * P = 0 := by simpa [hN0, hV0] using hN_eq.symm
      exact Or.inl ((mul_eq_zero.mp hU0).resolve_right h.ne_zero)
    · have hN_lt : N.degree < P.degree + (P.comp (X + 1)).degree := by
        have h1 : N.degree < Q.degree := Polynomial.degree_mod_lt A hQ0
        rwa [show Q = P * P.comp (X + 1) from rfl, Polynomial.degree_mul] at h1
      have hVP1_lt : (V * P.comp (X + 1)).degree < P.degree + (P.comp (X + 1)).degree := by
        rw [Polynomial.degree_mul]
        exact WithBot.add_lt_add_right (Polynomial.degree_ne_bot.mpr hP1_ne0)
          (poly_degree_lt_of_eq_or_natDegree_lt h.ne_zero hV_deg)
      have hUP_lt : (U * P).degree < P.degree + (P.comp (X + 1)).degree := by
        rw [show U * P = N - V * P.comp (X + 1) by linear_combination -hN_eq]
        exact (Polynomial.degree_sub_le _ _).trans_lt (max_lt hN_lt hVP1_lt)
      have hP1_deg : (P.comp (X + 1)).degree = P.degree := by
        have hdeg1 : (X + 1 : Polynomial ℚ).degree = 1 := by compute_degree!
        rw [Polynomial.degree_comp (hdeg1 ▸ by decide), hdeg1, mul_one]
      rw [hP1_deg, Polynomial.degree_mul] at hUP_lt
      have hU_lt_deg : U.degree < P.degree := by
        by_contra hle
        push Not at hle
        have := add_le_add_right hle P.degree
        rw [add_comm P.degree U.degree] at this
        exact not_lt_of_ge this hUP_lt
      exact eq_or_natDegree_lt_of_degree_lt hU_lt_deg
  have hVU_rel : V = -C ε * U.comp (X - 1) := by
    have hNM_expanded : 1 = P * P.comp (X + 1) * M + X ^ k * (U * P + V * P.comp (X + 1)) := by
      calc (1 : Polynomial ℚ) = Q * M + X ^ k * N := hNM
        _ = P * P.comp (X + 1) * M + X ^ k * (U * P + V * P.comp (X + 1)) := by
          dsimp [Q]; rw [hN_eq]
    have hshift : 1 = P.comp (X - 1) * P * M.comp (X - 1) +
        (X - 1) ^ k * (U.comp (X - 1) * P.comp (X - 1) + V.comp (X - 1) * P) := by
      have hs := congrArg (fun F : Polynomial ℚ ↦ F.comp (X - 1)) hNM_expanded
      have hPX1_sub : (P.comp (X + 1)).comp (X - 1) = P := by
        rw [Polynomial.comp_assoc]; simp
      simpa only [Polynomial.one_comp, Polynomial.add_comp, Polynomial.mul_comp,
        Polynomial.pow_comp, Polynomial.X_comp, hPX1_sub] using hs
    have hmod1 : P ∣ X ^ k * P.comp (X + 1) * V - 1 := by
      refine ⟨-(P.comp (X + 1) * M + X ^ k * U), ?_⟩
      linear_combination -hNM_expanded
    have hmod2 : P ∣ (X - 1) ^ k * P.comp (X - 1) * U.comp (X - 1) - 1 := by
      refine ⟨-(P.comp (X - 1) * M.comp (X - 1) + (X - 1) ^ k * V.comp (X - 1)), ?_⟩
      linear_combination -hshift
    have hmul_div : P ∣ X ^ k * P.comp (X + 1) * (V + C ε * U.comp (X - 1)) := by
      have hcomb : X ^ k * P.comp (X + 1) * (V + C ε * U.comp (X - 1)) =
          (X ^ k * P.comp (X + 1) * V - 1) +
            C ε * U.comp (X - 1) * (X ^ k * P.comp (X + 1) + C ε * (X - 1) ^ k * P.comp (X - 1)) -
            (C ε) ^ 2 * ((X - 1) ^ k * P.comp (X - 1) * U.comp (X - 1) - 1) +
            (1 - (C ε) ^ 2) := by ring
      have hε_sq : (C ε) ^ 2 = (1 : Polynomial ℚ) := by
        rw [← map_pow]
        have hε2 : ε ^ 2 = 1 := by rcases hε with rfl | rfl <;> norm_num
        rw [hε2, map_one]
      rw [hcomb, hε_sq, sub_self, add_zero]
      exact dvd_sub (dvd_add hmod1 (dvd_mul_of_dvd_right h.dvd _))
        (dvd_mul_of_dvd_right hmod2 _)
    have hcop_XkP1 : IsCoprime P (X ^ k * P.comp (X + 1)) :=
      (isCoprime_X_pow_of_eval_zero_ne_zero k hP0).symm.mul_right hcop_P
    have hV_mod : P ∣ V + C ε * U.comp (X - 1) :=
      hcop_XkP1.dvd_of_dvd_mul_left hmul_div
    have hdeg_sum : V + C ε * U.comp (X - 1) = 0 ∨
        (V + C ε * U.comp (X - 1)).natDegree < P.natDegree := by
      rcases eq_or_ne (V + C ε * U.comp (X - 1)) 0 with h0 | hne
      · exact Or.inl h0
      · refine Or.inr ?_
        have hP_pos : 0 < P.natDegree := by
          by_contra h0
          have hP0_deg : P.natDegree = 0 := by omega
          rcases hV_deg with hV0 | hv
          · rcases hU_deg with hU0 | hu
            · simp [hV0, hU0] at hne
            · omega
          · omega
        have hU1_deg : (C ε * U.comp (X - 1)).natDegree < P.natDegree := by
          rcases hU_deg with hU0 | hu
          · simpa [hU0] using hP_pos
          · refine (Polynomial.natDegree_C_mul_le _ _).trans_lt ?_
            exact (Polynomial.natDegree_comp_le.trans (by
              have h1 : (X - 1 : Polynomial ℚ).natDegree ≤ 1 := by compute_degree!
              simpa using Nat.mul_le_mul_left U.natDegree h1)).trans_lt hu
        have hV_lt : V.natDegree < P.natDegree := by
          rcases hV_deg with hV0 | hv
          · simpa [hV0] using hP_pos
          · exact hv
        exact (Polynomial.natDegree_add_le _ _).trans_lt (max_lt hV_lt hU1_deg)
    have hsum0 : V + C ε * U.comp (X - 1) = 0 := by
      rcases hdeg_sum with h0 | hlt
      · exact h0
      · exact Polynomial.eq_zero_of_dvd_of_natDegree_lt hV_mod hlt
    linear_combination hsum0
  refine ⟨c, U, hU_deg, ?_⟩
  calc (1 : Polynomial ℚ) = Q * M + X ^ k * N := hNM
    _ = P * P.comp (X + 1) * M + X ^ k * (U * P + V * P.comp (X + 1)) := by
        dsimp [Q]; rw [hN_eq]
    _ = P * P.comp (X + 1) * (∑ j ∈ Finset.Icc 1 k, C (c j) * X ^ (k - j)) +
          X ^ k * (U * P - C ε * U.comp (X - 1) * P.comp (X + 1)) := by
        rw [hVU_rel, ← hM_eq]; ring

/-- Pointwise partial-fraction identity at real argument $x = n \in \mathbb{N}$ ($n \ge 1$) for
`ε = 1`. -/
lemma IsPolyMultiplier.partialFraction_eval_pos {k : ℕ} {P U : Polynomial ℚ} {c : ℕ → ℚ}
    (hpf : 1 = P * P.comp (X + 1) * (∑ j ∈ Finset.Icc 1 k, C (c j) * X ^ (k - j)) +
      X ^ k * (U * P - C (1 : ℚ) * U.comp (X - 1) * P.comp (X + 1)))
    {n : ℕ} (hn : 1 ≤ n) (hPn : P.eval (n : ℚ) ≠ 0) (hPn1 : P.eval ((n + 1 : ℕ) : ℚ) ≠ 0) :
    (1 : ℝ) / ((n : ℝ) ^ k * (P.map (algebraMap ℚ ℝ)).eval (n : ℝ) *
        (P.map (algebraMap ℚ ℝ)).eval ((n + 1 : ℕ) : ℝ)) =
      (∑ j ∈ Finset.Icc 1 k, (c j : ℝ) / (n : ℝ) ^ j) +
        ((U.map (algebraMap ℚ ℝ)).eval (n : ℝ) /
            (P.map (algebraMap ℚ ℝ)).eval ((n + 1 : ℕ) : ℝ) -
          (U.map (algebraMap ℚ ℝ)).eval ((n - 1 : ℕ) : ℝ) /
            (P.map (algebraMap ℚ ℝ)).eval (n : ℝ)) := by
  have hmap_eval : ∀ (F : Polynomial ℚ) (x : ℚ),
      ((F.eval x : ℚ) : ℝ) = (F.map (algebraMap ℚ ℝ)).eval (x : ℝ) := by
    intro F x
    exact (Polynomial.eval_map_apply (algebraMap ℚ ℝ) x (p := F)).symm
  have hQ_eq : (1 : ℝ) = (P.map (algebraMap ℚ ℝ)).eval (n : ℝ) *
      (P.map (algebraMap ℚ ℝ)).eval ((n + 1 : ℕ) : ℝ) *
      (∑ j ∈ Finset.Icc 1 k, (c j : ℝ) * (n : ℝ) ^ (k - j)) +
      (n : ℝ) ^ k * ((U.map (algebraMap ℚ ℝ)).eval (n : ℝ) *
        (P.map (algebraMap ℚ ℝ)).eval (n : ℝ) -
        (U.map (algebraMap ℚ ℝ)).eval ((n - 1 : ℕ) : ℝ) *
          (P.map (algebraMap ℚ ℝ)).eval ((n + 1 : ℕ) : ℝ)) := by
    have he := congrArg (Polynomial.eval (n : ℚ)) hpf
    have heR := congrArg (algebraMap ℚ ℝ) he
    have hn_sub : ((n : ℚ) - 1) = ((n - 1 : ℕ) : ℚ) := by
      rw [Nat.cast_sub hn, Nat.cast_one]
    have hn_add : ((n : ℚ) + 1) = ((n + 1 : ℕ) : ℚ) := by push_cast; ring
    have hsum_eval : (∑ j ∈ Finset.Icc 1 k, C (c j) * X ^ (k - j)).eval (n : ℚ) =
        ∑ j ∈ Finset.Icc 1 k, c j * (n : ℚ) ^ (k - j) := by
      rw [← Polynomial.coe_evalRingHom, map_sum]
      refine Finset.sum_congr rfl fun j _ ↦ by simp
    simp only [Polynomial.eval_one, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_pow,
      Polynomial.eval_X, Polynomial.eval_sub, Polynomial.eval_comp, Polynomial.eval_C,
      hsum_eval, hn_sub, hn_add, one_mul] at heR
    have heR' : (1 : ℝ) = ((P.eval (n : ℚ) * P.eval ((n + 1 : ℕ) : ℚ) *
        ∑ j ∈ Finset.Icc 1 k, c j * (n : ℚ) ^ (k - j) +
        (n : ℚ) ^ k * (U.eval (n : ℚ) * P.eval (n : ℚ) -
          U.eval ((n - 1 : ℕ) : ℚ) * P.eval ((n + 1 : ℕ) : ℚ)) : ℚ) : ℝ) := by
      simpa using heR
    push_cast at heR'
    have heR'' : (1 : ℝ) = (P.map (algebraMap ℚ ℝ)).eval (n : ℝ) *
        (P.map (algebraMap ℚ ℝ)).eval ((n + 1 : ℕ) : ℝ) *
        (∑ j ∈ Finset.Icc 1 k, (c j : ℝ) * (n : ℝ) ^ (k - j)) +
        (n : ℝ) ^ k * ((U.map (algebraMap ℚ ℝ)).eval (n : ℝ) *
          (P.map (algebraMap ℚ ℝ)).eval (n : ℝ) -
          (U.map (algebraMap ℚ ℝ)).eval ((n - 1 : ℕ) : ℝ) *
            (P.map (algebraMap ℚ ℝ)).eval ((n + 1 : ℕ) : ℝ)) := by
      simp only [hmap_eval, Rat.cast_natCast] at heR'
      simpa [Nat.cast_add, Nat.cast_one] using heR'
    exact heR''
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  have hn0 : (n : ℝ) ≠ 0 := hn_pos.ne'
  have hPnR : (P.map (algebraMap ℚ ℝ)).eval (n : ℝ) ≠ 0 := by
    have hm := hmap_eval P (n : ℚ)
    rw [Rat.cast_natCast] at hm
    rw [← hm]
    exact_mod_cast hPn
  have hPn1R : (P.map (algebraMap ℚ ℝ)).eval ((n + 1 : ℕ) : ℝ) ≠ 0 := by
    have hm := hmap_eval P ((n + 1 : ℕ) : ℚ)
    rw [Rat.cast_natCast] at hm
    rw [← hm]
    exact_mod_cast hPn1
  have hsum_pow : (∑ j ∈ Finset.Icc 1 k, (c j : ℝ) * (n : ℝ) ^ (k - j)) / (n : ℝ) ^ k =
      ∑ j ∈ Finset.Icc 1 k, (c j : ℝ) / (n : ℝ) ^ j := by
    rw [Finset.sum_div]
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    have hjk : j ≤ k := (Finset.mem_Icc.mp hj).2
    have hpow_split : (n : ℝ) ^ k = (n : ℝ) ^ (k - j) * (n : ℝ) ^ j := by
      rw [← pow_add, Nat.sub_add_cancel hjk]
    rw [hpow_split]
    field_simp [hn0]
  calc (1 : ℝ) / ((n : ℝ) ^ k * (P.map (algebraMap ℚ ℝ)).eval (n : ℝ) *
        (P.map (algebraMap ℚ ℝ)).eval ((n + 1 : ℕ) : ℝ))
      = ((P.map (algebraMap ℚ ℝ)).eval (n : ℝ) *
          (P.map (algebraMap ℚ ℝ)).eval ((n + 1 : ℕ) : ℝ) *
          (∑ j ∈ Finset.Icc 1 k, (c j : ℝ) * (n : ℝ) ^ (k - j)) +
          (n : ℝ) ^ k * ((U.map (algebraMap ℚ ℝ)).eval (n : ℝ) *
            (P.map (algebraMap ℚ ℝ)).eval (n : ℝ) -
            (U.map (algebraMap ℚ ℝ)).eval ((n - 1 : ℕ) : ℝ) *
              (P.map (algebraMap ℚ ℝ)).eval ((n + 1 : ℕ) : ℝ))) /
          ((n : ℝ) ^ k * (P.map (algebraMap ℚ ℝ)).eval (n : ℝ) *
            (P.map (algebraMap ℚ ℝ)).eval ((n + 1 : ℕ) : ℝ)) := by rw [← hQ_eq]
    _ = (∑ j ∈ Finset.Icc 1 k, (c j : ℝ) * (n : ℝ) ^ (k - j)) / (n : ℝ) ^ k +
          ((U.map (algebraMap ℚ ℝ)).eval (n : ℝ) /
              (P.map (algebraMap ℚ ℝ)).eval ((n + 1 : ℕ) : ℝ) -
            (U.map (algebraMap ℚ ℝ)).eval ((n - 1 : ℕ) : ℝ) /
              (P.map (algebraMap ℚ ℝ)).eval (n : ℝ)) := by
        field_simp [hn0, hPnR, hPn1R]
    _ = (∑ j ∈ Finset.Icc 1 k, (c j : ℝ) / (n : ℝ) ^ j) +
          ((U.map (algebraMap ℚ ℝ)).eval (n : ℝ) /
              (P.map (algebraMap ℚ ℝ)).eval ((n + 1 : ℕ) : ℝ) -
            (U.map (algebraMap ℚ ℝ)).eval ((n - 1 : ℕ) : ℝ) /
              (P.map (algebraMap ℚ ℝ)).eval (n : ℝ)) := by rw [hsum_pow]

/-- Pointwise partial-fraction identity at real argument $x = n \in \mathbb{N}$ ($n \ge 1$) for
`ε = -1`, multiplied by $(-1)^{n - 1}$ for telescoping. -/
lemma IsPolyMultiplier.partialFraction_eval_alt {k : ℕ} {P U : Polynomial ℚ} {c : ℕ → ℚ}
    (hpf : 1 = P * P.comp (X + 1) * (∑ j ∈ Finset.Icc 1 k, C (c j) * X ^ (k - j)) +
      X ^ k * (U * P - C (-1 : ℚ) * U.comp (X - 1) * P.comp (X + 1)))
    {n : ℕ} (hn : 1 ≤ n) (hPn : P.eval (n : ℚ) ≠ 0) (hPn1 : P.eval ((n + 1 : ℕ) : ℚ) ≠ 0) :
    (-1 : ℝ) ^ (n - 1) / ((n : ℝ) ^ k * (P.map (algebraMap ℚ ℝ)).eval (n : ℝ) *
        (P.map (algebraMap ℚ ℝ)).eval ((n + 1 : ℕ) : ℝ)) =
      (∑ j ∈ Finset.Icc 1 k, (c j : ℝ) * ((-1 : ℝ) ^ (n - 1) / (n : ℝ) ^ j)) +
        ((-1 : ℝ) ^ (n - 1) * (U.map (algebraMap ℚ ℝ)).eval (n : ℝ) /
            (P.map (algebraMap ℚ ℝ)).eval ((n + 1 : ℕ) : ℝ) -
          (-1 : ℝ) ^ n * (U.map (algebraMap ℚ ℝ)).eval ((n - 1 : ℕ) : ℝ) /
            (P.map (algebraMap ℚ ℝ)).eval (n : ℝ)) := by
  have hmap_eval : ∀ (F : Polynomial ℚ) (x : ℚ),
      ((F.eval x : ℚ) : ℝ) = (F.map (algebraMap ℚ ℝ)).eval (x : ℝ) := by
    intro F x
    exact (Polynomial.eval_map_apply (algebraMap ℚ ℝ) x (p := F)).symm
  have hQ_eq : (1 : ℝ) = (P.map (algebraMap ℚ ℝ)).eval (n : ℝ) *
      (P.map (algebraMap ℚ ℝ)).eval ((n + 1 : ℕ) : ℝ) *
      (∑ j ∈ Finset.Icc 1 k, (c j : ℝ) * (n : ℝ) ^ (k - j)) +
      (n : ℝ) ^ k * ((U.map (algebraMap ℚ ℝ)).eval (n : ℝ) *
        (P.map (algebraMap ℚ ℝ)).eval (n : ℝ) +
        (U.map (algebraMap ℚ ℝ)).eval ((n - 1 : ℕ) : ℝ) *
          (P.map (algebraMap ℚ ℝ)).eval ((n + 1 : ℕ) : ℝ)) := by
    have he := congrArg (Polynomial.eval (n : ℚ)) hpf
    have heR := congrArg (algebraMap ℚ ℝ) he
    have hn_sub : ((n : ℚ) - 1) = ((n - 1 : ℕ) : ℚ) := by
      rw [Nat.cast_sub hn, Nat.cast_one]
    have hn_add : ((n : ℚ) + 1) = ((n + 1 : ℕ) : ℚ) := by push_cast; ring
    have hsum_eval : (∑ j ∈ Finset.Icc 1 k, C (c j) * X ^ (k - j)).eval (n : ℚ) =
        ∑ j ∈ Finset.Icc 1 k, c j * (n : ℚ) ^ (k - j) := by
      rw [← Polynomial.coe_evalRingHom, map_sum]
      refine Finset.sum_congr rfl fun j _ ↦ by simp
    simp only [Polynomial.eval_one, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_pow,
      Polynomial.eval_X, Polynomial.eval_sub, Polynomial.eval_comp, Polynomial.eval_C,
      hsum_eval, hn_sub, hn_add, neg_mul, one_mul, sub_neg_eq_add] at heR
    have heR' : (1 : ℝ) = ((P.eval (n : ℚ) * P.eval ((n + 1 : ℕ) : ℚ) *
        ∑ j ∈ Finset.Icc 1 k, c j * (n : ℚ) ^ (k - j) +
        (n : ℚ) ^ k * (U.eval (n : ℚ) * P.eval (n : ℚ) +
          U.eval ((n - 1 : ℕ) : ℚ) * P.eval ((n + 1 : ℕ) : ℚ)) : ℚ) : ℝ) := by
      simpa using heR
    push_cast at heR'
    have heR'' : (1 : ℝ) = (P.map (algebraMap ℚ ℝ)).eval (n : ℝ) *
        (P.map (algebraMap ℚ ℝ)).eval ((n + 1 : ℕ) : ℝ) *
        (∑ j ∈ Finset.Icc 1 k, (c j : ℝ) * (n : ℝ) ^ (k - j)) +
        (n : ℝ) ^ k * ((U.map (algebraMap ℚ ℝ)).eval (n : ℝ) *
          (P.map (algebraMap ℚ ℝ)).eval (n : ℝ) +
          (U.map (algebraMap ℚ ℝ)).eval ((n - 1 : ℕ) : ℝ) *
            (P.map (algebraMap ℚ ℝ)).eval ((n + 1 : ℕ) : ℝ)) := by
      simp only [hmap_eval, Rat.cast_natCast] at heR'
      simpa [Nat.cast_add, Nat.cast_one] using heR'
    exact heR''
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  have hn0 : (n : ℝ) ≠ 0 := hn_pos.ne'
  have hPnR : (P.map (algebraMap ℚ ℝ)).eval (n : ℝ) ≠ 0 := by
    have h := hmap_eval P (n : ℚ)
    rw [Rat.cast_natCast] at h
    rw [← h]
    exact_mod_cast hPn
  have hPn1R : (P.map (algebraMap ℚ ℝ)).eval ((n + 1 : ℕ) : ℝ) ≠ 0 := by
    have h := hmap_eval P ((n + 1 : ℕ) : ℚ)
    rw [Rat.cast_natCast] at h
    rw [← h]
    exact_mod_cast hPn1
  have hsign : (-1 : ℝ) ^ n = -((-1 : ℝ) ^ (n - 1)) := by
    have hns : n = (n - 1) + 1 := (Nat.sub_add_cancel hn).symm
    conv_lhs => rw [hns, pow_succ]
    ring
  have hsum_pow : (-1 : ℝ) ^ (n - 1) *
      (∑ j ∈ Finset.Icc 1 k, (c j : ℝ) * (n : ℝ) ^ (k - j)) / (n : ℝ) ^ k =
      ∑ j ∈ Finset.Icc 1 k, (c j : ℝ) * ((-1 : ℝ) ^ (n - 1) / (n : ℝ) ^ j) := by
    rw [Finset.mul_sum, Finset.sum_div]
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    have hjk : j ≤ k := (Finset.mem_Icc.mp hj).2
    have hpow_split : (n : ℝ) ^ k = (n : ℝ) ^ (k - j) * (n : ℝ) ^ j := by
      rw [← pow_add, Nat.sub_add_cancel hjk]
    rw [hpow_split]
    field_simp [hn0]
  calc (-1 : ℝ) ^ (n - 1) / ((n : ℝ) ^ k * (P.map (algebraMap ℚ ℝ)).eval (n : ℝ) *
        (P.map (algebraMap ℚ ℝ)).eval ((n + 1 : ℕ) : ℝ))
      = (-1 : ℝ) ^ (n - 1) * ((P.map (algebraMap ℚ ℝ)).eval (n : ℝ) *
          (P.map (algebraMap ℚ ℝ)).eval ((n + 1 : ℕ) : ℝ) *
          (∑ j ∈ Finset.Icc 1 k, (c j : ℝ) * (n : ℝ) ^ (k - j)) +
          (n : ℝ) ^ k * ((U.map (algebraMap ℚ ℝ)).eval (n : ℝ) *
            (P.map (algebraMap ℚ ℝ)).eval (n : ℝ) +
            (U.map (algebraMap ℚ ℝ)).eval ((n - 1 : ℕ) : ℝ) *
              (P.map (algebraMap ℚ ℝ)).eval ((n + 1 : ℕ) : ℝ))) /
          ((n : ℝ) ^ k * (P.map (algebraMap ℚ ℝ)).eval (n : ℝ) *
            (P.map (algebraMap ℚ ℝ)).eval ((n + 1 : ℕ) : ℝ)) := by rw [← hQ_eq, mul_one]
    _ = (-1 : ℝ) ^ (n - 1) * (∑ j ∈ Finset.Icc 1 k, (c j : ℝ) * (n : ℝ) ^ (k - j)) /
          (n : ℝ) ^ k +
          ((-1 : ℝ) ^ (n - 1) * (U.map (algebraMap ℚ ℝ)).eval (n : ℝ) /
              (P.map (algebraMap ℚ ℝ)).eval ((n + 1 : ℕ) : ℝ) -
            (-1 : ℝ) ^ n * (U.map (algebraMap ℚ ℝ)).eval ((n - 1 : ℕ) : ℝ) /
              (P.map (algebraMap ℚ ℝ)).eval (n : ℝ)) := by
        rw [hsign]; field_simp [hn0, hPnR, hPn1R]; ring
    _ = (∑ j ∈ Finset.Icc 1 k, (c j : ℝ) * ((-1 : ℝ) ^ (n - 1) / (n : ℝ) ^ j)) +
          ((-1 : ℝ) ^ (n - 1) * (U.map (algebraMap ℚ ℝ)).eval (n : ℝ) /
              (P.map (algebraMap ℚ ℝ)).eval ((n + 1 : ℕ) : ℝ) -
            (-1 : ℝ) ^ n * (U.map (algebraMap ℚ ℝ)).eval ((n - 1 : ℕ) : ℝ) /
              (P.map (algebraMap ℚ ℝ)).eval (n : ℝ)) := by rw [hsum_pow]

/-- For $U = 0$ or $\deg U < \deg P$, $U(N)/P(N+1) \to 0$ as $N \to \infty$. -/
lemma tendsto_poly_div_poly_zero {U P : Polynomial ℝ} (hP : P ≠ 0)
    (hdeg : U = 0 ∨ U.natDegree < P.natDegree) :
    Filter.Tendsto (fun N : ℕ ↦ U.eval (N : ℝ) / P.eval ((N + 1 : ℕ) : ℝ))
      Filter.atTop (nhds 0) := by
  rcases hdeg with rfl | hlt
  · simp
  · let k := P.natDegree
    have hk : 1 ≤ k := by omega
    let c := P.leadingCoeff
    have hc : 0 < |c| := abs_pos.mpr (Polynomial.leadingCoeff_ne_zero.mpr hP)
    let B : ℝ := ∑ i ∈ Finset.range k, |P.coeff i|
    let BU : ℝ := ∑ i ∈ Finset.range (U.natDegree + 1), |U.coeff i|
    obtain ⟨N₀, hN₀⟩ := exists_nat_gt (2 * B / |c|)
    have hbound : ∀ᶠ (N : ℕ) in Filter.atTop,
        ‖U.eval (N : ℝ) / P.eval ((N + 1 : ℕ) : ℝ)‖ ≤ (2 * BU / |c|) * (1 / (N : ℝ)) := by
      filter_upwards [Filter.eventually_ge_atTop (max N₀ 1)] with N hN
      have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast le_of_max_le_right hN
      have hN0 : (N₀ : ℝ) ≤ N := by exact_mod_cast le_of_max_le_left hN
      have hN1_succ : (1 : ℝ) ≤ ((N + 1 : ℕ) : ℝ) := by
        exact Nat.one_le_cast.mpr (Nat.succ_pos N)
      have hN_le_succ : (N : ℝ) ≤ ((N + 1 : ℕ) : ℝ) := by exact_mod_cast (Nat.le_succ N)
      have hBc : 2 * B ≤ ((N + 1 : ℕ) : ℝ) * |c| :=
        ((div_lt_iff₀ hc).mp (lt_of_lt_of_le hN₀ (hN0.trans hN_le_succ))).le
      have hrem : |P.eval ((N + 1 : ℕ) : ℝ) - c * ((N + 1 : ℕ) : ℝ) ^ k| ≤
          B * ((N + 1 : ℕ) : ℝ) ^ (k - 1) := by
        have heval : P.eval ((N + 1 : ℕ) : ℝ) - c * ((N + 1 : ℕ) : ℝ) ^ k =
            ∑ i ∈ Finset.range k, P.coeff i * ((N + 1 : ℕ) : ℝ) ^ i := by
          rw [Polynomial.eval_eq_sum_range, Finset.sum_range_succ, Polynomial.coeff_natDegree]; ring
        rw [heval, Finset.sum_mul]
        refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i hi ↦ ?_)
        rw [abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ ((N + 1 : ℕ) : ℝ) ^ i)]
        exact mul_le_mul_of_nonneg_left
          (pow_le_pow_right₀ hN1_succ (by have := Finset.mem_range.mp hi; omega)) (abs_nonneg _)
      have htri : |c| * ((N + 1 : ℕ) : ℝ) ^ k ≤
          |P.eval ((N + 1 : ℕ) : ℝ)| +
            |P.eval ((N + 1 : ℕ) : ℝ) - c * ((N + 1 : ℕ) : ℝ) ^ k| := by
        have h := abs_sub_le (c * ((N + 1 : ℕ) : ℝ) ^ k) (P.eval ((N + 1 : ℕ) : ℝ)) 0
        rw [sub_zero, sub_zero, abs_mul,
          abs_of_nonneg (by positivity : (0 : ℝ) ≤ ((N + 1 : ℕ) : ℝ) ^ k), abs_sub_comm] at h
        linarith
      have hk_pow : ((N + 1 : ℕ) : ℝ) ^ (k - 1) * ((N + 1 : ℕ) : ℝ) = ((N + 1 : ℕ) : ℝ) ^ k := by
        rw [← pow_succ, Nat.sub_add_cancel hk]
      have hP_lb : (|c| / 2) * ((N + 1 : ℕ) : ℝ) ^ k ≤ |P.eval ((N + 1 : ℕ) : ℝ)| := by
        have h1 : B * ((N + 1 : ℕ) : ℝ) ^ (k - 1) ≤ (|c| / 2) * ((N + 1 : ℕ) : ℝ) ^ k := by
          calc B * ((N + 1 : ℕ) : ℝ) ^ (k - 1)
              ≤ (((N + 1 : ℕ) : ℝ) * |c| / 2) * ((N + 1 : ℕ) : ℝ) ^ (k - 1) :=
                mul_le_mul_of_nonneg_right (by linarith) (pow_nonneg (Nat.cast_nonneg _) _)
            _ = (|c| / 2) * ((N + 1 : ℕ) : ℝ) ^ k := by rw [← hk_pow]; ring
        linarith
      have hU_ub : |U.eval (N : ℝ)| ≤ BU * (N : ℝ) ^ (k - 1) := by
        rw [Polynomial.eval_eq_sum_range, Finset.sum_mul]
        refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i hi ↦ ?_)
        rw [abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ (N : ℝ) ^ i)]
        exact mul_le_mul_of_nonneg_left
          (pow_le_pow_right₀ hN1 (by have := Finset.mem_range.mp hi; omega)) (abs_nonneg _)
      have hP_lb' : (|c| / 2) * (N : ℝ) ^ k ≤ |P.eval ((N + 1 : ℕ) : ℝ)| :=
        (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hN_le_succ k)
          (by positivity)).trans hP_lb
      have hNk_pos : (0 : ℝ) < (|c| / 2) * (N : ℝ) ^ k := by positivity
      have hP_pos : 0 < |P.eval ((N + 1 : ℕ) : ℝ)| := hNk_pos.trans_le hP_lb'
      rw [Real.norm_eq_abs, abs_div]
      calc |U.eval (N : ℝ)| / |P.eval ((N + 1 : ℕ) : ℝ)|
          ≤ (BU * (N : ℝ) ^ (k - 1)) / ((|c| / 2) * (N : ℝ) ^ k) :=
            div_le_div₀ (by positivity) hU_ub hNk_pos hP_lb'
        _ = (2 * BU / |c|) * (1 / (N : ℝ)) := by
            have hN_pow : (N : ℝ) ^ k = (N : ℝ) ^ (k - 1) * (N : ℝ) := by
              rw [← pow_succ, Nat.sub_add_cancel hk]
            rw [hN_pow]
            have hN_pos : (N : ℝ) ≠ 0 := by positivity
            have hc0 : |c| ≠ 0 := hc.ne'
            field_simp [hN_pos, hc0]
    have h0 : Filter.Tendsto (fun N : ℕ ↦ (2 * BU / |c|) * (1 / (N : ℝ)))
        Filter.atTop (nhds 0) := by
      have ht := (tendsto_const_nhds (x := 2 * BU / |c|)).mul tendsto_one_div_atTop_nhds_zero_nat
      simpa [one_div] using ht
    exact squeeze_zero_norm' hbound h0

/-- When `P ≠ 0` satisfies `IsPolyMultiplier k ε P`, `multiplierQuot k ε P` has degree at most
`k`. -/
theorem natDegree_multiplierQuot_le {k : ℕ} {ε : ℚ} {P : Polynomial ℚ}
    (h : IsPolyMultiplier k ε P) : (multiplierQuot k ε P).natDegree ≤ k := by
  have hmul := h.mul_multiplierQuot
  by_cases hR0 : multiplierQuot k ε P = 0
  · rw [hR0, Polynomial.natDegree_zero]; exact Nat.zero_le k
  have hRHS_deg : (X ^ k * P.comp (X + 1) + C ε * (X - 1) ^ k * P.comp (X - 1)).natDegree ≤
      k + P.natDegree := by
    have h1 : (X ^ k * P.comp (X + 1)).natDegree ≤ k + P.natDegree := by
      refine (Polynomial.natDegree_mul_le).trans ?_
      have hcomp : (P.comp (X + 1)).natDegree ≤ P.natDegree := by
        exact Polynomial.natDegree_comp_le.trans (by
          have : (X + 1 : Polynomial ℚ).natDegree ≤ 1 := by compute_degree!
          simp)
      rw [Polynomial.natDegree_X_pow]
      exact Nat.add_le_add_left hcomp k
    have h2 : (C ε * (X - 1) ^ k * P.comp (X - 1)).natDegree ≤ k + P.natDegree := by
      refine (Polynomial.natDegree_mul_le).trans ?_
      have h2a : (C ε * (X - 1) ^ k).natDegree ≤ k := by
        refine (Polynomial.natDegree_C_mul_le _ _).trans ?_
        exact Polynomial.natDegree_pow_le.trans (by
          have : (X - 1 : Polynomial ℚ).natDegree ≤ 1 := by compute_degree!
          simpa using Nat.mul_le_mul_left k this)
      have h2b : (P.comp (X - 1)).natDegree ≤ P.natDegree := by
        exact Polynomial.natDegree_comp_le.trans (by
          have : (X - 1 : Polynomial ℚ).natDegree ≤ 1 := by compute_degree!
          simpa using Nat.mul_le_mul_left P.natDegree this)
      exact Nat.add_le_add h2a h2b
    exact (Polynomial.natDegree_add_le _ _).trans (max_le h1 h2)
  have hLHS_deg : (P * multiplierQuot k ε P).natDegree =
      P.natDegree + (multiplierQuot k ε P).natDegree :=
    Polynomial.natDegree_mul h.ne_zero hR0
  rw [← hmul, hLHS_deg] at hRHS_deg
  omega

/-- When `P ≠ 0` satisfies `IsPolyMultiplier k (-1) P`, the leading $X^{k + \deg P}$ terms of
$X^k P(X + 1)$ and $(X - 1)^k P(X - 1)$ cancel, so `multiplierQuot k (-1) P` has degree at most
`k - 1`. -/
theorem natDegree_multiplierQuot_neg_one_le {k : ℕ} {P : Polynomial ℚ}
    (h : IsPolyMultiplier k (-1) P) : (multiplierQuot k (-1) P).natDegree ≤ k - 1 := by
  by_cases hR0 : multiplierQuot k (-1) P = 0
  · rw [hR0, Polynomial.natDegree_zero]; exact Nat.zero_le _
  have hmul := h.mul_multiplierQuot
  let A : Polynomial ℚ := X ^ k * P.comp (X + 1)
  let B : Polynomial ℚ := (X - 1) ^ k * P.comp (X - 1)
  have hAB_eq : P * multiplierQuot k (-1) P = A - B := by
    simpa [A, B, sub_eq_add_neg] using hmul
  have hXp1_monic : (X + 1 : Polynomial ℚ).Monic := Polynomial.monic_X_add_C 1
  have hXm1_monic : (X - 1 : Polynomial ℚ).Monic := Polynomial.monic_X_sub_C 1
  have hXp1_deg : (X + 1 : Polynomial ℚ).natDegree = 1 := Polynomial.natDegree_X_add_C 1
  have hXm1_deg : (X - 1 : Polynomial ℚ).natDegree = 1 := Polynomial.natDegree_X_sub_C 1
  have hP1_deg : (P.comp (X + 1)).natDegree = P.natDegree := by
    rw [Polynomial.natDegree_comp, hXp1_deg, mul_one]
  have hPm1_deg : (P.comp (X - 1)).natDegree = P.natDegree := by
    rw [Polynomial.natDegree_comp, hXm1_deg, mul_one]
  have hP1_lc : (P.comp (X + 1)).leadingCoeff = P.leadingCoeff := by
    rw [Polynomial.leadingCoeff_comp (by rw [hXp1_deg]; exact one_ne_zero),
      hXp1_monic.leadingCoeff, one_pow, mul_one]
  have hPm1_lc : (P.comp (X - 1)).leadingCoeff = P.leadingCoeff := by
    rw [Polynomial.leadingCoeff_comp (by rw [hXm1_deg]; exact one_ne_zero),
      hXm1_monic.leadingCoeff, one_pow, mul_one]
  have hP1_ne : P.comp (X + 1) ≠ 0 := by
    rw [← Polynomial.leadingCoeff_ne_zero, hP1_lc, Polynomial.leadingCoeff_ne_zero]
    exact h.ne_zero
  have hPm1_ne : P.comp (X - 1) ≠ 0 := by
    rw [← Polynomial.leadingCoeff_ne_zero, hPm1_lc, Polynomial.leadingCoeff_ne_zero]
    exact h.ne_zero
  have hA_ne : A ≠ 0 := mul_ne_zero (pow_ne_zero k X_ne_zero) hP1_ne
  have hB_ne : B ≠ 0 := mul_ne_zero (hXm1_monic.pow k).ne_zero hPm1_ne
  have hA_deg : A.natDegree = k + P.natDegree := by
    dsimp [A]
    rw [Polynomial.natDegree_mul (pow_ne_zero k X_ne_zero) hP1_ne, Polynomial.natDegree_X_pow,
      hP1_deg]
  have hB_deg : B.natDegree = k + P.natDegree := by
    dsimp [B]
    rw [Polynomial.natDegree_mul (hXm1_monic.pow k).ne_zero hPm1_ne, hXm1_monic.natDegree_pow k,
      hXm1_deg, mul_one, hPm1_deg]
  have hAB_lc : A.leadingCoeff = B.leadingCoeff := by
    dsimp [A, B]
    rw [Polynomial.leadingCoeff_mul, Polynomial.leadingCoeff_mul, (monic_X_pow k).leadingCoeff,
      (hXm1_monic.pow k).leadingCoeff, hP1_lc, hPm1_lc]
  have hAB_ne : A - B ≠ 0 := hAB_eq ▸ mul_ne_zero h.ne_zero hR0
  have hdeg_lt : (A - B).degree < A.degree :=
    Polynomial.degree_sub_lt_left
      (by rw [Polynomial.degree_eq_natDegree hA_ne, Polynomial.degree_eq_natDegree hB_ne,
        hA_deg, hB_deg])
      hA_ne hAB_lc
  have hnat_lt : (A - B).natDegree < k + P.natDegree := by
    rw [Polynomial.degree_eq_natDegree hAB_ne, Polynomial.degree_eq_natDegree hA_ne, hA_deg]
      at hdeg_lt
    exact WithBot.coe_lt_coe.mp hdeg_lt
  have hLHS_deg : (P * multiplierQuot k (-1) P).natDegree =
      P.natDegree + (multiplierQuot k (-1) P).natDegree :=
    Polynomial.natDegree_mul h.ne_zero hR0
  rw [← hAB_eq, hLHS_deg] at hnat_lt
  omega

end Papers.arxiv_2212_01095
