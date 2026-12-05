module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Michael Zieve, "A note on the paper
   arXiv:2112.14547", arXiv:2201.01106, https://arxiv.org/abs/2201.01106. Original paper
   copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.FieldTheory.Finite.PermutationPolynomial

import Mathlib.Data.Nat.Totient

/-!
# Multiplicative Equivalence of Polynomials over Finite Fields

This module formalizes the notion of multiplicative equivalence of univariate polynomials over a
finite field and proves its foundational properties under standard Lean axioms:

1. **Definition and characterizations (`IsMultiplicativelyEquivalent`)**: two polynomials
   $f, g \in K[X]$ are multiplicatively equivalent when
   $f(X) \equiv \alpha g(\beta X^n) \pmod{X^{|K|} - X}$ for units $\alpha, \beta \in K^\times$ and a
   positive integer $n$ coprime to $|K| - 1$. Over a finite field $K$, this divisibility condition
   is equivalent both to pointwise agreement $f(x) = \alpha g(\beta x^n)$ for all $x \in K$ and to
   equality of Euclidean remainders modulo $X^{|K|} - X$.
2. **Equivalence relation structure**: reflexivity over arbitrary commutative rings, symmetry and
   transitivity over arbitrary finite fields (including $\mathbb{F}_2$ where $|K| - 1 = 1$), the
   `Equivalence` proof `equivalence_isMultiplicativelyEquivalent`, and the explicit `Setoid K[X]`
   packaging `multiplicativeEquivalenceSetoid`.
3. **Invariance of the permutation property**: if $f$ and $g$ are multiplicatively equivalent over a
   finite field $K$, then $f$ permutes $K$ if and only if $g$ permutes $K$.
4. **Sparsity (monomial count) bound**: if $f$ and $g$ are multiplicatively equivalent over a finite
   field $K$ and $\deg(f) < |K|$ (or $\mathrm{natDegree}(f) < |K|$), then $f$ has at most as many
   nonzero terms as $g$, i.e., $|\mathrm{supp}(f)| \le |\mathrm{supp}(g)|$.
5. **Concrete witnesses over $\mathbb{Z}/5\mathbb{Z}$**: non-vacuity and strict term-count reduction
   between $2 X$ and $X + X^5$ (demonstrating sharpness of the $\deg(f) < |K|$ hypothesis), together
   with non-equivalence of $X$ and $X^2$.

## Main declarations

- `Papers.arxiv_2201_01106.IsMultiplicativelyEquivalent`: multiplicative equivalence of
  univariate polynomials modulo $X^{|K|} - X$.
- `Papers.arxiv_2201_01106.isMultiplicativelyEquivalent_def`,
  `Papers.arxiv_2201_01106.isMultiplicativelyEquivalent_iff`,
  `Papers.arxiv_2201_01106.isMultiplicativelyEquivalent_iff_eval_eq`,
  `Papers.arxiv_2201_01106.isMultiplicativelyEquivalent_iff_modByMonic_eq`: unfolding, pointwise
  evaluation, and monic remainder characterizations.
- `Papers.arxiv_2201_01106.IsMultiplicativelyEquivalent.of_dvd_sub`,
  `Papers.arxiv_2201_01106.IsMultiplicativelyEquivalent.of_dvd_sub_self`,
  `Papers.arxiv_2201_01106.IsMultiplicativelyEquivalent.of_eval_eq`,
  `Papers.arxiv_2201_01106.IsMultiplicativelyEquivalent.of_eval_eq_comp_X_pow`: convenience
  constructors for unscaled congruences and pointwise identities.
- `Papers.arxiv_2201_01106.IsMultiplicativelyEquivalent.refl`,
  `Papers.arxiv_2201_01106.IsMultiplicativelyEquivalent.symm`,
  `Papers.arxiv_2201_01106.IsMultiplicativelyEquivalent.trans`,
  `Papers.arxiv_2201_01106.equivalence_isMultiplicativelyEquivalent`,
  `Papers.arxiv_2201_01106.multiplicativeEquivalenceSetoid`: equivalence relation API.
- `Papers.arxiv_2201_01106.IsMultiplicativelyEquivalent.isPermutation_iff`: invariance of
  `Polynomial.IsPermutation` under multiplicative equivalence.
- `Papers.arxiv_2201_01106.IsMultiplicativelyEquivalent.card_support_le_of_degree_lt`,
  `Papers.arxiv_2201_01106.IsMultiplicativelyEquivalent.card_support_le_of_natDegree_lt`:
  monomial support cardinality bounds for reduced representatives.
- `Papers.arxiv_2201_01106.isMultiplicativelyEquivalent_two_mul_X_zmod5`,
  `Papers.arxiv_2201_01106.card_support_two_mul_X_lt_X_add_X_pow_five_zmod5`,
  `Papers.arxiv_2201_01106.exists_isMultiplicativelyEquivalent_card_support_gt_zmod5`,
  `Papers.arxiv_2201_01106.not_isMultiplicativelyEquivalent_X_X_sq_zmod5`: concrete witnesses over
  `ZMod 5`.

## Source correspondence

- `main.tex`, Section 1 (lines 109–123):
  - Definition 1.2 (lines 111–113; coprimality $\gcd(n, q - 1) = 1$ formalized as
    `Nat.Coprime n (Nat.card K - 1)`): `IsMultiplicativelyEquivalent`,
    `isMultiplicativelyEquivalent_def`, `isMultiplicativelyEquivalent_iff`,
    `isMultiplicativelyEquivalent_iff_eval_eq`, `isMultiplicativelyEquivalent_iff_modByMonic_eq`.
  - Immediate Property (1) (line 118): `IsMultiplicativelyEquivalent.refl`,
    `IsMultiplicativelyEquivalent.symm`, `IsMultiplicativelyEquivalent.trans`,
    `equivalence_isMultiplicativelyEquivalent`, `multiplicativeEquivalenceSetoid`.
  - Immediate Property (2) (line 119): `IsMultiplicativelyEquivalent.isPermutation_iff`.
  - Immediate Property (3) (line 120):
    `IsMultiplicativelyEquivalent.card_support_le_of_degree_lt`,
    `IsMultiplicativelyEquivalent.card_support_le_of_natDegree_lt`.
-/

public section

open Polynomial

namespace Papers.arxiv_2201_01106

/-! ### Definition and Equivalent Characterizations -/

/-- Two polynomials $f, g \in K[X]$ are *multiplicatively equivalent* if
$f(X) \equiv \alpha g(\beta X^n) \pmod{X^{|K|} - X}$ for some units $\alpha, \beta \in K^\times$ and
some positive integer $n$ coprime to $|K| - 1$. -/
def IsMultiplicativelyEquivalent {K : Type*} [CommRing K] (f g : K[X]) : Prop :=
  ∃ (α β : Kˣ) (n : ℕ), 0 < n ∧ Nat.Coprime n (Nat.card K - 1) ∧
    (X ^ Nat.card K - X : K[X]) ∣ f - C (α : K) * g.comp (C (β : K) * X ^ n)

/-- Definitional unfolding of `IsMultiplicativelyEquivalent`. -/
theorem isMultiplicativelyEquivalent_def {K : Type*} [CommRing K] (f g : K[X]) :
    IsMultiplicativelyEquivalent f g =
      ∃ (α β : Kˣ) (n : ℕ), 0 < n ∧ Nat.Coprime n (Nat.card K - 1) ∧
        (X ^ Nat.card K - X : K[X]) ∣ f - C (α : K) * g.comp (C (β : K) * X ^ n) := by
  rfl

/-- Equivalence characterization of `IsMultiplicativelyEquivalent`. -/
@[simp, grind =]
theorem isMultiplicativelyEquivalent_iff {K : Type*} [CommRing K] {f g : K[X]} :
    IsMultiplicativelyEquivalent f g ↔
      ∃ (α β : Kˣ) (n : ℕ), 0 < n ∧ Nat.Coprime n (Nat.card K - 1) ∧
        (X ^ Nat.card K - X : K[X]) ∣ f - C (α : K) * g.comp (C (β : K) * X ^ n) :=
  Iff.rfl

/-- Convenience constructor for `IsMultiplicativelyEquivalent` with $\alpha = 1$ and $\beta = 1$
when $f(X) \equiv g(X^n) \pmod{X^{|K|} - X}$ for $n > 0$ coprime to $|K| - 1$. -/
theorem IsMultiplicativelyEquivalent.of_dvd_sub {K : Type*} [CommRing K] {f g : K[X]} {n : ℕ}
    (hn : 0 < n) (hcop : Nat.Coprime n (Nat.card K - 1))
    (hdvd : (X ^ Nat.card K - X : K[X]) ∣ f - g.comp (X ^ n)) :
    IsMultiplicativelyEquivalent f g := by
  refine ⟨1, 1, n, hn, hcop, ?_⟩
  simpa using hdvd

/-- Convenience constructor for `IsMultiplicativelyEquivalent` when $f \equiv g \pmod{X^{|K|} - X}$.
-/
theorem IsMultiplicativelyEquivalent.of_dvd_sub_self {K : Type*} [CommRing K] {f g : K[X]}
    (hdvd : (X ^ Nat.card K - X : K[X]) ∣ f - g) :
    IsMultiplicativelyEquivalent f g :=
  IsMultiplicativelyEquivalent.of_dvd_sub Nat.one_pos (Nat.coprime_one_left _) (by simpa using hdvd)

/-- Over a finite field $K$, two polynomials $f, g \in K[X]$ are multiplicatively equivalent if and
only if there exist $\alpha, \beta \in K^\times$ and $n > 0$ with $\gcd(n, |K| - 1) = 1$ such that
$f(x) = \alpha g(\beta x^n)$ for every $x \in K$. -/
theorem isMultiplicativelyEquivalent_iff_eval_eq {K : Type*} [Field K] [Finite K] {f g : K[X]} :
    IsMultiplicativelyEquivalent f g ↔
      ∃ (α β : Kˣ) (n : ℕ), 0 < n ∧ Nat.Coprime n (Nat.card K - 1) ∧
        ∀ x : K, f.eval x = (α : K) * g.eval ((β : K) * x ^ n) := by
  let _ := Fintype.ofFinite K
  rw [isMultiplicativelyEquivalent_iff]
  refine exists_congr fun α ↦ exists_congr fun β ↦ exists_congr fun n ↦
    and_congr_right fun _ ↦ and_congr_right fun _ ↦ ?_
  rw [Nat.card_eq_fintype_card, ← FiniteField.eval_eq_iff_X_pow_card_sub_X_dvd]
  refine forall_congr' fun x ↦ ?_
  simp [eval_comp]

/-- Over a finite field $K$, two polynomials $f, g \in K[X]$ are multiplicatively equivalent if and
only if there exist $\alpha, \beta \in K^\times$ and $n > 0$ with $\gcd(n, |K| - 1) = 1$ such that
$f$ and $\alpha g(\beta X^n)$ have the same monic Euclidean remainder modulo $X^{|K|} - X$. -/
theorem isMultiplicativelyEquivalent_iff_modByMonic_eq {K : Type*} [Field K] [Finite K]
    {f g : K[X]} :
    IsMultiplicativelyEquivalent f g ↔
      ∃ (α β : Kˣ) (n : ℕ), 0 < n ∧ Nat.Coprime n (Nat.card K - 1) ∧
        f %ₘ (X ^ Nat.card K - X) =
          (C (α : K) * g.comp (C (β : K) * X ^ n)) %ₘ (X ^ Nat.card K - X) := by
  let _ := Fintype.ofFinite K
  rw [isMultiplicativelyEquivalent_iff_eval_eq]
  refine exists_congr fun α ↦ exists_congr fun β ↦ exists_congr fun n ↦
    and_congr_right fun _ ↦ and_congr_right fun _ ↦ ?_
  rw [Nat.card_eq_fintype_card, ← FiniteField.eval_eq_iff_modByMonic_eq]
  refine forall_congr' fun x ↦ ?_
  simp [eval_comp]

/-- Over a finite field $K$, two polynomials inducing the same evaluation map $K \to K$ are
multiplicatively equivalent. -/
theorem IsMultiplicativelyEquivalent.of_eval_eq {K : Type*} [Field K] [Finite K] {f g : K[X]}
    (heval : ∀ x : K, f.eval x = g.eval x) :
    IsMultiplicativelyEquivalent f g :=
  isMultiplicativelyEquivalent_iff_eval_eq.mpr
    ⟨1, 1, 1, Nat.one_pos, Nat.coprime_one_left _, fun x ↦ by simpa using heval x⟩

/-- Over a finite field $K$, if $f(x) = g(x^n)$ for all $x \in K$ with $n > 0$ coprime to
$|K| - 1$, then $f$ and $g$ are multiplicatively equivalent. -/
theorem IsMultiplicativelyEquivalent.of_eval_eq_comp_X_pow {K : Type*} [Field K] [Finite K]
    {f g : K[X]} {n : ℕ} (hn : 0 < n) (hcop : Nat.Coprime n (Nat.card K - 1))
    (heval : ∀ x : K, f.eval x = g.eval (x ^ n)) :
    IsMultiplicativelyEquivalent f g :=
  isMultiplicativelyEquivalent_iff_eval_eq.mpr
    ⟨1, 1, n, hn, hcop, fun x ↦ by simpa using heval x⟩

/-! ### Equivalence Relation Structure -/

/-- Multiplicative equivalence of polynomials is reflexive over any commutative ring. -/
theorem IsMultiplicativelyEquivalent.refl {K : Type*} [CommRing K] (f : K[X]) :
    IsMultiplicativelyEquivalent f f :=
  IsMultiplicativelyEquivalent.of_dvd_sub_self (by simp)

/-- Multiplicative equivalence of polynomials is symmetric over any finite field $K$. -/
theorem IsMultiplicativelyEquivalent.symm {K : Type*} [Field K] [Finite K] {f g : K[X]}
    (h : IsMultiplicativelyEquivalent f g) :
    IsMultiplicativelyEquivalent g f := by
  obtain ⟨α, β, n, hn, hcop, heval⟩ := isMultiplicativelyEquivalent_iff_eval_eq.mp h
  let d : ℕ := Nat.card K - 1
  have hq : 1 < Nat.card K := Finite.one_lt_card
  have hd_pos : 0 < d := by omega
  have htot_pos : 0 < d.totient := Nat.totient_pos.mpr hd_pos
  let m : ℕ := n ^ (d.totient - 1)
  have hm_pos : 0 < m := pow_pos hn _
  have hm_cop : Nat.Coprime m d := hcop.pow_left _
  have hmn_eq : m * n = n ^ d.totient := by
    change n ^ (d.totient - 1) * n = n ^ d.totient
    rw [← pow_succ, show d.totient - 1 + 1 = d.totient by omega]
  have hmn_pos : 0 < m * n := Nat.mul_pos hm_pos hn
  have hmod : m * n ≡ 1 [MOD d] := by
    rw [hmn_eq]
    exact Nat.ModEq.pow_totient hcop
  have hdvd : d ∣ m * n - 1 := by
    rw [← Nat.modEq_zero_iff_dvd]
    have hmod' : m * n - 1 + 1 ≡ 0 + 1 [MOD d] := by
      simpa [Nat.sub_add_cancel (show 1 ≤ m * n by omega)] using hmod
    exact Nat.ModEq.add_right_cancel' 1 hmod'
  obtain ⟨t, ht⟩ := hdvd
  have hmn_form : m * n = d * t + 1 := by omega
  have hunit_pow : ∀ u : Kˣ, u ^ (m * n) = u := fun u ↦ by
    have hcard_u : Nat.card Kˣ = d := Nat.card_units K
    rw [hmn_form, pow_add, pow_mul, ← hcard_u, pow_card_eq_one', one_pow, one_mul, pow_one]
  have hval_pow : ∀ y : K, y ^ (m * n) = y := fun y ↦ by
    by_cases hy : y = 0
    · rw [hy, zero_pow hmn_pos.ne']
    · exact congrArg Units.val (hunit_pow (Units.mk0 y hy))
  let α' : Kˣ := α⁻¹
  let β' : Kˣ := β⁻¹ ^ m
  refine isMultiplicativelyEquivalent_iff_eval_eq.mpr ⟨α', β', m, hm_pos, hm_cop, ?_⟩
  intro y
  have hβ : (β : K) * ((β' : K) * y ^ m) ^ n = y := by
    have hβ_unit : β * β' ^ n = 1 := by
      change β * (β⁻¹ ^ m) ^ n = 1
      rw [← pow_mul, hunit_pow, mul_inv_cancel]
    calc (β : K) * ((β' : K) * y ^ m) ^ n
        = ((β * β' ^ n : Kˣ) : K) * y ^ (m * n) := by
            simp [mul_pow, ← pow_mul, mul_assoc]
      _ = y := by rw [hβ_unit, Units.val_one, one_mul, hval_pow]
  calc g.eval y
      = ((α' * α : Kˣ) : K) * g.eval ((β : K) * ((β' : K) * y ^ m) ^ n) := by
          have hα_unit : α' * α = 1 := inv_mul_cancel α
          rw [hα_unit, Units.val_one, one_mul, hβ]
    _ = (α' : K) * f.eval ((β' : K) * y ^ m) := by
          rw [Units.val_mul, mul_assoc, ← heval]

/-- Multiplicative equivalence of polynomials is transitive over any finite field $K$. -/
theorem IsMultiplicativelyEquivalent.trans {K : Type*} [Field K] [Finite K] {f g h : K[X]}
    (hfg : IsMultiplicativelyEquivalent f g) (hgh : IsMultiplicativelyEquivalent g h) :
    IsMultiplicativelyEquivalent f h := by
  obtain ⟨α₁, β₁, n₁, hn₁, hcop₁, heval₁⟩ := isMultiplicativelyEquivalent_iff_eval_eq.mp hfg
  obtain ⟨α₂, β₂, n₂, hn₂, hcop₂, heval₂⟩ := isMultiplicativelyEquivalent_iff_eval_eq.mp hgh
  refine isMultiplicativelyEquivalent_iff_eval_eq.mpr
    ⟨α₁ * α₂, β₂ * β₁ ^ n₂, n₁ * n₂, Nat.mul_pos hn₁ hn₂, hcop₁.mul_left hcop₂, ?_⟩
  intro x
  rw [heval₁, heval₂]
  simp [mul_pow, pow_mul, mul_assoc]

/-- Multiplicative equivalence is an equivalence relation on $K[X]$ over any finite field $K$. -/
theorem equivalence_isMultiplicativelyEquivalent (K : Type*) [Field K] [Finite K] :
    Equivalence (IsMultiplicativelyEquivalent (K := K)) :=
  ⟨IsMultiplicativelyEquivalent.refl,
   IsMultiplicativelyEquivalent.symm,
   IsMultiplicativelyEquivalent.trans⟩

/-- The `Setoid` on $K[X]$ defined by multiplicative equivalence over a finite field $K$. -/
def multiplicativeEquivalenceSetoid (K : Type*) [Field K] [Finite K] : Setoid K[X] where
  r := IsMultiplicativelyEquivalent
  iseqv := equivalence_isMultiplicativelyEquivalent K

/-- The underlying relation of `multiplicativeEquivalenceSetoid K` is
`IsMultiplicativelyEquivalent`. -/
theorem multiplicativeEquivalenceSetoid_r (K : Type*) [Field K] [Finite K] :
    (multiplicativeEquivalenceSetoid K).r = IsMultiplicativelyEquivalent (K := K) := by
  rfl

/-! ### Invariance of Permutation Polynomials -/

private lemma isPermutation_of_isMultiplicativelyEquivalent {K : Type*} [Field K] [Finite K]
    {f g : K[X]} (h : IsMultiplicativelyEquivalent f g) (hg : g.IsPermutation) :
    f.IsPermutation := by
  obtain ⟨α, β, n, hn, hcop, heval⟩ := isMultiplicativelyEquivalent_iff_eval_eq.mp h
  have hpow : (X ^ n : K[X]).IsPermutation :=
    (FiniteField.isPermutation_X_pow_iff hn).mpr hcop
  have hcomp : ((C (α : K) * X).comp (g.comp ((C (β : K) * X).comp (X ^ n)))).IsPermutation :=
    α.isUnit.isPermutation_C_mul_X.comp (hg.comp (β.isUnit.isPermutation_C_mul_X.comp hpow))
  rw [Polynomial.isPermutation_iff] at hcomp ⊢
  have hfn : (fun x : K ↦ f.eval x) =
      (fun x : K ↦ ((C (α : K) * X).comp (g.comp ((C (β : K) * X).comp (X ^ n)))).eval x) := by
    ext x
    simp [heval x, eval_comp]
  rwa [hfn]

/-- If $f, g \in K[X]$ are multiplicatively equivalent over a finite field $K$, then $f$ permutes
$K$ if and only if $g$ permutes $K$. -/
theorem IsMultiplicativelyEquivalent.isPermutation_iff {K : Type*} [Field K] [Finite K]
    {f g : K[X]} (h : IsMultiplicativelyEquivalent f g) :
    f.IsPermutation ↔ g.IsPermutation :=
  ⟨isPermutation_of_isMultiplicativelyEquivalent h.symm,
   isPermutation_of_isMultiplicativelyEquivalent h⟩

/-! ### Support Cardinality (Number of Terms) Bound -/

private def redExp (q m : ℕ) : ℕ :=
  if 1 < q ∧ q ≤ m then redExp q (m - (q - 1)) else m
termination_by m
decreasing_by omega

private lemma monic_X_pow_sub_X {K : Type*} [Field K] {q : ℕ} (hq : 1 < q) :
    (X ^ q - X : K[X]).Monic :=
  monic_X_pow_sub (by simp [hq])

private lemma modByMonic_eq_of_dvd_sub {K : Type*} [Field K] {P a b : K[X]} (hP : P.Monic)
    (hdvd : P ∣ a - b) : a %ₘ P = b %ₘ P := by
  have h0 : (a - b) %ₘ P = 0 := (modByMonic_eq_zero_iff_dvd hP).mpr hdvd
  rw [sub_modByMonic] at h0
  exact sub_eq_zero.mp h0

private lemma X_pow_modByMonic_eq_X_pow_redExp {K : Type*} [Field K] {q : ℕ} (hq : 1 < q) :
    ∀ m : ℕ, (X ^ m : K[X]) %ₘ (X ^ q - X) = X ^ redExp q m := by
  intro m
  induction m using Nat.strong_induction_on with
  | ind m ih =>
    unfold redExp
    by_cases hmq : q ≤ m
    · rw [ite_eq_left ⟨hq, hmq⟩]
      have hlt : m - (q - 1) < m := by omega
      have hdvd : (X ^ q - X : K[X]) ∣ X ^ m - X ^ (m - (q - 1)) := by
        refine ⟨X ^ (m - q), ?_⟩
        have h1 : (X ^ q : K[X]) * X ^ (m - q) = X ^ m := by
          rw [← pow_add, show q + (m - q) = m by omega]
        have h2 : (X : K[X]) * X ^ (m - q) = X ^ (m - (q - 1)) := by
          rw [← pow_succ', show m - q + 1 = m - (q - 1) by omega]
        rw [sub_mul, h1, h2]
      rw [modByMonic_eq_of_dvd_sub (monic_X_pow_sub_X hq) hdvd]
      exact ih (m - (q - 1)) hlt
    · have hnot : ¬ (1 < q ∧ q ≤ m) := fun h ↦ hmq h.2
      rw [ite_eq_right hnot]
      have hdeg : (X ^ m : K[X]).degree < (X ^ q - X : K[X]).degree := by
        rw [degree_X_pow, degree_X_pow_sub_X hq]
        exact WithBot.coe_lt_coe.mpr (Nat.lt_of_not_ge hmq)
      exact (modByMonic_eq_self_iff (monic_X_pow_sub_X hq)).mpr hdeg

private lemma sum_modByMonic {K : Type*} [Field K] {ι : Type*} (s : Finset ι) (F : ι → K[X])
    (P : K[X]) : (∑ j ∈ s, F j) %ₘ P = ∑ j ∈ s, (F j %ₘ P) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, add_modByMonic, ih]

private lemma C_mul_modByMonic_eq {K : Type*} [Field K] (c : K) (a P : K[X]) :
    (C c * a) %ₘ P = C c * (a %ₘ P) := by
  rw [← smul_eq_C_mul, ← smul_eq_C_mul]
  exact smul_modByMonic c a

private lemma coeff_finset_sum {K : Type*} [Semiring K] {ι : Type*} (s : Finset ι) (F : ι → K[X])
    (i : ℕ) : (∑ j ∈ s, F j).coeff i = ∑ j ∈ s, (F j).coeff i := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, coeff_add, ih]

/-- If $f, g \in K[X]$ are multiplicatively equivalent over a finite field $K$ and
$\mathrm{natDegree}(f) < |K|$, then $f$ has at most as many nonzero terms as $g$. -/
theorem IsMultiplicativelyEquivalent.card_support_le_of_natDegree_lt {K : Type*} [Field K]
    [Finite K] {f g : K[X]} (h : IsMultiplicativelyEquivalent f g)
    (hdeg : f.natDegree < Nat.card K) :
    f.support.card ≤ g.support.card := by
  let q : ℕ := Nat.card K
  have hq : 1 < q := Finite.one_lt_card
  have hP : (X ^ q - X : K[X]).Monic := monic_X_pow_sub_X hq
  obtain ⟨α, β, n, -, -, hmod⟩ := isMultiplicativelyEquivalent_iff_modByMonic_eq.mp h
  have hf_deg : f.degree < (X ^ q - X : K[X]).degree := by
    rw [degree_X_pow_sub_X hq]
    exact (degree_le_natDegree.trans_lt (WithBot.coe_lt_coe.mpr hdeg))
  have hf_mod : f %ₘ (X ^ q - X) = f := (modByMonic_eq_self_iff hP).mpr hf_deg
  have hexp : C (α : K) * g.comp (C (β : K) * X ^ n) =
      ∑ j ∈ g.support, C ((α : K) * g.coeff j * (β : K) ^ j) * X ^ (n * j) := by
    conv_lhs => rw [g.as_sum_support_C_mul_X_pow]
    rw [sum_comp, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [mul_comp, C_comp, pow_comp, X_comp, mul_pow, ← C_pow, ← pow_mul]
    simp only [← mul_assoc, ← C_mul]
  have hf_eq : f = ∑ j ∈ g.support,
      C ((α : K) * g.coeff j * (β : K) ^ j) * X ^ redExp q (n * j) := by
    calc f
        = (C (α : K) * g.comp (C (β : K) * X ^ n)) %ₘ (X ^ q - X) := by
            rw [← hf_mod, hmod]
      _ = ∑ j ∈ g.support,
            (C ((α : K) * g.coeff j * (β : K) ^ j) * X ^ (n * j)) %ₘ (X ^ q - X) := by
            rw [hexp, sum_modByMonic]
      _ = ∑ j ∈ g.support,
            C ((α : K) * g.coeff j * (β : K) ^ j) * X ^ redExp q (n * j) := by
            refine Finset.sum_congr rfl fun j _ ↦ ?_
            rw [C_mul_modByMonic_eq, X_pow_modByMonic_eq_X_pow_redExp hq]
  have hsub : f.support ⊆ g.support.image (fun j ↦ redExp q (n * j)) := by
    intro i hi
    rw [mem_support_iff, hf_eq, coeff_finset_sum] at hi
    by_contra hmem
    apply hi
    refine Finset.sum_eq_zero fun j hj ↦ ?_
    have hij : i ≠ redExp q (n * j) := fun heq ↦
      hmem (Finset.mem_image.mpr ⟨j, hj, heq.symm⟩)
    rw [coeff_C_mul, coeff_X_pow, ite_eq_right hij, mul_zero]
  exact (Finset.card_le_card hsub).trans Finset.card_image_le

/-- If $f, g \in K[X]$ are multiplicatively equivalent over a finite field $K$ and
$\deg(f) < |K|$, then $f$ has at most as many nonzero terms as $g$. -/
theorem IsMultiplicativelyEquivalent.card_support_le_of_degree_lt {K : Type*} [Field K] [Finite K]
    {f g : K[X]} (h : IsMultiplicativelyEquivalent f g) (hdeg : f.degree < Nat.card K) :
    f.support.card ≤ g.support.card := by
  rcases eq_or_ne f 0 with rfl | hf
  · simp
  · exact h.card_support_le_of_natDegree_lt ((natDegree_lt_iff_degree_lt hf).mpr hdeg)

/-! ### Concrete Witnesses over `ZMod 5` -/

/-- Over `ZMod 5`, $2 X$ is multiplicatively equivalent to $X + X^5$. -/
theorem isMultiplicativelyEquivalent_two_mul_X_zmod5 :
    IsMultiplicativelyEquivalent (2 * X : (ZMod 5)[X]) (X + X ^ 5) := by
  apply IsMultiplicativelyEquivalent.of_dvd_sub_self
  rw [Nat.card_eq_fintype_card, ZMod.card 5]
  refine ⟨-1, ?_⟩
  ring

/-- Over `ZMod 5`, $2 X$ has strictly fewer nonzero terms than $X + X^5$ ($1 < 2$). -/
theorem card_support_two_mul_X_lt_X_add_X_pow_five_zmod5 :
    (2 * X : (ZMod 5)[X]).support.card < (X + X ^ 5 : (ZMod 5)[X]).support.card := by
  have h2ne0 : (1 + 1 : ZMod 5) ≠ 0 := by decide
  have : Fact (Nat.Prime 5) := ⟨by decide⟩
  have h2X : (2 * X : (ZMod 5)[X]).support = {1} := by
    ext i
    simp only [mem_support_iff, Finset.mem_singleton]
    rw [two_mul, coeff_add, coeff_X]
    rcases eq_or_ne i 1 with rfl | hi1
    · simp [h2ne0]
    · simp [Ne.symm hi1, hi1]
  have hX5 : (X + X ^ 5 : (ZMod 5)[X]).support = {1, 5} := by
    ext i
    simp only [mem_support_iff, coeff_add, coeff_X, coeff_X_pow, Finset.mem_insert,
      Finset.mem_singleton]
    rcases eq_or_ne i 1 with rfl | hi1
    · simp
    · rcases eq_or_ne i 5 with rfl | hi5
      · simp
      · simp [hi1, hi5, Ne.symm hi1]
  rw [h2X, hX5]
  decide

/-- Sharpness of the degree hypothesis $\deg(f) < |K|$ in
`IsMultiplicativelyEquivalent.card_support_le_of_degree_lt`: over `ZMod 5`, $X + X^5$ and $2 X$
are multiplicatively equivalent, yet $X + X^5$ has strictly more nonzero terms than $2 X$. -/
theorem exists_isMultiplicativelyEquivalent_card_support_gt_zmod5 :
    ∃ f g : (ZMod 5)[X], IsMultiplicativelyEquivalent f g ∧ g.support.card < f.support.card := by
  have : Fact (Nat.Prime 5) := ⟨by decide⟩
  exact ⟨X + X ^ 5, 2 * X, isMultiplicativelyEquivalent_two_mul_X_zmod5.symm,
    card_support_two_mul_X_lt_X_add_X_pow_five_zmod5⟩

/-- Over `ZMod 5`, $X$ and $X^2$ are not multiplicatively equivalent because $X$ permutes `ZMod 5`
whereas $X^2$ does not. -/
theorem not_isMultiplicativelyEquivalent_X_X_sq_zmod5 :
    ¬ IsMultiplicativelyEquivalent (X : (ZMod 5)[X]) (X ^ 2) := by
  have : Fact (Nat.Prime 5) := ⟨by decide⟩
  intro h
  have hsq : (X ^ 2 : (ZMod 5)[X]).IsPermutation :=
    (h.isPermutation_iff).mp Polynomial.isPermutation_X
  have hcop : Nat.Coprime 2 (Nat.card (ZMod 5) - 1) :=
    (FiniteField.isPermutation_X_pow_iff two_pos).mp hsq
  rw [Nat.card_eq_fintype_card, ZMod.card 5] at hcop
  exact absurd hcop (by decide)

end Papers.arxiv_2201_01106
