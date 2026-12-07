module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yuchen Ding, "On a problem of Romanoff
   type", arXiv:2201.12783, https://arxiv.org/abs/2201.12783, DOI:
   https://doi.org/10.4064/aa220207-14-6. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.NumberTheory.EulerProduct.MeisselMertens
public import Mathlib.Data.Nat.MaxPrimeFac
public import Mathlib.NumberTheory.ArithmeticFunction.Moebius
public import Papers.arxiv_2201_12783.Defs
public import Papers.arxiv_2201_12783.OrderSeries
public import Papers.arxiv_2201_12783.ShiftedPrimeSieve

import PaperLib.NumberTheory.SmoothNumbers.DivisorTotient
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Data.Finset.NatDivisors
import Mathlib.Data.Nat.Squarefree
import Mathlib.NumberTheory.Chebyshev
import Papers.arxiv_2201_12783.SquareCongruenceBounds

/-!
# Second-Moment Singular-Series Estimate for Romanoff-Type Representations

Establishes under standard Lean axioms the linear upper bound
$$\sum_{1 \le n \le \lfloor x \rfloor_+} r_g(n)^2 \ll_g x$$
for every integer base $g \ge 2$ (and in particular $r(n) = r_2(n)$), formalizing every analytic
and arithmetic step of Section 3 of Yuchen Ding, *On a problem of Romanoff type*
(`arXiv:2201.12783v3`, `main.tex`):

- Diagonal and off-diagonal quadruple decomposition and the Chebyshev linear bound
  for the diagonal contribution.
- Magnitude bound $|g^{m_1^2} + g^{m_2^2} - g^{k_1^2} - g^{k_2^2}| < 2 x$, factorization of the
  singular Euler product into primes dividing $g$, small coprime primes $p < \log x$, and large
  primes $p \ge \log x$, and the $O(1)$ large-prime product bound.
- Exact squarefree smooth divisor identity with `ArithmeticFunction.moebius` and `Nat.maxPrimeFac`.
- Multiplicative-order congruence fiber reduction, low-order block
  bound, high-order short-interval bound, and decomposition into $S_1(x)$ and
  $S_2(x)$.
- Uniform Erdős–Turán bound on $S_1(x)$ and Mertens logarithmic
  bound $S_2(x) \ll \log \log x$,
  yielding the off-diagonal singular-series bounds and the linear
  second-moment theorem.

## Main declarations

- Quadruple boxes and smooth moduli: `expCutoffGen`, `expCutoff`, `quadBoxGen`,
  `offDiagQuadBoxGen`, `offDiagQuadBox`, `smoothCoprimeModuli`, `smoothOddModuli`,
  `lowOrderModSumGen`, `lowOrderModSum`, `highOrderSmoothSumGen`, `highOrderSmoothSum`.
- Diagonal and sieve reduction: `card_diag_quadBoxGen_le`,
  `sum_sq_repCountGen_le_diag_add_offDiag`, `exists_diag_quadBoxGen_mul_primeCounting_le`.
- Prime-factor splitting and smooth divisor identity: `expQuadDiffGen_natAbs_lt_two_mul`,
  `prod_primeFactors_ge_log_le`, `sum_offDiagQuadBoxGen_prod_eq_sum_smoothCoprimeModuli`,
  `sum_offDiagQuadBox_prod_eq_sum_smoothOddModuli`.
- Erdős–Turán and Mertens bounds: `lowOrderModSum_le_tsum`, `log_one_add_inv_lt_inv`,
  `abs_sum_primes_lt_log_inv_sub_log_log_log_sub_meisselMertens_le`,
  `prod_odd_primes_lt_log_one_add_inv_le`.
- Second-moment theorems: `exists_sum_sq_repCountGen_le`, `exists_sum_sq_repCount_le`.

## Source correspondence

Supports `main.tex` (`arXiv:2201.12783v3`, Section 3, lines 225–308):
- , : `sum_sq_repCountGen_le_diag_add_offDiag`,
  `sum_sq_repCount_le_diag_add_offDiag_odd`, `exists_diag_quadBoxGen_mul_primeCounting_le`,
  `exists_diag_quadBox_mul_primeCounting_le`.
- , , : `prod_coprime_primeFactors_split_log`,
  `prod_odd_primeFactors_split_log`, `card_primeFactors_ge_log_le`, `prod_primeFactors_ge_log_le`,
  `exists_sum_offDiagQuadBoxGen_small_coprime_prod_le`,
  `exists_sum_offDiagQuadBox_small_odd_prod_le`.
- : `sum_offDiagQuadBoxGen_prod_eq_sum_smoothCoprimeModuli`,
  `sum_offDiagQuadBox_prod_eq_sum_smoothOddModuli`.
- –: `dvd_expQuadDiffGen_iff_pow_modEq`,
  `dvd_expQuadDiffGen_iff_sq_modEq_mulOrderMod`,
  `card_Icc_one_dvd_expQuadDiffGen_le_of_mulOrderMod_le`,
  `sum_smoothCoprimeModuli_card_dvd_le`, `sum_smoothOddModuli_card_dvd_le`.
- –, : `lowOrderModSum_le_tsum`,
  `highOrderSmoothSum_lt_sum_smoothOddModuli`, `sum_smoothOddModuli_le_prod_odd_primes`,
  `log_one_add_inv_lt_inv`, `abs_sum_primes_lt_log_inv_sub_log_log_log_sub_meisselMertens_le`,
  `prod_odd_primes_lt_log_one_add_inv_le`, `exists_sum_offDiagQuadBox_prod_le`,
  `exists_sum_sq_repCountGen_le`, `exists_sum_sq_repCount_le`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2201_12783

open Finset Filter

private lemma expQuadDiff_eq_gen (m₁ m₂ k₁ k₂ : ℕ) :
    expQuadDiff m₁ m₂ k₁ k₂ = expQuadDiffGen 2 m₁ m₂ k₁ k₂ := by
  rw [expQuadDiff_def, expQuadDiffGen_def]; push_cast; rfl

private lemma prod_one_add_inv_subset {A B : Finset ℕ} (hsub : A ⊆ B) :
    (∏ p ∈ A, (1 + (p : ℝ)⁻¹)) ≤ ∏ p ∈ B, (1 + (p : ℝ)⁻¹) := by
  classical
  rw [← Finset.prod_sdiff hsub]
  have h1 : 1 ≤ ∏ p ∈ B \ A, (1 + (p : ℝ)⁻¹) :=
    Finset.prod_induction _ (1 ≤ ·) (fun _ _ ↦ one_le_mul_of_one_le_of_one_le) le_rfl
      fun _ _ ↦ le_add_of_nonneg_right (by positivity)
  nlinarith [Finset.prod_nonneg (s := A) fun p (_ : p ∈ A) ↦ (by positivity : 0 ≤ 1 + (p : ℝ)⁻¹)]

private lemma primeFactors_prod_primes {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime) :
    (∏ p ∈ P, p).primeFactors = P := by
  classical
  induction P using Finset.cons_induction with
  | empty => simp
  | cons p s hp ih =>
    have hp_prime : p.Prime := hP p (Finset.mem_cons_self p s)
    have hs_prime : ∀ q ∈ s, q.Prime := fun q hq ↦ hP q (Finset.mem_cons_of_mem hq)
    have hs_ne : (∏ q ∈ s, q) ≠ 0 := (Finset.prod_pos fun q hq ↦ (hs_prime q hq).pos).ne'
    rw [Finset.prod_cons, Nat.primeFactors_mul hp_prime.ne_zero hs_ne,
      hp_prime.primeFactors, ih hs_prime, Finset.cons_eq_insert, Finset.singleton_union]

private lemma moebius_sq_cast_real (d : ℕ) :
    (ArithmeticFunction.moebius d : ℝ) ^ 2 = if Squarefree d then 1 else 0 := by
  have h := congr_arg (Int.cast : ℤ → ℝ) (ArithmeticFunction.moebius_sq (n := d))
  push_cast at h; simpa using h

private lemma pos_of_coprime_ge_two {g d : ℕ} (hg : 2 ≤ g) (hcop : Nat.Coprime d g) : 1 ≤ d := by
  rcases eq_or_ne d 0 with rfl | hd0
  · rw [Nat.Coprime, Nat.gcd_zero_left] at hcop; exact absurd (hcop ▸ hg) (by decide)
  · exact Nat.pos_of_ne_zero hd0

private lemma prime_not_dvd_two_iff {p : ℕ} (hp : p.Prime) : ¬ p ∣ 2 ↔ 2 < p :=
  ⟨fun hndiv ↦ lt_of_le_of_ne hp.two_le fun heq ↦ hndiv (heq ▸ dvd_refl 2),
    fun h2 hdiv ↦ not_lt_of_ge (Nat.le_of_dvd two_pos hdiv) h2⟩

/-! ### Exponent Boxes and Smooth Moduli -/

/-- Upper integer cutoff $\lfloor \sqrt{\log x / \log g} \rfloor_+$ for exponent parameters in
base $g$. -/
noncomputable def expCutoffGen (g : ℕ) (x : ℝ) : ℕ :=
  ⌊Real.sqrt (Real.log x / Real.log g)⌋₊

/-- Unapplied definitional unfolding of `expCutoffGen`. -/
theorem expCutoffGen_def (g : ℕ) (x : ℝ) :
    expCutoffGen g x = ⌊Real.sqrt (Real.log x / Real.log g)⌋₊ := by rfl

/-- Base-$2$ exponent cutoff $\lfloor \sqrt{\log x / \log 2} \rfloor_+$. -/
noncomputable def expCutoff (x : ℝ) : ℕ := expCutoffGen 2 x

/-- Unapplied definitional unfolding of `expCutoff`. -/
theorem expCutoff_def (x : ℝ) : expCutoff x = ⌊Real.sqrt (Real.log x / Real.log 2)⌋₊ := by
  simp [expCutoff, expCutoffGen_def]

/-- Four-dimensional box $[0, \lfloor \sqrt{\log x / \log g} \rfloor_+]^4$ of exponent quadruples
$((m_1, m_2), (k_1, k_2))$. -/
noncomputable def quadBoxGen (g : ℕ) (x : ℝ) : Finset ((ℕ × ℕ) × (ℕ × ℕ)) :=
  (Finset.Icc 0 (expCutoffGen g x) ×ˢ Finset.Icc 0 (expCutoffGen g x)) ×ˢ
    (Finset.Icc 0 (expCutoffGen g x) ×ˢ Finset.Icc 0 (expCutoffGen g x))

/-- Unapplied definitional unfolding of `quadBoxGen`. -/
theorem quadBoxGen_def (g : ℕ) (x : ℝ) :
    quadBoxGen g x =
      (Finset.Icc 0 (expCutoffGen g x) ×ˢ Finset.Icc 0 (expCutoffGen g x)) ×ˢ
        (Finset.Icc 0 (expCutoffGen g x) ×ˢ Finset.Icc 0 (expCutoffGen g x)) := by rfl

/-- Membership characterization for `quadBoxGen`. -/
@[simp]
theorem mem_quadBoxGen_iff {g : ℕ} {x : ℝ} {mk : (ℕ × ℕ) × (ℕ × ℕ)} :
    mk ∈ quadBoxGen g x ↔
      mk.1.1 ≤ expCutoffGen g x ∧ mk.1.2 ≤ expCutoffGen g x ∧
        mk.2.1 ≤ expCutoffGen g x ∧ mk.2.2 ≤ expCutoffGen g x := by
  simp only [quadBoxGen_def, Finset.mem_product, Finset.mem_Icc, zero_le, true_and, and_assoc]

/-- Off-diagonal subset of `quadBoxGen g x` where
$g^{m_1^2} + g^{m_2^2} - g^{k_1^2} - g^{k_2^2} \ne 0$. -/
noncomputable def offDiagQuadBoxGen (g : ℕ) (x : ℝ) : Finset ((ℕ × ℕ) × (ℕ × ℕ)) :=
  (quadBoxGen g x).filter fun mk ↦ expQuadDiffGen g mk.1.1 mk.1.2 mk.2.1 mk.2.2 ≠ 0

/-- Unapplied definitional unfolding of `offDiagQuadBoxGen`. -/
theorem offDiagQuadBoxGen_def (g : ℕ) (x : ℝ) :
    offDiagQuadBoxGen g x =
      (quadBoxGen g x).filter fun mk ↦ expQuadDiffGen g mk.1.1 mk.1.2 mk.2.1 mk.2.2 ≠ 0 := by rfl

/-- Membership characterization for `offDiagQuadBoxGen`. -/
@[simp]
theorem mem_offDiagQuadBoxGen_iff {g : ℕ} {x : ℝ} {mk : (ℕ × ℕ) × (ℕ × ℕ)} :
    mk ∈ offDiagQuadBoxGen g x ↔
      mk ∈ quadBoxGen g x ∧ expQuadDiffGen g mk.1.1 mk.1.2 mk.2.1 mk.2.2 ≠ 0 := by
  rw [offDiagQuadBoxGen_def, Finset.mem_filter]

/-- Base-$2$ off-diagonal quadruple box. -/
noncomputable def offDiagQuadBox (x : ℝ) : Finset ((ℕ × ℕ) × (ℕ × ℕ)) := offDiagQuadBoxGen 2 x

/-- Unapplied definitional unfolding of `offDiagQuadBox`. -/
theorem offDiagQuadBox_def (x : ℝ) : offDiagQuadBox x = offDiagQuadBoxGen 2 x := by rfl

/-- Finite set of $(\log x)$-smooth positive integers $d < 2 x$ coprime to $g$. -/
noncomputable def smoothCoprimeModuli (g : ℕ) (x : ℝ) : Finset ℕ :=
  (Finset.range ⌈2 * x⌉₊).filter fun d : ℕ ↦ Nat.Coprime d g ∧ (d.maxPrimeFac : ℝ) < Real.log x

/-- Unapplied definitional unfolding of `smoothCoprimeModuli`. -/
theorem smoothCoprimeModuli_def (g : ℕ) (x : ℝ) :
    smoothCoprimeModuli g x =
      (Finset.range ⌈2 * x⌉₊).filter fun d : ℕ ↦
        Nat.Coprime d g ∧ (d.maxPrimeFac : ℝ) < Real.log x := by rfl

/-- Membership characterization for `smoothCoprimeModuli`. -/
@[simp]
theorem mem_smoothCoprimeModuli_iff {g d : ℕ} {x : ℝ} :
    d ∈ smoothCoprimeModuli g x ↔
      d < ⌈2 * x⌉₊ ∧ Nat.Coprime d g ∧ (d.maxPrimeFac : ℝ) < Real.log x := by
  simp [smoothCoprimeModuli_def]

/-- Finite set of odd $(\log x)$-smooth integers $d < 2 x$. -/
noncomputable def smoothOddModuli (x : ℝ) : Finset ℕ :=
  (Finset.range ⌈2 * x⌉₊).filter fun d : ℕ ↦ ¬ 2 ∣ d ∧ (d.maxPrimeFac : ℝ) < Real.log x

/-- Unapplied definitional unfolding of `smoothOddModuli`. -/
theorem smoothOddModuli_def (x : ℝ) :
    smoothOddModuli x =
      (Finset.range ⌈2 * x⌉₊).filter fun d : ℕ ↦ ¬ 2 ∣ d ∧ (d.maxPrimeFac : ℝ) < Real.log x := by
  rfl

/-- Agreement between `smoothOddModuli` and `smoothCoprimeModuli 2`. -/
theorem smoothOddModuli_eq_smoothCoprimeModuli_two (x : ℝ) :
    smoothOddModuli x = smoothCoprimeModuli 2 x := by
  ext d
  simp only [smoothOddModuli_def, smoothCoprimeModuli_def, Finset.mem_filter]
  rw [Nat.coprime_comm, Nat.Prime.coprime_iff_not_dvd Nat.prime_two]

/-! ### Diagonal and Off-Diagonal Sieve Decomposition -/

/-- Prime pairs $(p, q) \in [1, N]^2$ with $q - p = 0$ correspond bijectively to primes
$p \le N$. -/
theorem card_primesLE_product_sub_eq_zero (N : ℕ) :
    (((Nat.primesLE N ×ˢ Nat.primesLE N).filter
      fun pq : ℕ × ℕ ↦ (pq.2 : ℤ) - pq.1 = 0).card) = Nat.primeCounting N := by
  rw [← Nat.primesLE_card_eq_primeCounting]
  refine Finset.card_bij (fun pq _ ↦ pq.1) (fun pq hpq ↦ (Finset.mem_product.mp
    (Finset.mem_filter.mp hpq).1).1) (fun a ha b hb heq ↦ ?_) fun p hp ↦ ?_
  · have ha0 := (Finset.mem_filter.mp ha).2
    have hb0 := (Finset.mem_filter.mp hb).2
    exact Prod.ext heq (by omega)
  · exact ⟨(p, p), Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hp, hp⟩, sub_self _⟩, rfl⟩

/-- Prime pairs in `Nat.primesLE ⌊x⌋₊ ×ˢ Nat.primesLE ⌊x⌋₊` with difference $h$ coincide in count
with `shiftedPrimePairCount x h`. -/
theorem card_primesLE_product_sub_eq_shiftedPrimePairCount (x : ℝ) (h : ℤ) :
    (((Nat.primesLE ⌊x⌋₊ ×ˢ Nat.primesLE ⌊x⌋₊).filter
      fun pq : ℕ × ℕ ↦ (pq.2 : ℤ) - pq.1 = h).card) = shiftedPrimePairCount x h := by
  rw [shiftedPrimePairCount_def]; congr 1; ext ⟨p, q⟩
  simp only [Finset.mem_filter, Finset.mem_product, Nat.mem_primesLE, Finset.mem_Icc]
  exact ⟨fun ⟨⟨⟨hp1, hp2⟩, ⟨hq1, hq2⟩⟩, hsub⟩ ↦ ⟨⟨⟨hp2.pos, hp1⟩, ⟨hq2.pos, hq1⟩⟩, hp2, hq2, hsub⟩,
    fun ⟨⟨⟨_, hp1⟩, ⟨_, hq1⟩⟩, hp2, hq2, hsub⟩ ↦ ⟨⟨⟨hp1, hp2⟩, ⟨hq1, hq2⟩⟩, hsub⟩⟩

/-- For $g \ge 2$, the number of diagonal quadruples in `quadBoxGen g x` with
`expQuadDiffGen g m₁ m₂ k₁ k₂ = 0` is at most
$2 (\lfloor \sqrt{\log x / \log g} \rfloor_+ + 1)^2$. -/
theorem card_diag_quadBoxGen_le {g : ℕ} (hg : 2 ≤ g) (x : ℝ) :
    ((quadBoxGen g x).filter
      fun mk ↦ expQuadDiffGen g mk.1.1 mk.1.2 mk.2.1 mk.2.2 = 0).card ≤
      2 * (expCutoffGen g x + 1) ^ 2 := by
  let S := Finset.Icc 0 (expCutoffGen g x) ×ˢ Finset.Icc 0 (expCutoffGen g x)
  let D₁ := S.image fun m : ℕ × ℕ ↦ (m, m)
  let D₂ := S.image fun m : ℕ × ℕ ↦ (m, m.swap)
  have hsub : ((quadBoxGen g x).filter
      fun mk ↦ expQuadDiffGen g mk.1.1 mk.1.2 mk.2.1 mk.2.2 = 0) ⊆ D₁ ∪ D₂ := by
    rintro ⟨⟨m₁, m₂⟩, ⟨k₁, k₂⟩⟩ hmem
    rcases Finset.mem_filter.mp hmem with ⟨hbox, hzero⟩
    rcases mem_quadBoxGen_iff.mp hbox with ⟨hm₁, hm₂, _, _⟩
    dsimp only at hm₁ hm₂ hzero
    have hmS : (m₁, m₂) ∈ S := Finset.mem_product.mpr
      ⟨Finset.mem_Icc.mpr ⟨Nat.zero_le _, hm₁⟩, Finset.mem_Icc.mpr ⟨Nat.zero_le _, hm₂⟩⟩
    rcases (expQuadDiffGen_eq_zero_iff hg).mp hzero with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact Finset.mem_union.mpr (Or.inl (Finset.mem_image.mpr ⟨(m₁, m₂), hmS, rfl⟩))
    · exact Finset.mem_union.mpr (Or.inr (Finset.mem_image.mpr ⟨(m₁, m₂), hmS, rfl⟩))
  have hS_card : S.card = (expCutoffGen g x + 1) ^ 2 := by simp [S, Nat.card_Icc, sq]
  exact (Finset.card_le_card hsub).trans <| (Finset.card_union_le D₁ D₂).trans <|
    (add_le_add Finset.card_image_le Finset.card_image_le).trans_eq (by rw [hS_card, two_mul])

private lemma sum_sq_repCountGen_le_diag_add_shifted {g : ℕ} (hg : 2 ≤ g) {x : ℝ} (hx : 1 ≤ x) :
    (∑ n ∈ Finset.Icc 1 ⌊x⌋₊, (repCountGen g n : ℝ) ^ 2) ≤
      (2 * (expCutoffGen g x + 1) ^ 2 : ℝ) * (Nat.primeCounting ⌊x⌋₊ : ℝ) +
        ∑ mk ∈ offDiagQuadBoxGen g x,
          (shiftedPrimePairCount x (expQuadDiffGen g mk.1.1 mk.1.2 mk.2.1 mk.2.2) : ℝ) := by
  have hquad := sum_sq_repCountGen_le_quadruples hg hx
  dsimp only at hquad
  rw [← expCutoffGen_def, ← quadBoxGen_def] at hquad
  have hcast : (∑ n ∈ Finset.Icc 1 ⌊x⌋₊, (repCountGen g n : ℝ) ^ 2) ≤
      ∑ mk ∈ quadBoxGen g x, ((((Nat.primesLE ⌊x⌋₊ ×ˢ Nat.primesLE ⌊x⌋₊).filter
        fun pq : ℕ × ℕ ↦ (pq.2 : ℤ) - pq.1 =
          expQuadDiffGen g mk.1.1 mk.1.2 mk.2.1 mk.2.2).card : ℕ) : ℝ) := by exact_mod_cast hquad
  rw [← Finset.sum_filter_add_sum_filter_not (quadBoxGen g x)
    (fun mk ↦ expQuadDiffGen g mk.1.1 mk.1.2 mk.2.1 mk.2.2 = 0)] at hcast
  refine hcast.trans (add_le_add ?_ ?_)
  · have hdiag_eq : ∑ mk ∈ (quadBoxGen g x).filter
        (fun mk ↦ expQuadDiffGen g mk.1.1 mk.1.2 mk.2.1 mk.2.2 = 0),
        ((((Nat.primesLE ⌊x⌋₊ ×ˢ Nat.primesLE ⌊x⌋₊).filter fun pq : ℕ × ℕ ↦ (pq.2 : ℤ) - pq.1 =
          expQuadDiffGen g mk.1.1 mk.1.2 mk.2.1 mk.2.2).card : ℕ) : ℝ) =
        (((quadBoxGen g x).filter
          fun mk ↦ expQuadDiffGen g mk.1.1 mk.1.2 mk.2.1 mk.2.2 = 0).card : ℝ) *
          (Nat.primeCounting ⌊x⌋₊ : ℝ) := by
      refine (Finset.sum_congr rfl fun mk hmk ↦ ?_).trans (by rw [Finset.sum_const, nsmul_eq_mul])
      rw [(Finset.mem_filter.mp hmk).2, card_primesLE_product_sub_eq_zero]
    rw [hdiag_eq]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast card_diag_quadBoxGen_le hg x)
      (Nat.cast_nonneg _)
  · rw [← offDiagQuadBoxGen_def]
    exact (Finset.sum_congr rfl fun mk _ ↦ by
      rw [card_primesLE_product_sub_eq_shiftedPrimePairCount]).le

/-- Decomposition of the second moment into diagonal prime counts and off-diagonal Selberg-sieved
singular products for $g \ge 2$ and $x \ge 3$. -/
theorem sum_sq_repCountGen_le_diag_add_offDiag {g : ℕ} (hg : 2 ≤ g) {x : ℝ} (hx : 3 ≤ x) :
    (∑ n ∈ Finset.Icc 1 ⌊x⌋₊, (repCountGen g n : ℝ) ^ 2) ≤
      (2 * (expCutoffGen g x + 1) ^ 2 : ℝ) * (Nat.primeCounting ⌊x⌋₊ : ℝ) +
        (2 : ℝ) ^ 12 * (x / (Real.log x) ^ 2) *
          ∑ mk ∈ offDiagQuadBoxGen g x,
            ∏ p ∈ (expQuadDiffGen g mk.1.1 mk.1.2 mk.2.1 mk.2.2).natAbs.primeFactors,
              (1 + (p : ℝ)⁻¹) := by
  refine (sum_sq_repCountGen_le_diag_add_shifted hg (by linarith)).trans (add_le_add le_rfl ?_)
  rw [Finset.mul_sum]
  exact Finset.sum_le_sum fun mk hmk ↦
    shiftedPrimePairCount_le (mem_offDiagQuadBoxGen_iff.mp hmk).2 hx

/-- Base-$2$ decomposition of the second moment with odd-prime singular products. -/
theorem sum_sq_repCount_le_diag_add_offDiag_odd {x : ℝ} (hx : 3 ≤ x) :
    (∑ n ∈ Finset.Icc 1 ⌊x⌋₊, (repCount n : ℝ) ^ 2) ≤
      (2 * (expCutoff x + 1) ^ 2 : ℝ) * (Nat.primeCounting ⌊x⌋₊ : ℝ) +
        (2 : ℝ) ^ 12 * (x / (Real.log x) ^ 2) *
          ∑ mk ∈ offDiagQuadBox x,
            ∏ p ∈ ((expQuadDiff mk.1.1 mk.1.2 mk.2.1 mk.2.2).natAbs.primeFactors.filter
              fun p : ℕ ↦ 2 < p), (1 + (p : ℝ)⁻¹) := by
  simp_rw [repCount_def, expCutoff, offDiagQuadBox_def, expQuadDiff_eq_gen]
  refine (sum_sq_repCountGen_le_diag_add_shifted (le_refl 2) (by linarith)).trans
    (add_le_add le_rfl ?_)
  rw [Finset.mul_sum]
  exact Finset.sum_le_sum fun mk hmk ↦
    shiftedPrimePairCount_le_odd (mem_offDiagQuadBoxGen_iff.mp hmk).2 hx

/-- Chebyshev linear upper bound on the diagonal quadruple contribution for $g \ge 2$. -/
theorem exists_diag_quadBoxGen_mul_primeCounting_le {g : ℕ} (hg : 2 ≤ g) :
    ∃ C > 0, ∀ᶠ x : ℝ in Filter.atTop,
      (2 * (expCutoffGen g x + 1) ^ 2 : ℝ) * (Nat.primeCounting ⌊x⌋₊ : ℝ) ≤ C * x := by
  have hlogg_pos : 0 < Real.log (g : ℝ) := Real.log_pos (by exact_mod_cast hg)
  refine ⟨32 / Real.log (g : ℝ), by positivity, ?_⟩
  filter_upwards [Chebyshev.eventually_primeCounting_le (ε := 1) zero_lt_one,
    eventually_ge_atTop (max 3 (g : ℝ))] with x hpi hx
  have hx3 : 3 ≤ x := (le_max_left 3 (g : ℝ)).trans hx
  have hxg : (g : ℝ) ≤ x := (le_max_right 3 (g : ℝ)).trans hx
  have hlogx_pos : 0 < Real.log x := Real.log_pos (by linarith)
  set s := Real.sqrt (Real.log x / Real.log (g : ℝ))
  have hs_ge_one : 1 ≤ s :=
    Real.one_le_sqrt.mpr ((one_le_div hlogg_pos).mpr (Real.log_le_log (by positivity) hxg))
  have hM_le : (expCutoffGen g x : ℝ) ≤ s := Nat.floor_le (Real.sqrt_nonneg _)
  have hM1_sq : ((expCutoffGen g x : ℝ) + 1) ^ 2 ≤ 4 * (Real.log x / Real.log (g : ℝ)) := by
    calc ((expCutoffGen g x : ℝ) + 1) ^ 2
        ≤ (2 * s) ^ 2 := pow_le_pow_left₀ (by positivity) (by linarith) 2
      _ = 4 * (Real.log x / Real.log (g : ℝ)) := by
          rw [mul_pow, Real.sq_sqrt (div_nonneg hlogx_pos.le hlogg_pos.le)]; ring
  have hlog4 : Real.log 4 + 1 ≤ 4 := by
    have : Real.log 4 = 2 * Real.log 2 := by
      rw [show (4 : ℝ) = (2 : ℝ) ^ (2 : ℕ) by norm_num, Real.log_pow]; norm_num
    linarith [Real.log_two_lt_d9]
  calc (2 * (expCutoffGen g x + 1) ^ 2 : ℝ) * (Nat.primeCounting ⌊x⌋₊ : ℝ)
      ≤ (2 * (4 * (Real.log x / Real.log (g : ℝ)))) * (4 * x / Real.log x) :=
        mul_le_mul (by linarith) (hpi.trans (by gcongr)) (Nat.cast_nonneg _) (by positivity)
    _ = 32 / Real.log (g : ℝ) * x := by field_simp [hlogx_pos.ne', hlogg_pos.ne']; ring

/-- Base-$2$ diagonal quadruple linear upper bound. -/
theorem exists_diag_quadBox_mul_primeCounting_le :
    ∃ C > 0, ∀ᶠ x : ℝ in Filter.atTop,
      (2 * (expCutoff x + 1) ^ 2 : ℝ) * (Nat.primeCounting ⌊x⌋₊ : ℝ) ≤ C * x :=
  exists_diag_quadBoxGen_mul_primeCounting_le (le_refl 2)

/-! ### Exponent-Difference Magnitude and Large-Prime Product Bound -/

/-- For $g \ge 2$, $x \ge 1$, and $m \le \lfloor \sqrt{\log x / \log g} \rfloor_+$, we have
$g^{m^2} \le x$. -/
theorem pow_sq_le_of_le_expCutoffGen {g m : ℕ} (hg : 2 ≤ g) {x : ℝ} (hx : 1 ≤ x)
    (hm : m ≤ expCutoffGen g x) :
    ((g ^ (m ^ 2) : ℕ) : ℝ) ≤ x := by
  have hx_pos : 0 < x := by linarith
  have hlogg_pos : 0 < Real.log (g : ℝ) := Real.log_pos (by exact_mod_cast hg)
  have hg_pos : (0 : ℝ) < g := by exact_mod_cast (by omega : 0 < g)
  have hm_real : (m : ℝ) ≤ Real.sqrt (Real.log x / Real.log (g : ℝ)) :=
    (Nat.cast_le.mpr hm).trans (Nat.floor_le (Real.sqrt_nonneg _))
  have hsq : (m : ℝ) ^ 2 ≤ Real.log x / Real.log (g : ℝ) :=
    (pow_le_pow_left₀ (Nat.cast_nonneg m) hm_real 2).trans_eq
      (Real.sq_sqrt (div_nonneg (Real.log_nonneg hx) hlogg_pos.le))
  have hmul : ((m ^ 2 : ℕ) : ℝ) * Real.log (g : ℝ) ≤ Real.log x := by
    simpa [Nat.cast_pow] using (le_div_iff₀ hlogg_pos).mp hsq
  have hexp : Real.exp (Real.log (g : ℝ) * ((m ^ 2 : ℕ) : ℝ)) ≤ Real.exp (Real.log x) :=
    Real.exp_le_exp.mpr (by linarith)
  rwa [Real.exp_log hx_pos, ← Real.rpow_def_of_pos hg_pos, Real.rpow_natCast,
    ← Nat.cast_pow] at hexp

/-- Every quadruple in `quadBoxGen g x` (for $g \ge 2$ and $x \ge 1$) satisfies
$|g^{m_1^2} + g^{m_2^2} - g^{k_1^2} - g^{k_2^2}| < 2 x$. -/
theorem expQuadDiffGen_natAbs_lt_two_mul {g : ℕ} (hg : 2 ≤ g) {x : ℝ} (hx : 1 ≤ x)
    {mk : (ℕ × ℕ) × (ℕ × ℕ)} (hmk : mk ∈ quadBoxGen g x) :
    ((expQuadDiffGen g mk.1.1 mk.1.2 mk.2.1 mk.2.2).natAbs : ℝ) < 2 * x := by
  rcases mem_quadBoxGen_iff.mp hmk with ⟨hm₁, hm₂, hk₁, hk₂⟩
  have h1 := pow_sq_le_of_le_expCutoffGen hg hx hm₁
  have h2 := pow_sq_le_of_le_expCutoffGen hg hx hm₂
  have h3 := pow_sq_le_of_le_expCutoffGen hg hx hk₁
  have h4 := pow_sq_le_of_le_expCutoffGen hg hx hk₂
  have hp : ∀ n : ℕ, (1 : ℝ) ≤ ((g ^ n : ℕ) : ℝ) := fun n ↦ by
    exact_mod_cast Nat.one_le_pow n g (by omega)
  have hcast : ((expQuadDiffGen g mk.1.1 mk.1.2 mk.2.1 mk.2.2).natAbs : ℝ) =
      |((g ^ (mk.1.1 ^ 2) : ℕ) : ℝ) + ((g ^ (mk.1.2 ^ 2) : ℕ) : ℝ) -
        ((g ^ (mk.2.1 ^ 2) : ℕ) : ℝ) - ((g ^ (mk.2.2 ^ 2) : ℕ) : ℝ)| := by
    rw [Nat.cast_natAbs, Int.cast_abs, expQuadDiffGen_def]; push_cast; rfl
  rw [hcast, abs_lt]
  exact ⟨by linarith [hp (mk.1.1 ^ 2), hp (mk.1.2 ^ 2)],
    by linarith [hp (mk.2.1 ^ 2), hp (mk.2.2 ^ 2)]⟩

/-- Separating primes dividing $g \ge 1$ bounds $\prod_{p \mid H} (1 + p^{-1})$ by
$\bigl(\prod_{p \mid g} (1 + p^{-1})\bigr) \prod_{p \mid H,\, p \nmid g} (1 + p^{-1})$. -/
theorem prod_primeFactors_le_mul_coprime {g : ℕ} (hg : 1 ≤ g) (H : ℕ) :
    (∏ p ∈ H.primeFactors, (1 + (p : ℝ)⁻¹)) ≤
      (∏ p ∈ g.primeFactors, (1 + (p : ℝ)⁻¹)) *
        ∏ p ∈ H.primeFactors.filter (fun p : ℕ ↦ ¬ p ∣ g), (1 + (p : ℝ)⁻¹) := by
  rw [← Finset.prod_filter_mul_prod_filter_not H.primeFactors (fun p : ℕ ↦ p ∣ g)]
  refine mul_le_mul_of_nonneg_right (prod_one_add_inv_subset fun p hp ↦ ?_)
    (Finset.prod_nonneg fun _ _ ↦ by positivity)
  rcases Finset.mem_filter.mp hp with ⟨hpH, hpg⟩
  exact Nat.mem_primeFactors.mpr ⟨Nat.prime_of_mem_primeFactors hpH, hpg, by omega⟩

/-- Exact two-part splitting of the coprime prime-factor product at $\log x$. -/
theorem prod_coprime_primeFactors_split_log (g H : ℕ) (x : ℝ) :
    (∏ p ∈ H.primeFactors.filter (fun p : ℕ ↦ ¬ p ∣ g), (1 + (p : ℝ)⁻¹)) =
      (∏ p ∈ H.primeFactors.filter (fun p : ℕ ↦ ¬ p ∣ g ∧ (p : ℝ) < Real.log x),
        (1 + (p : ℝ)⁻¹)) *
      ∏ p ∈ H.primeFactors.filter (fun p : ℕ ↦ ¬ p ∣ g ∧ Real.log x ≤ (p : ℝ)),
        (1 + (p : ℝ)⁻¹) := by
  have h := Finset.prod_filter_mul_prod_filter_not
    (H.primeFactors.filter (fun p : ℕ ↦ ¬ p ∣ g)) (fun p : ℕ ↦ (p : ℝ) < Real.log x)
    (fun p : ℕ ↦ 1 + (p : ℝ)⁻¹)
  simp only [Finset.filter_filter, not_lt] at h; exact h.symm

/-- Exact two-part splitting of the odd prime-factor product at $\log x$ when $2 < \log x$. -/
theorem prod_odd_primeFactors_split_log (H : ℕ) {x : ℝ} (hlog : 2 < Real.log x) :
    (∏ p ∈ H.primeFactors.filter (fun p : ℕ ↦ 2 < p), (1 + (p : ℝ)⁻¹)) =
      (∏ p ∈ H.primeFactors.filter (fun p : ℕ ↦ 2 < p ∧ (p : ℝ) < Real.log x),
        (1 + (p : ℝ)⁻¹)) *
      ∏ p ∈ H.primeFactors.filter (fun p : ℕ ↦ Real.log x ≤ (p : ℝ)),
        (1 + (p : ℝ)⁻¹) := by
  have h := Finset.prod_filter_mul_prod_filter_not
    (H.primeFactors.filter (fun p : ℕ ↦ 2 < p)) (fun p : ℕ ↦ (p : ℝ) < Real.log x)
    (fun p : ℕ ↦ 1 + (p : ℝ)⁻¹)
  simp only [Finset.filter_filter, not_lt] at h
  rw [← h]; congr 2; ext p; simp only [Finset.mem_filter]
  exact ⟨fun ⟨hp, _, hge⟩ ↦ ⟨hp, hge⟩,
    fun ⟨hp, hge⟩ ↦ ⟨hp, by exact_mod_cast hlog.trans_le hge, hge⟩⟩

/-- For $1 \le H \le 2 x$, the number of prime divisors $p \mid H$ satisfying $p \ge \log x$ is
at most $\log(2 x) / \log 2$. -/
theorem card_primeFactors_ge_log_le {H : ℕ} {x : ℝ} (hH1 : 1 ≤ H) (hHx : (H : ℝ) ≤ 2 * x) :
    (((H.primeFactors.filter fun p : ℕ ↦ Real.log x ≤ (p : ℝ)).card : ℕ) : ℝ) ≤
      Real.log (2 * x) / Real.log 2 := by
  let L : Finset ℕ := H.primeFactors.filter fun p : ℕ ↦ Real.log x ≤ (p : ℝ)
  have hdvd : (∏ p ∈ L, p) ∣ H :=
    (Finset.prod_dvd_prod_of_subset L H.primeFactors id (Finset.filter_subset _ _)).trans
      (Nat.prod_primeFactors_dvd H)
  have hpow_nat : 2 ^ L.card ≤ H :=
    (Finset.prod_const (2 : ℕ)).symm.le.trans <|
      (Finset.prod_le_prod fun p hp ↦
        (Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hp).1).two_le).trans
        (Nat.le_of_dvd hH1 hdvd)
  have hpow_real : (2 : ℝ) ^ L.card ≤ 2 * x :=
    (by exact_mod_cast hpow_nat : (2 : ℝ) ^ L.card ≤ (H : ℝ)).trans hHx
  rw [le_div_iff₀ (Real.log_pos one_lt_two)]
  have hlog_le := Real.log_le_log (by positivity) hpow_real
  rwa [Real.log_pow] at hlog_le

/-- Large-prime singular-product bound: for $x > 0$, $1 \le H \le 2 x$, and $2 \le \log x$,
$$\prod_{p \mid H,\, p \ge \log x} \left(1 + \frac{1}{p}\right)
  \le \left(1 + \frac{1}{\log x}\right)^{\frac{\log(2 x)}{\log 2}}
  \le \exp\left(\frac{2}{\log 2}\right).$$ -/
theorem prod_primeFactors_ge_log_le {H : ℕ} {x : ℝ} (hx : 0 < x) (hH1 : 1 ≤ H)
    (hHx : (H : ℝ) ≤ 2 * x) (hlog : 2 ≤ Real.log x) :
    (∏ p ∈ H.primeFactors.filter (fun p : ℕ ↦ Real.log x ≤ (p : ℝ)), (1 + (p : ℝ)⁻¹)) ≤
      (1 + 1 / Real.log x) ^ (Real.log (2 * x) / Real.log 2) ∧
    (1 + 1 / Real.log x) ^ (Real.log (2 * x) / Real.log 2) ≤
      Real.exp (2 / Real.log 2) := by
  let L : Finset ℕ := H.primeFactors.filter fun p : ℕ ↦ Real.log x ≤ (p : ℝ)
  have hlog_pos : 0 < Real.log x := by linarith
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hbase_ge : 1 ≤ 1 + 1 / Real.log x := le_add_of_nonneg_right (by positivity)
  have hbase_pos : 0 < 1 + 1 / Real.log x := by positivity
  constructor
  · calc (∏ p ∈ L, (1 + (p : ℝ)⁻¹))
        ≤ ∏ _p ∈ L, (1 + 1 / Real.log x) :=
          Finset.prod_le_prod₀ (fun _ _ ↦ by positivity) fun p hp ↦ by
            have hp_ge : Real.log x ≤ (p : ℝ) := (Finset.mem_filter.mp hp).2
            rw [one_div]; gcongr
      _ = (1 + 1 / Real.log x) ^ (L.card : ℝ) := by rw [Finset.prod_const, Real.rpow_natCast]
      _ ≤ (1 + 1 / Real.log x) ^ (Real.log (2 * x) / Real.log 2) :=
          Real.rpow_le_rpow_of_exponent_le hbase_ge (card_primeFactors_ge_log_le hH1 hHx)
  · rw [Real.rpow_def_of_pos hbase_pos]
    refine Real.exp_le_exp.mpr ?_
    have hlog_add : Real.log (1 + 1 / Real.log x) ≤ 1 / Real.log x := by
      linarith [Real.log_le_sub_one_of_pos hbase_pos]
    have hlog2x_nn : 0 ≤ Real.log (2 * x) := by
      rw [Real.log_mul two_pos.ne' hx.ne']; linarith [Real.log_two_gt_d9]
    have hlog2x_le : Real.log (2 * x) ≤ 2 * Real.log x := by
      rw [Real.log_mul two_pos.ne' hx.ne']; linarith [Real.log_two_lt_d9]
    calc Real.log (1 + 1 / Real.log x) * (Real.log (2 * x) / Real.log 2)
        ≤ (1 / Real.log x) * (Real.log (2 * x) / Real.log 2) :=
          mul_le_mul_of_nonneg_right hlog_add (div_nonneg hlog2x_nn hlog2_pos.le)
      _ ≤ (1 / Real.log x) * (2 * Real.log x / Real.log 2) := by gcongr
      _ = 2 / Real.log 2 := by field_simp [hlog_pos.ne', hlog2_pos.ne']

/-! ### Exact Squarefree Smooth Divisor Identity -/

private lemma coprime_iff_forall_primeFactors_not_dvd {d g : ℕ} (hd : 1 ≤ d) :
    Nat.Coprime d g ↔ ∀ p ∈ d.primeFactors, ¬ p ∣ g := by
  refine ⟨fun hcop p hp hpg ↦ (Nat.prime_of_mem_primeFactors hp).not_dvd_one
    (hcop ▸ Nat.dvd_gcd (Nat.dvd_of_mem_primeFactors hp) hpg), fun hall ↦ ?_⟩
  rw [Nat.Coprime]; by_contra hne
  let p := (Nat.gcd d g).minFac
  exact hall p (Nat.mem_primeFactors.mpr ⟨Nat.minFac_prime hne,
    (Nat.minFac_dvd _).trans (Nat.gcd_dvd_left d g), by omega⟩)
    ((Nat.minFac_dvd _).trans (Nat.gcd_dvd_right d g))

private lemma maxPrimeFac_lt_iff_forall_primeFactors_lt {d : ℕ} {B : ℝ} (hd : 1 ≤ d)
    (hB : 1 < B) :
    (d.maxPrimeFac : ℝ) < B ↔ ∀ p ∈ d.primeFactors, (p : ℝ) < B := by
  rcases eq_or_lt_of_le hd with rfl | hd1
  · simp [Nat.maxPrimeFac_one, hB]
  · refine ⟨fun hlt p hp ↦ (Nat.cast_le.mpr (Nat.le_maxPrimeFac (by omega)
      (Nat.prime_of_mem_primeFactors hp) (Nat.dvd_of_mem_primeFactors hp))).trans_lt hlt,
      fun hall ↦ ?_⟩
    have hgreat := (Nat.isGreatest_maxPrimeFac hd1).1
    exact hall d.maxPrimeFac (Nat.mem_primeFactors.mpr ⟨hgreat.1, hgreat.2, by omega⟩)

/-- Single-integer smooth squarefree divisor expansion: for $g \ge 2$, $1 < \log x$, and
$1 \le H < 2 x$,
$$\prod_{\substack{p \mid H \\ p \nmid g,\, p < \log x}} \left(1 + \frac{1}{p}\right)
  = \sum_{\substack{d \in \mathrm{smoothCoprimeModuli}(g, x) \\ d \mid H}} \frac{\mu(d)^2}{d}.$$ -/
theorem prod_coprime_small_primeFactors_eq_sum_smoothCoprimeModuli {g H : ℕ} (hg : 2 ≤ g)
    {x : ℝ} (hlog : 1 < Real.log x) (hH1 : 1 ≤ H) (hHx : (H : ℝ) < 2 * x) :
    (∏ p ∈ H.primeFactors.filter (fun p : ℕ ↦ ¬ p ∣ g ∧ (p : ℝ) < Real.log x),
        (1 + (p : ℝ)⁻¹)) =
      ∑ d ∈ (smoothCoprimeModuli g x).filter (· ∣ H),
        (ArithmeticFunction.moebius d : ℝ) ^ 2 / (d : ℝ) := by
  let P : Finset ℕ := H.primeFactors.filter (fun p : ℕ ↦ ¬ p ∣ g ∧ (p : ℝ) < Real.log x)
  let M : ℕ := ∏ p ∈ P, p
  have hP_prime : ∀ p ∈ P, p.Prime := fun p hp ↦
    Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hp).1
  have hM_ne : M ≠ 0 := (Finset.prod_pos fun p hp ↦ (hP_prime p hp).pos).ne'
  have hM_pf : M.primeFactors = P := primeFactors_prod_primes hP_prime
  have hprod_eq : (∏ p ∈ P, (1 + (p : ℝ)⁻¹)) =
      ∑ d ∈ M.divisors.filter Squarefree, (1 : ℝ) / (d : ℝ) := by
    have hM := Nat.prod_primeFactors_one_add_div_eq_sum_filter_squarefree 1 hM_ne
    rw [hM_pf] at hM; simpa only [one_div, one_pow] using hM
  rw [hprod_eq]
  have hset_eq : M.divisors.filter Squarefree =
      ((smoothCoprimeModuli g x).filter (· ∣ H)).filter Squarefree := by
    ext d; simp only [Finset.mem_filter, Nat.mem_divisors, mem_smoothCoprimeModuli_iff]
    constructor
    · rintro ⟨⟨hdM, _⟩, hsf⟩
      have hd_pos : 1 ≤ d := Nat.pos_of_ne_zero fun hd0 ↦ hM_ne (zero_dvd_iff.mp (hd0 ▸ hdM))
      have hdH : d ∣ H := hdM.trans <|
        (Finset.prod_dvd_prod_of_subset P H.primeFactors id (Finset.filter_subset _ _)).trans
          (Nat.prod_primeFactors_dvd H)
      have hpf_sub : d.primeFactors ⊆ P := hM_pf ▸ Nat.primeFactors_mono hdM hM_ne
      exact ⟨⟨⟨Nat.lt_ceil.mpr ((Nat.cast_le.mpr (Nat.le_of_dvd hH1 hdH)).trans_lt hHx),
        (coprime_iff_forall_primeFactors_not_dvd hd_pos).mpr fun p hp ↦
          (Finset.mem_filter.mp (hpf_sub hp)).2.1,
        (maxPrimeFac_lt_iff_forall_primeFactors_lt hd_pos hlog).mpr fun p hp ↦
          (Finset.mem_filter.mp (hpf_sub hp)).2.2⟩, hdH⟩, hsf⟩
    · rintro ⟨⟨⟨_, hcop, hmax⟩, hdH⟩, hsf⟩
      have hd_pos : 1 ≤ d := pos_of_coprime_ge_two hg hcop
      refine ⟨⟨?_, hM_ne⟩, hsf⟩
      rw [← Nat.prod_primeFactors_of_squarefree hsf]
      exact Finset.prod_dvd_prod_of_subset d.primeFactors P id fun p hp ↦
        Finset.mem_filter.mpr ⟨Nat.primeFactors_mono hdH (by omega) hp,
          (coprime_iff_forall_primeFactors_not_dvd hd_pos).mp hcop p hp,
          (maxPrimeFac_lt_iff_forall_primeFactors_lt hd_pos hlog).mp hmax p hp⟩
  rw [hset_eq, Finset.sum_filter]
  refine Finset.sum_congr rfl fun d _ ↦ ?_
  rw [moebius_sq_cast_real]; split_ifs <;> simp [one_div]

/-- Off-diagonal smooth squarefree divisor identity for general base $g \ge 2$, $x \ge 1$, and
$1 < \log x$. -/
theorem sum_offDiagQuadBoxGen_prod_eq_sum_smoothCoprimeModuli {g : ℕ} (hg : 2 ≤ g)
    {x : ℝ} (hx : 1 ≤ x) (hlog : 1 < Real.log x) :
    (∑ mk ∈ offDiagQuadBoxGen g x,
      ∏ p ∈ (expQuadDiffGen g mk.1.1 mk.1.2 mk.2.1 mk.2.2).natAbs.primeFactors.filter
        (fun p : ℕ ↦ ¬ p ∣ g ∧ (p : ℝ) < Real.log x), (1 + (p : ℝ)⁻¹)) =
    ∑ d ∈ smoothCoprimeModuli g x,
      ((ArithmeticFunction.moebius d : ℝ) ^ 2 / (d : ℝ)) *
        (((offDiagQuadBoxGen g x).filter fun mk ↦
          (d : ℤ) ∣ expQuadDiffGen g mk.1.1 mk.1.2 mk.2.1 mk.2.2).card : ℝ) := by
  have hlhs : (∑ mk ∈ offDiagQuadBoxGen g x,
      ∏ p ∈ (expQuadDiffGen g mk.1.1 mk.1.2 mk.2.1 mk.2.2).natAbs.primeFactors.filter
        (fun p : ℕ ↦ ¬ p ∣ g ∧ (p : ℝ) < Real.log x), (1 + (p : ℝ)⁻¹)) =
      ∑ mk ∈ offDiagQuadBoxGen g x,
        ∑ d ∈ (smoothCoprimeModuli g x).filter
          (fun d : ℕ ↦ (d : ℤ) ∣ expQuadDiffGen g mk.1.1 mk.1.2 mk.2.1 mk.2.2),
          (ArithmeticFunction.moebius d : ℝ) ^ 2 / (d : ℝ) := by
    refine Finset.sum_congr rfl fun mk hmk ↦ ?_
    rcases mem_offDiagQuadBoxGen_iff.mp hmk with ⟨hbox, hne⟩
    rw [prod_coprime_small_primeFactors_eq_sum_smoothCoprimeModuli hg hlog
      (Int.natAbs_pos.mpr hne) (expQuadDiffGen_natAbs_lt_two_mul hg hx hbox)]
    congr 1; ext d; simp only [Finset.mem_filter, Int.ofNat_dvd_left]
  rw [hlhs]; simp_rw [Finset.sum_filter]; rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun d _ ↦ ?_
  rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_comm]

/-- Base-$2$ smooth odd squarefree divisor identity. -/
theorem sum_offDiagQuadBox_prod_eq_sum_smoothOddModuli {x : ℝ} (hx : 1 ≤ x)
    (hlog : 1 < Real.log x) :
    (∑ mk ∈ offDiagQuadBox x,
      ∏ p ∈ (expQuadDiff mk.1.1 mk.1.2 mk.2.1 mk.2.2).natAbs.primeFactors.filter
        (fun p : ℕ ↦ 2 < p ∧ (p : ℝ) < Real.log x), (1 + (p : ℝ)⁻¹)) =
    ∑ d ∈ smoothOddModuli x,
      ((ArithmeticFunction.moebius d : ℝ) ^ 2 / (d : ℝ)) *
        (((offDiagQuadBox x).filter fun mk ↦
          (d : ℤ) ∣ expQuadDiff mk.1.1 mk.1.2 mk.2.1 mk.2.2).card : ℝ) := by
  rw [offDiagQuadBox_def, smoothOddModuli_eq_smoothCoprimeModuli_two]
  simp_rw [expQuadDiff_eq_gen]
  rw [← sum_offDiagQuadBoxGen_prod_eq_sum_smoothCoprimeModuli (le_refl 2) hx hlog]
  refine Finset.sum_congr rfl fun mk _ ↦ ?_
  congr 1; ext p; simp only [Finset.mem_filter]
  exact and_congr_right fun hp ↦ and_congr_left fun _ ↦
    (prime_not_dvd_two_iff (Nat.prime_of_mem_primeFactors hp)).symm

/-! ### Multiplicative-Order Congruence Reduction and Sums $S_1(x)$, $S_2(x)$ -/

/-- Divisibility $d \mid (g^{m_1^2} + g^{m_2^2} - g^{k_1^2} - g^{k_2^2})$ is equivalent to the
congruence $g^{k_2^2} \equiv g^{m_1^2} + g^{m_2^2} - g^{k_1^2} \pmod{d}$. -/
theorem dvd_expQuadDiffGen_iff_pow_modEq (g d m₁ m₂ k₁ k₂ : ℕ) :
    (d : ℤ) ∣ expQuadDiffGen g m₁ m₂ k₁ k₂ ↔
      (g : ℤ) ^ (k₂ ^ 2) ≡ (g : ℤ) ^ (m₁ ^ 2) + (g : ℤ) ^ (m₂ ^ 2) - (g : ℤ) ^ (k₁ ^ 2)
        [ZMOD d] := by
  rw [Int.modEq_iff_dvd, expQuadDiffGen_def]

/-- When $d \ge 1$ is coprime to $g$ and $k_0$ satisfies $d \mid h_g(m_1, m_2, k_1, k_0)$, any
$k_2$ satisfies $d \mid h_g(m_1, m_2, k_1, k_2)$ if and only if
$k_2^2 \equiv k_0^2 \pmod{\mathrm{ord}_d(g)}$. -/
theorem dvd_expQuadDiffGen_iff_sq_modEq_mulOrderMod {g d m₁ m₂ k₁ k₀ k₂ : ℕ} (hd : 1 ≤ d)
    (hcop : Nat.Coprime d g) (hk₀ : (d : ℤ) ∣ expQuadDiffGen g m₁ m₂ k₁ k₀) :
    (d : ℤ) ∣ expQuadDiffGen g m₁ m₂ k₁ k₂ ↔
      (k₂ : ℤ) ^ 2 ≡ (k₀ : ℤ) ^ 2 [ZMOD mulOrderMod g d] := by
  have hk₀_mod := (dvd_expQuadDiffGen_iff_pow_modEq g d m₁ m₂ k₁ k₀).mp hk₀
  rw [dvd_expQuadDiffGen_iff_pow_modEq]
  have hiff : ((g : ℤ) ^ (k₂ ^ 2) ≡
      (g : ℤ) ^ (m₁ ^ 2) + (g : ℤ) ^ (m₂ ^ 2) - (g : ℤ) ^ (k₁ ^ 2) [ZMOD d]) ↔
      (g : ℤ) ^ (k₂ ^ 2) ≡ (g : ℤ) ^ (k₀ ^ 2) [ZMOD d] :=
    ⟨fun h ↦ h.trans hk₀_mod.symm, fun h ↦ h.trans hk₀_mod⟩
  rw [hiff, pow_modEq_pow_iff_modEq_mulOrderMod hd (Nat.isCoprime_iff_coprime.mpr hcop.symm),
    ← Int.natCast_modEq_iff]
  push_cast; rfl

/-- Low-order smooth divisor sum
$$S_{1, g}(x) = \sum_{\substack{d \in \mathrm{smoothCoprimeModuli}(g, x) \\
\mathrm{ord}_d(g) \le \sqrt{\log x / \log g}}} \frac{1}{d \sqrt{\mathrm{ord}_d(g)}}.$$ -/
noncomputable def lowOrderModSumGen (g : ℕ) (x : ℝ) : ℝ :=
  ∑ d ∈ (smoothCoprimeModuli g x).filter
    (fun d : ℕ ↦ (mulOrderMod g d : ℝ) ≤ Real.sqrt (Real.log x / Real.log g)),
    ((d : ℝ) * Real.sqrt (mulOrderMod g d))⁻¹

/-- Unapplied definitional unfolding of `lowOrderModSumGen`. -/
theorem lowOrderModSumGen_def (g : ℕ) (x : ℝ) :
    lowOrderModSumGen g x =
      ∑ d ∈ (smoothCoprimeModuli g x).filter
        (fun d : ℕ ↦ (mulOrderMod g d : ℝ) ≤ Real.sqrt (Real.log x / Real.log g)),
        ((d : ℝ) * Real.sqrt (mulOrderMod g d))⁻¹ := by rfl

/-- Base-$2$ low-order smooth divisor sum $S_1(x)$. -/
noncomputable def lowOrderModSum (x : ℝ) : ℝ := lowOrderModSumGen 2 x

/-- Unapplied definitional unfolding of `lowOrderModSum`. -/
theorem lowOrderModSum_def (x : ℝ) : lowOrderModSum x = lowOrderModSumGen 2 x := by rfl

/-- High-order smooth squarefree divisor sum
$$S_{2, g}(x) = \sum_{\substack{d \in \mathrm{smoothCoprimeModuli}(g, x) \\
\mathrm{ord}_d(g) > \sqrt{\log x / \log g}}} \frac{\mu(d)^2}{d}.$$ -/
noncomputable def highOrderSmoothSumGen (g : ℕ) (x : ℝ) : ℝ :=
  ∑ d ∈ (smoothCoprimeModuli g x).filter
    (fun d : ℕ ↦ Real.sqrt (Real.log x / Real.log g) < (mulOrderMod g d : ℝ)),
    (ArithmeticFunction.moebius d : ℝ) ^ 2 / (d : ℝ)

/-- Unapplied definitional unfolding of `highOrderSmoothSumGen`. -/
theorem highOrderSmoothSumGen_def (g : ℕ) (x : ℝ) :
    highOrderSmoothSumGen g x =
      ∑ d ∈ (smoothCoprimeModuli g x).filter
        (fun d : ℕ ↦ Real.sqrt (Real.log x / Real.log g) < (mulOrderMod g d : ℝ)),
        (ArithmeticFunction.moebius d : ℝ) ^ 2 / (d : ℝ) := by rfl

/-- Base-$2$ high-order smooth squarefree divisor sum $S_2(x)$. -/
noncomputable def highOrderSmoothSum (x : ℝ) : ℝ := highOrderSmoothSumGen 2 x

/-- Unapplied definitional unfolding of `highOrderSmoothSum`. -/
theorem highOrderSmoothSum_def (x : ℝ) : highOrderSmoothSum x = highOrderSmoothSumGen 2 x := by rfl

/-! ### Erdős–Turán and Mertens Estimates for $S_1(x)$ and $S_2(x)$ -/

/-- Uniform bound on $S_{1, g}(x)$ by the convergent Erdős–Turán series for $g \ge 2$. -/
theorem lowOrderModSumGen_le_tsum {g : ℕ} (hg : 2 ≤ g) (x : ℝ) :
    lowOrderModSumGen g x ≤
      ∑' d : ℕ, if 1 ≤ d ∧ Nat.Coprime d g then
        ((d : ℝ) * Real.sqrt (mulOrderMod g d))⁻¹ else 0 := by
  set f : ℕ → ℝ := fun d ↦
    if 1 ≤ d ∧ Nat.Coprime d g then ((d : ℝ) * Real.sqrt (mulOrderMod g d))⁻¹ else 0
  have hf : Summable f := summable_inv_mul_sqrt_mulOrderMod hg
  rw [lowOrderModSumGen_def]
  refine (Finset.sum_congr rfl fun d hd ↦ ?_).le.trans
    (hf.sum_le_tsum _ fun d _ ↦ by split_ifs <;> positivity)
  have hcop := (mem_smoothCoprimeModuli_iff.mp (Finset.mem_filter.mp hd).1).2.1
  simp [pos_of_coprime_ge_two hg hcop, hcop]

/-- Base-$2$ Erdős–Turán bound $S_1(x) \le \sum_{2 \nmid d} (d \sqrt{\mathrm{ord}_d(2)})^{-1}$. -/
theorem lowOrderModSum_le_tsum (x : ℝ) :
    lowOrderModSum x ≤
      ∑' d : ℕ, if ¬ 2 ∣ d then ((d : ℝ) * Real.sqrt (mulOrderMod 2 d))⁻¹ else 0 := by
  refine (lowOrderModSumGen_le_tsum (le_refl 2) x).trans_eq (tsum_congr fun d ↦ ?_)
  have hiff : (1 ≤ d ∧ Nat.Coprime d 2) ↔ ¬ 2 ∣ d := by
    rw [Nat.coprime_comm, Nat.Prime.coprime_iff_not_dvd Nat.prime_two]
    exact ⟨fun h ↦ h.2, fun h ↦ ⟨Nat.pos_of_ne_zero fun hd0 ↦ h (hd0 ▸ dvd_zero 2), h⟩⟩
  simp only [hiff, Nat.cast_ofNat]

/-- Uniform finite constant upper bound on `lowOrderModSumGen g x` for $g \ge 2$. -/
theorem exists_lowOrderModSumGen_le {g : ℕ} (hg : 2 ≤ g) :
    ∃ C > 0, ∀ x : ℝ, lowOrderModSumGen g x ≤ C := by
  obtain ⟨C, hC, hS⟩ := exists_sum_inv_mul_sqrt_mulOrderMod_le hg
  refine ⟨C, hC, fun x ↦ hS _ fun d hd ↦ ?_⟩
  have hcop := (mem_smoothCoprimeModuli_iff.mp (Finset.mem_filter.mp hd).1).2.1
  exact ⟨pos_of_coprime_ge_two hg hcop, hcop⟩

/-- Strict inequality $S_{2, g}(x) < \sum_{d \in \mathrm{smoothCoprimeModuli}(g, x)} \mu(d)^2 / d$
when $x \ge g \ge 2$ and $1 < \log x$ (since $d = 1$ has multiplicative order $1$). -/
theorem highOrderSmoothSumGen_lt_sum_smoothCoprimeModuli {g : ℕ} (hg : 2 ≤ g) {x : ℝ}
    (hxg : (g : ℝ) ≤ x) (hlog : 1 < Real.log x) :
    highOrderSmoothSumGen g x <
      ∑ d ∈ smoothCoprimeModuli g x, (ArithmeticFunction.moebius d : ℝ) ^ 2 / (d : ℝ) := by
  have hx1 : ((1 : ℕ) : ℝ) < 2 * x := by
    have : (2 : ℝ) ≤ g := by exact_mod_cast hg
    push_cast; linarith
  have h1_mem : 1 ∈ smoothCoprimeModuli g x :=
    mem_smoothCoprimeModuli_iff.mpr ⟨Nat.lt_ceil.mpr hx1, Nat.coprime_one_left g,
      by simp [Nat.maxPrimeFac_one, hlog]⟩
  have hlogg_pos : 0 < Real.log (g : ℝ) := Real.log_pos (by exact_mod_cast hg)
  have hsqrt_ge : 1 ≤ Real.sqrt (Real.log x / Real.log (g : ℝ)) :=
    Real.one_le_sqrt.mpr ((one_le_div hlogg_pos).mpr (Real.log_le_log (by positivity) hxg))
  have h1_not : 1 ∉ (smoothCoprimeModuli g x).filter
      (fun d : ℕ ↦ Real.sqrt (Real.log x / Real.log g) < (mulOrderMod g d : ℝ)) := by
    simp only [Finset.mem_filter, mulOrderMod_one_right, Nat.cast_one, not_and, not_lt]
    exact fun _ ↦ hsqrt_ge
  rw [highOrderSmoothSumGen_def]
  have hsub : insert 1 ((smoothCoprimeModuli g x).filter
      (fun d : ℕ ↦ Real.sqrt (Real.log x / Real.log g) < (mulOrderMod g d : ℝ))) ⊆
      smoothCoprimeModuli g x :=
    Finset.insert_subset_iff.mpr ⟨h1_mem, Finset.filter_subset _ _⟩
  have hle := Finset.sum_le_sum_of_subset_of_nonneg hsub fun d _ _ ↦
    div_nonneg (sq_nonneg (ArithmeticFunction.moebius d : ℝ)) (Nat.cast_nonneg d)
  rw [Finset.sum_insert h1_not] at hle
  have h1_val : (ArithmeticFunction.moebius 1 : ℝ) ^ 2 / ((1 : ℕ) : ℝ) = 1 := by simp
  linarith

/-- Base-$2$ strict inequality $S_2(x) < \sum_{d \in \mathrm{smoothOddModuli}(x)} \mu(d)^2 / d$
for $x > 0$ and $1 < \log x$. -/
theorem highOrderSmoothSum_lt_sum_smoothOddModuli {x : ℝ} (hx : 0 < x)
    (hlog : 1 < Real.log x) :
    highOrderSmoothSum x <
      ∑ d ∈ smoothOddModuli x, (ArithmeticFunction.moebius d : ℝ) ^ 2 / (d : ℝ) := by
  have hx2 : ((2 : ℕ) : ℝ) ≤ x := by
    have hexp : Real.exp 1 < x := (Real.lt_log_iff_exp_lt hx).mp hlog
    push_cast; linarith [Real.exp_one_gt_d9]
  rw [highOrderSmoothSum_def, smoothOddModuli_eq_smoothCoprimeModuli_two]
  exact highOrderSmoothSumGen_lt_sum_smoothCoprimeModuli (le_refl 2) hx2 hlog

/-- Product upper bound on the smooth coprime squarefree divisor sum for $g \ge 2$ and
$1 < \log x$. -/
theorem sum_smoothCoprimeModuli_le_prod_primes {g : ℕ} (hg : 2 ≤ g) {x : ℝ}
    (hlog : 1 < Real.log x) :
    (∑ d ∈ smoothCoprimeModuli g x, (ArithmeticFunction.moebius d : ℝ) ^ 2 / (d : ℝ)) ≤
      ∏ p ∈ (Nat.primesLE ⌊Real.log x⌋₊).filter
        (fun p : ℕ ↦ ¬ p ∣ g ∧ (p : ℝ) < Real.log x), (1 + (p : ℝ)⁻¹) := by
  let Q : Finset ℕ := (Nat.primesLE ⌊Real.log x⌋₊).filter
    (fun p : ℕ ↦ ¬ p ∣ g ∧ (p : ℝ) < Real.log x)
  let M : ℕ := ∏ p ∈ Q, p
  have hQ_prime : ∀ p ∈ Q, p.Prime := fun p hp ↦
    (Nat.mem_primesLE.mp (Finset.mem_filter.mp hp).1).2
  have hM_ne : M ≠ 0 := (Finset.prod_pos fun p hp ↦ (hQ_prime p hp).pos).ne'
  have hM_pf : M.primeFactors = Q := primeFactors_prod_primes hQ_prime
  have hprod_eq : (∏ p ∈ Q, (1 + (p : ℝ)⁻¹)) =
      ∑ d ∈ M.divisors.filter Squarefree, (1 : ℝ) / (d : ℝ) := by
    have hM := Nat.prod_primeFactors_one_add_div_eq_sum_filter_squarefree 1 hM_ne
    rw [hM_pf] at hM; simpa only [one_div, one_pow] using hM
  rw [hprod_eq]
  have hlhs_eq : (∑ d ∈ smoothCoprimeModuli g x,
      (ArithmeticFunction.moebius d : ℝ) ^ 2 / (d : ℝ)) =
      ∑ d ∈ (smoothCoprimeModuli g x).filter Squarefree, (1 : ℝ) / (d : ℝ) := by
    rw [Finset.sum_filter]; refine Finset.sum_congr rfl fun d _ ↦ ?_
    rw [moebius_sq_cast_real]; split_ifs <;> simp [one_div]
  rw [hlhs_eq]
  refine Finset.sum_le_sum_of_subset_of_nonneg (fun d hd ↦ ?_) fun _ _ _ ↦ by positivity
  rcases Finset.mem_filter.mp hd with ⟨hmod, hsf⟩
  rcases mem_smoothCoprimeModuli_iff.mp hmod with ⟨_, hcop, hmax⟩
  have hd_pos : 1 ≤ d := pos_of_coprime_ge_two hg hcop
  refine Finset.mem_filter.mpr ⟨Nat.mem_divisors.mpr ⟨?_, hM_ne⟩, hsf⟩
  rw [← Nat.prod_primeFactors_of_squarefree hsf]
  refine Finset.prod_dvd_prod_of_subset d.primeFactors Q id fun p hp ↦ ?_
  have hp_lt := (maxPrimeFac_lt_iff_forall_primeFactors_lt hd_pos hlog).mp hmax p hp
  exact Finset.mem_filter.mpr ⟨Nat.mem_primesLE.mpr
    ⟨Nat.le_floor hp_lt.le, Nat.prime_of_mem_primeFactors hp⟩,
    (coprime_iff_forall_primeFactors_not_dvd hd_pos).mp hcop p hp, hp_lt⟩

/-- Base-$2$ product upper bound on the smooth odd squarefree divisor sum. -/
theorem sum_smoothOddModuli_le_prod_odd_primes {x : ℝ} (hlog : 1 < Real.log x) :
    (∑ d ∈ smoothOddModuli x, (ArithmeticFunction.moebius d : ℝ) ^ 2 / (d : ℝ)) ≤
      ∏ p ∈ (Nat.primesLE ⌊Real.log x⌋₊).filter
        (fun p : ℕ ↦ 2 < p ∧ (p : ℝ) < Real.log x), (1 + (p : ℝ)⁻¹) := by
  rw [smoothOddModuli_eq_smoothCoprimeModuli_two]
  refine (sum_smoothCoprimeModuli_le_prod_primes (le_refl 2) hlog).trans_eq ?_
  congr 1; ext p; simp only [Finset.mem_filter, Nat.mem_primesLE]
  exact and_congr_right fun ⟨_, hprime⟩ ↦ and_congr_left fun _ ↦ prime_not_dvd_two_iff hprime

/-- Strict logarithmic inequality $\log(1 + 1 / p) < 1 / p$ for every positive integer
$p \ge 1$. -/
theorem log_one_add_inv_lt_inv {p : ℕ} (hp : 1 ≤ p) :
    Real.log (1 + 1 / (p : ℝ)) < 1 / (p : ℝ) := by
  have hp_pos : (0 : ℝ) < 1 / (p : ℝ) := by positivity
  rw [Real.log_lt_iff_lt_exp (by positivity)]; linarith [Real.add_one_lt_exp hp_pos.ne']

/-- Mertens' second theorem at $\log x$: for $2 \le \log x$,
$$\left|\sum_{p < \log x} \frac{1}{p} - \log \log \log x - B\right|
  \le \frac{16}{\log \log x},$$
where $B$ is the Meissel–Mertens constant `EulerProduct.meisselMertensConstant`. -/
theorem abs_sum_primes_lt_log_inv_sub_log_log_log_sub_meisselMertens_le {x : ℝ}
    (hlog : 2 ≤ Real.log x) :
    |(∑ p ∈ (Nat.primesLE ⌊Real.log x⌋₊).filter (fun p : ℕ ↦ (p : ℝ) < Real.log x),
        (1 / (p : ℝ))) -
      Real.log (Real.log (Real.log x)) - EulerProduct.meisselMertensConstant| ≤
      16 / Real.log (Real.log x) := by
  set y := Real.log x
  have hlogy_pos : 0 < Real.log y := Real.log_pos (by linarith)
  have hmertens := EulerProduct.abs_mertensSecondSum_sub_log_log_sub_meisselMertensConstant_le hlog
  rw [EulerProduct.mertensSecondSum_eq] at hmertens
  let S_lt : Finset ℕ := (Nat.primesLE ⌊y⌋₊).filter (fun p : ℕ ↦ (p : ℝ) < y)
  let S_ge : Finset ℕ := (Nat.primesLE ⌊y⌋₊).filter (fun p : ℕ ↦ ¬ (p : ℝ) < y)
  have hsplit := Finset.sum_filter_add_sum_filter_not (Nat.primesLE ⌊y⌋₊)
    (fun p : ℕ ↦ (p : ℝ) < y) (fun p : ℕ ↦ 1 / (p : ℝ))
  have hcard_le : S_ge.card ≤ 1 := Finset.card_le_one.mpr fun a ha b hb ↦ by
    have ha_le : (a : ℝ) ≤ y := (Nat.cast_le.mpr
      (Nat.mem_primesLE.mp (Finset.mem_filter.mp ha).1).1).trans (Nat.floor_le (by linarith))
    have hb_le : (b : ℝ) ≤ y := (Nat.cast_le.mpr
      (Nat.mem_primesLE.mp (Finset.mem_filter.mp hb).1).1).trans (Nat.floor_le (by linarith))
    exact Nat.cast_injective ((le_antisymm ha_le (not_lt.mp (Finset.mem_filter.mp ha).2)).trans
      (le_antisymm hb_le (not_lt.mp (Finset.mem_filter.mp hb).2)).symm)
  have hlogy_le_y : Real.log y ≤ y :=
    (Real.log_le_sub_one_of_pos (by linarith)).trans (by linarith)
  have hrem_le : (∑ p ∈ S_ge, (1 / (p : ℝ))) ≤ 1 / Real.log y := by
    calc (∑ p ∈ S_ge, (1 / (p : ℝ)))
        ≤ ∑ _p ∈ S_ge, (1 / Real.log y) := Finset.sum_le_sum fun p hp ↦
          one_div_le_one_div_of_le hlogy_pos
            (hlogy_le_y.trans (not_lt.mp (Finset.mem_filter.mp hp).2))
      _ = (S_ge.card : ℝ) * (1 / Real.log y) := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ 1 / Real.log y := by
          have hcard_r : (S_ge.card : ℝ) ≤ 1 := by exact_mod_cast hcard_le
          nlinarith [div_nonneg zero_le_one hlogy_pos.le]
  have hdiff : |(∑ p ∈ S_lt, (1 / (p : ℝ))) - (∑ p ∈ Nat.primesLE ⌊y⌋₊, (1 / (p : ℝ)))| ≤
      1 / Real.log y := by
    rw [← hsplit, sub_add_cancel_left, abs_neg,
      abs_of_nonneg (Finset.sum_nonneg fun _ _ ↦ by positivity)]
    exact hrem_le
  calc |(∑ p ∈ S_lt, (1 / (p : ℝ))) - Real.log (Real.log y) -
        EulerProduct.meisselMertensConstant|
      = |((∑ p ∈ S_lt, (1 / (p : ℝ))) - (∑ p ∈ Nat.primesLE ⌊y⌋₊, (1 / (p : ℝ)))) +
          ((∑ p ∈ Nat.primesLE ⌊y⌋₊, (1 / (p : ℝ))) - Real.log (Real.log y) -
            EulerProduct.meisselMertensConstant)| := by ring_nf
    _ ≤ 1 / Real.log y + 15 / Real.log y := (abs_add_le _ _).trans (add_le_add hdiff hmertens)
    _ = 16 / Real.log y := by ring

/-- Mertens Euler-product bound at $\log x$: for $2 \le \log x$,
$$\prod_{p < \log x} \left(1 + \frac{1}{p}\right)
  \le \exp\left(\log \log \log x + B + \frac{16}{\log \log x}\right)
  \le \exp\left(B + \frac{16}{\log 2}\right) \log \log x.$$ -/
theorem prod_primes_lt_log_one_add_inv_le {x : ℝ} (hlog : 2 ≤ Real.log x) :
    (∏ p ∈ (Nat.primesLE ⌊Real.log x⌋₊).filter (fun p : ℕ ↦ (p : ℝ) < Real.log x),
        (1 + (p : ℝ)⁻¹)) ≤
      Real.exp (Real.log (Real.log (Real.log x)) + EulerProduct.meisselMertensConstant +
        16 / Real.log (Real.log x)) ∧
    Real.exp (Real.log (Real.log (Real.log x)) + EulerProduct.meisselMertensConstant +
        16 / Real.log (Real.log x)) ≤
      Real.exp (EulerProduct.meisselMertensConstant + 16 / Real.log 2) *
        Real.log (Real.log x) := by
  let S : Finset ℕ := (Nat.primesLE ⌊Real.log x⌋₊).filter (fun p : ℕ ↦ (p : ℝ) < Real.log x)
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hloglog_ge : Real.log 2 ≤ Real.log (Real.log x) := Real.log_le_log two_pos hlog
  have hloglog_pos : 0 < Real.log (Real.log x) := hlog2_pos.trans_le hloglog_ge
  constructor
  · have hprod : (∏ p ∈ S, (1 + (p : ℝ)⁻¹)) ≤ Real.exp (∑ p ∈ S, (1 / (p : ℝ))) := by
      rw [Real.exp_sum]
      refine Finset.prod_le_prod₀ (fun _ _ ↦ by positivity) fun p hp ↦ ?_
      have hlt := log_one_add_inv_lt_inv (Nat.mem_primesLE.mp (Finset.mem_filter.mp hp).1).2.pos
      rw [← one_div]; exact ((Real.log_lt_iff_lt_exp (by positivity)).mp hlt).le
    have hm := (abs_le.mp (abs_sum_primes_lt_log_inv_sub_log_log_log_sub_meisselMertens_le hlog)).2
    exact hprod.trans (Real.exp_le_exp.mpr (by linarith))
  · have hdiv_le : 16 / Real.log (Real.log x) ≤ 16 / Real.log 2 :=
      div_le_div_of_nonneg_left (by norm_num) hlog2_pos hloglog_ge
    refine (Real.exp_le_exp.mpr (by linarith :
      Real.log (Real.log (Real.log x)) + EulerProduct.meisselMertensConstant +
        16 / Real.log (Real.log x) ≤
      Real.log (Real.log (Real.log x)) +
        (EulerProduct.meisselMertensConstant + 16 / Real.log 2))).trans_eq ?_
    rw [Real.exp_add, Real.exp_log hloglog_pos, mul_comm]

/-- Odd-prime specialization of the Mertens Euler-product bound at $\log x$. -/
theorem prod_odd_primes_lt_log_one_add_inv_le {x : ℝ} (hlog : 2 ≤ Real.log x) :
    (∏ p ∈ (Nat.primesLE ⌊Real.log x⌋₊).filter (fun p : ℕ ↦ 2 < p ∧ (p : ℝ) < Real.log x),
        (1 + (p : ℝ)⁻¹)) ≤
      Real.exp (Real.log (Real.log (Real.log x)) + EulerProduct.meisselMertensConstant +
        16 / Real.log (Real.log x)) ∧
    Real.exp (Real.log (Real.log (Real.log x)) + EulerProduct.meisselMertensConstant +
        16 / Real.log (Real.log x)) ≤
      Real.exp (EulerProduct.meisselMertensConstant + 16 / Real.log 2) *
        Real.log (Real.log x) := by
  obtain ⟨h1, h2⟩ := prod_primes_lt_log_one_add_inv_le hlog
  refine ⟨(prod_one_add_inv_subset fun p hp ↦ ?_).trans h1, h2⟩
  rcases Finset.mem_filter.mp hp with ⟨hp1, _, hp2⟩
  exact Finset.mem_filter.mpr ⟨hp1, hp2⟩

/-- Explicit Mertens upper bound $S_{2, g}(x) \le C \log \log x$ for $g \ge 2$ and
$2 \le \log x$. -/
theorem highOrderSmoothSumGen_le_mul_log_log {g : ℕ} (hg : 2 ≤ g) {x : ℝ}
    (hlog : 2 ≤ Real.log x) :
    highOrderSmoothSumGen g x ≤
      Real.exp (EulerProduct.meisselMertensConstant + 16 / Real.log 2) *
        Real.log (Real.log x) := by
  have hlhs_le : highOrderSmoothSumGen g x ≤
      ∑ d ∈ smoothCoprimeModuli g x, (ArithmeticFunction.moebius d : ℝ) ^ 2 / (d : ℝ) :=
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun _ _ _ ↦
      div_nonneg (sq_nonneg _) (Nat.cast_nonneg _)
  have hprod_sub : (∏ p ∈ (Nat.primesLE ⌊Real.log x⌋₊).filter
      (fun p : ℕ ↦ ¬ p ∣ g ∧ (p : ℝ) < Real.log x), (1 + (p : ℝ)⁻¹)) ≤
      ∏ p ∈ (Nat.primesLE ⌊Real.log x⌋₊).filter (fun p : ℕ ↦ (p : ℝ) < Real.log x),
        (1 + (p : ℝ)⁻¹) :=
    prod_one_add_inv_subset fun p hp ↦
      Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hp).1, (Finset.mem_filter.mp hp).2.2⟩
  obtain ⟨h1, h2⟩ := prod_primes_lt_log_one_add_inv_le hlog
  exact hlhs_le.trans <| (sum_smoothCoprimeModuli_le_prod_primes hg (by linarith)).trans <|
    hprod_sub.trans (h1.trans h2)

/-- Base-$2$ Mertens upper bound $S_2(x) \le C \log \log x$ for $2 \le \log x$. -/
theorem highOrderSmoothSum_le_mul_log_log {x : ℝ} (hlog : 2 ≤ Real.log x) :
    highOrderSmoothSum x ≤
      Real.exp (EulerProduct.meisselMertensConstant + 16 / Real.log 2) *
        Real.log (Real.log x) :=
  highOrderSmoothSumGen_le_mul_log_log (le_refl 2) hlog

/-! ### Congruence Fiber Bounds and Final Second-Moment Estimate -/

/-- Complete-block bound on positive exponents $1 \le k_2 \le \lfloor \sqrt{\log x / \log g}
\rfloor_+$ satisfying $d \mid h_g(m_1, m_2, k_1, k_2)$ for $d \ge 1$ coprime to $g$. -/
theorem card_Icc_one_dvd_expQuadDiffGen_le_of_mulOrderMod_le {g d : ℕ} (hd : 1 ≤ d)
    (hcop : Nat.Coprime d g) (m₁ m₂ k₁ : ℕ) (x : ℝ) :
    (((Finset.Icc 1 (expCutoffGen g x)).filter fun k₂ : ℕ ↦
        (d : ℤ) ∣ expQuadDiffGen g m₁ m₂ k₁ k₂).card : ℝ) ≤
      ((⌊Real.sqrt (Real.log x / Real.log g) / (mulOrderMod g d : ℝ)⌋₊ + 1 : ℕ) : ℝ) *
        4 * Real.sqrt (mulOrderMod g d) := by
  let F := (Finset.Icc 1 (expCutoffGen g x)).filter fun k₂ : ℕ ↦
    (d : ℤ) ∣ expQuadDiffGen g m₁ m₂ k₁ k₂
  rcases F.eq_empty_or_nonempty with hF | ⟨k₀, hk₀⟩
  · change (F.card : ℝ) ≤ _; rw [hF]; simp only [Finset.card_empty, Nat.cast_zero]; positivity
  · have hk₀_dvd : (d : ℤ) ∣ expQuadDiffGen g m₁ m₂ k₁ k₀ := (Finset.mem_filter.mp hk₀).2
    have he1 : 1 ≤ mulOrderMod g d := mulOrderMod_natCast_pos hd hcop
    have he_pos : (0 : ℝ) < mulOrderMod g d := by exact_mod_cast he1
    have hF_eq : F = (Finset.Icc 1 (expCutoffGen g x)).filter fun k₂ : ℕ ↦
        (k₂ : ℤ) ^ 2 ≡ (k₀ : ℤ) ^ 2 [ZMOD mulOrderMod g d] := by
      ext k₂
      simp only [F, Finset.mem_filter,
        dvd_expQuadDiffGen_iff_sq_modEq_mulOrderMod hd hcop hk₀_dvd]
    have hdiv_le : expCutoffGen g x / mulOrderMod g d ≤
        ⌊Real.sqrt (Real.log x / Real.log g) / (mulOrderMod g d : ℝ)⌋₊ := by
      refine Nat.le_floor ((le_div_iff₀ he_pos).mpr ?_)
      have hmul : ((expCutoffGen g x / mulOrderMod g d) * mulOrderMod g d : ℕ) ≤
          expCutoffGen g x := Nat.div_mul_le_self _ _
      calc ((expCutoffGen g x / mulOrderMod g d : ℕ) : ℝ) * (mulOrderMod g d : ℝ)
          = (((expCutoffGen g x / mulOrderMod g d) * mulOrderMod g d : ℕ) : ℝ) := by push_cast; rfl
        _ ≤ (expCutoffGen g x : ℝ) := by exact_mod_cast hmul
        _ ≤ Real.sqrt (Real.log x / Real.log g) := by
            rw [expCutoffGen_def]; exact Nat.floor_le (Real.sqrt_nonneg _)
    change (F.card : ℝ) ≤ _
    rw [hF_eq]
    refine (card_Icc_sq_modEq_le he1 ((k₀ : ℤ) ^ 2) (expCutoffGen g x)).trans ?_
    gcongr

/-- Low-order fiber bound on $0 \le k_2 \le \lfloor \sqrt{\log x / \log g} \rfloor_+$ when
$\mathrm{ord}_d(g) \le \sqrt{\log x / \log g}$ and $\sqrt{\log x / \log g} \ge 2$. -/
theorem card_Iic_dvd_expQuadDiffGen_le_of_mulOrderMod_le {g d : ℕ} (hd : 1 ≤ d)
    (hcop : Nat.Coprime d g) (m₁ m₂ k₁ : ℕ) {x : ℝ}
    (hy : 2 ≤ Real.sqrt (Real.log x / Real.log g))
    (hord : (mulOrderMod g d : ℝ) ≤ Real.sqrt (Real.log x / Real.log g)) :
    (((Finset.Iic (expCutoffGen g x)).filter fun k₂ : ℕ ↦
        (d : ℤ) ∣ expQuadDiffGen g m₁ m₂ k₁ k₂).card : ℝ) ≤
      12 * Real.sqrt (Real.log x / Real.log g) / Real.sqrt (mulOrderMod g d) := by
  set y := Real.sqrt (Real.log x / Real.log g)
  set e := mulOrderMod g d
  let F := (Finset.Iic (expCutoffGen g x)).filter fun k₂ : ℕ ↦
    (d : ℤ) ∣ expQuadDiffGen g m₁ m₂ k₁ k₂
  rcases F.eq_empty_or_nonempty with hF | ⟨k₀, hk₀⟩
  · change (F.card : ℝ) ≤ _; rw [hF]; simp only [Finset.card_empty, Nat.cast_zero]; positivity
  · have hk₀_dvd : (d : ℤ) ∣ expQuadDiffGen g m₁ m₂ k₁ k₀ := (Finset.mem_filter.mp hk₀).2
    have he1 : 1 ≤ e := mulOrderMod_natCast_pos hd hcop
    have he_pos : (0 : ℝ) < e := by exact_mod_cast he1
    have hsqrte_pos : 0 < Real.sqrt e := Real.sqrt_pos.mpr he_pos
    have hF_eq : F = (Finset.Iic (expCutoffGen g x)).filter fun k₂ : ℕ ↦
        (k₂ : ℤ) ^ 2 ≡ (k₀ : ℤ) ^ 2 [ZMOD e] := by
      ext k₂; simp only [F, Finset.mem_filter]
      exact and_congr_right fun _ ↦ dvd_expQuadDiffGen_iff_sq_modEq_mulOrderMod hd hcop hk₀_dvd
    have hM_le : (expCutoffGen g x : ℝ) ≤ y := by
      rw [expCutoffGen_def]; exact Nat.floor_le (by linarith)
    have hquot : (((expCutoffGen g x + 1) / e + 1 : ℕ) : ℝ) ≤ 3 * (y / (e : ℝ)) := by
      have hdiv1 : (((expCutoffGen g x + 1) / e : ℕ) : ℝ) ≤
          ((expCutoffGen g x + 1 : ℕ) : ℝ) / (e : ℝ) := Nat.cast_div_le
      have hdiv2 : ((expCutoffGen g x + 1 : ℕ) : ℝ) / (e : ℝ) ≤ 2 * (y / (e : ℝ)) := by
        rw [← mul_div_assoc]; refine div_le_div_of_nonneg_right ?_ he_pos.le; push_cast; linarith
      have hone : (1 : ℝ) ≤ y / (e : ℝ) := (one_le_div he_pos).mpr hord
      push_cast; linarith
    change (F.card : ℝ) ≤ _; rw [hF_eq]
    calc (((Finset.Iic (expCutoffGen g x)).filter fun k₂ : ℕ ↦
            (k₂ : ℤ) ^ 2 ≡ (k₀ : ℤ) ^ 2 [ZMOD e]).card : ℝ)
        ≤ (((expCutoffGen g x + 1) / e + 1 : ℕ) : ℝ) * (4 * Real.sqrt e) := by
          linarith [card_Iic_sq_modEq_le he1 ((k₀ : ℤ) ^ 2) (expCutoffGen g x)]
      _ ≤ (3 * (y / (e : ℝ))) * (4 * Real.sqrt e) :=
          mul_le_mul_of_nonneg_right hquot (by positivity)
      _ = 12 * y / Real.sqrt e := by
          field_simp [he_pos.ne', hsqrte_pos.ne']; rw [Real.sq_sqrt he_pos.le]; ring

/-- High-order short-interval fiber bound on $0 \le k_2 \le \lfloor \sqrt{\log x / \log g}
\rfloor_+$ when $2 \le \sqrt{\log x / \log g} \le \mathrm{ord}_d(g)$. -/
theorem card_Iic_dvd_expQuadDiffGen_le_of_le_mulOrderMod {g d : ℕ} (hd : 1 ≤ d)
    (hcop : Nat.Coprime d g) (m₁ m₂ k₁ : ℕ) {x : ℝ}
    (hy : 2 ≤ Real.sqrt (Real.log x / Real.log g))
    (hord : Real.sqrt (Real.log x / Real.log g) ≤ (mulOrderMod g d : ℝ)) :
    (((Finset.Iic (expCutoffGen g x)).filter fun k₂ : ℕ ↦
        (d : ℤ) ∣ expQuadDiffGen g m₁ m₂ k₁ k₂).card : ℝ) ≤
      5 * (Real.sqrt (Real.log x / Real.log g)) ^ ((2 : ℝ) / 3) := by
  let F := (Finset.Iic (expCutoffGen g x)).filter fun k₂ : ℕ ↦
    (d : ℤ) ∣ expQuadDiffGen g m₁ m₂ k₁ k₂
  rcases F.eq_empty_or_nonempty with hF | ⟨k₀, hk₀⟩
  · change (F.card : ℝ) ≤ _; rw [hF]; simp only [Finset.card_empty, Nat.cast_zero]; positivity
  · have hk₀_dvd : (d : ℤ) ∣ expQuadDiffGen g m₁ m₂ k₁ k₀ := (Finset.mem_filter.mp hk₀).2
    have hF_eq : F = (Finset.Iic ⌊Real.sqrt (Real.log x / Real.log g)⌋₊).filter fun k₂ : ℕ ↦
        (k₂ : ℤ) ^ 2 ≡ (k₀ : ℤ) ^ 2 [ZMOD (mulOrderMod g d : ℤ)] := by
      rw [← expCutoffGen_def]; ext k₂
      simp only [F, Finset.mem_filter,
        dvd_expQuadDiffGen_iff_sq_modEq_mulOrderMod hd hcop hk₀_dvd]
    change (F.card : ℝ) ≤ _; rw [hF_eq]
    exact card_Iic_floor_sq_modEq_le_five_mul_rpow hy (by exact_mod_cast hord)

private lemma card_offDiagQuadBoxGen_dvd_le_of_fiber_le {g d : ℕ} {x B : ℝ}
    (hfib : ∀ m₁ m₂ k₁ : ℕ,
      (((Finset.Iic (expCutoffGen g x)).filter fun k₂ : ℕ ↦
        (d : ℤ) ∣ expQuadDiffGen g m₁ m₂ k₁ k₂).card : ℝ) ≤ B) :
    (((offDiagQuadBoxGen g x).filter fun mk ↦
      (d : ℤ) ∣ expQuadDiffGen g mk.1.1 mk.1.2 mk.2.1 mk.2.2).card : ℝ) ≤
      ((expCutoffGen g x + 1 : ℕ) : ℝ) ^ 3 * B := by
  let M := expCutoffGen g x
  let T3 : Finset ((ℕ × ℕ) × ℕ) := (Finset.Iic M ×ˢ Finset.Iic M) ×ˢ Finset.Iic M
  let Q := (offDiagQuadBoxGen g x).filter fun mk ↦
    (d : ℤ) ∣ expQuadDiffGen g mk.1.1 mk.1.2 mk.2.1 mk.2.2
  let π : (ℕ × ℕ) × (ℕ × ℕ) → (ℕ × ℕ) × ℕ := fun mk ↦ (mk.1, mk.2.1)
  have hmaps : ∀ mk ∈ Q, π mk ∈ T3 := fun mk hmk ↦ by
    rcases mem_quadBoxGen_iff.mp (mem_offDiagQuadBoxGen_iff.mp (Finset.mem_filter.mp hmk).1).1 with
      ⟨hm₁, hm₂, hk₁, _⟩
    exact Finset.mem_product.mpr ⟨Finset.mem_product.mpr
      ⟨Finset.mem_Iic.mpr hm₁, Finset.mem_Iic.mpr hm₂⟩, Finset.mem_Iic.mpr hk₁⟩
  have hfib_nat : ∀ t ∈ T3, ((Q.filter fun mk ↦ π mk = t).card : ℝ) ≤ B :=
      fun ⟨⟨m₁, m₂⟩, k₁⟩ _ ↦ by
    refine (Nat.cast_le.mpr (Finset.card_le_card_of_injOn (fun mk ↦ mk.2.2) ?_ ?_)).trans
      (hfib m₁ m₂ k₁)
    · intro mk hmk
      rcases Finset.mem_filter.mp (Finset.mem_coe.mp hmk) with ⟨hmkQ, hπ⟩
      rcases Finset.mem_filter.mp hmkQ with ⟨hq, hdvd⟩
      have hk₂ := (mem_quadBoxGen_iff.mp (mem_offDiagQuadBoxGen_iff.mp hq).1).2.2.2
      rcases Prod.mk.inj hπ with ⟨h12, hk₁_eq⟩
      rcases Prod.mk.inj h12 with ⟨hm₁_eq, hm₂_eq⟩
      rw [hm₁_eq, hm₂_eq, hk₁_eq] at hdvd
      exact Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨Finset.mem_Iic.mpr hk₂, hdvd⟩)
    · intro a ha b hb heq
      have haπ := (Finset.mem_filter.mp (Finset.mem_coe.mp ha)).2
      have hbπ := (Finset.mem_filter.mp (Finset.mem_coe.mp hb)).2
      rcases Prod.mk.inj (haπ.trans hbπ.symm) with ⟨h1, h21⟩
      exact Prod.ext h1 (Prod.ext h21 heq)
  have hT3_card : T3.card = (M + 1) ^ 3 := by
    simp only [T3, Finset.card_product, Nat.card_Iic]; ring
  change (Q.card : ℝ) ≤ _; rw [Finset.card_eq_sum_card_fiberwise hmaps, Nat.cast_sum]
  exact (Finset.sum_le_sum hfib_nat).trans_eq
    (by rw [Finset.sum_const, nsmul_eq_mul, hT3_card]; push_cast; rfl)

/-- Elementary fractional-power inequality $L^{1 / 3} \le 6 \sqrt{L} / \log L$ for $L \ge 2$. -/
theorem rpow_one_third_le_six_mul_sqrt_div_log {L : ℝ} (hL : 2 ≤ L) :
    L ^ ((1 : ℝ) / 3) ≤ 6 * Real.sqrt L / Real.log L := by
  have hL_pos : 0 < L := by linarith
  have hlogL_pos : 0 < Real.log L := Real.log_pos (by linarith)
  set u : ℝ := L ^ ((1 : ℝ) / 6)
  have hu_pos : 0 < u := Real.rpow_pos_of_pos hL_pos _
  have hu6 : u ^ (6 : ℕ) = L := by
    dsimp only [u]; rw [← Real.rpow_natCast, ← Real.rpow_mul hL_pos.le]; norm_num
  have hlogL_le : Real.log L ≤ 6 * u := by
    rw [← hu6, Real.log_pow]; push_cast; linarith [Real.log_le_sub_one_of_pos hu_pos]
  rw [le_div_iff₀ hlogL_pos]
  calc L ^ ((1 : ℝ) / 3) * Real.log L
      ≤ L ^ ((1 : ℝ) / 3) * (6 * u) :=
        mul_le_mul_of_nonneg_left hlogL_le (Real.rpow_nonneg hL_pos.le _)
    _ = 6 * (L ^ ((1 : ℝ) / 3) * L ^ ((1 : ℝ) / 6)) := by dsimp only [u]; ring
    _ = 6 * Real.sqrt L := by rw [← Real.rpow_add hL_pos, Real.sqrt_eq_rpow]; norm_num

/-- Decomposition and upper bound of the smooth coprime divisor quadruple sum into
`lowOrderModSumGen` and `highOrderSmoothSumGen` for $g \ge 2$ and
$\sqrt{\log x / \log g} \ge 2$. -/
theorem sum_smoothCoprimeModuli_card_dvd_le {g : ℕ} (hg : 2 ≤ g) {x : ℝ}
    (hy : 2 ≤ Real.sqrt (Real.log x / Real.log g)) :
    (∑ d ∈ smoothCoprimeModuli g x,
      ((ArithmeticFunction.moebius d : ℝ) ^ 2 / (d : ℝ)) *
        (((offDiagQuadBoxGen g x).filter fun mk ↦
          (d : ℤ) ∣ expQuadDiffGen g mk.1.1 mk.1.2 mk.2.1 mk.2.2).card : ℝ)) ≤
      1536 * (Real.log x) ^ 2 * lowOrderModSumGen g x +
        3840 * ((Real.log x) ^ 2 / Real.log (Real.log x)) * highOrderSmoothSumGen g x := by
  set y := Real.sqrt (Real.log x / Real.log g)
  have hlogg_pos : 0 < Real.log (g : ℝ) := Real.log_pos (by exact_mod_cast hg)
  have hlog2_le_g : Real.log 2 ≤ Real.log (g : ℝ) :=
    Real.log_le_log two_pos (by exact_mod_cast hg)
  have hratio_nn : 0 ≤ Real.log x / Real.log (g : ℝ) := by
    by_contra hneg
    linarith [Real.sqrt_eq_zero_of_nonpos (not_le.mp hneg).le]
  have hy_sq : y ^ 2 = Real.log x / Real.log (g : ℝ) := Real.sq_sqrt hratio_nn
  have hratio_ge4 : 4 ≤ Real.log x / Real.log (g : ℝ) := by nlinarith [hy]
  have hlogx_ge2 : 2 ≤ Real.log x := by
    linarith [(le_div_iff₀ hlogg_pos).mp hratio_ge4, Real.log_two_gt_d9]
  have hlogx_pos : 0 < Real.log x := by linarith
  have hinv_logg : (Real.log (g : ℝ))⁻¹ ≤ 4 := by
    rw [inv_le_comm₀ hlogg_pos (by norm_num)]; linarith [Real.log_two_gt_d9]
  have hy_sq_le : y ^ 2 ≤ 4 * Real.log x := by rw [hy_sq, div_eq_mul_inv]; nlinarith
  have hy_le_two_sqrt : y ≤ 2 * Real.sqrt (Real.log x) := by
    have hsqrt4 : Real.sqrt 4 = 2 := by
      rw [show (4 : ℝ) = 2 ^ (2 : ℕ) by norm_num, Real.sqrt_sq (by norm_num)]
    calc y = Real.sqrt (y ^ 2) := (Real.sqrt_sq (by linarith)).symm
      _ ≤ Real.sqrt (4 * Real.log x) := Real.sqrt_le_sqrt hy_sq_le
      _ = 2 * Real.sqrt (Real.log x) := by rw [Real.sqrt_mul (by norm_num), hsqrt4]
  have hM1_pow3 : ((expCutoffGen g x + 1 : ℕ) : ℝ) ^ 3 ≤ 8 * y ^ 3 := by
    have hM_le : (expCutoffGen g x : ℝ) ≤ y := by
      rw [expCutoffGen_def]; exact Nat.floor_le (by linarith)
    calc ((expCutoffGen g x + 1 : ℕ) : ℝ) ^ 3
        ≤ (2 * y) ^ 3 := pow_le_pow_left₀ (Nat.cast_nonneg _) (by push_cast; linarith) 3
      _ = 8 * y ^ 3 := by ring
  rw [← Finset.sum_filter_add_sum_filter_not (smoothCoprimeModuli g x)
    (fun d : ℕ ↦ (mulOrderMod g d : ℝ) ≤ y)]
  refine add_le_add ?_ ?_
  · rw [lowOrderModSumGen_def, Finset.mul_sum]
    refine Finset.sum_le_sum fun d hd ↦ ?_
    rcases Finset.mem_filter.mp hd with ⟨hmod, hord⟩
    have hcop := (mem_smoothCoprimeModuli_iff.mp hmod).2.1
    have hd1 : 1 ≤ d := pos_of_coprime_ge_two hg hcop
    have hd_pos : (0 : ℝ) < d := by exact_mod_cast hd1
    have hsqrte_pos : 0 < Real.sqrt (mulOrderMod g d) :=
      Real.sqrt_pos.mpr (by exact_mod_cast mulOrderMod_natCast_pos hd1 hcop)
    have hQ_le : (((offDiagQuadBoxGen g x).filter fun mk ↦
        (d : ℤ) ∣ expQuadDiffGen g mk.1.1 mk.1.2 mk.2.1 mk.2.2).card : ℝ) ≤
        1536 * (Real.log x) ^ 2 / Real.sqrt (mulOrderMod g d) := by
      have h1 := card_offDiagQuadBoxGen_dvd_le_of_fiber_le (g := g) (d := d) (x := x)
        (fun m₁ m₂ k₁ ↦ card_Iic_dvd_expQuadDiffGen_le_of_mulOrderMod_le hd1 hcop m₁ m₂ k₁ hy hord)
      have hy4 : 96 * y ^ 4 ≤ 1536 * (Real.log x) ^ 2 := by
        nlinarith [pow_le_pow_left₀ (sq_nonneg y) hy_sq_le 2]
      exact h1.trans <| (mul_le_mul_of_nonneg_right hM1_pow3 (by positivity)).trans <|
        (by ring_nf : 8 * y ^ 3 * (12 * y / Real.sqrt (mulOrderMod g d)) =
          96 * y ^ 4 / Real.sqrt (mulOrderMod g d)).le.trans
          (div_le_div_of_nonneg_right hy4 hsqrte_pos.le)
    have hmoeb_le : (ArithmeticFunction.moebius d : ℝ) ^ 2 / (d : ℝ) ≤ (d : ℝ)⁻¹ := by
      rw [moebius_sq_cast_real]; split_ifs <;> simp [one_div]
    exact (mul_le_mul hmoeb_le hQ_le (Nat.cast_nonneg _) (by positivity)).trans_eq
      (by field_simp [hd_pos.ne', hsqrte_pos.ne'])
  · have hhigh_eq : (smoothCoprimeModuli g x).filter
        (fun d : ℕ ↦ ¬ (mulOrderMod g d : ℝ) ≤ y) =
        (smoothCoprimeModuli g x).filter (fun d : ℕ ↦ y < (mulOrderMod g d : ℝ)) := by
      ext d; simp only [Finset.mem_filter, not_le]
    rw [hhigh_eq, highOrderSmoothSumGen_def, Finset.mul_sum]
    refine Finset.sum_le_sum fun d hd ↦ ?_
    rcases Finset.mem_filter.mp hd with ⟨hmod, hord⟩
    have hcop := (mem_smoothCoprimeModuli_iff.mp hmod).2.1
    have hd1 : 1 ≤ d := pos_of_coprime_ge_two hg hcop
    have hy3_le : y ^ 3 ≤ 8 * Real.log x * Real.sqrt (Real.log x) :=
      (pow_le_pow_left₀ (by linarith) hy_le_two_sqrt 3).trans_eq <| by
        rw [mul_pow, show (2 : ℝ) ^ 3 = 8 by norm_num, pow_succ, Real.sq_sqrt hlogx_pos.le]; ring
    have hy23_le : y ^ ((2 : ℝ) / 3) ≤
        12 * Real.sqrt (Real.log x) / Real.log (Real.log x) := by
      have h2_rpow : (2 : ℝ) ^ ((2 : ℝ) / 3) ≤ 2 :=
        (Real.rpow_le_rpow_of_exponent_le one_le_two (by norm_num)).trans_eq (Real.rpow_one 2)
      have hsqrt_rpow : (Real.sqrt (Real.log x)) ^ ((2 : ℝ) / 3) =
          (Real.log x) ^ ((1 : ℝ) / 3) := by
        rw [Real.sqrt_eq_rpow, ← Real.rpow_mul hlogx_pos.le]; norm_num
      calc y ^ ((2 : ℝ) / 3)
          ≤ (2 * Real.sqrt (Real.log x)) ^ ((2 : ℝ) / 3) :=
            Real.rpow_le_rpow (by linarith) hy_le_two_sqrt (by norm_num)
        _ = (2 : ℝ) ^ ((2 : ℝ) / 3) * (Real.log x) ^ ((1 : ℝ) / 3) := by
            rw [Real.mul_rpow two_pos.le (Real.sqrt_nonneg _), hsqrt_rpow]
        _ ≤ 2 * (6 * Real.sqrt (Real.log x) / Real.log (Real.log x)) :=
            mul_le_mul h2_rpow (rpow_one_third_le_six_mul_sqrt_div_log hlogx_ge2)
              (Real.rpow_nonneg hlogx_pos.le _) two_pos.le
        _ = 12 * Real.sqrt (Real.log x) / Real.log (Real.log x) := by ring
    have hQ_le : (((offDiagQuadBoxGen g x).filter fun mk ↦
        (d : ℤ) ∣ expQuadDiffGen g mk.1.1 mk.1.2 mk.2.1 mk.2.2).card : ℝ) ≤
        3840 * ((Real.log x) ^ 2 / Real.log (Real.log x)) := by
      have h1 := card_offDiagQuadBoxGen_dvd_le_of_fiber_le (g := g) (d := d) (x := x)
        (fun m₁ m₂ k₁ ↦
          card_Iic_dvd_expQuadDiffGen_le_of_le_mulOrderMod hd1 hcop m₁ m₂ k₁ hy hord.le)
      calc (((offDiagQuadBoxGen g x).filter fun mk ↦
              (d : ℤ) ∣ expQuadDiffGen g mk.1.1 mk.1.2 mk.2.1 mk.2.2).card : ℝ)
          ≤ (8 * y ^ 3) * (5 * y ^ ((2 : ℝ) / 3)) :=
            h1.trans (mul_le_mul_of_nonneg_right hM1_pow3 (by positivity))
        _ = 40 * (y ^ 3 * y ^ ((2 : ℝ) / 3)) := by ring
        _ ≤ 40 * ((8 * Real.log x * Real.sqrt (Real.log x)) *
              (12 * Real.sqrt (Real.log x) / Real.log (Real.log x))) :=
            mul_le_mul_of_nonneg_left
              (mul_le_mul hy3_le hy23_le (by positivity) (by positivity)) (by norm_num)
        _ = 3840 * ((Real.log x) ^ 2 / Real.log (Real.log x)) := by
            have hsq := Real.sq_sqrt hlogx_pos.le
            calc 40 * ((8 * Real.log x * Real.sqrt (Real.log x)) *
                  (12 * Real.sqrt (Real.log x) / Real.log (Real.log x)))
                = 3840 * (Real.log x * (Real.sqrt (Real.log x) ^ 2) / Real.log (Real.log x)) := by
                    ring
              _ = 3840 * ((Real.log x) ^ 2 / Real.log (Real.log x)) := by rw [hsq, sq]
    exact (mul_le_mul_of_nonneg_left hQ_le
      (div_nonneg (sq_nonneg _) (Nat.cast_nonneg d))).trans_eq (by ring)

/-- Base-$2$ decomposition and upper bound of the smooth odd divisor quadruple sum into
$S_1(x)$ (`lowOrderModSum`) and $S_2(x)$ (`highOrderSmoothSum`). -/
theorem sum_smoothOddModuli_card_dvd_le {x : ℝ}
    (hy : 2 ≤ Real.sqrt (Real.log x / Real.log 2)) :
    (∑ d ∈ smoothOddModuli x,
      ((ArithmeticFunction.moebius d : ℝ) ^ 2 / (d : ℝ)) *
        (((offDiagQuadBox x).filter fun mk ↦
          (d : ℤ) ∣ expQuadDiff mk.1.1 mk.1.2 mk.2.1 mk.2.2).card : ℝ)) ≤
      1536 * (Real.log x) ^ 2 * lowOrderModSum x +
        3840 * ((Real.log x) ^ 2 / Real.log (Real.log x)) * highOrderSmoothSum x := by
  rw [smoothOddModuli_eq_smoothCoprimeModuli_two, offDiagQuadBox_def, lowOrderModSum_def,
    highOrderSmoothSum_def]
  simp_rw [expQuadDiff_eq_gen]
  exact sum_smoothCoprimeModuli_card_dvd_le (le_refl 2) (by simpa using hy)

/-- Off-diagonal small-prime singular-series bound for general base $g \ge 2$. -/
theorem exists_sum_offDiagQuadBoxGen_small_coprime_prod_le {g : ℕ} (hg : 2 ≤ g) :
    ∃ C > 0, ∀ᶠ x : ℝ in Filter.atTop,
      (∑ mk ∈ offDiagQuadBoxGen g x,
        ∏ p ∈ (expQuadDiffGen g mk.1.1 mk.1.2 mk.2.1 mk.2.2).natAbs.primeFactors.filter
          (fun p : ℕ ↦ ¬ p ∣ g ∧ (p : ℝ) < Real.log x), (1 + (p : ℝ)⁻¹)) ≤
        C * (Real.log x) ^ 2 := by
  obtain ⟨C₁, hC₁, hS₁⟩ := exists_lowOrderModSumGen_le hg
  let C₂ : ℝ := Real.exp (EulerProduct.meisselMertensConstant + 16 / Real.log 2)
  have hC₂_pos : 0 < C₂ := Real.exp_pos _
  refine ⟨1536 * C₁ + 3840 * C₂, by positivity, ?_⟩
  have hlogg_pos : 0 < Real.log (g : ℝ) := Real.log_pos (by exact_mod_cast hg)
  filter_upwards [eventually_ge_atTop (max 3 (Real.exp (4 * Real.log (g : ℝ))))] with x hx
  have hx3 : 3 ≤ x := (le_max_left _ _).trans hx
  have hratio_ge4 : 4 ≤ Real.log x / Real.log (g : ℝ) := by
    rw [le_div_iff₀ hlogg_pos]
    simpa only [Real.log_exp] using Real.log_le_log (Real.exp_pos _) ((le_max_right _ _).trans hx)
  have hy : 2 ≤ Real.sqrt (Real.log x / Real.log (g : ℝ)) := by
    rw [show (2 : ℝ) = Real.sqrt 4 by
      rw [show (4 : ℝ) = 2 ^ (2 : ℕ) by norm_num, Real.sqrt_sq (by norm_num)]]
    exact Real.sqrt_le_sqrt hratio_ge4
  have hlogx_ge2 : 2 ≤ Real.log x := by
    have hlog2_le_g : Real.log 2 ≤ Real.log (g : ℝ) :=
      Real.log_le_log two_pos (by exact_mod_cast hg)
    linarith [(le_div_iff₀ hlogg_pos).mp hratio_ge4, Real.log_two_gt_d9]
  have hloglog_pos : 0 < Real.log (Real.log x) := Real.log_pos (by linarith)
  rw [sum_offDiagQuadBoxGen_prod_eq_sum_smoothCoprimeModuli hg (by linarith) (by linarith)]
  refine (sum_smoothCoprimeModuli_card_dvd_le hg hy).trans ?_
  have hterm1 : 1536 * (Real.log x) ^ 2 * lowOrderModSumGen g x ≤
      1536 * C₁ * (Real.log x) ^ 2 :=
    (mul_le_mul_of_nonneg_left (hS₁ x) (by positivity)).trans_eq (by ring)
  have hS₂ : highOrderSmoothSumGen g x ≤ C₂ * Real.log (Real.log x) :=
    highOrderSmoothSumGen_le_mul_log_log hg hlogx_ge2
  have hterm2 : 3840 * ((Real.log x) ^ 2 / Real.log (Real.log x)) * highOrderSmoothSumGen g x ≤
      3840 * C₂ * (Real.log x) ^ 2 :=
    (mul_le_mul_of_nonneg_left hS₂ (by positivity)).trans_eq
      (by field_simp [hloglog_pos.ne'])
  linarith

/-- Base-$2$ off-diagonal small-odd-prime singular-series bound. -/
theorem exists_sum_offDiagQuadBox_small_odd_prod_le :
    ∃ C > 0, ∀ᶠ x : ℝ in Filter.atTop,
      (∑ mk ∈ offDiagQuadBox x,
        ∏ p ∈ (expQuadDiff mk.1.1 mk.1.2 mk.2.1 mk.2.2).natAbs.primeFactors.filter
          (fun p : ℕ ↦ 2 < p ∧ (p : ℝ) < Real.log x), (1 + (p : ℝ)⁻¹)) ≤
        C * (Real.log x) ^ 2 := by
  obtain ⟨C, hC, hev⟩ := exists_sum_offDiagQuadBoxGen_small_coprime_prod_le (le_refl 2)
  refine ⟨C, hC, hev.mono fun x hx ↦ ?_⟩
  rw [offDiagQuadBox_def]; simp_rw [expQuadDiff_eq_gen]
  refine (Finset.sum_congr rfl fun mk _ ↦ ?_).le.trans hx
  congr 1; ext p; simp only [Finset.mem_filter]
  exact and_congr_right fun hp ↦ and_congr_left fun _ ↦
    (prime_not_dvd_two_iff (Nat.prime_of_mem_primeFactors hp)).symm

/-- Full off-diagonal singular-series sum bound $\sum_{h \ne 0} \prod_{p \mid |h|} (1 + 1 / p)
\ll_g (\log x)^2$ for general base $g \ge 2$. -/
theorem exists_sum_offDiagQuadBoxGen_prod_le {g : ℕ} (hg : 2 ≤ g) :
    ∃ C > 0, ∀ᶠ x : ℝ in Filter.atTop,
      (∑ mk ∈ offDiagQuadBoxGen g x,
        ∏ p ∈ (expQuadDiffGen g mk.1.1 mk.1.2 mk.2.1 mk.2.2).natAbs.primeFactors,
          (1 + (p : ℝ)⁻¹)) ≤
        C * (Real.log x) ^ 2 := by
  obtain ⟨C₀, hC₀, hev⟩ := exists_sum_offDiagQuadBoxGen_small_coprime_prod_le hg
  let Pg : ℝ := ∏ p ∈ g.primeFactors, (1 + (p : ℝ)⁻¹)
  have hPg_pos : 0 < Pg := Finset.prod_pos fun _ _ ↦ by positivity
  let Lc : ℝ := Real.exp (2 / Real.log 2)
  have hLc_pos : 0 < Lc := Real.exp_pos _
  refine ⟨Pg * Lc * C₀, by positivity, ?_⟩
  filter_upwards [hev, eventually_ge_atTop (Real.exp 2)] with x hsmall hx_exp2
  have hx1 : 1 ≤ x := (Real.one_le_exp (by norm_num : (0 : ℝ) ≤ 2)).trans hx_exp2
  have hx_pos : 0 < x := by linarith
  have hlog2 : 2 ≤ Real.log x := (Real.le_log_iff_exp_le hx_pos).mpr hx_exp2
  have hterm : ∀ mk ∈ offDiagQuadBoxGen g x,
      (∏ p ∈ (expQuadDiffGen g mk.1.1 mk.1.2 mk.2.1 mk.2.2).natAbs.primeFactors,
        (1 + (p : ℝ)⁻¹)) ≤
      Pg * Lc *
        ∏ p ∈ (expQuadDiffGen g mk.1.1 mk.1.2 mk.2.1 mk.2.2).natAbs.primeFactors.filter
          (fun p : ℕ ↦ ¬ p ∣ g ∧ (p : ℝ) < Real.log x), (1 + (p : ℝ)⁻¹) := fun mk hmk ↦ by
    rcases mem_offDiagQuadBoxGen_iff.mp hmk with ⟨hbox, hne⟩
    set H := (expQuadDiffGen g mk.1.1 mk.1.2 mk.2.1 mk.2.2).natAbs
    have h1 := prod_primeFactors_le_mul_coprime (by omega : 1 ≤ g) H
    rw [prod_coprime_primeFactors_split_log g H x] at h1
    obtain ⟨hl1, hl2⟩ := prod_primeFactors_ge_log_le hx_pos (Int.natAbs_pos.mpr hne)
      (expQuadDiffGen_natAbs_lt_two_mul hg hx1 hbox).le hlog2
    have hlarge : (∏ p ∈ H.primeFactors.filter
        (fun p : ℕ ↦ ¬ p ∣ g ∧ Real.log x ≤ (p : ℝ)), (1 + (p : ℝ)⁻¹)) ≤ Lc :=
      (prod_one_add_inv_subset fun p hp ↦
        Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hp).1, (Finset.mem_filter.mp hp).2.2⟩).trans
        (hl1.trans hl2)
    exact h1.trans <| (mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left hlarge (Finset.prod_nonneg fun _ _ ↦ by positivity))
      hPg_pos.le).trans_eq (by ring)
  exact (Finset.sum_le_sum hterm).trans <|
    (Finset.mul_sum _ _ _).symm.le.trans <|
      (mul_le_mul_of_nonneg_left hsmall (by positivity)).trans_eq (by ring)

/-- Base-$2$ full off-diagonal singular-series sum bound
$\sum_{h \ne 0} \prod_{p \mid |h|} (1 + 1 / p) \ll (\log x)^2$. -/
theorem exists_sum_offDiagQuadBox_prod_le :
    ∃ C > 0, ∀ᶠ x : ℝ in Filter.atTop,
      (∑ mk ∈ offDiagQuadBox x,
        ∏ p ∈ (expQuadDiff mk.1.1 mk.1.2 mk.2.1 mk.2.2).natAbs.primeFactors,
          (1 + (p : ℝ)⁻¹)) ≤
        C * (Real.log x) ^ 2 := by
  obtain ⟨C, hC, hev⟩ := exists_sum_offDiagQuadBoxGen_prod_le (le_refl 2)
  refine ⟨C, hC, hev.mono fun x hx ↦ ?_⟩
  rw [offDiagQuadBox_def]; simp_rw [expQuadDiff_eq_gen]; exact hx

/-- Linear upper bound on the second moment of `repCountGen g` for every integer base $g \ge 2$:
$\sum_{1 \le n \le \lfloor x \rfloor_+} r_g(n)^2 \ll_g x$. -/
theorem exists_sum_sq_repCountGen_le {g : ℕ} (hg : 2 ≤ g) :
    ∃ C > 0, ∀ᶠ x : ℝ in Filter.atTop,
      (∑ n ∈ Finset.Icc 1 ⌊x⌋₊, (repCountGen g n : ℝ) ^ 2) ≤ C * x := by
  obtain ⟨C_diag, hC_diag, hev_diag⟩ := exists_diag_quadBoxGen_mul_primeCounting_le hg
  obtain ⟨C_off, hC_off, hev_off⟩ := exists_sum_offDiagQuadBoxGen_prod_le hg
  refine ⟨C_diag + (2 : ℝ) ^ 12 * C_off, by positivity, ?_⟩
  filter_upwards [hev_diag, hev_off, eventually_ge_atTop (3 : ℝ)] with x hdiag hoff hx3
  have hlogx_pos : 0 < Real.log x := Real.log_pos (by linarith)
  have hoff_term : (2 : ℝ) ^ 12 * (x / (Real.log x) ^ 2) *
      (∑ mk ∈ offDiagQuadBoxGen g x,
        ∏ p ∈ (expQuadDiffGen g mk.1.1 mk.1.2 mk.2.1 mk.2.2).natAbs.primeFactors,
          (1 + (p : ℝ)⁻¹)) ≤ (2 : ℝ) ^ 12 * C_off * x :=
    (mul_le_mul_of_nonneg_left hoff (by positivity)).trans_eq (by field_simp [hlogx_pos.ne'])
  exact (sum_sq_repCountGen_le_diag_add_offDiag hg hx3).trans <|
    (add_le_add hdiag hoff_term).trans_eq (by ring)

/-- Linear upper bound on the second moment of `repCount`:
$\sum_{1 \le n \le \lfloor x \rfloor_+} r(n)^2 \ll x$. -/
theorem exists_sum_sq_repCount_le :
    ∃ C > 0, ∀ᶠ x : ℝ in Filter.atTop,
      (∑ n ∈ Finset.Icc 1 ⌊x⌋₊, (repCount n : ℝ) ^ 2) ≤ C * x := by
  obtain ⟨C, hC, hev⟩ := exists_sum_sq_repCountGen_le (le_refl 2)
  exact ⟨C, hC, hev.mono fun x hx ↦ by simpa only [repCount_def] using hx⟩

end Papers.arxiv_2201_12783
