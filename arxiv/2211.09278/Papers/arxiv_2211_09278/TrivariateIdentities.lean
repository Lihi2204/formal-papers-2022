module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Claudio Pita-Ruiz, "On bi-variate
   poly-Bernoulli polynomials", arXiv:2211.09278, https://arxiv.org/abs/2211.09278, DOI:
   https://doi.org/10.46298/cm.10327. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Papers.arxiv_2211_09278.SecondRecurrence

/-!
# Trivariate Poly-Bernoulli Recurrences, Index-Shift Identities, and Multivariate Bridges

This module formalizes univariate sign-convention bridges to `Bernoulli.polyBernoulli` and
`Polynomial.polyBernoulli`, single-axis multivariate specialization, coordinate permutation
invariance, bivariate reduction, $n$-variable index-shift identities, and the four $3$-variable
recurrence and index-shift families at the end of Section 4 of Claudio Pita-Ruiz, *On bi-variate
poly-Bernoulli polynomials* (`arXiv:2211.09278`), over commutative $\mathbb{Q}$-algebras $R$,
proved under standard Lean axioms.

## Main declarations

- `polyBernoulliNum_natCast_eq_neg_one_pow_mul_polyBernoulli`, `polyBernoulliUniPoly_natCast_eq`,
  `polyBernoulliMulti_update_zero`, `polyBernoulliMulti_one_update_zero`: sign-convention bridges
  and single-axis multivariate specialization.
- `multiGenStirlingSecond_perm`, `polyBernoulliMulti_perm`,
  `multiGenStirlingSecond_fin_three_eq_sum_genStirlingSecond`, `polyBernoulliTrivar_eq_sum_bivar`:
  coordinate permutation symmetry and bivariate reduction.
- `trivar_prop4_2`, `trivar_prop4_1`, `erratum_trivar_b_unsummed_counterexample`,
  `polyBernoulliMulti_alt_index_shift`, `polyBernoulliMulti_sub_pow_index_shift`,
  `trivar_alt_index_shift`, `trivar_sub_pow_index_shift`: $3$-variable generalized recurrences and
  $n$-variable / $3$-variable binomial index-shift identities.

## Source correspondence

Source: `CiM_760_Pita_Ruiz.tex` (`arXiv:2211.09278v2`):
- Section 1 (L86–96, L102–108): `polyBernoulliNum_natCast_eq_neg_one_pow_mul_polyBernoulli`,
  `polyBernoulliUniPoly_natCast_eq`, `polyBernoulliUni_natCast_eq`,
  `polyBernoulliMulti_update_zero`, `polyBernoulliMulti_one_update_zero`,
  `polyBernoulliTrivar_single_fst`, `polyBernoulliTrivar_single_snd`,
  `polyBernoulliTrivar_single_trd`.
- Section 4 (L945–1031): `multiGenStirlingSecond_perm`, `polyBernoulliMulti_perm`,
  `polyBernoulliTrivar_swap₁₂`, `polyBernoulliTrivar_swap₂₃`, `polyBernoulliTrivar_swap₁₃`,
  `multiGenStirlingSecond_fin_three_eq_sum_genStirlingSecond`, `polyBernoulliTrivar_eq_sum_bivar`,
  `trivar_prop4_2` (`(a)`), `trivar_prop4_1` and `erratum_trivar_b_unsummed_counterexample` (`(b)`),
  `polyBernoulliMulti_alt_index_shift` and `trivar_alt_index_shift` (`(c)`),
  `polyBernoulliMulti_sub_pow_index_shift` and `trivar_sub_pow_index_shift` (`(d)`).

## Formalization Notes

In Section 4, item `(b)` (`CiM_760_Pita_Ruiz.tex`, lines 986–988 of `arXiv:2211.09278v2`), there is
a statement discrepancy in the fourth displayed expression: the outer summation
$\sum_{l=0}^{p_1 + p_2 + p_3}$ is omitted before $\sum_{j_1=0}^{p_1} \sum_{j_2=0}^{p_2}
\sum_{j_3=0}^{p_3}$, leaving $l$ unbound. Restoring $\sum_{l=0}^{p_1 + p_2 + p_3}$ gives
`trivar_prop4_1`; `erratum_trivar_b_unsummed_counterexample` proves at $(1, 1, 1, 1, 1, 1, 2, 3)$
over $\mathbb{Q}$ that the unsummed triple sum differs from the differential sum for all $l \in
\mathbb{N}$.
-/

public section

open Finset Polynomial

namespace Papers.arxiv_2211_09278

variable {R : Type*} [CommRing R] [Algebra ℚ R]

/-! ### Upstream Poly-Bernoulli Bridges and Single-Axis Multivariate Reduction -/

/-- Sign-convention bridge from `polyBernoulliNum (k : ℤ) p` to `Bernoulli.polyBernoulli k p`. -/
theorem polyBernoulliNum_natCast_eq_neg_one_pow_mul_polyBernoulli (k p : ℕ) :
    polyBernoulliNum (k : ℤ) p = (-1 : ℚ) ^ p * Bernoulli.polyBernoulli k p := by
  rw [polyBernoulliNum_eq_neg_one_pow_mul_intPolyBernoulli, Bernoulli.intPolyBernoulli_natCast]

/-- Polynomial bridge from `polyBernoulliUniPoly (k : ℤ) p` to `Polynomial.polyBernoulli k p`
under $X \mapsto -X$ and $(-1)^p$. -/
theorem polyBernoulliUniPoly_natCast_eq (k p : ℕ) :
    polyBernoulliUniPoly (k : ℤ) p =
      (-1 : ℚ[X]) ^ p * (Polynomial.polyBernoulli k p).comp (-Polynomial.X) := by
  rw [polyBernoulliUniPoly_def, Polynomial.polyBernoulli_def, Polynomial.sum_comp, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  have hjp : j ≤ p := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
  have hpow : (-1 : ℚ) ^ p * (-1 : ℚ) ^ (p - j) = (-1 : ℚ) ^ j := by
    rw [← pow_add, show p + (p - j) = 2 * (p - j) + j by omega, pow_add, pow_mul]; norm_num
  have hnegX : (-X : ℚ[X]) ^ (p - j) = C ((-1 : ℚ) ^ (p - j)) * X ^ (p - j) := by
    rw [show (-X : ℚ[X]) = C (-1 : ℚ) * X by simp, mul_pow, ← map_pow]
  rw [polyBernoulliNum_natCast_eq_neg_one_pow_mul_polyBernoulli, monomial_comp, hnegX,
    show (-1 : ℚ[X]) ^ p = C ((-1 : ℚ) ^ p) by simp, ← C_mul_X_pow_eq_monomial]
  simp only [← mul_assoc, ← C_mul]
  congr 2; linear_combination (p.choose j : ℚ) * Bernoulli.polyBernoulli k j * hpow.symm

/-- Evaluation bridge between `polyBernoulliUni (k : ℤ) p x` and `Polynomial.polyBernoulli k p`. -/
theorem polyBernoulliUni_natCast_eq (k p : ℕ) (x : R) :
    polyBernoulliUni (k : ℤ) p x = (-1 : R) ^ p * aeval (-x) (Polynomial.polyBernoulli k p) := by
  rw [← aeval_polyBernoulliUniPoly, polyBernoulliUniPoly_natCast_eq, map_mul, map_pow, map_neg,
    map_one, aeval_comp, map_neg, aeval_X]

private lemma multiGenStirlingSecond_update_zero {n : ℕ} (i : Fin n) (r : ℕ) (x : Fin n → R)
    (l : ℕ) :
    multiGenStirlingSecond x (Function.update 0 i r) l = uniGenStirlingSecond 1 (x i) r l := by
  rw [multiGenStirlingSecond_def, uniGenStirlingSecond_def, genStirlingSecond_def]; congr 1
  refine sum_congr rfl fun j _ ↦ ?_
  rw [prod_eq_single i (fun m _ hmi ↦ by simp [Function.update_of_ne hmi]) (by simp)]
  simp [mul_assoc]

/-- Single-nonzero-degree specialization of `polyBernoulliMulti` to `polyBernoulliUni`. -/
theorem polyBernoulliMulti_update_zero (k : ℤ) {n : ℕ} (i : Fin n) (r : ℕ) (x : Fin n → R) :
    polyBernoulliMulti k (Function.update 0 i r) x = polyBernoulliUni k r (x i) := by
  have hsum : ∑ m : Fin n, Function.update (0 : Fin n → ℕ) i r m = r := by
    rw [sum_eq_single i (fun m _ hmi ↦ by simp [Function.update_of_ne hmi]) (by simp)]; simp
  rw [polyBernoulliMulti_def, polyBernoulliUni_def, hsum]
  exact sum_congr rfl fun l _ ↦ by rw [multiGenStirlingSecond_update_zero]

/-- At order $k = 1$, a single-nonzero-degree `polyBernoulliMulti` evaluates `bernoulli r`. -/
theorem polyBernoulliMulti_one_update_zero {n : ℕ} (i : Fin n) (r : ℕ) (x : Fin n → R) :
    polyBernoulliMulti 1 (Function.update 0 i r) x = aeval (x i) (bernoulli r) := by
  rw [polyBernoulliMulti_update_zero, polyBernoulliUni_one_left]

/-- Single-axis specialization $B_{p_1, 0, 0}^{(k)}(x_1, x_2, x_3) = B_{p_1}^{(k)}(x_1)$. -/
theorem polyBernoulliTrivar_single_fst (k : ℤ) (p₁ : ℕ) (x₁ x₂ x₃ : R) :
    polyBernoulliTrivar k p₁ 0 0 x₁ x₂ x₃ = polyBernoulliUni k p₁ x₁ := by
  rw [polyBernoulliTrivar_def, show (![p₁, 0, 0] : Fin 3 → ℕ) = Function.update (0 : Fin 3 → ℕ) 0 p₁
    by ext j; fin_cases j <;> rfl, polyBernoulliMulti_update_zero]; rfl

/-- Single-axis specialization $B_{0, p_2, 0}^{(k)}(x_1, x_2, x_3) = B_{p_2}^{(k)}(x_2)$. -/
theorem polyBernoulliTrivar_single_snd (k : ℤ) (p₂ : ℕ) (x₁ x₂ x₃ : R) :
    polyBernoulliTrivar k 0 p₂ 0 x₁ x₂ x₃ = polyBernoulliUni k p₂ x₂ := by
  rw [polyBernoulliTrivar_def, show (![0, p₂, 0] : Fin 3 → ℕ) = Function.update (0 : Fin 3 → ℕ) 1 p₂
    by ext j; fin_cases j <;> rfl, polyBernoulliMulti_update_zero]; rfl

/-- Single-axis specialization $B_{0, 0, p_3}^{(k)}(x_1, x_2, x_3) = B_{p_3}^{(k)}(x_3)$. -/
theorem polyBernoulliTrivar_single_trd (k : ℤ) (p₃ : ℕ) (x₁ x₂ x₃ : R) :
    polyBernoulliTrivar k 0 0 p₃ x₁ x₂ x₃ = polyBernoulliUni k p₃ x₃ := by
  rw [polyBernoulliTrivar_def, show (![0, 0, p₃] : Fin 3 → ℕ) = Function.update (0 : Fin 3 → ℕ) 2 p₃
    by ext j; fin_cases j <;> rfl, polyBernoulliMulti_update_zero]; rfl

/-! ### Coordinate Permutation Symmetry and Bivariate Reduction -/

private lemma vec3_swap₁₂ {α : Type*} (a b c : α) :
    (![b, a, c] : Fin 3 → α) = ![a, b, c] ∘ Equiv.swap 0 1 := by ext i; fin_cases i <;> rfl

private lemma vec3_swap₁₃ {α : Type*} (a b c : α) :
    (![c, b, a] : Fin 3 → α) = ![a, b, c] ∘ Equiv.swap 0 2 := by ext i; fin_cases i <;> rfl

/-- Simultaneous permutation of coordinates and exponents fixes `multiGenStirlingSecond`. -/
theorem multiGenStirlingSecond_perm {n : ℕ} (σ : Equiv.Perm (Fin n)) (x : Fin n → R)
    (p : Fin n → ℕ) (l : ℕ) :
    multiGenStirlingSecond (x ∘ σ) (p ∘ σ) l = multiGenStirlingSecond x p l := by
  rw [multiGenStirlingSecond_def, multiGenStirlingSecond_def]; congr 1
  exact Finset.sum_congr rfl fun j _ ↦
    congrArg _ (Equiv.prod_comp σ fun i ↦ (((l - j : ℕ) : R) + x i) ^ p i)

/-- Simultaneous permutation of degrees and variables leaves `polyBernoulliMulti` invariant. -/
theorem polyBernoulliMulti_perm (k : ℤ) {n : ℕ} (σ : Equiv.Perm (Fin n)) (p : Fin n → ℕ)
    (x : Fin n → R) : polyBernoulliMulti k (p ∘ σ) (x ∘ σ) = polyBernoulliMulti k p x := by
  have hsum : ∑ i : Fin n, (p ∘ σ) i = ∑ i : Fin n, p i := Equiv.sum_comp σ p
  rw [polyBernoulliMulti_def, polyBernoulliMulti_def, hsum]
  exact sum_congr rfl fun l _ ↦ by rw [multiGenStirlingSecond_perm]

/-- Symmetry of `polyBernoulliTrivar` under swapping coordinates $1$ and $2$. -/
theorem polyBernoulliTrivar_swap₁₂ (k : ℤ) (p₁ p₂ p₃ : ℕ) (x₁ x₂ x₃ : R) :
    polyBernoulliTrivar k p₁ p₂ p₃ x₁ x₂ x₃ = polyBernoulliTrivar k p₂ p₁ p₃ x₂ x₁ x₃ := by
  rw [polyBernoulliTrivar_def, polyBernoulliTrivar_def, vec3_swap₁₂ p₁, vec3_swap₁₂ x₁,
    polyBernoulliMulti_perm]

/-- Symmetry of `polyBernoulliTrivar` under swapping coordinates $2$ and $3$. -/
theorem polyBernoulliTrivar_swap₂₃ (k : ℤ) (p₁ p₂ p₃ : ℕ) (x₁ x₂ x₃ : R) :
    polyBernoulliTrivar k p₁ p₂ p₃ x₁ x₂ x₃ = polyBernoulliTrivar k p₁ p₃ p₂ x₁ x₃ x₂ := by
  rw [polyBernoulliTrivar_def, polyBernoulliTrivar_def,
    show ![p₁, p₃, p₂] = ![p₁, p₂, p₃] ∘ Equiv.swap 1 2 by ext i; fin_cases i <;> rfl,
    show ![x₁, x₃, x₂] = ![x₁, x₂, x₃] ∘ Equiv.swap 1 2 by ext i; fin_cases i <;> rfl,
    polyBernoulliMulti_perm]

/-- Symmetry of `polyBernoulliTrivar` under swapping coordinates $1$ and $3$. -/
theorem polyBernoulliTrivar_swap₁₃ (k : ℤ) (p₁ p₂ p₃ : ℕ) (x₁ x₂ x₃ : R) :
    polyBernoulliTrivar k p₁ p₂ p₃ x₁ x₂ x₃ = polyBernoulliTrivar k p₃ p₂ p₁ x₃ x₂ x₁ := by
  rw [polyBernoulliTrivar_def, polyBernoulliTrivar_def, vec3_swap₁₃ p₁, vec3_swap₁₃ x₁,
    polyBernoulliMulti_perm]

/-- Binomial reduction of $3$-variable generalized Stirling numbers to `genStirlingSecond`. -/
theorem multiGenStirlingSecond_fin_three_eq_sum_genStirlingSecond
    (x₁ x₂ x₃ : R) (p₁ p₂ p₃ l : ℕ) :
    multiGenStirlingSecond ![x₁, x₂, x₃] ![p₁, p₂, p₃] l =
      ∑ j₃ ∈ range (p₃ + 1), (p₃.choose j₃ : R) * (x₃ - x₂) ^ (p₃ - j₃) *
        genStirlingSecond 1 x₁ 1 x₂ (p₂ + j₃) p₁ l := by
  rw [multiGenStirlingSecond_def]
  have hterm : ∀ j : ℕ, (-1 : R) ^ j * (l.choose j : R) *
      ∏ i : Fin 3, (((l - j : ℕ) : R) + ![x₁, x₂, x₃] i) ^ (![p₁, p₂, p₃] i) =
      ∑ j₃ ∈ range (p₃ + 1), (p₃.choose j₃ : R) * (x₃ - x₂) ^ (p₃ - j₃) *
        ((-1 : R) ^ j * (l.choose j : R) * (1 * ((l - j : ℕ) : R) + x₁) ^ p₁ *
          (1 * ((l - j : ℕ) : R) + x₂) ^ (p₂ + j₃)) := fun j ↦ by
    rw [Fin.prod_univ_three]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.tail_cons,
      Matrix.head_cons, one_mul]
    rw [show ((l - j : ℕ) : R) + x₃ = (((l - j : ℕ) : R) + x₂) + (x₃ - x₂) by ring,
      add_pow (((l - j : ℕ) : R) + x₂) (x₃ - x₂) p₃, mul_sum, mul_sum]
    exact sum_congr rfl fun j₃ _ ↦ by rw [pow_add (((l - j : ℕ) : R) + x₂) p₂ j₃]; ring
  simp_rw [hterm]; rw [sum_comm, mul_sum]
  exact sum_congr rfl fun j₃ _ ↦ by rw [genStirlingSecond_def, ← mul_sum]; ring

/-- Binomial reduction of $3$-variable poly-Bernoulli polynomials to `polyBernoulliBivar`. -/
theorem polyBernoulliTrivar_eq_sum_bivar (k : ℤ) (p₁ p₂ p₃ : ℕ) (x₁ x₂ x₃ : R) :
    polyBernoulliTrivar k p₁ p₂ p₃ x₁ x₂ x₃ =
      ∑ j₃ ∈ range (p₃ + 1), (p₃.choose j₃ : R) * (x₃ - x₂) ^ (p₃ - j₃) *
        polyBernoulliBivar k p₁ (p₂ + j₃) x₁ x₂ := by
  have hdeg : ∑ i : Fin 3, (![p₁, p₂, p₃] : Fin 3 → ℕ) i = p₁ + p₂ + p₃ := by
    rw [Fin.sum_univ_three]; simp [add_assoc]
  rw [polyBernoulliTrivar_def, polyBernoulliMulti_def, hdeg]
  simp_rw [multiGenStirlingSecond_fin_three_eq_sum_genStirlingSecond, sum_mul]
  rw [sum_comm]; refine sum_congr rfl fun j₃ hj₃ ↦ ?_
  have hj₃p : j₃ ≤ p₃ := Nat.lt_succ_iff.mp (mem_range.mp hj₃)
  rw [show (∑ l ∈ range (p₁ + p₂ + p₃ + 1),
      (p₃.choose j₃ : R) * (x₃ - x₂) ^ (p₃ - j₃) * genStirlingSecond 1 x₁ 1 x₂ (p₂ + j₃) p₁ l *
        (-1 : R) ^ l * (l.factorial : R) * algebraMap ℚ R (1 / ((l + 1 : ℚ) ^ k))) =
    (p₃.choose j₃ : R) * (x₃ - x₂) ^ (p₃ - j₃) * ∑ l ∈ range (p₁ + p₂ + p₃ + 1),
      genStirlingSecond 1 x₁ 1 x₂ (p₂ + j₃) p₁ l * (-1 : R) ^ l * (l.factorial : R) *
        algebraMap ℚ R (1 / ((l + 1 : ℚ) ^ k)) by
      rw [mul_sum]; exact sum_congr rfl fun l _ ↦ by ring, polyBernoulliBivar_def]
  congr 1; refine (sum_subset (range_mono (by omega)) fun l _ hlj ↦ ?_).symm
  rw [genStirlingSecond_eq_zero_of_lt (by simp only [mem_range, not_lt] at hlj; omega),
    zero_mul, zero_mul, zero_mul]

/-! ### Generalized Recurrences for 3-Variable Poly-Bernoulli Polynomials -/

private lemma multiGenStirlingSecond_fin_three_eq_triple_sum (y₁ y₂ y₃ : R) (p₁ p₂ p₃ l : ℕ) :
    multiGenStirlingSecond ![y₁, y₂, y₃] ![p₁, p₂, p₃] l =
      ∑ j₁ ∈ range (p₁ + 1), ∑ j₂ ∈ range (p₂ + 1), ∑ j₃ ∈ range (p₃ + 1),
        (p₁.choose j₁ : R) * (p₂.choose j₂ : R) * (p₃.choose j₃ : R) * y₁ ^ (p₁ - j₁) *
          y₂ ^ (p₂ - j₂) * y₃ ^ (p₃ - j₃) * (Nat.stirlingSecond (j₁ + j₂ + j₃) l : R) := by
  rw [multiGenStirlingSecond_eq_sum_stirlingSecond]
  let f : ℕ × ℕ × ℕ → Fin 3 → ℕ := fun j ↦ ![j.1, j.2.1, j.2.2]
  refine ((sum_nbij (s := range (p₁ + 1) ×ˢ (range (p₂ + 1) ×ˢ range (p₃ + 1))) f
    (fun j hj ↦ ?_) (fun j₁ _ j₂ _ heq ↦ ?_) (fun q hq ↦ ?_) fun _ _ ↦ rfl).symm).trans ?_
  · simp only [mem_product, mem_range] at hj
    rw [Fintype.mem_piFinset]; intro i; fin_cases i <;> simp [f, hj]
  · have h0 := congrFun heq 0; have h1 := congrFun heq 1; have h2 := congrFun heq 2
    simp only [f, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.tail_cons, Matrix.head_cons] at h0 h1 h2
    exact Prod.ext h0 (Prod.ext h1 h2)
  · rw [mem_coe, Fintype.mem_piFinset] at hq
    refine ⟨(q 0, q 1, q 2), ?_, by ext i; fin_cases i <;> rfl⟩
    rw [mem_coe, mem_product, mem_product]; exact ⟨hq 0, hq 1, hq 2⟩
  · rw [sum_product]; refine sum_congr rfl fun j₁ _ ↦ ?_
    rw [sum_product]; refine sum_congr rfl fun j₂ _ ↦ sum_congr rfl fun _ _ ↦ ?_
    simp only [f, Fin.prod_univ_three, Fin.sum_univ_three, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons]; ring

private lemma lift_bivar_rec_to_trivar_gsn (k : ℤ) (p₁ p₂ p₃ q : ℕ) (x₁ x₂ x₃ s : R)
    (c : R → ℕ → R) (w : ℕ → R)
    (hrec : ∀ (p₁' p₂' : ℕ) (z₁ z₂ : R),
      ∑ m ∈ range (q + 1), c z₁ m * polyBernoulliBivar k (p₁' + m) p₂' z₁ z₂ =
        ∑ l ∈ range (p₁' + p₂' + 1), genStirlingSecond 1 (z₁ + s) 1 (z₂ + s) p₂' p₁' l * w l) :
    let G := ∑ l ∈ range (p₁ + p₂ + p₃ + 1),
      multiGenStirlingSecond ![x₁ + s, x₂ + s, x₃ + s] ![p₁, p₂, p₃] l * w l
    (∑ m ∈ range (q + 1), c x₁ m * polyBernoulliTrivar k (p₁ + m) p₂ p₃ x₁ x₂ x₃ = G) ∧
      (∑ m ∈ range (q + 1), c x₂ m * polyBernoulliTrivar k p₁ (p₂ + m) p₃ x₁ x₂ x₃ = G) ∧
      (∑ m ∈ range (q + 1), c x₃ m * polyBernoulliTrivar k p₁ p₂ (p₃ + m) x₁ x₂ x₃ = G) := by
  have he (a b d : ℕ) (z₁ z₂ z₃ : R) :
      ∑ m ∈ range (q + 1), c z₁ m * polyBernoulliTrivar k (a + m) b d z₁ z₂ z₃ =
        ∑ l ∈ range (a + b + d + 1),
          multiGenStirlingSecond ![z₁ + s, z₂ + s, z₃ + s] ![a, b, d] l * w l := by
    simp_rw [polyBernoulliTrivar_eq_sum_bivar, mul_sum]; rw [sum_comm]
    refine (sum_congr rfl fun j₃ hj₃ ↦ show _ = ∑ l ∈ range (a + b + d + 1),
        (d.choose j₃ : R) * ((z₃ + s) - (z₂ + s)) ^ (d - j₃) *
          genStirlingSecond 1 (z₁ + s) 1 (z₂ + s) (b + j₃) a l * w l by
      have hj₃d : j₃ ≤ d := Nat.lt_succ_iff.mp (mem_range.mp hj₃)
      rw [show (∑ m ∈ range (q + 1), c z₁ m * ((d.choose j₃ : R) * (z₃ - z₂) ^ (d - j₃) *
            polyBernoulliBivar k (a + m) (b + j₃) z₁ z₂)) =
          (d.choose j₃ : R) * (z₃ - z₂) ^ (d - j₃) *
            ∑ m ∈ range (q + 1), c z₁ m * polyBernoulliBivar k (a + m) (b + j₃) z₁ z₂ by
          rw [mul_sum]; exact sum_congr rfl fun m _ ↦ by ring, hrec a (b + j₃) z₁ z₂,
        sum_subset (range_mono (by omega : a + (b + j₃) + 1 ≤ a + b + d + 1))
          (fun l _ hlj ↦ by rw [genStirlingSecond_eq_zero_of_lt
            (by simp only [mem_range, not_lt] at hlj; omega), zero_mul]),
        show (z₃ + s) - (z₂ + s) = z₃ - z₂ by ring, mul_sum]
      exact sum_congr rfl fun l _ ↦ by ring).trans ?_
    rw [sum_comm]; exact sum_congr rfl fun l _ ↦ by
      rw [multiGenStirlingSecond_fin_three_eq_sum_genStirlingSecond, sum_mul]
  intro G; refine ⟨he p₁ p₂ p₃ x₁ x₂ x₃, ?_, ?_⟩
  · rw [sum_congr rfl fun m _ ↦ by rw [polyBernoulliTrivar_swap₁₂ k p₁ (p₂ + m) p₃],
      he p₂ p₁ p₃ x₂ x₁ x₃, show p₂ + p₁ + p₃ + 1 = p₁ + p₂ + p₃ + 1 by omega]
    exact sum_congr rfl fun l _ ↦ by
      rw [vec3_swap₁₂ p₁ p₂ p₃, vec3_swap₁₂ (x₁ + s) (x₂ + s) (x₃ + s), multiGenStirlingSecond_perm]
  · rw [sum_congr rfl fun m _ ↦ by rw [polyBernoulliTrivar_swap₁₃ k p₁ p₂ (p₃ + m)],
      he p₃ p₂ p₁ x₃ x₂ x₁, show p₃ + p₂ + p₁ + 1 = p₁ + p₂ + p₃ + 1 by omega]
    exact sum_congr rfl fun l _ ↦ by
      rw [vec3_swap₁₃ p₁ p₂ p₃, vec3_swap₁₃ (x₁ + s) (x₂ + s) (x₃ + s), multiGenStirlingSecond_perm]

/-- First generalized recurrence for $3$-variable poly-Bernoulli polynomials, equating the three
coordinate binomial-power sums to the Stirling sum weighted by `recurrenceR ((q : ℤ) - 1) k l`. -/
theorem trivar_prop4_2 (k : ℤ) (p₁ p₂ p₃ q : ℕ) (x₁ x₂ x₃ : R) :
    (∑ l ∈ range (q + 1), (q.choose l : R) * (-x₁) ^ (q - l) *
        polyBernoulliTrivar k (p₁ + l) p₂ p₃ x₁ x₂ x₃ =
      ∑ l ∈ range (q + 1), (q.choose l : R) * (-x₂) ^ (q - l) *
        polyBernoulliTrivar k p₁ (p₂ + l) p₃ x₁ x₂ x₃) ∧
    (∑ l ∈ range (q + 1), (q.choose l : R) * (-x₂) ^ (q - l) *
        polyBernoulliTrivar k p₁ (p₂ + l) p₃ x₁ x₂ x₃ =
      ∑ l ∈ range (q + 1), (q.choose l : R) * (-x₃) ^ (q - l) *
        polyBernoulliTrivar k p₁ p₂ (p₃ + l) x₁ x₂ x₃) ∧
    (∑ l ∈ range (q + 1), (q.choose l : R) * (-x₃) ^ (q - l) *
        polyBernoulliTrivar k p₁ p₂ (p₃ + l) x₁ x₂ x₃ =
      -∑ l ∈ range (p₁ + p₂ + p₃ + 1),
        ∑ j₁ ∈ range (p₁ + 1), ∑ j₂ ∈ range (p₂ + 1), ∑ j₃ ∈ range (p₃ + 1),
          (p₁.choose j₁ : R) * (p₂.choose j₂ : R) * (p₃.choose j₃ : R) *
            x₁ ^ (p₁ - j₁) * x₂ ^ (p₂ - j₂) * x₃ ^ (p₃ - j₃) *
            (Nat.stirlingSecond (j₁ + j₂ + j₃) l : R) * (-1 : R) ^ l * (l.factorial : R) *
            algebraMap ℚ R (recurrenceR ((q : ℤ) - 1) k l /
              (∏ i ∈ Icc 1 (q + 1), ((l + i : ℕ) : ℚ)) ^ k)) := by
  have h := lift_bivar_rec_to_trivar_gsn k p₁ p₂ p₃ q x₁ x₂ x₃ 0
    (fun z m ↦ (q.choose m : R) * (-z) ^ (q - m))
    (fun l ↦ -((-1 : R) ^ l * (l.factorial : R) * algebraMap ℚ R
      (recurrenceR ((q : ℤ) - 1) k l / (∏ i ∈ Icc 1 (q + 1), ((l + i : ℕ) : ℚ)) ^ k)))
    (fun p₁' p₂' z₁ z₂ ↦ by
      simp only [add_zero]; rw [prop4_2_fst, ← sum_neg_distrib]
      exact sum_congr rfl fun l _ ↦ by ring)
  dsimp only at h; refine ⟨h.1.trans h.2.1.symm, h.2.1.trans h.2.2.symm, h.2.2.trans ?_⟩
  simp only [add_zero, mul_neg, sum_neg_distrib]; congr 1; refine sum_congr rfl fun l _ ↦ ?_
  rw [multiGenStirlingSecond_fin_three_eq_triple_sum]; simp_rw [sum_mul, ← mul_assoc]

/-- Second generalized recurrence for $3$-variable poly-Bernoulli polynomials, equating the three
differential sums to the shifted Stirling sum over $0 \le l \le p_1 + p_2 + p_3$. -/
theorem trivar_prop4_1 (k : ℤ) (p₁ p₂ p₃ q : ℕ) (x₁ x₂ x₃ : R) :
    (∑ l ∈ range (q + 1), (-1 : R) ^ l * polyBernoulliTrivar k (p₁ + l) p₂ p₃ x₁ x₂ x₃ *
        (algebraMap ℚ R (1 / (l.factorial : ℚ)) *
          (derivative^[l] (∏ i ∈ range q, ((X : R[X]) + C (i : R)))).eval x₁) =
      ∑ l ∈ range (q + 1), (-1 : R) ^ l * polyBernoulliTrivar k p₁ (p₂ + l) p₃ x₁ x₂ x₃ *
        (algebraMap ℚ R (1 / (l.factorial : ℚ)) *
          (derivative^[l] (∏ i ∈ range q, ((X : R[X]) + C (i : R)))).eval x₂)) ∧
    (∑ l ∈ range (q + 1), (-1 : R) ^ l * polyBernoulliTrivar k p₁ (p₂ + l) p₃ x₁ x₂ x₃ *
        (algebraMap ℚ R (1 / (l.factorial : ℚ)) *
          (derivative^[l] (∏ i ∈ range q, ((X : R[X]) + C (i : R)))).eval x₂) =
      ∑ l ∈ range (q + 1), (-1 : R) ^ l * polyBernoulliTrivar k p₁ p₂ (p₃ + l) x₁ x₂ x₃ *
        (algebraMap ℚ R (1 / (l.factorial : ℚ)) *
          (derivative^[l] (∏ i ∈ range q, ((X : R[X]) + C (i : R)))).eval x₃)) ∧
    (∑ l ∈ range (q + 1), (-1 : R) ^ l * polyBernoulliTrivar k p₁ p₂ (p₃ + l) x₁ x₂ x₃ *
        (algebraMap ℚ R (1 / (l.factorial : ℚ)) *
          (derivative^[l] (∏ i ∈ range q, ((X : R[X]) + C (i : R)))).eval x₃) =
      ∑ l ∈ range (p₁ + p₂ + p₃ + 1),
        ∑ j₁ ∈ range (p₁ + 1), ∑ j₂ ∈ range (p₂ + 1), ∑ j₃ ∈ range (p₃ + 1),
          (p₁.choose j₁ : R) * (p₂.choose j₂ : R) * (p₃.choose j₃ : R) *
            (x₁ + (q : R)) ^ (p₁ - j₁) * (x₂ + (q : R)) ^ (p₂ - j₂) *
            (x₃ + (q : R)) ^ (p₃ - j₃) * (Nat.stirlingSecond (j₁ + j₂ + j₃) l : R) *
            (-1 : R) ^ l * ((l + q).factorial : R) *
            algebraMap ℚ R (1 / (((l + q + 1 : ℕ) : ℚ) ^ k))) := by
  have h := lift_bivar_rec_to_trivar_gsn k p₁ p₂ p₃ q x₁ x₂ x₃ (q : R)
    (fun z m ↦ (-1 : R) ^ m * (algebraMap ℚ R (1 / (m.factorial : ℚ)) *
      (derivative^[m] (∏ i ∈ range q, ((X : R[X]) + C (i : R)))).eval z))
    (fun l ↦ (-1 : R) ^ l * ((l + q).factorial : R) *
      algebraMap ℚ R (1 / (((l + q + 1 : ℕ) : ℚ) ^ k)))
    (fun p₁' p₂' z₁ z₂ ↦ (sum_congr rfl fun m _ ↦ by ring).trans
      ((prop4_1_fst k p₁' p₂' q z₁ z₂).trans (sum_congr rfl fun l _ ↦ by ring)))
  dsimp only at h
  have hc (f g : ℕ → R) : ∑ l ∈ range (q + 1), (-1 : R) ^ l * f l * g l =
      ∑ l ∈ range (q + 1), ((-1 : R) ^ l * g l) * f l := sum_congr rfl fun _ _ ↦ by ring
  rw [hc (fun l ↦ polyBernoulliTrivar k (p₁ + l) p₂ p₃ x₁ x₂ x₃),
    hc (fun l ↦ polyBernoulliTrivar k p₁ (p₂ + l) p₃ x₁ x₂ x₃),
    hc (fun l ↦ polyBernoulliTrivar k p₁ p₂ (p₃ + l) x₁ x₂ x₃)]
  refine ⟨h.1.trans h.2.1.symm, h.2.1.trans h.2.2.symm, h.2.2.trans (sum_congr rfl ?_)⟩
  intro l _; rw [multiGenStirlingSecond_fin_three_eq_triple_sum]; simp_rw [sum_mul, ← mul_assoc]

/-- At $(k, p_1, p_2, p_3, q, x_1, x_2, x_3) = (1, 1, 1, 1, 1, 1, 2, 3)$ over $\mathbb{Q}$, the
unsummed triple sum (omitting $\sum_{l=0}^{p_1 + p_2 + p_3}$) differs from the differential
recurrence sum for every $l \in \mathbb{N}$. -/
theorem erratum_trivar_b_unsummed_counterexample (l : ℕ) :
    ∑ m ∈ range 2, (-1 : ℚ) ^ m * polyBernoulliTrivar 1 (1 + m) 1 1 1 2 3 *
        ((1 / (m.factorial : ℚ)) *
          (derivative^[m] (∏ i ∈ range 1, ((X : ℚ[X]) + C (i : ℚ)))).eval 1) ≠
      ∑ j₁ ∈ range (1 + 1), ∑ j₂ ∈ range (1 + 1), ∑ j₃ ∈ range (1 + 1),
        ((1 : ℕ).choose j₁ : ℚ) * ((1 : ℕ).choose j₂ : ℚ) * ((1 : ℕ).choose j₃ : ℚ) *
          ((1 : ℚ) + (1 : ℕ)) ^ (1 - j₁) * ((2 : ℚ) + (1 : ℕ)) ^ (1 - j₂) *
          ((3 : ℚ) + (1 : ℕ)) ^ (1 - j₃) * (Nat.stirlingSecond (j₁ + j₂ + j₃) l : ℚ) *
          (-1 : ℚ) ^ l * ((l + 1).factorial : ℚ) * (1 / (((l + 1 + 1 : ℕ) : ℚ) ^ (1 : ℤ))) := by
  have hrec := trivar_prop4_1 (R := ℚ) 1 1 1 1 1 1 2 3
  have hchain := hrec.1.trans (hrec.2.1.trans hrec.2.2)
  simp only [Algebra.algebraMap_self, RingHom.id_apply] at hchain
  rw [show (2 : ℕ) = 1 + 1 from rfl, hchain]
  rcases le_or_gt l 3 with hl | hl
  · interval_cases l <;> norm_num [sum_range_succ, Nat.stirlingSecond, Nat.factorial]
  · norm_num [sum_range_succ, Nat.stirlingSecond, Nat.factorial,
      Nat.stirlingSecond_eq_zero_of_lt (by omega : 0 < l),
      Nat.stirlingSecond_eq_zero_of_lt (by omega : 1 < l),
      Nat.stirlingSecond_eq_zero_of_lt (by omega : 2 < l),
      Nat.stirlingSecond_eq_zero_of_lt (by omega : 3 < l)]

/-! ### Multivariate and 3-Variable Binomial Index-Shift Identities -/

private lemma sum_update_add {n : ℕ} (p : Fin n → ℕ) (c : Fin n) (d : ℕ) :
    ∑ i : Fin n, Function.update p c (p c + d) i = (∑ i : Fin n, p i) + d := by
  rw [← add_sum_erase _ _ (mem_univ c), Function.update_self]
  conv_rhs => rw [← add_sum_erase _ _ (mem_univ c)]
  rw [sum_congr rfl fun i hi ↦ Function.update_of_ne (ne_of_mem_erase hi) _ _]; omega

omit [Algebra ℚ R] in
private lemma prod_update_add_pow {n : ℕ} (p : Fin n → ℕ) (f : Fin n → R) (c : Fin n) (d : ℕ) :
    ∏ i : Fin n, f i ^ Function.update p c (p c + d) i = f c ^ d * ∏ i : Fin n, f i ^ p i := by
  rw [← mul_prod_erase _ _ (mem_univ c), Function.update_self, pow_add]
  conv_rhs => rw [← mul_prod_erase _ _ (mem_univ c)]
  rw [prod_congr rfl fun i hi ↦ by rw [Function.update_of_ne (ne_of_mem_erase hi)]]; ring

private lemma polyBernoulliMulti_eq_sum_of_le (k : ℤ) {n : ℕ} (p : Fin n → ℕ) (x : Fin n → R)
    {M : ℕ} (hM : ∑ i : Fin n, p i ≤ M) :
    polyBernoulliMulti k p x = ∑ l ∈ range (M + 1), multiGenStirlingSecond x p l * (-1 : R) ^ l *
      (l.factorial : R) * algebraMap ℚ R (1 / ((l + 1 : ℚ) ^ k)) := by
  rw [polyBernoulliMulti_def]; refine sum_subset (range_mono (by omega)) fun l _ hlp ↦ ?_
  rw [multiGenStirlingSecond_eq_zero_of_lt (by simp only [mem_range, not_lt] at hlp; omega),
    zero_mul, zero_mul, zero_mul]

private lemma polyBernoulliMulti_linear_comb_of_prod (k : ℤ) {n : ℕ} (x : Fin n → R)
    (q M : ℕ) (α : ℕ → R) (P : ℕ → Fin n → ℕ) (β : R) (Q : Fin n → ℕ)
    (hPM : ∀ j ≤ q, ∑ i : Fin n, P j i ≤ M) (hQM : ∑ i : Fin n, Q i ≤ M)
    (hprod : ∀ z : R, ∑ j ∈ range (q + 1), α j * ∏ i : Fin n, (z + x i) ^ P j i =
      β * ∏ i : Fin n, (z + x i) ^ Q i) :
    ∑ j ∈ range (q + 1), α j * polyBernoulliMulti k (P j) x = β * polyBernoulliMulti k Q x := by
  rw [sum_congr rfl fun j hj ↦ show _ = ∑ l ∈ range (M + 1),
        α j * multiGenStirlingSecond x (P j) l *
          ((-1 : R) ^ l * (l.factorial : R) * algebraMap ℚ R (1 / ((l + 1 : ℚ) ^ k))) by
    rw [polyBernoulliMulti_eq_sum_of_le k (P j) x (hPM j (Nat.lt_succ_iff.mp (mem_range.mp hj))),
      mul_sum]
    exact sum_congr rfl fun l _ ↦ by ring,
    sum_comm, polyBernoulliMulti_eq_sum_of_le k Q x hQM, mul_sum]
  refine sum_congr rfl fun l _ ↦ ?_
  have hgsn : ∑ j ∈ range (q + 1), α j * multiGenStirlingSecond x (P j) l =
      β * multiGenStirlingSecond x Q l := by
    have h1 : ∀ j : ℕ, α j * multiGenStirlingSecond x (P j) l =
        algebraMap ℚ R (1 / (l.factorial : ℚ)) * ∑ m ∈ range (l + 1),
          ((-1 : R) ^ m * (l.choose m : R)) *
            (α j * ∏ i : Fin n, (((l - m : ℕ) : R) + x i) ^ P j i) := fun j ↦ by
      rw [multiGenStirlingSecond_def, mul_left_comm (α j), mul_sum]
      exact congrArg (_ * ·) (sum_congr rfl fun m _ ↦ by ring)
    simp_rw [h1, ← mul_sum]; rw [sum_comm]
    conv_rhs => rw [multiGenStirlingSecond_def, mul_left_comm β, mul_sum]
    exact congrArg (_ * ·) (sum_congr rfl fun m _ ↦ by rw [← mul_sum, hprod]; ring)
  rw [← sum_mul, hgsn]; ring

/-- Adjacent index-difference relation for `polyBernoulliMulti` across coordinate axes `a, b`. -/
theorem polyBernoulliMulti_update_succ_sub (k : ℤ) {n : ℕ} (p : Fin n → ℕ) (x : Fin n → R)
    (a b : Fin n) :
    polyBernoulliMulti k (Function.update p b (p b + 1)) x -
        polyBernoulliMulti k (Function.update p a (p a + 1)) x =
      (x b - x a) * polyBernoulliMulti k p x := by
  have h := polyBernoulliMulti_linear_comb_of_prod k x 1 ((∑ i : Fin n, p i) + 1)
    (fun j ↦ if j = 0 then 1 else -1)
    (fun j ↦ if j = 0 then Function.update p b (p b + 1) else Function.update p a (p a + 1))
    (x b - x a) p (fun j _ ↦ by split_ifs <;> rw [sum_update_add]) (Nat.le_succ _)
    (fun z ↦ by
      rw [sum_range_succ, sum_range_one]
      simp only [↓reduceIte, Nat.one_ne_zero, prod_update_add_pow, pow_one]; ring)
  rw [sum_range_succ, sum_range_one] at h
  simpa only [↓reduceIte, Nat.one_ne_zero, one_mul, neg_one_mul, ← sub_eq_add_neg] using h

/-- Alternating binomial index-shift identity for `polyBernoulliMulti` across distinct `a ≠ b`. -/
theorem polyBernoulliMulti_alt_index_shift (k : ℤ) {n : ℕ} (p : Fin n → ℕ) (x : Fin n → R)
    {a b : Fin n} (hab : a ≠ b) (q : ℕ) :
    ∑ j ∈ Finset.range (q + 1), (q.choose j : R) * (-1 : R) ^ j *
        polyBernoulliMulti k (Function.update (Function.update p a (p a + j)) b (p b + q - j)) x =
      (x b - x a) ^ q * polyBernoulliMulti k p x := by
  refine polyBernoulliMulti_linear_comb_of_prod k x q ((∑ i : Fin n, p i) + q)
    (fun j ↦ (q.choose j : R) * (-1 : R) ^ j)
    (fun j ↦ Function.update (Function.update p a (p a + j)) b (p b + q - j))
    ((x b - x a) ^ q) p (fun j hj ↦ ?_) (Nat.le_add_right _ q) (fun z ↦ ?_)
  · rw [show p b + q - j = Function.update p a (p a + j) b + (q - j) by
      rw [Function.update_of_ne hab.symm]; omega, sum_update_add, sum_update_add]; omega
  · rw [Finset.sum_congr rfl fun j hj ↦ show _ =
        ((-1 : R) * (z + x a)) ^ j * (z + x b) ^ (q - j) * (q.choose j : R) *
          ∏ i : Fin n, (z + x i) ^ p i by
      have hjq : j ≤ q := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
      rw [show p b + q - j = Function.update p a (p a + j) b + (q - j) by
        rw [Function.update_of_ne hab.symm]; omega,
        prod_update_add_pow, prod_update_add_pow, mul_pow]; ring,
      ← Finset.sum_mul, ← add_pow ((-1 : R) * (z + x a)) (z + x b) q,
      show (-1 : R) * (z + x a) + (z + x b) = x b - x a by ring]

/-- Difference-power binomial index-shift identity for `polyBernoulliMulti` across `a, b`. -/
theorem polyBernoulliMulti_sub_pow_index_shift (k : ℤ) {n : ℕ} (p : Fin n → ℕ) (x : Fin n → R)
    (a b : Fin n) (q : ℕ) :
    ∑ j ∈ Finset.range (q + 1), (q.choose j : R) * (x b - x a) ^ j *
        polyBernoulliMulti k (Function.update p a (p a + q - j)) x =
      polyBernoulliMulti k (Function.update p b (p b + q)) x := by
  simpa only [one_mul] using polyBernoulliMulti_linear_comb_of_prod k x q ((∑ i : Fin n, p i) + q)
    (fun j ↦ (q.choose j : R) * (x b - x a) ^ j) (fun j ↦ Function.update p a (p a + q - j))
    1 (Function.update p b (p b + q))
    (fun j hj ↦ by rw [show p a + q - j = p a + (q - j) by omega, sum_update_add]; omega)
    (by rw [sum_update_add])
    (fun z ↦ by
      rw [Finset.sum_congr rfl fun j hj ↦ show _ =
          ((x b - x a) ^ j * (z + x a) ^ (q - j) * (q.choose j : R)) *
            ∏ i : Fin n, (z + x i) ^ p i by
        have hjq : j ≤ q := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
        rw [show p a + q - j = p a + (q - j) by omega, prod_update_add_pow]; ring,
        ← Finset.sum_mul, ← add_pow (x b - x a) (z + x a) q,
        show (x b - x a) + (z + x a) = z + x b by ring, prod_update_add_pow, one_mul])

/-- Alternating binomial index-shift identity for `polyBernoulliTrivar` in indices $2$ and $3$. -/
theorem trivar_alt_index_shift_23 (k : ℤ) (p₁ p₂ p₃ q : ℕ) (x₁ x₂ x₃ : R) :
    ∑ j ∈ range (q + 1), (q.choose j : R) * (-1 : R) ^ j *
        polyBernoulliTrivar k p₁ (p₂ + j) (p₃ + q - j) x₁ x₂ x₃ =
      (x₃ - x₂) ^ q * polyBernoulliTrivar k p₁ p₂ p₃ x₁ x₂ x₃ := by
  simpa [polyBernoulliMulti_fin_three] using polyBernoulliMulti_alt_index_shift k ![p₁, p₂, p₃]
    ![x₁, x₂, x₃] (by decide : (1 : Fin 3) ≠ 2) q

/-- Alternating binomial index-shift identity for `polyBernoulliTrivar` in indices $1$ and $3$. -/
theorem trivar_alt_index_shift_13 (k : ℤ) (p₁ p₂ p₃ q : ℕ) (x₁ x₂ x₃ : R) :
    ∑ j ∈ range (q + 1), (q.choose j : R) * (-1 : R) ^ j *
        polyBernoulliTrivar k (p₁ + j) p₂ (p₃ + q - j) x₁ x₂ x₃ =
      (x₃ - x₁) ^ q * polyBernoulliTrivar k p₁ p₂ p₃ x₁ x₂ x₃ := by
  simpa [polyBernoulliMulti_fin_three] using polyBernoulliMulti_alt_index_shift k ![p₁, p₂, p₃]
    ![x₁, x₂, x₃] (by decide : (0 : Fin 3) ≠ 2) q

/-- Alternating binomial index-shift identity for `polyBernoulliTrivar` in indices $1$ and $2$. -/
theorem trivar_alt_index_shift_12 (k : ℤ) (p₁ p₂ p₃ q : ℕ) (x₁ x₂ x₃ : R) :
    ∑ j ∈ range (q + 1), (q.choose j : R) * (-1 : R) ^ j *
        polyBernoulliTrivar k (p₁ + j) (p₂ + q - j) p₃ x₁ x₂ x₃ =
      (x₂ - x₁) ^ q * polyBernoulliTrivar k p₁ p₂ p₃ x₁ x₂ x₃ := by
  simpa [polyBernoulliMulti_fin_three] using polyBernoulliMulti_alt_index_shift k ![p₁, p₂, p₃]
    ![x₁, x₂, x₃] (by decide : (0 : Fin 3) ≠ 1) q

/-- Combined pairwise alternating binomial index-shift identities for `polyBernoulliTrivar`. -/
theorem trivar_alt_index_shift (k : ℤ) (p₁ p₂ p₃ q : ℕ) (x₁ x₂ x₃ : R) :
    (∑ j ∈ range (q + 1), (q.choose j : R) * (-1 : R) ^ j *
        polyBernoulliTrivar k p₁ (p₂ + j) (p₃ + q - j) x₁ x₂ x₃ =
      (x₃ - x₂) ^ q * polyBernoulliTrivar k p₁ p₂ p₃ x₁ x₂ x₃) ∧
    (∑ j ∈ range (q + 1), (q.choose j : R) * (-1 : R) ^ j *
        polyBernoulliTrivar k (p₁ + j) p₂ (p₃ + q - j) x₁ x₂ x₃ =
      (x₃ - x₁) ^ q * polyBernoulliTrivar k p₁ p₂ p₃ x₁ x₂ x₃) ∧
    (∑ j ∈ range (q + 1), (q.choose j : R) * (-1 : R) ^ j *
        polyBernoulliTrivar k (p₁ + j) (p₂ + q - j) p₃ x₁ x₂ x₃ =
      (x₂ - x₁) ^ q * polyBernoulliTrivar k p₁ p₂ p₃ x₁ x₂ x₃) :=
  ⟨trivar_alt_index_shift_23 k p₁ p₂ p₃ q x₁ x₂ x₃,
    trivar_alt_index_shift_13 k p₁ p₂ p₃ q x₁ x₂ x₃,
    trivar_alt_index_shift_12 k p₁ p₂ p₃ q x₁ x₂ x₃⟩

private lemma eq_chain_of_eq {α : Type*} {a b c : α} (h₁ : a = c) (h₂ : b = c) :
    a = b ∧ b = c := ⟨h₁.trans h₂.symm, h₂⟩

/-- First-coordinate difference-power binomial index-shift chain for `polyBernoulliTrivar`. -/
theorem trivar_sub_pow_index_shift_fst (k : ℤ) (p₁ p₂ p₃ q : ℕ) (x₁ x₂ x₃ : R) :
    (∑ j ∈ range (q + 1), (q.choose j : R) * (x₁ - x₂) ^ j *
        polyBernoulliTrivar k p₁ (p₂ + q - j) p₃ x₁ x₂ x₃ =
      ∑ j ∈ range (q + 1), (q.choose j : R) * (x₁ - x₃) ^ j *
        polyBernoulliTrivar k p₁ p₂ (p₃ + q - j) x₁ x₂ x₃) ∧
    (∑ j ∈ range (q + 1), (q.choose j : R) * (x₁ - x₃) ^ j *
        polyBernoulliTrivar k p₁ p₂ (p₃ + q - j) x₁ x₂ x₃ =
      polyBernoulliTrivar k (p₁ + q) p₂ p₃ x₁ x₂ x₃) := by
  refine eq_chain_of_eq ?_ ?_
  · simpa [polyBernoulliMulti_fin_three] using
      polyBernoulliMulti_sub_pow_index_shift k ![p₁, p₂, p₃] ![x₁, x₂, x₃] 1 0 q
  · simpa [polyBernoulliMulti_fin_three] using
      polyBernoulliMulti_sub_pow_index_shift k ![p₁, p₂, p₃] ![x₁, x₂, x₃] 2 0 q

/-- Second-coordinate difference-power binomial index-shift chain for `polyBernoulliTrivar`. -/
theorem trivar_sub_pow_index_shift_snd (k : ℤ) (p₁ p₂ p₃ q : ℕ) (x₁ x₂ x₃ : R) :
    (∑ j ∈ range (q + 1), (q.choose j : R) * (x₂ - x₁) ^ j *
        polyBernoulliTrivar k (p₁ + q - j) p₂ p₃ x₁ x₂ x₃ =
      ∑ j ∈ range (q + 1), (q.choose j : R) * (x₂ - x₃) ^ j *
        polyBernoulliTrivar k p₁ p₂ (p₃ + q - j) x₁ x₂ x₃) ∧
    (∑ j ∈ range (q + 1), (q.choose j : R) * (x₂ - x₃) ^ j *
        polyBernoulliTrivar k p₁ p₂ (p₃ + q - j) x₁ x₂ x₃ =
      polyBernoulliTrivar k p₁ (p₂ + q) p₃ x₁ x₂ x₃) := by
  refine eq_chain_of_eq ?_ ?_
  · simpa [polyBernoulliMulti_fin_three] using
      polyBernoulliMulti_sub_pow_index_shift k ![p₁, p₂, p₃] ![x₁, x₂, x₃] 0 1 q
  · simpa [polyBernoulliMulti_fin_three] using
      polyBernoulliMulti_sub_pow_index_shift k ![p₁, p₂, p₃] ![x₁, x₂, x₃] 2 1 q

/-- Third-coordinate difference-power binomial index-shift chain for `polyBernoulliTrivar`. -/
theorem trivar_sub_pow_index_shift_trd (k : ℤ) (p₁ p₂ p₃ q : ℕ) (x₁ x₂ x₃ : R) :
    (∑ j ∈ range (q + 1), (q.choose j : R) * (x₃ - x₁) ^ j *
        polyBernoulliTrivar k (p₁ + q - j) p₂ p₃ x₁ x₂ x₃ =
      ∑ j ∈ range (q + 1), (q.choose j : R) * (x₃ - x₂) ^ j *
        polyBernoulliTrivar k p₁ (p₂ + q - j) p₃ x₁ x₂ x₃) ∧
    (∑ j ∈ range (q + 1), (q.choose j : R) * (x₃ - x₂) ^ j *
        polyBernoulliTrivar k p₁ (p₂ + q - j) p₃ x₁ x₂ x₃ =
      polyBernoulliTrivar k p₁ p₂ (p₃ + q) x₁ x₂ x₃) := by
  refine eq_chain_of_eq ?_ ?_
  · simpa [polyBernoulliMulti_fin_three] using
      polyBernoulliMulti_sub_pow_index_shift k ![p₁, p₂, p₃] ![x₁, x₂, x₃] 0 2 q
  · simpa [polyBernoulliMulti_fin_three] using
      polyBernoulliMulti_sub_pow_index_shift k ![p₁, p₂, p₃] ![x₁, x₂, x₃] 1 2 q

/-- Combined coordinate difference-power binomial index-shift chains for `polyBernoulliTrivar`. -/
theorem trivar_sub_pow_index_shift (k : ℤ) (p₁ p₂ p₃ q : ℕ) (x₁ x₂ x₃ : R) :
    ((∑ j ∈ range (q + 1), (q.choose j : R) * (x₁ - x₂) ^ j *
          polyBernoulliTrivar k p₁ (p₂ + q - j) p₃ x₁ x₂ x₃ =
        ∑ j ∈ range (q + 1), (q.choose j : R) * (x₁ - x₃) ^ j *
          polyBernoulliTrivar k p₁ p₂ (p₃ + q - j) x₁ x₂ x₃) ∧
      (∑ j ∈ range (q + 1), (q.choose j : R) * (x₁ - x₃) ^ j *
        polyBernoulliTrivar k p₁ p₂ (p₃ + q - j) x₁ x₂ x₃ =
          polyBernoulliTrivar k (p₁ + q) p₂ p₃ x₁ x₂ x₃)) ∧
    ((∑ j ∈ range (q + 1), (q.choose j : R) * (x₂ - x₁) ^ j *
          polyBernoulliTrivar k (p₁ + q - j) p₂ p₃ x₁ x₂ x₃ =
        ∑ j ∈ range (q + 1), (q.choose j : R) * (x₂ - x₃) ^ j *
          polyBernoulliTrivar k p₁ p₂ (p₃ + q - j) x₁ x₂ x₃) ∧
      (∑ j ∈ range (q + 1), (q.choose j : R) * (x₂ - x₃) ^ j *
        polyBernoulliTrivar k p₁ p₂ (p₃ + q - j) x₁ x₂ x₃ =
          polyBernoulliTrivar k p₁ (p₂ + q) p₃ x₁ x₂ x₃)) ∧
    ((∑ j ∈ range (q + 1), (q.choose j : R) * (x₃ - x₁) ^ j *
          polyBernoulliTrivar k (p₁ + q - j) p₂ p₃ x₁ x₂ x₃ =
        ∑ j ∈ range (q + 1), (q.choose j : R) * (x₃ - x₂) ^ j *
          polyBernoulliTrivar k p₁ (p₂ + q - j) p₃ x₁ x₂ x₃) ∧
      (∑ j ∈ range (q + 1), (q.choose j : R) * (x₃ - x₂) ^ j *
        polyBernoulliTrivar k p₁ (p₂ + q - j) p₃ x₁ x₂ x₃ =
          polyBernoulliTrivar k p₁ p₂ (p₃ + q) x₁ x₂ x₃)) :=
  ⟨trivar_sub_pow_index_shift_fst k p₁ p₂ p₃ q x₁ x₂ x₃,
    trivar_sub_pow_index_shift_snd k p₁ p₂ p₃ q x₁ x₂ x₃,
    trivar_sub_pow_index_shift_trd k p₁ p₂ p₃ q x₁ x₂ x₃⟩

/-! ### Non-Vacuity Witnesses -/

/-- Concrete rational and polynomial evaluations confirming `polyBernoulliUniPoly_natCast_eq`,
`trivar_prop4_2`, `trivar_prop4_1`, `trivar_alt_index_shift`, and `trivar_sub_pow_index_shift`. -/
theorem exists_trivariateIdentities_nonvacuous_witness :
    polyBernoulliUniPoly (2 : ℤ) 1 = X - C (1 / 4 : ℚ) ∧
      (∑ l ∈ range 2, ((1 : ℕ).choose l : ℚ) * (-(1 : ℚ)) ^ (1 - l) *
          polyBernoulliTrivar 1 (1 + l) 1 1 1 2 3 = -6 / 5) ∧
      (∑ l ∈ range 2, (-1 : ℚ) ^ l * polyBernoulliTrivar 1 (1 + l) 1 1 1 2 3 *
          (algebraMap ℚ ℚ (1 / (l.factorial : ℚ)) * (derivative^[l]
            (∏ i ∈ range 1, ((X : ℚ[X]) + C (i : ℚ)))).eval 1) = 6 / 5) ∧
      (∑ j ∈ range 3, ((2 : ℕ).choose j : ℚ) * (-1 : ℚ) ^ j *
          polyBernoulliTrivar 1 (1 + j) 1 (1 + 2 - j) 1 2 3 = 6) ∧
      (∑ j ∈ range 2, ((1 : ℕ).choose j : ℚ) * (1 - 2 : ℚ) ^ j *
          polyBernoulliTrivar 1 1 (1 + 1 - j) 1 1 2 3 = 3 / 10) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · have hb21 : Bernoulli.polyBernoulli 2 1 = 1 / 4 :=
      Bernoulli.intPolyBernoulli_natCast 2 1 ▸ Bernoulli.intPolyBernoulli_two_one
    rw [show (2 : ℤ) = ((2 : ℕ) : ℤ) from rfl, polyBernoulliUniPoly_natCast_eq 2 1,
      Polynomial.polyBernoulli_def]
    simp only [sum_range_succ, sum_range_zero, Bernoulli.polyBernoulli_zero_right, hb21]
    ext d; rcases d with _ | _ | d <;> simp
  · have hp2 := trivar_prop4_2 (R := ℚ) 1 1 1 1 1 1 2 3
    rw [show (2 : ℕ) = 1 + 1 from rfl, hp2.1.trans (hp2.2.1.trans hp2.2.2),
      show Icc 1 (1 + 1) = {1, 2} by decide]
    simp only [Algebra.algebraMap_self, RingHom.id_apply, show ((1 : ℕ) : ℤ) - 1 = 0 from rfl,
      recurrenceR_zero, sum_range_succ, sum_range_zero]
    norm_num [prod_pair, Nat.stirlingSecond, Nat.factorial]
  · have hp1 := trivar_prop4_1 (R := ℚ) 1 1 1 1 1 1 2 3
    rw [show (2 : ℕ) = 1 + 1 from rfl, hp1.1.trans (hp1.2.1.trans hp1.2.2)]
    norm_num [Algebra.algebraMap_self, sum_range_succ, Nat.stirlingSecond, Nat.factorial]
  · rw [show (3 : ℕ) = 2 + 1 from rfl, (trivar_alt_index_shift (R := ℚ) 1 1 1 1 2 1 2 3).2.1,
      polyBernoulliTrivar_eq_sum_bivar, sum_range_succ, sum_range_one, polyBernoulliBivar_one_one,
      polyBernoulliBivar_one_two]; norm_num
  · have hsub := trivar_sub_pow_index_shift_fst (R := ℚ) 1 1 1 1 1 1 2 3
    rw [show (2 : ℕ) = 1 + 1 from rfl, hsub.1.trans hsub.2, polyBernoulliTrivar_eq_sum_num]
    simp only [sum_range_succ, sum_range_zero, polyBernoulliNum_def, Algebra.algebraMap_self,
      RingHom.id_apply]; norm_num [Nat.stirlingSecond, Nat.factorial]

end Papers.arxiv_2211_09278
