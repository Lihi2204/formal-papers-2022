module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Thanathat Dechakulkamjorn, Nithi
   Rungtanapirom, "An algebraic approach to count the number of representations of an integer by
   the quadratic form $x^2+ay^2$ for certain values of $a$", arXiv:2208.02454 (v1,
   arXiv:2208.02454v1), https://arxiv.org/abs/2208.02454. Original paper copyright (c) 2022 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode, Section 5).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md. -/

public import Mathlib.Algebra.Polynomial.Div
public import TauCeti.NumberTheory.LegendreSymbol.KroneckerSymbol
import Mathlib.RingTheory.QuadraticAlgebra

/-!
# Mod-3 Box Cardinality via Polynomial Division by $X^3 - 1$

For a finite family of nonnegative integer bounds $v : \iota \to \mathbb{N}$, this module studies
the finite set $T(v)$ of tuples $b \le v$ satisfying $3 \mid \sum_j (v_j + b_j)$, proves under
standard Lean axioms that its cardinality equals the constant coefficient of
$\bigl(\prod_j \sum_{k = v_j}^{2 v_j} X^k\bigr) \bmod (X^3 - 1)$, and derives the closed formula
$3 \lvert T(v)\rvert = V + 2 \bigl(\frac{V}{3}\bigr)$ where $V = \prod_j (v_j + 1)$.

## Main declarations

* `Papers.«arxiv-2208.02454».modThreeBoxFinset`: the finite set of tuples `b ≤ v` with
  `3 ∣ ∑ j, (v j + b j)`.
* `Papers.«arxiv-2208.02454».modThreeFactorPoly`, `Papers.«arxiv-2208.02454».modThreeProdPoly`:
  the generating polynomials $G_v(X) = \sum_{k=v}^{2v} X^k$ and $F_v(X) = \prod_j G_{v_j}(X)$ in
  $\mathbb{Z}[X]$.
* `Papers.«arxiv-2208.02454».coeff_zero_modByMonic_modThreeProdPoly`: the constant coefficient of
  `modThreeProdPoly v %ₘ (X ^ 3 - 1)` equals `(modThreeBoxFinset v).card`.
* `Papers.«arxiv-2208.02454».three_mul_card_modThreeBoxFinset`,
  `Papers.«arxiv-2208.02454».card_modThreeBoxFinset_rat`: closed integer and rational cardinality
  formulas for `modThreeBoxFinset v`.

## Source correspondence

* `main.tex` (`arXiv:2208.02454v1`), equation `\label{eqn:T-v-v}` (lines 813–815):
  `Papers.«arxiv-2208.02454».modThreeBoxFinset` and
  `Papers.«arxiv-2208.02454».mem_modThreeBoxFinset`.
* `main.tex` (`arXiv:2208.02454v1`), equation `\label{eqn:mod-x3-1}` (lines 816–827):
  `Papers.«arxiv-2208.02454».modThreeFactorPoly`, `Papers.«arxiv-2208.02454».modThreeProdPoly`,
  `Papers.«arxiv-2208.02454».coeff_zero_modByMonic_modThreeProdPoly`, and
  `Papers.«arxiv-2208.02454».modThreeProdPoly_eq_mul_X_pow_three_sub_one_add`.
* `main.tex` (`arXiv:2208.02454v1`), equation `\label{eqn:T-cardinality}` (lines 828–831):
  `Papers.«arxiv-2208.02454».three_mul_card_modThreeBoxFinset`,
  `Papers.«arxiv-2208.02454».card_modThreeBoxFinset_rat`,
  `Papers.«arxiv-2208.02454».three_mul_card_modThreeBoxFinset_subtype`, and
  `Papers.«arxiv-2208.02454».card_modThreeBoxFinset_subtype_rat` (plus benchmark
  `Papers.«arxiv-2208.02454».card_modThreeBoxFinset_example`, lines 785–787).
-/

public section

open scoped Polynomial

namespace Papers.arxiv_2208_02454

open QuadraticAlgebra

section ModThreeBox

/-- For a finite index type `ι` and bound tuple `v : ι → ℕ`, the finite set of tuples `b : ι → ℕ`
satisfying `b j ≤ v j` for all `j` and `3 ∣ ∑ j, (v j + b j)`. -/
noncomputable def modThreeBoxFinset {ι : Type*} [Fintype ι] (v : ι → ℕ) : Finset (ι → ℕ) :=
  @Finset.filter (ι → ℕ) (fun b ↦ 3 ∣ ∑ j, (v j + b j)) _
    (@Fintype.piFinset ι (Classical.decEq ι) _ _ fun j ↦ Finset.Iic (v j))

/-- Definitional unfolding of `modThreeBoxFinset`. -/
theorem modThreeBoxFinset_def {ι : Type*} [Fintype ι] (v : ι → ℕ) :
    modThreeBoxFinset v =
      @Finset.filter (ι → ℕ) (fun b ↦ 3 ∣ ∑ j, (v j + b j)) _
        (@Fintype.piFinset ι (Classical.decEq ι) _ _ fun j ↦ Finset.Iic (v j)) := by
  rfl

@[simp, grind =]
theorem mem_modThreeBoxFinset {ι : Type*} [Fintype ι] {v b : ι → ℕ} :
    b ∈ modThreeBoxFinset v ↔ (∀ j, b j ≤ v j) ∧ 3 ∣ ∑ j, (v j + b j) := by
  classical
  simp only [modThreeBoxFinset, Finset.mem_filter, Fintype.mem_piFinset, Finset.mem_Iic]

/-- Over a finite index type with decidable equality, `modThreeBoxFinset v` agrees with the
explicit `Fintype.piFinset` filter `{b ∈ Fintype.piFinset (fun j ↦ Finset.Iic (v j)) | ...}`. -/
theorem modThreeBoxFinset_eq_filter_piFinset {ι : Type*} [Fintype ι] [DecidableEq ι]
    (v : ι → ℕ) :
    modThreeBoxFinset v =
      {b ∈ Fintype.piFinset (fun j ↦ Finset.Iic (v j)) | 3 ∣ ∑ j, (v j + b j)} := by
  ext b
  simp

/-- For `v : ℕ`, the factor polynomial $G_v(X) = \sum_{k = v}^{2v} X^k \in \mathbb{Z}[X]$. -/
noncomputable def modThreeFactorPoly (v : ℕ) : Polynomial ℤ :=
  ∑ k ∈ Finset.Icc v (2 * v), Polynomial.X ^ k

/-- Definitional unfolding of `modThreeFactorPoly`. -/
theorem modThreeFactorPoly_def (v : ℕ) :
    modThreeFactorPoly v = ∑ k ∈ Finset.Icc v (2 * v), Polynomial.X ^ k := by
  rfl

@[simp]
theorem modThreeFactorPoly_zero : modThreeFactorPoly 0 = 1 := by
  simp [modThreeFactorPoly]

@[simp]
theorem eval_one_modThreeFactorPoly (v : ℕ) :
    (modThreeFactorPoly v).eval 1 = (v : ℤ) + 1 := by
  change Polynomial.evalRingHom 1 (modThreeFactorPoly v) = (v : ℤ) + 1
  rw [modThreeFactorPoly, map_sum]
  simp only [map_pow, Polynomial.coe_evalRingHom, Polynomial.eval_X, one_pow, Finset.sum_const,
    Nat.card_Icc, nsmul_eq_mul, mul_one]
  omega

/-- For a finite index type `ι` and bound tuple `v : ι → ℕ`, the product polynomial
$F_v(X) = \prod_j G_{v_j}(X) \in \mathbb{Z}[X]$. -/
noncomputable def modThreeProdPoly {ι : Type*} [Fintype ι] (v : ι → ℕ) : Polynomial ℤ :=
  ∏ j, modThreeFactorPoly (v j)

/-- Definitional unfolding of `modThreeProdPoly`. -/
theorem modThreeProdPoly_def {ι : Type*} [Fintype ι] (v : ι → ℕ) :
    modThreeProdPoly v = ∏ j, modThreeFactorPoly (v j) := by
  rfl

@[simp]
theorem eval_one_modThreeProdPoly {ι : Type*} [Fintype ι] (v : ι → ℕ) :
    (modThreeProdPoly v).eval 1 = ∏ j, ((v j : ℤ) + 1) := by
  rw [modThreeProdPoly, Polynomial.eval_prod]
  simp

private lemma modThreeFactorPoly_eq_sum_Iic (v : ℕ) :
    modThreeFactorPoly v = ∑ b ∈ Finset.Iic v, Polynomial.X ^ (v + b) := by
  rw [modThreeFactorPoly]
  refine (Finset.sum_nbij (fun b ↦ v + b) ?_ ?_ ?_ fun _ _ ↦ rfl).symm
  · intro b hb
    rw [Finset.mem_Iic] at hb
    exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
  · intro b₁ _ b₂ _ h; dsimp only at h; omega
  · intro k hk
    rw [Finset.mem_coe, Finset.mem_Icc] at hk
    exact ⟨k - v, Finset.mem_coe.mpr (Finset.mem_Iic.mpr (by omega)), by dsimp only; omega⟩

private lemma modThreeProdPoly_eq_sum_piFinset {ι : Type*} [Fintype ι] [DecidableEq ι]
    (v : ι → ℕ) : modThreeProdPoly v =
      ∑ b ∈ Fintype.piFinset (fun j ↦ Finset.Iic (v j)), Polynomial.X ^ (∑ j, (v j + b j)) := by
  rw [modThreeProdPoly]; simp_rw [modThreeFactorPoly_eq_sum_Iic]; rw [Finset.prod_univ_sum]
  exact Finset.sum_congr rfl fun b _ ↦
    Finset.prod_pow_eq_pow_sum Finset.univ (fun j ↦ v j + b j) (Polynomial.X : Polynomial ℤ)

private lemma monic_X_pow_three_sub_one : (Polynomial.X ^ 3 - 1 : Polynomial ℤ).Monic := by
  simpa using Polynomial.monic_X_pow_sub_C (1 : ℤ) (by decide : 3 ≠ 0)

private lemma degree_X_pow_three_sub_one : (Polynomial.X ^ 3 - 1 : Polynomial ℤ).degree = 3 := by
  simpa using Polynomial.degree_X_pow_sub_C (by decide : 0 < 3) (1 : ℤ)

private lemma X_pow_modByMonic_X_pow_three_sub_one (m : ℕ) :
    (Polynomial.X ^ m : Polynomial ℤ) %ₘ (Polynomial.X ^ 3 - 1) = Polynomial.X ^ (m % 3) := by
  have hdvd : (Polynomial.X ^ 3 - 1 : Polynomial ℤ) ∣
      Polynomial.X ^ m - Polynomial.X ^ (m % 3) := by
    have hexp : (Polynomial.X ^ m : Polynomial ℤ) =
        (Polynomial.X ^ 3) ^ (m / 3) * Polynomial.X ^ (m % 3) := by
      conv_lhs => rw [(Nat.div_add_mod m 3).symm, pow_add, pow_mul]
    rw [hexp, show (Polynomial.X ^ 3 : Polynomial ℤ) ^ (m / 3) * Polynomial.X ^ (m % 3) -
        Polynomial.X ^ (m % 3) =
        Polynomial.X ^ (m % 3) * ((Polynomial.X ^ 3) ^ (m / 3) - 1 ^ (m / 3)) by ring]
    exact dvd_mul_of_dvd_right (sub_dvd_pow_sub_pow (Polynomial.X ^ 3) 1 (m / 3)) _
  rw [Polynomial.modByMonic_eq_of_dvd_sub monic_X_pow_three_sub_one hdvd,
    (Polynomial.modByMonic_eq_self_iff monic_X_pow_three_sub_one).mpr]
  rw [Polynomial.degree_X_pow, degree_X_pow_three_sub_one]
  exact WithBot.coe_lt_coe.mpr (Nat.mod_lt m (by decide))

private lemma sum_modByMonic_int {α : Type*} (s : Finset α) (f : α → Polynomial ℤ) :
    (∑ x ∈ s, f x) %ₘ (Polynomial.X ^ 3 - 1) = ∑ x ∈ s, (f x %ₘ (Polynomial.X ^ 3 - 1)) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Polynomial.add_modByMonic, ih, Finset.sum_insert ha]

/-- The constant coefficient of the remainder of `modThreeProdPoly v` upon division by the monic
polynomial `X ^ 3 - 1` equals `(modThreeBoxFinset v).card`. -/
theorem coeff_zero_modByMonic_modThreeProdPoly {ι : Type*} [Fintype ι] (v : ι → ℕ) :
    (modThreeProdPoly v %ₘ (Polynomial.X ^ 3 - 1)).coeff 0 = ((modThreeBoxFinset v).card : ℤ) := by
  classical
  rw [modThreeProdPoly_eq_sum_piFinset, sum_modByMonic_int]
  simp_rw [X_pow_modByMonic_X_pow_three_sub_one]
  change Polynomial.lcoeff ℤ 0 _ = _
  rw [map_sum]
  simp only [Polynomial.lcoeff_apply, Polynomial.coeff_X_pow, eq_comm (a := (0 : ℕ)),
    ← Nat.dvd_iff_mod_eq_zero]
  rw [Finset.sum_boole, modThreeBoxFinset_eq_filter_piFinset]

/-- Euclidean division decomposition of `modThreeProdPoly v` by `X ^ 3 - 1`: there exist
`Q : Polynomial ℤ` and `B, C : ℤ` such that
`modThreeProdPoly v = Q * (X ^ 3 - 1) + (A + B X + C X ^ 2)` with
`A = (modThreeBoxFinset v).card`. -/
theorem modThreeProdPoly_eq_mul_X_pow_three_sub_one_add {ι : Type*} [Fintype ι] (v : ι → ℕ) :
    ∃ (Q : Polynomial ℤ) (B C : ℤ),
      modThreeProdPoly v =
        Q * (Polynomial.X ^ 3 - 1) +
          (Polynomial.C ((modThreeBoxFinset v).card : ℤ) +
            Polynomial.C B * Polynomial.X + Polynomial.C C * Polynomial.X ^ 2) := by
  set R := modThreeProdPoly v %ₘ (Polynomial.X ^ 3 - 1)
  set Q := modThreeProdPoly v /ₘ (Polynomial.X ^ 3 - 1)
  refine ⟨Q, R.coeff 1, R.coeff 2, ?_⟩
  have hdiv := Polynomial.modByMonic_add_div (modThreeProdPoly v) (Polynomial.X ^ 3 - 1)
  have hdeg : R.degree < 3 := by
    simpa [R, degree_X_pow_three_sub_one] using
      Polynomial.degree_modByMonic_lt (modThreeProdPoly v) monic_X_pow_three_sub_one
  have hR : R = Polynomial.C (R.coeff 0) + Polynomial.C (R.coeff 1) * Polynomial.X +
      Polynomial.C (R.coeff 2) * Polynomial.X ^ 2 := by
    ext n
    simp only [Polynomial.coeff_add, Polynomial.coeff_C, Polynomial.coeff_C_mul,
      Polynomial.coeff_X, Polynomial.coeff_X_pow]
    rcases lt_or_ge n 3 with hn | hn
    · interval_cases n <;> simp
    · have h0 : R.coeff n = 0 := Polynomial.coeff_eq_zero_of_degree_lt
        (lt_of_lt_of_le hdeg (WithBot.coe_le_coe.mpr hn))
      simp [h0, show n ≠ 0 by omega, show 1 ≠ n by omega, show n ≠ 2 by omega]
  rw [← coeff_zero_modByMonic_modThreeProdPoly v, ← hR]; linear_combination -hdiv

private lemma kroneckerSym_two_three : TauCeti.kroneckerSym 2 3 = -1 := by
  change TauCeti.kroneckerSym 2 (3 : ℕ) = -1
  rw [TauCeti.kroneckerSym_eq_jacobiSym 2 (by decide), jacobiSym.at_two (by decide)]
  decide

private lemma aeval_modThreeFactorPoly_of_one_add_add_sq_eq_zero {R : Type*} [CommRing R]
    {ζ : R} (hζ : 1 + ζ + ζ ^ 2 = 0) (v : ℕ) :
    Polynomial.aeval ζ (modThreeFactorPoly v) =
      (TauCeti.kroneckerSym ((v : ℤ) + 1) 3 : R) := by
  have hζ3 : ζ ^ 3 = 1 := by linear_combination (ζ - 1) * hζ
  have hsum (n : ℕ) : modThreeFactorPoly n =
      Polynomial.X ^ n * ∑ i ∈ Finset.range (n + 1), Polynomial.X ^ i := by
    have hIic : Finset.Iic n = Finset.range (n + 1) := by ext x; simp
    rw [modThreeFactorPoly_eq_sum_Iic, hIic, Finset.mul_sum]
    exact Finset.sum_congr rfl fun b _ ↦ pow_add _ _ _
  have hper_poly (n : ℕ) :
      Polynomial.aeval ζ (modThreeFactorPoly (n + 3)) =
        Polynomial.aeval ζ (modThreeFactorPoly n) := by
    rw [hsum (n + 3), hsum n]
    simp only [map_mul, map_pow, Polynomial.aeval_X, map_sum]
    rw [show ζ ^ (n + 3) = ζ ^ n by rw [pow_add, hζ3, mul_one]]
    congr 1
    rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ]
    linear_combination ζ ^ (n + 1) * hζ
  have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  have hper_kron (n : ℕ) :
      TauCeti.kroneckerSym (((n + 3 : ℕ) : ℤ) + 1) 3 =
        TauCeti.kroneckerSym ((n : ℤ) + 1) 3 := by
    change TauCeti.kroneckerSym (((n + 3 : ℕ) : ℤ) + 1) (3 : ℕ) =
      TauCeti.kroneckerSym ((n : ℤ) + 1) (3 : ℕ)
    rw [TauCeti.kroneckerSym_eq_legendreSym _ 3 (by decide),
      TauCeti.kroneckerSym_eq_legendreSym _ 3 (by decide),
      legendreSym.mod 3 (((n + 3 : ℕ) : ℤ) + 1), legendreSym.mod 3 ((n : ℤ) + 1)]
    congr 1; push_cast; omega
  induction v using Nat.strongRecOn with
  | ind v ih =>
    rcases lt_or_ge v 3 with hv | hv
    · interval_cases v
      · simp [modThreeFactorPoly]
      · rw [modThreeFactorPoly, Nat.mul_one, show Finset.Icc 1 2 = {1, 2} by decide,
          Finset.sum_insert (by decide), Finset.sum_singleton, pow_one, map_add, map_pow,
          Polynomial.aeval_X, Nat.cast_one, one_add_one_eq_two, kroneckerSym_two_three,
          Int.cast_neg, Int.cast_one]
        linear_combination hζ
      · have hk : TauCeti.kroneckerSym 3 3 = 0 :=
          TauCeti.kroneckerSym_eq_zero_iff.mpr (by decide)
        rw [modThreeFactorPoly, show 2 * 2 = 4 from rfl,
          show Finset.Icc 2 4 = {2, 3, 4} by decide,
          Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton,
          map_add, map_add, map_pow, map_pow, map_pow, Polynomial.aeval_X,
          show ((2 : ℕ) : ℤ) + 1 = 3 by norm_num, hk, Int.cast_zero]
        linear_combination ζ ^ 2 * hζ
    · obtain ⟨k, rfl⟩ : ∃ k, v = k + 3 := ⟨v - 3, by omega⟩
      rw [hper_poly k, hper_kron k]
      exact ih k (by omega)

private lemma kroneckerSym_prod_three {ι : Type*} [Fintype ι] (f : ι → ℤ) (hf : ∀ j, f j ≠ 0) :
    ∏ j, TauCeti.kroneckerSym (f j) 3 = TauCeti.kroneckerSym (∏ j, f j) 3 := by
  classical
  suffices ∀ s : Finset ι,
      ∏ j ∈ s, TauCeti.kroneckerSym (f j) 3 = TauCeti.kroneckerSym (∏ j ∈ s, f j) 3 from
    this Finset.univ
  intro s; induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha,
      TauCeti.kroneckerSym_mul_left (hf a) (Finset.prod_ne_zero_iff.mpr fun j _ ↦ hf j), ih]

/-- Closed integer formula for the mod-`3` box cardinality:
`3 * |T(v)| = (∏ j, (v j + 1)) + 2 * ((∏ j, (v j + 1)) / 3)`. -/
theorem three_mul_card_modThreeBoxFinset {ι : Type*} [Fintype ι] (v : ι → ℕ) :
    (3 * (modThreeBoxFinset v).card : ℤ) =
      (∏ j, ((v j : ℤ) + 1)) + 2 * TauCeti.kroneckerSym (∏ j, ((v j : ℤ) + 1)) 3 := by
  let E := QuadraticAlgebra ℤ (-1) (-1)
  have hζ : 1 + (ω : E) + (ω : E) ^ 2 = 0 := by ext <;> simp [sq]
  have hζ3 : (ω : E) ^ 3 = 1 := by linear_combination ((ω : E) - 1) * hζ
  have hζ2 : 1 + (ω : E) ^ 2 + ((ω : E) ^ 2) ^ 2 = 0 := by linear_combination hζ + (ω : E) * hζ3
  obtain ⟨Q, B, C, hF⟩ := modThreeProdPoly_eq_mul_X_pow_three_sub_one_add v
  set A : ℤ := ((modThreeBoxFinset v).card : ℤ)
  have hevC (x : E) (c : ℤ) : Polynomial.aeval x (Polynomial.C c) = (c : E) := by
    rw [Polynomial.aeval_C, eq_intCast]
  have hev_sum : Polynomial.aeval (1 : E) (modThreeProdPoly v) +
      Polynomial.aeval (ω : E) (modThreeProdPoly v) +
      Polynomial.aeval ((ω : E) ^ 2) (modThreeProdPoly v) = ((3 * A : ℤ) : E) := by
    rw [hF]
    simp only [map_add, map_mul, map_sub, map_pow, map_one, Polynomial.aeval_X, hevC, Int.cast_mul,
      Int.cast_ofNat]
    linear_combination (Polynomial.aeval (ω : E) Q) * hζ3 +
      (Polynomial.aeval ((ω : E) ^ 2) Q) * (((ω : E) ^ 3 + 1) * hζ3) +
      ((B : E) + C) * hζ + (C : E) * (ω : E) * hζ3
  have hev1 : Polynomial.aeval (1 : E) (modThreeProdPoly v) =
      ((∏ j, ((v j : ℤ) + 1) : ℤ) : E) := by
    rw [modThreeProdPoly, map_prod, Int.cast_prod]
    refine Finset.prod_congr rfl fun j _ ↦ ?_
    rw [modThreeFactorPoly, map_sum]
    simp only [map_pow, Polynomial.aeval_X, one_pow, Finset.sum_const, Nat.card_Icc, nsmul_eq_mul,
      mul_one]
    rw [show 2 * v j + 1 - v j = v j + 1 by omega]; push_cast; rfl
  have hev_root {ξ : E} (hξ : 1 + ξ + ξ ^ 2 = 0) :
      Polynomial.aeval ξ (modThreeProdPoly v) =
        (TauCeti.kroneckerSym (∏ j, ((v j : ℤ) + 1)) 3 : E) := by
    rw [modThreeProdPoly, map_prod]
    simp_rw [aeval_modThreeFactorPoly_of_one_add_add_sq_eq_zero hξ]
    rw [← Int.cast_prod, kroneckerSym_prod_three _ (fun j ↦ by positivity)]
  have hEq : ((3 * A : ℤ) : E) = (((∏ j, ((v j : ℤ) + 1)) +
      2 * TauCeti.kroneckerSym (∏ j, ((v j : ℤ) + 1)) 3 : ℤ) : E) := by
    rw [← hev_sum, hev1, hev_root hζ, hev_root hζ2]; push_cast; ring
  have hre : ∀ m : ℤ, ((m : E).re : ℤ) = m := fun _ ↦ rfl
  simpa only [hre, A] using congrArg QuadraticAlgebra.re hEq

/-- Rational form of the mod-`3` box cardinality formula:
`|T(v)| = (1 / 3) * ((∏ j, (v j + 1)) + 2 * ((∏ j, (v j + 1)) / 3))`. -/
theorem card_modThreeBoxFinset_rat {ι : Type*} [Fintype ι] (v : ι → ℕ) :
    ((modThreeBoxFinset v).card : ℚ) = (1 / 3 : ℚ) * ((∏ j, ((v j : ℚ) + 1)) +
      2 * (TauCeti.kroneckerSym (∏ j, ((v j : ℤ) + 1)) 3 : ℚ)) := by
  have h : (3 * (modThreeBoxFinset v).card : ℚ) = (∏ j, ((v j : ℚ) + 1)) +
      2 * (TauCeti.kroneckerSym (∏ j, ((v j : ℤ) + 1)) 3 : ℚ) := by
    exact_mod_cast three_mul_card_modThreeBoxFinset v
  linarith

/-- Specialization of `three_mul_card_modThreeBoxFinset` indexed over a finite set `s : Finset α`,
expressing the product directly over `j ∈ s`. -/
theorem three_mul_card_modThreeBoxFinset_subtype {α : Type*} (s : Finset α) (v : α → ℕ) :
    (3 * (modThreeBoxFinset (fun j : s ↦ v j)).card : ℤ) = (∏ j ∈ s, ((v j : ℤ) + 1)) +
      2 * TauCeti.kroneckerSym (∏ j ∈ s, ((v j : ℤ) + 1)) 3 := by
  have h := three_mul_card_modThreeBoxFinset (fun j : s ↦ v j)
  rwa [Finset.prod_coe_sort s (fun j ↦ (v j : ℤ) + 1)] at h

/-- Specialization of `card_modThreeBoxFinset_subtype_rat` indexed over a finite set `s : Finset α`,
expressing the product directly over `j ∈ s`. -/
theorem card_modThreeBoxFinset_subtype_rat {α : Type*} (s : Finset α) (v : α → ℕ) :
    ((modThreeBoxFinset (fun j : s ↦ v j)).card : ℚ) = (1 / 3 : ℚ) * ((∏ j ∈ s, ((v j : ℚ) + 1)) +
      2 * (TauCeti.kroneckerSym (∏ j ∈ s, ((v j : ℤ) + 1)) 3 : ℚ)) := by
  have h := card_modThreeBoxFinset_rat (fun j : s ↦ v j)
  rwa [Finset.prod_coe_sort s (fun j ↦ (v j : ℚ) + 1),
    Finset.prod_coe_sort s (fun j ↦ (v j : ℤ) + 1)] at h

/-- Concrete benchmark (`v = ![4, 1, 1]` with `V = 5 * 2 * 2 = 20` and `(20 / 3) = -1`):
`modThreeBoxFinset ![4, 1, 1]` has cardinality `6`. -/
theorem card_modThreeBoxFinset_example : (modThreeBoxFinset ![4, 1, 1]).card = 6 := by
  let v₀ : Fin 3 → ℕ := ![4, 1, 1]
  have h := three_mul_card_modThreeBoxFinset v₀
  have hprod : (∏ j : Fin 3, ((v₀ j : ℤ) + 1)) = 20 := by simp [v₀, Fin.prod_univ_three]
  have hk : TauCeti.kroneckerSym 20 3 = -1 := by
    change TauCeti.kroneckerSym 20 (3 : ℕ) = -1
    rw [TauCeti.kroneckerSym_eq_jacobiSym 20 (by decide), jacobiSym.mod_left 20 3,
      show (20 : ℤ) % (3 : ℕ) = 2 by norm_num,
      ← TauCeti.kroneckerSym_eq_jacobiSym 2 (by decide : Odd 3)]; exact kroneckerSym_two_three
  rw [hprod, hk] at h; dsimp [v₀] at h; omega

end ModThreeBox

end Papers.arxiv_2208_02454
