module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zewen Shen, Kirill Serkh, "Rapid evaluation
   of Newtonian potentials on planar domains", arXiv:2208.10443,
   https://arxiv.org/abs/2208.10443, DOI: https://doi.org/10.1137/22M1526666. Original paper
   copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2208_10443.PotentialAlgorithm

/-!
# Scaled and Shifted Bivariate Anti-Laplacian and `v4` Complexity Identities

Formalization of `test225.tex` (`arXiv:2208.10443v4`, Section 4.1
lines 774–825, Section 4.4 lines 932–988, Section 5.3 Table 3 (`\label{tab:poi_prob_size}`,
lines 1448–1489)) under standard Lean axioms in `namespace Papers.arxiv_2208_10443`: scaled
monomials (`scaledMonom`, `pderiv`s), `v4` recurrences `\label{for:antix}`, `\label{for:antiy}`
(`scaledAntiLaplacianMonomX/Y/Balanced`, `(0, 0, 1, 1)` compatibility), right-inverses
(`laplacian_scaledAntiLaplacianMonom*`, `laplacian_evalMvPolyE_*`), total-degree bounds,
Remark 4.1 step bounds (`scaledAntiLaplacianStepsX/Y`, support-cardinality link), `(0, 0)` &
`(2, 2)` chained-`=` disproofs, `precomputation_complexity_le_totNodes`, and
`sourceToTargetRatio_eq`.
-/

public section

namespace Papers.arxiv_2208_10443
open MvPolynomial

/-! ### Scaled and Shifted Bivariate Monomials -/

/-- Scaled and shifted monomial `((X 0 - C c) * C s⁻¹) ^ m * ((X 1 - C d) * C t⁻¹) ^ n`. -/
noncomputable def scaledMonom (c d s t : ℝ) (m n : ℕ) : MvPolynomial (Fin 2) ℝ :=
  ((X 0 - C c) * C s⁻¹) ^ m * ((X 1 - C d) * C t⁻¹) ^ n
theorem scaledMonom_def (c d s t : ℝ) (m n : ℕ) :
    scaledMonom c d s t m n = ((X 0 - C c) * C s⁻¹) ^ m * ((X 1 - C d) * C t⁻¹) ^ n := by rfl

/-- Evaluation of `scaledMonom c d s t m n` at `x : Fin 2 → ℝ`. -/
@[simp, grind =] theorem eval_scaledMonom (c d s t : ℝ) (m n : ℕ) (x : Fin 2 → ℝ) :
    eval x (scaledMonom c d s t m n) = ((x 0 - c) / s) ^ m * ((x 1 - d) / t) ^ n := by
  rw [scaledMonom_def]; simp only [map_mul, map_pow, map_sub, eval_X, eval_C, div_eq_mul_inv]
/-- Evaluation of `scaledMonom c d s t m n` on `EuclideanSpace ℝ (Fin 2)`. -/
@[grind =] theorem evalMvPolyE_scaledMonom (c d s t : ℝ) (m n : ℕ)
    (x : EuclideanSpace ℝ (Fin 2)) :
    evalMvPolyE (scaledMonom c d s t m n) x = ((x 0 - c) / s) ^ m * ((x 1 - d) / t) ^ n := by
  rw [evalMvPolyE_def, eval_scaledMonom]
/-- Compatibility of `scaledMonom 0 0 1 1` with unshifted unit monomials. -/
@[simp, grind =] theorem scaledMonom_zero_zero_one_one (m n : ℕ) :
    scaledMonom 0 0 1 1 m n = X 0 ^ m * X 1 ^ n := by rw [scaledMonom_def]; simp

private lemma totalDegree_sub_le (p q : MvPolynomial (Fin 2) ℝ) :
    (p - q).totalDegree ≤ max p.totalDegree q.totalDegree := by
  rw [sub_eq_add_neg, ← neg_one_smul ℝ q]
  exact (totalDegree_add _ _).trans
    (max_le (le_max_left _ _) ((totalDegree_smul_le _ _).trans (le_max_right _ _)))

private lemma totalDegree_shift_le (i : Fin 2) (a b : ℝ) :
    ((X i - C a) * C b : MvPolynomial (Fin 2) ℝ).totalDegree ≤ 1 := by
  have h1 : (X i - C a).totalDegree ≤ 1 := (totalDegree_sub_le _ _).trans
    (max_le (totalDegree_X i).le ((totalDegree_C a).le.trans (by omega)))
  have h2 : (C (σ := Fin 2) b).totalDegree ≤ 0 := (totalDegree_C b).le
  exact (totalDegree_mul _ _).trans (by omega)

/-- Total-degree bound `(scaledMonom c d s t m n).totalDegree ≤ m + n`. -/
theorem totalDegree_scaledMonom_le (c d s t : ℝ) (m n : ℕ) :
    (scaledMonom c d s t m n).totalDegree ≤ m + n := by
  rw [scaledMonom_def]
  refine (totalDegree_mul _ _).trans (Nat.add_le_add ?_ ?_)
  · exact (totalDegree_pow _ _).trans
      (by simpa using Nat.mul_le_mul_left m (totalDegree_shift_le 0 c s⁻¹))
  · exact (totalDegree_pow _ _).trans
      (by simpa using Nat.mul_le_mul_left n (totalDegree_shift_le 1 d t⁻¹))

private lemma pderiv_shift_self (i : Fin 2) (a b : ℝ) :
    pderiv i ((X i - C a) * C b) = C b := by
  rw [pderiv_mul, pderiv_C, mul_zero, add_zero, map_sub, pderiv_X_self, pderiv_C, sub_zero, one_mul]
private lemma pderiv_shift_pow_ne {i j : Fin 2} (hij : i ≠ j) (a b : ℝ) (k : ℕ) :
    pderiv i (((X j - C a) * C b) ^ k) = 0 := by
  rw [pderiv_pow, pderiv_mul, pderiv_C, mul_zero, add_zero, map_sub, pderiv_X_of_ne hij.symm,
    pderiv_C, sub_zero, zero_mul, mul_zero]

theorem pderiv_zero_scaledMonom_zero (c d s t : ℝ) (n : ℕ) :
    pderiv 0 (scaledMonom c d s t 0 n) = 0 := by
  rw [scaledMonom_def, pow_zero, one_mul, pderiv_shift_pow_ne (by decide)]
theorem pderiv_zero_scaledMonom_succ (c d s t : ℝ) (m n : ℕ) :
    pderiv 0 (scaledMonom c d s t (m + 1) n) = ((m + 1 : ℝ) * s⁻¹) • scaledMonom c d s t m n := by
  rw [scaledMonom_def, scaledMonom_def, pderiv_mul,
    pderiv_shift_pow_ne (show (0 : Fin 2) ≠ 1 by decide), mul_zero, add_zero, pderiv_pow,
    pderiv_shift_self, Nat.add_sub_cancel, Algebra.smul_def, ← C_eq_algebraMap, map_mul]
  simp only [Nat.cast_add, Nat.cast_one, map_add, map_natCast, map_one]; ring
theorem pderiv_zero_scaledMonom_add_two (c d s t : ℝ) (m n : ℕ) :
    pderiv 0 (scaledMonom c d s t (m + 2) n) =
      ((m + 2 : ℝ) * s⁻¹) • scaledMonom c d s t (m + 1) n := by
  simpa [add_assoc, one_add_one_eq_two] using pderiv_zero_scaledMonom_succ c d s t (m + 1) n
theorem pderiv_zero_pderiv_zero_scaledMonom_zero (c d s t : ℝ) (n : ℕ) :
    pderiv 0 (pderiv 0 (scaledMonom c d s t 0 n)) = 0 := by
  rw [pderiv_zero_scaledMonom_zero, map_zero]
theorem pderiv_zero_pderiv_zero_scaledMonom_one (c d s t : ℝ) (n : ℕ) :
    pderiv 0 (pderiv 0 (scaledMonom c d s t 1 n)) = 0 := by
  rw [pderiv_zero_scaledMonom_succ, Derivation.map_smul, pderiv_zero_scaledMonom_zero, smul_zero]
theorem pderiv_zero_pderiv_zero_scaledMonom_add_two (c d s t : ℝ) (m n : ℕ) :
    pderiv 0 (pderiv 0 (scaledMonom c d s t (m + 2) n)) =
      (((m + 2 : ℝ) * (m + 1)) * s⁻¹ ^ 2) • scaledMonom c d s t m n := by
  rw [pderiv_zero_scaledMonom_add_two, Derivation.map_smul, pderiv_zero_scaledMonom_succ, smul_smul]
  congr 1; ring
theorem pderiv_one_scaledMonom_zero (c d s t : ℝ) (m : ℕ) :
    pderiv 1 (scaledMonom c d s t m 0) = 0 := by
  rw [scaledMonom_def, pow_zero, mul_one, pderiv_shift_pow_ne (by decide)]
theorem pderiv_one_scaledMonom_succ (c d s t : ℝ) (m n : ℕ) :
    pderiv 1 (scaledMonom c d s t m (n + 1)) = ((n + 1 : ℝ) * t⁻¹) • scaledMonom c d s t m n := by
  rw [scaledMonom_def, scaledMonom_def, pderiv_mul,
    pderiv_shift_pow_ne (show (1 : Fin 2) ≠ 0 by decide), zero_mul, zero_add, pderiv_pow,
    pderiv_shift_self, Nat.add_sub_cancel, Algebra.smul_def, ← C_eq_algebraMap, map_mul]
  simp only [Nat.cast_add, Nat.cast_one, map_add, map_natCast, map_one]; ring
theorem pderiv_one_scaledMonom_add_two (c d s t : ℝ) (m n : ℕ) :
    pderiv 1 (scaledMonom c d s t m (n + 2)) =
      ((n + 2 : ℝ) * t⁻¹) • scaledMonom c d s t m (n + 1) := by
  simpa [add_assoc, one_add_one_eq_two] using pderiv_one_scaledMonom_succ c d s t m (n + 1)
theorem pderiv_one_pderiv_one_scaledMonom_zero (c d s t : ℝ) (m : ℕ) :
    pderiv 1 (pderiv 1 (scaledMonom c d s t m 0)) = 0 := by
  rw [pderiv_one_scaledMonom_zero, map_zero]
theorem pderiv_one_pderiv_one_scaledMonom_one (c d s t : ℝ) (m : ℕ) :
    pderiv 1 (pderiv 1 (scaledMonom c d s t m 1)) = 0 := by
  rw [pderiv_one_scaledMonom_succ, Derivation.map_smul, pderiv_one_scaledMonom_zero, smul_zero]
theorem pderiv_one_pderiv_one_scaledMonom_add_two (c d s t : ℝ) (m n : ℕ) :
    pderiv 1 (pderiv 1 (scaledMonom c d s t m (n + 2))) =
      (((n + 2 : ℝ) * (n + 1)) * t⁻¹ ^ 2) • scaledMonom c d s t m n := by
  rw [pderiv_one_scaledMonom_add_two, Derivation.map_smul, pderiv_one_scaledMonom_succ, smul_smul]
  congr 1; ring

/-! ### Exact `v4` Recurrences -/

/-- `x`-swept scaled anti-Laplacian (`test225.tex:782–786, 804–808`). -/
noncomputable def scaledAntiLaplacianMonomX (c d s t : ℝ) : ℕ → ℕ → MvPolynomial (Fin 2) ℝ
  | m, 0 => (s ^ 2 / (((m : ℝ) + 1) * ((m : ℝ) + 2))) • scaledMonom c d s t (m + 2) 0
  | m, 1 => (s ^ 2 / (((m : ℝ) + 1) * ((m : ℝ) + 2))) • scaledMonom c d s t (m + 2) 1
  | m, n + 2 =>
      (s ^ 2 / (((m : ℝ) + 2) * ((m : ℝ) + 1))) • scaledMonom c d s t (m + 2) (n + 2) -
        (s ^ 2 * ((n : ℝ) + 2) * ((n : ℝ) + 1) / (t ^ 2 * ((m : ℝ) + 2) * ((m : ℝ) + 1))) •
          scaledAntiLaplacianMonomX c d s t (m + 2) n

theorem scaledAntiLaplacianMonomX_def (c d s t : ℝ) (m n : ℕ) :
    scaledAntiLaplacianMonomX c d s t m n = match n with
      | 0 => (s ^ 2 / (((m : ℝ) + 1) * ((m : ℝ) + 2))) • scaledMonom c d s t (m + 2) 0
      | 1 => (s ^ 2 / (((m : ℝ) + 1) * ((m : ℝ) + 2))) • scaledMonom c d s t (m + 2) 1
      | k + 2 => (s ^ 2 / (((m : ℝ) + 2) * ((m : ℝ) + 1))) • scaledMonom c d s t (m + 2) (k + 2) -
          (s ^ 2 * ((k : ℝ) + 2) * ((k : ℝ) + 1) / (t ^ 2 * ((m : ℝ) + 2) * ((m : ℝ) + 1))) •
            scaledAntiLaplacianMonomX c d s t (m + 2) k := by rcases n with _ | _ | k <;> rfl
@[simp, grind =] theorem scaledAntiLaplacianMonomX_zero (c d s t : ℝ) (m : ℕ) :
    scaledAntiLaplacianMonomX c d s t m 0 =
      (s ^ 2 / (((m : ℝ) + 1) * ((m : ℝ) + 2))) • scaledMonom c d s t (m + 2) 0 := by rfl
@[simp, grind =] theorem scaledAntiLaplacianMonomX_one (c d s t : ℝ) (m : ℕ) :
    scaledAntiLaplacianMonomX c d s t m 1 =
      (s ^ 2 / (((m : ℝ) + 1) * ((m : ℝ) + 2))) • scaledMonom c d s t (m + 2) 1 := by rfl
@[simp, grind =] theorem scaledAntiLaplacianMonomX_add_two (c d s t : ℝ) (m n : ℕ) :
    scaledAntiLaplacianMonomX c d s t m (n + 2) =
      (s ^ 2 / (((m : ℝ) + 2) * ((m : ℝ) + 1))) • scaledMonom c d s t (m + 2) (n + 2) -
        (s ^ 2 * ((n : ℝ) + 2) * ((n : ℝ) + 1) / (t ^ 2 * ((m : ℝ) + 2) * ((m : ℝ) + 1))) •
          scaledAntiLaplacianMonomX c d s t (m + 2) n := by rfl

/-- `y`-swept scaled anti-Laplacian (`test225.tex:792–797, 809–812`). -/
noncomputable def scaledAntiLaplacianMonomY (c d s t : ℝ) : ℕ → ℕ → MvPolynomial (Fin 2) ℝ
  | 0, n => (t ^ 2 / (((n : ℝ) + 1) * ((n : ℝ) + 2))) • scaledMonom c d s t 0 (n + 2)
  | 1, n => (t ^ 2 / (((n : ℝ) + 1) * ((n : ℝ) + 2))) • scaledMonom c d s t 1 (n + 2)
  | m + 2, n =>
      (t ^ 2 / (((n : ℝ) + 2) * ((n : ℝ) + 1))) • scaledMonom c d s t (m + 2) (n + 2) -
        (t ^ 2 * ((m : ℝ) + 2) * ((m : ℝ) + 1) / (s ^ 2 * ((n : ℝ) + 2) * ((n : ℝ) + 1))) •
          scaledAntiLaplacianMonomY c d s t m (n + 2)

theorem scaledAntiLaplacianMonomY_def (c d s t : ℝ) (m n : ℕ) :
    scaledAntiLaplacianMonomY c d s t m n = match m with
      | 0 => (t ^ 2 / (((n : ℝ) + 1) * ((n : ℝ) + 2))) • scaledMonom c d s t 0 (n + 2)
      | 1 => (t ^ 2 / (((n : ℝ) + 1) * ((n : ℝ) + 2))) • scaledMonom c d s t 1 (n + 2)
      | k + 2 => (t ^ 2 / (((n : ℝ) + 2) * ((n : ℝ) + 1))) • scaledMonom c d s t (k + 2) (n + 2) -
          (t ^ 2 * ((k : ℝ) + 2) * ((k : ℝ) + 1) / (s ^ 2 * ((n : ℝ) + 2) * ((n : ℝ) + 1))) •
            scaledAntiLaplacianMonomY c d s t k (n + 2) := by rcases m with _ | _ | k <;> rfl
@[simp, grind =] theorem scaledAntiLaplacianMonomY_zero (c d s t : ℝ) (n : ℕ) :
    scaledAntiLaplacianMonomY c d s t 0 n =
      (t ^ 2 / (((n : ℝ) + 1) * ((n : ℝ) + 2))) • scaledMonom c d s t 0 (n + 2) := by rfl
@[simp, grind =] theorem scaledAntiLaplacianMonomY_one (c d s t : ℝ) (n : ℕ) :
    scaledAntiLaplacianMonomY c d s t 1 n =
      (t ^ 2 / (((n : ℝ) + 1) * ((n : ℝ) + 2))) • scaledMonom c d s t 1 (n + 2) := by rfl
@[simp, grind =] theorem scaledAntiLaplacianMonomY_add_two (c d s t : ℝ) (m n : ℕ) :
    scaledAntiLaplacianMonomY c d s t (m + 2) n =
      (t ^ 2 / (((n : ℝ) + 2) * ((n : ℝ) + 1))) • scaledMonom c d s t (m + 2) (n + 2) -
        (t ^ 2 * ((m : ℝ) + 2) * ((m : ℝ) + 1) / (s ^ 2 * ((n : ℝ) + 2) * ((n : ℝ) + 1))) •
          scaledAntiLaplacianMonomY c d s t m (n + 2) := by rfl

/-- Balanced scaled monomial anti-Laplacian selecting the shorter sweep. -/
noncomputable def scaledAntiLaplacianMonomBalanced (c d s t : ℝ) (m n : ℕ) :
    MvPolynomial (Fin 2) ℝ :=
  if n ≤ m then scaledAntiLaplacianMonomX c d s t m n else scaledAntiLaplacianMonomY c d s t m n
theorem scaledAntiLaplacianMonomBalanced_def (c d s t : ℝ) (m n : ℕ) :
    scaledAntiLaplacianMonomBalanced c d s t m n =
      if n ≤ m then scaledAntiLaplacianMonomX c d s t m n
      else scaledAntiLaplacianMonomY c d s t m n := by rfl
@[simp, grind =] theorem scaledAntiLaplacianMonomBalanced_of_le (c d s t : ℝ) {m n : ℕ}
    (h : n ≤ m) :
    scaledAntiLaplacianMonomBalanced c d s t m n = scaledAntiLaplacianMonomX c d s t m n := by
  simp [scaledAntiLaplacianMonomBalanced_def, h]
@[simp, grind =] theorem scaledAntiLaplacianMonomBalanced_of_lt (c d s t : ℝ) {m n : ℕ}
    (h : m < n) :
    scaledAntiLaplacianMonomBalanced c d s t m n = scaledAntiLaplacianMonomY c d s t m n := by
  simp [scaledAntiLaplacianMonomBalanced_def, not_le_of_gt h]

/-- Compatibility of `scaledAntiLaplacianMonomX 0 0 1 1` with `MvPolynomial.antiLaplacianMonomX`. -/
theorem scaledAntiLaplacianMonomX_zero_zero_one_one (m n : ℕ) :
    scaledAntiLaplacianMonomX 0 0 1 1 m n = antiLaplacianMonomX ℝ m n := by
  induction n using Nat.strong_induction_on generalizing m with
  | _ n ih =>
    rcases n with _ | _ | k
    · rw [scaledAntiLaplacianMonomX_zero, antiLaplacianMonomX_rec]; simp
    · rw [scaledAntiLaplacianMonomX_one, antiLaplacianMonomX_rec]; simp
    · rw [scaledAntiLaplacianMonomX_add_two, ih k (by omega) (m + 2),
        antiLaplacianMonomX_rec ℝ m (k + 2)]
      simp only [scaledMonom_zero_zero_one_one, Nat.add_sub_cancel, one_pow, one_mul, Rat.cast_div,
        Rat.cast_mul, Rat.cast_add, Rat.cast_sub, Rat.cast_one, Rat.cast_natCast, Rat.cast_ofNat,
        eq_ratCast]; congr 2 <;> (push_cast; ring)

/-- Compatibility of `scaledAntiLaplacianMonomY 0 0 1 1` with `MvPolynomial.antiLaplacianMonomY`. -/
theorem scaledAntiLaplacianMonomY_zero_zero_one_one (m n : ℕ) :
    scaledAntiLaplacianMonomY 0 0 1 1 m n = antiLaplacianMonomY ℝ m n := by
  induction m using Nat.strong_induction_on generalizing n with
  | _ m ih =>
    rcases m with _ | _ | k
    · rw [scaledAntiLaplacianMonomY_zero, antiLaplacianMonomY_rec]; simp
    · rw [scaledAntiLaplacianMonomY_one, antiLaplacianMonomY_rec]; simp
    · rw [scaledAntiLaplacianMonomY_add_two, ih k (by omega) (n + 2),
        antiLaplacianMonomY_rec ℝ (k + 2) n]
      simp only [scaledMonom_zero_zero_one_one, Nat.add_sub_cancel, one_pow, one_mul, Rat.cast_div,
        Rat.cast_mul, Rat.cast_add, Rat.cast_sub, Rat.cast_one, Rat.cast_natCast, Rat.cast_ofNat,
        eq_ratCast]; congr 2 <;> (push_cast; ring)

/-- Compatibility of `scaledAntiLaplacianMonomBalanced 0 0 1 1` with
`MvPolynomial.antiLaplacianMonomBalanced`. -/
theorem scaledAntiLaplacianMonomBalanced_zero_zero_one_one (m n : ℕ) :
    scaledAntiLaplacianMonomBalanced 0 0 1 1 m n = antiLaplacianMonomBalanced ℝ m n := by
  rw [scaledAntiLaplacianMonomBalanced_def, antiLaplacianMonomBalanced_def]; split_ifs
  · exact scaledAntiLaplacianMonomX_zero_zero_one_one m n
  · exact scaledAntiLaplacianMonomY_zero_zero_one_one m n

/-! ### Right-Inverse Identities and Total-Degree Bounds -/

private lemma laplacian_fin_two (p : MvPolynomial (Fin 2) ℝ) :
    laplacian p = pderiv 0 (pderiv 0 p) + pderiv 1 (pderiv 1 p) := by
  rw [laplacian_apply, Fin.sum_univ_two]
private lemma scale_sq_inv_cancel {u : ℝ} (hu : u ≠ 0) (a : ℕ) :
    (u ^ 2 / (((a : ℝ) + 1) * ((a : ℝ) + 2))) * (((a + 2 : ℝ) * (a + 1)) * u⁻¹ ^ 2) = 1 := by
  field_simp [hu]
private lemma scale_sq_inv_cancel' {u : ℝ} (hu : u ≠ 0) (a : ℕ) :
    (u ^ 2 / (((a : ℝ) + 2) * ((a : ℝ) + 1))) * (((a + 2 : ℝ) * (a + 1)) * u⁻¹ ^ 2) = 1 := by
  field_simp [hu]
private lemma scale_ratio_eq {u v : ℝ} (hv : v ≠ 0) (a b : ℕ) :
    (u ^ 2 / (((a : ℝ) + 2) * ((a : ℝ) + 1))) * (((b + 2 : ℝ) * (b + 1)) * v⁻¹ ^ 2) =
      u ^ 2 * ((b : ℝ) + 2) * ((b : ℝ) + 1) / (v ^ 2 * ((a : ℝ) + 2) * ((a : ℝ) + 1)) := by
  field_simp [hv]

/-- Formal right-inverse identity for `scaledAntiLaplacianMonomX`. -/
@[simp, grind =] theorem laplacian_scaledAntiLaplacianMonomX {c d s t : ℝ} (hs : s ≠ 0)
    (ht : t ≠ 0) (m n : ℕ) :
    laplacian (scaledAntiLaplacianMonomX c d s t m n) = scaledMonom c d s t m n := by
  induction n using Nat.strong_induction_on generalizing m with
  | _ n ih =>
    rcases n with _ | _ | k
    · rw [scaledAntiLaplacianMonomX_zero, map_smul, laplacian_fin_two,
        pderiv_zero_pderiv_zero_scaledMonom_add_two, pderiv_one_pderiv_one_scaledMonom_zero,
        add_zero, smul_smul, scale_sq_inv_cancel hs m, one_smul]
    · rw [scaledAntiLaplacianMonomX_one, map_smul, laplacian_fin_two,
        pderiv_zero_pderiv_zero_scaledMonom_add_two, pderiv_one_pderiv_one_scaledMonom_one,
        add_zero, smul_smul, scale_sq_inv_cancel hs m, one_smul]
    · rw [scaledAntiLaplacianMonomX_add_two, map_sub, map_smul, map_smul, laplacian_fin_two,
        pderiv_zero_pderiv_zero_scaledMonom_add_two, pderiv_one_pderiv_one_scaledMonom_add_two,
        ih k (by omega) (m + 2), smul_add, smul_smul, smul_smul, scale_sq_inv_cancel' hs m,
        scale_ratio_eq ht m k, one_smul, add_sub_cancel_right]

/-- Formal right-inverse identity for `scaledAntiLaplacianMonomY`. -/
@[simp, grind =] theorem laplacian_scaledAntiLaplacianMonomY {c d s t : ℝ} (hs : s ≠ 0)
    (ht : t ≠ 0) (m n : ℕ) :
    laplacian (scaledAntiLaplacianMonomY c d s t m n) = scaledMonom c d s t m n := by
  induction m using Nat.strong_induction_on generalizing n with
  | _ m ih =>
    rcases m with _ | _ | k
    · rw [scaledAntiLaplacianMonomY_zero, map_smul, laplacian_fin_two,
        pderiv_zero_pderiv_zero_scaledMonom_zero, pderiv_one_pderiv_one_scaledMonom_add_two,
        zero_add, smul_smul, scale_sq_inv_cancel ht n, one_smul]
    · rw [scaledAntiLaplacianMonomY_one, map_smul, laplacian_fin_two,
        pderiv_zero_pderiv_zero_scaledMonom_one, pderiv_one_pderiv_one_scaledMonom_add_two,
        zero_add, smul_smul, scale_sq_inv_cancel ht n, one_smul]
    · rw [scaledAntiLaplacianMonomY_add_two, map_sub, map_smul, map_smul, laplacian_fin_two,
        pderiv_zero_pderiv_zero_scaledMonom_add_two, pderiv_one_pderiv_one_scaledMonom_add_two,
        ih k (by omega) (n + 2), smul_add, smul_smul, smul_smul, scale_sq_inv_cancel' ht n,
        scale_ratio_eq hs n k, one_smul, add_sub_cancel_left]

/-- Formal right-inverse identity for `scaledAntiLaplacianMonomBalanced`. -/
@[simp, grind =] theorem laplacian_scaledAntiLaplacianMonomBalanced {c d s t : ℝ} (hs : s ≠ 0)
    (ht : t ≠ 0) (m n : ℕ) :
    laplacian (scaledAntiLaplacianMonomBalanced c d s t m n) = scaledMonom c d s t m n := by
  rw [scaledAntiLaplacianMonomBalanced_def]; split_ifs
  · exact laplacian_scaledAntiLaplacianMonomX hs ht m n
  · exact laplacian_scaledAntiLaplacianMonomY hs ht m n

private lemma laplacian_evalMvPolyE_of {p q : MvPolynomial (Fin 2) ℝ} (h : laplacian p = q) :
    Laplacian.laplacian (evalMvPolyE p) = evalMvPolyE q := by
  have heq : ∀ r, evalMvPolyE r = fun x : EuclideanSpace ℝ (Fin 2) ↦ eval x r :=
    fun r ↦ funext (evalMvPolyE_def r)
  rw [heq p, heq q, laplacian_eval_euclidean, h]

@[simp, grind =] theorem laplacian_evalMvPolyE_scaledAntiLaplacianMonomX {c d s t : ℝ}
    (hs : s ≠ 0) (ht : t ≠ 0) (m n : ℕ) :
    Laplacian.laplacian (evalMvPolyE (scaledAntiLaplacianMonomX c d s t m n)) =
      evalMvPolyE (scaledMonom c d s t m n) :=
  laplacian_evalMvPolyE_of (laplacian_scaledAntiLaplacianMonomX hs ht m n)
@[simp, grind =] theorem laplacian_evalMvPolyE_scaledAntiLaplacianMonomY {c d s t : ℝ}
    (hs : s ≠ 0) (ht : t ≠ 0) (m n : ℕ) :
    Laplacian.laplacian (evalMvPolyE (scaledAntiLaplacianMonomY c d s t m n)) =
      evalMvPolyE (scaledMonom c d s t m n) :=
  laplacian_evalMvPolyE_of (laplacian_scaledAntiLaplacianMonomY hs ht m n)
@[simp, grind =] theorem laplacian_evalMvPolyE_scaledAntiLaplacianMonomBalanced {c d s t : ℝ}
    (hs : s ≠ 0) (ht : t ≠ 0) (m n : ℕ) :
    Laplacian.laplacian (evalMvPolyE (scaledAntiLaplacianMonomBalanced c d s t m n)) =
      evalMvPolyE (scaledMonom c d s t m n) :=
  laplacian_evalMvPolyE_of (laplacian_scaledAntiLaplacianMonomBalanced hs ht m n)

/-- Harmonic kernel difference between `x`-swept and `y`-swept scaled anti-Laplacians. -/
@[grind =] theorem laplacian_scaledAntiLaplacianMonomX_sub_Y {c d s t : ℝ} (hs : s ≠ 0)
    (ht : t ≠ 0) (m n : ℕ) :
    laplacian (scaledAntiLaplacianMonomX c d s t m n - scaledAntiLaplacianMonomY c d s t m n) =
      0 := by
  rw [map_sub, laplacian_scaledAntiLaplacianMonomX hs ht,
    laplacian_scaledAntiLaplacianMonomY hs ht, sub_self]

private lemma totalDegree_smul_scaledMonom_le {a c d s t : ℝ} {m n k : ℕ} (h : m + n ≤ k) :
    (a • scaledMonom c d s t m n).totalDegree ≤ k :=
  (totalDegree_smul_le _ _).trans ((totalDegree_scaledMonom_le c d s t m n).trans h)

theorem totalDegree_scaledAntiLaplacianMonomX_le (c d s t : ℝ) (m n : ℕ) :
    (scaledAntiLaplacianMonomX c d s t m n).totalDegree ≤ m + n + 2 := by
  induction n using Nat.strong_induction_on generalizing m with
  | _ n ih =>
    rcases n with _ | _ | k
    · rw [scaledAntiLaplacianMonomX_zero]; exact totalDegree_smul_scaledMonom_le (by omega)
    · rw [scaledAntiLaplacianMonomX_one]; exact totalDegree_smul_scaledMonom_le (by omega)
    · rw [scaledAntiLaplacianMonomX_add_two]
      exact (totalDegree_sub_le _ _).trans (max_le (totalDegree_smul_scaledMonom_le (by omega))
        ((totalDegree_smul_le _ _).trans ((ih k (by omega) (m + 2)).trans (by omega))))

theorem totalDegree_scaledAntiLaplacianMonomY_le (c d s t : ℝ) (m n : ℕ) :
    (scaledAntiLaplacianMonomY c d s t m n).totalDegree ≤ m + n + 2 := by
  induction m using Nat.strong_induction_on generalizing n with
  | _ m ih =>
    rcases m with _ | _ | k
    · rw [scaledAntiLaplacianMonomY_zero]; exact totalDegree_smul_scaledMonom_le (by omega)
    · rw [scaledAntiLaplacianMonomY_one]; exact totalDegree_smul_scaledMonom_le (by omega)
    · rw [scaledAntiLaplacianMonomY_add_two]
      exact (totalDegree_sub_le _ _).trans (max_le (totalDegree_smul_scaledMonom_le (by omega))
        ((totalDegree_smul_le _ _).trans ((ih k (by omega) (n + 2)).trans (by omega))))

theorem totalDegree_scaledAntiLaplacianMonomBalanced_le (c d s t : ℝ) (m n : ℕ) :
    (scaledAntiLaplacianMonomBalanced c d s t m n).totalDegree ≤ m + n + 2 := by
  rw [scaledAntiLaplacianMonomBalanced_def]; split_ifs
  · exact totalDegree_scaledAntiLaplacianMonomX_le c d s t m n
  · exact totalDegree_scaledAntiLaplacianMonomY_le c d s t m n

/-! ### Remark 4.1 Recurrence-Length Comparison (`test225.tex:822–825`) -/

/-- Number of recurrence terms produced by `scaledAntiLaplacianMonomX` at row degree `n`. -/
def scaledAntiLaplacianStepsX : ℕ → ℕ
  | 0 => 1
  | 1 => 1
  | n + 2 => scaledAntiLaplacianStepsX n + 1

/-- Definitional expansion of `scaledAntiLaplacianStepsX`. -/
theorem scaledAntiLaplacianStepsX_def (n : ℕ) :
    scaledAntiLaplacianStepsX n = match n with
      | 0 => 1
      | 1 => 1
      | k + 2 => scaledAntiLaplacianStepsX k + 1 := by rcases n with _ | _ | k <;> rfl

@[simp, grind =] theorem scaledAntiLaplacianStepsX_zero :
    scaledAntiLaplacianStepsX 0 = 1 := by rfl

@[simp, grind =] theorem scaledAntiLaplacianStepsX_one :
    scaledAntiLaplacianStepsX 1 = 1 := by rfl

@[simp, grind =] theorem scaledAntiLaplacianStepsX_add_two (n : ℕ) :
    scaledAntiLaplacianStepsX (n + 2) = scaledAntiLaplacianStepsX n + 1 := by rfl

/-- Closed-form term count `scaledAntiLaplacianStepsX n = n / 2 + 1`. -/
theorem scaledAntiLaplacianStepsX_eq (n : ℕ) : scaledAntiLaplacianStepsX n = n / 2 + 1 := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    rcases lt_or_ge n 2 with hn | hn
    · rcases (by omega : n = 0 ∨ n = 1) with rfl | rfl
      · rw [scaledAntiLaplacianStepsX_zero]
      · rw [scaledAntiLaplacianStepsX_one]
    · obtain ⟨k, rfl⟩ : ∃ k, n = k + 2 := ⟨n - 2, by omega⟩
      rw [scaledAntiLaplacianStepsX_add_two, ih k (by omega), Nat.add_div_right k two_pos]

/-- Exact support cardinality link between `scaledAntiLaplacianMonomX 0 0 1 1` and
`scaledAntiLaplacianStepsX`. -/
theorem card_support_scaledAntiLaplacianMonomX_zero_zero_one_one (m n : ℕ) :
    (scaledAntiLaplacianMonomX 0 0 1 1 m n).support.card = scaledAntiLaplacianStepsX n := by
  rw [scaledAntiLaplacianMonomX_zero_zero_one_one, card_support_antiLaplacianMonomX,
    scaledAntiLaplacianStepsX_eq]

/-- Number of recurrence terms produced by `scaledAntiLaplacianMonomY` at column degree `m`. -/
def scaledAntiLaplacianStepsY : ℕ → ℕ
  | 0 => 1
  | 1 => 1
  | m + 2 => scaledAntiLaplacianStepsY m + 1

/-- Definitional expansion of `scaledAntiLaplacianStepsY`. -/
theorem scaledAntiLaplacianStepsY_def (m : ℕ) :
    scaledAntiLaplacianStepsY m = match m with
      | 0 => 1
      | 1 => 1
      | k + 2 => scaledAntiLaplacianStepsY k + 1 := by rcases m with _ | _ | k <;> rfl

@[simp, grind =] theorem scaledAntiLaplacianStepsY_zero :
    scaledAntiLaplacianStepsY 0 = 1 := by rfl

@[simp, grind =] theorem scaledAntiLaplacianStepsY_one :
    scaledAntiLaplacianStepsY 1 = 1 := by rfl

@[simp, grind =] theorem scaledAntiLaplacianStepsY_add_two (m : ℕ) :
    scaledAntiLaplacianStepsY (m + 2) = scaledAntiLaplacianStepsY m + 1 := by rfl

/-- Closed-form term count `scaledAntiLaplacianStepsY m = m / 2 + 1`. -/
theorem scaledAntiLaplacianStepsY_eq (m : ℕ) : scaledAntiLaplacianStepsY m = m / 2 + 1 := by
  induction m using Nat.strong_induction_on with
  | _ m ih =>
    rcases lt_or_ge m 2 with hm | hm
    · rcases (by omega : m = 0 ∨ m = 1) with rfl | rfl
      · rw [scaledAntiLaplacianStepsY_zero]
      · rw [scaledAntiLaplacianStepsY_one]
    · obtain ⟨k, rfl⟩ : ∃ k, m = k + 2 := ⟨m - 2, by omega⟩
      rw [scaledAntiLaplacianStepsY_add_two, ih k (by omega), Nat.add_div_right k two_pos]

/-- Exact support cardinality link between `scaledAntiLaplacianMonomY 0 0 1 1` and
`scaledAntiLaplacianStepsY`. -/
theorem card_support_scaledAntiLaplacianMonomY_zero_zero_one_one (m n : ℕ) :
    (scaledAntiLaplacianMonomY 0 0 1 1 m n).support.card = scaledAntiLaplacianStepsY m := by
  rw [scaledAntiLaplacianMonomY_zero_zero_one_one, card_support_antiLaplacianMonomY,
    scaledAntiLaplacianStepsY_eq]

/-- Exact support cardinality of `scaledAntiLaplacianMonomBalanced 0 0 1 1 m n` equals the
minimum of the `x`-swept and `y`-swept recurrence step counts. -/
theorem card_support_scaledAntiLaplacianMonomBalanced_zero_zero_one_one (m n : ℕ) :
    (scaledAntiLaplacianMonomBalanced 0 0 1 1 m n).support.card =
      min (scaledAntiLaplacianStepsX n) (scaledAntiLaplacianStepsY m) := by
  rw [scaledAntiLaplacianMonomBalanced_zero_zero_one_one, card_support_antiLaplacianMonomBalanced,
    scaledAntiLaplacianStepsX_eq, scaledAntiLaplacianStepsY_eq]
  rcases le_total n m with h | h
  · rw [min_eq_right h, min_eq_left (by omega)]
  · rw [min_eq_left h, min_eq_right (by omega)]

/-- Remark 4.1 (`test225.tex:822–825`): `x`-swept recurrence is no longer when `n ≤ m`. -/
theorem scaledAntiLaplacianStepsX_le_Y {m n : ℕ} (h : n ≤ m) :
    scaledAntiLaplacianStepsX n ≤ scaledAntiLaplacianStepsY m := by
  rw [scaledAntiLaplacianStepsX_eq, scaledAntiLaplacianStepsY_eq]; omega

/-- Remark 4.1 (`test225.tex:822–825`): `y`-swept recurrence is no longer when `m ≤ n`. -/
theorem scaledAntiLaplacianStepsY_le_X {m n : ℕ} (h : m ≤ n) :
    scaledAntiLaplacianStepsY m ≤ scaledAntiLaplacianStepsX n := by
  rw [scaledAntiLaplacianStepsX_eq, scaledAntiLaplacianStepsY_eq]; omega

/-! ### Disproofs of Chained Equality in `v4` Section 4.1 (`test225.tex:780–815`) -/

/-- Counterexample refuting equality of the `(0, 0)` base cases (`test225.tex:782` vs `792`). -/
theorem evalMvPolyE_scaledAntiLaplacianMonomX_zero_zero_ne_Y {c d s t : ℝ} (hs : s ≠ 0) :
    evalMvPolyE (scaledAntiLaplacianMonomX c d s t 0 0) ≠
      evalMvPolyE (scaledAntiLaplacianMonomY c d s t 0 0) := by
  intro h; have hval := congrFun h !₂[c + s, d]
  simp only [scaledAntiLaplacianMonomX_zero, scaledAntiLaplacianMonomY_zero, evalMvPolyE_apply,
    Algebra.smul_def, ← C_eq_algebraMap, map_mul, eval_C, eval_scaledMonom, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val_fin_one] at hval
  rw [add_sub_cancel_left, div_self hs, sub_self, zero_div] at hval; norm_num at hval; exact hs hval
/-- Counterexample refuting polynomial equality of the `(0, 0)` base cases. -/
theorem scaledAntiLaplacianMonomX_zero_zero_ne_Y {c d s t : ℝ} (hs : s ≠ 0) :
    scaledAntiLaplacianMonomX c d s t 0 0 ≠ scaledAntiLaplacianMonomY c d s t 0 0 :=
  fun h ↦ evalMvPolyE_scaledAntiLaplacianMonomX_zero_zero_ne_Y hs (congrArg evalMvPolyE h)
/-- Counterexample refuting chained `=` (`\label{for:antix}` vs `\label{for:antiy}`) at `(2, 2)`:
at `!₂[c + s, d]`, X gives `-(s ^ 4 / (180 * t ^ 2)) ≠ 0` while Y gives `0`. -/
theorem evalMvPolyE_scaledAntiLaplacianMonomX_two_two_ne_Y {c d s t : ℝ} (hs : s ≠ 0)
    (ht : t ≠ 0) :
    evalMvPolyE (scaledAntiLaplacianMonomX c d s t 2 2) ≠
      evalMvPolyE (scaledAntiLaplacianMonomY c d s t 2 2) := by
  intro h; have hval := congrFun h !₂[c + s, d]
  simp only [scaledAntiLaplacianMonomX_add_two, scaledAntiLaplacianMonomX_zero,
    scaledAntiLaplacianMonomY_add_two, scaledAntiLaplacianMonomY_zero, evalMvPolyE_apply,
    Algebra.smul_def, ← C_eq_algebraMap, map_sub, map_mul, eval_C, eval_scaledMonom,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one] at hval
  rw [add_sub_cancel_left, div_self hs, sub_self, zero_div] at hval
  norm_num at hval; rcases hval with (rfl | rfl) | rfl <;> contradiction
/-- Counterexample refuting polynomial equality at `(2, 2)` (`m ≥ 2, n ≥ 2`). -/
theorem scaledAntiLaplacianMonomX_two_two_ne_Y {c d s t : ℝ} (hs : s ≠ 0) (ht : t ≠ 0) :
    scaledAntiLaplacianMonomX c d s t 2 2 ≠ scaledAntiLaplacianMonomY c d s t 2 2 :=
  fun h ↦ evalMvPolyE_scaledAntiLaplacianMonomX_two_two_ne_Y hs ht (congrArg evalMvPolyE h)

/-! ### Section 4.4 Time Complexity and Section 5.3 Table 3 (`test225.tex:975–978, 1448–1489`) -/

private lemma two_dvd_succ_mul_add_two (N : ℕ) : 2 ∣ (N + 1) * (N + 2) := by
  rcases Nat.even_or_odd N with ⟨k, rfl⟩ | ⟨k, rfl⟩
  · exact ⟨(2 * k + 1) * (k + 1), by ring⟩
  · exact ⟨(k + 1) * (2 * k + 3), by ring⟩
/-- Section 4.4 complexity bound (`test225.tex:975–978`): `p ^ 6 * m ≤ 2 * p ^ 4 * N_tot`. -/
theorem precomputation_complexity_le_totNodes (p m : ℕ) :
    p ^ 6 * m ≤ 2 * p ^ 4 * (m * bivariateMonomialCount p) := by
  rw [bivariateMonomialCount_def]
  obtain ⟨q, hq⟩ := two_dvd_succ_mul_add_two p
  rw [hq, Nat.mul_div_right q two_pos]
  simpa only [show p ^ 6 * m = p ^ 4 * m * p ^ 2 by ring,
    show 2 * p ^ 4 * (m * q) = p ^ 4 * m * (2 * q) by ring] using
      Nat.mul_le_mul_left (p ^ 4 * m) (show p ^ 2 ≤ 2 * q by rw [← hq]; nlinarith)
/-- Exact Section 5.3 Table 3 source-to-target ratio
(`test225.tex:1448–1489`). -/
theorem sourceToTargetRatio_eq (N : ℕ) :
    (3 * ((N : ℝ) + 3)) / (bivariateMonomialCount N : ℝ) =
      (6 * ((N : ℝ) + 3)) / (((N : ℝ) + 1) * ((N : ℝ) + 2)) := by
  have hcast : (bivariateMonomialCount N : ℝ) = (((N : ℝ) + 1) * ((N : ℝ) + 2)) / 2 := by
    rw [bivariateMonomialCount_def, Nat.cast_div (two_dvd_succ_mul_add_two N) (by norm_num)]
    push_cast; rfl
  rw [hcast]; have hpos : ((N : ℝ) + 1) * ((N : ℝ) + 2) ≠ 0 := by positivity
  field_simp [hpos]; ring
end Papers.arxiv_2208_10443
