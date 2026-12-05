module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gayatri Čaklović,
   "The infinity norm bounds and characteristic polynomial for high order RK matrices",
   arXiv:2203.04086 (v1), https://arxiv.org/abs/2203.04086.
   Original paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5 of
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors or
   copyright holders is implied. See README.md. -/

public import Papers.arxiv_2203_04086.CollocationNorm
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
public import Mathlib.LinearAlgebra.Vandermonde

/-!
# Characteristic Polynomial of High-Order Runge–Kutta Collocation Matrices

This module formalizes Section 3 of Gayatri Čaklović,
*The infinity norm bounds and characteristic polynomial for high order RK matrices*
(`arXiv:2203.04086v1`, https://arxiv.org/abs/2203.04086):

1. **Nodal polynomial and factorial-scaled characteristic polynomial**:
   For pairwise distinct nodes `t_1, …, t_m ∈ ℝ` with nodal polynomial
   `ω(X) = ∏_{i=1}^m (X - t_i) = X^m + a_{m-1} X^{m-1} + ⋯ + a_0`, the collocation
   Runge–Kutta matrix `A = collocationMatrix t` satisfies
   `m! · charpoly(A) = ∑_{k=0}^m k! a_k X^k` (`factorial_mul_charpoly_collocationMatrix`).
2. **Differential-equation eigenpolynomial characterization**:
   An eigenvector `x ≠ 0` of `A` with eigenvalue `λ` corresponds to a normalized primitive
   eigenpolynomial `g(X) = X^m + d_{m-1} X^{m-1} + ⋯ + d_1 X` solving `g - λ g' = ω`, whose
   coefficient recurrence forces `∑_{k=0}^m k! a_k λ^k = 0`.
3. **Vandermonde action, determinant, and nonsingularity criterion**:
   `A` maps `(t_1^k, …, t_m^k) ↦ (t_1^{k+1}, …, t_m^{k+1}) / (k + 1)` for `k = 0, …, m - 1`,
   giving `A * V = diag(t) * V * diag(1/(k+1))` and `A * V = V * C` where `C` is the scaled
   companion matrix in the monomial basis `{1, X, …, X^{m-1}}`. Hence
   `det A = (∏_{i=1}^m t_i) / m!`, so `A` is nonsingular if and only if `t_i ≠ 0` for all `i`.

## Main declarations

* `nodalPoly`, `monic_nodalPoly`, `natDegree_nodalPoly`, `eval_nodalPoly_node`:
  the nodal polynomial `ω(X) = ∏ i, (X - C (t i))`.
* `rkCharpoly`, `coeff_rkCharpoly`, `natDegree_rkCharpoly`, `leadingCoeff_rkCharpoly`:
  the factorial-scaled polynomial `p_A(X) = ∑_{k=0}^m k! a_k X^k`.
* `collocationMatrix_mulVec_eq_smul_iff`, `poly_sub_smul_derivative_eq_nodalPoly`,
  `coeff_recurrence_of_sub_smul_derivative_eq_nodalPoly`,
  `rkCharpoly_eval_eq_zero_of_monic_eigenpoly`:
  the differential-equation eigenpolynomial characterization (`g - λ g' = ω`).
* `companionCollocationMatrix`, `collocationMatrix_mulVec_monomial`,
  `collocationMatrix_mul_vandermonde`, `collocationMatrix_mul_vandermonde_eq_diagonal`,
  `det_collocationMatrix`, `isUnit_det_collocationMatrix_iff`:
  Vandermonde similarity, determinant, and nonsingularity criterion.
* `factorial_mul_charpoly_collocationMatrix`,
  `isRoot_charpoly_collocationMatrix_iff`, `aeval_rkCharpoly_eq_zero_iff`:
  the main characteristic polynomial theorem `m! · charpoly(A) = p_A` and root equivalence.

## Source correspondence

All references are to `main.tex` (`arXiv:2203.04086v1`):

* Lines 192–198 (eq. (13)): `nodalPoly`, `rkCharpoly`,
  `factorial_mul_charpoly_collocationMatrix`, `isRoot_charpoly_collocationMatrix_iff`,
  `aeval_rkCharpoly_eq_zero_iff`.
* Lines 199–239 (eqs. (14)–(16)):
  `collocationMatrix_mulVec_eq_smul_iff`, `poly_sub_smul_derivative_eq_nodalPoly`,
  `coeff_recurrence_of_sub_smul_derivative_eq_nodalPoly`,
  `rkCharpoly_eval_eq_zero_of_monic_eigenpoly`.
* Lines 240–244 (Vandermonde action and nonsingularity of `A`):
  `companionCollocationMatrix`, `collocationMatrix_mulVec_monomial`,
  `collocationMatrix_mul_vandermonde`, `collocationMatrix_mul_vandermonde_eq_diagonal`,
  `det_collocationMatrix`, `isUnit_det_collocationMatrix_iff`.
-/

public section

namespace Papers.arxiv_2203_04086

open scoped Polynomial Matrix

/-! ### Nodal Polynomial and Factorial-Scaled Characteristic Polynomial -/

/-- The monic nodal polynomial `ω(X) = ∏ i : Fin m, (X - C (t i))` associated with nodes
`t : Fin m → ℝ`. -/
noncomputable def nodalPoly {m : ℕ} (t : Fin m → ℝ) : ℝ[X] :=
  ∏ i : Fin m, (Polynomial.X - Polynomial.C (t i))

theorem nodalPoly_def {m : ℕ} (t : Fin m → ℝ) :
    nodalPoly t = ∏ i : Fin m, (Polynomial.X - Polynomial.C (t i)) := by rfl

/-- `nodalPoly t` is monic for any `t : Fin m → ℝ`. -/
theorem monic_nodalPoly {m : ℕ} (t : Fin m → ℝ) : (nodalPoly t).Monic := by
  rw [nodalPoly_def]
  exact Polynomial.monic_prod_of_monic _ _ fun i _ ↦ Polynomial.monic_X_sub_C _

/-- The degree of `nodalPoly t` is `m`. -/
theorem natDegree_nodalPoly {m : ℕ} (t : Fin m → ℝ) : (nodalPoly t).natDegree = m := by
  rw [nodalPoly_def,
    Polynomial.natDegree_prod_of_monic _ _ (fun i _ ↦ Polynomial.monic_X_sub_C _)]
  simp

/-- `nodalPoly t` vanishes at every node `t i`. -/
@[simp]
theorem eval_nodalPoly_node {m : ℕ} (t : Fin m → ℝ) (i : Fin m) :
    (nodalPoly t).eval (t i) = 0 := by
  rw [nodalPoly_def, Polynomial.eval_prod]
  exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp)

/-- Leading coefficient `(nodalPoly t).coeff m = 1`. -/
@[simp]
theorem coeff_nodalPoly_self {m : ℕ} (t : Fin m → ℝ) : (nodalPoly t).coeff m = 1 := by
  have hdeg : (nodalPoly t).natDegree = m := natDegree_nodalPoly t
  simpa [Polynomial.leadingCoeff, hdeg] using (monic_nodalPoly t).leadingCoeff

/-- Constant term `(nodalPoly t).coeff 0 = (-1)^m * ∏ i, t i`. -/
theorem coeff_nodalPoly_zero {m : ℕ} (t : Fin m → ℝ) :
    (nodalPoly t).coeff 0 = (-1 : ℝ) ^ m * ∏ i : Fin m, t i := by
  rw [Polynomial.coeff_zero_eq_eval_zero, nodalPoly_def, Polynomial.eval_prod]
  have hterm : ∀ i : Fin m, (Polynomial.X - Polynomial.C (t i)).eval 0 = (-1 : ℝ) * t i :=
    fun i ↦ by simp
  simp_rw [hterm, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]

/-- The factorial-scaled characteristic polynomial
`p_A(X) = ∑_{k=0}^m k! a_k X^k` where `a_k = (nodalPoly t).coeff k`. -/
noncomputable def rkCharpoly {m : ℕ} (t : Fin m → ℝ) : ℝ[X] :=
  ∑ k ∈ Finset.range (m + 1),
    Polynomial.C ((k.factorial : ℝ) * (nodalPoly t).coeff k) * Polynomial.X ^ k

theorem rkCharpoly_def {m : ℕ} (t : Fin m → ℝ) :
    rkCharpoly t = ∑ k ∈ Finset.range (m + 1),
      Polynomial.C ((k.factorial : ℝ) * (nodalPoly t).coeff k) * Polynomial.X ^ k := by rfl

private lemma coeff_finset_sum {ι : Type*} (s : Finset ι) (f : ι → ℝ[X]) (k : ℕ) :
    (∑ b ∈ s, f b).coeff k = ∑ b ∈ s, (f b).coeff k := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => simp [Finset.sum_insert ha]

/-- Coefficient formula for `rkCharpoly t`. -/
@[simp]
theorem coeff_rkCharpoly {m : ℕ} (t : Fin m → ℝ) (k : ℕ) :
    (rkCharpoly t).coeff k =
      if k ≤ m then (k.factorial : ℝ) * (nodalPoly t).coeff k else 0 := by
  rw [rkCharpoly_def, coeff_finset_sum]
  simp only [Polynomial.coeff_C_mul_X_pow]
  split_ifs with hk
  · rw [Finset.sum_eq_single k]
    · simp
    · intro b _ hbk
      rw [ite_eq_right_iff.mpr (fun h ↦ (hbk h.symm).elim)]
    · intro hmem
      exact (hmem (Finset.mem_range.mpr (Nat.lt_succ_of_le hk))).elim
  · refine Finset.sum_eq_zero fun b hb ↦ ?_
    have hbk : b ≠ k := by
      have hb_lt : b < m + 1 := Finset.mem_range.mp hb
      omega
    rw [ite_eq_right_iff.mpr (fun h ↦ (hbk h.symm).elim)]

/-- The degree of `rkCharpoly t` is `m`. -/
theorem natDegree_rkCharpoly {m : ℕ} (t : Fin m → ℝ) : (rkCharpoly t).natDegree = m := by
  refine le_antisymm ?_ ?_
  · refine Polynomial.natDegree_le_iff_coeff_eq_zero.mpr fun k hk ↦ ?_
    rw [coeff_rkCharpoly, ite_eq_right_iff.mpr (fun h ↦ by omega)]
  · refine Polynomial.le_natDegree_of_ne_zero ?_
    rw [coeff_rkCharpoly, ite_eq_left_iff.mpr (fun h ↦ (h le_rfl).elim),
      coeff_nodalPoly_self, mul_one]
    exact Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero m)

/-- The leading coefficient of `rkCharpoly t` is `m!`. -/
theorem leadingCoeff_rkCharpoly {m : ℕ} (t : Fin m → ℝ) :
    (rkCharpoly t).leadingCoeff = (m.factorial : ℝ) := by
  rw [Polynomial.leadingCoeff, natDegree_rkCharpoly, coeff_rkCharpoly,
    ite_eq_left_iff.mpr (fun h ↦ (h le_rfl).elim), coeff_nodalPoly_self, mul_one]

/-! ### Eigenpolynomial Differential Equation Characterization -/

/-- Equivalence between the matrix eigenvalue equation `collocationMatrix t *ᵥ x = λ • x` and the
nodal integral-differential relation `∫_0^{t_i} p(s) ds = λ p(t_i)` for the interpolating
polynomial `p = nodalPolyEquiv ht x`. -/
theorem collocationMatrix_mulVec_eq_smul_iff {m : ℕ} {t : Fin m → ℝ}
    (ht : Function.Injective t) (x : Fin m → ℝ) (lam : ℝ) :
    collocationMatrix t *ᵥ x = lam • x ↔
      ∀ i : Fin m,
        ∫ s in (0 : ℝ)..t i, (nodalPolyEquiv ht x : ℝ[X]).eval s =
          lam * (nodalPolyEquiv ht x : ℝ[X]).eval (t i) := by
  constructor
  · intro heig i
    have hi := congrFun heig i
    rw [collocationMatrix_mulVec_apply] at hi
    rw [nodalPolyEquiv_apply_coe, Lagrange.eval_interpolate_at_node x ht.injOn (Finset.mem_univ i)]
    simpa [Pi.smul_apply, smul_eq_mul] using hi
  · intro hint
    ext i
    have hi := hint i
    rw [nodalPolyEquiv_apply_coe,
      Lagrange.eval_interpolate_at_node x ht.injOn (Finset.mem_univ i)] at hi
    rw [collocationMatrix_mulVec_apply]
    simpa [Pi.smul_apply, smul_eq_mul] using hi

/-- Continuous differential identity (`g - λ g' = ω`): if `g : ℝ[X]` is monic of degree `m` and
satisfies `g(t_i) = λ g'(t_i)` at `m` pairwise distinct nodes `t_1, …, t_m`, then
`g - C λ * g' = nodalPoly t`. -/
theorem poly_sub_smul_derivative_eq_nodalPoly {m : ℕ} {t : Fin m → ℝ}
    (ht : Function.Injective t) {g : ℝ[X]} (hg_monic : g.Monic) (hg_deg : g.natDegree = m)
    {lam : ℝ} (heig : ∀ i : Fin m, g.eval (t i) = lam * g.derivative.eval (t i)) :
    g - Polynomial.C lam * g.derivative = nodalPoly t := by
  let diff : ℝ[X] := g - Polynomial.C lam * g.derivative - nodalPoly t
  have hdiff_zero : ∀ i : Fin m, diff.eval (t i) = 0 := fun i ↦ by
    simp [diff, heig i, eval_nodalPoly_node]
  have hdiff_coeff_m : ∀ k : ℕ, m ≤ k → diff.coeff k = 0 := fun k hk ↦ by
    have hderiv_k : (Polynomial.C lam * g.derivative).coeff k = 0 := by
      cases m with
      | zero =>
          have hg_const : g = 1 := Polynomial.eq_one_of_monic_natDegree_zero hg_monic hg_deg
          simp [hg_const]
      | succ n =>
          have hderiv_deg : (Polynomial.C lam * g.derivative).natDegree < n + 1 := by
            refine (Polynomial.natDegree_C_mul_le lam g.derivative).trans_lt ?_
            have hd_lt : g.derivative.natDegree < g.natDegree :=
              Polynomial.natDegree_derivative_lt (hg_deg ▸ Nat.succ_ne_zero n)
            rw [hg_deg] at hd_lt
            exact hd_lt
          exact Polynomial.coeff_eq_zero_of_natDegree_lt (hderiv_deg.trans_le hk)
    rcases eq_or_lt_of_le hk with rfl | hk_gt
    · have hg_m : g.coeff m = 1 := by
        rw [← hg_deg, Polynomial.coeff_natDegree, hg_monic.leadingCoeff]
      simp [diff, hg_m, hderiv_k, coeff_nodalPoly_self]
    · have hg_k : g.coeff k = 0 :=
        Polynomial.coeff_eq_zero_of_natDegree_lt (hg_deg.le.trans_lt hk_gt)
      have hw_k : (nodalPoly t).coeff k = 0 :=
        Polynomial.coeff_eq_zero_of_natDegree_lt ((natDegree_nodalPoly t).le.trans_lt hk_gt)
      simp [diff, hg_k, hderiv_k, hw_k]
  have hdiff_eq_zero : diff = 0 := by
    by_contra hne
    have hlt : diff.natDegree < m := by
      by_contra hge
      push Not at hge
      exact Polynomial.leadingCoeff_ne_zero.mpr hne (hdiff_coeff_m diff.natDegree hge)
    exact hne (Polynomial.eq_zero_of_natDegree_lt_card_of_eval_eq_zero' diff (Finset.univ.image t)
      (fun z hz ↦ by obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp hz; exact hdiff_zero i)
      (by rwa [Finset.card_image_of_injective _ ht, Finset.card_univ, Fintype.card_fin]))
  exact sub_eq_zero.mp hdiff_eq_zero

/-- Coefficient recurrence implied by `g - C lam * g' = nodalPoly t` and `g.eval 0 = 0`:
for all `k < m`, `g.coeff k - (k + 1) * lam * g.coeff (k + 1) = (nodalPoly t).coeff k`. -/
theorem coeff_recurrence_of_sub_smul_derivative_eq_nodalPoly {m : ℕ} {t : Fin m → ℝ}
    {g : ℝ[X]} {lam : ℝ}
    (heq : g - Polynomial.C lam * g.derivative = nodalPoly t) (k : ℕ) :
    g.coeff k - ((k + 1 : ℕ) : ℝ) * lam * g.coeff (k + 1) = (nodalPoly t).coeff k := by
  have hk := congrArg (fun p : ℝ[X] ↦ p.coeff k) heq
  simp only [Polynomial.coeff_sub, Polynomial.coeff_C_mul, Polynomial.coeff_derivative] at hk
  push_cast at hk ⊢
  calc
    g.coeff k - ((k : ℝ) + 1) * lam * g.coeff (k + 1)
        = g.coeff k - lam * (g.coeff (k + 1) * ((k : ℝ) + 1)) := by ring
    _ = (nodalPoly t).coeff k := hk

/-- Telescoping proof that any monic degree-`m` eigenpolynomial `g` with `g(0) = 0` and
`g(t_i) = λ g'(t_i)` forces `(rkCharpoly t).eval λ = 0`. -/
theorem rkCharpoly_eval_eq_zero_of_monic_eigenpoly {m : ℕ} {t : Fin m → ℝ}
    (ht : Function.Injective t) {g : ℝ[X]} (hg_monic : g.Monic) (hg_deg : g.natDegree = m)
    (hg0 : g.eval 0 = 0) {lam : ℝ}
    (heig : ∀ i : Fin m, g.eval (t i) = lam * g.derivative.eval (t i)) :
    (rkCharpoly t).eval lam = 0 := by
  have heq := poly_sub_smul_derivative_eq_nodalPoly ht hg_monic hg_deg heig
  rw [rkCharpoly_def, Polynomial.eval_finsetSum]
  have hterm : ∀ k ∈ Finset.range (m + 1),
      (Polynomial.C ((k.factorial : ℝ) * (nodalPoly t).coeff k) * Polynomial.X ^ k).eval lam =
        (k.factorial : ℝ) * g.coeff k * lam ^ k -
          ((k + 1).factorial : ℝ) * g.coeff (k + 1) * lam ^ (k + 1) := fun k _ ↦ by
    simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X]
    rw [← coeff_recurrence_of_sub_smul_derivative_eq_nodalPoly heq k, Nat.factorial_succ]
    push_cast
    ring
  rw [Finset.sum_congr rfl hterm, Finset.sum_range_sub'
    (fun k ↦ (k.factorial : ℝ) * g.coeff k * lam ^ k) (m + 1)]
  have hg_coeff0 : g.coeff 0 = 0 := by
    rw [Polynomial.coeff_zero_eq_eval_zero]; exact hg0
  have hg_coeff_succ : g.coeff (m + 1) = 0 :=
    Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
  simp [hg_coeff0, hg_coeff_succ]

/-! ### Vandermonde Similarity, Determinant, and Characteristic Polynomial -/

/-- The `m × m` matrix representing the collocation integration operator
`p ↦ (∫_0^s p(u) du) - (coeff_{m-1}(p) / m) · nodalPoly t` in the monomial basis
`{1, X, …, X^{m-1}}` of `Polynomial.degreeLT ℝ m`. -/
noncomputable def companionCollocationMatrix {m : ℕ} (t : Fin m → ℝ) :
    Matrix (Fin m) (Fin m) ℝ :=
  Matrix.of fun r c : Fin m ↦
    (if r.1 = c.1 + 1 then (1 / ((c.1 + 1 : ℕ) : ℝ)) else 0) -
      (if c.1 + 1 = m then (nodalPoly t).coeff r.1 / (m : ℝ) else 0)

theorem companionCollocationMatrix_def {m : ℕ} (t : Fin m → ℝ) :
    companionCollocationMatrix t =
      Matrix.of fun r c : Fin m ↦
        (if r.1 = c.1 + 1 then (1 / ((c.1 + 1 : ℕ) : ℝ)) else 0) -
          (if c.1 + 1 = m then (nodalPoly t).coeff r.1 / (m : ℝ) else 0) := by rfl

@[simp]
theorem companionCollocationMatrix_apply {m : ℕ} (t : Fin m → ℝ) (r c : Fin m) :
    companionCollocationMatrix t r c =
      (if r.1 = c.1 + 1 then (1 / ((c.1 + 1 : ℕ) : ℝ)) else 0) -
        (if c.1 + 1 = m then (nodalPoly t).coeff r.1 / (m : ℝ) else 0) := by rfl

/-- Action of `collocationMatrix t` on the monomial vector `(t_1^k, …, t_m^k)` for `k < m`:
`(A *ᵥ (t^k))_i = t_i^{k+1} / (k + 1)`. -/
theorem collocationMatrix_mulVec_monomial {m : ℕ} {t : Fin m → ℝ}
    (ht : Function.Injective t) {k : ℕ} (hk : k < m) (i : Fin m) :
    (collocationMatrix t *ᵥ fun j : Fin m ↦ t j ^ k) i =
      t i ^ (k + 1) / ((k + 1 : ℕ) : ℝ) := by
  have hp_mem : (Polynomial.X : ℝ[X]) ^ k ∈ Polynomial.degreeLT ℝ m := by
    rw [Polynomial.mem_degreeLT, Polynomial.degree_X_pow]
    exact WithBot.coe_lt_coe.mpr hk
  have hmul := collocationMatrix_mulVec_eval_poly ht hp_mem i
  simp only [Polynomial.eval_pow, Polynomial.eval_X] at hmul
  rw [hmul, integral_pow]
  simp

/-- Vandermonde similarity: `collocationMatrix t * V = V * companionCollocationMatrix t`, where
`V = Matrix.vandermonde t`. -/
theorem collocationMatrix_mul_vandermonde {m : ℕ} {t : Fin m → ℝ}
    (ht : Function.Injective t) :
    collocationMatrix t * Matrix.vandermonde t =
      Matrix.vandermonde t * companionCollocationMatrix t := by
  ext i c
  rw [Matrix.mul_apply, Matrix.mul_apply]
  have hlhs : ∑ j : Fin m, collocationMatrix t i j * Matrix.vandermonde t j c =
      t i ^ (c.1 + 1) / ((c.1 + 1 : ℕ) : ℝ) := by
    simpa [Matrix.mulVec, dotProduct, Matrix.vandermonde_apply] using
      collocationMatrix_mulVec_monomial ht c.2 i
  rw [hlhs]
  simp only [Matrix.vandermonde_apply, companionCollocationMatrix_apply, mul_sub,
    Finset.sum_sub_distrib]
  have hfirst : ∑ r : Fin m, t i ^ r.1 *
      (if r.1 = c.1 + 1 then (1 / ((c.1 + 1 : ℕ) : ℝ)) else 0) =
      if c.1 + 1 < m then t i ^ (c.1 + 1) / ((c.1 + 1 : ℕ) : ℝ) else 0 := by
    split_ifs with hlt
    · rw [Finset.sum_eq_single ⟨c.1 + 1, hlt⟩]
      · simp [div_eq_mul_inv]
      · intro r _ hr
        have hne : r.1 ≠ c.1 + 1 := fun h ↦ hr (Fin.ext h)
        simp [hne]
      · intro hm; exact (hm (Finset.mem_univ _)).elim
    · refine Finset.sum_eq_zero fun r _ ↦ ?_
      have hne : r.1 ≠ c.1 + 1 := by omega
      simp [hne]
  have hsecond : ∑ r : Fin m, t i ^ r.1 *
      (if c.1 + 1 = m then (nodalPoly t).coeff r.1 / (m : ℝ) else 0) =
      if c.1 + 1 = m then -(t i ^ m / (m : ℝ)) else 0 := by
    by_cases heq : c.1 + 1 = m
    · rw [ite_eq_left_iff.mpr (fun h ↦ (h heq).elim)]
      have heval : (nodalPoly t).eval (t i) = 0 := eval_nodalPoly_node t i
      rw [Polynomial.eval_eq_sum_range' (n := m + 1) (by rw [natDegree_nodalPoly]; omega),
        Finset.sum_range_succ, coeff_nodalPoly_self, one_mul] at heval
      have hsum_fin : ∑ r : Fin m, (nodalPoly t).coeff r.1 * t i ^ r.1 = -(t i ^ m) := by
        rw [← Fin.sum_univ_eq_sum_range] at heval
        linarith
      calc
        ∑ r : Fin m, t i ^ r.1 * (if c.1 + 1 = m then (nodalPoly t).coeff r.1 / (m : ℝ) else 0)
            = ∑ r : Fin m, t i ^ r.1 * ((nodalPoly t).coeff r.1 / (m : ℝ)) := by
                refine Finset.sum_congr rfl fun r _ ↦ ?_
                rw [ite_eq_left_iff.mpr (fun h ↦ (h heq).elim)]
        _ = (∑ r : Fin m, (nodalPoly t).coeff r.1 * t i ^ r.1) / (m : ℝ) := by
              rw [Finset.sum_div]
              refine Finset.sum_congr rfl fun r _ ↦ by ring
        _ = -(t i ^ m) / (m : ℝ) := by rw [hsum_fin]
        _ = -(t i ^ m / (m : ℝ)) := by ring
    · rw [ite_eq_right_iff.mpr (fun h ↦ (heq h).elim)]
      refine Finset.sum_eq_zero fun r _ ↦ ?_
      rw [ite_eq_right_iff.mpr (fun h ↦ (heq h).elim), mul_zero]
  rw [hfirst, hsecond]
  have hc_lt := c.2
  by_cases h1 : c.1 + 1 < m
  · have h2 : c.1 + 1 ≠ m := by omega
    rw [ite_eq_left_iff.mpr (fun h ↦ (h h1).elim), ite_eq_right_iff.mpr (fun h ↦ (h2 h).elim),
      sub_zero]
  · have h2 : c.1 + 1 = m := by omega
    rw [ite_eq_right_iff.mpr (fun h ↦ (h1 h).elim), ite_eq_left_iff.mpr (fun h ↦ (h h2).elim),
      zero_sub, neg_neg, h2]

/-- Corrected Vandermonde diagonal factorization (Section 3, line 243):
`collocationMatrix t * V = diag(t) * V * diag(1 / (k + 1))`. -/
theorem collocationMatrix_mul_vandermonde_eq_diagonal {m : ℕ} {t : Fin m → ℝ}
    (ht : Function.Injective t) :
    collocationMatrix t * Matrix.vandermonde t =
      Matrix.diagonal t * Matrix.vandermonde t *
        Matrix.diagonal fun k : Fin m ↦ 1 / ((k.1 + 1 : ℕ) : ℝ) := by
  ext i c
  rw [Matrix.mul_apply, Matrix.mul_diagonal, Matrix.diagonal_mul, Matrix.vandermonde_apply]
  have hlhs : ∑ j : Fin m, collocationMatrix t i j * Matrix.vandermonde t j c =
      t i ^ (c.1 + 1) / ((c.1 + 1 : ℕ) : ℝ) := by
    simpa [Matrix.mulVec, dotProduct, Matrix.vandermonde_apply] using
      collocationMatrix_mulVec_monomial ht c.2 i
  rw [hlhs, pow_succ']
  ring

private lemma det_vandermonde_ne_zero_of_injective {m : ℕ} {t : Fin m → ℝ}
    (ht : Function.Injective t) : (Matrix.vandermonde t).det ≠ 0 := by
  rw [Matrix.det_vandermonde]
  refine Finset.prod_ne_zero_iff.mpr fun i _ ↦ Finset.prod_ne_zero_iff.mpr fun j hj ↦ ?_
  have hij : i ≠ j := (Finset.mem_Ioi.mp hj).ne
  exact sub_ne_zero.mpr fun h ↦ hij (ht h).symm

/-- Similarity of `charpoly`:
`(collocationMatrix t).charpoly = (companionCollocationMatrix t).charpoly`
for any pairwise distinct nodes `t : Fin m → ℝ`. -/
theorem charpoly_collocationMatrix_eq_companion {m : ℕ} {t : Fin m → ℝ}
    (ht : Function.Injective t) :
    (collocationMatrix t).charpoly = (companionCollocationMatrix t).charpoly :=
  Matrix.charpoly_eq_of_mul_eq_mul (det_vandermonde_ne_zero_of_injective ht)
    (collocationMatrix_mul_vandermonde ht)

private lemma det_submatrix_succAbove_last_companion {n : ℕ} (t : Fin (n + 1) → ℝ)
    (i : Fin (n + 1)) :
    ((companionCollocationMatrix t).charmatrix.submatrix
      i.succAbove (Fin.last n).succAbove).det =
      Polynomial.X ^ i.1 *
        Polynomial.C ((-1 : ℝ) ^ (n - i.1) * ((i.1.factorial : ℝ) / (n.factorial : ℝ))) := by
  let N : Matrix (Fin n) (Fin n) ℝ[X] :=
    (companionCollocationMatrix t).charmatrix.submatrix i.succAbove (Fin.last n).succAbove
  have hN_entry : ∀ r j : Fin n, N r j =
      (if (i.succAbove r).1 = j.1 then Polynomial.X else 0) -
        if (i.succAbove r).1 = j.1 + 1 then
          Polynomial.C (1 / ((j.1 + 1 : ℕ) : ℝ))
        else 0 := fun r j ↦ by
    have hj_ne : j.1 + 1 ≠ n + 1 := by omega
    simp only [N, Matrix.submatrix_apply, Matrix.charmatrix_apply, Matrix.diagonal_apply,
      companionCollocationMatrix_apply, Fin.succAbove_last, Fin.val_castSucc,
      ite_eq_right_iff.mpr (fun h ↦ (hj_ne h).elim), sub_zero]
    by_cases h1 : (i.succAbove r).1 = j.1
    · have h1_fin : i.succAbove r = j.castSucc := Fin.ext h1
      rw [ite_eq_left_iff.mpr (fun h ↦ (h h1_fin).elim),
        ite_eq_left_iff.mpr (fun h ↦ (h h1).elim),
        ite_eq_right_iff.mpr (fun h ↦ by omega),
        ite_eq_right_iff.mpr (fun h ↦ by omega), map_zero, sub_zero]
    · have h1_fin : i.succAbove r ≠ j.castSucc := fun h ↦ h1 (congrArg Fin.val h)
      rw [ite_eq_right_iff.mpr (fun h ↦ (h1_fin h).elim),
        ite_eq_right_iff.mpr (fun h ↦ (h1 h).elim)]
      by_cases h2 : (i.succAbove r).1 = j.1 + 1
      · rw [ite_eq_left_iff.mpr (fun h ↦ (h h2).elim),
          ite_eq_left_iff.mpr (fun h ↦ (h h2).elim)]
      · rw [ite_eq_right_iff.mpr (fun h ↦ (h2 h).elim),
          ite_eq_right_iff.mpr (fun h ↦ (h2 h).elim), map_zero]
  change N.det = _
  rw [Matrix.twoBlockTriangular_det N (fun r : Fin n ↦ r.1 < i.1) (fun r hr j hj ↦ by
    rw [hN_entry]
    have hval : (i.succAbove r).1 = r.1 + 1 :=
      congrArg Fin.val (Fin.succAbove_of_le_castSucc i r (by
        rw [Fin.le_def, Fin.val_castSucc]; exact Nat.not_lt.mp hr))
    rw [hval]
    have hne1 : r.1 + 1 ≠ j.1 := by omega
    have hne2 : r.1 + 1 ≠ j.1 + 1 := by omega
    rw [ite_eq_right_iff.mpr (fun h ↦ (hne1 h).elim),
      ite_eq_right_iff.mpr (fun h ↦ (hne2 h).elim), sub_zero])]
  have hB1_tri : (Matrix.toSquareBlockProp N (fun r : Fin n ↦ r.1 < i.1)).IsLowerTriangular := by
    intro a b hab
    change a.1.1 < b.1.1 at hab
    change N a.1 b.1 = 0
    rw [hN_entry]
    have hval : (i.succAbove a.1).1 = a.1.1 :=
      congrArg Fin.val (Fin.succAbove_of_castSucc_lt i a.1 (by
        rw [Fin.lt_def, Fin.val_castSucc]; exact a.2))
    rw [hval]
    have hne1 : a.1.1 ≠ b.1.1 := by omega
    have hne2 : a.1.1 ≠ b.1.1 + 1 := by omega
    rw [ite_eq_right_iff.mpr (fun h ↦ (hne1 h).elim),
      ite_eq_right_iff.mpr (fun h ↦ (hne2 h).elim), sub_zero]
  have hB2_tri : (Matrix.toSquareBlockProp N (fun r : Fin n ↦ ¬r.1 < i.1)).IsUpperTriangular := by
    intro a b hba
    change b.1.1 < a.1.1 at hba
    change N a.1 b.1 = 0
    rw [hN_entry]
    have hval : (i.succAbove a.1).1 = a.1.1 + 1 :=
      congrArg Fin.val (Fin.succAbove_of_le_castSucc i a.1 (by
        rw [Fin.le_def, Fin.val_castSucc]; exact Nat.not_lt.mp a.2))
    rw [hval]
    have hne1 : a.1.1 + 1 ≠ b.1.1 := by omega
    have hne2 : a.1.1 + 1 ≠ b.1.1 + 1 := by omega
    rw [ite_eq_right_iff.mpr (fun h ↦ (hne1 h).elim),
      ite_eq_right_iff.mpr (fun h ↦ (hne2 h).elim), sub_zero]
  rw [Matrix.det_of_isLowerTriangular _ hB1_tri, Matrix.det_of_isUpperTriangular hB2_tri]
  have hB1_diag : ∀ a : {r : Fin n // r.1 < i.1},
      Matrix.toSquareBlockProp N (fun r : Fin n ↦ r.1 < i.1) a a = Polynomial.X := fun a ↦ by
    change N a.1 a.1 = Polynomial.X
    rw [hN_entry]
    have hval : (i.succAbove a.1).1 = a.1.1 :=
      congrArg Fin.val (Fin.succAbove_of_castSucc_lt i a.1 (by
        rw [Fin.lt_def, Fin.val_castSucc]; exact a.2))
    rw [hval]
    have hne_diag : a.1.1 ≠ a.1.1 + 1 := by omega
    rw [ite_eq_left_iff.mpr (fun h ↦ (h rfl).elim),
      ite_eq_right_iff.mpr (fun h ↦ (hne_diag h).elim), sub_zero]
  have hB2_diag : ∀ a : {r : Fin n // ¬r.1 < i.1},
      Matrix.toSquareBlockProp N (fun r : Fin n ↦ ¬r.1 < i.1) a a =
        Polynomial.C (-1 / ((a.1.1 + 1 : ℕ) : ℝ)) := fun a ↦ by
    change N a.1 a.1 = Polynomial.C (-1 / ((a.1.1 + 1 : ℕ) : ℝ))
    rw [hN_entry]
    have hval : (i.succAbove a.1).1 = a.1.1 + 1 :=
      congrArg Fin.val (Fin.succAbove_of_le_castSucc i a.1 (by
        rw [Fin.le_def, Fin.val_castSucc]; exact Nat.not_lt.mp a.2))
    rw [hval]
    have hne_diag : a.1.1 + 1 ≠ a.1.1 := by omega
    rw [ite_eq_right_iff.mpr (fun h ↦ (hne_diag h).elim),
      ite_eq_left_iff.mpr (fun h ↦ (h rfl).elim), zero_sub, ← map_neg]
    congr 1
    ring
  have hB1_prod : (∏ a : {r : Fin n // r.1 < i.1},
      Matrix.toSquareBlockProp N (fun r : Fin n ↦ r.1 < i.1) a a) =
      ∏ r ∈ Finset.univ.filter (fun r : Fin n ↦ r.1 < i.1), Polynomial.X := by
    simp_rw [hB1_diag]
    exact (Finset.prod_subtype (Finset.univ.filter (fun r : Fin n ↦ r.1 < i.1))
      (fun r ↦ Finset.mem_filter.trans (and_iff_right (Finset.mem_univ r)))
      (fun _ ↦ Polynomial.X)).symm
  have hB2_prod : (∏ a : {r : Fin n // ¬r.1 < i.1},
      Matrix.toSquareBlockProp N (fun r : Fin n ↦ ¬r.1 < i.1) a a) =
      ∏ r ∈ Finset.univ.filter (fun r : Fin n ↦ ¬r.1 < i.1),
        Polynomial.C (-1 / ((r.1 + 1 : ℕ) : ℝ)) := by
    simp_rw [hB2_diag]
    exact (Finset.prod_subtype (Finset.univ.filter (fun r : Fin n ↦ ¬r.1 < i.1))
      (fun r ↦ Finset.mem_filter.trans (and_iff_right (Finset.mem_univ r)))
      (fun r ↦ Polynomial.C (-1 / ((r.1 + 1 : ℕ) : ℝ)))).symm
  rw [hB1_prod, hB2_prod, Finset.prod_const]
  have hcard_lt : (Finset.univ.filter fun r : Fin n ↦ r.1 < i.1).card = i.1 := by
    have himg : (Finset.univ.filter fun r : Fin n ↦ r.1 < i.1) =
        (Finset.range i.1).attach.map
          ⟨fun x ↦ ⟨x.1, by have := Finset.mem_range.mp x.2; omega⟩,
            fun a b h ↦ Subtype.ext (Fin.mk.inj h)⟩ := by
      ext r
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map,
        Finset.mem_attach, Subtype.exists, Finset.mem_range]
      exact ⟨fun h ↦ ⟨r.1, h, Fin.ext rfl⟩, fun ⟨a, ha, h⟩ ↦ by subst h; exact ha⟩
    rw [himg, Finset.card_map, Finset.card_attach, Finset.card_range]
  rw [hcard_lt]
  congr 1
  have hprod_ge : ∏ r ∈ Finset.univ.filter (fun r : Fin n ↦ ¬r.1 < i.1),
      Polynomial.C (-1 / ((r.1 + 1 : ℕ) : ℝ)) =
      Polynomial.C (∏ r ∈ Finset.univ.filter (fun r : Fin n ↦ ¬r.1 < i.1),
        (-1 / ((r.1 + 1 : ℕ) : ℝ))) := by
    rw [map_prod]
  rw [hprod_ge]
  congr 1
  have hcard_ge : (Finset.univ.filter fun r : Fin n ↦ ¬r.1 < i.1).card = n - i.1 := by
    have hsum := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin n)))
      (p := fun r : Fin n ↦ r.1 < i.1)
    rw [hcard_lt, Finset.card_univ, Fintype.card_fin] at hsum
    omega
  have hfactor : ∀ r ∈ Finset.univ.filter (fun r : Fin n ↦ ¬r.1 < i.1),
      -1 / ((r.1 + 1 : ℕ) : ℝ) = (-1 : ℝ) * (1 / ((r.1 + 1 : ℕ) : ℝ)) := fun _ _ ↦ by ring
  rw [Finset.prod_congr rfl hfactor, Finset.prod_mul_distrib, Finset.prod_const, hcard_ge]
  congr 1
  have hrange_eq : (Finset.univ.filter fun r : Fin n ↦ ¬r.1 < i.1).image (fun r : Fin n ↦ r.1 + 1) =
      Finset.Ico (i.1 + 1) (n + 1) := by
    ext k
    simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and, not_lt,
      Finset.mem_Ico]
    constructor
    · rintro ⟨r, hr, rfl⟩; exact ⟨by omega, by omega⟩
    · rintro ⟨hk1, hk2⟩; exact ⟨⟨k - 1, by omega⟩, by dsimp; omega, by dsimp; omega⟩
  have hprod_ico : (∏ r ∈ Finset.univ.filter (fun r : Fin n ↦ ¬r.1 < i.1),
      (1 / ((r.1 + 1 : ℕ) : ℝ))) =
      ∏ k ∈ Finset.Ico (i.1 + 1) (n + 1), (1 / (k : ℝ)) := by
    rw [← hrange_eq, Finset.prod_image]
    intro a _ b _ hab
    exact Fin.ext (Nat.succ.inj hab)
  rw [hprod_ico]
  have hprod_ico_one : ∀ m : ℕ, ∏ k ∈ Finset.Ico 1 (m + 1), (k : ℝ) = (m.factorial : ℝ) := by
    intro m
    induction m with
    | zero => simp
    | succ k ih =>
        rw [Finset.prod_Ico_succ_top (by omega : 1 ≤ k + 1), ih, Nat.factorial_succ]
        push_cast
        ring
  have hfac_ico : (∏ k ∈ Finset.Ico (i.1 + 1) (n + 1), (k : ℝ)) * (i.1.factorial : ℝ) =
      (n.factorial : ℝ) := by
    have hsplit := Finset.prod_Ico_consecutive (f := fun k : ℕ ↦ (k : ℝ))
      (m := 1) (n := i.1 + 1) (k := n + 1) (by omega) (by omega)
    rw [hprod_ico_one i.1, hprod_ico_one n, mul_comm] at hsplit
    exact hsplit
  have hprod_inv : ∏ k ∈ Finset.Ico (i.1 + 1) (n + 1), (1 / (k : ℝ)) =
      (∏ k ∈ Finset.Ico (i.1 + 1) (n + 1), (k : ℝ))⁻¹ := by
    simp only [one_div, Finset.prod_inv_distrib]
  have hfac_ne : (n.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
  have hico_ne : (∏ k ∈ Finset.Ico (i.1 + 1) (n + 1), (k : ℝ)) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun k hk ↦ by
      have hk_mem := Finset.mem_Ico.mp hk
      exact Nat.cast_ne_zero.mpr (by omega)
  rw [hprod_inv, div_eq_mul_inv, inv_eq_iff_eq_inv]
  field_simp [hfac_ne, hico_ne]
  linarith

/-- Factorial-scaled characteristic polynomial of `companionCollocationMatrix t` for every `m : ℕ`
and `t : Fin m → ℝ`. -/
theorem factorial_mul_charpoly_companionCollocationMatrix {m : ℕ} (t : Fin m → ℝ) :
    Polynomial.C (m.factorial : ℝ) * (companionCollocationMatrix t).charpoly = rkCharpoly t := by
  cases m with
  | zero =>
      rw [Matrix.charpoly_isEmpty, rkCharpoly_def]
      simp [nodalPoly_def]
  | succ n =>
      rw [Matrix.charpoly, Matrix.det_succ_column _ (Fin.last n),
        Finset.mul_sum Finset.univ _ (Polynomial.C (((n + 1).factorial : ℝ)))]
      rw [rkCharpoly_def, ← Fin.sum_univ_eq_sum_range, Fin.sum_univ_castSucc,
        Fin.sum_univ_castSucc, Fin.sum_univ_castSucc, add_assoc]
      have hterm : ∀ i : Fin (n + 1),
          Polynomial.C (((n + 1).factorial : ℝ)) *
            ((-1 : ℝ[X]) ^ (i.1 + (Fin.last n).1) *
              (companionCollocationMatrix t).charmatrix i (Fin.last n) *
              ((companionCollocationMatrix t).charmatrix.submatrix
                i.succAbove (Fin.last n).succAbove).det) =
          Polynomial.C (((n + 1).factorial : ℝ)) *
            ((if i = Fin.last n then Polynomial.X else 0) +
              Polynomial.C ((nodalPoly t).coeff i.1 / ((n + 1 : ℕ) : ℝ))) *
            (Polynomial.X ^ i.1 *
              Polynomial.C ((i.1.factorial : ℝ) / (n.factorial : ℝ))) := fun i ↦ by
        have hminor := det_submatrix_succAbove_last_companion t i
        have hentry : (companionCollocationMatrix t).charmatrix i (Fin.last n) =
            (if i = Fin.last n then Polynomial.X else 0) +
              Polynomial.C ((nodalPoly t).coeff i.1 / ((n + 1 : ℕ) : ℝ)) := by
          have hi_ne : i.1 ≠ n + 1 := by omega
          simp [Matrix.charmatrix_apply, Matrix.diagonal_apply, companionCollocationMatrix_apply,
            hi_ne]
        have hsign : ((-1 : ℝ[X]) ^ (i.1 + (Fin.last n).1)) *
            Polynomial.C ((-1 : ℝ) ^ (n - i.1) * ((i.1.factorial : ℝ) / (n.factorial : ℝ))) =
            Polynomial.C ((i.1.factorial : ℝ) / (n.factorial : ℝ)) := by
          have hpow : (-1 : ℝ[X]) ^ (i.1 + (Fin.last n).1) =
              Polynomial.C ((-1 : ℝ) ^ (i.1 + n)) := by
            simp
          rw [hpow, ← map_mul, ← mul_assoc, ← pow_add]
          have heven : Even (i.1 + n + (n - i.1)) := ⟨n, by have := i.2; omega⟩
          rw [heven.neg_one_pow, one_mul]
        rw [hentry, hminor]
        calc
          Polynomial.C (((n + 1).factorial : ℝ)) *
              ((-1 : ℝ[X]) ^ (i.1 + (Fin.last n).1) *
                ((if i = Fin.last n then Polynomial.X else 0) +
                  Polynomial.C ((nodalPoly t).coeff i.1 / ((n + 1 : ℕ) : ℝ))) *
                (Polynomial.X ^ i.1 * Polynomial.C ((-1 : ℝ) ^ (n - i.1) *
                  ((i.1.factorial : ℝ) / (n.factorial : ℝ)))))
              = Polynomial.C (((n + 1).factorial : ℝ)) *
                  ((if i = Fin.last n then Polynomial.X else 0) +
                    Polynomial.C ((nodalPoly t).coeff i.1 / ((n + 1 : ℕ) : ℝ))) *
                  (Polynomial.X ^ i.1 *
                    ((-1 : ℝ[X]) ^ (i.1 + (Fin.last n).1) *
                      Polynomial.C ((-1 : ℝ) ^ (n - i.1) *
                        ((i.1.factorial : ℝ) / (n.factorial : ℝ))))) := by ring
          _ = Polynomial.C (((n + 1).factorial : ℝ)) *
                ((if i = Fin.last n then Polynomial.X else 0) +
                  Polynomial.C ((nodalPoly t).coeff i.1 / ((n + 1 : ℕ) : ℝ))) *
                (Polynomial.X ^ i.1 *
                  Polynomial.C ((i.1.factorial : ℝ) / (n.factorial : ℝ))) := by rw [hsign]
      have hfac_n_ne : (n.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
      have hn1_ne : ((n + 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero n)
      congr 1
      · refine Fintype.sum_congr (α := Fin n) (M := ℝ[X]) _ _ fun j ↦ ?_
        rw [hterm j.castSucc]
        have hne : j.castSucc ≠ Fin.last n := Fin.castSucc_ne_last j
        simp only [hne, ↓reduceIte, zero_add, Fin.val_castSucc]
        rw [mul_comm (Polynomial.X ^ j.1), ← mul_assoc, ← map_mul, ← map_mul]
        congr 2
        rw [Nat.factorial_succ]
        push_cast
        field_simp [hfac_n_ne, hn1_ne]
      · rw [hterm (Fin.last n)]
        simp only [↓reduceIte, Fin.val_last, Fin.val_castSucc, coeff_nodalPoly_self,
          div_self hfac_n_ne, map_one, mul_one]
        rw [mul_add, add_mul, add_comm]
        congr 1
        · rw [← map_mul]
          congr 2
          rw [Nat.factorial_succ]
          push_cast
          field_simp [hn1_ne]
        · rw [mul_assoc, ← pow_succ']

/-- **Main characteristic polynomial theorem for high-order Runge–Kutta collocation matrices**:
for any `m : ℕ` and pairwise distinct nodes `t : Fin m → ℝ`,
`m! · charpoly(collocationMatrix t) = ∑_{k=0}^m k! a_k X^k` where `a_k` are the coefficients of
the nodal polynomial `ω(X) = ∏_{i=1}^m (X - t_i)`. -/
theorem factorial_mul_charpoly_collocationMatrix {m : ℕ} {t : Fin m → ℝ}
    (ht : Function.Injective t) :
    Polynomial.C (m.factorial : ℝ) * (collocationMatrix t).charpoly = rkCharpoly t := by
  rw [charpoly_collocationMatrix_eq_companion ht]
  exact factorial_mul_charpoly_companionCollocationMatrix t

/-- **Determinant formula for high-order Runge–Kutta collocation matrices**:
for any `m : ℕ` and pairwise distinct nodes `t : Fin m → ℝ`,
`det(collocationMatrix t) = (∏_{i=1}^m t_i) / m!`. -/
theorem det_collocationMatrix {m : ℕ} {t : Fin m → ℝ} (ht : Function.Injective t) :
    (collocationMatrix t).det = (∏ i : Fin m, t i) / (m.factorial : ℝ) := by
  have hdet := congrArg Matrix.det (collocationMatrix_mul_vandermonde_eq_diagonal ht)
  rw [Matrix.det_mul, Matrix.det_mul, Matrix.det_mul, Matrix.det_diagonal,
    Matrix.det_diagonal] at hdet
  have hfac : ∀ k : ℕ, (∏ j : Fin k, ((j.1 + 1 : ℕ) : ℝ)) = (k.factorial : ℝ) := by
    intro k
    rw [Fin.prod_univ_eq_prod_range (fun j : ℕ ↦ ((j + 1 : ℕ) : ℝ))]
    induction k with
    | zero => simp
    | succ n ih =>
        rw [Finset.prod_range_succ, ih, Nat.factorial_succ]
        push_cast
        ring
  have hprod_inv : (∏ k : Fin m, (1 / ((k.1 + 1 : ℕ) : ℝ))) = ((m.factorial : ℝ))⁻¹ := by
    simp only [one_div, Finset.prod_inv_distrib, hfac m]
  rw [hprod_inv] at hdet
  have hV_ne : (Matrix.vandermonde t).det ≠ 0 := det_vandermonde_ne_zero_of_injective ht
  have hmul : (collocationMatrix t).det = (∏ i : Fin m, t i) * ((m.factorial : ℝ))⁻¹ := by
    apply mul_right_cancel₀ hV_ne
    calc
      (collocationMatrix t).det * (Matrix.vandermonde t).det
          = (∏ i : Fin m, t i) * (Matrix.vandermonde t).det * ((m.factorial : ℝ))⁻¹ := hdet
      _ = (∏ i : Fin m, t i) * ((m.factorial : ℝ))⁻¹ * (Matrix.vandermonde t).det := by ring
  rw [hmul, div_eq_mul_inv]

/-- **Nonsingularity criterion for high-order Runge–Kutta collocation matrices**:
for pairwise distinct nodes `t : Fin m → ℝ`, `collocationMatrix t` is nonsingular
(`IsUnit (collocationMatrix t).det`) if and only if every node `t_i` is nonzero. -/
theorem isUnit_det_collocationMatrix_iff {m : ℕ} {t : Fin m → ℝ}
    (ht : Function.Injective t) :
    IsUnit (collocationMatrix t).det ↔ ∀ i : Fin m, t i ≠ 0 := by
  rw [det_collocationMatrix ht, isUnit_iff_ne_zero]
  have hfac_ne : (m.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero m)
  rw [div_ne_zero_iff, and_iff_left hfac_ne, Finset.prod_ne_zero_iff]
  exact ⟨fun h i ↦ h i (Finset.mem_univ i), fun h i _ ↦ h i⟩

/-- Real root equivalence between `(collocationMatrix t).charpoly` and `rkCharpoly t`. -/
theorem isRoot_charpoly_collocationMatrix_iff {m : ℕ} {t : Fin m → ℝ}
    (ht : Function.Injective t) (lam : ℝ) :
    (collocationMatrix t).charpoly.IsRoot lam ↔ (rkCharpoly t).IsRoot lam := by
  rw [Polynomial.IsRoot, Polynomial.IsRoot, ← factorial_mul_charpoly_collocationMatrix ht,
    Polynomial.eval_mul, Polynomial.eval_C, mul_eq_zero]
  have hfac_ne : (m.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero m)
  simp [hfac_ne]

/-- Extension-field root equivalence (in particular over `ℂ`) between
`(collocationMatrix t).charpoly` and `rkCharpoly t`. -/
theorem aeval_rkCharpoly_eq_zero_iff {K : Type*} [Field K] [Algebra ℝ K]
    {m : ℕ} {t : Fin m → ℝ} (ht : Function.Injective t) (lam : K) :
    Polynomial.aeval lam (rkCharpoly t) = 0 ↔
      Polynomial.aeval lam (collocationMatrix t).charpoly = 0 := by
  rw [← factorial_mul_charpoly_collocationMatrix ht, map_mul, Polynomial.aeval_C, mul_eq_zero]
  have hfac_ne : (algebraMap ℝ K) (m.factorial : ℝ) ≠ 0 :=
    (map_ne_zero (algebraMap ℝ K)).mpr (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero m))
  exact or_iff_right hfac_ne

/-! ### Concrete Non-Vacuity & Edge-Case Instantiations -/

/-- The `2`-stage (`M = 1`) left Legendre–Gauss–Radau collocation matrix has determinant `0` and
characteristic polynomial `2 · charpoly(A) = 2 X^2 - (2 / 3) X`. -/
theorem not_isUnit_det_collocationMatrix_lgr_one :
    ¬ IsUnit (collocationMatrix (lgrUnitNodes 1)).det := by
  rw [isUnit_det_collocationMatrix_iff (injective_lgrUnitNodes 1), not_forall]
  exact ⟨0, not_not.mpr (lgrUnitNodes_zero 1)⟩

/-- The `2`-stage (`M = 1`) flipped Legendre–Gauss–Radau collocation matrix is nonsingular
(`det(A) = 1 / 6`), since both nodes `1 / 3` and `1` are nonzero. -/
theorem isUnit_det_collocationMatrix_flgr_one :
    IsUnit (collocationMatrix (flgrUnitNodes 1)).det := by
  rw [isUnit_det_collocationMatrix_iff (injective_flgrUnitNodes 1)]
  intro j
  exact (flgrUnitNodes_mem_Ioc 1 j).1.ne'

end Papers.arxiv_2203_04086
