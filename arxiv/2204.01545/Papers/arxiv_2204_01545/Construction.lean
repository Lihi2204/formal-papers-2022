module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xiang-dong Hou, Vincenzo Pallozzi
   Lavorante, "A General Construction of Permutation Polynomials of $\Bbb F_{q^2}$",
   arXiv:2204.01545, https://arxiv.org/abs/2204.01545. Original paper copyright (c) 2022 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.FieldTheory.Finite.SelfDualPolynomial
public import Mathlib.Data.Matrix.Basic

/-!
# General Construction of Permutation Polynomials of $\mathbb{F}_{q^2}$ (Sections 1–2)

This module formalizes Sections 1 and 2 of Hou and Pallozzi Lavorante, *A General Construction of
Permutation Polynomials of $\mathbb{F}_{q^2}$*, under standard Lean axioms:

1. **Coset-index polynomial and Vandermonde coefficient transform (`cosetIndexPoly`,
   `cosetCoeffMatrix`, `cosetCoeffMatrix_inv`, `cosetColPoly`)**: encoding a polynomial
   $h(X) = \sum_{i, j} a_{ij} X^{i + j (q + 1) / d}$ via its $((q + 1) / d) \times d$ matrix
   $[a_{ij}]$ and Vandermonde-transformed column matrix $M_{ik} = \sum_j a_{ij} \varepsilon^{jk}$,
   together with coset evaluation $h(x) = C_k(x)$ on $A_k$ and Equation (2.4) reducing
   $x^r h(x)^{q - 1}$ to $x^{r - 2 s_k - t_k} \tilde{L}_k(x) / L_k(x)$.
2. **Coset monomial permutation criterion (`bijOn_X_pow_mul_pow_sub_one_of_coset_monomial_iff`)**:
   Theorem 1.1 specializing `FiniteField.bijOn_of_coset_monomial_iff` to $m = q + 1$.
3. **Self-dual and split-self-dual coset polynomial classes (`cosetPolyClassZero`,
   `cosetPolyClassPos`, `cosetPolyClass`) and Lemma 2.1**: complete characterization of
   polynomials $L \in \mathbb{F}_{q^2}[X]$ of degree $t < (q + 1) / d$ with $L(0) \neq 0$
   satisfying $\tilde{L}(x) / L(x) = \lambda x^\tau$ on $A_k$.
4. **Main characterization (`isPermutation_cosetIndexPoly_iff`, Theorem 2.3), constructive
   algorithm (`algCoeffMatrix`, `algOutputPoly`, Algorithm 2.4), coprimality equivalence
   (Remark 2.5), coset bijection (2.14), total count (2.15), and Lemma 2.5**: necessary and
   sufficient conditions for $X^r h(X^{q - 1})$ to permute $\mathbb{F}_{q^2}$ with coset-monomial
   behavior, soundness and completeness of Algorithm 2.4, invariance of $|\mathcal{L}_k(t, \tau;
   \lambda)| = l(t, \tau)$, and the exact inclusion-exclusion formula for $l(t, 0)$.
-/

@[expose] public section

namespace Papers.arxiv_2204_01545

open Finset Polynomial FiniteField

/-! ### 1. Coset-Index Polynomial, Coefficient Matrix, and Theorem 1.1 -/

section MatrixAndCosetEval

private lemma coeff_finset_sum {E ι : Type*} [Semiring E] (s : Finset ι) (f : ι → E[X]) (j : ℕ) :
    (∑ i ∈ s, f i).coeff j = ∑ i ∈ s, (f i).coeff j := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha _ih => simp [Finset.sum_insert ha]

private lemma eval_finset_sum {E ι : Type*} [Semiring E] (s : Finset ι) (f : ι → E[X]) (x : E) :
    (∑ i ∈ s, f i).eval x = ∑ i ∈ s, (f i).eval x := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => simp [Finset.sum_insert ha, ih]

/-- For any divisor `d ∣ q + 1`, `d` is strictly positive so `(k : ZMod d).val < d`. -/
theorem val_lt_of_dvd_add_one {q d : ℕ} (hd : d ∣ q + 1) (k : ZMod d) : k.val < d := by
  have hd_pos : 0 < d := Nat.pos_of_dvd_of_pos hd (Nat.succ_pos q)
  have : NeZero d := ⟨hd_pos.ne'⟩
  exact ZMod.val_lt k

/-- The univariate polynomial $h(X) = \sum_{0 \le i < (q+1)/d} \sum_{0 \le j < d}
A_{i, j} X^{i + j (q+1)/d}$ associated to a coefficient matrix $A$ (Equation (1.3)). -/
noncomputable def cosetIndexPoly {E : Type*} [Semiring E] (q d : ℕ)
    (A : Matrix (Fin ((q + 1) / d)) (Fin d) E) : E[X] :=
  ∑ i : Fin ((q + 1) / d), ∑ j : Fin d, monomial (i.1 + j.1 * ((q + 1) / d)) (A i j)

/-- Definitional unfolding of `cosetIndexPoly`. -/
theorem cosetIndexPoly_def {E : Type*} [Semiring E] (q d : ℕ)
    (A : Matrix (Fin ((q + 1) / d)) (Fin d) E) :
    cosetIndexPoly q d A =
      ∑ i : Fin ((q + 1) / d), ∑ j : Fin d, monomial (i.1 + j.1 * ((q + 1) / d)) (A i j) :=
  rfl

/-- Evaluating `cosetIndexPoly q d A` at `x` expands as the double sum of
$A_{i, j} x^{i + j (q + 1) / d}$. -/
theorem eval_cosetIndexPoly {E : Type*} [Semiring E] (q d : ℕ)
    (A : Matrix (Fin ((q + 1) / d)) (Fin d) E) (x : E) :
    (cosetIndexPoly q d A).eval x =
      ∑ i : Fin ((q + 1) / d), ∑ j : Fin d, A i j * x ^ (i.1 + j.1 * ((q + 1) / d)) := by
  simp [cosetIndexPoly, eval_finset_sum]

/-- Extracting the `(i₀, j₀)` matrix entry from the `(i₀ + j₀ * ((q + 1) / d))`-th coefficient
of `cosetIndexPoly q d A`. -/
theorem coeff_cosetIndexPoly_add_mul {E : Type*} [Semiring E] (q d : ℕ)
    (A : Matrix (Fin ((q + 1) / d)) (Fin d) E)
    (i₀ : Fin ((q + 1) / d)) (j₀ : Fin d) :
    (cosetIndexPoly q d A).coeff (i₀.1 + j₀.1 * ((q + 1) / d)) = A i₀ j₀ := by
  simp only [cosetIndexPoly, coeff_finset_sum, coeff_monomial, Finsupp.single_apply]
  rw [Finset.sum_eq_single i₀, Finset.sum_eq_single j₀]
  · simp
  · intro j _ hj
    rw [ite_eq_right_iff]
    intro heq
    exfalso
    apply hj
    ext
    have hi2 := i₀.2
    nlinarith
  · intro hj0
    exact (hj0 (Finset.mem_univ j₀)).elim
  · intro i _ hi
    refine Finset.sum_eq_zero fun j _ ↦ ?_
    rw [ite_eq_right_iff]
    intro heq
    exfalso
    apply hi
    ext
    have hi1 := i.2
    have hi2 := i₀.2
    rcases lt_trichotomy j.1 j₀.1 with hj | hj | hj <;> nlinarith
  · intro hi0
    exact (hi0 (Finset.mem_univ i₀)).elim

/-- The Vandermonde-transformed column coefficient matrix $M_{i, k} = \sum_j A_{i, j}
\varepsilon^{j k}$ (Equation (2.1.1)). -/
def cosetCoeffMatrix {E : Type*} [Semiring E] (q d : ℕ) (ε : E)
    (A : Matrix (Fin ((q + 1) / d)) (Fin d) E) :
    Matrix (Fin ((q + 1) / d)) (Fin d) E :=
  Matrix.of fun i k ↦ ∑ j : Fin d, A i j * ε ^ (j.1 * k.1)

/-- Definitional unfolding of `cosetCoeffMatrix`. -/
theorem cosetCoeffMatrix_def {E : Type*} [Semiring E] (q d : ℕ) (ε : E)
    (A : Matrix (Fin ((q + 1) / d)) (Fin d) E) :
    cosetCoeffMatrix q d ε A = Matrix.of fun i k ↦ ∑ j : Fin d, A i j * ε ^ (j.1 * k.1) :=
  rfl

/-- Entrywise formula for `cosetCoeffMatrix`. -/
@[simp, grind =]
theorem cosetCoeffMatrix_apply {E : Type*} [Semiring E] (q d : ℕ) (ε : E)
    (A : Matrix (Fin ((q + 1) / d)) (Fin d) E)
    (i : Fin ((q + 1) / d)) (k : Fin d) :
    cosetCoeffMatrix q d ε A i k = ∑ j : Fin d, A i j * ε ^ (j.1 * k.1) :=
  rfl

private lemma sum_primitiveRoot_zpow_sub_mul {E : Type*} [Field E] {d : ℕ} (hd_pos : 0 < d)
    {ε : E} (hε : IsPrimitiveRoot ε d) (j' j : Fin d) :
    ∑ k : Fin d, ε ^ (j'.1 * k.1) * ε ^ (-((k.1 : ℤ) * (j.1 : ℤ))) =
      if j' = j then (d : E) else 0 := by
  have hε_ne : ε ≠ 0 := hε.ne_zero hd_pos.ne'
  set w : E := ε ^ ((j'.1 : ℤ) - (j.1 : ℤ))
  have hterm (k : Fin d) :
      ε ^ (j'.1 * k.1) * ε ^ (-((k.1 : ℤ) * (j.1 : ℤ))) = w ^ k.1 := by
    dsimp only [w]
    rw [← zpow_natCast ε (j'.1 * k.1), ← zpow_add₀ hε_ne, ← zpow_natCast (ε ^ _) k.1, ← zpow_mul]
    congr 1
    push_cast
    ring
  simp_rw [hterm]
  by_cases hj : j' = j
  · subst hj
    simp [w]
  · rw [ite_eq_right hj]
    have hw_ne : w ≠ 1 := by
      intro hw1
      apply hj
      ext
      have hpow : ε ^ j'.1 = ε ^ j.1 := by
        rw [← zpow_natCast ε j'.1, ← zpow_natCast ε j.1]
        have hsub : ε ^ ((j'.1 : ℤ) - (j.1 : ℤ)) = 1 := hw1
        calc
          ε ^ (j'.1 : ℤ) = ε ^ ((j'.1 : ℤ) - (j.1 : ℤ)) * ε ^ (j.1 : ℤ) := by
            rw [← zpow_add₀ hε_ne, sub_add_cancel]
          _ = ε ^ (j.1 : ℤ) := by rw [hsub, one_mul]
      exact hε.pow_inj j'.2 j.2 hpow
    have hwd : w ^ d = 1 := by
      dsimp only [w]
      rw [← zpow_natCast (ε ^ _) d, ← zpow_mul, mul_comm _ (d : ℤ), zpow_mul, zpow_natCast,
        hε.pow_eq_one, one_zpow]
    rw [Fin.sum_univ_eq_sum_range (fun k : ℕ ↦ w ^ k) d]
    apply mul_left_cancel₀ (sub_ne_zero.mpr hw_ne)
    rw [mul_geom_sum, hwd, sub_self, mul_zero]

/-- **Vandermonde inversion** for `cosetCoeffMatrix`: over a finite field $E$ of cardinality
$|E| = q^2$ with $d \mid q + 1$ and a primitive $d$-th root of unity $\varepsilon \in E$,
$A_{i, j} = d^{-1} \sum_k M_{i, k} \varepsilon^{-k j}$. -/
theorem cosetCoeffMatrix_inv {E : Type*} [Field E] [Finite E] {q d : ℕ}
    (hq : Nat.card E = q ^ 2) (hd : d ∣ q + 1) {ε : E} (hε : IsPrimitiveRoot ε d)
    (A : Matrix (Fin ((q + 1) / d)) (Fin d) E)
    (i : Fin ((q + 1) / d)) (j : Fin d) :
    A i j = (d : E)⁻¹ * ∑ k : Fin d,
      cosetCoeffMatrix q d ε A i k * ε ^ (-((k.1 : ℤ) * (j.1 : ℤ))) := by
  have hd_pos : 0 < d := Nat.pos_of_dvd_of_pos hd (Nat.succ_pos q)
  have hd_ne : (d : E) ≠ 0 := FiniteField.natCast_ne_zero_of_dvd_add_one_of_natCard_eq_sq hq hd
  simp only [cosetCoeffMatrix_apply, Finset.sum_mul]
  rw [Finset.sum_comm]
  have hinner (j' : Fin d) :
      ∑ k : Fin d, A i j' * ε ^ (j'.1 * k.1) * ε ^ (-((k.1 : ℤ) * (j.1 : ℤ))) =
        if j' = j then A i j * (d : E) else 0 := by
    simp_rw [mul_assoc, ← Finset.mul_sum, sum_primitiveRoot_zpow_sub_mul hd_pos hε j' j]
    split_ifs with hj
    · subst hj; rfl
    · ring
  simp_rw [hinner]
  rw [Finset.sum_ite_eq' Finset.univ j (fun _ ↦ A i j * (d : E))]
  simp [mul_left_comm, inv_mul_cancel₀ hd_ne]

/-- **Equation (2.1)**: on the coset $A_k = \mathrm{cosetOfUnity}\ (q + 1)\ d\ \varepsilon\ k$,
`cosetIndexPoly q d A` evaluates as $\sum_i M_{i, k} x^i$. -/
theorem eval_cosetIndexPoly_of_mem_cosetOfUnity {E : Type*} [Field E] {q d : ℕ}
    (hd : d ∣ q + 1) {ε : E} {A : Matrix (Fin ((q + 1) / d)) (Fin d) E}
    {k : ZMod d} {x : E} (hx : x ∈ cosetOfUnity (q + 1) d ε k) :
    (cosetIndexPoly q d A).eval x =
      ∑ i : Fin ((q + 1) / d),
        cosetCoeffMatrix q d ε A i ⟨k.val, val_lt_of_dvd_add_one hd k⟩ * x ^ (i : ℕ) := by
  rw [eval_cosetIndexPoly]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [cosetCoeffMatrix_apply, Finset.sum_mul]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [pow_add, mul_comm j.1 ((q + 1) / d), pow_mul, hx.2, ← pow_mul, mul_comm k.val j.1]
  ring

/-- The $k$-th column polynomial $C_k(X) = \sum_{i : \mathrm{Fin}\ ((q + 1) / d)} M_{i, k} X^i$
of the transformed matrix $M = \mathrm{cosetCoeffMatrix}\ q\ d\ \varepsilon\ A$. -/
noncomputable def cosetColPoly {E : Type*} [Semiring E] (q d : ℕ) (ε : E)
    (A : Matrix (Fin ((q + 1) / d)) (Fin d) E) (k : Fin d) : E[X] :=
  ∑ i : Fin ((q + 1) / d), monomial i.1 (cosetCoeffMatrix q d ε A i k)

/-- Definitional unfolding of `cosetColPoly`. -/
theorem cosetColPoly_def {E : Type*} [Semiring E] (q d : ℕ) (ε : E)
    (A : Matrix (Fin ((q + 1) / d)) (Fin d) E) (k : Fin d) :
    cosetColPoly q d ε A k =
      ∑ i : Fin ((q + 1) / d), monomial i.1 (cosetCoeffMatrix q d ε A i k) :=
  rfl

/-- Coefficient extraction for `cosetColPoly`. -/
theorem coeff_cosetColPoly {E : Type*} [Semiring E] (q d : ℕ) (ε : E)
    (A : Matrix (Fin ((q + 1) / d)) (Fin d) E) (k : Fin d) (n : ℕ) :
    (cosetColPoly q d ε A k).coeff n =
      if hn : n < (q + 1) / d then cosetCoeffMatrix q d ε A ⟨n, hn⟩ k else 0 := by
  simp only [cosetColPoly, coeff_finset_sum, coeff_monomial, Finsupp.single_apply]
  by_cases hn : n < (q + 1) / d
  · rw [dite_eq_left hn, Finset.sum_eq_single ⟨n, hn⟩]
    · simp
    · intro i _ hne
      rw [ite_eq_right_iff]
      intro hi
      exact (hne (Fin.ext hi)).elim
    · intro hmem
      exact (hmem (Finset.mem_univ _)).elim
  · rw [dite_eq_right hn]
    refine Finset.sum_eq_zero fun i _ ↦ ?_
    rw [ite_eq_right_iff]
    intro hi
    exact (hn (hi ▸ i.2)).elim

/-- `cosetColPoly` has `natDegree < (q + 1) / d` whenever `0 < (q + 1) / d`. -/
theorem natDegree_cosetColPoly_lt {E : Type*} [Semiring E] {q d : ℕ}
    (hm : 0 < (q + 1) / d) (ε : E) (A : Matrix (Fin ((q + 1) / d)) (Fin d) E) (k : Fin d) :
    (cosetColPoly q d ε A k).natDegree < (q + 1) / d := by
  by_cases h0 : cosetColPoly q d ε A k = 0
  · simp [h0, hm]
  · rw [natDegree_lt_iff_degree_lt h0, cosetColPoly]
    refine (Polynomial.degree_sum_le _ _).trans_lt ?_
    rw [Finset.sup_lt_iff (WithBot.bot_lt_coe _)]
    intro i _
    exact (degree_monomial_le i.1 _).trans_lt (WithBot.coe_lt_coe.mpr i.2)

/-- On $A_k$, `cosetIndexPoly q d A` and `cosetColPoly q d ε A ⟨k.val, _⟩` take identical values. -/
theorem eval_cosetColPoly_eq_eval_cosetIndexPoly {E : Type*} [Field E] {q d : ℕ}
    (hd : d ∣ q + 1) {ε : E} {A : Matrix (Fin ((q + 1) / d)) (Fin d) E}
    {k : ZMod d} {x : E} (hx : x ∈ cosetOfUnity (q + 1) d ε k) :
    (cosetColPoly q d ε A ⟨k.val, val_lt_of_dvd_add_one hd k⟩).eval x =
      (cosetIndexPoly q d A).eval x := by
  rw [eval_cosetIndexPoly_of_mem_cosetOfUnity hd hx, cosetColPoly, eval_finset_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  exact eval_monomial

/-- **Equation (2.4)**: if $C_k = X^{s_k} L_k$ with $t_k = \deg L_k$ and $L_k(x) \neq 0$ for
$x \in A_k$, then $x^r h(x)^{q - 1} = x^{r - 2 s_k - t_k} \tilde{L}_k(x) / L_k(x)$. -/
theorem pow_mul_eval_pow_sub_one_eq_zpow_mul_mapReverse_div
    {E : Type*} [Field E] [Finite E] {q d : ℕ} (hq : Nat.card E = q ^ 2)
    (hd : d ∣ q + 1) {ε : E} {σ : E →+* E} (hσ : ∀ a : E, σ a = a ^ q)
    {A : Matrix (Fin ((q + 1) / d)) (Fin d) E} {k : ZMod d} {s_k : ℕ} {L_k : E[X]}
    (hCk : cosetColPoly q d ε A ⟨k.val, val_lt_of_dvd_add_one hd k⟩ = X ^ s_k * L_k)
    (r : ℕ) {x : E} (hx : x ∈ cosetOfUnity (q + 1) d ε k) (hLkx : L_k.eval x ≠ 0) :
    x ^ r * ((cosetIndexPoly q d A).eval x) ^ (q - 1) =
      x ^ ((r : ℤ) - 2 * (s_k : ℤ) - (L_k.natDegree : ℤ)) *
        ((L_k.mapReverse σ).eval x / L_k.eval x) := by
  have hq2 : 2 ≤ q := two_le_of_natCard_eq_sq hq
  have hdvd : q + 1 ∣ Nat.card E - 1 := add_one_dvd_natCard_sub_one_of_natCard_eq_sq hq
  have hx0 : x ≠ 0 := fun h0 ↦ zero_notMem_pow_eq_one hdvd (h0 ▸ hx.1)
  have hx_norm : x * σ x = 1 := by
    rw [hσ, mul_comm, ← pow_succ]
    exact hx.1
  have hσx : σ x = x⁻¹ := eq_inv_of_mul_eq_one_right hx_norm
  have hh_eval : (cosetIndexPoly q d A).eval x = x ^ s_k * L_k.eval x := by
    rw [← eval_cosetColPoly_eq_eval_cosetIndexPoly hd hx, hCk, eval_mul, eval_pow, eval_X]
  have hh_ne : (cosetIndexPoly q d A).eval x ≠ 0 := by
    rw [hh_eval]
    exact mul_ne_zero (pow_ne_zero s_k hx0) hLkx
  have hrev := eval_mapReverse_of_mul_map_eq_one σ L_k hx_norm
  have hpow_q : ((cosetIndexPoly q d A).eval x) ^ (q - 1) * (cosetIndexPoly q d A).eval x =
      (x⁻¹) ^ s_k * σ (L_k.eval x) := by
    rw [← pow_succ, show q - 1 + 1 = q by omega, ← hσ, hh_eval, map_mul, map_pow, hσx]
  have hinv_pow (n : ℕ) : (x⁻¹) ^ n = x ^ (-(n : ℤ)) := by
    rw [inv_pow, ← zpow_natCast, zpow_neg]
  have hx_exp :
      x ^ r * ((x⁻¹) ^ s_k * ((x⁻¹) ^ s_k * (x⁻¹) ^ L_k.natDegree)) =
        x ^ ((r : ℤ) - 2 * (s_k : ℤ) - (L_k.natDegree : ℤ)) := by
    rw [← zpow_natCast x r, hinv_pow s_k, hinv_pow L_k.natDegree, ← zpow_add₀ hx0,
      ← zpow_add₀ hx0, ← zpow_add₀ hx0]
    congr 1
    ring
  have hstep : (x⁻¹) ^ L_k.natDegree * (L_k.mapReverse σ).eval x = σ (L_k.eval x) := by
    rw [hrev, ← mul_assoc, ← mul_pow, inv_mul_cancel₀ hx0, one_pow, one_mul]
  have hcancel_s : (x⁻¹) ^ s_k * x ^ s_k = 1 := by
    rw [← mul_pow, inv_mul_cancel₀ hx0, one_pow]
  apply mul_right_cancel₀ hh_ne
  rw [mul_assoc, hpow_q]
  calc
    x ^ r * ((x⁻¹) ^ s_k * σ (L_k.eval x))
      = x ^ r * ((x⁻¹) ^ s_k * (((x⁻¹) ^ s_k * x ^ s_k) *
          ((x⁻¹) ^ L_k.natDegree * (L_k.mapReverse σ).eval x))) := by
          rw [hcancel_s, one_mul, hstep]
    _ = (x ^ r * ((x⁻¹) ^ s_k * ((x⁻¹) ^ s_k * (x⁻¹) ^ L_k.natDegree))) *
          (x ^ s_k * (L_k.mapReverse σ).eval x) := by ring
    _ = x ^ ((r : ℤ) - 2 * (s_k : ℤ) - (L_k.natDegree : ℤ)) *
          ((L_k.mapReverse σ).eval x / L_k.eval x) * (cosetIndexPoly q d A).eval x := by
          rw [hx_exp, hh_eval]
          have hdiv : (L_k.mapReverse σ).eval x / L_k.eval x * L_k.eval x =
              (L_k.mapReverse σ).eval x := div_mul_cancel₀ _ hLkx
          calc
            x ^ ((r : ℤ) - 2 * (s_k : ℤ) - (L_k.natDegree : ℤ)) *
                (x ^ s_k * (L_k.mapReverse σ).eval x)
              = x ^ ((r : ℤ) - 2 * (s_k : ℤ) - (L_k.natDegree : ℤ)) *
                  (((L_k.mapReverse σ).eval x / L_k.eval x * L_k.eval x) * x ^ s_k) := by
                  rw [hdiv]
                  ring
            _ = x ^ ((r : ℤ) - 2 * (s_k : ℤ) - (L_k.natDegree : ℤ)) *
                  ((L_k.mapReverse σ).eval x / L_k.eval x) * (x ^ s_k * L_k.eval x) := by ring

/-- **Theorem 1.1**: if $x^r h(x)^{q - 1} = \lambda_k x^{e_k}$ on each coset $A_k$ with
$\lambda_k \in A_{\pi(k)}$, then $x \mapsto x^r h(x)^{q - 1}$ permutes $\mu_{q + 1}(E)$ if and
only if $\gcd(e_k, (q + 1) / d) = 1$ for all $k$ and $k \mapsto \pi(k) + e_k k$ permutes
$\mathbb{Z} / d\mathbb{Z}$. -/
theorem bijOn_X_pow_mul_pow_sub_one_of_coset_monomial_iff
    {E : Type*} [Field E] [Finite E] {q d : ℕ} (hq : Nat.card E = q ^ 2)
    (hd : d ∣ q + 1) {ε : E} (hε : IsPrimitiveRoot ε d) (r : ℕ) (h : E[X])
    {e : ZMod d → ℤ} {π : ZMod d → ZMod d} {lam : ZMod d → E}
    (hlam : ∀ k : ZMod d, lam k ∈ cosetOfUnity (q + 1) d ε (π k))
    (heq : ∀ k : ZMod d, ∀ x ∈ cosetOfUnity (q + 1) d ε k,
      x ^ r * (h.eval x) ^ (q - 1) = lam k * x ^ (e k)) :
    Set.BijOn (fun x : E ↦ x ^ r * (h.eval x) ^ (q - 1))
        {x : E | x ^ (q + 1) = 1} {x : E | x ^ (q + 1) = 1} ↔
      (∀ k : ZMod d, Int.gcd (e k) ((q + 1) / d) = 1) ∧
        Function.Bijective (fun k : ZMod d ↦ π k + (e k : ZMod d) * k) :=
  FiniteField.bijOn_of_coset_monomial_iff
    (add_one_dvd_natCard_sub_one_of_natCard_eq_sq hq) hd hε hlam heq

end MatrixAndCosetEval

/-! ### 2. Coset Polynomial Classes (Definition 2.2) and Lemma 2.1 -/

section CosetPolyClassAndLemma21

/-- Definition 2.2 ($\tau = 0$): $\mathcal{L}_k(t, 0; \lambda) = \{L \in E[X] : L \neq 0,
\deg L = t, \tilde{L} = \lambda L, \gcd(L, X^{(q + 1) / d} - \varepsilon^k) = 1\}$. -/
def cosetPolyClassZero {E : Type*} [Field E] (q d : ℕ) (ε : E) (σ : E →+* E)
    (k : ZMod d) (t : ℕ) (lam : E) : Set E[X] :=
  {L : E[X] | L ≠ 0 ∧ L.natDegree = t ∧ L.mapReverse σ = C lam * L ∧
    IsCoprime L (X ^ ((q + 1) / d) - C (ε ^ k.val))}

/-- Definitional unfolding of `cosetPolyClassZero`. -/
theorem cosetPolyClassZero_def {E : Type*} [Field E] (q d : ℕ) (ε : E) (σ : E →+* E)
    (k : ZMod d) (t : ℕ) (lam : E) :
    cosetPolyClassZero q d ε σ k t lam =
      {L : E[X] | L ≠ 0 ∧ L.natDegree = t ∧ L.mapReverse σ = C lam * L ∧
        IsCoprime L (X ^ ((q + 1) / d) - C (ε ^ k.val))} :=
  rfl

/-- Membership characterization for `cosetPolyClassZero`. -/
@[simp, grind =]
theorem mem_cosetPolyClassZero_iff {E : Type*} [Field E] {q d : ℕ} {ε : E} {σ : E →+* E}
    {k : ZMod d} {t : ℕ} {lam : E} {L : E[X]} :
    L ∈ cosetPolyClassZero q d ε σ k t lam ↔
      L ≠ 0 ∧ L.natDegree = t ∧ L.mapReverse σ = C lam * L ∧
        IsCoprime L (X ^ ((q + 1) / d) - C (ε ^ k.val)) :=
  Iff.rfl

/-- Definition 2.2 ($(q + 1) / d - t \le \tau \le t$): $\mathcal{L}_k(t, \tau; \lambda)$
consisting of polynomials $L = P + X^{(q + 1) / d - \tau} Q$ with $\deg P = t - \tau$,
$\tilde{P} = \lambda P$, $\deg Q = \tau + t - (q + 1) / d$, $\tilde{Q} = \lambda \varepsilon^k Q$,
and $\gcd(L, X^{(q + 1) / d} - \varepsilon^k) = 1$. -/
def cosetPolyClassPos {E : Type*} [Field E] (q d : ℕ) (ε : E) (σ : E →+* E)
    (k : ZMod d) (t τ : ℕ) (lam : E) : Set E[X] :=
  {L : E[X] | IsCoprime L (X ^ ((q + 1) / d) - C (ε ^ k.val)) ∧
    ∃ P Q : E[X], P ≠ 0 ∧ Q ≠ 0 ∧ L = P + X ^ ((q + 1) / d - τ) * Q ∧
      P.natDegree = t - τ ∧ P.mapReverse σ = C lam * P ∧
      Q.natDegree = τ + t - (q + 1) / d ∧ Q.mapReverse σ = C (lam * ε ^ k.val) * Q}

/-- Definitional unfolding of `cosetPolyClassPos`. -/
theorem cosetPolyClassPos_def {E : Type*} [Field E] (q d : ℕ) (ε : E) (σ : E →+* E)
    (k : ZMod d) (t τ : ℕ) (lam : E) :
    cosetPolyClassPos q d ε σ k t τ lam =
      {L : E[X] | IsCoprime L (X ^ ((q + 1) / d) - C (ε ^ k.val)) ∧
        ∃ P Q : E[X], P ≠ 0 ∧ Q ≠ 0 ∧ L = P + X ^ ((q + 1) / d - τ) * Q ∧
          P.natDegree = t - τ ∧ P.mapReverse σ = C lam * P ∧
          Q.natDegree = τ + t - (q + 1) / d ∧ Q.mapReverse σ = C (lam * ε ^ k.val) * Q} :=
  rfl

/-- Membership characterization for `cosetPolyClassPos`. -/
@[simp, grind =]
theorem mem_cosetPolyClassPos_iff {E : Type*} [Field E] {q d : ℕ} {ε : E} {σ : E →+* E}
    {k : ZMod d} {t τ : ℕ} {lam : E} {L : E[X]} :
    L ∈ cosetPolyClassPos q d ε σ k t τ lam ↔
      IsCoprime L (X ^ ((q + 1) / d) - C (ε ^ k.val)) ∧
        ∃ P Q : E[X], P ≠ 0 ∧ Q ≠ 0 ∧ L = P + X ^ ((q + 1) / d - τ) * Q ∧
          P.natDegree = t - τ ∧ P.mapReverse σ = C lam * P ∧
          Q.natDegree = τ + t - (q + 1) / d ∧ Q.mapReverse σ = C (lam * ε ^ k.val) * Q :=
  Iff.rfl

/-- Unified Definition 2.2: $\mathcal{L}_k(t, \tau; \lambda)$ for $0 \le \tau < (q + 1) / d$
with $\tau = 0$ or $(q + 1) / d - t \le \tau \le t$. -/
def cosetPolyClass {E : Type*} [Field E] (q d : ℕ) (ε : E) (σ : E →+* E)
    (k : ZMod d) (t τ : ℕ) (lam : E) : Set E[X] :=
  {L : E[X] | τ < (q + 1) / d ∧
    (τ = 0 ∨ ((q + 1) / d - t ≤ τ ∧ τ ≤ t)) ∧
    if τ = 0 then L ∈ cosetPolyClassZero q d ε σ k t lam
    else L ∈ cosetPolyClassPos q d ε σ k t τ lam}

/-- Definitional unfolding of `cosetPolyClass`. -/
theorem cosetPolyClass_def {E : Type*} [Field E] (q d : ℕ) (ε : E) (σ : E →+* E)
    (k : ZMod d) (t τ : ℕ) (lam : E) :
    cosetPolyClass q d ε σ k t τ lam =
      {L : E[X] | τ < (q + 1) / d ∧
        (τ = 0 ∨ ((q + 1) / d - t ≤ τ ∧ τ ≤ t)) ∧
        if τ = 0 then L ∈ cosetPolyClassZero q d ε σ k t lam
        else L ∈ cosetPolyClassPos q d ε σ k t τ lam} :=
  rfl

/-- Membership characterization for `cosetPolyClass`. -/
@[simp, grind =]
theorem mem_cosetPolyClass_iff {E : Type*} [Field E] {q d : ℕ} {ε : E} {σ : E →+* E}
    {k : ZMod d} {t τ : ℕ} {lam : E} {L : E[X]} :
    L ∈ cosetPolyClass q d ε σ k t τ lam ↔
      τ < (q + 1) / d ∧
        (τ = 0 ∨ ((q + 1) / d - t ≤ τ ∧ τ ≤ t)) ∧
        if τ = 0 then L ∈ cosetPolyClassZero q d ε σ k t lam
        else L ∈ cosetPolyClassPos q d ε σ k t τ lam :=
  Iff.rfl

private lemma natDegree_of_mem_cosetPolyClassPos {E : Type*} [Field E] {q d : ℕ} {ε : E}
    {σ : E →+* E} {k : ZMod d} {t τ : ℕ} (ht_lt : t < (q + 1) / d)
    (hτ_lo : (q + 1) / d - t ≤ τ) (hτ_hi : τ ≤ t) {lam : E} {L : E[X]}
    (hL : L ∈ cosetPolyClassPos q d ε σ k t τ lam) :
    L ≠ 0 ∧ L.natDegree = t := by
  obtain ⟨_, P, Q, hP0, hQ0, rfl, hPdeg, _, hQdeg, _⟩ := hL
  have hQterm_ne : X ^ ((q + 1) / d - τ) * Q ≠ 0 :=
    mul_ne_zero (pow_ne_zero _ X_ne_zero) hQ0
  have hQterm_deg : (X ^ ((q + 1) / d - τ) * Q).natDegree = t := by
    rw [natDegree_X_pow_mul ((q + 1) / d - τ) hQ0, hQdeg]
    omega
  have hlt : P.natDegree < (X ^ ((q + 1) / d - τ) * Q).natDegree := by
    rw [hPdeg, hQterm_deg]
    omega
  refine ⟨fun h0 ↦ ?_, ?_⟩
  · have hdeg0 := congrArg natDegree h0
    rw [natDegree_add_eq_right_of_natDegree_lt hlt, hQterm_deg, natDegree_zero] at hdeg0
    omega
  · rw [natDegree_add_eq_right_of_natDegree_lt hlt, hQterm_deg]

private lemma coeff_zero_ne_zero_of_mem_cosetPolyClassPos {E : Type*} [Field E] {q d : ℕ} {ε : E}
    {σ : E →+* E} {k : ZMod d} {t τ : ℕ} (ht_lt : t < (q + 1) / d)
    (hτ_hi : τ ≤ t) {lam : E} (hlam0 : lam ≠ 0) {L : E[X]}
    (hL : L ∈ cosetPolyClassPos q d ε σ k t τ lam) :
    L.coeff 0 ≠ 0 := by
  obtain ⟨_, P, Q, hP0, _, rfl, _, hPrev, _, _⟩ := hL
  have hPsd : P.IsConjSelfDual σ := ⟨lam, hlam0, hPrev⟩
  have hP_c0 : P.coeff 0 ≠ 0 := hPsd.coeff_zero_ne_zero hP0
  rw [coeff_add, coeff_X_pow_mul', ite_eq_right (by omega : ¬ (q + 1) / d - τ ≤ 0), add_zero]
  exact hP_c0

private lemma isQuadraticInvolution_of_apply_eq_pow' {E : Type*} [Field E] [Finite E] {q : ℕ}
    (hq : Nat.card E = q ^ 2) {σ : E →+* E} (hσ : ∀ a : E, σ a = a ^ q) :
    Function.Involutive σ := fun a ↦ by
  let _ : Fintype E := Fintype.ofFinite E
  rw [hσ, hσ, ← pow_mul, ← sq, ← hq, Nat.card_eq_fintype_card, FiniteField.pow_card]

private lemma mapReverse_sub_C_mul_X_pow_mul {E : Type*} [Field E] {σ : E →+* E}
    (hσ_invol : Function.Involutive σ) {L : E[X]} (hL0 : L.coeff 0 ≠ 0)
    {τ : ℕ} (hτ : 0 < τ) {lam : E} (hlam_norm : lam * σ lam = 1) :
    (L.mapReverse σ - C lam * X ^ τ * L).mapReverse σ =
      - C (σ lam) * (L.mapReverse σ - C lam * X ^ τ * L) := by
  have hL_ne : L ≠ 0 := fun h0 ↦ hL0 (by simp [h0])
  have hlam_ne : lam ≠ 0 := left_ne_zero_of_mul_eq_one hlam_norm
  set t := L.natDegree
  have hrev_deg : (L.mapReverse σ).natDegree = t :=
    natDegree_mapReverse_of_coeff_zero_ne_zero σ hL0
  have hterm_deg : (C lam * X ^ τ * L).natDegree = τ + t := by
    rw [mul_assoc, natDegree_C_mul hlam_ne, natDegree_X_pow_mul τ hL_ne, add_comm]
  have hlt : (L.mapReverse σ).natDegree < (C lam * X ^ τ * L).natDegree := by omega
  have hdiff_deg : (L.mapReverse σ - C lam * X ^ τ * L).natDegree = τ + t := by
    rw [sub_eq_add_neg, natDegree_add_eq_right_of_natDegree_lt (by simpa using hlt),
      natDegree_neg, hterm_deg]
  have hrev_rev : (L.mapReverse σ).mapReverse σ = L :=
    mapReverse_mapReverse_of_coeff_zero_ne_zero hσ_invol hL0
  ext i
  rw [coeff_mapReverse, hdiff_deg, neg_mul, coeff_neg, coeff_C_mul, coeff_sub]
  by_cases hi : i ≤ τ + t
  · rw [ite_eq_left hi, coeff_sub, map_sub]
    have h1 : σ ((L.mapReverse σ).coeff (τ + t - i)) = (X ^ τ * L).coeff i := by
      rw [coeff_X_pow_mul']
      by_cases hτi : τ ≤ i
      · rw [ite_eq_left hτi]
        have hcoeff := congrArg (fun p : E[X] ↦ p.coeff (i - τ)) hrev_rev
        rw [coeff_mapReverse, hrev_deg, ite_eq_left (by omega : i - τ ≤ t)] at hcoeff
        have hidx : t - (i - τ) = τ + t - i := by omega
        rw [hidx] at hcoeff
        exact hcoeff
      · rw [ite_eq_right hτi,
          coeff_eq_zero_of_natDegree_lt (by omega : (L.mapReverse σ).natDegree < τ + t - i),
          map_zero]
    have h2 : σ ((C lam * X ^ τ * L).coeff (τ + t - i)) =
        σ lam * (L.mapReverse σ).coeff i := by
      rw [mul_assoc, coeff_C_mul, coeff_X_pow_mul', coeff_mapReverse]
      by_cases hit : i ≤ t
      · rw [ite_eq_left (by omega : τ ≤ τ + t - i), ite_eq_left hit, map_mul]
        have hidx : τ + t - i - τ = t - i := by omega
        rw [hidx]
      · rw [ite_eq_right (by omega : ¬ τ ≤ τ + t - i), ite_eq_right hit, mul_zero, map_zero,
          mul_zero]
    rw [h1, h2]
    have hlam_cancel : σ lam * lam = 1 := mul_comm lam (σ lam) ▸ hlam_norm
    calc
      (X ^ τ * L).coeff i - σ lam * (L.mapReverse σ).coeff i
        = - (σ lam * (L.mapReverse σ).coeff i - (σ lam * lam) * (X ^ τ * L).coeff i) := by
            rw [hlam_cancel]; ring
      _ = - (σ lam * ((L.mapReverse σ).coeff i - (C lam * X ^ τ * L).coeff i)) := by
            rw [mul_assoc (C lam), coeff_C_mul]; ring
  · rw [ite_eq_right hi, coeff_eq_zero_of_natDegree_lt (by rw [hdiff_deg]; omega), mul_zero,
      neg_zero]

private lemma mapReverse_C_sub_X_pow_of_mul_map_eq_one {E : Type*} [Field E] {σ : E →+* E}
    {m : ℕ} {c : E} (hc : c * σ c = 1) :
    (C c - X ^ m : E[X]).mapReverse σ = - C (σ c) * (C c - X ^ m) := by
  have h1 : C c - X ^ m = -(X ^ m - C c) := by ring
  have h2 : (X ^ m - C c : E[X]).mapReverse σ = 1 - C (σ c) * X ^ m := by
    rw [mapReverse_def, Polynomial.map_sub, Polynomial.map_pow, map_X, map_C]
    ext i
    simp only [coeff_reverse, natDegree_X_pow_sub_C, coeff_sub, Polynomial.coeff_one,
      coeff_C_mul, coeff_X_pow, coeff_C]
    by_cases hi0 : i = 0
    · subst hi0; simp [eq_comm]
    · by_cases him : i = m
      · subst him; simp [eq_comm]
      · by_cases hle : i ≤ m
        · rw [revAt_le hle, ite_eq_right (by omega : m - i ≠ m),
            ite_eq_right (by omega : m - i ≠ 0), ite_eq_right hi0, ite_eq_right him,
            sub_zero, mul_zero, sub_zero]
        · have hrev : revAt m i = i := ite_eq_right hle
          simp [hrev, hi0, him]
  rw [h1, mapReverse_def, Polynomial.map_neg, reverse_neg, ← mapReverse_def, h2]
  have hC_id : C (σ c) * C c = 1 := by rw [← C_mul, mul_comm (σ c) c, hc, C_1]
  rw [← hC_id]
  ring

private lemma lemma21_div_decomp_aux {E : Type*} [Field E] [Finite E] {q d : ℕ}
    (hq : Nat.card E = q ^ 2) (hd : d ∣ q + 1) {ε : E} (hε : IsPrimitiveRoot ε d)
    {σ : E →+* E} (hσ : ∀ a : E, σ a = a ^ q)
    {k : ZMod d} {L : E[X]} (hL0 : L.coeff 0 ≠ 0)
    {t τ : ℕ} (ht_eq : L.natDegree = t) (ht_lt : t < (q + 1) / d)
    (hτ_pos : 0 < τ) (hτ_lt : τ < (q + 1) / d)
    {lam : E} (hlam : lam ^ (q + 1) = 1)
    (hdvd : (X ^ ((q + 1) / d) - C (ε ^ k.val)) ∣ (L.mapReverse σ - C lam * X ^ τ * L)) :
    (q + 1) / d - t ≤ τ ∧ τ ≤ t ∧
      ∃ P Q : E[X], P ≠ 0 ∧ Q ≠ 0 ∧ L = P + X ^ ((q + 1) / d - τ) * Q ∧
        P.natDegree = t - τ ∧ P.mapReverse σ = C lam * P ∧
        Q.natDegree = τ + t - (q + 1) / d ∧ Q.mapReverse σ = C (lam * ε ^ k.val) * Q := by
  set m := (q + 1) / d
  have hσ_invol : Function.Involutive σ := isQuadraticInvolution_of_apply_eq_pow' hq hσ
  have hd_pos : 0 < d := Nat.pos_of_dvd_of_pos hd (Nat.succ_pos q)
  have hmd : m * d = q + 1 := Nat.div_mul_cancel hd
  have hL_ne : L ≠ 0 := fun h0 ↦ hL0 (by simp [h0])
  have hlam_ne : lam ≠ 0 :=
    fun h0 ↦ by rw [h0, zero_pow (Nat.succ_ne_zero q)] at hlam; exact zero_ne_one hlam
  have hlam_norm : lam * σ lam = 1 := by rw [hσ, mul_comm, ← pow_succ]; exact hlam
  have hεk_pow : (ε ^ k.val) ^ (q + 1) = 1 := by
    rw [← hmd, ← pow_mul, show k.val * (m * d) = d * (k.val * m) by ring, pow_mul,
      hε.pow_eq_one, one_pow]
  have hεk_norm : ε ^ k.val * σ (ε ^ k.val) = 1 := by
    rw [hσ, mul_comm, ← pow_succ]; exact hεk_pow
  set D : E[X] := L.mapReverse σ - C lam * X ^ τ * L
  have hrev_deg : (L.mapReverse σ).natDegree = t :=
    ht_eq ▸ natDegree_mapReverse_of_coeff_zero_ne_zero σ hL0
  have hterm_deg : (C lam * X ^ τ * L).natDegree = τ + t := by
    rw [mul_assoc, natDegree_C_mul hlam_ne, natDegree_X_pow_mul τ hL_ne, ht_eq, add_comm]
  have hD_deg : D.natDegree = τ + t := by
    dsimp only [D]
    rw [sub_eq_add_neg, natDegree_add_eq_right_of_natDegree_lt
      (by rw [natDegree_neg, hrev_deg, hterm_deg]; omega), natDegree_neg, hterm_deg]
  have hD_ne : D ≠ 0 := by
    intro h0
    rw [h0, natDegree_zero] at hD_deg
    omega
  obtain ⟨g₀, hg₀⟩ := hdvd
  let g : E[X] := -g₀
  have hg_eq : D = g * (C (ε ^ k.val) - X ^ m) := by
    dsimp only [g]
    calc
      D = (X ^ m - C (ε ^ k.val)) * g₀ := hg₀
      _ = -g₀ * (C (ε ^ k.val) - X ^ m) := by ring
  have hg_ne : g ≠ 0 := fun h0 ↦ hD_ne (by rw [hg_eq, h0, zero_mul])
  have hfac_deg : (C (ε ^ k.val) - X ^ m : E[X]).natDegree = m := by
    have h1 : C (ε ^ k.val) - X ^ m = -(X ^ m - C (ε ^ k.val)) := by ring
    rw [h1, natDegree_neg, natDegree_X_pow_sub_C]
  have hfac_ne : (C (ε ^ k.val) - X ^ m : E[X]) ≠ 0 := by
    intro h0
    rw [h0, natDegree_zero] at hfac_deg
    omega
  have hg_deg : g.natDegree = τ + t - m := by
    have hdeg := congrArg natDegree hg_eq
    rw [hD_deg, natDegree_mul hg_ne hfac_ne, hfac_deg] at hdeg
    omega
  have hm_le : m ≤ τ + t := by
    have hdeg := congrArg natDegree hg_eq
    rw [hD_deg, natDegree_mul hg_ne hfac_ne, hfac_deg] at hdeg
    omega
  have hg_rev : g.mapReverse σ = C (σ lam * ε ^ k.val) * g := by
    have hD_rev1 := mapReverse_sub_C_mul_X_pow_mul hσ_invol hL0 hτ_pos hlam_norm
    have hD_rev2 : D.mapReverse σ =
        g.mapReverse σ * (- C (σ (ε ^ k.val)) * (C (ε ^ k.val) - X ^ m)) := by
      rw [hg_eq, mapReverse_mul, mapReverse_C_sub_X_pow_of_mul_map_eq_one hεk_norm]
    have hcancel : g.mapReverse σ * (- C (σ (ε ^ k.val))) * (C (ε ^ k.val) - X ^ m) =
        (- C (σ lam) * g) * (C (ε ^ k.val) - X ^ m) := by
      calc
        g.mapReverse σ * (- C (σ (ε ^ k.val))) * (C (ε ^ k.val) - X ^ m)
          = D.mapReverse σ := by rw [hD_rev2]; ring
        _ = - C (σ lam) * D := hD_rev1
        _ = (- C (σ lam) * g) * (C (ε ^ k.val) - X ^ m) := by rw [hg_eq]; ring
    have hmul_eq := mul_right_cancel₀ hfac_ne hcancel
    calc
      g.mapReverse σ = g.mapReverse σ * (- C (σ (ε ^ k.val)) * (- C (ε ^ k.val))) := by
        rw [neg_mul_neg, ← C_mul, mul_comm (σ _) _, hεk_norm, C_1, mul_one]
      _ = (g.mapReverse σ * (- C (σ (ε ^ k.val)))) * (- C (ε ^ k.val)) := by ring
      _ = (- C (σ lam) * g) * (- C (ε ^ k.val)) := by rw [hmul_eq]
      _ = C (σ lam * ε ^ k.val) * g := by rw [C_mul]; ring
  have h29 : L.mapReverse σ - C lam * X ^ τ * L = C lam * g.mapReverse σ - X ^ m * g := by
    calc
      L.mapReverse σ - C lam * X ^ τ * L = D := rfl
      _ = g * (C (ε ^ k.val) - X ^ m) := hg_eq
      _ = C (lam * (σ lam * ε ^ k.val)) * g - X ^ m * g := by
          rw [← mul_assoc lam, hlam_norm, one_mul]; ring
      _ = C lam * (C (σ lam * ε ^ k.val) * g) - X ^ m * g := by rw [C_mul, mul_assoc]
      _ = C lam * g.mapReverse σ - X ^ m * g := by rw [← hg_rev]
  have hgrev_deg_le : (g.mapReverse σ).natDegree ≤ τ + t - m :=
    (natDegree_mapReverse_le σ g).trans (le_of_eq hg_deg)
  have hτ_le_t : τ ≤ t := by
    by_contra hgt
    have hc := congrArg (fun p : E[X] ↦ p.coeff τ) h29
    rw [coeff_sub, coeff_sub, mul_assoc, coeff_C_mul, coeff_X_pow_mul', ite_eq_left le_rfl,
      Nat.sub_self, coeff_eq_zero_of_natDegree_lt (by omega : (L.mapReverse σ).natDegree < τ),
      coeff_C_mul, coeff_eq_zero_of_natDegree_lt (by omega : (g.mapReverse σ).natDegree < τ),
      coeff_X_pow_mul', ite_eq_right (by omega : ¬ m ≤ τ)] at hc
    have h0 : lam * L.coeff 0 = 0 := by linear_combination -hc
    exact hL0 ((mul_eq_zero.mp h0).resolve_left hlam_ne)
  refine ⟨by omega, hτ_le_t, ?_⟩
  let P : E[X] := ∑ i ∈ Finset.range (t - τ + 1), monomial i (L.coeff i)
  let Q : E[X] := C (σ lam) * g
  have hσlam_ne : σ lam ≠ 0 :=
    fun h0 ↦ by rw [h0, mul_zero] at hlam_norm; exact zero_ne_one hlam_norm
  have hP_coeff (j : ℕ) : P.coeff j = if j ≤ t - τ then L.coeff j else 0 := by
    simp only [P, coeff_finset_sum, coeff_monomial, Finsupp.single_apply]
    by_cases hj : j ≤ t - τ
    · rw [ite_eq_left hj, Finset.sum_eq_single j]
      · simp
      · intro i _ hne
        simp [hne]
      · intro hmem; exact (hmem (Finset.mem_range.mpr (by omega))).elim
    · rw [ite_eq_right hj]
      refine Finset.sum_eq_zero fun i hi ↦ ?_
      have hi_lt := Finset.mem_range.mp hi
      simp [show i ≠ j by omega]
  have hL_mid (j : ℕ) (hj1 : t - τ < j) (hj2 : j < m - τ) : L.coeff j = 0 := by
    have hc := congrArg (fun p : E[X] ↦ p.coeff (τ + j)) h29
    rw [coeff_sub, coeff_sub, mul_assoc, coeff_C_mul, coeff_X_pow_mul',
      ite_eq_left (Nat.le_add_right τ j), Nat.add_sub_cancel_left,
      coeff_eq_zero_of_natDegree_lt (by omega : (L.mapReverse σ).natDegree < τ + j),
      coeff_C_mul, coeff_eq_zero_of_natDegree_lt (by omega : (g.mapReverse σ).natDegree < τ + j),
      coeff_X_pow_mul', ite_eq_right (by omega : ¬ m ≤ τ + j)] at hc
    have h0 : lam * L.coeff j = 0 := by linear_combination -hc
    exact (mul_eq_zero.mp h0).resolve_left hlam_ne
  have hL_hi (r : ℕ) : L.coeff (m - τ + r) = Q.coeff r := by
    dsimp only [Q]
    rw [coeff_C_mul]
    have hc := congrArg (fun p : E[X] ↦ p.coeff (m + r)) h29
    rw [coeff_sub, coeff_sub, mul_assoc, coeff_C_mul, coeff_X_pow_mul',
      ite_eq_left (by omega : τ ≤ m + r),
      coeff_eq_zero_of_natDegree_lt (by omega : (L.mapReverse σ).natDegree < m + r),
      coeff_C_mul, coeff_eq_zero_of_natDegree_lt (by omega : (g.mapReverse σ).natDegree < m + r),
      coeff_X_pow_mul', ite_eq_left (Nat.le_add_right m r), Nat.add_sub_cancel_left] at hc
    have hidx : m + r - τ = m - τ + r := by omega
    rw [hidx] at hc
    have hlam_eq : lam * L.coeff (m - τ + r) = g.coeff r := by linear_combination -hc
    calc
      L.coeff (m - τ + r) = (σ lam * lam) * L.coeff (m - τ + r) := by
        rw [mul_comm (σ lam) lam, hlam_norm, one_mul]
      _ = σ lam * (lam * L.coeff (m - τ + r)) := by ring
      _ = σ lam * g.coeff r := by rw [hlam_eq]
  have hL_decomp : L = P + X ^ (m - τ) * Q := by
    ext n
    rw [coeff_add, coeff_X_pow_mul', hP_coeff]
    by_cases hn1 : n ≤ t - τ
    · rw [ite_eq_left hn1, ite_eq_right (by omega : ¬ m - τ ≤ n), add_zero]
    · rw [ite_eq_right hn1, zero_add]
      by_cases hn2 : m - τ ≤ n
      · rw [ite_eq_left hn2, ← hL_hi (n - (m - τ))]
        congr 1
        omega
      · rw [ite_eq_right hn2]
        exact hL_mid n (by omega) (by omega)
  have hP_ne : P ≠ 0 := by
    intro h0
    have hc0 := congrArg (fun p : E[X] ↦ p.coeff 0) h0
    rw [hP_coeff 0, ite_eq_left (Nat.zero_le _), coeff_zero] at hc0
    exact hL0 hc0
  have hQ_ne : Q ≠ 0 := mul_ne_zero (C_ne_zero.mpr hσlam_ne) hg_ne
  have hQ_deg : Q.natDegree = τ + t - m := by
    dsimp only [Q]
    rw [natDegree_C_mul hσlam_ne, hg_deg]
  have hQ_rev : Q.mapReverse σ = C (lam * ε ^ k.val) * Q := by
    have hc1 : C lam * C (σ lam * ε ^ k.val) = C (lam * ε ^ k.val) * C (σ lam) := by
      rw [← C_mul, ← C_mul]
      congr 1
      ring
    dsimp only [Q]
    rw [mapReverse_C_mul σ hσlam_ne, hσ_invol lam, hg_rev, ← mul_assoc, hc1, mul_assoc]
  have hP_top : L.coeff (t - τ) ≠ 0 := by
    have hc := congrArg (fun p : E[X] ↦ p.coeff τ) h29
    rw [coeff_sub, coeff_sub, mul_assoc, coeff_C_mul, coeff_X_pow_mul', ite_eq_left le_rfl,
      Nat.sub_self, coeff_mapReverse, ht_eq, ite_eq_left hτ_le_t,
      coeff_C_mul, coeff_eq_zero_of_natDegree_lt (by omega : (g.mapReverse σ).natDegree < τ),
      coeff_X_pow_mul', ite_eq_right (by omega : ¬ m ≤ τ)] at hc
    have hσ_eq : σ (L.coeff (t - τ)) = lam * L.coeff 0 := by linear_combination hc
    intro h0
    rw [h0, map_zero] at hσ_eq
    exact mul_ne_zero hlam_ne hL0 hσ_eq.symm
  have hP_deg : P.natDegree = t - τ := by
    refine le_antisymm ?_ (le_natDegree_of_ne_zero ?_)
    · rw [natDegree_le_iff_coeff_eq_zero]
      intro j hj
      rw [hP_coeff, ite_eq_right (by omega)]
    · rw [hP_coeff, ite_eq_left le_rfl]
      exact hP_top
  have hP_rev : P.mapReverse σ = C lam * P := by
    ext i
    rw [coeff_mapReverse, hP_deg, coeff_C_mul, hP_coeff i]
    by_cases hi : i ≤ t - τ
    · rw [ite_eq_left hi, ite_eq_left hi, hP_coeff, ite_eq_left (Nat.sub_le _ _)]
      have hc := congrArg (fun p : E[X] ↦ p.coeff (τ + i)) h29
      rw [coeff_sub, coeff_sub, mul_assoc, coeff_C_mul, coeff_X_pow_mul',
        ite_eq_left (Nat.le_add_right τ i), Nat.add_sub_cancel_left,
        coeff_mapReverse, ht_eq, ite_eq_left (by omega : τ + i ≤ t),
        coeff_C_mul, coeff_eq_zero_of_natDegree_lt (by omega : (g.mapReverse σ).natDegree < τ + i),
        coeff_X_pow_mul', ite_eq_right (by omega : ¬ m ≤ τ + i)] at hc
      have hidx : t - (τ + i) = t - τ - i := by omega
      rw [hidx] at hc
      linear_combination hc
    · rw [ite_eq_right hi, ite_eq_right hi, mul_zero]
  exact ⟨P, Q, hP_ne, hQ_ne, hL_decomp, hP_deg, hP_rev, hQ_deg, hQ_rev⟩

/-- **Lemma 2.1 (i)**: if $L(0) \neq 0$, $t = \deg L < (q + 1) / d$, $L$ has no root in $A_k$,
$0 \le \tau < (q + 1) / d$, $\lambda \in \mu_{q + 1}(E)$, and $\tilde{L}(x) / L(x) = \lambda x^\tau$
for all $x \in A_k$, then $\tau = 0$ or $(q + 1) / d - t \le \tau \le t$. -/
theorem coset_mapReverse_div_eq_monomial_tau_range
    {E : Type*} [Field E] [Finite E] {q d : ℕ} (hq : Nat.card E = q ^ 2)
    (hd : d ∣ q + 1) {ε : E} (hε : IsPrimitiveRoot ε d)
    {σ : E →+* E} (hσ : ∀ a : E, σ a = a ^ q)
    {k : ZMod d} {L : E[X]} (hL0 : L.coeff 0 ≠ 0)
    {t τ : ℕ} (ht_eq : L.natDegree = t) (ht_lt : t < (q + 1) / d)
    (hL_ne : ∀ x ∈ cosetOfUnity (q + 1) d ε k, L.eval x ≠ 0)
    (hτ_lt : τ < (q + 1) / d) {lam : E} (hlam : lam ^ (q + 1) = 1)
    (heval : ∀ x ∈ cosetOfUnity (q + 1) d ε k,
      (L.mapReverse σ).eval x / L.eval x = lam * x ^ τ) :
    τ = 0 ∨ ((q + 1) / d - t ≤ τ ∧ τ ≤ t) := by
  rcases eq_or_ne τ 0 with rfl | hτ_pos
  · exact Or.inl rfl
  · right
    have hdvd_mem : (X ^ ((q + 1) / d) - C (ε ^ k.val)) ∣
        (L.mapReverse σ - C lam * X ^ τ * L) := by
      rw [X_pow_sub_C_dvd_iff_forall_mem_cosetOfUnity
        (add_one_dvd_natCard_sub_one_of_natCard_eq_sq hq) hd hε k]
      intro x hx
      have hev := heval x hx
      rw [div_eq_iff (hL_ne x hx)] at hev
      simp only [eval_sub, eval_mul, eval_C, eval_pow, eval_X]
      linear_combination hev
    obtain ⟨hlo, hhi, _⟩ := lemma21_div_decomp_aux hq hd hε hσ hL0 ht_eq ht_lt
      (Nat.pos_of_ne_zero hτ_pos) hτ_lt hlam hdvd_mem
    exact ⟨hlo, hhi⟩

/-- **Lemma 2.1 (ii)**: when $\tau = 0$ and $\deg L < (q + 1) / d$ with $L$ nonvanishing on
$A_k$, $\tilde{L}(x) / L(x) = \lambda$ holds on $A_k$ if and only if $\tilde{L} = \lambda L$. -/
theorem coset_mapReverse_div_eq_monomial_zero_iff
    {E : Type*} [Field E] [Finite E] {q d : ℕ} (hq : Nat.card E = q ^ 2)
    (hd : d ∣ q + 1) {ε : E} (hε : IsPrimitiveRoot ε d)
    (σ : E →+* E) {k : ZMod d} {L : E[X]}
    (ht_lt : L.natDegree < (q + 1) / d)
    (hL_ne : ∀ x ∈ cosetOfUnity (q + 1) d ε k, L.eval x ≠ 0)
    (lam : E) :
    (∀ x ∈ cosetOfUnity (q + 1) d ε k,
      (L.mapReverse σ).eval x / L.eval x = lam) ↔
      L.mapReverse σ = C lam * L := by
  refine ⟨fun heval ↦ ?_, fun hrev x hx ↦ ?_⟩
  · have hdvd : (X ^ ((q + 1) / d) - C (ε ^ k.val)) ∣ (L.mapReverse σ - C lam * L) := by
      rw [X_pow_sub_C_dvd_iff_forall_mem_cosetOfUnity
        (add_one_dvd_natCard_sub_one_of_natCard_eq_sq hq) hd hε k]
      intro x hx
      have hev := heval x hx
      rw [div_eq_iff (hL_ne x hx)] at hev
      simp only [eval_sub, eval_mul, eval_C]
      linear_combination hev
    by_contra hne
    have hdiff_ne : L.mapReverse σ - C lam * L ≠ 0 := sub_ne_zero.mpr hne
    have hdeg_le : (L.mapReverse σ - C lam * L).natDegree ≤ L.natDegree := by
      refine (natDegree_sub_le _ _).trans (max_le (natDegree_mapReverse_le σ L) ?_)
      exact (natDegree_C_mul_le lam L)
    have hdvd_deg := natDegree_le_of_dvd hdvd hdiff_ne
    rw [natDegree_X_pow_sub_C] at hdvd_deg
    omega
  · rw [div_eq_iff (hL_ne x hx)]
    have hev := congrArg (eval x) hrev
    simpa [eval_mul, eval_C] using hev

/-- **Lemma 2.1 (iii)**: when $(q + 1) / d - t \le \tau \le t < (q + 1) / d$ with $L(0) \neq 0$
and $L$ nonvanishing on $A_k$, $\tilde{L}(x) / L(x) = \lambda x^\tau$ holds on $A_k$ if and only
if $L = P + X^{(q + 1) / d - \tau} Q$ with $\deg P = t - \tau$, $\tilde{P} = \lambda P$,
$\deg Q = \tau + t - (q + 1) / d$, and $\tilde{Q} = \lambda \varepsilon^k Q$. -/
theorem coset_mapReverse_div_eq_monomial_pos_iff
    {E : Type*} [Field E] [Finite E] {q d : ℕ} (hq : Nat.card E = q ^ 2)
    (hd : d ∣ q + 1) {ε : E} (hε : IsPrimitiveRoot ε d)
    {σ : E →+* E} (hσ : ∀ a : E, σ a = a ^ q)
    {k : ZMod d} {L : E[X]} (hL0 : L.coeff 0 ≠ 0)
    {t τ : ℕ} (ht_eq : L.natDegree = t) (ht_lt : t < (q + 1) / d)
    (hτ_lo : (q + 1) / d - t ≤ τ) (hτ_hi : τ ≤ t)
    (hL_ne : ∀ x ∈ cosetOfUnity (q + 1) d ε k, L.eval x ≠ 0)
    {lam : E} (hlam : lam ^ (q + 1) = 1) :
    (∀ x ∈ cosetOfUnity (q + 1) d ε k,
      (L.mapReverse σ).eval x / L.eval x = lam * x ^ τ) ↔
      ∃ P Q : E[X], P ≠ 0 ∧ Q ≠ 0 ∧ L = P + X ^ ((q + 1) / d - τ) * Q ∧
        P.natDegree = t - τ ∧ P.mapReverse σ = C lam * P ∧
        Q.natDegree = τ + t - (q + 1) / d ∧ Q.mapReverse σ = C (lam * ε ^ k.val) * Q := by
  have hτ_pos : 0 < τ := by omega
  have hτ_lt : τ < (q + 1) / d := by omega
  have hτ_le : τ ≤ (q + 1) / d := Nat.le_of_lt hτ_lt
  refine ⟨fun heval ↦ ?_, fun ⟨P, Q, hP0, hQ0, hL_decomp, hPdeg, hPrev, hQdeg, hQrev⟩ x hx ↦ ?_⟩
  · have hdvd_mem : (X ^ ((q + 1) / d) - C (ε ^ k.val)) ∣
        (L.mapReverse σ - C lam * X ^ τ * L) := by
      rw [X_pow_sub_C_dvd_iff_forall_mem_cosetOfUnity
        (add_one_dvd_natCard_sub_one_of_natCard_eq_sq hq) hd hε k]
      intro x hx
      have hev := heval x hx
      rw [div_eq_iff (hL_ne x hx)] at hev
      simp only [eval_sub, eval_mul, eval_C, eval_pow, eval_X]
      linear_combination hev
    exact (lemma21_div_decomp_aux hq hd hε hσ hL0 ht_eq ht_lt hτ_pos hτ_lt hlam hdvd_mem).2.2
  · have hdvd : q + 1 ∣ Nat.card E - 1 := add_one_dvd_natCard_sub_one_of_natCard_eq_sq hq
    have hx0 : x ≠ 0 := fun h0 ↦ zero_notMem_pow_eq_one hdvd (h0 ▸ hx.1)
    have hx_norm : x * σ x = 1 := by rw [hσ, mul_comm, ← pow_succ]; exact hx.1
    have hσx : σ x = x⁻¹ := eq_inv_of_mul_eq_one_right hx_norm
    have hP_rev_eval := congrArg (eval x) hPrev
    rw [eval_mapReverse_of_mul_map_eq_one σ P hx_norm, hPdeg, eval_mul, eval_C] at hP_rev_eval
    have hQ_rev_eval := congrArg (eval x) hQrev
    rw [eval_mapReverse_of_mul_map_eq_one σ Q hx_norm, hQdeg, eval_mul, eval_C] at hQ_rev_eval
    have hL_rev_eval := eval_mapReverse_of_mul_map_eq_one σ L hx_norm
    rw [ht_eq] at hL_rev_eval
    have hexp1 : x ^ t * σ (P.eval x) = lam * x ^ τ * P.eval x := by
      calc
        x ^ t * σ (P.eval x) = x ^ τ * (x ^ (t - τ) * σ (P.eval x)) := by
          rw [← mul_assoc, ← pow_add, show τ + (t - τ) = t by omega]
        _ = x ^ τ * (lam * P.eval x) := by rw [hP_rev_eval]
        _ = lam * x ^ τ * P.eval x := by ring
    have hexp2 : x ^ t * ((x⁻¹) ^ ((q + 1) / d - τ) * σ (Q.eval x)) =
        lam * x ^ τ * (x ^ ((q + 1) / d - τ) * Q.eval x) := by
      have hinv_pow (n : ℕ) : (x⁻¹) ^ n = x ^ (-(n : ℤ)) := by
        rw [inv_pow, ← zpow_natCast, zpow_neg]
      have hpow_id : x ^ t * (x⁻¹) ^ ((q + 1) / d - τ) = x ^ (τ + t - (q + 1) / d) := by
        rw [← zpow_natCast x t, hinv_pow ((q + 1) / d - τ),
          ← zpow_natCast x (τ + t - (q + 1) / d), ← zpow_add₀ hx0]
        congr 1
        omega
      calc
        x ^ t * ((x⁻¹) ^ ((q + 1) / d - τ) * σ (Q.eval x))
          = (x ^ t * (x⁻¹) ^ ((q + 1) / d - τ)) * σ (Q.eval x) := by ring
        _ = x ^ (τ + t - (q + 1) / d) * σ (Q.eval x) := by rw [hpow_id]
        _ = lam * ε ^ k.val * Q.eval x := hQ_rev_eval
        _ = lam * x ^ ((q + 1) / d) * Q.eval x := by rw [hx.2]
        _ = lam * x ^ τ * (x ^ ((q + 1) / d - τ) * Q.eval x) := by
          calc
            lam * x ^ ((q + 1) / d) * Q.eval x
              = lam * x ^ (τ + ((q + 1) / d - τ)) * Q.eval x := by
              conv_lhs => rw [show (q + 1) / d = τ + ((q + 1) / d - τ) by omega]
            _ = lam * x ^ τ * (x ^ ((q + 1) / d - τ) * Q.eval x) := by rw [pow_add]; ring
    rw [div_eq_iff (hL_ne x hx), hL_rev_eval, hL_decomp, eval_add, eval_mul, eval_pow, eval_X,
      map_add, map_mul, map_pow, hσx, mul_add, hexp1, hexp2, mul_add]

end CosetPolyClassAndLemma21

/-! ### 3. Main Characterization (Theorem 2.3), Algorithm 2.4, and Remark 2.5 -/

section MainTheoremAndAlgorithm

private lemma coeff_zero_ne_zero_of_mapReverse_eq_C_mul {E : Type*} [Field E] {σ : E →+* E}
    {P : E[X]} (hP : P ≠ 0) {c : E} (hc : c ≠ 0) (hrev : P.mapReverse σ = C c * P) :
    P.coeff 0 ≠ 0 := by
  intro h0
  have h1 := congrArg (fun p : E[X] ↦ p.coeff P.natDegree) hrev
  rw [coeff_mapReverse, ite_eq_left le_rfl, Nat.sub_self, h0, map_zero, coeff_C_mul] at h1
  exact mul_ne_zero hc (leadingCoeff_ne_zero.mpr hP) h1.symm

private lemma cosetPolyClass_props {E : Type*} [Field E] [Finite E] {q d : ℕ}
    (hq : Nat.card E = q ^ 2) (hd : d ∣ q + 1) {ε : E} (hε : IsPrimitiveRoot ε d)
    {σ : E →+* E} (hσ : ∀ a : E, σ a = a ^ q)
    {k : ZMod d} {t τ : ℕ} (ht_lt : t < (q + 1) / d)
    {lam : E} (hlam : lam ^ (q + 1) = 1) {L : E[X]}
    (hL : L ∈ cosetPolyClass q d ε σ k t τ lam) :
    L ≠ 0 ∧ L.natDegree = t ∧
      IsCoprime L (X ^ ((q + 1) / d) - C (ε ^ k.val)) ∧
      (∀ x ∈ cosetOfUnity (q + 1) d ε k, L.eval x ≠ 0) ∧
      (∀ x ∈ cosetOfUnity (q + 1) d ε k,
        (L.mapReverse σ).eval x / L.eval x = lam * x ^ τ) := by
  have hdvd : q + 1 ∣ Nat.card E - 1 := add_one_dvd_natCard_sub_one_of_natCard_eq_sq hq
  have hlam_ne : lam ≠ 0 := fun h0 ↦ zero_notMem_pow_eq_one hdvd (h0 ▸ hlam)
  rcases hL with ⟨hτ_lt, hτ_range, hL_body⟩
  by_cases hτ0 : τ = 0
  · subst hτ0
    rw [ite_eq_left rfl] at hL_body
    rcases hL_body with ⟨hL_ne, hL_deg, hL_rev, hL_cop⟩
    have hL_eval_ne : ∀ x ∈ cosetOfUnity (q + 1) d ε k, L.eval x ≠ 0 :=
      (isCoprime_X_pow_sub_C_iff_forall_mem_cosetOfUnity hdvd hd hε k).mp hL_cop
    refine ⟨hL_ne, hL_deg, hL_cop, hL_eval_ne, fun x hx ↦ ?_⟩
    rw [pow_zero, mul_one]
    exact (coset_mapReverse_div_eq_monomial_zero_iff hq hd hε σ (hL_deg ▸ ht_lt)
      hL_eval_ne lam).mpr hL_rev x hx
  · rw [ite_eq_right hτ0] at hL_body
    have hτ_bounds : (q + 1) / d - t ≤ τ ∧ τ ≤ t := hτ_range.resolve_left hτ0
    obtain ⟨hL_ne, hL_deg⟩ :=
      natDegree_of_mem_cosetPolyClassPos ht_lt hτ_bounds.1 hτ_bounds.2 hL_body
    rcases hL_body with ⟨hL_cop, P, Q, hP0, hQ0, hL_decomp, hPdeg, hP_rev, hQdeg, hQ_rev⟩
    have hL_eval_ne : ∀ x ∈ cosetOfUnity (q + 1) d ε k, L.eval x ≠ 0 :=
      (isCoprime_X_pow_sub_C_iff_forall_mem_cosetOfUnity hdvd hd hε k).mp hL_cop
    have hP0_coeff : P.coeff 0 ≠ 0 := coeff_zero_ne_zero_of_mapReverse_eq_C_mul hP0 hlam_ne hP_rev
    have hL0 : L.coeff 0 ≠ 0 := by
      rw [hL_decomp, coeff_add, coeff_X_pow_mul', ite_eq_right (by omega : ¬ (q + 1) / d - τ ≤ 0),
        add_zero]
      exact hP0_coeff
    refine ⟨hL_ne, hL_deg, hL_cop, hL_eval_ne, ?_⟩
    exact (coset_mapReverse_div_eq_monomial_pos_iff hq hd hε hσ hL0 hL_deg ht_lt
      hτ_bounds.1 hτ_bounds.2 hL_eval_ne hlam).mpr
      ⟨P, Q, hP0, hQ0, hL_decomp, hPdeg, hP_rev, hQdeg, hQ_rev⟩

private lemma poly_eq_X_pow_natTrailingDegree_mul {E : Type*} [Field E] {p : E[X]} (hp : p ≠ 0) :
    ∃ L : E[X], L ≠ 0 ∧ L.coeff 0 ≠ 0 ∧ p = X ^ p.natTrailingDegree * L := by
  set s := p.natTrailingDegree
  let L : E[X] := ∑ i ∈ range (p.natDegree - s + 1), monomial i (p.coeff (s + i))
  have hL_coeff (i : ℕ) : L.coeff i = if i ≤ p.natDegree - s then p.coeff (s + i) else 0 := by
    simp only [L, coeff_finset_sum, coeff_monomial, Finsupp.single_apply]
    by_cases hi : i ≤ p.natDegree - s
    · rw [ite_eq_left hi, Finset.sum_eq_single i]
      · simp
      · intro j _ hji
        exact ite_eq_right hji
      · intro hmem
        exact (hmem (mem_range.mpr (by omega))).elim
    · rw [ite_eq_right hi]
      refine Finset.sum_eq_zero fun j hj ↦ ?_
      rw [mem_range] at hj
      exact ite_eq_right (by omega : j ≠ i)
  have hL0 : L.coeff 0 ≠ 0 := by
    rw [hL_coeff, ite_eq_left (Nat.zero_le _), add_zero]
    exact mem_support_iff.mp (p.natTrailingDegree_mem_support_of_ne_zero hp)
  have hL_ne : L ≠ 0 := fun h0 ↦ hL0 (by rw [h0, coeff_zero])
  have hp_eq : p = X ^ s * L := by
    ext n
    rw [coeff_X_pow_mul']
    by_cases hsn : s ≤ n
    · rw [ite_eq_left hsn, hL_coeff]
      by_cases hnd : n - s ≤ p.natDegree - s
      · rw [ite_eq_left hnd, show s + (n - s) = n by omega]
      · have hs_le : s ≤ p.natDegree := p.natTrailingDegree_le_natDegree
        rw [ite_eq_right hnd, coeff_eq_zero_of_natDegree_lt (by omega)]
    · rw [ite_eq_right hsn]
      by_contra hne
      have hle := p.natTrailingDegree_le_of_mem_supp n (mem_support_iff.mpr hne)
      omega
  exact ⟨L, hL_ne, hL0, hp_eq⟩

/-- **Theorem 2.3**: let $h(X) = \sum_{i, j} a_{ij} X^{i + j (q + 1) / d}$ and $C_k(X) = \sum_i
M_{ik} X^i$. Then $X^r h(X^{q - 1})$ is a permutation polynomial of $E$ such that
$x^r h(x)^{q - 1}$ induces a monomial function on every coset $A_k$ if and only if:
(i) for each $k \in \mathbb{Z} / d\mathbb{Z}$, $C_k = X^{s_k} L_k$ with $s_k + t_k < (q + 1) / d$,
$\lambda_k \in A_{\pi(k)}$, and $L_k \in \mathcal{L}_k(t_k, \tau_k; \lambda_k)$;
(ii) $\gcd(r, q - 1) = 1$ and $\gcd(e_k, (q + 1) / d) = 1$ for $e_k = r - 2 s_k - t_k + \tau_k$;
(iii) $k \mapsto \pi(k) + e_k k$ permutes $\mathbb{Z} / d\mathbb{Z}$. -/
theorem isPermutation_cosetIndexPoly_iff
    {E : Type*} [Field E] [Finite E] {q d : ℕ} (hq : Nat.card E = q ^ 2)
    (hd : d ∣ q + 1) {ε : E} (hε : IsPrimitiveRoot ε d)
    {σ : E →+* E} (hσ : ∀ a : E, σ a = a ^ q)
    {r : ℕ} (hr : 0 < r) (A : Matrix (Fin ((q + 1) / d)) (Fin d) E) :
    ((X ^ r * (cosetIndexPoly q d A).comp (X ^ (q - 1))).IsPermutation ∧
      ∀ k : ZMod d, ∃ (e_k : ℤ) (lam_k : E), ∀ x ∈ cosetOfUnity (q + 1) d ε k,
        x ^ r * ((cosetIndexPoly q d A).eval x) ^ (q - 1) = lam_k * x ^ e_k) ↔
      (∃ (s t τ : ZMod d → ℕ) (π : ZMod d → ZMod d) (lam : ZMod d → E) (L : ZMod d → E[X]),
        (∀ k : ZMod d,
          s k + t k < (q + 1) / d ∧
          lam k ∈ cosetOfUnity (q + 1) d ε (π k) ∧
          L k ∈ cosetPolyClass q d ε σ k (t k) (τ k) (lam k) ∧
          cosetColPoly q d ε A ⟨k.val, val_lt_of_dvd_add_one hd k⟩ = X ^ s k * L k) ∧
        Nat.Coprime r (q - 1) ∧
        (∀ k : ZMod d,
          Int.gcd ((r : ℤ) - 2 * (s k : ℤ) - (t k : ℤ) + (τ k : ℤ)) ((q + 1) / d) = 1) ∧
        Function.Bijective
          (fun k : ZMod d ↦
            π k + (((r : ℤ) - 2 * (s k : ℤ) - (t k : ℤ) + (τ k : ℤ) : ℤ) : ZMod d) * k)) := by
  have hq2 : 2 ≤ q := two_le_of_natCard_eq_sq hq
  have hdvd : q + 1 ∣ Nat.card E - 1 := add_one_dvd_natCard_sub_one_of_natCard_eq_sq hq
  have hd_pos : 0 < d := Nat.pos_of_dvd_of_pos hd (Nat.succ_pos q)
  have hmd : (q + 1) / d * d = q + 1 := Nat.div_mul_cancel hd
  have hm_pos : 0 < (q + 1) / d :=
    Nat.pos_of_ne_zero fun hm0 ↦ by rw [hm0, zero_mul] at hmd; omega
  refine ⟨fun ⟨hperm, hmon⟩ ↦ ?_, fun ⟨s, t, τ, π, lam, L, hdata, hcop_r, hcop_e, hbij⟩ ↦ ?_⟩
  · obtain ⟨hcop_r, hbij_mu⟩ :=
      (isPermutation_X_pow_mul_comp_X_pow_sub_one_iff hq hr (cosetIndexPoly q d A)).mp hperm
    have hcoset_ne (k : ZMod d) : (cosetOfUnity (q + 1) d ε k).Nonempty := by
      have hpos : 0 < Nat.card (cosetOfUnity (q + 1) d ε k) := by
        rw [natCard_cosetOfUnity hdvd hd hε k]
        exact hm_pos
      obtain ⟨⟨x, hx⟩⟩ := (Nat.card_pos_iff.mp hpos).1
      exact ⟨x, hx⟩
    have hex_k (k : ZMod d) :
        ∃ (s_k t_k τ_k : ℕ) (π_k : ZMod d) (lam_k : E) (L_k : E[X]),
          s_k + t_k < (q + 1) / d ∧
          lam_k ∈ cosetOfUnity (q + 1) d ε π_k ∧
          L_k ∈ cosetPolyClass q d ε σ k t_k τ_k lam_k ∧
          cosetColPoly q d ε A ⟨k.val, val_lt_of_dvd_add_one hd k⟩ = X ^ s_k * L_k := by
      set C_k := cosetColPoly q d ε A ⟨k.val, val_lt_of_dvd_add_one hd k⟩
      have hCk_eval_ne : ∀ x ∈ cosetOfUnity (q + 1) d ε k, C_k.eval x ≠ 0 := by
        intro x hx h0
        rw [eval_cosetColPoly_eq_eval_cosetIndexPoly hd hx] at h0
        have himg : x ^ r * ((cosetIndexPoly q d A).eval x) ^ (q - 1) ∈ {y : E | y ^ (q + 1) = 1} :=
          hbij_mu.mapsTo hx.1
        rw [h0, zero_pow (by omega : q - 1 ≠ 0), mul_zero] at himg
        exact zero_notMem_pow_eq_one hdvd himg
      have hCk_ne : C_k ≠ 0 := by
        obtain ⟨x₀, hx₀⟩ := hcoset_ne k
        intro h0
        exact hCk_eval_ne x₀ hx₀ (by rw [h0, eval_zero])
      obtain ⟨L_k, hLk_ne, hLk0, hCk_fac⟩ := poly_eq_X_pow_natTrailingDegree_mul hCk_ne
      set s_k := C_k.natTrailingDegree
      set t_k := L_k.natDegree
      have hdeg_sum : s_k + t_k < (q + 1) / d := by
        have hdeg_lt : C_k.natDegree < (q + 1) / d :=
          natDegree_cosetColPoly_lt hm_pos ε A ⟨k.val, val_lt_of_dvd_add_one hd k⟩
        rw [hCk_fac, natDegree_X_pow_mul s_k hLk_ne] at hdeg_lt
        omega
      have hLk_eval_ne : ∀ x ∈ cosetOfUnity (q + 1) d ε k, L_k.eval x ≠ 0 := by
        intro x hx h0
        have h1 := hCk_eval_ne x hx
        rw [hCk_fac, eval_mul, h0, mul_zero] at h1
        exact h1 rfl
      have hLk_cop : IsCoprime L_k (X ^ ((q + 1) / d) - C (ε ^ k.val)) :=
        (isCoprime_X_pow_sub_C_iff_forall_mem_cosetOfUnity hdvd hd hε k).mpr hLk_eval_ne
      obtain ⟨e₀, lam₀, he₀⟩ := hmon k
      obtain ⟨x₀, hx₀⟩ := hcoset_ne k
      have hx₀_ne : x₀ ≠ 0 := fun h0 ↦ zero_notMem_pow_eq_one hdvd (h0 ▸ hx₀.1)
      have hlam₀_pow : lam₀ ^ (q + 1) = 1 := by
        have himg :
            (x₀ ^ r * ((cosetIndexPoly q d A).eval x₀) ^ (q - 1)) ^ (q + 1) = 1 :=
          hbij_mu.mapsTo hx₀.1
        rw [he₀ x₀ hx₀, mul_pow, ← zpow_natCast (x₀ ^ e₀) (q + 1), ← zpow_mul, mul_comm e₀,
          zpow_mul, zpow_natCast, hx₀.1, one_zpow, mul_one] at himg
        exact himg
      set δ : ℤ := e₀ - ((r : ℤ) - 2 * (s_k : ℤ) - (t_k : ℤ))
      have hm_zpos : (0 : ℤ) < (((q + 1) / d : ℕ) : ℤ) := Int.natCast_pos.mpr hm_pos
      have hrem_nonneg : 0 ≤ δ % (((q + 1) / d : ℕ) : ℤ) := Int.emod_nonneg δ hm_zpos.ne'
      have hrem_lt : δ % (((q + 1) / d : ℕ) : ℤ) < (((q + 1) / d : ℕ) : ℤ) :=
        Int.emod_lt_of_pos δ hm_zpos
      set τ_k : ℕ := (δ % (((q + 1) / d : ℕ) : ℤ)).toNat
      have hτ_cast : (τ_k : ℤ) = δ % (((q + 1) / d : ℕ) : ℤ) := Int.toNat_of_nonneg hrem_nonneg
      have hτ_lt : τ_k < (q + 1) / d := by omega
      set lam_k : E := lam₀ * (ε ^ k.val) ^ (δ / (((q + 1) / d : ℕ) : ℤ))
      have hεk_pow : (ε ^ k.val) ^ (q + 1) = 1 := by
        rw [← hmd, mul_comm ((q + 1) / d) d, ← pow_mul, ← mul_assoc, mul_comm k.val d, mul_assoc,
          pow_mul, hε.pow_eq_one, one_pow]
      have hlam_k_pow : lam_k ^ (q + 1) = 1 := by
        dsimp only [lam_k]
        rw [mul_pow, hlam₀_pow, one_mul, ← zpow_natCast ((ε ^ k.val) ^ _) (q + 1), ← zpow_mul,
          mul_comm (δ / (((q + 1) / d : ℕ) : ℤ)), zpow_mul, zpow_natCast, hεk_pow, one_zpow]
      have hdiv_eval : ∀ x ∈ cosetOfUnity (q + 1) d ε k,
          (L_k.mapReverse σ).eval x / L_k.eval x = lam_k * x ^ τ_k := by
        intro x hx
        have hx_ne : x ≠ 0 := fun h0 ↦ zero_notMem_pow_eq_one hdvd (h0 ▸ hx.1)
        have h24 := pow_mul_eval_pow_sub_one_eq_zpow_mul_mapReverse_div
          hq hd hσ hCk_fac r hx (hLk_eval_ne x hx)
        have heq_x := (he₀ x hx).symm.trans h24
        set α : ℤ := (r : ℤ) - 2 * (s_k : ℤ) - (t_k : ℤ)
        have hmul := congrArg (fun z : E ↦ x ^ (-α) * z) heq_x
        rw [← mul_assoc (x ^ (-α)) (x ^ α), ← zpow_add₀ hx_ne, neg_add_cancel, zpow_zero, one_mul,
          mul_left_comm (x ^ (-α)) lam₀, ← zpow_add₀ hx_ne] at hmul
        have hδ_eq : -α + e₀ = δ := by dsimp only [δ, α]; ring
        rw [hδ_eq] at hmul
        have hdecomp :
            δ = (((q + 1) / d : ℕ) : ℤ) * (δ / (((q + 1) / d : ℕ) : ℤ)) + (τ_k : ℤ) := by
          rw [hτ_cast, Int.mul_ediv_add_emod]
        have hx_δ : x ^ δ = (ε ^ k.val) ^ (δ / (((q + 1) / d : ℕ) : ℤ)) * x ^ τ_k := by
          conv_lhs => rw [hdecomp]
          rw [zpow_add₀ hx_ne, zpow_mul, zpow_natCast, hx.2, zpow_natCast]
        rw [← hmul, hx_δ, ← mul_assoc]
      have hτ_range := coset_mapReverse_div_eq_monomial_tau_range
        hq hd hε hσ hLk0 rfl (by omega : t_k < (q + 1) / d) hLk_eval_ne hτ_lt hlam_k_pow hdiv_eval
      have hLk_mem : L_k ∈ cosetPolyClass q d ε σ k t_k τ_k lam_k := by
        refine ⟨hτ_lt, hτ_range, ?_⟩
        by_cases hτ0 : τ_k = 0
        · rw [ite_eq_left hτ0]
          have hrev := (coset_mapReverse_div_eq_monomial_zero_iff hq hd hε σ
            (by omega : t_k < (q + 1) / d) hLk_eval_ne lam_k).mp (by simpa [hτ0] using hdiv_eval)
          exact ⟨hLk_ne, rfl, hrev, hLk_cop⟩
        · rw [ite_eq_right hτ0]
          have hτ_bounds : (q + 1) / d - t_k ≤ τ_k ∧ τ_k ≤ t_k := hτ_range.resolve_left hτ0
          obtain ⟨P, Q, hP0, hQ0, hPQ, hPdeg, hPrev, hQdeg, hQrev⟩ :=
            (coset_mapReverse_div_eq_monomial_pos_iff hq hd hε hσ hLk0 rfl
              (by omega : t_k < (q + 1) / d) hτ_bounds.1 hτ_bounds.2 hLk_eval_ne
              hlam_k_pow).mp hdiv_eval
          exact ⟨hLk_cop, P, Q, hP0, hQ0, hPQ, hPdeg, hPrev, hQdeg, hQrev⟩
      have hmem_u : lam_k ∈ ⋃ j : ZMod d, cosetOfUnity (q + 1) d ε j := by
        rw [iUnion_cosetOfUnity hd hε]
        exact hlam_k_pow
      obtain ⟨π_k, hπ_k⟩ := Set.mem_iUnion.mp hmem_u
      exact ⟨s_k, t_k, τ_k, π_k, lam_k, L_k, hdeg_sum, hπ_k, hLk_mem, hCk_fac⟩
    choose s t τ π lam L hdata using hex_k
    have hmon_std : ∀ k : ZMod d, ∀ x ∈ cosetOfUnity (q + 1) d ε k,
        x ^ r * ((cosetIndexPoly q d A).eval x) ^ (q - 1) =
          lam k * x ^ ((r : ℤ) - 2 * (s k : ℤ) - (t k : ℤ) + (τ k : ℤ)) := by
      intro k x hx
      obtain ⟨hdeg_k, hlam_k, hL_k, hCk_k⟩ := hdata k
      obtain ⟨_, hLt_deg, _, hL_eval_ne, hL_div⟩ :=
        cosetPolyClass_props hq hd hε hσ (by omega : t k < (q + 1) / d) hlam_k.1 hL_k
      have hx_ne : x ≠ 0 := fun h0 ↦ zero_notMem_pow_eq_one hdvd (h0 ▸ hx.1)
      rw [pow_mul_eval_pow_sub_one_eq_zpow_mul_mapReverse_div
        hq hd hσ hCk_k r hx (hL_eval_ne x hx), hLt_deg, hL_div x hx, ← zpow_natCast x (τ k),
        mul_left_comm, ← zpow_add₀ hx_ne]
    obtain ⟨hcop_e, hbij⟩ :=
      (bijOn_X_pow_mul_pow_sub_one_of_coset_monomial_iff hq hd hε r (cosetIndexPoly q d A)
        (fun k ↦ (hdata k).2.1) hmon_std).mp hbij_mu
    exact ⟨s, t, τ, π, lam, L, hdata, hcop_r, hcop_e, hbij⟩
  · have hmon_std : ∀ k : ZMod d, ∀ x ∈ cosetOfUnity (q + 1) d ε k,
        x ^ r * ((cosetIndexPoly q d A).eval x) ^ (q - 1) =
          lam k * x ^ ((r : ℤ) - 2 * (s k : ℤ) - (t k : ℤ) + (τ k : ℤ)) := by
      intro k x hx
      obtain ⟨hdeg_k, hlam_k, hL_k, hCk_k⟩ := hdata k
      obtain ⟨_, hLt_deg, _, hL_eval_ne, hL_div⟩ :=
        cosetPolyClass_props hq hd hε hσ (by omega : t k < (q + 1) / d) hlam_k.1 hL_k
      have hx_ne : x ≠ 0 := fun h0 ↦ zero_notMem_pow_eq_one hdvd (h0 ▸ hx.1)
      rw [pow_mul_eval_pow_sub_one_eq_zpow_mul_mapReverse_div
        hq hd hσ hCk_k r hx (hL_eval_ne x hx), hLt_deg, hL_div x hx, ← zpow_natCast x (τ k),
        mul_left_comm, ← zpow_add₀ hx_ne]
    have hbij_mu : Set.BijOn (fun x : E ↦ x ^ r * ((cosetIndexPoly q d A).eval x) ^ (q - 1))
        {x : E | x ^ (q + 1) = 1} {x : E | x ^ (q + 1) = 1} :=
      (bijOn_X_pow_mul_pow_sub_one_of_coset_monomial_iff hq hd hε r (cosetIndexPoly q d A)
        (fun k ↦ (hdata k).2.1) hmon_std).mpr ⟨hcop_e, hbij⟩
    refine ⟨(isPermutation_X_pow_mul_comp_X_pow_sub_one_iff hq hr (cosetIndexPoly q d A)).mpr
      ⟨hcop_r, hbij_mu⟩, ?_⟩
    intro k
    exact ⟨(r : ℤ) - 2 * (s k : ℤ) - (t k : ℤ) + (τ k : ℤ), lam k, hmon_std k⟩

/-- **Algorithm 2.4 (Step 4)**: the $((q + 1) / d) \times d$ coefficient matrix
$[a_{ij}] = d^{-1} [M_{ik}] [\varepsilon^{-kj}]$ constructed from $M_{ik} =
(X^{s_k} L_k).\mathrm{coeff}\ i$. -/
noncomputable def algCoeffMatrix {E : Type*} [Field E] (q d : ℕ) (ε : E)
    (s : ZMod d → ℕ) (L : ZMod d → E[X]) :
    Matrix (Fin ((q + 1) / d)) (Fin d) E :=
  Matrix.of fun i j ↦
    (d : E)⁻¹ * ∑ k : Fin d,
      ((X ^ s (k.1 : ZMod d) * L (k.1 : ZMod d)).coeff i.1) *
        ε ^ (-((k.1 : ℤ) * (j.1 : ℤ)))

/-- Definitional unfolding of `algCoeffMatrix`. -/
theorem algCoeffMatrix_def {E : Type*} [Field E] (q d : ℕ) (ε : E)
    (s : ZMod d → ℕ) (L : ZMod d → E[X]) :
    algCoeffMatrix q d ε s L =
      Matrix.of fun i j ↦
        (d : E)⁻¹ * ∑ k : Fin d,
          ((X ^ s (k.1 : ZMod d) * L (k.1 : ZMod d)).coeff i.1) *
            ε ^ (-((k.1 : ℤ) * (j.1 : ℤ))) :=
  rfl

/-- Entrywise formula for `algCoeffMatrix`. -/
@[simp, grind =]
theorem algCoeffMatrix_apply {E : Type*} [Field E] (q d : ℕ) (ε : E)
    (s : ZMod d → ℕ) (L : ZMod d → E[X])
    (i : Fin ((q + 1) / d)) (j : Fin d) :
    algCoeffMatrix q d ε s L i j =
      (d : E)⁻¹ * ∑ k : Fin d,
        ((X ^ s (k.1 : ZMod d) * L (k.1 : ZMod d)).coeff i.1) *
          ε ^ (-((k.1 : ℤ) * (j.1 : ℤ))) :=
  rfl

/-- **Algorithm 2.4 (Step 5)**: the output polynomial $h(X) = \sum_{i, j} a_{ij}
X^{i + j (q + 1) / d}$ produced by Algorithm 2.4. -/
noncomputable def algOutputPoly {E : Type*} [Field E] (q d : ℕ) (ε : E)
    (s : ZMod d → ℕ) (L : ZMod d → E[X]) : E[X] :=
  cosetIndexPoly q d (algCoeffMatrix q d ε s L)

/-- Definitional unfolding of `algOutputPoly`. -/
theorem algOutputPoly_def {E : Type*} [Field E] (q d : ℕ) (ε : E)
    (s : ZMod d → ℕ) (L : ZMod d → E[X]) :
    algOutputPoly q d ε s L = cosetIndexPoly q d (algCoeffMatrix q d ε s L) :=
  rfl

/-- Vandermonde forward-inverse identity: when $\deg(X^{s_k} L_k) < (q + 1) / d$ for all $k$,
the $k$-th column polynomial of `algCoeffMatrix q d ε s L` recovers $X^{s_k} L_k$. -/
theorem cosetColPoly_algCoeffMatrix {E : Type*} [Field E] [Finite E] {q d : ℕ}
    (hq : Nat.card E = q ^ 2) (hd : d ∣ q + 1) {ε : E} (hε : IsPrimitiveRoot ε d)
    {s : ZMod d → ℕ} {L : ZMod d → E[X]}
    (hdeg : ∀ k : ZMod d, (X ^ s k * L k).natDegree < (q + 1) / d)
    (k : ZMod d) :
    cosetColPoly q d ε (algCoeffMatrix q d ε s L) ⟨k.val, val_lt_of_dvd_add_one hd k⟩ =
      X ^ s k * L k := by
  have hd_pos : 0 < d := Nat.pos_of_dvd_of_pos hd (Nat.succ_pos q)
  have hd_ne : (d : E) ≠ 0 := FiniteField.natCast_ne_zero_of_dvd_add_one_of_natCard_eq_sq hq hd
  have : NeZero d := ⟨hd_pos.ne'⟩
  let kf : Fin d := ⟨k.val, val_lt_of_dvd_add_one hd k⟩
  have hM_entry (i : Fin ((q + 1) / d)) :
      cosetCoeffMatrix q d ε (algCoeffMatrix q d ε s L) i kf = (X ^ s k * L k).coeff i.1 := by
    rw [cosetCoeffMatrix_apply]
    simp only [algCoeffMatrix_apply, Finset.mul_sum, Finset.sum_mul]
    rw [Finset.sum_comm]
    have hinner (k' : Fin d) :
        ∑ j : Fin d, (d : E)⁻¹ *
            ((X ^ s (k'.1 : ZMod d) * L (k'.1 : ZMod d)).coeff i.1 *
              ε ^ (-((k'.1 : ℤ) * (j.1 : ℤ)))) * ε ^ (j.1 * kf.1) =
          if kf = k' then (X ^ s (k'.1 : ZMod d) * L (k'.1 : ZMod d)).coeff i.1 else 0 := by
      have hterm (j : Fin d) :
          (d : E)⁻¹ * ((X ^ s (k'.1 : ZMod d) * L (k'.1 : ZMod d)).coeff i.1 *
            ε ^ (-((k'.1 : ℤ) * (j.1 : ℤ)))) * ε ^ (j.1 * kf.1) =
          ((d : E)⁻¹ * (X ^ s (k'.1 : ZMod d) * L (k'.1 : ZMod d)).coeff i.1) *
            (ε ^ (kf.1 * j.1) * ε ^ (-((j.1 : ℤ) * (k'.1 : ℤ)))) := by
        rw [mul_comm kf.1 j.1, mul_comm (j.1 : ℤ) (k'.1 : ℤ)]
        ring
      simp_rw [hterm, ← Finset.mul_sum, sum_primitiveRoot_zpow_sub_mul hd_pos hε kf k']
      split_ifs with hkk
      · subst hkk
        rw [mul_right_comm, inv_mul_cancel₀ hd_ne, one_mul]
      · exact mul_zero _
    simp_rw [hinner]
    rw [Finset.sum_ite_eq Finset.univ kf]
    simp [kf]
  ext n
  rw [coeff_cosetColPoly]
  by_cases hn : n < (q + 1) / d
  · rw [dite_eq_left hn, hM_entry]
  · rw [dite_eq_right hn, coeff_eq_zero_of_natDegree_lt (by have := hdeg k; omega)]

/-- **Algorithm 2.4 (Soundness)**: for any sequences $s_k, t_k, \tau_k, \pi(k), \lambda_k, L_k$
satisfying Steps 1–3 of Algorithm 2.4, $X^r h(X^{q - 1})$ with $h = \mathrm{algOutputPoly}$ is a
permutation polynomial of $E$ inducing monomial functions on every coset $A_k$. -/
theorem isPermutation_algOutputPoly
    {E : Type*} [Field E] [Finite E] {q d : ℕ} (hq : Nat.card E = q ^ 2)
    (hd : d ∣ q + 1) {ε : E} (hε : IsPrimitiveRoot ε d)
    {σ : E →+* E} (hσ : ∀ a : E, σ a = a ^ q)
    {r : ℕ} (hr : 0 < r) (hcop_r : Nat.Coprime r (q - 1))
    {s t τ : ZMod d → ℕ} {π : ZMod d → ZMod d} {lam : ZMod d → E} {L : ZMod d → E[X]}
    (hdeg : ∀ k : ZMod d, s k + t k < (q + 1) / d)
    (hlam : ∀ k : ZMod d, lam k ∈ cosetOfUnity (q + 1) d ε (π k))
    (hL : ∀ k : ZMod d, L k ∈ cosetPolyClass q d ε σ k (t k) (τ k) (lam k))
    (hcop_e : ∀ k : ZMod d,
      Int.gcd ((r : ℤ) - 2 * (s k : ℤ) - (t k : ℤ) + (τ k : ℤ)) ((q + 1) / d) = 1)
    (hbij : Function.Bijective
      (fun k : ZMod d ↦
        π k + (((r : ℤ) - 2 * (s k : ℤ) - (t k : ℤ) + (τ k : ℤ) : ℤ) : ZMod d) * k)) :
    (X ^ r * (algOutputPoly q d ε s L).comp (X ^ (q - 1))).IsPermutation ∧
      ∀ k : ZMod d, ∃ (e_k : ℤ) (lam_k : E), ∀ x ∈ cosetOfUnity (q + 1) d ε k,
        x ^ r * ((algOutputPoly q d ε s L).eval x) ^ (q - 1) = lam_k * x ^ e_k := by
  have hdeg_poly (k : ZMod d) : (X ^ s k * L k).natDegree < (q + 1) / d := by
    obtain ⟨hLk_ne, hLk_deg, _, _, _⟩ := cosetPolyClass_props hq hd hε hσ
      (by have := hdeg k; omega : t k < (q + 1) / d) (hlam k).1 (hL k)
    rw [natDegree_X_pow_mul (s k) hLk_ne, hLk_deg]
    have := hdeg k
    omega
  exact (isPermutation_cosetIndexPoly_iff hq hd hε hσ hr (algCoeffMatrix q d ε s L)).mpr
    ⟨s, t, τ, π, lam, L,
      fun k ↦ ⟨hdeg k, hlam k, hL k, cosetColPoly_algCoeffMatrix hq hd hε hdeg_poly k⟩,
      hcop_r, hcop_e, hbij⟩

/-- **Algorithm 2.4 (Completeness)**: every permutation polynomial $X^r h(X^{q - 1})$ with
$h = \mathrm{cosetIndexPoly}\ q\ d\ A$ inducing monomial functions on every coset $A_k$ arises as
the output of Algorithm 2.4. -/
theorem exists_algOutputPoly_of_isPermutation
    {E : Type*} [Field E] [Finite E] {q d : ℕ} (hq : Nat.card E = q ^ 2)
    (hd : d ∣ q + 1) {ε : E} (hε : IsPrimitiveRoot ε d)
    {σ : E →+* E} (hσ : ∀ a : E, σ a = a ^ q)
    {r : ℕ} (hr : 0 < r) (A : Matrix (Fin ((q + 1) / d)) (Fin d) E)
    (hperm : (X ^ r * (cosetIndexPoly q d A).comp (X ^ (q - 1))).IsPermutation)
    (hmon : ∀ k : ZMod d, ∃ (e_k : ℤ) (lam_k : E), ∀ x ∈ cosetOfUnity (q + 1) d ε k,
      x ^ r * ((cosetIndexPoly q d A).eval x) ^ (q - 1) = lam_k * x ^ e_k) :
    ∃ (s t τ : ZMod d → ℕ) (π : ZMod d → ZMod d) (lam : ZMod d → E) (L : ZMod d → E[X]),
      (∀ k : ZMod d,
        s k + t k < (q + 1) / d ∧
        lam k ∈ cosetOfUnity (q + 1) d ε (π k) ∧
        L k ∈ cosetPolyClass q d ε σ k (t k) (τ k) (lam k)) ∧
      Nat.Coprime r (q - 1) ∧
      (∀ k : ZMod d,
        Int.gcd ((r : ℤ) - 2 * (s k : ℤ) - (t k : ℤ) + (τ k : ℤ)) ((q + 1) / d) = 1) ∧
      Function.Bijective
        (fun k : ZMod d ↦
          π k + (((r : ℤ) - 2 * (s k : ℤ) - (t k : ℤ) + (τ k : ℤ) : ℤ) : ZMod d) * k) ∧
      cosetIndexPoly q d A = algOutputPoly q d ε s L := by
  have hd_pos : 0 < d := Nat.pos_of_dvd_of_pos hd (Nat.succ_pos q)
  have : NeZero d := ⟨hd_pos.ne'⟩
  obtain ⟨s, t, τ, π, lam, L, hdata, hcop_r, hcop_e, hbij⟩ :=
    (isPermutation_cosetIndexPoly_iff hq hd hε hσ hr A).mp ⟨hperm, hmon⟩
  refine ⟨s, t, τ, π, lam, L, fun k ↦ ⟨(hdata k).1, (hdata k).2.1, (hdata k).2.2.1⟩,
    hcop_r, hcop_e, hbij, ?_⟩
  congr 1
  ext i j
  rw [cosetCoeffMatrix_inv hq hd hε A i j, algCoeffMatrix_apply]
  congr 1
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  congr 1
  have hk_val : (⟨(k.1 : ZMod d).val, val_lt_of_dvd_add_one hd (k.1 : ZMod d)⟩ : Fin d) = k := by
    ext
    exact ZMod.val_natCast_of_lt k.2
  have hCk := congrArg (fun p : E[X] ↦ p.coeff i.1) (hdata (k.1 : ZMod d)).2.2.2
  rw [hk_val, coeff_cosetColPoly, dite_eq_left i.2] at hCk
  exact hCk

/-- **Remark 2.5**: the column polynomials $C_k(X)$ are coprime to $X^{(q + 1) / d} - \varepsilon^k$
for all $k \in \mathbb{Z} / d\mathbb{Z}$ if and only if $h(X) = \mathrm{cosetIndexPoly}\ q\ d\ A$
is coprime to $X^{q + 1} - 1$. -/
theorem forall_isCoprime_cosetColPoly_iff_isCoprime_X_pow_add_one_sub_one
    {E : Type*} [Field E] [Finite E] {q d : ℕ} (hq : Nat.card E = q ^ 2)
    (hd : d ∣ q + 1) {ε : E} (hε : IsPrimitiveRoot ε d)
    (A : Matrix (Fin ((q + 1) / d)) (Fin d) E) :
    (∀ k : ZMod d,
      IsCoprime (cosetColPoly q d ε A ⟨k.val, val_lt_of_dvd_add_one hd k⟩)
        (X ^ ((q + 1) / d) - C (ε ^ k.val))) ↔
      IsCoprime (cosetIndexPoly q d A) (X ^ (q + 1) - 1) := by
  have hdvd : q + 1 ∣ Nat.card E - 1 := add_one_dvd_natCard_sub_one_of_natCard_eq_sq hq
  rw [isCoprime_X_pow_sub_one_iff hdvd]
  simp only [isCoprime_X_pow_sub_C_iff_forall_mem_cosetOfUnity hdvd hd hε]
  refine ⟨fun hcop x hx ↦ ?_, fun hcop k x hx ↦ ?_⟩
  · have hmem : x ∈ ⋃ k : ZMod d, cosetOfUnity (q + 1) d ε k := by
      rw [iUnion_cosetOfUnity hd hε]
      exact hx
    obtain ⟨k, hxk⟩ := Set.mem_iUnion.mp hmem
    rw [← eval_cosetColPoly_eq_eval_cosetIndexPoly hd hxk]
    exact hcop k x hxk
  · rw [eval_cosetColPoly_eq_eval_cosetIndexPoly hd hx]
    exact hcop x hx.1

end MainTheoremAndAlgorithm

end Papers.arxiv_2204_01545
