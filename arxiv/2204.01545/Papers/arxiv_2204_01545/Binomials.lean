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

public import Papers.arxiv_2204_01545.Construction
import Mathlib.RingTheory.AdjoinRoot

/-!
# Permutation Binomials from the Coset Construction (Section 3)

This module formalizes Section 3 of Hou and Pallozzi Lavorante, *A General Construction of
Permutation Polynomials of $\mathbb{F}_{q^2}$*, under standard Lean axioms:

1. **Binomial coefficient matrix and index polynomial (`binomialCoeffMatrix`,
   `cosetIndexPoly_binomialCoeffMatrix`)**: encoding $h(X) = 1 + a X^{u + v (q + 1) / d}$ via
   the $((q + 1) / d) \times d$ matrix with `1` at `(0, 0)`, `a` at `(u, v)`, and `0` elsewhere.
2. **Case 1 ($u = 0$, $0 < v < d$) (`isPermutation_binomial_case1_iff`)**: characterization of when
   $X^r (1 + a X^{v (q^2 - 1) / d})$ permutes $E$ ($|E| = q^2$) via $\gcd(r, (q^2 - 1) / d) = 1$
   and bijectivity of $x \mapsto x^r (1 + a x^v)^{(q^2 - 1) / d}$ on $\mu_d(E)$.
3. **Case 2 ($0 < u < (q + 1) / d$) (`cosetColPoly_binomialCoeffMatrix_case2`,
   `isPermutation_binomial_case2_tau_zero_iff`, `binomial_case2_tau_pos_params`,
   `isPermutation_binomial_case2_tau_pos_iff`)**: Vandermonde column polynomials $C_k(X) =
   1 + a \varepsilon^{v k} X^u$ ($s_k = 0, t_k = u$), reduction of the $\tau_0 = 0$ subcase to
   Zieve's self-dual binomial criterion ($a^{q + 1} = 1$), and forced parameter constraint
   $t_0 = \tau_0 = u = (q + 1) / (2 d)$ ($2 d \mid q + 1$) in the $\tau_0 > 0$ subcase.
-/

@[expose] public section

namespace Papers.arxiv_2204_01545

open Finset Polynomial FiniteField

/-! ### 1. Binomial Coefficient Matrix and Index Polynomial -/

section BinomialMatrix

/-- The $((q + 1) / d) \times d$ coefficient matrix for $h(X) = 1 + a X^{u + v (q + 1) / d}$
with entry `1` at `(0, 0)`, `a` at `(u, v)`, and `0` elsewhere (for `(u, v) ≠ (0, 0)`). -/
def binomialCoeffMatrix {E : Type*} [Semiring E] (q d : ℕ) (a : E)
    (u : Fin ((q + 1) / d)) (v : Fin d) :
    Matrix (Fin ((q + 1) / d)) (Fin d) E :=
  Matrix.of fun i j ↦
    if i.1 = 0 ∧ j.1 = 0 then 1
    else if i = u ∧ j = v then a
    else 0

/-- Definitional unfolding of `binomialCoeffMatrix`. -/
theorem binomialCoeffMatrix_def {E : Type*} [Semiring E] (q d : ℕ) (a : E)
    (u : Fin ((q + 1) / d)) (v : Fin d) :
    binomialCoeffMatrix q d a u v =
      Matrix.of fun i j ↦
        if i.1 = 0 ∧ j.1 = 0 then 1
        else if i = u ∧ j = v then a
        else 0 :=
  rfl

/-- Entrywise formula for `binomialCoeffMatrix`. -/
@[simp, grind =]
theorem binomialCoeffMatrix_apply {E : Type*} [Semiring E] (q d : ℕ) (a : E)
    (u : Fin ((q + 1) / d)) (v : Fin d)
    (i : Fin ((q + 1) / d)) (j : Fin d) :
    binomialCoeffMatrix q d a u v i j =
      if i.1 = 0 ∧ j.1 = 0 then 1
      else if i = u ∧ j = v then a
      else 0 :=
  rfl

/-- For `(u.1, v.1) ≠ (0, 0)`, the index polynomial of `binomialCoeffMatrix q d a u v` is
$1 + a X^{u + v (q + 1) / d}$. -/
theorem cosetIndexPoly_binomialCoeffMatrix {E : Type*} [Semiring E] {q d : ℕ}
    {u : Fin ((q + 1) / d)} {v : Fin d} (huv : (u.1, v.1) ≠ (0, 0)) (a : E) :
    cosetIndexPoly q d (binomialCoeffMatrix q d a u v) =
      1 + C a * X ^ (u.1 + v.1 * ((q + 1) / d)) := by
  have hm_pos : 0 < (q + 1) / d := Nat.zero_lt_of_lt u.2
  have hd_pos : 0 < d := Nat.zero_lt_of_lt v.2
  let i₀ : Fin ((q + 1) / d) := ⟨0, hm_pos⟩
  let j₀ : Fin d := ⟨0, hd_pos⟩
  have huv_ne : (i₀, j₀) ≠ (u, v) := fun h ↦
    huv (Prod.ext (congrArg (fun p : Fin ((q + 1) / d) × Fin d ↦ p.1.1) h.symm)
      (congrArg (fun p : Fin ((q + 1) / d) × Fin d ↦ p.2.1) h.symm))
  have hnot_uv0 : ¬ (u.1 = 0 ∧ v.1 = 0) := fun h ↦ huv (Prod.ext h.1 h.2)
  rw [cosetIndexPoly_def, ← Fintype.sum_prod_type']
  rw [Finset.sum_eq_add (i₀, j₀) (u, v) huv_ne]
  · simp [i₀, j₀, hnot_uv0, C_mul_X_pow_eq_monomial]
  · intro p _ hp
    have hnot0 : ¬ (p.1.1 = 0 ∧ p.2.1 = 0) := fun h ↦
      hp.1 (Prod.ext (Fin.ext h.1) (Fin.ext h.2))
    have hnotu : ¬ (p.1 = u ∧ p.2 = v) := fun h ↦
      hp.2 (Prod.ext h.1 h.2)
    simp [binomialCoeffMatrix_apply, hnot0, hnotu]
  · intro hmem; exact (hmem (Finset.mem_univ _)).elim
  · intro hmem; exact (hmem (Finset.mem_univ _)).elim

end BinomialMatrix

/-! ### 2. Case 1: $u = 0$ and $0 < v < d$ -/

section BinomialCase1

/-- Composition identity in Case 1 ($u = 0$): for $h = \mathrm{cosetIndexPoly}\ q\ d\
(\mathrm{binomialCoeffMatrix}\ q\ d\ a\ 0\ v)$, $X^r h(X^{q - 1}) =
X^r (1 + a X^{v (q^2 - 1) / d})$. -/
theorem cosetIndexPoly_binomialCoeffMatrix_case1_comp {E : Type*} [CommRing E] {q d : ℕ}
    (hq_pos : 1 ≤ q) (hd : d ∣ q + 1) {u : Fin ((q + 1) / d)} (hu : u.1 = 0)
    {v : Fin d} (hv : 0 < v.1) (a : E) (r : ℕ) :
    X ^ r * (cosetIndexPoly q d (binomialCoeffMatrix q d a u v)).comp (X ^ (q - 1)) =
      X ^ r * (1 + C a * X ^ (v.1 * ((q ^ 2 - 1) / d))) := by
  have huv : (u.1, v.1) ≠ (0, 0) := fun h ↦ hv.ne' (congrArg Prod.snd h)
  rw [cosetIndexPoly_binomialCoeffMatrix huv, hu, zero_add, add_comp, one_comp, mul_comp,
    C_comp, X_pow_comp, ← pow_mul]
  congr 4
  have hdiv_mul : ((q + 1) / d) * (q - 1) = (q ^ 2 - 1) / d := by
    have hq_sq : (q + 1) * (q - 1) = q ^ 2 - 1 := by
      zify [hq_pos, show 1 ≤ q ^ 2 by nlinarith]
      ring
    rw [← hq_sq, Nat.div_mul_right_comm hd]
  calc
    (q - 1) * (v.1 * ((q + 1) / d)) = v.1 * (((q + 1) / d) * (q - 1)) := by ring
    _ = v.1 * ((q ^ 2 - 1) / d) := by rw [hdiv_mul]

/-- **Section 3, Case 1 ($u = 0$, $0 < v < d$)**: over a finite field $E$ of cardinality
$|E| = q^2$ with $d \mid q + 1$ and $r > 0$, $X^r (1 + a X^{v (q^2 - 1) / d})$ permutes $E$ if
and only if $\gcd(r, (q^2 - 1) / d) = 1$ and $x \mapsto x^r (1 + a x^v)^{(q^2 - 1) / d}$ permutes
$\mu_d(E) = \{x \in E : x^d = 1\}$. -/
theorem isPermutation_binomial_case1_iff {E : Type*} [Field E] [Finite E] {q d : ℕ}
    (hq : Nat.card E = q ^ 2) (hd : d ∣ q + 1) {r : ℕ} (hr : 0 < r)
    (v : Fin d) (a : E) :
    (X ^ r * (1 + C a * X ^ (v.1 * ((q ^ 2 - 1) / d)))).IsPermutation ↔
      Nat.Coprime r ((q ^ 2 - 1) / d) ∧
        Set.BijOn (fun x : E ↦ x ^ r * (1 + a * x ^ v.1) ^ ((q ^ 2 - 1) / d))
          {x : E | x ^ d = 1} {x : E | x ^ d = 1} := by
  have hd_dvd_card : d ∣ Nat.card E - 1 :=
    dvd_trans hd (add_one_dvd_natCard_sub_one_of_natCard_eq_sq hq)
  let h : E[X] := 1 + C a * X ^ v.1
  have hcomp :
      X ^ r * (1 + C a * X ^ (v.1 * ((q ^ 2 - 1) / d))) =
        X ^ r * h.comp (X ^ ((Nat.card E - 1) / d)) := by
    dsimp only [h]
    rw [hq, add_comp, one_comp, mul_comp, C_comp, X_pow_comp, ← pow_mul, mul_comm ((q ^ 2 - 1) / d)]
  have heval :
      (fun x : E ↦ x ^ r * (h.eval x) ^ ((Nat.card E - 1) / d)) =
        (fun x : E ↦ x ^ r * (1 + a * x ^ v.1) ^ ((q ^ 2 - 1) / d)) := by
    ext x
    dsimp only [h]
    rw [hq, eval_add, eval_one, eval_mul, eval_C, eval_pow, eval_X]
  rw [hcomp, isPermutation_X_pow_mul_comp_X_pow_div_iff hr hd_dvd_card h, heval, hq]

end BinomialCase1

/-! ### 3. Case 2: $0 < u < (q + 1) / d$ -/

section BinomialCase2

/-- **Section 3, Case 2 ($0 < u$)**: for any $k : \mathrm{Fin}\ d$, the $k$-th column polynomial
of `binomialCoeffMatrix q d a u v` is $C_k(X) = 1 + a \varepsilon^{v k} X^u$ (so $s_k = 0$ and
$t_k = u$). -/
theorem cosetColPoly_binomialCoeffMatrix_case2 {E : Type*} [CommRing E] {q d : ℕ}
    (ε : E) (a : E) {u : Fin ((q + 1) / d)} (hu : 0 < u.1) (v : Fin d) (k : Fin d) :
    cosetColPoly q d ε (binomialCoeffMatrix q d a u v) k =
      1 + C (a * ε ^ (v.1 * k.1)) * X ^ u.1 := by
  have hm_pos : 0 < (q + 1) / d := Nat.zero_lt_of_lt u.2
  have hd_pos : 0 < d := Nat.zero_lt_of_lt v.2
  let i₀ : Fin ((q + 1) / d) := ⟨0, hm_pos⟩
  let j₀ : Fin d := ⟨0, hd_pos⟩
  have hu_ne : i₀ ≠ u := fun h ↦ hu.ne' (congrArg Fin.val h.symm)
  rw [cosetColPoly_def, Finset.sum_eq_add i₀ u hu_ne]
  · have hM0 : cosetCoeffMatrix q d ε (binomialCoeffMatrix q d a u v) i₀ k = 1 := by
      rw [cosetCoeffMatrix_apply, Finset.sum_eq_single j₀]
      · simp [i₀, j₀]
      · intro j _ hj
        have hj0 : j.1 ≠ 0 := fun h ↦ hj (Fin.ext h)
        simp [binomialCoeffMatrix_apply, hj0, hu_ne]
      · intro hmem; exact (hmem (Finset.mem_univ _)).elim
    have hMu : cosetCoeffMatrix q d ε (binomialCoeffMatrix q d a u v) u k =
        a * ε ^ (v.1 * k.1) := by
      rw [cosetCoeffMatrix_apply, Finset.sum_eq_single v]
      · simp [hu.ne']
      · intro j _ hj
        simp [binomialCoeffMatrix_apply, hu.ne', hj]
      · intro hmem; exact (hmem (Finset.mem_univ _)).elim
    rw [hM0, hMu]
    simp only [i₀, map_one, pow_zero, one_mul, ← C_mul_X_pow_eq_monomial]
  · intro i _ hi
    have hi0' : i.1 ≠ 0 := fun h ↦ hi.1 (Fin.ext h)
    have hMi : cosetCoeffMatrix q d ε (binomialCoeffMatrix q d a u v) i k = 0 := by
      rw [cosetCoeffMatrix_apply]
      refine Finset.sum_eq_zero fun j _ ↦ ?_
      simp [binomialCoeffMatrix_apply, hi0', hi.2]
    rw [hMi, monomial_zero_right]
  · intro hmem; exact (hmem (Finset.mem_univ _)).elim
  · intro hmem; exact (hmem (Finset.mem_univ _)).elim

/-- **Section 3, Case 2 ($\tau_0 = 0$)**: if $1 + a X^u \in \mathcal{L}_0(u, 0; \lambda_0)$, then
$a^{q + 1} = 1$, and for $l = u + v (q + 1) / d$, $X^r (1 + a X^{l (q - 1)})$ permutes $E$ if and
only if $\gcd(r, q - 1) = 1$, $\gcd(r - l, q + 1) = 1$, and
$(-a)^{(q + 1) / \gcd(q + 1, l)} \neq 1$. -/
theorem isPermutation_binomial_case2_tau_zero_iff {E : Type*} [Field E] [Finite E] {q d : ℕ}
    (hq : Nat.card E = q ^ 2) (ε : E) {σ : E →+* E} (hσ : ∀ x : E, σ x = x ^ q)
    {u : Fin ((q + 1) / d)} (hu : 0 < u.1) (v : Fin d) {a lam₀ : E}
    (hL0 : (1 + C a * X ^ u.1 : E[X]) ∈ cosetPolyClass q d ε σ 0 u.1 0 lam₀)
    {r : ℕ} (hr : 0 < r) :
    a ^ (q + 1) = 1 ∧
      ((X ^ r * (1 + C a * X ^ ((u.1 + v.1 * ((q + 1) / d)) * (q - 1)))).IsPermutation ↔
        Nat.Coprime r (q - 1) ∧
          Int.gcd ((r : ℤ) - ((u.1 + v.1 * ((q + 1) / d) : ℕ) : ℤ)) (q + 1) = 1 ∧
          (-a) ^ ((q + 1) / Nat.gcd (q + 1) (u.1 + v.1 * ((q + 1) / d))) ≠ 1) := by
  rcases hL0 with ⟨_, _, hbody⟩
  rw [ite_eq_left rfl] at hbody
  rcases hbody with ⟨_, hdeg, hrev, _⟩
  have ha0 : a ≠ 0 := by
    intro ha
    rw [ha, C_0, zero_mul, add_zero, natDegree_one] at hdeg
    omega
  have hc0 := congrArg (fun p : E[X] ↦ p.coeff 0) hrev
  rw [coeff_mapReverse, hdeg, ite_eq_left (Nat.zero_le _), Nat.sub_zero,
    coeff_add, coeff_one, ite_eq_right hu.ne', zero_add, coeff_C_mul_X_pow,
    ite_eq_left rfl, hσ, coeff_C_mul, coeff_add, coeff_one, ite_eq_left rfl,
    coeff_C_mul_X_pow, ite_eq_right hu.ne'.symm, add_zero, mul_one] at hc0
  have hcu := congrArg (fun p : E[X] ↦ p.coeff u.1) hrev
  rw [coeff_mapReverse, hdeg, ite_eq_left le_rfl, Nat.sub_self,
    coeff_add, coeff_one, ite_eq_left rfl, coeff_C_mul_X_pow, ite_eq_right hu.ne'.symm,
    add_zero, map_one, coeff_C_mul, coeff_add, coeff_one, ite_eq_right hu.ne',
    zero_add, coeff_C_mul_X_pow, ite_eq_left rfl] at hcu
  have ha_pow : a ^ (q + 1) = 1 := by
    rw [pow_succ, hc0, hcu]
  have hl_pos : 0 < u.1 + v.1 * ((q + 1) / d) := by omega
  exact ⟨ha_pow, isPermutation_X_pow_mul_one_add_C_mul_X_pow_sub_one_iff hq hr hl_pos ha_pow⟩

/-- **Section 3, Case 2 ($\tau_0 \in [(q + 1) / d - u, u]$)**: if $a \neq 0$, $0 < \tau_0$,
$(q + 1) / d - u \le \tau_0 \le u$, and $1 + a X^u \in \mathcal{L}_0(u, \tau_0; \lambda_0)$, then
$\tau_0 = u$, $2 u = (q + 1) / d$, and $2 d \mid q + 1$. -/
theorem binomial_case2_tau_pos_params {E : Type*} [Field E] {q d : ℕ}
    (hd : d ∣ q + 1) (ε : E) (σ : E →+* E)
    (u : Fin ((q + 1) / d)) {a lam₀ : E}
    {τ₀ : ℕ} (hτ₀_pos : 0 < τ₀)
    (hL0 : (1 + C a * X ^ u.1 : E[X]) ∈ cosetPolyClass q d ε σ 0 u.1 τ₀ lam₀) :
    τ₀ = u.1 ∧ 2 * u.1 = (q + 1) / d ∧ 2 * d ∣ q + 1 := by
  rcases hL0 with ⟨_, hrange, hbody⟩
  rw [ite_eq_right hτ₀_pos.ne'] at hbody
  rcases hrange.resolve_left hτ₀_pos.ne' with ⟨hlo, hhi⟩
  rcases hbody with ⟨_, P, Q, hP0, hQ0, hdecomp, hPdeg, _, hQdeg, hQrev⟩
  let m := (q + 1) / d
  have hu_lt_m : u.1 < m := u.2
  have hm_sub_pos : 0 < m - τ₀ := by dsimp only [m]; omega
  have hP_lt_shift : P.natDegree < m - τ₀ := by dsimp only [m]; omega
  have hcoeff_sum (n : ℕ) :
      (1 + C a * X ^ u.1 : E[X]).coeff n =
        P.coeff n + (X ^ (m - τ₀) * Q).coeff n := by
    rw [hdecomp, coeff_add]
  have hP_coeff_u : P.coeff u.1 = 0 :=
    coeff_eq_zero_of_natDegree_lt (by omega : P.natDegree < u.1)
  have hP_coeff_gt_zero (n : ℕ) (hn : 0 < n) : P.coeff n = 0 := by
    by_cases hnu : n = u.1
    · subst hnu; exact hP_coeff_u
    · have h1 := hcoeff_sum n
      rw [coeff_add, coeff_one, ite_eq_right hn.ne', zero_add, coeff_C_mul_X_pow,
        ite_eq_right hnu] at h1
      have hQ_nonneg_part : (X ^ (m - τ₀) * Q).coeff n = 0 := by
        by_cases hlt : n < m - τ₀
        · rw [coeff_X_pow_mul', ite_eq_right (by omega)]
        · have hP0_n : P.coeff n = 0 := coeff_eq_zero_of_natDegree_lt (by omega)
          rw [hP0_n, zero_add] at h1
          exact h1.symm
      rw [hQ_nonneg_part, add_zero] at h1
      exact h1.symm
  have hP_deg_zero : P.natDegree = 0 := by
    by_contra hne0
    exact leadingCoeff_ne_zero.mpr hP0 (hP_coeff_gt_zero P.natDegree (Nat.pos_of_ne_zero hne0))
  have hτ_eq_u : τ₀ = u.1 := by omega
  have hQ_coeff0 : Q.coeff 0 ≠ 0 := by
    intro h0
    have h1 := congrArg (fun p : E[X] ↦ p.coeff Q.natDegree) hQrev
    rw [coeff_mapReverse, ite_eq_left le_rfl, Nat.sub_self, h0, map_zero, coeff_C_mul] at h1
    have hlam_ne : lam₀ * ε ^ (0 : ZMod d).val ≠ 0 := by
      intro hlam0
      rw [hlam0, C_0, zero_mul] at hQrev
      have h2 := congrArg (fun p : E[X] ↦ p.coeff 0) hQrev
      rw [coeff_mapReverse, ite_eq_left (Nat.zero_le _), Nat.sub_zero, coeff_zero] at h2
      exact leadingCoeff_ne_zero.mpr hQ0 (map_eq_zero_iff σ σ.injective |>.mp h2)
    exact mul_ne_zero hlam_ne (leadingCoeff_ne_zero.mpr hQ0) h1.symm
  have hm_sub_eq_u : m - τ₀ = u.1 := by
    by_contra hne
    have hP_zero : P.coeff (m - τ₀) = 0 := coeff_eq_zero_of_natDegree_lt (by omega)
    have h1 := hcoeff_sum (m - τ₀)
    rw [hP_zero, zero_add, coeff_X_pow_mul', ite_eq_left le_rfl, Nat.sub_self, coeff_add,
      coeff_one, ite_eq_right hm_sub_pos.ne', zero_add, coeff_C_mul_X_pow,
      ite_eq_right hne] at h1
    exact hQ_coeff0 h1.symm
  have h2u_eq_m : 2 * u.1 = m := by
    have h1 := hm_sub_eq_u
    dsimp only [m] at h1 ⊢
    omega
  have h2d_dvd : 2 * d ∣ q + 1 := by
    refine ⟨u.1, ?_⟩
    have hmd : m * d = q + 1 := Nat.div_mul_cancel hd
    calc
      q + 1 = m * d := hmd.symm
      _ = (2 * u.1) * d := by rw [h2u_eq_m]
      _ = 2 * d * u.1 := by ring
  exact ⟨hτ_eq_u, h2u_eq_m, h2d_dvd⟩

/-- Composition identity in Case 2 ($\tau_0 > 0$, $2 u = (q + 1) / d$): for
$h = \mathrm{cosetIndexPoly}\ q\ d\ (\mathrm{binomialCoeffMatrix}\ q\ d\ a\ u\ v)$,
$X^r h(X^{q - 1}) = X^r (1 + a X^{(1 + 2 v) (q^2 - 1) / (2 d)})$. -/
theorem cosetIndexPoly_binomialCoeffMatrix_case2_tau_pos_comp {E : Type*} [CommRing E] {q d : ℕ}
    (hq_pos : 1 ≤ q) (hd : d ∣ q + 1) {u : Fin ((q + 1) / d)} (hu : 0 < u.1)
    (h2u : 2 * u.1 = (q + 1) / d) (v : Fin d) (a : E) (r : ℕ) :
    X ^ r * (cosetIndexPoly q d (binomialCoeffMatrix q d a u v)).comp (X ^ (q - 1)) =
      X ^ r * (1 + C a * X ^ ((1 + 2 * v.1) * ((q ^ 2 - 1) / (2 * d)))) := by
  have huv : (u.1, v.1) ≠ (0, 0) := fun h ↦ hu.ne' (congrArg Prod.fst h)
  rw [cosetIndexPoly_binomialCoeffMatrix huv, add_comp, one_comp, mul_comp, C_comp, X_pow_comp,
    ← pow_mul]
  congr 4
  have hmd : (q + 1) / d * d = q + 1 := Nat.div_mul_cancel hd
  have h2d_dvd_q1 : 2 * d ∣ q + 1 := by
    refine ⟨u.1, ?_⟩
    calc
      q + 1 = (q + 1) / d * d := hmd.symm
      _ = (2 * u.1) * d := by rw [h2u]
      _ = 2 * d * u.1 := by ring
  have hq_sq : (q + 1) * (q - 1) = q ^ 2 - 1 := by
    zify [hq_pos, show 1 ≤ q ^ 2 by nlinarith]
    ring
  have hdiv_2d : ((q ^ 2 - 1) / (2 * d)) * (2 * d) = (q ^ 2 - 1) :=
    Nat.div_mul_cancel (dvd_trans h2d_dvd_q1 ⟨q - 1, hq_sq.symm⟩)
  have h2d_pos : 0 < 2 * d := Nat.pos_of_dvd_of_pos h2d_dvd_q1 (Nat.succ_pos q)
  apply Nat.mul_right_cancel h2d_pos
  calc
    (q - 1) * (u.1 + v.1 * ((q + 1) / d)) * (2 * d)
      = (q - 1) * ((2 * u.1) * d + 2 * v.1 * (((q + 1) / d) * d)) := by ring
    _ = (q - 1) * ((q + 1) + 2 * v.1 * (q + 1)) := by rw [h2u, hmd]
    _ = (1 + 2 * v.1) * ((q + 1) * (q - 1)) := by ring
    _ = (1 + 2 * v.1) * (((q ^ 2 - 1) / (2 * d)) * (2 * d)) := by
      conv_lhs => rw [hq_sq, ← hdiv_2d]
    _ = (1 + 2 * v.1) * ((q ^ 2 - 1) / (2 * d)) * (2 * d) := by ring

/-- **Section 3, Case 2 ($\tau_0 > 0$)**: when $2 d \mid q + 1$,
$X^r (1 + a X^{(1 + 2 v) (q^2 - 1) / (2 d)})$ permutes $E$ ($|E| = q^2$, $r > 0$) if and only if
$\gcd(r, (q^2 - 1) / (2 d)) = 1$ and $x \mapsto x^r (1 + a x^{1 + 2 v})^{(q^2 - 1) / (2 d)}$
permutes $\mu_{2 d}(E) = \{x \in E : x^{2 d} = 1\}$. -/
theorem isPermutation_binomial_case2_tau_pos_iff {E : Type*} [Field E] [Finite E] {q d : ℕ}
    (hq : Nat.card E = q ^ 2) (h2d : 2 * d ∣ q + 1) {r : ℕ} (hr : 0 < r)
    (v : Fin d) (a : E) :
    (X ^ r * (1 + C a * X ^ ((1 + 2 * v.1) * ((q ^ 2 - 1) / (2 * d))))).IsPermutation ↔
      Nat.Coprime r ((q ^ 2 - 1) / (2 * d)) ∧
        Set.BijOn (fun x : E ↦ x ^ r * (1 + a * x ^ (1 + 2 * v.1)) ^ ((q ^ 2 - 1) / (2 * d)))
          {x : E | x ^ (2 * d) = 1} {x : E | x ^ (2 * d) = 1} := by
  have h2d_dvd_card : 2 * d ∣ Nat.card E - 1 :=
    dvd_trans h2d (add_one_dvd_natCard_sub_one_of_natCard_eq_sq hq)
  let h : E[X] := 1 + C a * X ^ (1 + 2 * v.1)
  have hcomp :
      X ^ r * (1 + C a * X ^ ((1 + 2 * v.1) * ((q ^ 2 - 1) / (2 * d)))) =
        X ^ r * h.comp (X ^ ((Nat.card E - 1) / (2 * d))) := by
    dsimp only [h]
    rw [hq, add_comp, one_comp, mul_comp, C_comp, X_pow_comp, ← pow_mul,
      mul_comm ((q ^ 2 - 1) / (2 * d))]
  have heval :
      (fun x : E ↦ x ^ r * (h.eval x) ^ ((Nat.card E - 1) / (2 * d))) =
        (fun x : E ↦ x ^ r * (1 + a * x ^ (1 + 2 * v.1)) ^ ((q ^ 2 - 1) / (2 * d))) := by
    ext x
    dsimp only [h]
    rw [hq, eval_add, eval_one, eval_mul, eval_C, eval_pow, eval_X]
  rw [hcomp, isPermutation_X_pow_mul_comp_X_pow_div_iff hr h2d_dvd_card h, heval, hq]

end BinomialCase2

/-! ### 4. Cyclotomic, Coset-Partition, and Self-Dual Polynomial Helpers -/

section CyclotomicAndCosetHelpers

/-- If `d ∣ q + 1` and `ε` is a primitive `d`-th root of unity, then `ε ^ (q + 1) = 1`. -/
theorem eps_pow_add_one {E : Type*} [CommRing E] {q d : ℕ}
    (hd : d ∣ q + 1) {ε : E} (hε : IsPrimitiveRoot ε d) :
    ε ^ (q + 1) = 1 := by
  rcases hd with ⟨m, hm⟩; rw [hm, pow_mul, hε.pow_eq_one, one_pow]

/-- If `d ∣ q + 1` and `ε` is a primitive `d`-th root of unity in a field, then
`(ε ^ m) ^ q = ε ^ (-m)`. -/
theorem eps_zpow_pow_q {E : Type*} [Field E] {q d : ℕ}
    (hd : d ∣ q + 1) {ε : E} (hε : IsPrimitiveRoot ε d) (m : ℤ) :
    (ε ^ m) ^ q = ε ^ (-m) := by
  have hε_ne : ε ≠ 0 := hε.ne_zero (Nat.pos_of_dvd_of_pos hd (Nat.succ_pos q)).ne'
  apply mul_right_cancel₀ (zpow_ne_zero m hε_ne)
  rw [← zpow_natCast (ε ^ m) q, ← zpow_mul, ← zpow_add₀ hε_ne, ← zpow_add₀ hε_ne,
    neg_add_cancel, zpow_zero, show m * (q : ℤ) + m = ((q + 1 : ℕ) : ℤ) * m by push_cast; ring,
    zpow_mul, zpow_natCast, eps_pow_add_one hd hε, one_zpow]

/-- Every `d`-th root of unity `c ^ d = 1` in a field `E` equals `ε ^ α.val` for a unique
`α : ZMod d` when `ε` is a primitive `d`-th root of unity. -/
theorem exists_eps_pow_of_pow_eq_one {E : Type*} [Field E] {d : ℕ} (hd_pos : 0 < d)
    {ε : E} (hε : IsPrimitiveRoot ε d) {c : E} (hc : c ^ d = 1) :
    ∃ α : ZMod d, c = ε ^ α.val := by
  obtain ⟨α, hα⟩ := Set.mem_iUnion.mp
    ((iUnion_cosetOfUnity (dvd_refl d) hε).symm ▸ hc : c ∈ ⋃ k : ZMod d, cosetOfUnity d d ε k)
  rw [mem_cosetOfUnity_iff, Nat.div_self hd_pos, pow_one] at hα; exact ⟨α, hα.2⟩

/-- Two integer powers `ε ^ m` and `ε ^ n` of a primitive `d`-th root of unity are equal if and
only if `(m : ZMod d) = (n : ZMod d)`. -/
theorem eps_zpow_eq_iff {E : Type*} [Field E] [Finite E] {d : ℕ} (hd_pos : 0 < d)
    {ε : E} (hε : IsPrimitiveRoot ε d) (m n : ℤ) :
    ε ^ m = ε ^ n ↔ (m : ZMod d) = (n : ZMod d) := by
  have : NeZero d := ⟨hd_pos.ne'⟩
  have h1 (k : ℤ) : ε ^ k ∈ cosetOfUnity d d ε (k : ZMod d) := by
    rw [mem_cosetOfUnity_intCast hε k, Nat.div_self hd_pos, pow_one, ← zpow_natCast,
      ← zpow_mul, mul_comm k, zpow_mul, zpow_natCast, hε.pow_eq_one, one_zpow]; exact ⟨rfl, rfl⟩
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · by_contra hne
    exact Set.disjoint_left.mp (pairwiseDisjoint_cosetOfUnity d hε (Set.mem_univ _)
      (Set.mem_univ _) hne) (h1 m) (h ▸ h1 n)
  · have h2 := h1 m; rw [h, mem_cosetOfUnity_intCast hε n, Nat.div_self hd_pos, pow_one] at h2
    exact h2.2

/-- If `ε ^ u.val = ε ^ m` for `u : ZMod d` and `m : ℤ`, then `u = (m : ZMod d)`. -/
theorem zmod_eq_of_eps_pow_eq_zpow {E : Type*} [Field E] [Finite E] {d : ℕ}
    (hd_pos : 0 < d) {ε : E} (hε : IsPrimitiveRoot ε d) (u : ZMod d) (m : ℤ)
    (h : ε ^ u.val = ε ^ m) : u = (m : ZMod d) := by
  have : NeZero d := ⟨hd_pos.ne'⟩
  rw [← zpow_natCast ε u.val] at h
  simpa only [Int.cast_natCast, ZMod.natCast_zmod_val] using (eps_zpow_eq_iff hd_pos hε _ m).mp h

/-- If `ε ^ u.val = ε ^ a * (ε ^ b)⁻¹` in `E`, then `u = (a : ZMod d) - (b : ZMod d)`. -/
theorem zmod_of_eps_pow_eq_zpow_sub {E : Type*} [Field E] [Finite E] {d : ℕ}
    (hd_pos : 0 < d) {ε : E} (hε : IsPrimitiveRoot ε d) (u : ZMod d) (a b : ℕ)
    (h : ε ^ u.val = ε ^ a * (ε ^ b)⁻¹) : u = (a : ZMod d) - (b : ZMod d) := by
  have hε_ne : ε ≠ 0 := hε.ne_zero hd_pos.ne'
  rw [← zpow_natCast ε a, ← zpow_natCast ε b, ← zpow_neg, ← zpow_add₀ hε_ne] at h
  simpa only [Int.cast_add, Int.cast_neg, Int.cast_natCast, sub_eq_add_neg] using
    zmod_eq_of_eps_pow_eq_zpow hd_pos hε u ((a : ℤ) + -(b : ℤ)) h

/-- Divisibility `d ∣ j * k.val` is equivalent to `(ε ^ j) ^ k.val = 1`. -/
theorem dvd_mul_val_iff_pow_eq_one {E : Type*} [CommMonoid E] {d : ℕ}
    {ε : E} (hε : IsPrimitiveRoot ε d) (j : ℕ) (k : ZMod d) :
    d ∣ j * k.val ↔ (ε ^ j) ^ k.val = 1 := by
  rw [← pow_mul]
  exact ⟨fun ⟨c, hc⟩ ↦ by rw [hc, pow_mul, hε.pow_eq_one, one_pow], hε.dvd_of_pow_eq_one _⟩

/-- Over a finite field `E` of cardinality `q ^ 2`, `(a ^ q) ^ q = a` for every `a : E`. -/
theorem pow_sq_eq_self {E : Type*} [Field E] [Finite E] {q : ℕ}
    (hq : Nat.card E = q ^ 2) (a : E) : (a ^ q) ^ q = a := by
  let _ : Fintype E := Fintype.ofFinite E
  rw [← pow_mul, ← sq, ← hq, Nat.card_eq_fintype_card, FiniteField.pow_card]

/-- If `d ∣ q + 1` and `2 ∣ d`, then `q` is odd. -/
theorem odd_of_even_dvd_add_one {q d : ℕ} (hd : d ∣ q + 1) (h2d : 2 ∣ d) : Odd q := by
  rcases dvd_trans h2d hd with ⟨m, hm⟩; exact ⟨m - 1, by omega⟩

/-- Over a finite field `E` of cardinality `q ^ 2` with `Odd q`, `(2 : E) ≠ 0`. -/
theorem two_ne_zero_of_odd_card {E : Type*} [Field E] [Finite E] {q : ℕ}
    (hq : Nat.card E = q ^ 2) (hq_odd : Odd q) : (2 : E) ≠ 0 := by
  let _ : Fintype E := Fintype.ofFinite E
  intro h2
  have hp : (ringChar E).Prime := CharP.char_is_prime E (ringChar E)
  have hp2 : ringChar E = 2 :=
    (Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp ((ringChar.spec E 2).mp (by norm_cast))
  obtain ⟨m, _, hcard⟩ := FiniteField.card E (ringChar E)
  rw [hp2, ← Nat.card_eq_fintype_card, hq] at hcard
  have h2_q : 2 ∣ q := Nat.Prime.dvd_of_dvd_pow Nat.prime_two (hcard ▸ dvd_pow_self 2 m.ne_zero)
  obtain ⟨k, hk⟩ := hq_odd; omega

/-- Over a finite field `E` of cardinality `q ^ 2` with `Even q`, `(2 : E) = 0`. -/
theorem two_eq_zero_of_even_natCard_sq {E : Type*} [Field E] [Finite E] {q : ℕ}
    (hq : Nat.card E = q ^ 2) (hq_even : Even q) : (2 : E) = 0 := by
  let _ : Fintype E := Fintype.ofFinite E
  obtain ⟨m, hp, hcard⟩ := FiniteField.card E (ringChar E)
  rw [← Nat.card_eq_fintype_card, hq] at hcard
  have hp2 : 2 ∣ ringChar E := Nat.prime_two.dvd_of_dvd_pow
    (hcard ▸ dvd_trans (Even.two_dvd hq_even) (dvd_pow_self q (by decide : 2 ≠ 0)))
  have : CharP E 2 := ringChar.of_eq ((Nat.prime_dvd_prime_iff_eq Nat.prime_two hp).mp hp2).symm
  exact CharTwo.two_eq_zero

/-- Over a finite field `E` of cardinality `q ^ 2`, `(-1 : E) ^ (q + 1) = 1`. -/
theorem neg_one_pow_add_one {E : Type*} [Field E] [Finite E] {q : ℕ}
    (hq : Nat.card E = q ^ 2) : (-1 : E) ^ (q + 1) = 1 := by
  by_cases h2q1 : 2 ∣ q + 1
  · rcases h2q1 with ⟨m, hm⟩; rw [hm, pow_mul, neg_one_sq, one_pow]
  · have hq_even : Even q := by
      by_contra hne; obtain ⟨t, ht⟩ := Nat.not_even_iff_odd.mp hne; exact h2q1 ⟨t + 1, by omega⟩
    rw [show (-1 : E) = 1 by
      linear_combination -(two_eq_zero_of_even_natCard_sq hq hq_even), one_pow]

/-- Over a finite field `E` of cardinality `q ^ 2` with `d ∣ q + 1` and primitive `d`-th root `ε`,
`(-1 : E) ^ ((q + 1) / d) = ε ^ ((q + 1) / Nat.gcd 2 d)`. -/
theorem neg_one_pow_div_eq_eps {E : Type*} [Field E] [Finite E] {q d : ℕ}
    (hq : Nat.card E = q ^ 2) (hd : d ∣ q + 1) {ε : E} (hε : IsPrimitiveRoot ε d) :
    (-1 : E) ^ ((q + 1) / d) = ε ^ ((q + 1) / Nat.gcd 2 d) := by
  have hd_pos : 0 < d := Nat.pos_of_dvd_of_pos hd (Nat.succ_pos q)
  have hmd : (q + 1) / d * d = q + 1 := Nat.div_mul_cancel hd
  by_cases h2d : 2 ∣ d
  · rw [Nat.gcd_eq_left h2d]
    have hhalf_eq : (q + 1) / 2 = ((q + 1) / d) * (d / 2) := by
      apply Nat.mul_right_cancel (by decide : 0 < 2)
      calc (q + 1) / 2 * 2 = q + 1 := Nat.div_mul_cancel (dvd_trans h2d hd)
        _ = (q + 1) / d * (d / 2) * 2 := by rw [mul_assoc, Nat.div_mul_cancel h2d, hmd]
    have hε_half : ε ^ (d / 2) = -1 := by
      have hsq : (ε ^ (d / 2)) ^ 2 = 1 := by rw [← pow_mul, Nat.div_mul_cancel h2d, hε.pow_eq_one]
      have hne1 : ε ^ (d / 2) ≠ 1 := fun h1 ↦ by
        have := Nat.le_of_dvd (Nat.div_pos (Nat.le_of_dvd hd_pos h2d) (by decide))
          (hε.dvd_of_pow_eq_one (d / 2) h1); omega
      linear_combination (mul_eq_zero.mp (by linear_combination hsq :
        (ε ^ (d / 2) - 1) * (ε ^ (d / 2) + 1) = 0)).resolve_left (sub_ne_zero.mpr hne1)
    rw [hhalf_eq, mul_comm ((q + 1) / d), pow_mul, hε_half]
  · have hgcd : Nat.gcd 2 d = 1 := by
      have hle := Nat.le_of_dvd (by decide) (Nat.gcd_dvd_left 2 d)
      interval_cases hg : Nat.gcd 2 d
      · exact absurd hg (Nat.gcd_pos_of_pos_left d (by decide)).ne'
      · rfl
      · exact absurd (hg ▸ Nat.gcd_dvd_right 2 d) h2d
    rw [hgcd, Nat.div_one, eps_pow_add_one hd hε]
    by_cases h2q1 : 2 ∣ q + 1
    · rcases (Nat.prime_two.dvd_mul.mp (hmd.symm ▸ h2q1)).resolve_right h2d with ⟨t, ht⟩
      rw [ht, pow_mul, neg_one_sq, one_pow]
    · have hq_even : Even q := by
        by_contra hne; obtain ⟨t, ht⟩ := Nat.not_even_iff_odd.mp hne; exact h2q1 ⟨t + 1, by omega⟩
      rw [show (-1 : E) = 1 by
        linear_combination -(two_eq_zero_of_even_natCard_sq hq hq_even), one_pow]

/-- For `α : ZMod d`, `(ε ^ α.val) ^ (q - 1) = ε ^ (-2 * (α.val : ℤ))`. -/
theorem eps_pow_sub_one_eq_zpow {E : Type*} [Field E] [Finite E] {q d : ℕ}
    (hq : Nat.card E = q ^ 2) (hd : d ∣ q + 1) {ε : E} (hε : IsPrimitiveRoot ε d) (α : ZMod d) :
    (ε ^ α.val) ^ (q - 1) = ε ^ (-2 * (α.val : ℤ)) := by
  have hε_ne : ε ≠ 0 := hε.ne_zero (Nat.pos_of_dvd_of_pos hd (Nat.succ_pos q)).ne'
  have hq2 : 2 ≤ q := two_le_of_natCard_eq_sq hq
  apply mul_right_cancel₀ (pow_ne_zero _ hε_ne)
  rw [← pow_succ, show q - 1 + 1 = q by omega, ← zpow_natCast ε α.val,
    eps_zpow_pow_q hd hε _, ← zpow_add₀ hε_ne]; congr 1; ring

/-- Arithmetic identity `(q - 1) * ((q + 1) / d) = (q ^ 2 - 1) / d` when `2 ≤ q` and `d ∣ q + 1`. -/
theorem q_sub_one_mul_div_eq {q d : ℕ} (hq2 : 2 ≤ q) (hd : d ∣ q + 1) :
    (q - 1) * ((q + 1) / d) = (q ^ 2 - 1) / d := by
  have hd_pos : 0 < d := Nat.pos_of_dvd_of_pos hd (Nat.succ_pos q)
  have hq_sq : (q - 1) * (q + 1) = q ^ 2 - 1 := by
    zify [show 1 ≤ q by omega, show 1 ≤ q ^ 2 by nlinarith]; ring
  apply Nat.mul_right_cancel hd_pos
  calc (q - 1) * ((q + 1) / d) * d = (q - 1) * (q + 1) := by rw [mul_assoc, Nat.div_mul_cancel hd]
    _ = q ^ 2 - 1 := hq_sq
    _ = (q ^ 2 - 1) / d * d := (Nat.div_mul_cancel (dvd_trans hd ⟨q - 1, by linarith⟩)).symm

/-- For nonzero `b : E` with `Nat.card E = q ^ 2` and `d ∣ q + 1`,
`(b ^ ((q ^ 2 - 1) / d)) ^ d = 1`. -/
theorem pow_card_sub_one_div_pow_eq_one {E : Type*} [Field E] [Finite E] {q d : ℕ}
    (hq : Nat.card E = q ^ 2) (hd : d ∣ q + 1) {b : E} (hb : b ≠ 0) :
    (b ^ ((q ^ 2 - 1) / d)) ^ d = 1 := by
  have hq2 : 2 ≤ q := two_le_of_natCard_eq_sq hq
  have hq_sq : (q - 1) * (q + 1) = q ^ 2 - 1 := by
    zify [show 1 ≤ q by omega, show 1 ≤ q ^ 2 by nlinarith]; ring
  let _ : Fintype E := Fintype.ofFinite E
  rw [← pow_mul, Nat.div_mul_cancel (dvd_trans hd ⟨q - 1, by linarith⟩),
    ← hq, Nat.card_eq_fintype_card]; exact FiniteField.pow_card_sub_one_eq_one b hb

/-- The `n`-th coefficient of `X ^ s * Q` vanishes when `n < s`. -/
private lemma coeff_eq_zero_of_mul_X_pow_lt {E : Type*} [Semiring E] (Q : E[X]) {s n : ℕ}
    (hn : n < s) : (X ^ s * Q).coeff n = 0 := by
  rw [coeff_X_pow_mul', ite_eq_right (not_le.mpr hn)]

/-- Any nonzero polynomial `Q` satisfying `Q.mapReverse σ = C c * Q` has nonzero constant term. -/
theorem mapReverse_ne_zero_coeff0 {E : Type*} [Field E] {σ : E →+* E} {Q : E[X]}
    (hQ0 : Q ≠ 0) {c : E} (hQrev : Q.mapReverse σ = C c * Q) : Q.coeff 0 ≠ 0 := by
  intro h0
  have h1 := congrArg (fun p : E[X] ↦ p.coeff Q.natDegree) hQrev
  rw [coeff_mapReverse, ite_eq_left le_rfl, Nat.sub_self, h0, map_zero, coeff_C_mul] at h1
  have hc_ne : c ≠ 0 := fun hc0 ↦ by
    rw [hc0, C_0, zero_mul] at hQrev
    have h2 := congrArg (fun p : E[X] ↦ p.coeff 0) hQrev
    rw [coeff_mapReverse, ite_eq_left (Nat.zero_le _), Nat.sub_zero, coeff_zero] at h2
    exact leadingCoeff_ne_zero.mpr hQ0 ((map_eq_zero_iff σ σ.injective).mp h2)
  exact mul_ne_zero hc_ne (leadingCoeff_ne_zero.mpr hQ0) h1.symm

/-- If a binomial `C c₀ + C c₁ * X ^ u` with `0 < u < (q + 1) / d` lies in
`cosetPolyClass q d ε σ k u τ lam` with `0 < τ`, then `τ = u` and `2 * u = (q + 1) / d`. -/
theorem binomial_tau_pos_params {E : Type*} [Field E] {q d : ℕ}
    (hd : d ∣ q + 1) (ε : E) (σ : E →+* E) (k : ZMod d)
    {u : ℕ} (hu_lt : u < (q + 1) / d) {c₀ c₁ lam : E} {τ : ℕ} (hτ_pos : 0 < τ)
    (hL : (C c₀ + C c₁ * X ^ u : E[X]) ∈ cosetPolyClass q d ε σ k u τ lam) :
    τ = u ∧ 2 * u = (q + 1) / d ∧ 2 * d ∣ q + 1 := by
  rcases hL with ⟨_, hrange, hbody⟩
  rw [ite_eq_right hτ_pos.ne'] at hbody
  rcases hrange.resolve_left hτ_pos.ne' with ⟨hlo, hhi⟩
  rcases hbody with ⟨_, P, Q, hP0, hQ0, hdecomp, hPdeg, _, _, hQrev⟩
  set m := (q + 1) / d
  have hcs (n : ℕ) :
      (C c₀ + C c₁ * X ^ u : E[X]).coeff n = P.coeff n + (X ^ (m - τ) * Q).coeff n := by
    rw [hdecomp, coeff_add]
  have hP_deg0 : P.natDegree = 0 := by
    by_contra hne0; have hn : 0 < P.natDegree := Nat.pos_of_ne_zero hne0
    have h1 := hcs P.natDegree
    by_cases hnu : P.natDegree = u
    · exact leadingCoeff_ne_zero.mpr hP0
        (by rw [leadingCoeff, hnu]; exact coeff_eq_zero_of_natDegree_lt (by omega))
    · rw [coeff_add, coeff_C, ite_eq_right hn.ne', zero_add, coeff_C_mul_X_pow,
        ite_eq_right hnu, coeff_X_pow_mul',
        ite_eq_right (by omega : ¬ m - τ ≤ P.natDegree), add_zero] at h1
      exact leadingCoeff_ne_zero.mpr hP0 h1.symm
  have hm_sub_eq_u : m - τ = u := by
    by_contra hne; have h1 := hcs (m - τ)
    rw [coeff_eq_zero_of_natDegree_lt (by omega : P.natDegree < m - τ), zero_add,
      coeff_X_pow_mul', ite_eq_left le_rfl, Nat.sub_self, coeff_add, coeff_C,
      ite_eq_right (by omega : m - τ ≠ 0), zero_add, coeff_C_mul_X_pow, ite_eq_right hne] at h1
    exact mapReverse_ne_zero_coeff0 hQ0 hQrev h1.symm
  refine ⟨by omega, by omega, ⟨u, ?_⟩⟩
  calc q + 1 = m * d := (Nat.div_mul_cancel hd).symm
    _ = 2 * d * u := by rw [show m = 2 * u by omega]; ring

/-- If a trinomial `1 + C c₁ * X ^ i₁ + C c₂ * X ^ i₂` with `0 < i₁ < i₂ < (q + 1) / d` lies in
`cosetPolyClass q d ε σ k i₂ τ lam` with `0 < τ`, then `(τ, i₁, i₂, lam, c₁, c₂)` satisfies one of
the two split-self-dual regimes of Lemma 4.5. -/
theorem trinomial_tau_pos_params {E : Type*} [Field E] {q d : ℕ}
    (ε : E) (σ : E →+* E) (k : ZMod d)
    {i₁ i₂ : ℕ} (hi₁_pos : 0 < i₁) (hi₁_lt_i₂ : i₁ < i₂) (hi₂_lt : i₂ < (q + 1) / d)
    {c₁ c₂ lam : E} (hc₁ : c₁ ≠ 0)
    {τ : ℕ} (hτ_pos : 0 < τ)
    (hL : (1 + C c₁ * X ^ i₁ + C c₂ * X ^ i₂ : E[X]) ∈ cosetPolyClass q d ε σ k i₂ τ lam) :
    (τ = i₂ ∧ i₁ + i₂ = (q + 1) / d ∧ lam = 1 ∧ σ c₂ = ε ^ k.val * c₁) ∨
      (τ = (q + 1) / d - i₂ ∧ 2 * i₂ - i₁ = (q + 1) / d ∧ lam = σ c₁ ∧
        σ c₂ = lam * ε ^ k.val * c₂) := by
  rcases hL with ⟨_, hrange, hbody⟩
  rw [ite_eq_right hτ_pos.ne'] at hbody
  rcases hrange.resolve_left hτ_pos.ne' with ⟨hlo, hhi⟩
  rcases hbody with ⟨_, P, Q, hP0, hQ0, hdecomp, hPdeg, hPrev, hQdeg, hQrev⟩
  set m := (q + 1) / d
  have hQ0_ne : Q.coeff 0 ≠ 0 := mapReverse_ne_zero_coeff0 hQ0 hQrev
  have hcs (n : ℕ) :
      (if n = 0 then (1 : E) else 0) + (if n = i₁ then c₁ else 0) + (if n = i₂ then c₂ else 0) =
        P.coeff n + (X ^ (m - τ) * Q).coeff n := by
    simpa only [coeff_add, coeff_one, coeff_C_mul_X_pow] using
      congrArg (fun p : E[X] ↦ p.coeff n) hdecomp
  have hP0_eq : P.coeff 0 = 1 := by
    have h1 := hcs 0
    rw [ite_eq_left rfl, ite_eq_right hi₁_pos.ne, ite_eq_right (by omega : 0 ≠ i₂),
      coeff_eq_zero_of_mul_X_pow_lt Q (by omega : 0 < m - τ)] at h1; simpa using h1.symm
  have hm_Q0 {j : ℕ} (hj0 : j ≠ 0) (hj_cases : j = i₁ ∨ j = i₂) (hP_lt : P.natDegree < m - τ)
      (hc1 : j = i₂ → m - τ ≠ i₁) (hc2 : j = i₁ → m - τ ≠ i₂) :
      m - τ = j ∧ Q.coeff 0 = if j = i₁ then c₁ else c₂ := by
    have hm_eq : m - τ = j := by
      by_contra hne; have h1 := hcs (m - τ)
      have hne1 : m - τ ≠ i₁ :=
        fun h ↦ hj_cases.elim (fun hj1 ↦ hne (h.trans hj1.symm)) (fun hj2 ↦ hc1 hj2 h)
      have hne2 : m - τ ≠ i₂ :=
        fun h ↦ hj_cases.elim (fun hj1 ↦ hc2 hj1 h) (fun hj2 ↦ hne (h.trans hj2.symm))
      rw [ite_eq_right (by omega : m - τ ≠ 0), ite_eq_right hne1, ite_eq_right hne2,
        coeff_eq_zero_of_natDegree_lt hP_lt, coeff_X_pow_mul', ite_eq_left le_rfl,
        Nat.sub_self] at h1
      exact hQ0_ne (by simpa using h1.symm)
    have h1 := hcs (m - τ)
    rw [coeff_eq_zero_of_natDegree_lt hP_lt, coeff_X_pow_mul', ite_eq_left le_rfl, Nat.sub_self,
      hm_eq, ite_eq_right hj0] at h1
    rcases hj_cases with rfl | rfl
    · rw [ite_eq_left rfl, ite_eq_right hi₁_lt_i₂.ne] at h1; rw [ite_eq_left rfl]
      exact ⟨hm_eq, by simpa using h1.symm⟩
    · rw [ite_eq_right hi₁_lt_i₂.ne', ite_eq_left rfl] at h1; rw [ite_eq_right hi₁_lt_i₂.ne']
      exact ⟨hm_eq, by simpa using h1.symm⟩
  by_cases hPi₁ : P.coeff i₁ = 0
  · left
    have hP_deg0 : P.natDegree = 0 := by
      by_contra hne0; have h1 := hcs P.natDegree
      by_cases hni₁ : P.natDegree = i₁
      · exact leadingCoeff_ne_zero.mpr hP0 (by rw [leadingCoeff, hni₁]; exact hPi₁)
      · by_cases hni₂ : P.natDegree = i₂
        · exact leadingCoeff_ne_zero.mpr hP0
            (by rw [leadingCoeff, hni₂]; exact coeff_eq_zero_of_natDegree_lt (by omega))
        · rw [ite_eq_right hne0, ite_eq_right hni₁, ite_eq_right hni₂,
            coeff_eq_zero_of_mul_X_pow_lt Q (by omega : P.natDegree < m - τ)] at h1
          exact leadingCoeff_ne_zero.mpr hP0 (by simpa using h1.symm)
    have hlam_one : lam = 1 := by
      have h1 := congrArg (fun p : E[X] ↦ p.coeff 0) hPrev
      rw [eq_C_of_natDegree_eq_zero hP_deg0, hP0_eq, mapReverse_C, map_one, C_1, coeff_one,
        ite_eq_left rfl, coeff_C_mul, coeff_one, ite_eq_left rfl, mul_one] at h1; exact h1.symm
    have hne2_left : m - τ ≠ i₂ := fun h2 ↦ hc₁ (by
      have h1 := hcs i₁
      rw [ite_eq_right hi₁_pos.ne', ite_eq_left rfl, ite_eq_right hi₁_lt_i₂.ne, hPi₁,
        coeff_eq_zero_of_mul_X_pow_lt Q (by rw [h2]; exact hi₁_lt_i₂)] at h1; simpa using h1)
    obtain ⟨hm_sub_eq, hQ0_eq⟩ := hm_Q0 hi₁_pos.ne' (Or.inl rfl) (by omega)
      (fun h ↦ absurd h hi₁_lt_i₂.ne) (fun _ ↦ hne2_left)
    rw [ite_eq_left rfl] at hQ0_eq
    have hQtop_eq : Q.coeff Q.natDegree = c₂ := by
      have h1 := hcs (m - τ + Q.natDegree)
      rw [coeff_eq_zero_of_natDegree_lt (by omega : P.natDegree < m - τ + Q.natDegree),
        coeff_X_pow_mul', ite_eq_left (Nat.le_add_right _ _), Nat.add_sub_cancel_left,
        show m - τ + Q.natDegree = i₂ by omega, ite_eq_right (by omega : i₂ ≠ 0),
        ite_eq_right (by omega : i₂ ≠ i₁), ite_eq_left rfl] at h1; simpa using h1.symm
    have hrel : σ c₂ = ε ^ k.val * c₁ := by
      have h1 := congrArg (fun p : E[X] ↦ p.coeff 0) hQrev
      rwa [coeff_mapReverse, ite_eq_left (Nat.zero_le _), Nat.sub_zero, hQtop_eq,
        coeff_C_mul, hQ0_eq, hlam_one, one_mul] at h1
    exact ⟨by omega, by omega, hlam_one, hrel⟩
  · right
    have hP_deg_eq : P.natDegree = i₁ := by
      refine le_antisymm ?_ (le_natDegree_of_ne_zero hPi₁)
      by_contra hgt; have h1 := hcs P.natDegree
      rw [ite_eq_right (by omega : P.natDegree ≠ 0), ite_eq_right (by omega : P.natDegree ≠ i₁),
        ite_eq_right (by omega : P.natDegree ≠ i₂),
        coeff_eq_zero_of_mul_X_pow_lt Q (by omega : P.natDegree < m - τ)] at h1
      exact leadingCoeff_ne_zero.mpr hP0 (by simpa using h1.symm)
    obtain ⟨hm_sub_eq, hQ0_eq⟩ := hm_Q0 (by omega) (Or.inr rfl) (by omega)
      (fun _ ↦ by omega) (fun h ↦ absurd h hi₁_lt_i₂.ne')
    rw [ite_eq_right (by omega : i₂ ≠ i₁)] at hQ0_eq
    have hPtop_eq : P.coeff P.natDegree = c₁ := by
      have h1 := hcs i₁
      rw [ite_eq_right hi₁_pos.ne', ite_eq_left rfl, ite_eq_right (by omega : i₁ ≠ i₂),
        coeff_eq_zero_of_mul_X_pow_lt Q (by omega : i₁ < m - τ), ← hP_deg_eq] at h1
      simpa using h1.symm
    have hlam_eq : lam = σ c₁ := by
      have h1 := congrArg (fun p : E[X] ↦ p.coeff 0) hPrev
      rw [coeff_mapReverse, ite_eq_left (Nat.zero_le _), Nat.sub_zero, hPtop_eq,
        coeff_C_mul, hP0_eq, mul_one] at h1; exact h1.symm
    have hrel : σ c₂ = lam * ε ^ k.val * c₂ := by
      have h1 := congrArg (fun p : E[X] ↦ p.coeff 0) hQrev
      rwa [coeff_mapReverse, show Q.natDegree = 0 by omega, ite_eq_left (Nat.zero_le _),
        Nat.sub_zero, hQ0_eq, coeff_C_mul, hQ0_eq] at h1
    exact ⟨by omega, by omega, hlam_eq, hrel⟩

/-- If `ZMod d = K_A ∪ K_B` with `K_A, K_B` nonempty and `c_A * k = u` on `K_A`, `c_B * k = v` on
`K_B` for nonzero `c_A, c_B : ZMod d`, then `2 ∣ d`, `c_A = c_B = d / 2`, `{u, v} = {0, d / 2}`,
and `K_A, K_B` are the two cosets of `2 ℤ / d ℤ`. -/
theorem two_coset_partition_even_d {d : ℕ} [NeZero d]
    {K_A K_B : Set (ZMod d)} (hunion : K_A ∪ K_B = Set.univ)
    (hA_ne : K_A.Nonempty) (hB_ne : K_B.Nonempty)
    {c_A c_B u v : ZMod d} (hcA : c_A ≠ 0) (hcB : c_B ≠ 0)
    (hKA : ∀ k ∈ K_A, c_A * k = u) (hKB : ∀ k ∈ K_B, c_B * k = v) :
    2 ∣ d ∧ c_A = ((d / 2 : ℕ) : ZMod d) ∧ c_B = ((d / 2 : ℕ) : ZMod d) ∧
      ((u = 0 ∧ v = ((d / 2 : ℕ) : ZMod d)) ∨ (u = ((d / 2 : ℕ) : ZMod d) ∧ v = 0)) ∧
      K_A = {k : ZMod d | c_A * k = u} ∧ K_B = {k : ZMod d | c_B * k = v} := by
  classical
  have hd_pos : 0 < d := NeZero.pos d
  let fiber (c w : ZMod d) : Finset (ZMod d) := Finset.univ.filter fun k : ZMod d ↦ c * k = w
  have hshift (c w : ZMod d) {k₀ : ZMod d} (hk₀ : c * k₀ = w) :
      (fiber c w).card = (fiber c 0).card := by
    have hmap : fiber c w = (fiber c 0).map (Equiv.addRight k₀).toEmbedding := by
      ext k; simp only [fiber, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map,
        Equiv.coe_toEmbedding, Equiv.coe_addRight]
      exact ⟨fun hk ↦ ⟨k - k₀, by rw [mul_sub, hk, hk₀, sub_self], sub_add_cancel k k₀⟩,
        by rintro ⟨y, hy, rfl⟩; rw [mul_add, hy, hk₀, zero_add]⟩
    rw [hmap, Finset.card_map]
  have hdisj0 (c : ZMod d) (hc : c ≠ 0) : Disjoint (fiber c 0) (fiber c c) :=
    Finset.disjoint_left.mpr fun _ h0 hc' ↦
      hc ((Finset.mem_filter.mp hc').2.symm.trans (Finset.mem_filter.mp h0).2)
  have hle (c w : ZMod d) (hc : c ≠ 0) : (fiber c w).card ≤ d / 2 := by
    have h1 := Finset.card_le_card (Finset.subset_univ (fiber c 0 ∪ fiber c c))
    rw [Finset.card_union_of_disjoint (hdisj0 c hc), hshift c c (mul_one c),
      Finset.card_univ, ZMod.card] at h1
    rcases (fiber c w).eq_empty_or_nonempty with hemp | ⟨k₀, hk₀⟩
    · simp [hemp]
    · rw [hshift c w (Finset.mem_filter.mp hk₀).2]; omega
  have hunion_AB : fiber c_A u ∪ fiber c_B v = Finset.univ := by
    ext k; simp only [fiber, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
    exact iff_true_intro ((by rw [hunion]; trivial : k ∈ K_A ∪ K_B).elim
      (Or.inl ∘ hKA k) (Or.inr ∘ hKB k))
  have hSA_le := hle c_A u hcA; have hSB_le := hle c_B v hcB
  have hcu : (fiber c_A u ∪ fiber c_B v).card = d := by rw [hunion_AB, Finset.card_univ, ZMod.card]
  have hca := Finset.card_union_add_card_inter (fiber c_A u) (fiber c_B v)
  have h2d : 2 ∣ d := ⟨d / 2, by omega⟩
  have hdisj : Disjoint (fiber c_A u) (fiber c_B v) := by
    rw [Finset.disjoint_iff_inter_eq_empty, ← Finset.card_eq_zero]; omega
  have hSA : (fiber c_A u).card = d / 2 := by omega
  have hSB : (fiber c_B v).card = d / 2 := by omega
  have hK_eq {K₁ K₂ : Set (ZMod d)} (hu : K₁ ∪ K₂ = Set.univ) {c₁ c₂ w₁ w₂ : ZMod d}
      (hdj : Disjoint (fiber c₁ w₁) (fiber c₂ w₂)) (h1 : ∀ k ∈ K₁, c₁ * k = w₁)
      (h2 : ∀ k ∈ K₂, c₂ * k = w₂) : K₁ = {k : ZMod d | c₁ * k = w₁} := by
    ext k; refine ⟨h1 k, fun hk ↦ ?_⟩
    rcases (by rw [hu]; trivial : k ∈ K₁ ∪ K₂) with ha | hb
    · exact ha
    · exact absurd (Finset.mem_filter.mpr ⟨Finset.mem_univ k, h2 k hb⟩)
        (Finset.disjoint_left.mp hdj (Finset.mem_filter.mpr ⟨Finset.mem_univ k, hk⟩))
  have hhalf (c w : ZMod d) (hc : c ≠ 0) (hS : (fiber c w).card = d / 2) :
      c = ((d / 2 : ℕ) : ZMod d) := by
    obtain ⟨k₀, hk₀⟩ := Finset.card_pos.mp (by omega : 0 < (fiber c w).card)
    have hS0 : (fiber c 0).card = d / 2 := (hshift c w (Finset.mem_filter.mp hk₀).2).symm.trans hS
    have hcov : fiber c 0 ∪ fiber c c = Finset.univ := eq_univ_of_card (fiber c 0 ∪ fiber c c) (by
      rw [Finset.card_union_of_disjoint (hdisj0 c hc), hS0,
        (hshift c c (mul_one c)).trans hS0, ZMod.card]; omega)
    have h2m : (2 : ZMod d) ∈ fiber c 0 ∪ fiber c c := hcov ▸ Finset.mem_univ _
    simp only [fiber, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and] at h2m
    have h2c : 2 * c = 0 := h2m.elim (by linear_combination ·)
      (fun h ↦ absurd (by linear_combination h : c = 0) hc)
    have hvd : d ∣ c.val * 2 := by
      rw [← ZMod.natCast_eq_zero_iff, Nat.cast_mul, Nat.cast_ofNat, ZMod.natCast_zmod_val,
        mul_comm]; exact h2c
    have hc_lt := ZMod.val_lt c
    have hc_pos : 0 < c.val :=
      Nat.pos_of_ne_zero fun h0 ↦ hc (ZMod.val_injective d (by rw [ZMod.val_zero, h0]))
    rcases hvd with ⟨m, hm⟩; have hm1 : m = 1 := by nlinarith
    rw [← ZMod.natCast_zmod_val c, show c.val = d / 2 by rw [hm1, mul_one] at hm; omega]
  have hcA_eq := hhalf c_A u hcA hSA; have hcB_eq := hhalf c_B v hcB hSB
  obtain ⟨kA, hkA⟩ := hA_ne; obtain ⟨kB, hkB⟩ := hB_ne
  have hkA_u : ((d / 2 : ℕ) : ZMod d) * kA = u := hcA_eq ▸ hKA kA hkA
  have hkB_v : ((d / 2 : ℕ) : ZMod d) * kB = v := hcB_eq ▸ hKB kB hkB
  have hvc (k : ZMod d) :
      ((d / 2 : ℕ) : ZMod d) * k = 0 ∨ ((d / 2 : ℕ) : ZMod d) * k = ((d / 2 : ℕ) : ZMod d) := by
    rw [← ZMod.natCast_zmod_val k, ← Nat.cast_mul]
    have h2de : d / 2 * 2 = d := Nat.div_mul_cancel h2d
    rcases Nat.even_or_odd k.val with ⟨m, hm⟩ | ⟨m, hm⟩
    · left; rw [ZMod.natCast_eq_zero_iff]; exact ⟨m, by rw [hm, ← two_mul, ← mul_assoc, h2de]⟩
    · right; rw [← sub_eq_zero, ← Nat.cast_sub (Nat.le_mul_of_pos_right _ (by omega)),
        ZMod.natCast_eq_zero_iff]
      exact ⟨m, by rw [hm, mul_add, mul_one, Nat.add_sub_cancel, ← mul_assoc, h2de]⟩
  have hne : u ≠ v := fun huv ↦ Finset.disjoint_left.mp hdisj
    (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hKA kA hkA⟩)
    (Finset.mem_filter.mpr ⟨Finset.mem_univ _, by rw [hcB_eq, ← hcA_eq, hKA kA hkA, huv]⟩)
  refine ⟨h2d, hcA_eq, hcB_eq, ?_, hK_eq hunion hdisj hKA hKB,
    hK_eq (Set.union_comm K_A K_B ▸ hunion) hdisj.symm hKB hKA⟩
  rcases hvc kA with hA0 | hA1 <;> rcases hvc kB with hB0 | hB1
  · exact absurd (hkA_u.symm.trans (hA0.trans hB0.symm |>.trans hkB_v)) hne
  · exact Or.inl ⟨hkA_u.symm.trans hA0, hkB_v.symm.trans hB1⟩
  · exact Or.inr ⟨hkA_u.symm.trans hA1, hkB_v.symm.trans hB0⟩
  · exact absurd (hkA_u.symm.trans (hA1.trans hB1.symm |>.trans hkB_v)) hne

/-- In a field of characteristic `≠ 2`, no sixth root of unity satisfies `1 ± y - y ^ 2 = 0`. -/
theorem not_six_root_quadratic {E : Type*} [Field E] (h2 : (2 : E) ≠ 0)
    {y : E} (hy6 : y ^ 6 = 1) (heq : 1 + y - y ^ 2 = 0 ∨ 1 - y - y ^ 2 = 0) : False := by
  have hsigned (s : E) (hs2 : s ^ 2 = 1) (hy : 1 + s * y - y ^ 2 = 0) : False := by
    have hy2 : y ^ 2 = 1 + s * y := by linear_combination -hy
    have hy4 : y ^ 4 = 2 + 3 * s * y := by
      rw [show y ^ 4 = (y ^ 2) ^ 2 by ring, hy2]; linear_combination y ^ 2 * hs2 + hy2
    have hy6' : y ^ 6 = 5 + 8 * s * y := by
      rw [show y ^ 6 = y ^ 2 * y ^ 4 by ring, hy2, hy4]
      linear_combination 3 * y ^ 2 * hs2 + 3 * hy2
    have h2sy : 2 * s * y = -1 := by
      have h0 := (mul_eq_zero.mp (by linear_combination hy6 - hy6' :
        (2 * 2 : E) * (2 * s * y + 1) = 0)).resolve_left (mul_ne_zero h2 h2)
      linear_combination h0
    have h4y2 : (2 * s * y) ^ 2 = 1 := by rw [h2sy]; ring
    exact one_ne_zero
      (by linear_combination h4y2 - 4 * y ^ 2 * hs2 - 4 * hy2 - 2 * h2sy : (1 : E) = 0)
  exact heq.elim (fun h ↦ hsigned 1 (one_pow 2) (by linear_combination h))
    (fun h ↦ hsigned (-1) neg_one_sq (by linear_combination h))

/-- A trinomial `C c₀ + C c₁ * X ^ l + C c₂ * X ^ (2 * l)` with `l > 0` and `c₂ ≠ 0` is
`σ`-conjugate self-dual with constant `c ≠ 0` when `σ c₂ = c * c₀`, `σ c₁ = c * c₁`,
and `σ c₀ = c * c₂`. -/
theorem isConjSelfDual_trinomial_two_mul {E : Type*} [Field E]
    {σ : E →+* E} {c₀ c₁ c₂ c : E} (hc₂ : c₂ ≠ 0) (hc : c ≠ 0) {l : ℕ} (hl : 0 < l)
    (h0 : σ c₂ = c * c₀) (h1 : σ c₁ = c * c₁) (h2 : σ c₀ = c * c₂) :
    (C c₀ + C c₁ * X ^ l + C c₂ * X ^ (2 * l) : E[X]).IsConjSelfDual σ := by
  let f : E[X] := C c₀ + C c₁ * X ^ l + C c₂ * X ^ (2 * l)
  have hf_deg : f.natDegree = 2 * l := by
    have hlt2 : (C c₀ + C c₁ * X ^ l : E[X]).natDegree < (C c₂ * X ^ (2 * l)).natDegree := by
      have hd2 : (C c₂ * X ^ (2 * l)).natDegree = 2 * l := by compute_degree!
      rw [hd2]; exact (natDegree_add_le _ _).trans_lt
        (max_lt (by simp; omega) ((natDegree_C_mul_X_pow_le c₁ l).trans_lt (by omega)))
    dsimp only [f]; rw [natDegree_add_eq_right_of_natDegree_lt hlt2]; compute_degree!
  refine ⟨c, hc, ?_⟩
  ext n; rw [coeff_mapReverse, hf_deg, coeff_C_mul]
  have hf_coeff (m : ℕ) : f.coeff m =
      (if m = 0 then c₀ else 0) + (if m = l then c₁ else 0) + (if m = 2 * l then c₂ else 0) := by
    simp only [f, coeff_add, coeff_C, coeff_C_mul_X_pow]
  by_cases hn : n ≤ 2 * l
  · rw [ite_eq_left hn, hf_coeff (2 * l - n), hf_coeff n, map_add, map_add]
    by_cases hn0 : n = 0
    · rw [hn0]; simp [hl.ne, hl.ne', h0]
    · by_cases hnl : n = l
      · rw [hnl, show 2 * l - l = l by omega]; simp [hl.ne', h1]
      · by_cases hn2l : n = 2 * l
        · rw [hn2l]; simp [hl.ne, hl.ne', h2]
        · rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega),
            ite_eq_right hn0, ite_eq_right hnl, ite_eq_right hn2l]; simp
  · rw [ite_eq_right hn, hf_coeff n, ite_eq_right (by omega), ite_eq_right (by omega),
      ite_eq_right (by omega)]; simp

/-- If `a ≡ b [MOD m]`, then `(X ^ m - 1 : E[X]) ∣ (X ^ a - X ^ b : E[X])`. -/
theorem X_pow_sub_one_dvd_X_pow_sub_of_modEq {E : Type*} [CommRing E] {m a b : ℕ}
    (_hm : 0 < m) (hab : a ≡ b [MOD m]) :
    (X ^ m - 1 : E[X]) ∣ (X ^ a - X ^ b : E[X]) := by
  wlog hle : b ≤ a generalizing a b
  · rw [← neg_sub (X ^ b : E[X]) (X ^ a)]; exact dvd_neg.mpr (this hab.symm (by omega))
  rcases (Nat.modEq_iff_dvd' hle).mp hab.symm with ⟨c, _⟩
  rcases (by rw [pow_mul]; simpa only [one_pow] using sub_dvd_pow_sub_pow (X ^ m : E[X]) 1 c :
    (X ^ m - 1 : E[X]) ∣ (X ^ (m * c) - 1 : E[X])) with ⟨q, hq⟩
  refine ⟨X ^ b * q, ?_⟩
  calc (X ^ a - X ^ b : E[X]) = X ^ b * (X ^ (m * c) - 1) := by
        rw [show a = b + m * c by omega, pow_add]; ring
    _ = (X ^ m - 1) * (X ^ b * q) := by rw [hq]; ring

end CyclotomicAndCosetHelpers

/-! ### 5. Trinomial Coefficient Matrix, Case 1, and Partition/Coefficient Helpers -/

section TrinomialMatrixAndHelpers

/-- The $((q + 1) / d) \times d$ coefficient matrix for
$h(X) = 1 + a X^{i_1 + j_1 (q + 1) / d} + b X^{i_2 + j_2 (q + 1) / d}$ with entries `1` at
`(0, 0)`, `a` at `(i₁, j₁)`, `b` at `(i₂, j₂)`, and `0` elsewhere. -/
def trinomialCoeffMatrix {E : Type*} [Semiring E] (q d : ℕ) (a b : E)
    (i₁ : Fin ((q + 1) / d)) (j₁ : Fin d)
    (i₂ : Fin ((q + 1) / d)) (j₂ : Fin d) :
    Matrix (Fin ((q + 1) / d)) (Fin d) E :=
  Matrix.of fun i j ↦
    if i.1 = 0 ∧ j.1 = 0 then 1
    else if i = i₁ ∧ j = j₁ then a
    else if i = i₂ ∧ j = j₂ then b
    else 0

/-- Definitional unfolding of `trinomialCoeffMatrix`. -/
theorem trinomialCoeffMatrix_def {E : Type*} [Semiring E] (q d : ℕ) (a b : E)
    (i₁ : Fin ((q + 1) / d)) (j₁ : Fin d)
    (i₂ : Fin ((q + 1) / d)) (j₂ : Fin d) :
    trinomialCoeffMatrix q d a b i₁ j₁ i₂ j₂ =
      Matrix.of fun i j ↦
        if i.1 = 0 ∧ j.1 = 0 then 1
        else if i = i₁ ∧ j = j₁ then a
        else if i = i₂ ∧ j = j₂ then b
        else 0 :=
  rfl

/-- Entrywise formula for `trinomialCoeffMatrix`. -/
@[simp, grind =]
theorem trinomialCoeffMatrix_apply {E : Type*} [Semiring E] (q d : ℕ) (a b : E)
    (i₁ : Fin ((q + 1) / d)) (j₁ : Fin d)
    (i₂ : Fin ((q + 1) / d)) (j₂ : Fin d)
    (i : Fin ((q + 1) / d)) (j : Fin d) :
    trinomialCoeffMatrix q d a b i₁ j₁ i₂ j₂ i j =
      if i.1 = 0 ∧ j.1 = 0 then 1
      else if i = i₁ ∧ j = j₁ then a
      else if i = i₂ ∧ j = j₂ then b
      else 0 :=
  rfl

/-- For distinct nonzero index pairs `(i₁, j₁)` and `(i₂, j₂)`, the index polynomial of
`trinomialCoeffMatrix q d a b i₁ j₁ i₂ j₂` is
$1 + a X^{i_1 + j_1 (q + 1) / d} + b X^{i_2 + j_2 (q + 1) / d}$. -/
theorem cosetIndexPoly_trinomialCoeffMatrix {E : Type*} [Semiring E] {q d : ℕ}
    {i₁ i₂ : Fin ((q + 1) / d)} {j₁ j₂ : Fin d}
    (h10 : (i₁.1, j₁.1) ≠ (0, 0)) (h20 : (i₂.1, j₂.1) ≠ (0, 0))
    (h12 : (i₁, j₁) ≠ (i₂, j₂)) (a b : E) :
    cosetIndexPoly q d (trinomialCoeffMatrix q d a b i₁ j₁ i₂ j₂) =
      1 + C a * X ^ (i₁.1 + j₁.1 * ((q + 1) / d)) +
        C b * X ^ (i₂.1 + j₂.1 * ((q + 1) / d)) := by
  let p₀ : Fin ((q + 1) / d) × Fin d := (⟨0, Nat.zero_lt_of_lt i₁.2⟩, ⟨0, Nat.zero_lt_of_lt j₁.2⟩)
  have hp01 : p₀ ≠ (i₁, j₁) := fun h ↦
    h10 (Prod.ext (congrArg (·.1.1) h.symm) (congrArg (·.2.1) h.symm))
  have hp02 : p₀ ≠ (i₂, j₂) := fun h ↦
    h20 (Prod.ext (congrArg (·.1.1) h.symm) (congrArg (·.2.1) h.symm))
  have hnot1 : ¬ (i₁.1 = 0 ∧ j₁.1 = 0) := fun h ↦ h10 (Prod.ext h.1 h.2)
  have hnot2 : ¬ (i₂.1 = 0 ∧ j₂.1 = 0) := fun h ↦ h20 (Prod.ext h.1 h.2)
  have hnot21 : ¬ (i₂ = i₁ ∧ j₂ = j₁) := fun h ↦ h12.symm (Prod.ext h.1 h.2)
  rw [cosetIndexPoly_def, ← Fintype.sum_prod_type',
    ← Finset.sum_subset (Finset.subset_univ ({p₀, (i₁, j₁), (i₂, j₂)} : Finset _))]
  · rw [Finset.sum_insert, Finset.sum_insert, Finset.sum_singleton]
    · simp [p₀, hnot1, hnot2, hnot21, C_mul_X_pow_eq_monomial, add_assoc]
    · simp [h12]
    · simp [hp01, hp02]
  · intro x _ hx
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hx
    have h0 : ¬ (x.1.1 = 0 ∧ x.2.1 = 0) := fun h ↦ hx.1 (Prod.ext (Fin.ext h.1) (Fin.ext h.2))
    have h1 : ¬ (x.1 = i₁ ∧ x.2 = j₁) := fun h ↦ hx.2.1 (Prod.ext h.1 h.2)
    have h2 : ¬ (x.1 = i₂ ∧ x.2 = j₂) := fun h ↦ hx.2.2 (Prod.ext h.1 h.2)
    simp [trinomialCoeffMatrix_apply, h0, h1, h2]

/-- **Section 4.1, Case 1 ($i_1 = i_2 = 0$)**: over a finite field $E$ of cardinality $|E| = q^2$
with $d \mid q + 1$ and $r > 0$, $X^r (1 + a X^{j_1 (q^2 - 1) / d} + b X^{j_2 (q^2 - 1) / d})$
permutes $E$ if and only if $\gcd(r, (q^2 - 1) / d) = 1$ and
$x \mapsto x^r (1 + a x^{j_1} + b x^{j_2})^{(q^2 - 1) / d}$ permutes $\mu_d(E)$. -/
theorem isPermutation_trinomial_case1_iff {E : Type*} [Field E] [Finite E] {q d : ℕ}
    (hq : Nat.card E = q ^ 2) (hd : d ∣ q + 1) {r : ℕ} (hr : 0 < r)
    (j₁ j₂ : Fin d) (a b : E) :
    (X ^ r * (1 + C a * X ^ (j₁.1 * ((q ^ 2 - 1) / d)) +
        C b * X ^ (j₂.1 * ((q ^ 2 - 1) / d)))).IsPermutation ↔
      Nat.Coprime r ((q ^ 2 - 1) / d) ∧
        Set.BijOn (fun x : E ↦ x ^ r * (1 + a * x ^ j₁.1 + b * x ^ j₂.1) ^ ((q ^ 2 - 1) / d))
          {x : E | x ^ d = 1} {x : E | x ^ d = 1} := by
  let h : E[X] := 1 + C a * X ^ j₁.1 + C b * X ^ j₂.1
  have hcomp :
      X ^ r * (1 + C a * X ^ (j₁.1 * ((q ^ 2 - 1) / d)) +
          C b * X ^ (j₂.1 * ((q ^ 2 - 1) / d))) =
        X ^ r * h.comp (X ^ ((Nat.card E - 1) / d)) := by
    simp only [h, hq, add_comp, one_comp, mul_comp, C_comp, X_pow_comp, ← pow_mul,
      mul_comm ((q ^ 2 - 1) / d)]
  have heval :
      (fun x : E ↦ x ^ r * (h.eval x) ^ ((Nat.card E - 1) / d)) =
        (fun x : E ↦ x ^ r * (1 + a * x ^ j₁.1 + b * x ^ j₂.1) ^ ((q ^ 2 - 1) / d)) := by
    ext x; simp [h, hq]
  rw [hcomp, isPermutation_X_pow_mul_comp_X_pow_div_iff hr
    (dvd_trans hd (add_one_dvd_natCard_sub_one_of_natCard_eq_sq hq)) h, heval, hq]

/-- **Partition $\mathbb{Z} / d \mathbb{Z} = K_0 \sqcup K_1 \sqcup K_2$**: when $(q + 1) / d = 3$
($i_1 = 1$, $i_2 = 2$) and $\gcd(e_k, 3) = 1$, the residue of $r \pmod 3$ forces one of
$K_0, K_1, K_2$ to be empty. -/
theorem trinomial_case3_split_partition {d r : ℕ}
    {K₀ K₁ K₂ : Set (ZMod d)} {e : ZMod d → ℕ}
    (he_cop : ∀ k : ZMod d, Nat.Coprime (e k) 3)
    (hK₀ : ∀ k ∈ K₀, 2 ≤ r ∧ e k = r - 2)
    (hK₁ : ∀ k ∈ K₁, e k = r)
    (hK₂ : ∀ k ∈ K₂, 1 ≤ r ∧ e k = r - 1) :
    (r % 3 = 0 → K₁ = ∅) ∧ (r % 3 = 1 → K₂ = ∅) ∧ (r % 3 = 2 → K₀ = ∅) := by
  refine ⟨fun hr0 ↦ Set.eq_empty_of_forall_notMem fun k hk ↦ ?_,
    fun hr1 ↦ Set.eq_empty_of_forall_notMem fun k hk ↦ ?_,
    fun hr2 ↦ Set.eq_empty_of_forall_notMem fun k hk ↦ ?_⟩
  · exact Nat.not_coprime_of_dvd_of_dvd (by decide : 1 < 3) ⟨r / 3, by omega⟩ (dvd_refl 3)
      (hK₁ k hk ▸ he_cop k)
  · obtain ⟨hr, he⟩ := hK₂ k hk
    exact Nat.not_coprime_of_dvd_of_dvd (by decide : 1 < 3) ⟨(r - 1) / 3, by omega⟩ (dvd_refl 3)
      (he ▸ he_cop k)
  · obtain ⟨hr, he⟩ := hK₀ k hk
    exact Nat.not_coprime_of_dvd_of_dvd (by decide : 1 < 3) ⟨(r - 2) / 3, by omega⟩ (dvd_refl 3)
      (he ▸ he_cop k)

private lemma case3_three_q1_props {E : Type*} [Field E] [Finite E] {q d : ℕ}
    (hq : Nat.card E = q ^ 2) (hd : d ∣ q + 1) (hm3 : (q + 1) / d = 3)
    {ε : E} (hε : IsPrimitiveRoot ε d) :
    3 * d = q + 1 ∧
      (∀ z : ℤ, (ε ^ z) ^ d = 1) ∧
      (∀ z : ℤ, (ε ^ z) ^ (q + 1) = 1) ∧
      (∀ x : E, x ≠ 0 → (x ^ (1 - (q : ℤ))) ^ (q + 1) = 1) ∧
      (∀ x : E, x ≠ 0 → x ^ (q + 1) = 1 → x ^ (1 - (q : ℤ)) = x ^ 2 ∧ x ^ q = x⁻¹) := by
  have hq1 : 3 * d = q + 1 := by have := Nat.div_mul_cancel hd; rw [hm3] at this; exact this
  have hepsd (z : ℤ) : (ε ^ z) ^ d = 1 := by
    rw [← zpow_natCast, ← zpow_mul, mul_comm, zpow_mul, zpow_natCast, hε.pow_eq_one, one_zpow]
  refine ⟨hq1, hepsd, fun z ↦ ?_, fun x hx ↦ ?_, fun x hx hxq ↦ ?_⟩
  · rw [← hq1, pow_mul', hepsd z, one_pow]
  · have h1 := pow_card_sub_one_div_pow_eq_one hq (one_dvd (q + 1)) hx
    rw [Nat.div_one, pow_one] at h1
    rw [← zpow_natCast, ← zpow_mul,
      show (1 - (q : ℤ)) * ((q + 1 : ℕ) : ℤ) = -((q ^ 2 - 1 : ℕ) : ℤ) by
        push_cast [Nat.cast_sub (show 1 ≤ q ^ 2 by nlinarith [two_le_of_natCard_eq_sq hq])]; ring,
      zpow_neg, zpow_natCast, h1, inv_one]
  · have hqinv : x ^ q = x⁻¹ :=
      mul_right_cancel₀ hx (by rw [← pow_succ, hxq, inv_mul_cancel₀ hx])
    refine ⟨?_, hqinv⟩
    rw [sub_eq_add_neg, zpow_add₀ hx, zpow_one, zpow_neg, zpow_natCast, hqinv, inv_inv, sq]

/-- **Lemma 4.7, Equation (4.4)**: when $(q + 1) / d = 3$, equivalence of the $K_0$–$K_1$
coefficient relations. -/
theorem trinomial_case3_coeff_equiv_01 {E : Type*} [Field E] [Finite E] {q d : ℕ}
    (hq : Nat.card E = q ^ 2) (hd : d ∣ q + 1) (hm3 : (q + 1) / d = 3)
    {ε : E} (hε : IsPrimitiveRoot ε d) {a b : E} (ha : a ≠ 0) (hb : b ≠ 0)
    (j₁ j₂ : ℕ) (k₀ k₁ : ZMod d) :
    (b = a ^ (1 - (q : ℤ)) * ε ^ ((2 * (j₁ : ℤ) - (j₂ : ℤ)) * (k₀.val : ℤ)) ∧
        a = b ^ q * ε ^ (-(((j₁ : ℤ) + (j₂ : ℤ) + 1) * (k₁.val : ℤ)))) ↔
      (a ^ 3 = ε ^ (-((2 * (j₁ : ℤ) - (j₂ : ℤ)) * (k₀.val : ℤ)) -
          ((j₁ : ℤ) + (j₂ : ℤ) + 1) * (k₁.val : ℤ)) ∧
        b = a ^ 2 * ε ^ ((2 * (j₁ : ℤ) - (j₂ : ℤ)) * (k₀.val : ℤ))) := by
  have hd_pos : 0 < d := Nat.pos_of_dvd_of_pos hd (Nat.succ_pos q)
  have hε_ne : ε ≠ 0 := hε.ne_zero hd_pos.ne'
  obtain ⟨hq1_eq, hepsd, heps, h1q, hq1⟩ := case3_three_q1_props hq hd hm3 hε
  set u := (2 * (j₁ : ℤ) - (j₂ : ℤ)) * (k₀.val : ℤ)
  set v := -(((j₁ : ℤ) + (j₂ : ℤ) + 1) * (k₁.val : ℤ))
  refine ⟨fun ⟨hb_eq, ha_eq⟩ ↦ ?_, fun ⟨ha3, hb_eq⟩ ↦ ?_⟩
  · have hbq : b ^ (q + 1) = 1 := by rw [hb_eq, mul_pow, h1q a ha, heps u, mul_one]
    have haq : a ^ (q + 1) = 1 := by rw [ha_eq, mul_pow, ← pow_mul, mul_comm q, pow_mul, hbq,
      one_pow, heps v, mul_one]
    obtain ⟨ha1q, _⟩ := hq1 a ha haq; obtain ⟨_, hbqi⟩ := hq1 b hb hbq
    have hb2 : b = a ^ 2 * ε ^ u := by rw [hb_eq, ha1q]
    refine ⟨?_, hb2⟩
    calc a ^ 3 = a * a ^ 2 := by ring
      _ = (b ^ q * ε ^ v) * a ^ 2 := by rw [← ha_eq]
      _ = (a ^ 2 * ε ^ u)⁻¹ * ε ^ v * a ^ 2 := by rw [hbqi, hb2]
      _ = a⁻¹ ^ 2 * ε ^ (-u) * ε ^ v * a ^ 2 := by rw [mul_inv, ← inv_pow, ← zpow_neg]
      _ = (a⁻¹ ^ 2 * a ^ 2) * (ε ^ (-u) * ε ^ v) := by ring
      _ = ε ^ (-u - ((j₁ : ℤ) + (j₂ : ℤ) + 1) * (k₁.val : ℤ)) := by
          rw [← mul_pow, inv_mul_cancel₀ ha, one_pow, one_mul, ← zpow_add₀ hε_ne]
          congr 1
  · have haq : a ^ (q + 1) = 1 := by
      have : (a ^ 3) ^ d = 1 := by rw [ha3]; exact hepsd _
      rwa [← pow_mul, hq1_eq] at this
    have hbq : b ^ (q + 1) = 1 := by
      rw [hb_eq, mul_pow, ← pow_mul, mul_comm 2, pow_mul, haq, one_pow, heps u, mul_one]
    obtain ⟨ha1q, _⟩ := hq1 a ha haq; obtain ⟨_, hbqi⟩ := hq1 b hb hbq
    refine ⟨by rw [hb_eq, ha1q], ?_⟩
    rw [hbqi, hb_eq, mul_inv, ← inv_pow, ← zpow_neg]
    apply mul_right_cancel₀ (pow_ne_zero 2 ha)
    calc a * a ^ 2 = a ^ 3 := by ring
      _ = ε ^ (-u + v) := by rw [ha3]; congr 1
      _ = (a⁻¹ ^ 2 * a ^ 2) * (ε ^ v * ε ^ (-u)) := by
          rw [← mul_pow, inv_mul_cancel₀ ha, one_pow, one_mul, ← zpow_add₀ hε_ne, add_comm]
      _ = a⁻¹ ^ 2 * ε ^ (-u) * ε ^ v * a ^ 2 := by ring

/-- **Lemma 4.7, Equation (4.5)**: when $(q + 1) / d = 3$, equivalence of the $K_0$–$K_2$
coefficient relations. -/
theorem trinomial_case3_coeff_equiv_02 {E : Type*} [Field E] [Finite E] {q d : ℕ}
    (hq : Nat.card E = q ^ 2) (hd : d ∣ q + 1) (hm3 : (q + 1) / d = 3)
    {ε : E} (hε : IsPrimitiveRoot ε d) {a b : E} (ha : a ≠ 0) (hb : b ≠ 0)
    (j₁ j₂ : ℕ) (k₀ k₂ : ZMod d) :
    (b = a ^ (1 - (q : ℤ)) * ε ^ ((2 * (j₁ : ℤ) - (j₂ : ℤ)) * (k₀.val : ℤ)) ∧
        a = b ^ (1 - (q : ℤ)) * ε ^ ((2 * (j₂ : ℤ) - (j₁ : ℤ) + 1) * (k₂.val : ℤ))) ↔
      (a ^ 3 = ε ^ (-2 * ((2 * (j₁ : ℤ) - (j₂ : ℤ)) * (k₀.val : ℤ)) -
          (2 * (j₂ : ℤ) - (j₁ : ℤ) + 1) * (k₂.val : ℤ)) ∧
        b = a ^ 2 * ε ^ ((2 * (j₁ : ℤ) - (j₂ : ℤ)) * (k₀.val : ℤ))) := by
  have hd_pos : 0 < d := Nat.pos_of_dvd_of_pos hd (Nat.succ_pos q)
  have hε_ne : ε ≠ 0 := hε.ne_zero hd_pos.ne'
  obtain ⟨hq1_eq, hepsd, heps, h1q, hq1⟩ := case3_three_q1_props hq hd hm3 hε
  set u := (2 * (j₁ : ℤ) - (j₂ : ℤ)) * (k₀.val : ℤ)
  set w := (2 * (j₂ : ℤ) - (j₁ : ℤ) + 1) * (k₂.val : ℤ)
  refine ⟨fun ⟨hb_eq, ha_eq⟩ ↦ ?_, fun ⟨ha3, hb_eq⟩ ↦ ?_⟩
  · have hbq : b ^ (q + 1) = 1 := by rw [hb_eq, mul_pow, h1q a ha, heps u, mul_one]
    have haq : a ^ (q + 1) = 1 := by rw [ha_eq, mul_pow, h1q b hb, heps w, mul_one]
    obtain ⟨ha1q, _⟩ := hq1 a ha haq; obtain ⟨hb1q, _⟩ := hq1 b hb hbq
    have hb2 : b = a ^ 2 * ε ^ u := by rw [hb_eq, ha1q]
    refine ⟨?_, hb2⟩
    have hu2 : (ε ^ u) ^ 2 = ε ^ (2 * u) := by
      rw [← zpow_natCast (ε ^ u) 2, ← zpow_mul]; congr 1; push_cast; ring
    have ha_rel : a = a ^ 4 * (ε ^ (2 * u) * ε ^ w) := by
      calc a = b ^ (1 - (q : ℤ)) * ε ^ w := ha_eq
        _ = (a ^ 2 * ε ^ u) ^ 2 * ε ^ w := by rw [hb1q, hb2]
        _ = a ^ 4 * (ε ^ (2 * u) * ε ^ w) := by rw [mul_pow, ← pow_mul, hu2]; ring
    apply mul_right_cancel₀ ha
    calc a ^ 3 * a = a ^ 4 * (ε ^ (2 * u) * ε ^ w) * ε ^ (-2 * u - w) := by
          rw [mul_assoc (a ^ 4), mul_assoc (ε ^ (2 * u)), ← zpow_add₀ hε_ne, ← zpow_add₀ hε_ne,
            show 2 * u + (w + (-2 * u - w)) = 0 by ring, zpow_zero, mul_one]; ring
      _ = ε ^ (-2 * u - w) * a := by rw [← ha_rel]; ring
  · have haq : a ^ (q + 1) = 1 := by
      have : (a ^ 3) ^ d = 1 := by rw [ha3]; exact hepsd _
      rwa [← pow_mul, hq1_eq] at this
    have hbq : b ^ (q + 1) = 1 := by
      rw [hb_eq, mul_pow, ← pow_mul, mul_comm 2, pow_mul, haq, one_pow, heps u, mul_one]
    obtain ⟨ha1q, _⟩ := hq1 a ha haq; obtain ⟨hb1q, _⟩ := hq1 b hb hbq
    refine ⟨by rw [hb_eq, ha1q], ?_⟩
    rw [hb1q, hb_eq, mul_pow, ← pow_mul, show a ^ (2 * 2) = a ^ 3 * a by ring, ha3,
      ← zpow_natCast (ε ^ u) 2, ← zpow_mul, mul_right_comm (ε ^ (-2 * u - w)), ← zpow_add₀ hε_ne]
    have hexp : (-2 * u - w) + u * (2 : ℕ) = -w := by push_cast; ring
    rw [hexp, mul_right_comm (ε ^ (-w)), ← zpow_add₀ hε_ne, neg_add_cancel, zpow_zero, one_mul]

/-- **Lemma 4.7, Equation (4.6)**: when $(q + 1) / d = 3$, equivalence of the $K_1$–$K_2$
coefficient relations. -/
theorem trinomial_case3_coeff_equiv_12 {E : Type*} [Field E] [Finite E] {q d : ℕ}
    (hq : Nat.card E = q ^ 2) (hd : d ∣ q + 1) (hm3 : (q + 1) / d = 3)
    {ε : E} (hε : IsPrimitiveRoot ε d) {a b : E} (_ha : a ≠ 0) (hb : b ≠ 0)
    (j₁ j₂ : ℕ) (k₁ k₂ : ZMod d) :
    (a = b ^ q * ε ^ (-(((j₁ : ℤ) + (j₂ : ℤ) + 1) * (k₁.val : ℤ))) ∧
        a = b ^ (1 - (q : ℤ)) * ε ^ ((2 * (j₂ : ℤ) - (j₁ : ℤ) + 1) * (k₂.val : ℤ))) ↔
      (b ^ 3 = ε ^ (-(((j₁ : ℤ) + (j₂ : ℤ) + 1) * (k₁.val : ℤ)) -
          (2 * (j₂ : ℤ) - (j₁ : ℤ) + 1) * (k₂.val : ℤ)) ∧
        a = b⁻¹ * ε ^ (-(((j₁ : ℤ) + (j₂ : ℤ) + 1) * (k₁.val : ℤ)))) := by
  have hd_pos : 0 < d := Nat.pos_of_dvd_of_pos hd (Nat.succ_pos q)
  have hε_ne : ε ≠ 0 := hε.ne_zero hd_pos.ne'
  obtain ⟨hq1_eq, hepsd, heps, h1q, hq1⟩ := case3_three_q1_props hq hd hm3 hε
  set v := -(((j₁ : ℤ) + (j₂ : ℤ) + 1) * (k₁.val : ℤ))
  set w := (2 * (j₂ : ℤ) - (j₁ : ℤ) + 1) * (k₂.val : ℤ)
  refine ⟨fun ⟨ha_eq1, ha_eq2⟩ ↦ ?_, fun ⟨hb3, ha_eq1⟩ ↦ ?_⟩
  · have haq : a ^ (q + 1) = 1 := by rw [ha_eq2, mul_pow, h1q b hb, heps w, mul_one]
    have hbq : b ^ (q + 1) = 1 := by
      have h1 : (b ^ q) ^ (q + 1) = 1 := by
        apply mul_right_cancel₀ (pow_ne_zero (q + 1) (zpow_ne_zero _ hε_ne))
        rw [← mul_pow, ← ha_eq1, haq, one_mul, heps v]
      have h2 := pow_card_sub_one_div_pow_eq_one hq (one_dvd (q + 1)) hb
      rw [Nat.div_one, pow_one] at h2
      have h2le := two_le_of_natCard_eq_sq hq
      have hq1_mul : (q - 1) * (q + 1) = q ^ 2 - 1 := by
        zify [show 1 ≤ q by omega, show 1 ≤ q ^ 2 by nlinarith]; ring
      have h3 : (b ^ (q + 1)) ^ (q - 1) = 1 := by rw [← pow_mul, mul_comm (q + 1), hq1_mul, h2]
      have h4 : (b ^ (q + 1)) ^ q = 1 := by rw [← pow_mul, mul_comm, pow_mul, h1]
      apply mul_right_cancel₀ (pow_ne_zero (q - 1) (pow_ne_zero (q + 1) hb))
      rw [one_mul, ← pow_succ', show q - 1 + 1 = q by omega, h4, h3]
    obtain ⟨hb1q, hbqi⟩ := hq1 b hb hbq
    have ha_inv : a = b⁻¹ * ε ^ v := by rw [ha_eq1, hbqi]
    refine ⟨?_, ha_inv⟩
    apply mul_right_cancel₀ (mul_ne_zero (inv_ne_zero hb) (zpow_ne_zero _ hε_ne))
    calc b ^ 3 * (b⁻¹ * ε ^ w) = b ^ 2 * (b * b⁻¹) * ε ^ w := by ring
      _ = a := by rw [mul_inv_cancel₀ hb, mul_one, ha_eq2, hb1q]
      _ = b⁻¹ * (ε ^ (v - w) * ε ^ w) := by rw [← zpow_add₀ hε_ne, sub_add_cancel, ha_inv]
      _ = ε ^ (v - w) * (b⁻¹ * ε ^ w) := by ring
  · have hbq : b ^ (q + 1) = 1 := by
      have : (b ^ 3) ^ d = 1 := by rw [hb3]; exact hepsd _
      rwa [← pow_mul, hq1_eq] at this
    obtain ⟨hb1q, hbqi⟩ := hq1 b hb hbq
    refine ⟨by rw [ha_eq1, hbqi], ?_⟩
    rw [hb1q, ha_eq1]
    apply mul_right_cancel₀ hb
    calc b⁻¹ * ε ^ v * b = (b⁻¹ * b) * ε ^ v := by ring
      _ = b ^ 3 * ε ^ w := by
          rw [inv_mul_cancel₀ hb, one_mul, hb3, ← zpow_add₀ hε_ne]; congr 1; ring
      _ = b ^ 2 * ε ^ w * b := by ring

lemma not_isCoprime_of_sq_and_cube {E : Type*} [Field E] {d : ℕ}
    {ε c₁ c₂ : E} (hε : ε ≠ 0) {k : ZMod d} (hc₂ : c₂ = c₁ ^ 2)
    (hc₁ : c₁ ^ 3 = ε ^ (-(k.val : ℤ)))
    (hcop : IsCoprime (1 + C c₁ * X ^ 1 + C c₂ * X ^ 2 : E[X]) (X ^ 3 - C (ε ^ k.val))) :
    False := by
  have hc₁_ne : c₁ ≠ 0 := fun h0 ↦ zpow_ne_zero _ hε (by rw [← hc₁, h0]; norm_num)
  have hdvd : (1 + C c₁ * X ^ 1 + C c₂ * X ^ 2 : E[X]) ∣ (X ^ 3 - C (ε ^ k.val)) := by
    refine ⟨C (ε ^ k.val) * (C c₁ * X - 1), ?_⟩
    have hmul : (1 + C c₁ * X ^ 1 + C c₂ * X ^ 2 : E[X]) * (C (ε ^ k.val) * (C c₁ * X - 1)) =
        C (ε ^ k.val * c₁ ^ 3) * X ^ 3 - C (ε ^ k.val) := by
      rw [hc₂]; simp only [map_mul, map_pow, pow_one]; ring
    rw [hmul, hc₁, ← zpow_natCast ε k.val, ← zpow_add₀ hε, add_neg_cancel, zpow_zero, map_one,
      one_mul]
  have hunit : IsUnit (1 + C c₁ * X ^ 1 + C c₂ * X ^ 2 : E[X]) :=
    hcop.isUnit_of_dvd' dvd_rfl hdvd
  have hdeg0 := Polynomial.natDegree_eq_zero_of_isUnit hunit
  have hdeg2 : (1 + C c₁ * X ^ 1 + C c₂ * X ^ 2 : E[X]).natDegree = 2 := by
    rw [hc₂]; have : c₁ ^ 2 ≠ 0 := pow_ne_zero 2 hc₁_ne; compute_degree!
  omega

lemma eps_zpow_mod_d {E : Type*} [Field E] [Finite E] {d : ℕ} {ε : E} (hε : IsPrimitiveRoot ε d)
    {z₁ z₂ : ℤ} (hmod : ((z₁ - z₂ : ℤ) : ZMod d) = 0) : ε ^ z₁ = ε ^ z₂ := by
  rcases eq_or_ne d 0 with rfl | hd0
  · change z₁ - z₂ = 0 at hmod; rw [sub_eq_zero.mp hmod]
  · have : NeZero d := ⟨hd0⟩
    have hd_pos : 0 < d := Nat.pos_of_ne_zero hd0
    exact (eps_zpow_eq_iff hd_pos hε z₁ z₂).mpr (sub_eq_zero.mp (by push_cast at hmod; exact hmod))

lemma eps_half_eq_neg_one {E : Type*} [Field E] {d : ℕ} (hd_pos : 0 < d) (h2d : 2 ∣ d) {ε : E}
    (hε : IsPrimitiveRoot ε d) : ε ^ (d / 2) = -1 := by
  have hsq : (ε ^ (d / 2)) ^ 2 = 1 := by
    rw [← pow_mul, Nat.div_mul_cancel h2d]; exact hε.pow_eq_one
  have hne1 : ε ^ (d / 2) ≠ 1 := fun h1 ↦ by
    have := hε.dvd_of_pow_eq_one (d / 2) h1
    rcases h2d with ⟨s, rfl⟩
    simp only [Nat.mul_div_cancel_left _ (by omega : 0 < 2)] at this
    rcases this with ⟨t, ht⟩
    rcases eq_or_ne t 0 with rfl | ht0
    · simp at ht; subst s; simp at hd_pos
    · have : 1 ≤ t := Nat.pos_of_ne_zero ht0
      nlinarith
  exact (sq_eq_one_iff.mp hsq).resolve_left hne1

section SixRoot
universe u
lemma isCoprime_X_pow_sub_one_of_six_root {E : Type u} [Field E] {q : ℕ}
    (h2 : (2 : E) ≠ 0) {h : E[X]}
    (hcontra : ∀ {K : Type u} [Field K] [Algebra E K] (x : K),
      x ^ (q + 1) = 1 → Polynomial.aeval x h = 0 →
      ∃ Y : K, Y ^ 6 = 1 ∧ (Y ^ 2 - Y - 1 = 0 ∨ Y ^ 2 + Y - 1 = 0)) :
    IsCoprime h (X ^ (q + 1) - 1 : E[X]) := by
  classical
  by_contra hnc
  set g : E[X] := EuclideanDomain.gcd h (X ^ (q + 1) - 1)
  have hg_nu : ¬ IsUnit g := fun ⟨u, hu⟩ ↦ hnc ⟨EuclideanDomain.gcdA h (X ^ (q + 1) - 1) * ↑u⁻¹,
    EuclideanDomain.gcdB h (X ^ (q + 1) - 1) * ↑u⁻¹, by
    have hbez := EuclideanDomain.gcd_eq_gcd_ab h (X ^ (q + 1) - 1)
    calc EuclideanDomain.gcdA h (X ^ (q + 1) - 1) * ↑u⁻¹ * h +
          EuclideanDomain.gcdB h (X ^ (q + 1) - 1) * ↑u⁻¹ * (X ^ (q + 1) - 1)
        = (h * EuclideanDomain.gcdA h (X ^ (q + 1) - 1) +
            (X ^ (q + 1) - 1) * EuclideanDomain.gcdB h (X ^ (q + 1) - 1)) * ↑u⁻¹ := by ring
      _ = g * ↑u⁻¹ := by rw [← hbez]
      _ = 1 := by rw [← hu, Units.mul_inv]⟩
  have hg0 : g ≠ 0 := fun hg ↦ by
    have hg' : EuclideanDomain.gcd h (X ^ (q + 1) - 1) = 0 := hg
    have hq0 : (X ^ (q + 1) - 1 : E[X]) = 0 := (EuclideanDomain.gcd_eq_zero_iff.mp hg').2
    have hdeg : (X ^ (q + 1) - 1 : E[X]).natDegree = q + 1 := by compute_degree!
    rw [hq0, natDegree_zero] at hdeg; omega
  obtain ⟨p, hp_irr, hp_dvd_g⟩ := WfDvdMonoid.exists_irreducible_factor hg_nu hg0
  have : Fact (Irreducible p) := ⟨hp_irr⟩
  let x : AdjoinRoot p := AdjoinRoot.root p
  have hp0 : Polynomial.aeval x p = 0 := (AdjoinRoot.aeval_eq p).trans AdjoinRoot.mk_self
  have hhx : Polynomial.aeval x h = 0 := by
    rcases dvd_trans hp_dvd_g (EuclideanDomain.gcd_dvd_left _ _) with ⟨q₁, hq₁⟩
    rw [hq₁, map_mul, hp0, zero_mul]
  have hqx : x ^ (q + 1) = 1 := by
    rcases dvd_trans hp_dvd_g (EuclideanDomain.gcd_dvd_right _ _) with ⟨q₂, hq₂⟩
    have h0 : Polynomial.aeval x (X ^ (q + 1) - 1 : E[X]) = 0 := by
      rw [hq₂, map_mul, hp0, zero_mul]
    simp only [map_sub, map_pow, aeval_X, map_one, sub_eq_zero] at h0
    exact h0
  have h2K : (2 : AdjoinRoot p) ≠ 0 := fun h0 ↦ h2 ((algebraMap E (AdjoinRoot p)).injective
    (by rw [map_ofNat, map_zero]; exact h0))
  obtain ⟨Y, hY6, hYquad⟩ := hcontra x hqx hhx
  exact not_six_root_quadratic h2K hY6
    (hYquad.imp (fun h ↦ by linear_combination -h) (fun h ↦ by linear_combination -h))
end SixRoot

/-- **Section 4.1, Case 3 ($0 < i_1 < i_2 < (q + 1) / d$)**: for any $k : \mathrm{Fin}\ d$,
the $k$-th column polynomial of `trinomialCoeffMatrix q d a b i₁ j₁ i₂ j₂` is
$L_k(X) = 1 + a \varepsilon^{j_1 k} X^{i_1} + b \varepsilon^{j_2 k} X^{i_2}$. -/
theorem cosetColPoly_trinomialCoeffMatrix_case3 {E : Type*} [CommRing E] {q d : ℕ}
    (ε a b : E) {i₁ i₂ : Fin ((q + 1) / d)} (hi₁ : 0 < i₁.1) (hi₁₂ : i₁.1 < i₂.1)
    (j₁ j₂ k : Fin d) :
    cosetColPoly q d ε (trinomialCoeffMatrix q d a b i₁ j₁ i₂ j₂) k =
      1 + C (a * ε ^ (j₁.1 * k.1)) * X ^ i₁.1 + C (b * ε ^ (j₂.1 * k.1)) * X ^ i₂.1 := by
  let r₀ : Fin ((q + 1) / d) := ⟨0, Nat.zero_lt_of_lt i₁.2⟩
  let c₀ : Fin d := ⟨0, Nat.zero_lt_of_lt j₁.2⟩
  have hr₀_i₁ : r₀ ≠ i₁ := fun h ↦ hi₁.ne' (congrArg Fin.val h.symm)
  have hr₀_i₂ : r₀ ≠ i₂ := fun h ↦ (lt_trans hi₁ hi₁₂).ne' (congrArg Fin.val h.symm)
  have hi₁_i₂ : i₁ ≠ i₂ := fun h ↦ hi₁₂.ne (congrArg Fin.val h)
  rw [cosetColPoly_def, ← Finset.sum_subset (Finset.subset_univ ({r₀, i₁, i₂} : Finset _))]
  · rw [Finset.sum_insert, Finset.sum_insert, Finset.sum_singleton]
    · have hM0 : cosetCoeffMatrix q d ε (trinomialCoeffMatrix q d a b i₁ j₁ i₂ j₂) r₀ k = 1 := by
        rw [cosetCoeffMatrix_apply, Finset.sum_eq_single c₀]
        · simp [r₀, c₀]
        · intro j _ hj; have hj0 : j.1 ≠ 0 := fun h ↦ hj (Fin.ext h)
          simp [trinomialCoeffMatrix_apply, r₀, hj0, hr₀_i₁, hr₀_i₂]
        · exact fun h ↦ (h (Finset.mem_univ _)).elim
      have hM1 : cosetCoeffMatrix q d ε (trinomialCoeffMatrix q d a b i₁ j₁ i₂ j₂) i₁ k =
          a * ε ^ (j₁.1 * k.1) := by
        rw [cosetCoeffMatrix_apply, Finset.sum_eq_single j₁]
        · simp [trinomialCoeffMatrix_apply, hi₁.ne']
        · intro j _ hj; simp [trinomialCoeffMatrix_apply, hi₁.ne', hi₁_i₂, hj]
        · exact fun h ↦ (h (Finset.mem_univ _)).elim
      have hM2 : cosetCoeffMatrix q d ε (trinomialCoeffMatrix q d a b i₁ j₁ i₂ j₂) i₂ k =
          b * ε ^ (j₂.1 * k.1) := by
        rw [cosetCoeffMatrix_apply, Finset.sum_eq_single j₂]
        · simp [trinomialCoeffMatrix_apply, (lt_trans hi₁ hi₁₂).ne', hi₁_i₂.symm]
        · intro j _ hj; simp [trinomialCoeffMatrix_apply,
            (lt_trans hi₁ hi₁₂).ne', hi₁_i₂.symm, hj]
        · exact fun h ↦ (h (Finset.mem_univ _)).elim
      rw [hM0, hM1, hM2]
      simp only [r₀, map_one, ← C_mul_X_pow_eq_monomial, pow_zero, mul_one, add_assoc]
    · simp [hi₁_i₂]
    · simp [hr₀_i₁, hr₀_i₂]
  · intro i _ hi; simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hi
    have hi0 : i.1 ≠ 0 := fun h ↦ hi.1 (Fin.ext h)
    rw [show cosetCoeffMatrix q d ε (trinomialCoeffMatrix q d a b i₁ j₁ i₂ j₂) i k = 0 by
      rw [cosetCoeffMatrix_apply]; refine Finset.sum_eq_zero fun j _ ↦ ?_
      simp [trinomialCoeffMatrix_apply, hi0, hi.2.1, hi.2.2], monomial_zero_right]

/-- **Lemma 4.4**: in Case 3 ($0 < i_1 < i_2 < (q + 1) / d$), if $\tau_k = 0$ for some
$k \in \mathbb{Z} / d \mathbb{Z}$, then $2 i_1 = i_2$, $e_k = r - i_2$,
$b = a^{1 - q} \varepsilon^{(2 j_1 - j_2) k}$, and $\pi(k) = -2 j_1 k (q + 1) / d + \alpha$
where $a^{(q^2 - 1) / d} = \varepsilon^\alpha$. -/
theorem trinomial_case3_tau_zero {E : Type*} [Field E] [Finite E] {q d : ℕ}
    (hq : Nat.card E = q ^ 2) (hd : d ∣ q + 1) {ε : E} (hε : IsPrimitiveRoot ε d)
    {σ : E →+* E} (hσ : ∀ x : E, σ x = x ^ q)
    {i₁ i₂ j₁ j₂ : ℕ} (hi₁_pos : 0 < i₁) (hi₁_lt_i₂ : i₁ < i₂)
    {a b lam_k : E} (ha : a ≠ 0)
    (k : ZMod d) (π_k : ZMod d)
    (hlam : lam_k ∈ cosetOfUnity (q + 1) d ε π_k)
    (hLk : (1 + C (a * ε ^ (j₁ * k.val)) * X ^ i₁ +
        C (b * ε ^ (j₂ * k.val)) * X ^ i₂ : E[X]) ∈
      cosetPolyClass q d ε σ k i₂ 0 lam_k) :
    2 * i₁ = i₂ ∧
      b = a ^ (1 - (q : ℤ)) * ε ^ ((2 * (j₁ : ℤ) - (j₂ : ℤ)) * (k.val : ℤ)) ∧
      ∃ α : ZMod d,
        a ^ ((q ^ 2 - 1) / d) = ε ^ α.val ∧
          π_k = -2 * ((j₁ : ZMod d) * k) * (((q + 1) / d : ℕ) : ZMod d) + α := by
  have hd_pos : 0 < d := Nat.pos_of_dvd_of_pos hd (Nat.succ_pos q)
  have : NeZero d := ⟨hd_pos.ne'⟩
  have hε_ne : ε ≠ 0 := hε.ne_zero hd_pos.ne'
  have hq2 : 2 ≤ q := two_le_of_natCard_eq_sq hq
  rcases hLk with ⟨_, _, hbody⟩; rw [ite_eq_left rfl] at hbody
  rcases hbody with ⟨_, hdeg, hrev, _⟩
  let L : E[X] := 1 + C (a * ε ^ (j₁ * k.val)) * X ^ i₁ + C (b * ε ^ (j₂ * k.val)) * X ^ i₂
  have hL_coeff (n : ℕ) : L.coeff n =
      (if n = 0 then (1 : E) else 0) + (if n = i₁ then a * ε ^ (j₁ * k.val) else 0) +
        (if n = i₂ then b * ε ^ (j₂ * k.val) else 0) := by
    simp only [L, coeff_add, coeff_one, coeff_C_mul_X_pow]
  have hc0 := congrArg (fun p : E[X] ↦ p.coeff 0) hrev
  rw [coeff_mapReverse, hdeg, ite_eq_left (Nat.zero_le _), Nat.sub_zero, hL_coeff i₂,
    ite_eq_right (by omega : i₂ ≠ 0), ite_eq_right hi₁_lt_i₂.ne', ite_eq_left rfl,
    zero_add, zero_add, hσ, mul_pow, ← zpow_natCast ε (j₂ * k.val),
    eps_zpow_pow_q hd hε _, coeff_C_mul] at hc0
  simp only [coeff_add, coeff_one, coeff_C_mul_X_pow,
    ite_eq_right hi₁_pos.ne, ite_eq_right (by omega : 0 ≠ i₂), ite_true, add_zero] at hc0
  have h2i₁ : 2 * i₁ = i₂ := by
    by_contra hne
    have hcm := congrArg (fun p : E[X] ↦ p.coeff (i₂ - i₁)) hrev
    rw [coeff_mapReverse, hdeg, ite_eq_left (Nat.sub_le _ _), Nat.sub_sub_self hi₁_lt_i₂.le,
      hL_coeff i₁, ite_eq_right hi₁_pos.ne', ite_eq_left rfl, ite_eq_right hi₁_lt_i₂.ne,
      zero_add, add_zero, hσ, coeff_C_mul] at hcm
    simp only [coeff_add, coeff_one, coeff_C_mul_X_pow,
      ite_eq_right (by omega : i₂ - i₁ ≠ 0), ite_eq_right (by omega : i₂ - i₁ ≠ i₁),
      ite_eq_right (by omega : i₂ - i₁ ≠ i₂), add_zero, mul_zero] at hcm
    exact pow_ne_zero q (mul_ne_zero ha (pow_ne_zero _ hε_ne)) hcm
  have hci₁ := congrArg (fun p : E[X] ↦ p.coeff i₁) hrev
  rw [coeff_mapReverse, hdeg, ite_eq_left hi₁_lt_i₂.le, show i₂ - i₁ = i₁ by omega,
    hL_coeff i₁, ite_eq_right hi₁_pos.ne', ite_eq_left rfl, ite_eq_right hi₁_lt_i₂.ne,
    zero_add, add_zero, hσ, mul_pow, ← zpow_natCast ε (j₁ * k.val),
    eps_zpow_pow_q hd hε _, coeff_C_mul] at hci₁
  simp only [coeff_add, coeff_one, coeff_C_mul_X_pow, ite_eq_right hi₁_pos.ne',
    ite_eq_right hi₁_lt_i₂.ne, ite_true, zero_add, add_zero] at hci₁
  rw [mul_one] at hc0
  rw [← hc0] at hci₁
  have hci₁_q := congrArg (fun z : E ↦ z ^ q) hci₁
  rw [mul_pow, pow_sq_eq_self hq, eps_zpow_pow_q hd hε _, neg_neg, zpow_natCast,
    mul_pow, mul_pow, pow_sq_eq_self hq, eps_zpow_pow_q hd hε _, neg_neg, zpow_natCast,
    mul_pow, ← zpow_natCast ε (j₁ * k.val), eps_zpow_pow_q hd hε _] at hci₁_q
  have ha1q : a ^ (1 - (q : ℤ)) = a * (a ^ q)⁻¹ := by
    rw [sub_eq_add_neg, zpow_add₀ ha, zpow_one, zpow_neg, zpow_natCast]
  have hb_eq : b = a ^ (1 - (q : ℤ)) * ε ^ ((2 * (j₁ : ℤ) - (j₂ : ℤ)) * (k.val : ℤ)) := by
    apply mul_right_cancel₀ (mul_ne_zero (pow_ne_zero _ hε_ne)
      (mul_ne_zero (pow_ne_zero q ha) (zpow_ne_zero _ hε_ne)))
    calc b * (ε ^ (j₂ * k.val) * (a ^ q * ε ^ (-((j₁ * k.val : ℕ) : ℤ))))
        = b * ε ^ (j₂ * k.val) * (a ^ q * ε ^ (-((j₁ * k.val : ℕ) : ℤ))) := by ring
      _ = a * ε ^ (j₁ * k.val) := by
          rw [← zpow_natCast ε (j₁ * k.val)]; exact hci₁_q.symm
      _ = (a * (a ^ q)⁻¹) * a ^ q *
            (ε ^ ((2 * (j₁ : ℤ) - (j₂ : ℤ)) * (k.val : ℤ)) *
              ε ^ (j₂ * k.val) * ε ^ (-((j₁ * k.val : ℕ) : ℤ))) := by
          rw [mul_assoc a (a ^ q)⁻¹ (a ^ q), inv_mul_cancel₀ (pow_ne_zero q ha), mul_one,
            ← zpow_natCast ε (j₂ * k.val), ← zpow_add₀ hε_ne,
            ← zpow_add₀ hε_ne, ← zpow_natCast ε (j₁ * k.val)]
          congr 2; push_cast; ring
      _ = a ^ (1 - (q : ℤ)) * ε ^ ((2 * (j₁ : ℤ) - (j₂ : ℤ)) * (k.val : ℤ)) *
            (ε ^ (j₂ * k.val) * (a ^ q * ε ^ (-((j₁ * k.val : ℕ) : ℤ)))) := by
          rw [← ha1q]; ring
  obtain ⟨α, hα⟩ :=
    exists_eps_pow_of_pow_eq_one hd_pos hε (pow_card_sub_one_div_pow_eq_one hq hd ha)
  refine ⟨h2i₁, hb_eq, α, hα, ?_⟩
  have hlam_eq : lam_k = a ^ (q - 1) * ε ^ (-2 * ((j₁ : ℤ) * (k.val : ℤ))) := by
    have hbq : b ^ q = a ^ (q - 1) * ε ^ (-((2 * (j₁ : ℤ) - (j₂ : ℤ)) * (k.val : ℤ))) := by
      rw [hb_eq, ha1q, mul_pow, mul_pow, inv_pow, pow_sq_eq_self hq a,
        eps_zpow_pow_q hd hε _]
      have ha_rel : a ^ q * a⁻¹ = a ^ (q - 1) := by
        apply mul_right_cancel₀ ha
        rw [mul_assoc, inv_mul_cancel₀ ha, mul_one, ← pow_succ, show q - 1 + 1 = q by omega]
      rw [ha_rel]
    rw [← hc0, hbq, mul_assoc, ← zpow_add₀ hε_ne]
    congr 2; push_cast; ring
  have hstep : ε ^ π_k.val = ε ^ α.val * (ε ^ (2 * j₁ * k.val * ((q + 1) / d)))⁻¹ := by
    rw [← hlam.2, hlam_eq, mul_pow, ← pow_mul, q_sub_one_mul_div_eq hq2 hd, hα,
      ← zpow_natCast ε (2 * j₁ * k.val * ((q + 1) / d)), ← zpow_neg,
      ← zpow_natCast (ε ^ _) ((q + 1) / d), ← zpow_mul]
    congr 2; push_cast; ring
  rw [zmod_of_eps_pow_eq_zpow_sub hd_pos hε π_k _ _ hstep]
  simp only [Nat.cast_mul, Nat.cast_ofNat, ZMod.natCast_zmod_val]; ring

/-- **Remark after Lemma 4.4**: if $\tau_k = 0$ for all $k \in \mathbb{Z} / d \mathbb{Z}$ in
Case 3, then $2 i_1 = i_2$, $2 j_1 \equiv j_2 \pmod d$, $b = a^{1 - q}$, and
$h(X) \equiv h_1(X) \pmod{X^{q + 1} - 1}$ where $h_1(X) = 1 + a X^l + b X^{2 l}$
($l = i_1 + j_1 (q + 1) / d$) is $\sigma$-conjugate self-dual. -/
theorem trinomial_case3_tau_all_zero_selfDual {E : Type*} [Field E] [Finite E] {q d : ℕ}
    (hq : Nat.card E = q ^ 2) (hd : d ∣ q + 1) {ε : E} (hε : IsPrimitiveRoot ε d)
    {σ : E →+* E} (hσ : ∀ x : E, σ x = x ^ q)
    {i₁ i₂ j₁ j₂ : ℕ} (hi₁_pos : 0 < i₁) (hi₁_lt_i₂ : i₁ < i₂)
    {a b : E} (ha : a ≠ 0) (hb : b ≠ 0)
    {lam : ZMod d → E} {π : ZMod d → ZMod d}
    (hlam : ∀ k : ZMod d, lam k ∈ cosetOfUnity (q + 1) d ε (π k))
    (hLk : ∀ k : ZMod d,
      (1 + C (a * ε ^ (j₁ * k.val)) * X ^ i₁ +
          C (b * ε ^ (j₂ * k.val)) * X ^ i₂ : E[X]) ∈
        cosetPolyClass q d ε σ k i₂ 0 (lam k)) :
    2 * i₁ = i₂ ∧ (2 * (j₁ : ZMod d) - (j₂ : ZMod d)) = 0 ∧ b = a ^ (1 - (q : ℤ)) ∧
      let l := i₁ + j₁ * ((q + 1) / d)
      let h₁ : E[X] := 1 + C a * X ^ l + C b * X ^ (2 * l)
      (X ^ (q + 1) - 1 : E[X]) ∣
        ((1 + C a * X ^ (i₁ + j₁ * ((q + 1) / d)) +
            C b * X ^ (i₂ + j₂ * ((q + 1) / d))) - h₁) ∧
      h₁.IsConjSelfDual σ := by
  have hd_pos : 0 < d := Nat.pos_of_dvd_of_pos hd (Nat.succ_pos q)
  have : NeZero d := ⟨hd_pos.ne'⟩
  have hq2 : 2 ≤ q := two_le_of_natCard_eq_sq hq
  obtain ⟨h2i₁, hb0, _⟩ :=
    trinomial_case3_tau_zero hq hd hε hσ hi₁_pos hi₁_lt_i₂ ha 0 (π 0) (hlam 0) (hLk 0)
  simp only [ZMod.val_zero, Nat.cast_zero, mul_zero, zpow_zero, mul_one] at hb0
  have hj_rel : (2 * (j₁ : ZMod d) - (j₂ : ZMod d)) = 0 := by
    by_cases hd1 : d = 1
    · subst hd1; exact Subsingleton.elim _ _
    · obtain ⟨_, hb1, _⟩ := trinomial_case3_tau_zero hq hd hε hσ hi₁_pos hi₁_lt_i₂ ha
        (1 : ZMod d) (π 1) (hlam 1) (hLk 1)
      rw [ZMod.val_one'' hd1, Nat.cast_one, mul_one, hb0] at hb1
      have hε1 : ε ^ (2 * (j₁ : ℤ) - (j₂ : ℤ)) = ε ^ (0 : ℤ) := by
        rw [zpow_zero]; exact mul_left_cancel₀ (zpow_ne_zero _ ha) (by rw [mul_one]; exact hb1.symm)
      simpa only [Int.cast_sub, Int.cast_mul, Int.cast_ofNat, Int.cast_natCast, Int.cast_zero] using
        (eps_zpow_eq_iff hd_pos hε _ _).mp hε1
  refine ⟨h2i₁, hj_rel, hb0, ?_⟩
  dsimp only
  set m := (q + 1) / d
  set l := i₁ + j₁ * m
  have hmod : i₂ + j₂ * m ≡ 2 * l [MOD q + 1] := by
    have hdvd_j : (d : ℤ) ∣ (2 * (j₁ : ℤ) - (j₂ : ℤ)) :=
      (ZMod.intCast_zmod_eq_zero_iff_dvd _ d).mp (by push_cast; exact hj_rel)
    rcases hdvd_j with ⟨c, hc⟩
    rw [Nat.modEq_iff_dvd]; refine ⟨c, ?_⟩; push_cast
    calc ((2 * l : ℕ) : ℤ) - ((i₂ + j₂ * m : ℕ) : ℤ)
        = (2 * (j₁ : ℤ) - (j₂ : ℤ)) * (m : ℤ) := by push_cast [l, ← h2i₁]; ring
      _ = ((q + 1 : ℕ) : ℤ) * c := by
          rw [hc]; push_cast
          rw [mul_right_comm, ← Nat.cast_mul, mul_comm d m, Nat.div_mul_cancel hd]
          push_cast; ring
  have hdvd_poly : (X ^ (q + 1) - 1 : E[X]) ∣
      ((1 + C a * X ^ (i₁ + j₁ * m) + C b * X ^ (i₂ + j₂ * m)) -
        (1 + C a * X ^ l + C b * X ^ (2 * l))) := by
    have hsub : (1 + C a * X ^ (i₁ + j₁ * m) + C b * X ^ (i₂ + j₂ * m) : E[X]) -
        (1 + C a * X ^ l + C b * X ^ (2 * l)) = C b * (X ^ (i₂ + j₂ * m) - X ^ (2 * l)) := by
      dsimp only [l]; ring
    rw [hsub]
    exact dvd_mul_of_dvd_right (X_pow_sub_one_dvd_X_pow_sub_of_modEq (Nat.succ_pos q) hmod) _
  refine ⟨hdvd_poly, ?_⟩
  have hsd : (C (1 : E) + C a * X ^ l + C b * X ^ (2 * l) : E[X]).IsConjSelfDual σ := by
    refine isConjSelfDual_trinomial_two_mul hb (pow_ne_zero (q - 1) ha) (by omega) ?_ ?_ ?_
    · rw [hσ, hb0, mul_one, sub_eq_add_neg, zpow_add₀ ha, zpow_one, zpow_neg, zpow_natCast,
        mul_pow, inv_pow, pow_sq_eq_self hq a]
      apply mul_right_cancel₀ ha
      rw [mul_assoc (a ^ q) a⁻¹ a, inv_mul_cancel₀ ha, mul_one, ← pow_succ,
        show q - 1 + 1 = q by omega]
    · rw [hσ]
      apply mul_right_cancel₀ ha
      rw [← pow_succ a (q - 1), show q - 1 + 1 = q by omega]
    · rw [hσ, one_pow, hb0, sub_eq_add_neg, zpow_add₀ ha, zpow_one, zpow_neg, zpow_natCast,
        ← mul_assoc, ← pow_succ a (q - 1), show q - 1 + 1 = q by omega,
        mul_inv_cancel₀ (pow_ne_zero q ha)]
  simpa only [map_one] using hsd

end TrinomialMatrixAndHelpers

end Papers.arxiv_2204_01545
