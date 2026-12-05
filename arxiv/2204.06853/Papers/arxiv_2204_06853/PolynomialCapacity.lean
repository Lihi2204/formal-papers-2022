module

/- Source paper attribution (adapted work):
Adapted from "On the Shannon capacity of sums and products of graphs" by Alexander Schrijver,
arXiv:2204.06853 (https://arxiv.org/abs/2204.06853).
Copyright © 2022 Alexander Schrijver.
Licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/, legal code at
https://creativecommons.org/licenses/by/4.0/legalcode), without warranties (Section 5).
Modifications: AI-generated Lean 4 formalization adapted from the source preprint.
Non-endorsement: Alexander Schrijver has not endorsed or reviewed this adapted work. -/

public import Papers.arxiv_2204_06853.ShannonInequality
public import Papers.arxiv_2204_06853.GraphPolynomial
public import Papers.arxiv_2204_06853.SchlafliWitness
public import Mathlib.Algebra.MvPolynomial.Variables

/-!
# Polynomial Shannon Capacity Inequality and Equality Dichotomy

This module formalizes Alexander Schrijver's elementary proof of the polynomial extension of the
Shannon capacity sum-versus-product dichotomy (`main.tex`,
Sections 1 and 4):

1. **Polynomial Shannon capacity inequality**:
   For any finite graphs $G_1, \dots, G_n$ and polynomial $p \in \mathbb{N}[x_1, \dots, x_n]$,
   $p(\Theta(G_1), \dots, \Theta(G_n)) \le \Theta(p(G_1, \dots, G_n))$, together with the bound
   $1 \le p(\Theta(G_1), \dots, \Theta(G_n))$ when $p \neq 0$ and every $G_i$ is nonempty.
2. **Equality set closure laws**:
   The set `Papers.arxiv_2204_06853.shannonEqualityPolys G` of polynomials $p$ satisfying
   $\Theta(p(G_1, \dots, G_n)) = p(\Theta(G_1), \dots, \Theta(G_n))$ is closed downward under
   addition ($p + q \in \mathcal{P} \implies p, q \in \mathcal{P}$), closed downward under nonzero
   multiplication when all $G_i$ are nonempty ($pq \in \mathcal{P}, q \neq 0 \implies p \in
   \mathcal{P}$), and closed under arbitrary powers ($p \in \mathcal{P} \implies p^k \in
   \mathcal{P}$).
3. **Monomial closure, multinomial bound, and Theorem 3 (Section 4)**:
   If some polynomial in `shannonEqualityPolys G` involves all variables $x_1, \dots, x_n$ and each
   $G_i$ is nonempty and finite, then every monic monomial lies in `shannonEqualityPolys G`.
   Summing over copy profiles in `PolyGraphIdx n r` via `indepNum_polyGraph_strongPow` gives the
   multinomial upper bound $\alpha(r(\underline{G})^k) \le r(\Theta(\underline{G}))^k$, and passing
   to $1/k$-th roots as $k \to \infty$ proves Theorem 3: `shannonEqualityPolys G = Set.univ` if and
   only if `shannonEqualityPolys G` contains a polynomial in which every variable occurs.
4. **Concrete $C_5$ and Schläfli witnesses and empty-vertex sharpness boundary**:
   On the pair `(cycleGraph 5, cycleGraph 5)`, `X 0 * X 1` realizes equality via
   `shannonCapacity_strongPow`, forcing `shannonEqualityPolys = Set.univ` and evaluating
   `(polyGraph (fun _ : Fin 2 ↦ cycleGraph 5) (X 0 + X 1)).shannonCapacity = 2 * Real.sqrt 5`.
   On the nonempty Schläfli pair `(schlafliGraph, schlafliGraphᶜ)`, Haemers's strict inequality
   gives `X 0 * X 1 ∉ shannonEqualityPolys G` and `shannonEqualityPolys G ≠ Set.univ`, showing
   Theorem 3's dichotomy is non-trivial on both sides. Conversely, adjoining an empty graph
   `G₀ : SimpleGraph Empty` produces a finite triple on `Fin 3` where `X 0 * X 1 * X 2` lies in
   `shannonEqualityPolys G` with all three variables occurring while `X 1 * X 2` fails equality.

## Main declarations

* `Papers.arxiv_2204_06853.aeval_shannonCapacity_le_polyGraph`,
  `Papers.arxiv_2204_06853.one_le_aeval_shannonCapacity_of_ne_zero`: polynomial Shannon capacity
  lower bound and positivity on nonzero polynomials.
* `Papers.arxiv_2204_06853.shannonEqualityPolys`,
  `Papers.arxiv_2204_06853.shannonEqualityPolys_def`,
  `Papers.arxiv_2204_06853.mem_shannonEqualityPolys_iff`:
  the equality polynomial set $\mathcal{P}$.
* `Papers.arxiv_2204_06853.mem_shannonEqualityPolys_left_of_add`,
  `Papers.arxiv_2204_06853.mem_shannonEqualityPolys_right_of_add`:
  additive downward closure.
* `Papers.arxiv_2204_06853.mem_shannonEqualityPolys_left_of_mul`,
  `Papers.arxiv_2204_06853.mem_shannonEqualityPolys_right_of_mul`:
  multiplicative downward closure.
* `Papers.arxiv_2204_06853.pow_mem_shannonEqualityPolys`: power closure.
* `Papers.arxiv_2204_06853.monomial_one_mem_shannonEqualityPolys_of_exists_vars`,
  `Papers.arxiv_2204_06853.indepNum_polyGraph_pow_le_aeval_pow`,
  `Papers.arxiv_2204_06853.mem_shannonEqualityPolys_of_forall_monomial`:
  monomial generation and multinomial capacity upper bound.
* `Papers.arxiv_2204_06853.shannonEqualityPolys_eq_univ_iff`,
  `Papers.arxiv_2204_06853.forall_mem_shannonEqualityPolys_iff`:
  the polynomial equality dichotomy.
* `Papers.arxiv_2204_06853.shannonEqualityPolys_cycleGraph_five_pair_eq_univ`,
  `Papers.arxiv_2204_06853.shannonCapacity_polyGraph_cycleGraph_five_add`,
  `Papers.arxiv_2204_06853.exists_shannonEqualityPolys_ne_univ_of_mul_lt_strongProd`,
  `Papers.arxiv_2204_06853.exists_shannonEqualityPolys_ne_univ_of_isEmpty`,
  `Papers.arxiv_2204_06853.shannonEqualityPolys_schlafli_pair_ne_univ`: concrete $C_5$ and
  Schläfli dichotomy witnesses and empty-vertex sharpness boundary.

## Source correspondence

Corresponds to `main.tex` (Sections 1 and 4):
*  (Section 1): `Papers.arxiv_2204_06853.aeval_shannonCapacity_le_polyGraph`.
*  (Section 4): `Papers.arxiv_2204_06853.shannonEqualityPolys`,
  `Papers.arxiv_2204_06853.shannonEqualityPolys_def`,
  `Papers.arxiv_2204_06853.mem_shannonEqualityPolys_iff`.
*  (Section 4):
  `Papers.arxiv_2204_06853.mem_shannonEqualityPolys_left_of_add`,
  `Papers.arxiv_2204_06853.mem_shannonEqualityPolys_right_of_add`.
*  (Section 4):
  `Papers.arxiv_2204_06853.mem_shannonEqualityPolys_left_of_mul`,
  `Papers.arxiv_2204_06853.mem_shannonEqualityPolys_right_of_mul`.
*  (Section 4): `Papers.arxiv_2204_06853.pow_mem_shannonEqualityPolys`.
* Theorem 3 (Section 4):
  `Papers.arxiv_2204_06853.monomial_one_mem_shannonEqualityPolys_of_exists_vars`,
  `Papers.arxiv_2204_06853.indepNum_polyGraph_pow_le_aeval_pow`,
  `Papers.arxiv_2204_06853.mem_shannonEqualityPolys_of_forall_monomial`,
  `Papers.arxiv_2204_06853.shannonEqualityPolys_eq_univ_iff`,
  `Papers.arxiv_2204_06853.forall_mem_shannonEqualityPolys_iff`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2204_06853

open SimpleGraph
open scoped Finset Topology

/-! ### 1. Polynomial Shannon Capacity Inequality and Positivity -/

section PolynomialInequality

private lemma aeval_shannonCapacity_nonneg {n : ℕ} {V : Fin n → Type*}
    (G : ∀ i : Fin n, SimpleGraph (V i)) (p : MvPolynomial (Fin n) ℕ) :
    0 ≤ MvPolynomial.aeval (fun i ↦ (G i).shannonCapacity) p := by
  rw [MvPolynomial.aeval_def, MvPolynomial.eval₂_eq']
  refine Finset.sum_nonneg fun d _ ↦ mul_nonneg (Nat.cast_nonneg _) ?_
  exact Finset.prod_nonneg fun i _ ↦ pow_nonneg (G i).shannonCapacity_nonneg _

/-- **Polynomial Shannon capacity inequality**: for any finite simple graphs `G i` and
`p : MvPolynomial (Fin n) ℕ`, `MvPolynomial.aeval (fun i ↦ (G i).shannonCapacity) p` is at most
`(polyGraph G p).shannonCapacity`. -/
theorem aeval_shannonCapacity_le_polyGraph {n : ℕ} {V : Fin n → Type*} [∀ i, Finite (V i)]
    (G : ∀ i : Fin n, SimpleGraph (V i)) (p : MvPolynomial (Fin n) ℕ) :
    MvPolynomial.aeval (fun i ↦ (G i).shannonCapacity) p ≤ (polyGraph G p).shannonCapacity := by
  induction p using MvPolynomial.induction_on with
  | C a =>
    simp [shannonCapacity_polyGraph_C]
  | add p q hp hq =>
    rw [map_add, (polyGraphAddIso G p q).shannonCapacity_eq]
    exact (add_le_add hp hq).trans (shannonCapacity_add_ge (polyGraph G p) (polyGraph G q))
  | mul_X p i hp =>
    rw [map_mul, MvPolynomial.aeval_X, (polyGraphMulIso G p (MvPolynomial.X i)).shannonCapacity_eq,
      ← shannonCapacity_polyGraph_X G i]
    exact (mul_le_mul_of_nonneg_right hp
      (polyGraph G (MvPolynomial.X i)).shannonCapacity_nonneg).trans
      (Papers.arxiv_2204_06853.shannonCapacity_mul_le_strongProd
        (polyGraph G p) (polyGraph G (MvPolynomial.X i)))

/-- On nonempty finite simple graphs `G i`, any nonzero polynomial `p : MvPolynomial (Fin n) ℕ`
evaluates to at least `1` at `fun i ↦ (G i).shannonCapacity`. -/
theorem one_le_aeval_shannonCapacity_of_ne_zero {n : ℕ} {V : Fin n → Type*} [∀ i, Finite (V i)]
    [∀ i, Nonempty (V i)] (G : ∀ i : Fin n, SimpleGraph (V i)) {p : MvPolynomial (Fin n) ℕ}
    (hp : p ≠ 0) :
    1 ≤ MvPolynomial.aeval (fun i ↦ (G i).shannonCapacity) p := by
  classical
  obtain ⟨e, he⟩ := MvPolynomial.exists_coeff_ne_zero hp
  have he_supp : e ∈ p.support := MvPolynomial.mem_support_iff.mpr he
  rw [MvPolynomial.aeval_def, MvPolynomial.eval₂_eq']
  have hterm :
      (1 : ℝ) ≤ (algebraMap ℕ ℝ) (p.coeff e) * ∏ i : Fin n, (G i).shannonCapacity ^ e i := by
    have hcoeff : (1 : ℝ) ≤ (algebraMap ℕ ℝ) (p.coeff e) := by
      simpa using (show (1 : ℝ) ≤ (p.coeff e : ℝ) from by
        exact_mod_cast Nat.pos_of_ne_zero he)
    have hprod : (1 : ℝ) ≤ ∏ i : Fin n, (G i).shannonCapacity ^ e i := by
      induction (Finset.univ : Finset (Fin n)) using Finset.induction_on with
      | empty => simp
      | insert i s hi ih =>
        rw [Finset.prod_insert hi]
        exact one_le_mul_of_one_le_of_one_le (one_le_pow₀ (G i).one_le_shannonCapacity) ih
    simpa using mul_le_mul hcoeff hprod zero_le_one (by positivity)
  calc (1 : ℝ)
    _ ≤ (algebraMap ℕ ℝ) (p.coeff e) * ∏ i : Fin n, (G i).shannonCapacity ^ e i := hterm
    _ ≤ ∑ d ∈ p.support,
          (algebraMap ℕ ℝ) (p.coeff d) * ∏ i : Fin n, (G i).shannonCapacity ^ d i :=
      Finset.single_le_sum (fun d _ ↦ mul_nonneg (by simpa using (Nat.cast_nonneg (p.coeff d)))
        (Finset.prod_nonneg fun i _ ↦ pow_nonneg (G i).shannonCapacity_nonneg _)) he_supp

end PolynomialInequality

/-! ### 2. The Shannon Equality Polynomial Set and Closure Laws -/

section EqualitySet

/-- The set of polynomials `p : MvPolynomial (Fin n) ℕ` for which Shannon capacity commutes with
evaluating `p` on the family `G`:
`(polyGraph G p).shannonCapacity = MvPolynomial.aeval (fun i ↦ (G i).shannonCapacity) p`. -/
@[expose] def shannonEqualityPolys {n : ℕ} {V : Fin n → Type*}
    (G : ∀ i : Fin n, SimpleGraph (V i)) : Set (MvPolynomial (Fin n) ℕ) :=
  {p | (polyGraph G p).shannonCapacity = MvPolynomial.aeval (fun i ↦ (G i).shannonCapacity) p}

/-- Definitional unfolding of `Papers.arxiv_2204_06853.shannonEqualityPolys`. -/
theorem shannonEqualityPolys_def {n : ℕ} {V : Fin n → Type*} (G : ∀ i : Fin n, SimpleGraph (V i)) :
    shannonEqualityPolys G =
      {p | (polyGraph G p).shannonCapacity =
        MvPolynomial.aeval (fun i ↦ (G i).shannonCapacity) p} :=
  rfl

/-- Membership characterization for `Papers.arxiv_2204_06853.shannonEqualityPolys`. -/
@[simp, grind =]
theorem mem_shannonEqualityPolys_iff {n : ℕ} {V : Fin n → Type*}
    {G : ∀ i : Fin n, SimpleGraph (V i)} {p : MvPolynomial (Fin n) ℕ} :
    p ∈ shannonEqualityPolys G ↔
      (polyGraph G p).shannonCapacity = MvPolynomial.aeval (fun i ↦ (G i).shannonCapacity) p :=
  Iff.rfl

/-- Additive left downward closure of `shannonEqualityPolys`: if `p + q ∈ shannonEqualityPolys G`,
then `p ∈ shannonEqualityPolys G`. -/
theorem mem_shannonEqualityPolys_left_of_add {n : ℕ} {V : Fin n → Type*} [∀ i, Finite (V i)]
    {G : ∀ i : Fin n, SimpleGraph (V i)} {p q : MvPolynomial (Fin n) ℕ}
    (h : p + q ∈ shannonEqualityPolys G) : p ∈ shannonEqualityPolys G := by
  rw [mem_shannonEqualityPolys_iff] at h ⊢
  have hp := aeval_shannonCapacity_le_polyGraph G p
  have hq := aeval_shannonCapacity_le_polyGraph G q
  have hsum : (polyGraph G p).shannonCapacity + (polyGraph G q).shannonCapacity ≤
      (polyGraph G (p + q)).shannonCapacity := by
    rw [(polyGraphAddIso G p q).shannonCapacity_eq]
    exact shannonCapacity_add_ge (polyGraph G p) (polyGraph G q)
  rw [h, map_add] at hsum
  linarith

/-- Additive right downward closure of `shannonEqualityPolys`: if `p + q ∈ shannonEqualityPolys G`,
then `q ∈ shannonEqualityPolys G`. -/
theorem mem_shannonEqualityPolys_right_of_add {n : ℕ} {V : Fin n → Type*} [∀ i, Finite (V i)]
    {G : ∀ i : Fin n, SimpleGraph (V i)} {p q : MvPolynomial (Fin n) ℕ}
    (h : p + q ∈ shannonEqualityPolys G) : q ∈ shannonEqualityPolys G :=
  mem_shannonEqualityPolys_left_of_add (add_comm p q ▸ h)

/-- Multiplicative left downward closure of `shannonEqualityPolys` on nonempty finite graphs:
if `p * q ∈ shannonEqualityPolys G` and `q ≠ 0`, then `p ∈ shannonEqualityPolys G`. -/
theorem mem_shannonEqualityPolys_left_of_mul {n : ℕ} {V : Fin n → Type*} [∀ i, Finite (V i)]
    [∀ i, Nonempty (V i)] {G : ∀ i : Fin n, SimpleGraph (V i)} {p q : MvPolynomial (Fin n) ℕ}
    (h : p * q ∈ shannonEqualityPolys G) (hq : q ≠ 0) : p ∈ shannonEqualityPolys G := by
  rw [mem_shannonEqualityPolys_iff] at h ⊢
  let f : Fin n → ℝ := fun i ↦ (G i).shannonCapacity
  have hp_le := aeval_shannonCapacity_le_polyGraph G p
  have hq_le := aeval_shannonCapacity_le_polyGraph G q
  have hq_ge : 1 ≤ MvPolynomial.aeval f q := one_le_aeval_shannonCapacity_of_ne_zero G hq
  have hq_pos : 0 < MvPolynomial.aeval f q := zero_lt_one.trans_le hq_ge
  have hp_nn : 0 ≤ (polyGraph G p).shannonCapacity := (polyGraph G p).shannonCapacity_nonneg
  have hmul_le : (polyGraph G p).shannonCapacity * (polyGraph G q).shannonCapacity ≤
      (polyGraph G (p * q)).shannonCapacity := by
    rw [(polyGraphMulIso G p q).shannonCapacity_eq]
    exact Papers.arxiv_2204_06853.shannonCapacity_mul_le_strongProd
      (polyGraph G p) (polyGraph G q)
  have hchain : (polyGraph G p).shannonCapacity * MvPolynomial.aeval f q ≤
      MvPolynomial.aeval f p * MvPolynomial.aeval f q := by
    calc (polyGraph G p).shannonCapacity * MvPolynomial.aeval f q
      _ ≤ (polyGraph G p).shannonCapacity * (polyGraph G q).shannonCapacity :=
        mul_le_mul_of_nonneg_left hq_le hp_nn
      _ ≤ (polyGraph G (p * q)).shannonCapacity := hmul_le
      _ = MvPolynomial.aeval f p * MvPolynomial.aeval f q := by
        rw [h, map_mul]
  exact le_antisymm (le_of_mul_le_mul_right hchain hq_pos) hp_le

/-- Multiplicative right downward closure of `shannonEqualityPolys` on nonempty finite graphs:
if `p * q ∈ shannonEqualityPolys G` and `p ≠ 0`, then `q ∈ shannonEqualityPolys G`. -/
theorem mem_shannonEqualityPolys_right_of_mul {n : ℕ} {V : Fin n → Type*} [∀ i, Finite (V i)]
    [∀ i, Nonempty (V i)] {G : ∀ i : Fin n, SimpleGraph (V i)} {p q : MvPolynomial (Fin n) ℕ}
    (h : p * q ∈ shannonEqualityPolys G) (hp : p ≠ 0) : q ∈ shannonEqualityPolys G :=
  mem_shannonEqualityPolys_left_of_mul (mul_comm p q ▸ h) hp

/-- Power closure of `shannonEqualityPolys`: if `p ∈ shannonEqualityPolys G`, then
`p ^ k ∈ shannonEqualityPolys G` for every `k : ℕ`. -/
theorem pow_mem_shannonEqualityPolys {n : ℕ} {V : Fin n → Type*} [∀ i, Finite (V i)]
    {G : ∀ i : Fin n, SimpleGraph (V i)} {p : MvPolynomial (Fin n) ℕ}
    (h : p ∈ shannonEqualityPolys G) (k : ℕ) : p ^ k ∈ shannonEqualityPolys G := by
  rw [mem_shannonEqualityPolys_iff] at h ⊢
  rw [(polyGraphPowIso G p k).shannonCapacity_eq,
    Papers.arxiv_2204_06853.shannonCapacity_strongPow, h, map_pow]

end EqualitySet

/-! ### 3. Monomial Closure, Multinomial Bound, and the Equality Dichotomy -/

section Dichotomy

private lemma one_le_coeff_pow_sum {n k : ℕ} {p : MvPolynomial (Fin n) ℕ}
    {a : Fin k → (Fin n →₀ ℕ)} (ha : ∀ j : Fin k, 1 ≤ p.coeff (a j)) :
    1 ≤ (p ^ k).coeff (∑ j : Fin k, a j) := by
  classical
  induction k with
  | zero => simp
  | succ m ih =>
    rw [pow_succ', Fin.sum_univ_succ, MvPolynomial.coeff_mul]
    have hmem : (a 0, ∑ j : Fin m, a j.succ) ∈
        Finset.antidiagonal (a 0 + ∑ j : Fin m, a j.succ) :=
      Finset.mem_antidiagonal.mpr rfl
    have hterm : 1 ≤ p.coeff (a 0) * (p ^ m).coeff (∑ j : Fin m, a j.succ) :=
      Nat.mul_pos (ha 0) (ih fun j ↦ ha j.succ)
    calc 1
      _ ≤ p.coeff (a 0) * (p ^ m).coeff (∑ j : Fin m, a j.succ) := hterm
      _ ≤ ∑ x ∈ Finset.antidiagonal (a 0 + ∑ j : Fin m, a j.succ),
            p.coeff x.1 * (p ^ m).coeff x.2 :=
        Finset.single_le_sum (f := fun x ↦ p.coeff x.1 * (p ^ m).coeff x.2)
          (fun _ _ ↦ Nat.zero_le _) hmem

/-- If some polynomial in `shannonEqualityPolys G` involves all `n` variables on nonempty finite
graphs `G`, then every monic monomial `MvPolynomial.monomial e 1` belongs to
`shannonEqualityPolys G`. -/
theorem monomial_one_mem_shannonEqualityPolys_of_exists_vars {n : ℕ} {V : Fin n → Type*}
    [∀ i, Finite (V i)] [∀ i, Nonempty (V i)] (G : ∀ i : Fin n, SimpleGraph (V i))
    (hp : ∃ p ∈ shannonEqualityPolys G, ∀ i : Fin n, i ∈ p.vars) (e : Fin n →₀ ℕ) :
    MvPolynomial.monomial e 1 ∈ shannonEqualityPolys G := by
  classical
  obtain ⟨p, hp_mem, hp_vars⟩ := hp
  have hvar : ∀ i : Fin n, ∃ m : Fin n →₀ ℕ, 1 ≤ p.coeff m ∧ 1 ≤ m i := fun i ↦ by
    obtain ⟨m, hm_supp, hm_var⟩ := (MvPolynomial.mem_vars_iff_mem_support i).mp (hp_vars i)
    exact ⟨m, Nat.pos_of_ne_zero (MvPolynomial.mem_support_iff.mp hm_supp),
      Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hm_var)⟩
  choose m hm_coeff hm_pos using hvar
  let e₀ : Fin n →₀ ℕ := ∑ j : Fin n, m j
  have he₀_coeff : 1 ≤ (p ^ n).coeff e₀ := one_le_coeff_pow_sum hm_coeff
  have he₀_supp : e₀ ∈ (p ^ n).support :=
    MvPolynomial.mem_support_iff.mpr (Nat.pos_iff_ne_zero.mp he₀_coeff)
  let r' : MvPolynomial (Fin n) ℕ :=
    MvPolynomial.monomial e₀ ((p ^ n).coeff e₀ - 1) +
      ∑ d ∈ (p ^ n).support.erase e₀, MvPolynomial.monomial d ((p ^ n).coeff d)
  have hsplit : p ^ n = MvPolynomial.monomial e₀ 1 + r' := by
    conv_lhs => rw [MvPolynomial.as_sum (p ^ n), ← Finset.add_sum_erase _ _ he₀_supp]
    have hcoeff_eq : (p ^ n).coeff e₀ = 1 + ((p ^ n).coeff e₀ - 1) :=
      (Nat.add_sub_cancel' he₀_coeff).symm
    conv_lhs =>
      arg 1
      rw [hcoeff_eq, map_add]
    exact add_assoc _ _ _
  have he₀_mem : MvPolynomial.monomial e₀ 1 ∈ shannonEqualityPolys G := by
    have hpow := pow_mem_shannonEqualityPolys hp_mem n
    rw [hsplit] at hpow
    exact mem_shannonEqualityPolys_left_of_add hpow
  have he₀_pos : ∀ i : Fin n, 1 ≤ e₀ i := fun i ↦ by
    have hle : m i i ≤ ∑ j : Fin n, m j i :=
      Finset.single_le_sum (f := fun j ↦ m j i) (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ i)
    simpa [e₀] using (hm_pos i).trans hle
  let N : ℕ := Finset.univ.sup (fun i : Fin n ↦ e i) + 1
  have hle_smul : e ≤ N • e₀ := by
    intro i
    have hsup : e i ≤ Finset.univ.sup (fun j : Fin n ↦ e j) :=
      Finset.le_sup (Finset.mem_univ i)
    have hN : e i ≤ N := hsup.trans (Nat.le_succ _)
    have hmul : N ≤ N * e₀ i := Nat.le_mul_of_pos_right N (he₀_pos i)
    simpa [Finsupp.smul_apply, smul_eq_mul] using hN.trans hmul
  let ν : Fin n →₀ ℕ := N • e₀ - e
  have hmul_eq :
      MvPolynomial.monomial e (1 : ℕ) * MvPolynomial.monomial ν 1 =
        (MvPolynomial.monomial e₀ 1) ^ N := by
    rw [MvPolynomial.monomial_mul_monomial, mul_one, add_tsub_cancel_of_le hle_smul,
      MvPolynomial.monomial_pow, one_pow]
  have hν_ne : MvPolynomial.monomial ν (1 : ℕ) ≠ 0 := by simp
  have hpow_mem : (MvPolynomial.monomial e₀ (1 : ℕ)) ^ N ∈ shannonEqualityPolys G :=
    pow_mem_shannonEqualityPolys he₀_mem N
  rw [← hmul_eq] at hpow_mem
  exact mem_shannonEqualityPolys_left_of_mul hpow_mem hν_ne

private lemma aeval_monomial_sum {n k : ℕ} (f : Fin n → ℝ) (φ : Fin k → (Fin n →₀ ℕ)) :
    MvPolynomial.aeval f (MvPolynomial.monomial (∑ t : Fin k, φ t) (1 : ℕ)) =
      ∏ t : Fin k, MvPolynomial.aeval f (MvPolynomial.monomial (φ t) 1) := by
  have hmon :
      MvPolynomial.monomial (∑ t : Fin k, φ t) (1 : ℕ) =
        ∏ t : Fin k, MvPolynomial.monomial (φ t) 1 := by
    induction (Finset.univ : Finset (Fin k)) using Finset.induction_on with
    | empty => simp
    | insert t s hts ih =>
      rw [Finset.sum_insert hts, Finset.prod_insert hts, ← ih,
        MvPolynomial.monomial_mul_monomial, mul_one]
  rw [hmon, map_prod]

private lemma sum_polyGraphIdx_aeval_monomial {n : ℕ} (f : Fin n → ℝ)
    (r : MvPolynomial (Fin n) ℕ) :
    (∑ m : PolyGraphIdx n r, MvPolynomial.aeval f (MvPolynomial.monomial m.1 1)) =
      MvPolynomial.aeval f r := by
  classical
  let eSupp : PolyGraphIdx n r ≃ Σ e : r.support, Fin (r.coeff e.1) :=
    { toFun := fun m ↦
        ⟨⟨m.1, MvPolynomial.mem_support_iff.mpr (Nat.pos_iff_ne_zero.mp m.2.pos)⟩, m.2⟩
      invFun := fun m ↦ ⟨m.1.1, m.2⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }
  have hsum_equiv := Fintype.sum_equiv eSupp
    (fun m : PolyGraphIdx n r ↦ MvPolynomial.aeval f (MvPolynomial.monomial m.1 1))
    (fun p : Σ e : r.support, Fin (r.coeff e.1) ↦
      MvPolynomial.aeval f (MvPolynomial.monomial p.1.1 1))
    (fun _ ↦ rfl)
  rw [hsum_equiv, Fintype.sum_sigma]
  have hconst : ∀ e : r.support,
      (∑ _ : Fin (r.coeff e.1), MvPolynomial.aeval f (MvPolynomial.monomial e.1 1)) =
        MvPolynomial.aeval f (MvPolynomial.monomial e.1 (r.coeff e.1)) := fun e ↦ by
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    have hmon : MvPolynomial.monomial e.1 (r.coeff e.1) =
        MvPolynomial.C (r.coeff e.1) * MvPolynomial.monomial e.1 1 := by
      rw [← MvPolynomial.monomial_zero', MvPolynomial.monomial_mul_monomial, zero_add, mul_one]
    rw [hmon, map_mul, MvPolynomial.aeval_C]
    simp
  simp_rw [hconst]
  rw [Finset.sum_coe_sort r.support
      (fun e ↦ MvPolynomial.aeval f (MvPolynomial.monomial e (r.coeff e))),
    ← map_sum, ← MvPolynomial.as_sum]

/-- **Multinomial independence-number bound**: if every monic monomial belongs to
`shannonEqualityPolys G`, then for every `r : MvPolynomial (Fin n) ℕ` and `k : ℕ`,
`(((polyGraph G r).strongPow k).indepNum : ℝ) ≤`
`(MvPolynomial.aeval (fun i ↦ (G i).shannonCapacity) r) ^ k`. -/
theorem indepNum_polyGraph_pow_le_aeval_pow {n : ℕ} {V : Fin n → Type*} [∀ i, Finite (V i)]
    (G : ∀ i : Fin n, SimpleGraph (V i))
    (hmon : ∀ e : Fin n →₀ ℕ, MvPolynomial.monomial e 1 ∈ shannonEqualityPolys G)
    (r : MvPolynomial (Fin n) ℕ) (k : ℕ) :
    (((polyGraph G r).strongPow k).indepNum : ℝ) ≤
      (MvPolynomial.aeval (fun i ↦ (G i).shannonCapacity) r) ^ k := by
  let f : Fin n → ℝ := fun i ↦ (G i).shannonCapacity
  rw [indepNum_polyGraph_strongPow G r k, Nat.cast_sum]
  calc ∑ φ : Fin k → PolyGraphIdx n r, ((monomialGraph G (∑ t : Fin k, (φ t).1)).indepNum : ℝ)
    _ ≤ ∑ φ : Fin k → PolyGraphIdx n r, (monomialGraph G (∑ t : Fin k, (φ t).1)).shannonCapacity :=
      Finset.sum_le_sum fun φ _ ↦
        (monomialGraph G (∑ t : Fin k, (φ t).1)).indepNum_le_shannonCapacity
    _ = ∑ φ : Fin k → PolyGraphIdx n r,
          (polyGraph G (MvPolynomial.monomial (∑ t : Fin k, (φ t).1) 1)).shannonCapacity :=
      Finset.sum_congr rfl fun φ _ ↦ (polyGraphMonomialOneIso G _).symm.shannonCapacity_eq
    _ = ∑ φ : Fin k → PolyGraphIdx n r,
          MvPolynomial.aeval f (MvPolynomial.monomial (∑ t : Fin k, (φ t).1) 1) :=
      Finset.sum_congr rfl fun φ _ ↦ (mem_shannonEqualityPolys_iff.mp (hmon _))
    _ = ∑ φ : Fin k → PolyGraphIdx n r,
          ∏ t : Fin k, MvPolynomial.aeval f (MvPolynomial.monomial (φ t).1 1) :=
      Finset.sum_congr rfl fun φ _ ↦ aeval_monomial_sum f fun t ↦ (φ t).1
    _ = (∑ m : PolyGraphIdx n r, MvPolynomial.aeval f (MvPolynomial.monomial m.1 1)) ^ k :=
      (Fintype.sum_pow (fun m : PolyGraphIdx n r ↦
        MvPolynomial.aeval f (MvPolynomial.monomial m.1 1)) k).symm
    _ = (MvPolynomial.aeval f r) ^ k := by
      rw [sum_polyGraphIdx_aeval_monomial]

/-- If every monic monomial belongs to `shannonEqualityPolys G`, then every polynomial `r` belongs
to `shannonEqualityPolys G`. -/
theorem mem_shannonEqualityPolys_of_forall_monomial {n : ℕ} {V : Fin n → Type*} [∀ i, Finite (V i)]
    (G : ∀ i : Fin n, SimpleGraph (V i))
    (hmon : ∀ e : Fin n →₀ ℕ, MvPolynomial.monomial e 1 ∈ shannonEqualityPolys G)
    (r : MvPolynomial (Fin n) ℕ) : r ∈ shannonEqualityPolys G := by
  rw [mem_shannonEqualityPolys_iff]
  let f : Fin n → ℝ := fun i ↦ (G i).shannonCapacity
  refine le_antisymm ?_ (aeval_shannonCapacity_le_polyGraph G r)
  have hA_nn : 0 ≤ MvPolynomial.aeval f r := aeval_shannonCapacity_nonneg G r
  refine le_of_tendsto
    (Papers.arxiv_2204_06853.tendsto_indepNum_strongPow_rpow_shannonCapacity (polyGraph G r))
    (Filter.eventually_atTop.mpr ⟨1, fun k hk ↦ ?_⟩)
  have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr hk
  have hpow := indepNum_polyGraph_pow_le_aeval_pow G hmon r k
  calc (((polyGraph G r).strongPow k).indepNum : ℝ) ^ (1 / (k : ℝ))
    _ ≤ ((MvPolynomial.aeval f r) ^ k) ^ (1 / (k : ℝ)) :=
      Real.rpow_le_rpow (Nat.cast_nonneg _) hpow (by positivity)
    _ = MvPolynomial.aeval f r := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hA_nn, mul_one_div_cancel hk_pos.ne',
        Real.rpow_one]

/-- **Polynomial Shannon capacity equality dichotomy**: for nonempty finite simple graphs
`G : ∀ i : Fin n, SimpleGraph (V i)`, equality `Θ(p(G)) = p(Θ(G))` holds for every polynomial
`p : MvPolynomial (Fin n) ℕ` if and only if it holds for some polynomial in which all variables
`0, ..., n - 1` occur. -/
theorem shannonEqualityPolys_eq_univ_iff {n : ℕ} {V : Fin n → Type*} [∀ i, Finite (V i)]
    [∀ i, Nonempty (V i)] (G : ∀ i : Fin n, SimpleGraph (V i)) :
    shannonEqualityPolys G = Set.univ ↔
      ∃ p ∈ shannonEqualityPolys G, ∀ i : Fin n, i ∈ p.vars := by
  classical
  constructor
  · intro huniv
    let e₀ : Fin n →₀ ℕ := ∑ j : Fin n, Finsupp.single j 1
    refine ⟨MvPolynomial.monomial e₀ 1, by rw [huniv]; trivial, fun i ↦ ?_⟩
    rw [MvPolynomial.vars_monomial (one_ne_zero : (1 : ℕ) ≠ 0), Finsupp.mem_support_iff]
    have he₀ : e₀ i = 1 := by
      simp [e₀]
    simp [he₀]
  · intro hp
    rw [Set.eq_univ_iff_forall]
    exact mem_shannonEqualityPolys_of_forall_monomial G
      (monomial_one_mem_shannonEqualityPolys_of_exists_vars G hp)

/-- Universal-quantifier form of the polynomial Shannon capacity equality dichotomy on nonempty
finite simple graphs. -/
theorem forall_mem_shannonEqualityPolys_iff {n : ℕ} {V : Fin n → Type*} [∀ i, Finite (V i)]
    [∀ i, Nonempty (V i)] (G : ∀ i : Fin n, SimpleGraph (V i)) :
    (∀ p : MvPolynomial (Fin n) ℕ, p ∈ shannonEqualityPolys G) ↔
      ∃ p ∈ shannonEqualityPolys G, ∀ i : Fin n, i ∈ p.vars :=
  (Set.eq_univ_iff_forall.symm).trans (shannonEqualityPolys_eq_univ_iff G)

end Dichotomy

/-! ### 4. Concrete $C_5$ and Schläfli Witnesses and Empty-Vertex Sharpness Boundary -/

section Witnesses

/-- Intended-domain witness on `n = 2` with `G := fun _ : Fin 2 ↦ cycleGraph 5`: since
`X 0 * X 1` realizes equality via `shannonCapacity_strongPow` and involves both variables,
`shannonEqualityPolys G = Set.univ`. -/
theorem shannonEqualityPolys_cycleGraph_five_pair_eq_univ :
    shannonEqualityPolys (fun _ : Fin 2 ↦ cycleGraph 5) = Set.univ := by
  classical
  let G : ∀ _ : Fin 2, SimpleGraph (Fin 5) := fun _ ↦ cycleGraph 5
  let p : MvPolynomial (Fin 2) ℕ := MvPolynomial.X 0 * MvPolynomial.X 1
  refine (shannonEqualityPolys_eq_univ_iff G).mpr ⟨p, ?_, fun i ↦ ?_⟩
  · rw [mem_shannonEqualityPolys_iff]
    have hiso : polyGraph G p ≃g (cycleGraph 5).strongPow 2 :=
      (polyGraphMulIso G (MvPolynomial.X 0) (MvPolynomial.X 1)).trans <|
        (Iso.strongProdCongr (polyGraphXIso G 0) (polyGraphXIso G 1)).trans <|
          ((Iso.strongPowSucc (cycleGraph 5) 1).trans
            (Iso.strongProdCongr Iso.refl (Iso.strongPowOne (cycleGraph 5)))).symm
    rw [hiso.shannonCapacity_eq, Papers.arxiv_2204_06853.shannonCapacity_strongPow,
      map_mul, MvPolynomial.aeval_X, MvPolynomial.aeval_X]
    dsimp only [G]
    ring
  · have hp_mon : p = MvPolynomial.monomial (Finsupp.single 0 1 + Finsupp.single 1 1) 1 := by
      simp [p, MvPolynomial.X, MvPolynomial.monomial_mul_monomial]
    rw [hp_mon, MvPolynomial.vars_monomial one_ne_zero, Finsupp.mem_support_iff]
    fin_cases i <;> simp

/-- Explicit evaluation of `X 0 + X 1` on `(cycleGraph 5, cycleGraph 5)`:
`(polyGraph (fun _ : Fin 2 ↦ cycleGraph 5) (X 0 + X 1)).shannonCapacity = 2 * Real.sqrt 5`. -/
theorem shannonCapacity_polyGraph_cycleGraph_five_add :
    (polyGraph (fun _ : Fin 2 ↦ cycleGraph 5)
      (MvPolynomial.X 0 + MvPolynomial.X 1)).shannonCapacity = 2 * Real.sqrt 5 := by
  have hmem : MvPolynomial.X 0 + MvPolynomial.X 1 ∈
      shannonEqualityPolys (fun _ : Fin 2 ↦ cycleGraph 5) := by
    rw [shannonEqualityPolys_cycleGraph_five_pair_eq_univ]
    trivial
  rw [mem_shannonEqualityPolys_iff.mp hmem, map_add, MvPolynomial.aeval_X, MvPolynomial.aeval_X,
    Papers.arxiv_2204_06853.shannonCapacity_cycleGraph_five]
  ring

private def uliftIso {V : Type*} (G : SimpleGraph V) :
    (G.comap ULift.down : SimpleGraph (ULift V)) ≃g G where
  toFun := ULift.down
  invFun := ULift.up
  left_inv _ := rfl
  right_inv _ := rfl
  map_rel_iff' := Iff.rfl

/-- **Sharpness of the nonemptiness hypothesis**: if `G₁` and `G₂` satisfy strict strong-product
supermultiplicativity `G₁.shannonCapacity * G₂.shannonCapacity < (G₁ ⊠ G₂).shannonCapacity`, then
adjoining an empty graph `G₀ : SimpleGraph Empty` produces a finite triple `G` on `Fin 3`
(with `V 0` empty and `V 1`, `V 2` nonempty) such that `X 0 * X 1 * X 2 ∈ shannonEqualityPolys G`
with all three variables occurring, yet `X 1 * X 2 ∉ shannonEqualityPolys G` and hence
`shannonEqualityPolys G ≠ Set.univ`. -/
theorem exists_shannonEqualityPolys_ne_univ_of_mul_lt_strongProd.{u₁, u₂}
    {V₁ : Type u₁} {V₂ : Type u₂} [Finite V₁] [Finite V₂]
    (G₀ : SimpleGraph Empty) (G₁ : SimpleGraph V₁) (G₂ : SimpleGraph V₂)
    (h : G₁.shannonCapacity * G₂.shannonCapacity < (G₁ ⊠ G₂).shannonCapacity) :
    ∃ (V : Fin 3 → Type (max u₁ u₂)) (G : ∀ i : Fin 3, SimpleGraph (V i)),
      (∀ i, Finite (V i)) ∧ IsEmpty (V 0) ∧ Nonempty (V 1) ∧ Nonempty (V 2) ∧
      Nonempty (G 0 ≃g G₀) ∧ Nonempty (G 1 ≃g G₁) ∧ Nonempty (G 2 ≃g G₂) ∧
      MvPolynomial.X 0 * MvPolynomial.X 1 * MvPolynomial.X 2 ∈ shannonEqualityPolys G ∧
      (∀ i : Fin 3, i ∈ (MvPolynomial.X 0 * MvPolynomial.X 1 * MvPolynomial.X 2 :
        MvPolynomial (Fin 3) ℕ).vars) ∧
      MvPolynomial.X 1 * MvPolynomial.X 2 ∉ shannonEqualityPolys G ∧
      shannonEqualityPolys G ≠ Set.univ := by
  classical
  have hV₁ : Nonempty V₁ := by
    by_contra hne
    have : IsEmpty V₁ := not_nonempty_iff.mp hne
    rw [G₁.shannonCapacity_eq_zero_of_isEmpty,
      shannonCapacity_strongProd_eq_zero_of_isEmpty_left, zero_mul] at h
    exact lt_irrefl 0 h
  have hV₂ : Nonempty V₂ := by
    by_contra hne
    have : IsEmpty V₂ := not_nonempty_iff.mp hne
    rw [G₂.shannonCapacity_eq_zero_of_isEmpty,
      shannonCapacity_strongProd_eq_zero_of_isEmpty_right, mul_zero] at h
    exact lt_irrefl 0 h
  let V : Fin 3 → Type (max u₁ u₂) :=
    ![ULift.{max u₁ u₂} Empty, ULift.{max u₁ u₂} V₁, ULift.{max u₁ u₂} V₂]
  let G : ∀ i : Fin 3, SimpleGraph (V i) :=
    Fin.cases (G₀.comap ULift.down)
      (Fin.cases (G₁.comap ULift.down) (Fin.cases (G₂.comap ULift.down) fun i ↦ Fin.elim0 i))
  have hfin : ∀ i : Fin 3, Finite (V i) := fun i ↦ by
    fin_cases i
    · dsimp only [V]; exact Finite.of_equiv Empty Equiv.ulift.symm
    · dsimp only [V]; exact Finite.of_equiv V₁ Equiv.ulift.symm
    · dsimp only [V]; exact Finite.of_equiv V₂ Equiv.ulift.symm
  have h0_empty : IsEmpty (V 0) := ⟨fun x ↦ x.down.elim⟩
  have h1_ne : Nonempty (V 1) := ⟨ULift.up (Classical.choice hV₁)⟩
  have h2_ne : Nonempty (V 2) := ⟨ULift.up (Classical.choice hV₂)⟩
  have e0 : G 0 ≃g G₀ := uliftIso G₀
  have e1 : G 1 ≃g G₁ := uliftIso G₁
  have e2 : G 2 ≃g G₂ := uliftIso G₂
  have hmem_triple :
      MvPolynomial.X 0 * MvPolynomial.X 1 * MvPolynomial.X 2 ∈ shannonEqualityPolys G := by
    rw [mem_shannonEqualityPolys_iff]
    have hiso :
        polyGraph G (MvPolynomial.X 0 * MvPolynomial.X 1 * MvPolynomial.X 2) ≃g
          (G 0 ⊠ G 1) ⊠ G 2 :=
      (polyGraphMulIso G (MvPolynomial.X 0 * MvPolynomial.X 1) (MvPolynomial.X 2)).trans <|
        Iso.strongProdCongr
          ((polyGraphMulIso G (MvPolynomial.X 0) (MvPolynomial.X 1)).trans
            (Iso.strongProdCongr (polyGraphXIso G 0) (polyGraphXIso G 1)))
          (polyGraphXIso G 2)
    have h_empty_prod : IsEmpty (((V 0) × (V 1)) × (V 2)) :=
      ⟨fun x ↦ h0_empty.false x.1.1⟩
    have hlhs :
        (polyGraph G (MvPolynomial.X 0 * MvPolynomial.X 1 * MvPolynomial.X 2)).shannonCapacity =
          0 := by
      rw [hiso.shannonCapacity_eq, ((G 0 ⊠ G 1) ⊠ G 2).shannonCapacity_eq_zero_of_isEmpty]
    have hrhs :
        MvPolynomial.aeval (fun i ↦ (G i).shannonCapacity)
          (MvPolynomial.X 0 * MvPolynomial.X 1 * MvPolynomial.X 2 :
            MvPolynomial (Fin 3) ℕ) = 0 := by
      rw [map_mul, map_mul, MvPolynomial.aeval_X, MvPolynomial.aeval_X, MvPolynomial.aeval_X,
        (G 0).shannonCapacity_eq_zero_of_isEmpty, zero_mul, zero_mul]
    rw [hlhs, hrhs]
  have hvars :
      ∀ i : Fin 3, i ∈ (MvPolynomial.X 0 * MvPolynomial.X 1 * MvPolynomial.X 2 :
        MvPolynomial (Fin 3) ℕ).vars := fun i ↦ by
    have hmon :
        (MvPolynomial.X 0 * MvPolynomial.X 1 * MvPolynomial.X 2 : MvPolynomial (Fin 3) ℕ) =
          MvPolynomial.monomial
            (Finsupp.single 0 1 + Finsupp.single 1 1 + Finsupp.single 2 1) 1 := by
      simp [MvPolynomial.X, MvPolynomial.monomial_mul_monomial]
    rw [hmon, MvPolynomial.vars_monomial (one_ne_zero : (1 : ℕ) ≠ 0), Finsupp.mem_support_iff]
    fin_cases i <;> simp
  have hnot_pair : MvPolynomial.X 1 * MvPolynomial.X 2 ∉ shannonEqualityPolys G := by
    rw [mem_shannonEqualityPolys_iff]
    have hiso : polyGraph G (MvPolynomial.X 1 * MvPolynomial.X 2) ≃g G₁ ⊠ G₂ :=
      (polyGraphMulIso G (MvPolynomial.X 1) (MvPolynomial.X 2)).trans <|
        Iso.strongProdCongr ((polyGraphXIso G 1).trans e1) ((polyGraphXIso G 2).trans e2)
    rw [hiso.shannonCapacity_eq, map_mul, MvPolynomial.aeval_X, MvPolynomial.aeval_X,
      e1.shannonCapacity_eq, e2.shannonCapacity_eq]
    exact ne_of_gt h
  have hne_univ : shannonEqualityPolys G ≠ Set.univ := fun heq ↦
    hnot_pair (by rw [heq]; trivial)
  exact ⟨V, G, hfin, h0_empty, h1_ne, h2_ne, ⟨e0⟩, ⟨e1⟩, ⟨e2⟩,
    hmem_triple, hvars, hnot_pair, hne_univ⟩

/-- Unconditional sharpness witness for the nonemptiness hypothesis in Theorem 3, instantiated with
`(⊥ : SimpleGraph Empty)`, `schlafliGraph`, and `schlafliGraphᶜ`. -/
theorem exists_shannonEqualityPolys_ne_univ_of_isEmpty :
    ∃ (V : Fin 3 → Type) (G : ∀ i : Fin 3, SimpleGraph (V i)),
      (∀ i, Finite (V i)) ∧ IsEmpty (V 0) ∧ Nonempty (V 1) ∧ Nonempty (V 2) ∧
      MvPolynomial.X 0 * MvPolynomial.X 1 * MvPolynomial.X 2 ∈ shannonEqualityPolys G ∧
      (∀ i : Fin 3, i ∈ (MvPolynomial.X 0 * MvPolynomial.X 1 * MvPolynomial.X 2 :
        MvPolynomial (Fin 3) ℕ).vars) ∧
      MvPolynomial.X 1 * MvPolynomial.X 2 ∉ shannonEqualityPolys G ∧
      shannonEqualityPolys G ≠ Set.univ := by
  obtain ⟨V, G, hfin, h0, h1, h2, _, _, _, hmem, hvars, hnot_pair, hne_univ⟩ :=
    exists_shannonEqualityPolys_ne_univ_of_mul_lt_strongProd
      (⊥ : SimpleGraph Empty) schlafliGraph schlafliGraphᶜ
      shannonCapacity_schlafliGraph_mul_lt_strongProd
  exact ⟨V, G, hfin, h0, h1, h2, hmem, hvars, hnot_pair, hne_univ⟩

/-- Concrete non-equality witness on a nonempty finite pair: for
`G := Fin.cases schlafliGraph (fun _ ↦ schlafliGraphᶜ)`, Haemers's strict inequality
`Θ(G) Θ(\overline{G}) < Θ(G ⊠ \overline{G})` yields `X 0 * X 1 ∉ shannonEqualityPolys G` and
`shannonEqualityPolys G ≠ Set.univ`. -/
theorem shannonEqualityPolys_schlafli_pair_ne_univ :
    let G : ∀ _ : Fin 2, SimpleGraph SchlafliLine :=
      Fin.cases schlafliGraph (fun _ ↦ schlafliGraphᶜ)
    MvPolynomial.X 0 * MvPolynomial.X 1 ∉ shannonEqualityPolys G ∧
      shannonEqualityPolys G ≠ Set.univ := by
  intro G
  have hnot_pair : MvPolynomial.X 0 * MvPolynomial.X 1 ∉ shannonEqualityPolys G := by
    rw [mem_shannonEqualityPolys_iff]
    have hiso : polyGraph G (MvPolynomial.X 0 * MvPolynomial.X 1) ≃g
        schlafliGraph ⊠ schlafliGraphᶜ :=
      (polyGraphMulIso G (MvPolynomial.X 0) (MvPolynomial.X 1)).trans <|
        Iso.strongProdCongr (polyGraphXIso G 0) (polyGraphXIso G 1)
    rw [hiso.shannonCapacity_eq, map_mul, MvPolynomial.aeval_X, MvPolynomial.aeval_X]
    exact ne_of_gt shannonCapacity_schlafliGraph_mul_lt_strongProd
  exact ⟨hnot_pair, fun heq ↦ hnot_pair (by rw [heq]; trivial)⟩

end Witnesses

end Papers.arxiv_2204_06853
