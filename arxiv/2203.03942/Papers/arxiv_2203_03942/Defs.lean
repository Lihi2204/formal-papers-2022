module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Piotr Miska, Maciej Ulas, "On the
   Diophantine equation $\sigma_{2}(\overline{X}_{n})=\sigma_{n}(\overline{X}_{n})$",
   arXiv:2203.03942, https://arxiv.org/abs/2203.03942. Original paper copyright (c) 2022 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Data.Fin.Tuple.Basic
public import Mathlib.Data.Set.Card
public import Mathlib.RingTheory.MvPolynomial.Symmetric.Defs
public import Mathlib.Topology.Instances.Real.Lemmas
public import TauCeti.RingTheory.MvPolynomial.Symmetric.Elementary

/-!
# Core Definitions and Elementary Symmetric Identities

This module defines the solution sets $S(n)$ and $S_i(n)$ of the Diophantine equation
$\sigma_2(\overline{X}_n) = \sigma_n(\overline{X}_n)$ for non-decreasing tuples of positive
integers $\overline{X}_n = (x_1, \dots, x_n)$, along with tuple constructors, the auxiliary
quadratic factor $f(n, \overline{X}_{n-2})$, the ratio sets $D$ and $D_3$, and the minimal
distinct-entry count $M(n)$.

## Main declarations

* `esymmTuple`: the $k$-th elementary symmetric polynomial $\sigma_k(\overline{X}_n)$ of a tuple
  `x : Fin n → ℕ`, defined via `Multiset.esymm (Finset.univ.val.map x) k`.
* `solutionSet`: the set $S(n)$ of positive non-decreasing tuples `x : Fin n → ℕ` solving
  $\sigma_2(\overline{X}_n) = \sigma_n(\overline{X}_n)$.
* `solutionSetWith`: the subset $S_i(n) \subseteq S(n)$ of solutions having $x_j = 1$ for
  $j \leq n - i$ and $x_j \geq 2$ for $j > n - i$.
* `rhsFactor` and `rhsFactorThree`: the auxiliary quantities $f(n, \overline{X}_{n-2})$ and
  $f(n, x) = \frac{1}{2}(n-2)((x+1)n + 2x^2 - 3x - 3)$.
* `ratioSet` and `ratioSetThree`: the sets $D$ and $D_3$ of last-two ratios $x_n / x_{n-1}$.
* `distinctCount` and `minDistinctCount`: the number of distinct entries $|X_n|$ and its minimum
  $M(n)$ over $S(n)$.

## Source correspondence

* Section 1, equation, definitions of $S(n)$ and $S_i(n)$ in
  `main.tex` (arXiv:2203.03942).
* Section 2, splitting identities and.
* Section 3, definitions of $f(n, x)$, $D$, and $D_3$.
* Section 4, definitions of $X_n$ and $M(n)$.
-/

@[expose] public section

namespace Papers.arxiv_2203_03942

open Finset

/-! ### Elementary symmetric polynomials on tuples -/

/-- The `k`-th elementary symmetric polynomial $\sigma_k(\overline{X}_n)$ of a tuple
`x : Fin n → ℕ`. -/
def esymmTuple {n : ℕ} (x : Fin n → ℕ) (k : ℕ) : ℕ :=
  (Finset.univ.val.map x).esymm k

theorem esymmTuple_def {n : ℕ} (x : Fin n → ℕ) (k : ℕ) :
    esymmTuple x k = (Finset.univ.val.map x).esymm k :=
  rfl

@[simp]
theorem esymmTuple_zero {n : ℕ} (x : Fin n → ℕ) : esymmTuple x 0 = 1 :=
  Multiset.esymm_zero _

@[simp]
theorem esymmTuple_one {n : ℕ} (x : Fin n → ℕ) : esymmTuple x 1 = ∑ j, x j := by
  rw [esymmTuple_def, Multiset.esymm_one]
  rfl

theorem esymmTuple_eq_sum_powersetCard {n : ℕ} (x : Fin n → ℕ) (k : ℕ) :
    esymmTuple x k = (Finset.univ.powersetCard k).sum fun t ↦ ∏ j ∈ t, x j :=
  Finset.esymm_map_val x Finset.univ k

theorem esymmTuple_of_lt {n k : ℕ} (x : Fin n → ℕ) (h : n < k) : esymmTuple x k = 0 := by
  rw [esymmTuple_def]
  exact Multiset.esymm_of_card_lt (by simpa using h)

private theorem multiset_univ_map_succ {n : ℕ} (x : Fin (n + 1) → ℕ) :
    (Finset.univ : Finset (Fin (n + 1))).val.map x =
      x 0 ::ₘ (Finset.univ : Finset (Fin n)).val.map (Fin.tail x) := by
  have huniv : (Finset.univ : Finset (Fin (n + 1))) =
      insert 0 ((Finset.univ : Finset (Fin n)).map (Fin.succEmb n)) := by
    ext j
    simp only [mem_univ, mem_insert, mem_map, true_iff]
    exact Fin.cases (Or.inl rfl) (fun i ↦ Or.inr ⟨i, trivial, rfl⟩) j
  have hnotmem : (0 : Fin (n + 1)) ∉ (Finset.univ : Finset (Fin n)).map (Fin.succEmb n) := by
    simp
  rw [huniv, Finset.insert_val_of_notMem hnotmem, Multiset.map_cons, Finset.map_val,
    Multiset.map_map]
  rfl

@[simp]
theorem esymmTuple_self {n : ℕ} (x : Fin n → ℕ) : esymmTuple x n = ∏ j, x j := by
  induction n with
  | zero => simp [esymmTuple_def]
  | succ n ih =>
    rw [esymmTuple_def, multiset_univ_map_succ, Multiset.esymm_cons,
      Multiset.esymm_of_card_lt (by simp), zero_add, ← esymmTuple_def, ih (Fin.tail x),
      Fin.prod_univ_succ]
    rfl

theorem sq_sum_eq_sum_sq_add_two_mul_esymmTuple_two {n : ℕ} (x : Fin n → ℕ) :
    (∑ j, x j) ^ 2 = ∑ j, x j ^ 2 + 2 * esymmTuple x 2 := by
  induction n with
  | zero => simp [esymmTuple_of_lt]
  | succ n ih =>
    have h2 : esymmTuple x 2 = esymmTuple (Fin.tail x) 2 + x 0 * ∑ j, Fin.tail x j := by
      rw [esymmTuple_def, multiset_univ_map_succ, Multiset.esymm_cons, ← esymmTuple_def,
        ← esymmTuple_def, esymmTuple_one]
    have hsum1 : ∑ j, x j = x 0 + ∑ j, Fin.tail x j := Fin.sum_univ_succ x
    have hsum2 : ∑ j, x j ^ 2 = x 0 ^ 2 + ∑ j, Fin.tail x j ^ 2 :=
      Fin.sum_univ_succ (fun j ↦ x j ^ 2)
    have ih' := ih (Fin.tail x)
    rw [hsum1, hsum2, h2]
    nlinarith

/-! ### Multiset and tuple concatenation identities -/

private theorem multiset_esymm_add_two (s t : Multiset ℕ) :
    (s + t).esymm 2 = s.esymm 1 * t.esymm 1 + s.esymm 2 + t.esymm 2 := by
  induction s using Multiset.induction_on with
  | empty =>
    have h0 : (0 : Multiset ℕ).esymm 2 = 0 := Multiset.esymm_of_card_lt (by simp)
    simp only [zero_add, Multiset.esymm_one, Multiset.sum_zero, zero_mul, h0, add_zero]
  | @cons a s ih =>
    rw [Multiset.cons_add, Multiset.esymm_cons, Multiset.esymm_cons, Multiset.esymm_cons,
      Multiset.esymm_zero, ih, Multiset.esymm_one, Multiset.esymm_one, Multiset.esymm_one,
      Multiset.sum_add]
    ring

private theorem multiset_esymm_add_card (s t : Multiset ℕ) :
    (s + t).esymm (s.card + t.card) = s.esymm s.card * t.esymm t.card := by
  induction s using Multiset.induction_on with
  | empty => simp
  | @cons a s ih =>
    rw [Multiset.cons_add, Multiset.card_cons, Nat.succ_add, Multiset.esymm_cons,
      Multiset.esymm_cons, Multiset.esymm_of_card_lt (by simp),
      Multiset.esymm_of_card_lt (Nat.lt_succ_self _), ih]
    ring

private theorem multiset_univ_map_init_snoc {m : ℕ} (z : Fin (m + 1) → ℕ) :
    (Finset.univ : Finset (Fin (m + 1))).val.map z =
      z (Fin.last m) ::ₘ (Finset.univ : Finset (Fin m)).val.map (Fin.init z) := by
  have huniv : (Finset.univ : Finset (Fin (m + 1))) =
      insert (Fin.last m) ((Finset.univ : Finset (Fin m)).map (Fin.castSuccEmb)) := by
    ext j
    simp only [mem_univ, mem_insert, mem_map, true_iff]
    exact Fin.lastCases (Or.inl rfl) (fun i ↦ Or.inr ⟨i, trivial, rfl⟩) j
  have hnotmem : Fin.last m ∉ (Finset.univ : Finset (Fin m)).map Fin.castSuccEmb := by
    simp
  rw [huniv, Finset.insert_val_of_notMem hnotmem, Multiset.map_cons, Finset.map_val,
    Multiset.map_map]
  rfl

/-- Concatenation $(\overline{X}_{k_1}, \overline{Y}_{k_2})$ of two tuples. -/
def appendTuple {k₁ k₂ : ℕ} (x : Fin k₁ → ℕ) (y : Fin k₂ → ℕ) : Fin (k₁ + k₂) → ℕ :=
  fun j ↦ if h : j.1 < k₁ then x ⟨j.1, h⟩ else y ⟨j.1 - k₁, by omega⟩

private theorem multiset_univ_map_append {k₁ k₂ : ℕ} (x : Fin k₁ → ℕ) (y : Fin k₂ → ℕ) :
    (Finset.univ : Finset (Fin (k₁ + k₂))).val.map (appendTuple x y) =
      (Finset.univ : Finset (Fin k₁)).val.map x + (Finset.univ : Finset (Fin k₂)).val.map y := by
  induction k₂ with
  | zero =>
    have h : appendTuple x y = x := by
      ext j
      simp [appendTuple]
    simp [h]
  | succ k₂ ih =>
    have hlast : appendTuple (k₁ := k₁) (k₂ := k₂ + 1) x y (Fin.last (k₁ + k₂)) =
        y (Fin.last k₂) := by
      simp [appendTuple, Fin.last]
    have hinit : Fin.init (appendTuple (k₁ := k₁) (k₂ := k₂ + 1) x y) =
        appendTuple x (Fin.init y) := by
      ext j
      simp only [Fin.init, appendTuple, Fin.val_castSucc]
      split_ifs <;> rfl
    rw [multiset_univ_map_init_snoc (m := k₁ + k₂) (appendTuple (k₁ := k₁) (k₂ := k₂ + 1) x y),
      hlast, hinit, ih (Fin.init y), multiset_univ_map_init_snoc (m := k₂) y, Multiset.add_cons]

/-- Identity: $\sigma_1(\overline{X}_{k_1}, \overline{Y}_{k_2}) =
\sigma_1(\overline{X}_{k_1}) + \sigma_1(\overline{Y}_{k_2})$. -/
theorem esymmTuple_append_one {k₁ k₂ : ℕ} (x : Fin k₁ → ℕ) (y : Fin k₂ → ℕ) :
    esymmTuple (appendTuple x y) 1 = esymmTuple x 1 + esymmTuple y 1 := by
  simp only [esymmTuple_def, multiset_univ_map_append, Multiset.esymm_one, Multiset.sum_add]

/-- Identity: $\sigma_2(\overline{X}_{k_1}, \overline{Y}_{k_2}) =
\sigma_1(\overline{X}_{k_1}) \sigma_1(\overline{Y}_{k_2}) + \sigma_2(\overline{X}_{k_1}) +
\sigma_2(\overline{Y}_{k_2})$. -/
theorem esymmTuple_append_two {k₁ k₂ : ℕ} (x : Fin k₁ → ℕ) (y : Fin k₂ → ℕ) :
    esymmTuple (appendTuple x y) 2 =
      esymmTuple x 1 * esymmTuple y 1 + esymmTuple x 2 + esymmTuple y 2 := by
  simp only [esymmTuple_def, multiset_univ_map_append, multiset_esymm_add_two]

/-- Product splitting: $\sigma_{k_1 + k_2}(\overline{X}_{k_1}, \overline{Y}_{k_2}) =
\sigma_{k_1}(\overline{X}_{k_1}) \sigma_{k_2}(\overline{Y}_{k_2})$. -/
theorem esymmTuple_append_add {k₁ k₂ : ℕ} (x : Fin k₁ → ℕ) (y : Fin k₂ → ℕ) :
    esymmTuple (appendTuple x y) (k₁ + k₂) = esymmTuple x k₁ * esymmTuple y k₂ := by
  have h := multiset_esymm_add_card
    ((Finset.univ : Finset (Fin k₁)).val.map x)
    ((Finset.univ : Finset (Fin k₂)).val.map y)
  simpa only [esymmTuple_def, multiset_univ_map_append, Multiset.card_map, Finset.card_val,
    Finset.card_univ, Fintype.card_fin] using h

/-! ### Tuple prefixes, suffixes, and specialized constructors -/

/-- The initial `(n - 2)`-subtuple $\overline{X}_{n-2} = (x_1, \dots, x_{n-2})$. -/
def initTuple {n : ℕ} (x : Fin n → ℕ) : Fin (n - 2) → ℕ :=
  fun j ↦ x ⟨j.1, by omega⟩

@[simp]
theorem initTuple_apply {n : ℕ} (x : Fin n → ℕ) (j : Fin (n - 2)) :
    initTuple x j = x ⟨j.1, by omega⟩ :=
  rfl

/-- The constant tuple $\overline{1}_k = (1, \dots, 1)$ of length `k`. -/
def onesTuple (k : ℕ) : Fin k → ℕ :=
  fun _ ↦ 1

@[simp]
theorem onesTuple_apply (k : ℕ) (j : Fin k) : onesTuple k j = 1 :=
  rfl

theorem esymmTuple_onesTuple_one (k : ℕ) : esymmTuple (onesTuple k) 1 = k := by
  simp [esymmTuple_one]

@[simp]
theorem esymmTuple_onesTuple_two (k : ℕ) : esymmTuple (onesTuple k) 2 = k.choose 2 := by
  simp [esymmTuple_eq_sum_powersetCard]

theorem esymmTuple_onesTuple_self (k : ℕ) : esymmTuple (onesTuple k) k = 1 := by
  simp [esymmTuple_self]

/-- The `n`-tuple $(\overline{1}_{n-i}, y_1, \dots, y_i)$ obtained by padding `y : Fin i → ℕ` on
the left with `n - i` ones (valid for `i ≤ n`). -/
def onesPrefix (n i : ℕ) (y : Fin i → ℕ) : Fin n → ℕ :=
  fun j ↦ if h : j.1 < n - i then 1 else y ⟨j.1 - (n - i), by omega⟩

theorem onesPrefix_apply_of_lt {n i : ℕ} (y : Fin i → ℕ) {j : Fin n} (hj : j.1 < n - i) :
    onesPrefix n i y j = 1 := by
  simp [onesPrefix, hj]

theorem onesPrefix_apply_of_le {n i : ℕ} (y : Fin i → ℕ) {j : Fin n} (hj : n - i ≤ j.1) :
    onesPrefix n i y j = y ⟨j.1 - (n - i), by omega⟩ := by
  simp [onesPrefix, Nat.not_lt.mpr hj]

private theorem multiset_univ_map_comp_equiv {m n : ℕ} (e : Fin m ≃ Fin n) (x : Fin n → ℕ) :
    (Finset.univ : Finset (Fin m)).val.map (x ∘ e) =
      (Finset.univ : Finset (Fin n)).val.map x := by
  have huniv : (Finset.univ : Finset (Fin n)) = Finset.univ.map e.toEmbedding := by
    ext j
    simp only [mem_univ, mem_map, Equiv.coe_toEmbedding, true_iff]
    exact ⟨e.symm j, trivial, e.apply_symm_apply j⟩
  rw [huniv, Finset.map_val, Multiset.map_map]
  rfl

theorem esymmTuple_onesPrefix_eq_append {n i : ℕ} (hi : i ≤ n) (y : Fin i → ℕ) (k : ℕ) :
    esymmTuple (onesPrefix n i y) k = esymmTuple (appendTuple (onesTuple (n - i)) y) k := by
  have hlen : (n - i) + i = n := Nat.sub_add_cancel hi
  have hcomp : onesPrefix n i y ∘ finCongr hlen = appendTuple (onesTuple (n - i)) y := by
    ext j
    simp only [Function.comp_apply, finCongr_apply, onesPrefix, appendTuple, onesTuple]
    split_ifs with h1 h2
    · rfl
    · simp at h1; omega
    · simp at h1; omega
    · rfl
  simp only [esymmTuple_def, ← hcomp, multiset_univ_map_comp_equiv]

theorem esymmTuple_onesPrefix_one {n i : ℕ} (hi : i ≤ n) (y : Fin i → ℕ) :
    esymmTuple (onesPrefix n i y) 1 = (n - i) + esymmTuple y 1 := by
  rw [esymmTuple_onesPrefix_eq_append hi, esymmTuple_append_one, esymmTuple_onesTuple_one]

theorem esymmTuple_onesPrefix_two {n i : ℕ} (hi : i ≤ n) (y : Fin i → ℕ) :
    esymmTuple (onesPrefix n i y) 2 =
      (n - i).choose 2 + (n - i) * esymmTuple y 1 + esymmTuple y 2 := by
  rw [esymmTuple_onesPrefix_eq_append hi, esymmTuple_append_two, esymmTuple_onesTuple_one,
    esymmTuple_onesTuple_two]
  ring

theorem esymmTuple_onesPrefix_self {n i : ℕ} (hi : i ≤ n) (y : Fin i → ℕ) :
    esymmTuple (onesPrefix n i y) n = esymmTuple y i := by
  have hlen : (n - i) + i = n := Nat.sub_add_cancel hi
  conv_lhs =>
    rw [esymmTuple_onesPrefix_eq_append hi]
    congr
    · skip
    · rw [← hlen]
  rw [esymmTuple_append_add, esymmTuple_onesTuple_self, one_mul]

/-- The `n`-tuple $(\overline{1}_{n-3}, x, y, z)$. -/
def tuple3 (n x y z : ℕ) : Fin n → ℕ :=
  onesPrefix n 3 ![x, y, z]

theorem tuple3_apply_of_lt {n x y z : ℕ} {j : Fin n} (hj : j.1 < n - 3) :
    tuple3 n x y z j = 1 :=
  onesPrefix_apply_of_lt _ hj

theorem tuple3_apply_third_last {n x y z : ℕ} (hn : 3 ≤ n) :
    tuple3 n x y z ⟨n - 3, by omega⟩ = x := by
  rw [tuple3, onesPrefix_apply_of_le _ (le_refl _)]
  simp

theorem tuple3_apply_second_last {n x y z : ℕ} (hn : 3 ≤ n) :
    tuple3 n x y z ⟨n - 2, by omega⟩ = y := by
  rw [tuple3, onesPrefix_apply_of_le _ (by dsimp; omega)]
  have hidx : (⟨(n - 2) - (n - 3), by omega⟩ : Fin 3) = 1 := by
    ext; dsimp; omega
  rw [hidx]
  rfl

theorem tuple3_apply_last {n x y z : ℕ} (hn : 3 ≤ n) :
    tuple3 n x y z ⟨n - 1, by omega⟩ = z := by
  rw [tuple3, onesPrefix_apply_of_le _ (by dsimp; omega)]
  have hidx : (⟨(n - 1) - (n - 3), by omega⟩ : Fin 3) = 2 := by
    ext; dsimp; omega
  rw [hidx]
  rfl

theorem initTuple_tuple3 {n x y z : ℕ} (hn : 3 ≤ n) :
    initTuple (tuple3 n x y z) = onesPrefix (n - 2) 1 ![x] := by
  ext j
  simp only [initTuple_apply, tuple3, onesPrefix]
  split_ifs with h1 h2
  · rfl
  · omega
  · omega
  · have hidx : (⟨j.1 - (n - 3), by omega⟩ : Fin 3) = 0 := by
      ext; dsimp; omega
    have hidx' : (⟨j.1 - (n - 2 - 1), by omega⟩ : Fin 1) = 0 := by
      ext; dsimp; omega
    rw [hidx, hidx']
    rfl

theorem esymmTuple_tuple3_one {n x y z : ℕ} (hn : 3 ≤ n) :
    esymmTuple (tuple3 n x y z) 1 = (n - 3) + (x + y + z) := by
  rw [tuple3, esymmTuple_onesPrefix_one hn]
  simp [esymmTuple_one, Fin.sum_univ_three]

theorem esymmTuple_tuple3_two {n x y z : ℕ} (hn : 3 ≤ n) :
    esymmTuple (tuple3 n x y z) 2 =
      (n - 3).choose 2 + (n - 3) * (x + y + z) + (x * y + x * z + y * z) := by
  rw [tuple3, esymmTuple_onesPrefix_two hn]
  have h1 : esymmTuple (![x, y, z] : Fin 3 → ℕ) 1 = x + y + z := by
    simp [esymmTuple_one, Fin.sum_univ_three]
  have h2 : esymmTuple (![x, y, z] : Fin 3 → ℕ) 2 = x * y + x * z + y * z := by
    have hsq := sq_sum_eq_sum_sq_add_two_mul_esymmTuple_two (![x, y, z] : Fin 3 → ℕ)
    simp only [Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.vecHead, Matrix.vecTail, Function.comp_apply,
      Fin.succ_zero_eq_one] at hsq
    nlinarith
  rw [h1, h2]

theorem esymmTuple_tuple3_self {n x y z : ℕ} (hn : 3 ≤ n) :
    esymmTuple (tuple3 n x y z) n = x * y * z := by
  rw [tuple3, esymmTuple_onesPrefix_self hn]
  simp [esymmTuple_self, Fin.prod_univ_three, mul_assoc]

/-- The two-valued `n`-tuple $(\overline{1}_{n-k}, \overline{x}_k)$. -/
def twoValuedTuple (n k x : ℕ) : Fin n → ℕ :=
  onesPrefix n k (fun _ ↦ x)

theorem esymmTuple_twoValuedTuple_one {n k x : ℕ} (hk : k ≤ n) :
    esymmTuple (twoValuedTuple n k x) 1 = (n - k) + k * x := by
  rw [twoValuedTuple, esymmTuple_onesPrefix_one hk]
  simp [esymmTuple_one]

theorem esymmTuple_twoValuedTuple_two {n k x : ℕ} (hk : k ≤ n) :
    esymmTuple (twoValuedTuple n k x) 2 =
      (n - k).choose 2 + (n - k) * k * x + k.choose 2 * x ^ 2 := by
  rw [twoValuedTuple, esymmTuple_onesPrefix_two hk]
  have h1 : esymmTuple (fun _ : Fin k ↦ x) 1 = k * x := by simp [esymmTuple_one]
  have h2 : esymmTuple (fun _ : Fin k ↦ x) 2 = k.choose 2 * x ^ 2 := by
    rw [esymmTuple_eq_sum_powersetCard]
    have hsum : ∑ t ∈ (Finset.univ : Finset (Fin k)).powersetCard 2, ∏ _ ∈ t, x =
        ∑ _ ∈ (Finset.univ : Finset (Fin k)).powersetCard 2, x ^ 2 :=
      Finset.sum_congr rfl fun t ht ↦ by rw [Finset.prod_const, (Finset.mem_powersetCard.mp ht).2]
    rw [hsum, Finset.sum_const, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin,
      smul_eq_mul, mul_comm]
  rw [h1, h2]
  ring

theorem esymmTuple_twoValuedTuple_self {n k x : ℕ} (hk : k ≤ n) :
    esymmTuple (twoValuedTuple n k x) n = x ^ k := by
  rw [twoValuedTuple, esymmTuple_onesPrefix_self hk]
  simp [esymmTuple_self]

/-! ### Solution sets $S(n)$ and $S_i(n)$ -/

/-- The set $S(n)$ of positive non-decreasing integer tuples $\overline{X}_n = (x_1, \dots, x_n)$
solving $\sigma_2(\overline{X}_n) = \sigma_n(\overline{X}_n)$. -/
def solutionSet (n : ℕ) : Set (Fin n → ℕ) :=
  {x | (∀ j, 0 < x j) ∧ Monotone x ∧ esymmTuple x 2 = esymmTuple x n}

theorem mem_solutionSet_iff {n : ℕ} {x : Fin n → ℕ} :
    x ∈ solutionSet n ↔ (∀ j, 0 < x j) ∧ Monotone x ∧ esymmTuple x 2 = esymmTuple x n :=
  Iff.rfl

/-- The subset $S_i(n) \subseteq S(n)$ of solutions having exactly $i$ entries greater than $1$,
namely $x_1 = \dots = x_{n-i} = 1$ and $2 \leq x_{n-i+1} \leq \dots \leq x_n$. -/
def solutionSetWith (n i : ℕ) : Set (Fin n → ℕ) :=
  {x ∈ solutionSet n |
    (∀ j : Fin n, j.1 < n - i → x j = 1) ∧ (∀ j : Fin n, n - i ≤ j.1 → 2 ≤ x j)}

theorem mem_solutionSetWith_iff {n i : ℕ} {x : Fin n → ℕ} :
    x ∈ solutionSetWith n i ↔
      x ∈ solutionSet n ∧
      (∀ j : Fin n, j.1 < n - i → x j = 1) ∧
      (∀ j : Fin n, n - i ≤ j.1 → 2 ≤ x j) :=
  Iff.rfl

/-- Disjoint decomposition $S(n) = \bigcup_{i=0}^n S_i(n)$ from Section 1. -/
theorem solutionSet_eq_iUnion (n : ℕ) :
    solutionSet n = ⋃ i ∈ Finset.range (n + 1), solutionSetWith n i := by
  ext x
  simp only [Set.mem_iUnion, exists_prop, Finset.mem_range, mem_solutionSetWith_iff]
  constructor
  · intro hx
    let s : Finset (Fin n) := Finset.univ.filter (fun j ↦ 2 ≤ x j)
    have hscard : s.card ≤ n := by
      simpa using s.card_le_univ
    refine ⟨s.card, Nat.lt_succ_of_le hscard, hx, ?_, ?_⟩
    · intro j hj
      by_contra hne
      have hge2 : 2 ≤ x j := by have := hx.1 j; omega
      have hsub : Finset.Ici j ⊆ s := by
        intro k hk
        rw [Finset.mem_Ici] at hk
        simp only [s, Finset.mem_filter, Finset.mem_univ, true_and]
        exact hge2.trans (hx.2.1 hk)
      have hcard : n - j.1 ≤ s.card := by
        simpa [Fin.card_Ici] using Finset.card_le_card hsub
      omega
    · intro j hj
      by_contra hlt2
      have h1 : x j = 1 := by have := hx.1 j; omega
      have hsub : s ⊆ Finset.Ioi j := by
        intro k hk
        simp only [s, Finset.mem_filter, Finset.mem_univ, true_and] at hk
        rw [Finset.mem_Ioi]
        by_contra hle
        rw [not_lt] at hle
        have := hx.2.1 hle
        omega
      have hcard : s.card ≤ n - 1 - j.1 := by
        simpa [Fin.card_Ioi] using Finset.card_le_card hsub
      omega
  · rintro ⟨_, _, hx, _, _⟩
    exact hx

theorem pairwiseDisjoint_solutionSetWith (n : ℕ) :
    (Finset.range (n + 1) : Set ℕ).PairwiseDisjoint (solutionSetWith n) := by
  intro i hi j hj hij
  rw [Finset.coe_range, Set.mem_Iio] at hi hj
  rw [Function.onFun, Set.disjoint_left]
  intro x hxi hxj
  wlog hlt : i < j generalizing i j
  · exact this hj hi hij.symm hxj hxi (lt_of_le_of_ne (not_lt.mp hlt) hij.symm)
  let idx : Fin n := ⟨n - j, by omega⟩
  have h1 : x idx = 1 := hxi.2.1 idx (by simp [idx]; omega)
  have h2 : 2 ≤ x idx := hxj.2.2 idx (by simp [idx])
  omega

/-- Auxiliary quantity $f(n, \overline{X}_{n-2}) = \sigma_1(\overline{X}_{n-2})^2 +
\sigma_2(\overline{X}_{n-2})(\sigma_{n-2}(\overline{X}_{n-2}) - 1)$ from Theorem 2.5. -/
def rhsFactor (n : ℕ) (z : Fin (n - 2) → ℕ) : ℕ :=
  (esymmTuple z 1) ^ 2 + (esymmTuple z 2) * (esymmTuple z (n - 2) - 1)

theorem rhsFactor_def (n : ℕ) (z : Fin (n - 2) → ℕ) :
    rhsFactor n z = (esymmTuple z 1) ^ 2 + (esymmTuple z 2) * (esymmTuple z (n - 2) - 1) :=
  rfl

/-- Specialized auxiliary quantity $f(n, x) = \frac{1}{2}(n-2)((x+1)n + 2x^2 - 3x - 3)$ from
Section 3. -/
def rhsFactorThree (n x : ℕ) : ℕ :=
  ((n - 2) * ((x + 1) * n + 2 * x ^ 2 - 3 * x - 3)) / 2

theorem rhsFactorThree_def (n x : ℕ) :
    rhsFactorThree n x = ((n - 2) * ((x + 1) * n + 2 * x ^ 2 - 3 * x - 3)) / 2 :=
  rfl

/-! ### Ratio sets $D$, $D_3$, and distinct-entry count $M(n)$ -/

/-- The set $D = \{ x_n / x_{n-1} : \overline{X}_n \in S(n), n \geq 3 \} \subset \mathbb{R}$. -/
def ratioSet : Set ℝ :=
  {r | ∃ (n : ℕ) (_ : 3 ≤ n) (x : Fin n → ℕ) (_ : x ∈ solutionSet n),
    r = (x ⟨n - 1, by omega⟩ : ℝ) / (x ⟨n - 2, by omega⟩ : ℝ)}

/-- The set $D_3 = \{ x_n / x_{n-1} : \overline{X}_n \in S_3(n), n \geq 3 \} \subset \mathbb{R}$. -/
def ratioSetThree : Set ℝ :=
  {r | ∃ (n : ℕ) (_ : 3 ≤ n) (x : Fin n → ℕ) (_ : x ∈ solutionSetWith n 3),
    r = (x ⟨n - 1, by omega⟩ : ℝ) / (x ⟨n - 2, by omega⟩ : ℝ)}

theorem ratioSetThree_subset_ratioSet : ratioSetThree ⊆ ratioSet := by
  rintro r ⟨n, hn, x, hx, rfl⟩
  exact ⟨n, hn, x, hx.1, rfl⟩

/-- The number of distinct entries $|X_n| = |\{x_1, \dots, x_n\}|$ of a tuple `x : Fin n → ℕ`. -/
def distinctCount {n : ℕ} (x : Fin n → ℕ) : ℕ :=
  (Finset.univ.image x).card

/-- The minimal number of distinct entries $M(n) = \min \{ |X_n| : \overline{X}_n \in S(n) \}$. -/
noncomputable def minDistinctCount (n : ℕ) : ℕ :=
  sInf (distinctCount '' solutionSet n)

end Papers.arxiv_2203_03942
