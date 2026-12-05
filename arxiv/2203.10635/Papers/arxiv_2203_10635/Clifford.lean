module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Fernando Chamizo, Jorge Jiménez-Urroz,
   "Extendable orthogonal sets of integral vectors", arXiv:2203.10635,
   https://arxiv.org/abs/2203.10635, DOI: https://doi.org/10.1007/s40687-022-00357-9. Original
   paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Data.ZMod.Basic
public import TauCeti.LinearAlgebra.CliffordAlgebra.RealForm.Basic
public import TauCeti.LinearAlgebra.CliffordAlgebra.Even.Quaternion
public import Papers.arxiv_2203_10635.Defs

import TauCeti.LinearAlgebra.CliffordAlgebra.OrthogonalBasis
import TauCeti.LinearAlgebra.CliffordAlgebra.Even.Center

/-!
# Even Clifford Subalgebras and Orthogonal Vector Constructions (`arXiv:2203.10635`, Section 6)

Formalization of the Clifford-algebraic framework of Section 6
(`main.tex`, lines 840–1037) of Fernando Chamizo and
Jorge Jiménez Urroz, *Extendable orthogonal sets of integral vectors*:
1. The codimension-1 subspace $V = \{\vec{v} \in \mathbb{F}_2^n \mid \sum_{j=1}^n v_j = 0\}$
   (`evenWeightSubmodule n`), the half-weight invariant $s(\vec{v})$ (`evenWeightHalf`), the
   quadratic identity  (`evenWeightHalf_eq_sum_sum`), the Clifford sign bilinear
   factor $S(\vec{a}, \vec{b})$ (`cliffordSign`), and the canonical big-endian enumeration
   `finTwoPowEquivEvenWeight : Fin (2 ^ (n - 1)) ≃ evenWeightSubmodule n`.
2. Genuine even Clifford algebra $\mathcal{E}_n := \mathrm{CliffordAlgebra.even}\
   (\mathrm{TauCeti.realCliffordForm}\ 0\ n)$: basis `evenCliffordBasis n` indexed by
   `evenWeightSubmodule n`, dimension formula $\dim_{\mathbb{R}} \mathcal{E}_n = 2^{n-1}$, the
   coordinate linear equivalence $\phi : \mathcal{E}_n \simeq_{\mathbb{R}} \mathbb{R}^{2^{n-1}}$
   (`evenCliffordCoordEquiv`), and the algebra multiplication law
   (`evenCliffordGen_mul`).
3. Proposition  (`cliforth`, and left-multiplication counterpart
   `cliforth_left`): if $V_0 \subset V$ satisfies $s(\vec{u}) + s(\vec{v}) + \vec{u} \cdot \vec{v}$
   odd for all distinct $\vec{u}, \vec{v} \in V_0$, then multiplying an integral element
   $\mathbf{e} \in \mathcal{E}_n$ of norm $\sqrt{N}$ ($N > 0$) by $\mathbf{e}_{\vec{v}}$ produces an
   orthogonal integral set in $\mathcal{O}_{2^{n-1}}(N, n_0)$.
4. Explicit algebra isomorphism $\mathcal{E}_3 \simeq_{\mathbb{R}} \mathbb{H}[\mathbb{R}]$
   (`evenCliffordThreeEquivQuaternion`) sending $\mathbf{e}_{(1,1,0)} \mapsto \mathbf{i}$,
   $\mathbf{e}_{(1,0,1)} \mapsto \mathbf{j}$, $\mathbf{e}_{(0,1,1)} \mapsto \mathbf{k}$.
5. Explicit $n = 5$ set $V_0$ of size $5$, verification of the $5 \times 16$ matrix
   $A = (A_1 \mid A_2)$ (`cliffordFiveMatrix`), and $\mathcal{C}_{16}(1, 5) = \mathbb{Z}^+$
   (`extendableNormSet_sixteen_one_five`).

## Main declarations

All declarations live in `namespace Papers.arxiv_2203_10635`:
- `evenWeightSubmodule`, `evenWeightHalf`,
  `evenWeightHalf_eq_sum_sum`
- `cliffordSign`, `finTwoPowEquivEvenWeight`
- `evenCliffordGen`, `evenCliffordGen_mul`,
  `evenCliffordBasis`, `finrank_evenClifford`,
  `evenCliffordCoordEquiv`
- `cliforth`, `cliforth_left`,
  `extendableNormSet_one_card_of_cliforth`
- `evenCliffordThreeEquivQuaternion`
- `cliffordFiveVec`, `cliffordFiveSet`,
  `cliffordFiveMatrix`, `extendableNormSet_sixteen_one_five`

## Source correspondence

Specification file: `main.tex` (Section 6, lines 840–1037):
- Subspace $V$ and half-weight $s(\vec{v})$ (lines 843–849):
  `evenWeightSubmodule`, `evenWeightHalf`.
-  (lines 851–866): `evenCliffordGen`,
  `evenCliffordGen_mul`, `evenCliffordBasis`,
  `finrank_evenClifford`.
- Coordinate bijection $\phi$ (lines 868–872): `evenCliffordCoordEquiv`.
-  (lines 874–880, 922–1008): `cliforth`,
  `cliforth_left`.
- Isomorphism $\mathcal{E}_3 \cong \mathcal{H}$ (lines 883–892):
  `evenCliffordThreeEquivQuaternion`.
-  (lines 895–918): `evenWeightHalf_eq_sum_sum`.
- $n = 5$ construction, $A = (A_1 \mid A_2)$, and $\mathcal{C}_{16}(1, 5) = \mathbb{Z}^+$
  (lines 1010–1036): `cliffordFiveSet`, `cliffordFiveMatrix`,
  `extendableNormSet_sixteen_one_five`.

## Formalization Notes

- For $A = (A_1 \mid A_2)$ at $n = 5$ (`main.tex` lines 1014–1035), using the increasing ordered
  basis $\mathbf{e}_{\vec{a}}$ satisfying  (`e_a * e_b = S(a, b) e_{a+b}`),
  `cliffordFiveMatrix` realizes left multiplication $\phi(\mathbf{e}_{\vec{v}} \mathbf{e})$
  (equivalently right multiplication in the reversed-sign basis $\mathbf{e}'_{\vec{a}} =
  (-1)^{s(\vec{a})} \mathbf{e}_{\vec{a}}$). Both left and right multiplication satisfy Proposition
  .

## Note on standing positivity convention

Throughout `main.tex`, $\mathcal{O}_d(N, n)$ and $\mathcal{C}_d(n_1, n_2)$ are defined for
positive integers $N \in \mathbb{Z}^+$. Proposition `cliforth` explicitly assumes
`0 < N` so that the elements $\mathbf{e}\mathbf{e}_{\vec{v}}$ are nonzero and pairwise distinct
when $n_0 \ge 2$.
-/

@[expose] public section

open scoped Matrix symmDiff

namespace Papers.arxiv_2203_10635

open CliffordAlgebra TauCeti

/-! ### Even-weight binary vectors, half-weight, and Clifford sign factor -/

section EvenWeightVectors

private lemma zmod_two_eq_zero_or_one (x : ZMod 2) : x = 0 ∨ x = 1 := by
  fin_cases x
  · exact Or.inl rfl
  · exact Or.inr rfl

private lemma zmod_two_neg_eq_self (x : ZMod 2) : -x = x := by
  fin_cases x <;> rfl

private lemma zmod_two_add_self (x : ZMod 2) : x + x = 0 := by
  fin_cases x <;> rfl

private lemma zmod_two_val_one : (1 : ZMod 2).val = 1 := rfl

private lemma zmod_two_fun_sub_eq_add {n : ℕ} (x y : Fin n → ZMod 2) : x - y = x + y := by
  ext i
  rw [Pi.sub_apply, Pi.add_apply, sub_eq_add_neg, zmod_two_neg_eq_self]

/-- The codimension-1 subspace $V \subset \mathbb{F}_2^n$ of vectors whose coordinates sum
to $0$. -/
def evenWeightSubmodule (n : ℕ) : Submodule (ZMod 2) (Fin n → ZMod 2) where
  carrier := {v | ∑ i : Fin n, v i = 0}
  add_mem' {u v} hu hv := by
    simp only [Set.mem_ofPred_eq, Pi.add_apply, Finset.sum_add_distrib] at hu hv ⊢
    rw [hu, hv, zero_add]
  zero_mem' := by simp
  smul_mem' c {v} hv := by
    simp only [Set.mem_ofPred_eq, Pi.smul_apply, smul_eq_mul, ← Finset.mul_sum] at hv ⊢
    rw [hv, mul_zero]

@[simp, grind =]
theorem mem_evenWeightSubmodule_iff {n : ℕ} {v : Fin n → ZMod 2} :
    v ∈ evenWeightSubmodule n ↔ ∑ i : Fin n, v i = 0 :=
  Iff.rfl

/-- Membership in `evenWeightSubmodule n` is decidable. -/
scoped instance instDecidableMemEvenWeightSubmodule (n : ℕ) :
    DecidablePred (· ∈ evenWeightSubmodule n) :=
  fun v ↦ decidable_of_iff (∑ i : Fin n, v i = 0) mem_evenWeightSubmodule_iff.symm

private lemma evenWeightSubmodule_sub_eq_add {n : ℕ} (x y : evenWeightSubmodule n) :
    x - y = x + y :=
  Subtype.ext (zmod_two_fun_sub_eq_add x.1 y.1)

private lemma evenWeightSubmodule_add_self {n : ℕ} (x : evenWeightSubmodule n) :
    x + x = 0 :=
  Subtype.ext (funext fun k ↦ zmod_two_add_self (x.1 k))

/-- Support finset of a binary vector `v : Fin n → ZMod 2`. -/
def binSupport {n : ℕ} (v : Fin n → ZMod 2) : Finset (Fin n) :=
  Finset.univ.filter fun i ↦ v i = 1

theorem binSupport_def {n : ℕ} (v : Fin n → ZMod 2) :
    binSupport v = Finset.univ.filter fun i ↦ v i = 1 := rfl

@[simp]
theorem mem_binSupport_iff {n : ℕ} {v : Fin n → ZMod 2} {i : Fin n} :
    i ∈ binSupport v ↔ v i = 1 := by
  simp [binSupport]

@[simp]
theorem binSupport_zero (n : ℕ) : binSupport (0 : Fin n → ZMod 2) = ∅ := by
  ext i
  simp

@[simp]
theorem binSupport_add {n : ℕ} (u v : Fin n → ZMod 2) :
    binSupport (u + v) = binSupport u ∆ binSupport v := by
  ext i
  simp only [mem_binSupport_iff, Pi.add_apply, Finset.mem_symmDiff]
  rcases zmod_two_eq_zero_or_one (u i) with hu | hu <;>
    rcases zmod_two_eq_zero_or_one (v i) with hv | hv <;> simp [hu, hv]

theorem binSupport_injective (n : ℕ) :
    Function.Injective (binSupport (n := n)) := by
  intro u v huv
  funext i
  have hi : i ∈ binSupport u ↔ i ∈ binSupport v := by rw [huv]
  rw [mem_binSupport_iff, mem_binSupport_iff] at hi
  rcases zmod_two_eq_zero_or_one (u i) with hu | hu <;>
    rcases zmod_two_eq_zero_or_one (v i) with hv | hv <;> simp_all

/-- Indicator vector `Fin n → ZMod 2` of a finset `s : Finset (Fin n)`. -/
def finsetToBin {n : ℕ} (s : Finset (Fin n)) : Fin n → ZMod 2 :=
  fun i ↦ if i ∈ s then 1 else 0

@[simp]
theorem binSupport_finsetToBin {n : ℕ} (s : Finset (Fin n)) :
    binSupport (finsetToBin s) = s := by
  ext i
  simp [finsetToBin]

@[simp]
theorem finsetToBin_binSupport {n : ℕ} (v : Fin n → ZMod 2) :
    finsetToBin (binSupport v) = v :=
  binSupport_injective n (by simp)

theorem sum_eq_card_binSupport_zmod {n : ℕ} (v : Fin n → ZMod 2) :
    (∑ i : Fin n, v i) = ((binSupport v).card : ZMod 2) := by
  have h : (∑ i : Fin n, v i) = ∑ i : Fin n, if i ∈ binSupport v then (1 : ZMod 2) else 0 := by
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rcases zmod_two_eq_zero_or_one (v i) with hv | hv <;> simp [hv]
  rw [h, ← Finset.sum_filter]
  simp [binSupport]

theorem mem_evenWeightSubmodule_iff_even_card {n : ℕ} {v : Fin n → ZMod 2} :
    v ∈ evenWeightSubmodule n ↔ Even (binSupport v).card := by
  rw [mem_evenWeightSubmodule_iff, sum_eq_card_binSupport_zmod, ZMod.natCast_eq_zero_iff,
    even_iff_two_dvd]

theorem finsetToBin_mem_evenWeightSubmodule_iff {n : ℕ} {s : Finset (Fin n)} :
    finsetToBin s ∈ evenWeightSubmodule n ↔ Even s.card := by
  rw [mem_evenWeightSubmodule_iff_even_card, binSupport_finsetToBin]

/-- Half-weight function $s(\vec{v}) = \frac{1}{2} \#\{j : v_j = 1\} \pmod{2}$ on $V$
(`main.tex` line 847). -/
def evenWeightHalf {n : ℕ} (v : evenWeightSubmodule n) : ZMod 2 :=
  (((binSupport v.1).card / 2 : ℕ) : ZMod 2)

theorem evenWeightHalf_def {n : ℕ} (v : evenWeightSubmodule n) :
    evenWeightHalf v = (((binSupport v.1).card / 2 : ℕ) : ZMod 2) := rfl

@[simp]
theorem evenWeightHalf_zero (n : ℕ) : evenWeightHalf (0 : evenWeightSubmodule n) = 0 := by
  simp [evenWeightHalf]

/-- Exponent $\sum_{j=1}^n \sum_{k=1}^j a_j b_k$ (in `ℕ`) appearing in . -/
def cliffordExp {n : ℕ} (a b : Fin n → ZMod 2) : ℕ :=
  ∑ j : Fin n, ∑ k ∈ Finset.Iic j, (a j).val * (b k).val

/-- Sign factor $S(\vec{a}, \vec{b}) = (-1)^{\sum_{j=1}^n \sum_{k=1}^j a_j b_k}$
of  (`main.tex` lines 860–862). -/
def cliffordSign {n : ℕ} (a b : Fin n → ZMod 2) : ℝ :=
  (-1 : ℝ) ^ cliffordExp a b

theorem cliffordSign_def {n : ℕ} (a b : Fin n → ZMod 2) :
    cliffordSign a b = (-1 : ℝ) ^ cliffordExp a b := rfl

private lemma neg_one_pow_eq_of_zmod {a b : ℕ} (h : (a : ZMod 2) = (b : ZMod 2)) :
    (-1 : ℝ) ^ a = (-1 : ℝ) ^ b := by
  have hmod : a % 2 = b % 2 := by
    rw [← ZMod.val_natCast (n := 2) a, ← ZMod.val_natCast (n := 2) b, h]
  rw [← Nat.div_add_mod a 2, ← Nat.div_add_mod b 2, pow_add, pow_add, pow_mul, pow_mul]
  norm_num [hmod]

theorem cliffordExp_cast_zmod {n : ℕ} (a b : Fin n → ZMod 2) :
    (cliffordExp a b : ZMod 2) = ∑ j : Fin n, ∑ k ∈ Finset.Iic j, a j * b k := by
  simp [cliffordExp]

@[simp]
theorem cliffordSign_zero_left {n : ℕ} (b : Fin n → ZMod 2) : cliffordSign 0 b = 1 := by
  simp [cliffordSign, cliffordExp]

@[simp]
theorem cliffordSign_zero_right {n : ℕ} (a : Fin n → ZMod 2) : cliffordSign a 0 = 1 := by
  simp [cliffordSign, cliffordExp]

@[simp]
theorem cliffordSign_mul_self {n : ℕ} (a b : Fin n → ZMod 2) :
    cliffordSign a b * cliffordSign a b = 1 := by
  rw [cliffordSign_def, ← pow_add, ← two_mul, pow_mul]
  norm_num

theorem cliffordSign_add_left {n : ℕ} (a₁ a₂ b : Fin n → ZMod 2) :
    cliffordSign (a₁ + a₂) b = cliffordSign a₁ b * cliffordSign a₂ b := by
  rw [cliffordSign_def, cliffordSign_def, cliffordSign_def, ← pow_add]
  refine neg_one_pow_eq_of_zmod ?_
  push_cast
  simp only [cliffordExp_cast_zmod, Pi.add_apply, add_mul, Finset.sum_add_distrib]

theorem cliffordSign_add_right {n : ℕ} (a b₁ b₂ : Fin n → ZMod 2) :
    cliffordSign a (b₁ + b₂) = cliffordSign a b₁ * cliffordSign a b₂ := by
  rw [cliffordSign_def, cliffordSign_def, cliffordSign_def, ← pow_add]
  refine neg_one_pow_eq_of_zmod ?_
  push_cast
  simp only [cliffordExp_cast_zmod, Pi.add_apply, mul_add, Finset.sum_add_distrib]

private lemma sum_Iic_ite {R : Type*} [AddCommMonoid R] {n : ℕ} (f : Fin n → Fin n → R) :
    (∑ j : Fin n, ∑ k ∈ Finset.Iic j, f j k) =
      ∑ j : Fin n, ∑ k : Fin n, if k ≤ j then f j k else 0 := by
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [← Finset.sum_filter]
  refine Finset.sum_congr ?_ fun _ _ ↦ rfl
  ext k
  simp

private lemma sum_Iic_add_swap_diag {R : Type*} [AddCommMonoid R] {n : ℕ}
    (f : Fin n → Fin n → R) :
    (∑ j : Fin n, ∑ k ∈ Finset.Iic j, f j k) +
        (∑ j : Fin n, ∑ k ∈ Finset.Iic j, f k j) =
      (∑ j : Fin n, ∑ k : Fin n, f j k) + ∑ j : Fin n, f j j := by
  rw [sum_Iic_ite, sum_Iic_ite]
  have hswap : (∑ j : Fin n, ∑ k : Fin n, if k ≤ j then f k j else 0) =
      ∑ j : Fin n, ∑ k : Fin n, if j ≤ k then f j k else 0 :=
    Finset.sum_comm
  rw [hswap, ← Finset.sum_add_distrib]
  have hrow : ∀ j : Fin n,
      ((∑ k : Fin n, if k ≤ j then f j k else 0) +
        ∑ k : Fin n, if j ≤ k then f j k else 0) =
      (∑ k : Fin n, f j k) + f j j := fun j ↦ by
    rw [← Finset.sum_add_distrib]
    have hsplit : ∀ k : Fin n,
        ((if k ≤ j then f j k else 0) + if j ≤ k then f j k else 0) =
          f j k + if k = j then f j j else 0 := fun k ↦ by
      rcases lt_trichotomy k j with h | rfl | h
      · simp [h.le, not_le.mpr h, h.ne]
      · simp
      · simp [not_le.mpr h, h.le, h.ne.symm]
    simp only [hsplit, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  rw [Finset.sum_congr rfl fun j _ ↦ hrow j, Finset.sum_add_distrib]

private lemma sum_sum_Iic_add_swap {n : ℕ} (u v : Fin n → ZMod 2) :
    (∑ j : Fin n, ∑ k ∈ Finset.Iic j, u j * v k) +
        (∑ j : Fin n, ∑ k ∈ Finset.Iic j, u k * v j) =
      (∑ j : Fin n, u j) * (∑ k : Fin n, v k) + dotProduct u v := by
  rw [sum_Iic_add_swap_diag (fun j k ↦ u j * v k), dotProduct]
  congr 1
  simp_rw [← Finset.mul_sum, ← Finset.sum_mul]

/-- Lemma  (`main.tex` lines 895–899): for every $\vec{v} \in V$,
$s(\vec{v}) = \sum_{j=1}^n \sum_{k=1}^j v_j v_k$ in $\mathbb{F}_2$. -/
theorem evenWeightHalf_eq_sum_sum {n : ℕ} (v : evenWeightSubmodule n) :
    evenWeightHalf v = ∑ j : Fin n, ∑ k ∈ Finset.Iic j, v.1 j * v.1 k := by
  let c : Fin n → ℕ := fun i ↦ (v.1 i).val
  have hcsum : ∑ i : Fin n, c i = (binSupport v.1).card := by
    have h1 : ∀ i, c i = if i ∈ binSupport v.1 then 1 else 0 := fun i ↦ by
      rcases zmod_two_eq_zero_or_one (v.1 i) with h | h <;> simp [c, h, zmod_two_val_one]
    simp_rw [h1, ← Finset.sum_filter]
    simp [binSupport]
  rcases mem_evenWeightSubmodule_iff_even_card.mp v.2 with ⟨t, ht⟩
  have hdiag : ∑ j : Fin n, c j * c j = 2 * t := by
    have hc2 : ∀ j : Fin n, c j * c j = c j := fun j ↦ by
      rcases zmod_two_eq_zero_or_one (v.1 j) with h | h <;> simp [c, h, zmod_two_val_one]
    simp_rw [hc2, hcsum]; omega
  let S : ℕ := ∑ j : Fin n, ∑ k ∈ Finset.Iic j, c j * c k
  have hswap : (∑ j : Fin n, ∑ k ∈ Finset.Iic j, c k * c j) = S :=
    Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun k _ ↦ mul_comm _ _
  have hS2 := sum_Iic_add_swap_diag (fun j k ↦ c j * c k)
  rw [hswap] at hS2
  have hprod : (∑ j : Fin n, ∑ k : Fin n, c j * c k) = (∑ j : Fin n, c j) * ∑ k : Fin n, c k := by
    simp_rw [← Finset.mul_sum, ← Finset.sum_mul]
  have hnat : S = 2 * t ^ 2 + t := by
    have h4 : (∑ j : Fin n, c j) * (∑ k : Fin n, c k) = (2 * t) * (2 * t) := by
      rw [hcsum, ht]; ring
    rw [hprod, h4, hdiag] at hS2
    have h2S : S + S = 2 * (2 * t ^ 2 + t) := by
      calc
        S + S = (∑ j : Fin n, ∑ k ∈ Finset.Iic j, c j * c k) + S := rfl
        _ = 2 * t * (2 * t) + 2 * t := hS2
        _ = 2 * (2 * t ^ 2 + t) := by ring
    omega
  have hcast : (S : ZMod 2) = ∑ j : Fin n, ∑ k ∈ Finset.Iic j, v.1 j * v.1 k := by
    simp [S, c]
  have ht_half : (binSupport v.1).card / 2 = t := by omega
  rw [evenWeightHalf_def, ht_half, ← hcast, hnat]
  push_cast
  have h2z : (2 : ZMod 2) = 0 := rfl
  simp [h2z]

/-- Self-sign formula on $V$: $S(\vec{v}, \vec{v}) = (-1)^{s(\vec{v})}$. -/
theorem cliffordSign_self {n : ℕ} (v : evenWeightSubmodule n) :
    cliffordSign v.1 v.1 = (-1 : ℝ) ^ (evenWeightHalf v).val := by
  rw [cliffordSign_def]
  refine neg_one_pow_eq_of_zmod ?_
  rw [cliffordExp_cast_zmod, ← evenWeightHalf_eq_sum_sum v, ZMod.natCast_zmod_val]

private lemma cliffordSign_anticomm_of_pair {n : ℕ} {u v : evenWeightSubmodule n}
    (huv : evenWeightHalf u + evenWeightHalf v + dotProduct u.1 v.1 = 1) :
    cliffordSign u.1 u.1 * cliffordSign v.1 v.1 =
      -(cliffordSign u.1 v.1 * cliffordSign v.1 u.1) := by
  have hswap := sum_sum_Iic_add_swap u.1 v.1
  rw [mem_evenWeightSubmodule_iff.mp u.2, mem_evenWeightSubmodule_iff.mp v.2,
    zero_mul, zero_add] at hswap
  have heq : (∑ j : Fin n, ∑ k ∈ Finset.Iic j, u.1 k * v.1 j) =
      ∑ j : Fin n, ∑ k ∈ Finset.Iic j, v.1 j * u.1 k :=
    Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun k _ ↦ mul_comm _ _
  have hrel : ((cliffordExp u.1 u.1 + cliffordExp v.1 v.1 : ℕ) : ZMod 2) =
      ((cliffordExp u.1 v.1 + cliffordExp v.1 u.1 + 1 : ℕ) : ZMod 2) := by
    push_cast
    simp only [cliffordExp_cast_zmod]
    rw [← evenWeightHalf_eq_sum_sum u, ← evenWeightHalf_eq_sum_sum v, ← heq, hswap]
    have h2 : (2 : ZMod 2) = 0 := rfl
    calc
      evenWeightHalf u + evenWeightHalf v =
          evenWeightHalf u + evenWeightHalf v +
            ((evenWeightHalf u + evenWeightHalf v + dotProduct u.1 v.1) + 1) := by
        rw [huv, add_assoc]
        have h11 : (1 + 1 : ZMod 2) = 0 := rfl
        rw [h11, add_zero]
      _ = 2 * (evenWeightHalf u + evenWeightHalf v) + dotProduct u.1 v.1 + 1 := by ring
      _ = dotProduct u.1 v.1 + 1 := by rw [h2, zero_mul, zero_add]
  rw [cliffordSign_def, cliffordSign_def, cliffordSign_def, cliffordSign_def, ← pow_add, ← pow_add]
  rw [neg_one_pow_eq_of_zmod hrel, pow_succ, mul_neg_one]

/-- Sign cancellation identity from the proof of Proposition
(`main.tex` lines 950–1007) for right multiplication. -/
theorem cliffordSign_pair_cancel {n : ℕ} {u v c : evenWeightSubmodule n}
    (huv : evenWeightHalf u + evenWeightHalf v + dotProduct u.1 v.1 = 1) :
    cliffordSign (c.1 - v.1) v.1 * cliffordSign (c.1 - u.1) u.1 =
      -(cliffordSign (c.1 - u.1) v.1 * cliffordSign (c.1 - v.1) u.1) := by
  rw [zmod_two_fun_sub_eq_add, zmod_two_fun_sub_eq_add]
  simp only [cliffordSign_add_left]
  calc
    cliffordSign c.1 v.1 * cliffordSign v.1 v.1 *
        (cliffordSign c.1 u.1 * cliffordSign u.1 u.1) =
        (cliffordSign c.1 v.1 * cliffordSign c.1 u.1) *
          (cliffordSign u.1 u.1 * cliffordSign v.1 v.1) := by ring
    _ = (cliffordSign c.1 v.1 * cliffordSign c.1 u.1) *
          -(cliffordSign u.1 v.1 * cliffordSign v.1 u.1) := by
      rw [cliffordSign_anticomm_of_pair huv]
    _ = -(cliffordSign c.1 v.1 * cliffordSign u.1 v.1 *
          (cliffordSign c.1 u.1 * cliffordSign v.1 u.1)) := by ring

/-- Mirror sign cancellation identity for left multiplication on $V$. -/
theorem cliffordSign_pair_cancel_left {n : ℕ} {u v c : evenWeightSubmodule n}
    (huv : evenWeightHalf u + evenWeightHalf v + dotProduct u.1 v.1 = 1) :
    cliffordSign v.1 (c.1 - v.1) * cliffordSign u.1 (c.1 - u.1) =
      -(cliffordSign v.1 (c.1 - u.1) * cliffordSign u.1 (c.1 - v.1)) := by
  rw [zmod_two_fun_sub_eq_add, zmod_two_fun_sub_eq_add]
  simp only [cliffordSign_add_right]
  calc
    cliffordSign v.1 c.1 * cliffordSign v.1 v.1 *
        (cliffordSign u.1 c.1 * cliffordSign u.1 u.1) =
        (cliffordSign v.1 c.1 * cliffordSign u.1 c.1) *
          (cliffordSign u.1 u.1 * cliffordSign v.1 v.1) := by ring
    _ = (cliffordSign v.1 c.1 * cliffordSign u.1 c.1) *
          -(cliffordSign u.1 v.1 * cliffordSign v.1 u.1) := by
      rw [cliffordSign_anticomm_of_pair huv]
    _ = -(cliffordSign v.1 c.1 * cliffordSign v.1 u.1 *
          (cliffordSign u.1 c.1 * cliffordSign u.1 v.1)) := by ring

end EvenWeightVectors

/-! ### Big-endian canonical enumeration of `evenWeightSubmodule n` -/

section CanonicalEnumeration

/-- Sum of little-endian binary weights `∑ (f r).val * 2 ^ r` is strictly below `2 ^ m`. -/
theorem bits_sum_lt_two_pow :
    ∀ (m : ℕ) (f : Fin m → ZMod 2), (∑ r : Fin m, (f r).val * 2 ^ r.val) < 2 ^ m
  | 0, _ => by simp
  | m + 1, f => by
    rw [Fin.sum_univ_succ, Fin.val_zero, pow_zero, mul_one, pow_succ']
    have hsucc : ∑ x : Fin m, (f x.succ).val * 2 ^ (x.succ : ℕ) =
        2 * ∑ x : Fin m, (f x.succ).val * 2 ^ (x : ℕ) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun x _ ↦ ?_
      rw [Fin.val_succ, pow_succ']
      ring
    have hlt := bits_sum_lt_two_pow m (fun r ↦ f r.succ)
    have h0 : (f 0).val < 2 := ZMod.val_lt (f 0)
    rw [hsucc]
    omega

private lemma testBit_bits_sum :
    ∀ (m : ℕ) (f : Fin m → ZMod 2) (r : Fin m),
      Nat.testBit (∑ i : Fin m, (f i).val * 2 ^ i.val) r.val = decide (f r = 1)
  | 0, _, r => r.elim0
  | m + 1, f, r => by
    rw [Fin.sum_univ_succ, Fin.val_zero, pow_zero, mul_one]
    have hsucc : ∑ x : Fin m, (f x.succ).val * 2 ^ (x.succ : ℕ) =
        2 * ∑ x : Fin m, (f x.succ).val * 2 ^ (x : ℕ) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun x _ ↦ ?_
      rw [Fin.val_succ, pow_succ']
      ring
    rw [hsucc]
    let S := ∑ x : Fin m, (f x.succ).val * 2 ^ (x : ℕ)
    refine Fin.cases ?_ (fun j ↦ ?_) r
    · rcases zmod_two_eq_zero_or_one (f 0) with h0 | h0 <;>
        simp [h0, Nat.testBit_zero, zmod_two_val_one]
    · have ih := testBit_bits_sum m (fun x ↦ f x.succ) j
      have hdiv : ((f 0).val + 2 * S) / 2 = S := by
        have h0 : (f 0).val < 2 := ZMod.val_lt (f 0)
        omega
      rw [Fin.val_succ, Nat.testBit_succ, hdiv]
      exact ih

private lemma sum_testBit_two_pow :
    ∀ (m k : ℕ), k < 2 ^ m →
      (∑ i : Fin m, (if Nat.testBit k i.val then 1 else 0) * 2 ^ i.val) = k
  | 0, k, hk => by rw [pow_zero] at hk; simp; omega
  | m + 1, k, hk => by
    rw [Fin.sum_univ_succ, Fin.val_zero, pow_zero, mul_one]
    have hdivlt : k / 2 < 2 ^ m := by rw [pow_succ'] at hk; omega
    have hsucc : ∑ x : Fin m,
          (if Nat.testBit k (x.succ : ℕ) then 1 else 0) * 2 ^ (x.succ : ℕ) =
        2 * ∑ x : Fin m, (if Nat.testBit (k / 2) x.val then 1 else 0) * 2 ^ x.val := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun x _ ↦ ?_
      rw [Fin.val_succ, Nat.testBit_succ, pow_succ']
      ring
    rw [hsucc, sum_testBit_two_pow m (k / 2) hdivlt]
    simp only [Nat.testBit_zero]
    have hmod : (if decide (k % 2 = 1) = true then 1 else 0) = k % 2 := by
      cases Nat.mod_two_eq_zero_or_one k with
      | inl h => simp [h]
      | inr h => simp [h]
    omega

/-- Little-endian binary-vector equivalence `Fin (2 ^ m) ≃ (Fin m → ZMod 2)`. -/
def finBitsLEEquiv (m : ℕ) : Fin (2 ^ m) ≃ (Fin m → ZMod 2) where
  toFun k r := if Nat.testBit k.val r.val then 1 else 0
  invFun f := ⟨∑ r : Fin m, (f r).val * 2 ^ r.val, bits_sum_lt_two_pow m f⟩
  left_inv k := Fin.ext <| by
    dsimp
    have hv : ∀ r : Fin m,
        ((if Nat.testBit k.val r.val then (1 : ZMod 2) else 0).val) =
          if Nat.testBit k.val r.val then 1 else 0 := fun r ↦ by
      split_ifs <;> rfl
    simp_rw [hv]
    exact sum_testBit_two_pow m k.val k.isLt
  right_inv f := funext fun r ↦ by
    dsimp
    rw [testBit_bits_sum m f r]
    rcases zmod_two_eq_zero_or_one (f r) with h | h <;> simp [h]

/-- Equivalence between `Fin m → ZMod 2` and `evenWeightSubmodule (m + 1)` appending the parity
coordinate. -/
def evenWeightPrefixEquiv (m : ℕ) : (Fin m → ZMod 2) ≃ evenWeightSubmodule (m + 1) where
  toFun f :=
    ⟨Fin.snoc f (∑ i : Fin m, f i), by
      rw [mem_evenWeightSubmodule_iff, Fin.sum_univ_castSucc]
      simp only [Fin.snoc_castSucc, Fin.snoc_last]
      exact zmod_two_add_self _⟩
  invFun v i := v.1 i.castSucc
  left_inv f := funext fun i ↦ by dsimp; rw [Fin.snoc_castSucc]
  right_inv v := Subtype.ext <| funext fun j ↦ Fin.lastCases
    (by
      dsimp
      rw [Fin.snoc_last]
      have hv0 := mem_evenWeightSubmodule_iff.mp v.2
      rw [Fin.sum_univ_castSucc] at hv0
      rcases zmod_two_eq_zero_or_one (∑ i : Fin m, v.1 i.castSucc) with h1 | h1 <;>
        rcases zmod_two_eq_zero_or_one (v.1 (Fin.last m)) with h2 | h2 <;> simp_all)
    (fun i ↦ by dsimp; exact Fin.snoc_castSucc _ _ i) j

/-- Transport-free coordinate reversal on `Fin m → ZMod 2` (transparent to `decide`). -/
def finRevFunEquiv (m : ℕ) : (Fin m → ZMod 2) ≃ (Fin m → ZMod 2) where
  toFun f i := f i.rev
  invFun f i := f i.rev
  left_inv f := funext fun i ↦ by simp
  right_inv f := funext fun i ↦ by simp

/-- Canonical big-endian enumeration `Fin (2 ^ (n - 1)) ≃ evenWeightSubmodule n`. For `n = m + 1`,
`k : Fin (2 ^ m)` maps to `(b₀, …, b_{m-1}, ∑ i, b_i)` where `b_i` is bit `m - 1 - i` of `k`.
For `n = 5`, this gives the exact column ordering `(x₀, …, x₁₅)` of `A = (A₁ | A₂)` in `main.tex`
lines 1014–1035. -/
def finTwoPowEquivEvenWeight (n : ℕ) : Fin (2 ^ (n - 1)) ≃ evenWeightSubmodule n :=
  match n with
  | 0 =>
    { toFun := fun _ ↦ 0
      invFun := fun _ ↦ 0
      left_inv := fun k ↦ Fin.ext (by simp at k; omega)
      right_inv := fun v ↦ Subtype.ext (funext fun i ↦ i.elim0) }
  | m + 1 =>
    (finBitsLEEquiv m).trans ((finRevFunEquiv m).trans (evenWeightPrefixEquiv m))

@[simp]
theorem finTwoPowEquivEvenWeight_zero (n : ℕ) :
    finTwoPowEquivEvenWeight n 0 = 0 := by
  cases n with
  | zero => rfl
  | succ m =>
    apply Subtype.ext
    ext i
    dsimp [finTwoPowEquivEvenWeight, finBitsLEEquiv, finRevFunEquiv, evenWeightPrefixEquiv]
    refine Fin.lastCases (by simp [Nat.zero_testBit]) (fun j ↦ ?_) i
    simp [Nat.zero_testBit]

theorem card_evenWeightSubmodule (n : ℕ) :
    Fintype.card (evenWeightSubmodule n) = 2 ^ (n - 1) := by
  rw [← Fintype.card_congr (finTwoPowEquivEvenWeight n), Fintype.card_fin]

end CanonicalEnumeration

/-! ### The genuine even Clifford subalgebra $\mathcal{E}_n$ and  -/

section EvenCliffordAlgebra

/-- Standard coordinate basis `Fin n → Fin (0 + n) → ℝ` matching `TauCeti.realCliffordForm 0 n`. -/
noncomputable def realCliffordStdBasis (n : ℕ) : Module.Basis (Fin n) ℝ (Fin (0 + n) → ℝ) :=
  (Pi.basisFun ℝ (Fin (0 + n))).reindex (finCongr (Nat.zero_add n))

theorem isOrthoᵢ_realCliffordStdBasis (n : ℕ) :
    (QuadraticMap.associated (realCliffordForm 0 n)).IsOrthoᵢ (realCliffordStdBasis n) := by
  intro i j hij
  simp only [realCliffordStdBasis, Module.Basis.coe_reindex]
  exact isOrthoᵢ_associated_realCliffordForm 0 n ((finCongr (Nat.zero_add n)).symm.injective.ne hij)

theorem realCliffordForm_stdBasis (n : ℕ) (i : Fin n) :
    realCliffordForm 0 n (realCliffordStdBasis n i) = -1 := by
  rw [realCliffordStdBasis, Module.Basis.reindex_apply, Pi.basisFun_apply,
    realCliffordForm_apply_single, realCliffordWeight_of_le (Nat.zero_le _), one_pow, mul_one]

theorem basis_mem_even_of_even_card {n : ℕ} {s : Finset (Fin n)} (hs : Even s.card) :
    basis (realCliffordForm 0 n) (realCliffordStdBasis n) s ∈ even (realCliffordForm 0 n) := by
  rw [basis_eq_prod_map_sort (isOrthoᵢ_realCliffordStdBasis n)]
  refine prod_map_ι_mem_even_of_even_length ?_
  simpa only [List.length_map, Finset.length_sort] using hs

/-- The basis element $\mathbf{e}_{\vec{v}} \in \mathcal{E}_n$ associated to $\vec{v} \in V$,
realized inside the genuine subalgebra `CliffordAlgebra.even (TauCeti.realCliffordForm 0 n)`. -/
noncomputable def evenCliffordGen (n : ℕ) (v : evenWeightSubmodule n) :
    even (realCliffordForm 0 n) :=
  ⟨basis (realCliffordForm 0 n) (realCliffordStdBasis n) (binSupport v.1),
    basis_mem_even_of_even_card (mem_evenWeightSubmodule_iff_even_card.mp v.2)⟩

theorem coe_evenCliffordGen {n : ℕ} (v : evenWeightSubmodule n) :
    (evenCliffordGen n v : CliffordAlgebra (realCliffordForm 0 n)) =
      basis (realCliffordForm 0 n) (realCliffordStdBasis n) (binSupport v.1) := rfl

@[simp]
theorem evenCliffordGen_zero (n : ℕ) : evenCliffordGen n 0 = 1 := by
  apply Subtype.ext
  rw [coe_evenCliffordGen, ZeroMemClass.coe_zero, binSupport_zero, basis_empty]
  rfl

/-- Equation  (`main.tex` lines 856–862): inside
$\mathcal{E}_n = \mathrm{CliffordAlgebra.even}\ (\mathrm{TauCeti.realCliffordForm}\ 0\ n)$,
the basis generators multiply according to
$\mathbf{e}_{\vec{a}} \mathbf{e}_{\vec{b}} = S(\vec{a}, \vec{b}) \mathbf{e}_{\vec{a} + \vec{b}}$.
-/
theorem evenCliffordGen_mul {n : ℕ} (a b : evenWeightSubmodule n) :
    evenCliffordGen n a * evenCliffordGen n b =
      cliffordSign a.1 b.1 • evenCliffordGen n (a + b) := by
  apply Subtype.ext
  rw [MulMemClass.coe_mul, SetLike.val_smul, coe_evenCliffordGen, coe_evenCliffordGen,
    coe_evenCliffordGen, Submodule.coe_add, binSupport_add,
    basis_mul_basis (isOrthoᵢ_realCliffordStdBasis n)]
  congr 1
  have hprod : ∏ i ∈ binSupport a.1 ∩ binSupport b.1,
      realCliffordForm 0 n (realCliffordStdBasis n i) =
      (-1 : ℝ) ^ (binSupport a.1 ∩ binSupport b.1).card := by
    rw [Finset.prod_congr rfl fun i _ ↦ realCliffordForm_stdBasis n i, Finset.prod_const]
  rw [hprod, cliffordSign_def, ← pow_add]
  refine neg_one_pow_eq_of_zmod ?_
  have hinter : (binSupport a.1 ∩ binSupport b.1).card =
      ∑ i ∈ binSupport a.1, if i ∈ binSupport b.1 then 1 else 0 := by
    rw [← Finset.filter_mem_eq_inter, Finset.card_filter]
  have hrow : ∀ i ∈ binSupport a.1,
      ((binSupport b.1).filter (· < i)).card + (if i ∈ binSupport b.1 then 1 else 0) =
        ((binSupport b.1).filter (· ≤ i)).card := fun i _ ↦ by
    have hfilt : (binSupport b.1).filter (· ≤ i) =
        if i ∈ binSupport b.1 then insert i ((binSupport b.1).filter (· < i))
        else (binSupport b.1).filter (· < i) := by
      ext k
      simp only [Finset.mem_filter, le_iff_eq_or_lt]
      split_ifs with h <;> grind
    rw [hfilt]
    split_ifs with h
    · have hnot : i ∉ (binSupport b.1).filter (· < i) :=
        fun hk ↦ lt_irrefl i (Finset.mem_filter.mp hk).2
      exact (Finset.card_insert_of_notMem hnot).symm
    · rfl
  have hsum : (∑ i ∈ binSupport a.1, ((binSupport b.1).filter (· < i)).card) +
        (binSupport a.1 ∩ binSupport b.1).card =
      ∑ i ∈ binSupport a.1, ((binSupport b.1).filter (· ≤ i)).card := by
    rw [hinter, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i hi ↦ hrow i hi
  have hexp : ∑ i ∈ binSupport a.1, ((binSupport b.1).filter (· ≤ i)).card =
      cliffordExp a.1 b.1 := by
    have hflt : (∑ i ∈ binSupport a.1, ((binSupport b.1).filter (· ≤ i)).card) =
        ∑ j : Fin n, if j ∈ binSupport a.1 then ((binSupport b.1).filter (· ≤ j)).card
          else 0 := by
      rw [← Finset.sum_filter]
      congr 1
      ext j
      simp
    rw [cliffordExp, hflt]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    by_cases hj : j ∈ binSupport a.1
    · have ha1 : a.1 j = 1 := mem_binSupport_iff.mp hj
      simp only [hj, ↓reduceIte, ha1, zmod_two_val_one, one_mul]
      have hcard : ((binSupport b.1).filter (· ≤ j)).card =
          ∑ k ∈ Finset.Iic j, if k ∈ binSupport b.1 then 1 else 0 := by
        rw [← Finset.card_filter]
        congr 1
        ext k
        simp [and_comm]
      rw [hcard]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rcases zmod_two_eq_zero_or_one (b.1 k) with hk | hk <;>
        simp [hk, zmod_two_val_one]
    · have ha0 : a.1 j = 0 := by
        rcases zmod_two_eq_zero_or_one (a.1 j) with h | h
        · exact h
        · exact False.elim (hj (mem_binSupport_iff.mpr h))
      simp [hj, ha0]
  rw [hsum, hexp]

theorem linearIndependent_evenCliffordGen (n : ℕ) :
    LinearIndependent ℝ (evenCliffordGen n) := by
  have hB := (basis (realCliffordForm 0 n) (realCliffordStdBasis n)).linearIndependent
  have hinj : Function.Injective (fun v : evenWeightSubmodule n ↦ binSupport v.1) :=
    fun u v h ↦ Subtype.ext (binSupport_injective n h)
  exact LinearIndependent.of_comp (even (realCliffordForm 0 n)).val.toLinearMap
    (hB.comp (fun v : evenWeightSubmodule n ↦ binSupport v.1) hinj)

theorem span_evenCliffordGen (n : ℕ) :
    ⊤ ≤ Submodule.span ℝ (Set.range (evenCliffordGen n)) := by
  intro x _
  let B := basis (realCliffordForm 0 n) (realCliffordStdBasis n)
  have hinv := involute_eq_of_mem_even x.2
  have hodd : ∀ s : Finset (Fin n), Odd s.card → B.repr x.1 s = 0 := by
    intro s hs
    have h1 := basis_repr_involute (isOrthoᵢ_realCliffordStdBasis n) x.1 s
    rw [hinv, hs.neg_one_pow] at h1
    linarith
  have hsum : x = ∑ v : evenWeightSubmodule n,
      B.repr x.1 (binSupport v.1) • evenCliffordGen n v := by
    apply Subtype.ext
    push_cast
    conv_lhs => rw [← B.linearCombination_repr x.1, Finsupp.linearCombination_apply, Finsupp.sum]
    have hsub : (B.repr x.1).support ⊆
        Finset.univ.image (fun v : evenWeightSubmodule n ↦ binSupport v.1) := by
      intro s hs
      have hne : B.repr x.1 s ≠ 0 := Finsupp.mem_support_iff.mp hs
      have heven : Even s.card := Nat.not_odd_iff_even.mp fun ho ↦ hne (hodd s ho)
      exact Finset.mem_image.mpr
        ⟨⟨finsetToBin s, finsetToBin_mem_evenWeightSubmodule_iff.mpr heven⟩,
          Finset.mem_univ _, by simp⟩
    rw [Finset.sum_subset hsub (fun s _ hs ↦ by simp [Finsupp.notMem_support_iff.mp hs]),
      Finset.sum_image (fun u _ v _ h ↦ Subtype.ext (binSupport_injective n h))]
    rfl
  rw [hsum]
  exact Submodule.sum_mem _ fun v _ ↦ Submodule.smul_mem _ _ (Submodule.subset_span ⟨v, rfl⟩)

/-- Canonical basis $\mathcal{B} = \{\mathbf{e}_{\vec{v}} : \vec{v} \in V\}$ of
$\mathcal{E}_n = \mathrm{CliffordAlgebra.even}\ (\mathrm{TauCeti.realCliffordForm}\ 0\ n)$
over `ℝ`. -/
noncomputable def evenCliffordBasis (n : ℕ) :
    Module.Basis (evenWeightSubmodule n) ℝ (even (realCliffordForm 0 n)) :=
  Module.Basis.mk (linearIndependent_evenCliffordGen n) (span_evenCliffordGen n)

@[simp]
theorem evenCliffordBasis_apply (n : ℕ) (v : evenWeightSubmodule n) :
    evenCliffordBasis n v = evenCliffordGen n v := by
  simp [evenCliffordBasis]

/-- Dimension formula $\dim_{\mathbb{R}} \mathcal{E}_n = 2^{n - 1}$ (`main.tex` line 866). -/
theorem finrank_evenClifford (n : ℕ) :
    Module.finrank ℝ (even (realCliffordForm 0 n)) = 2 ^ (n - 1) := by
  rw [Module.finrank_eq_card_basis (evenCliffordBasis n), card_evenWeightSubmodule]

/-- The natural coordinate bijection $\phi : \mathcal{E}_n \simeq_{\mathbb{R}} \mathbb{R}^{2^{n-1}}$
(`main.tex` lines 868–871) ordered by `finTwoPowEquivEvenWeight n`. -/
noncomputable def evenCliffordCoordEquiv (n : ℕ) :
    even (realCliffordForm 0 n) ≃ₗ[ℝ] (Fin (2 ^ (n - 1)) → ℝ) :=
  (evenCliffordBasis n).repr.trans
    ((Finsupp.linearEquivFunOnFinite ℝ ℝ (evenWeightSubmodule n)).trans
      (LinearEquiv.funCongrLeft ℝ ℝ (finTwoPowEquivEvenWeight n)))

theorem evenCliffordCoordEquiv_apply (n : ℕ) (e : even (realCliffordForm 0 n))
    (i : Fin (2 ^ (n - 1))) :
    evenCliffordCoordEquiv n e i =
      (evenCliffordBasis n).repr e (finTwoPowEquivEvenWeight n i) := rfl

@[simp]
theorem evenCliffordCoordEquiv_gen (n : ℕ) (v : evenWeightSubmodule n) :
    evenCliffordCoordEquiv n (evenCliffordGen n v) =
      Pi.single (M := fun _ ↦ ℝ) ((finTwoPowEquivEvenWeight n).symm v) 1 := by
  ext i
  rw [evenCliffordCoordEquiv_apply, ← evenCliffordBasis_apply, Module.Basis.repr_self,
    Finsupp.single_apply, Pi.single_apply]
  simp [Equiv.eq_symm_apply, eq_comm]

@[simp]
theorem evenCliffordCoordEquiv_gen_apply (n : ℕ) (v : evenWeightSubmodule n)
    (i : Fin (2 ^ (n - 1))) :
    evenCliffordCoordEquiv n (evenCliffordGen n v) i =
      if i = (finTwoPowEquivEvenWeight n).symm v then 1 else 0 := by
  rw [evenCliffordCoordEquiv_gen, Pi.single_apply]

theorem evenCliffordCoordEquiv_symm_apply (n : ℕ) (x : Fin (2 ^ (n - 1)) → ℝ) :
    (evenCliffordCoordEquiv n).symm x =
      ∑ i : Fin (2 ^ (n - 1)), x i • evenCliffordGen n (finTwoPowEquivEvenWeight n i) := by
  apply (evenCliffordCoordEquiv n).injective
  rw [LinearEquiv.apply_symm_apply, ← LinearEquiv.coe_toLinearMap, map_sum]
  simp_rw [map_smul, LinearEquiv.coe_toLinearMap]
  ext j
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, evenCliffordCoordEquiv_gen_apply,
    mul_ite, mul_one, mul_zero, Equiv.symm_apply_apply]
  rw [Finset.sum_eq_single j (fun i _ hij ↦ by simp [hij.symm]) (by simp)]
  simp

private lemma evenCliffordCoordEquiv_shift_apply {n : ℕ}
    (T : even (realCliffordForm 0 n) →ₗ[ℝ] even (realCliffordForm 0 n))
    (v : evenWeightSubmodule n) (sgn : evenWeightSubmodule n → ℝ)
    (hT : ∀ a, T (evenCliffordGen n a) = sgn a • evenCliffordGen n (a + v))
    (e : even (realCliffordForm 0 n)) (c : evenWeightSubmodule n) :
    evenCliffordCoordEquiv n (T e) ((finTwoPowEquivEvenWeight n).symm c) =
      sgn (c - v) * evenCliffordCoordEquiv n e ((finTwoPowEquivEvenWeight n).symm (c - v)) := by
  have he : e = ∑ i : Fin (2 ^ (n - 1)),
      evenCliffordCoordEquiv n e i • evenCliffordGen n (finTwoPowEquivEvenWeight n i) := by
    conv_lhs => rw [← (evenCliffordCoordEquiv n).symm_apply_apply e,
      evenCliffordCoordEquiv_symm_apply]
  conv_lhs => rw [he, map_sum]
  simp_rw [map_smul, hT, smul_smul, ← LinearEquiv.coe_toLinearMap, map_sum, map_smul,
    LinearEquiv.coe_toLinearMap, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
    evenCliffordCoordEquiv_gen_apply, mul_ite, mul_one, mul_zero]
  have hsingle : ∀ i : Fin (2 ^ (n - 1)),
      (if (finTwoPowEquivEvenWeight n).symm c =
          (finTwoPowEquivEvenWeight n).symm (finTwoPowEquivEvenWeight n i + v)
        then evenCliffordCoordEquiv n e i * sgn (finTwoPowEquivEvenWeight n i) else 0) =
      (if i = (finTwoPowEquivEvenWeight n).symm (c - v)
        then evenCliffordCoordEquiv n e i * sgn (finTwoPowEquivEvenWeight n i) else 0) := fun i ↦ by
    have hiff : (finTwoPowEquivEvenWeight n).symm c =
        (finTwoPowEquivEvenWeight n).symm (finTwoPowEquivEvenWeight n i + v) ↔
          i = (finTwoPowEquivEvenWeight n).symm (c - v) := by
      rw [Equiv.apply_eq_iff_eq, ← sub_eq_iff_eq_add, ← Equiv.symm_apply_eq, eq_comm]
    simp only [hiff]
  simp_rw [hsingle]
  rw [Finset.sum_eq_single ((finTwoPowEquivEvenWeight n).symm (c - v))
    (fun i _ hi ↦ by simp [hi]) (by simp)]
  simp [mul_comm]

theorem evenCliffordCoordEquiv_mul_gen (n : ℕ) (e : even (realCliffordForm 0 n))
    (v c : evenWeightSubmodule n) :
    evenCliffordCoordEquiv n (e * evenCliffordGen n v) ((finTwoPowEquivEvenWeight n).symm c) =
      cliffordSign (c - v).1 v.1 *
        evenCliffordCoordEquiv n e ((finTwoPowEquivEvenWeight n).symm (c - v)) :=
  evenCliffordCoordEquiv_shift_apply (LinearMap.mulRight ℝ (evenCliffordGen n v)) v
    (fun a ↦ cliffordSign a.1 v.1)
    (fun a ↦ by rw [LinearMap.mulRight_apply, evenCliffordGen_mul a v]) e c

theorem evenCliffordCoordEquiv_gen_mul (n : ℕ) (v : evenWeightSubmodule n)
    (e : even (realCliffordForm 0 n)) (c : evenWeightSubmodule n) :
    evenCliffordCoordEquiv n (evenCliffordGen n v * e) ((finTwoPowEquivEvenWeight n).symm c) =
      cliffordSign v.1 (c - v).1 *
        evenCliffordCoordEquiv n e ((finTwoPowEquivEvenWeight n).symm (c - v)) :=
  evenCliffordCoordEquiv_shift_apply (LinearMap.mulLeft ℝ (evenCliffordGen n v)) v
    (fun a ↦ cliffordSign v.1 a.1)
    (fun a ↦ by rw [LinearMap.mulLeft_apply, evenCliffordGen_mul v a, add_comm v a]) e c

end EvenCliffordAlgebra

/-! ### Proposition  (`main.tex` lines 874–880, 922–1008) -/

section CliffordOrthogonality

private lemma dotProduct_evenCliffordCoordEquiv_shift_self {n : ℕ}
    {e : even (realCliffordForm 0 n)} {v : evenWeightSubmodule n}
    {act : even (realCliffordForm 0 n)} (sgn : evenWeightSubmodule n → ℝ)
    (hsgn : ∀ a, sgn a * sgn a = 1)
    (hact : ∀ c, evenCliffordCoordEquiv n act ((finTwoPowEquivEvenWeight n).symm c) =
      sgn (c - v) * evenCliffordCoordEquiv n e ((finTwoPowEquivEvenWeight n).symm (c - v))) :
    evenCliffordCoordEquiv n act ⬝ᵥ evenCliffordCoordEquiv n act =
      evenCliffordCoordEquiv n e ⬝ᵥ evenCliffordCoordEquiv n e := by
  let σ := finTwoPowEquivEvenWeight n
  let τ : Fin (2 ^ (n - 1)) ≃ Fin (2 ^ (n - 1)) :=
    { toFun := fun i ↦ σ.symm (σ i + v)
      invFun := fun i ↦ σ.symm (σ i - v)
      left_inv := fun i ↦ by simp
      right_inv := fun i ↦ by simp }
  rw [dotProduct, dotProduct, ← Equiv.sum_comp τ]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have h1 := hact (σ i + v)
  have hτ : τ i = σ.symm (σ i + v) := rfl
  rw [← hτ, add_sub_cancel_right, σ.symm_apply_apply] at h1
  rw [h1]
  calc
    (sgn (σ i) * evenCliffordCoordEquiv n e i) * (sgn (σ i) * evenCliffordCoordEquiv n e i) =
        (sgn (σ i) * sgn (σ i)) * (evenCliffordCoordEquiv n e i * evenCliffordCoordEquiv n e i) :=
      by ring
    _ = evenCliffordCoordEquiv n e i * evenCliffordCoordEquiv n e i := by rw [hsgn, one_mul]

private lemma dotProduct_evenCliffordCoordEquiv_shift_pair {n : ℕ}
    {e : even (realCliffordForm 0 n)} {u v : evenWeightSubmodule n}
    {act₁ act₂ : even (realCliffordForm 0 n)} (sgn₁ sgn₂ : evenWeightSubmodule n → ℝ)
    (hact₁ : ∀ c, evenCliffordCoordEquiv n act₁ ((finTwoPowEquivEvenWeight n).symm c) =
      sgn₁ (c - v) * evenCliffordCoordEquiv n e ((finTwoPowEquivEvenWeight n).symm (c - v)))
    (hact₂ : ∀ c, evenCliffordCoordEquiv n act₂ ((finTwoPowEquivEvenWeight n).symm c) =
      sgn₂ (c - u) * evenCliffordCoordEquiv n e ((finTwoPowEquivEvenWeight n).symm (c - u)))
    (hcancel : ∀ c, sgn₁ (c - v) * sgn₂ (c - u) = -(sgn₁ (c - u) * sgn₂ (c - v))) :
    evenCliffordCoordEquiv n act₁ ⬝ᵥ evenCliffordCoordEquiv n act₂ = 0 := by
  let σ := finTwoPowEquivEvenWeight n
  let inv : Fin (2 ^ (n - 1)) ≃ Fin (2 ^ (n - 1)) :=
    { toFun := fun i ↦ σ.symm (σ i + v + u)
      invFun := fun i ↦ σ.symm (σ i - u - v)
      left_inv := fun i ↦ by simp
      right_inv := fun i ↦ by simp }
  let g : Fin (2 ^ (n - 1)) → ℝ := fun i ↦
    evenCliffordCoordEquiv n act₁ i * evenCliffordCoordEquiv n act₂ i
  have hneg : ∀ i, g (inv i) = -g i := by
    intro i
    let c := σ i
    have hci : σ.symm c = i := σ.symm_apply_apply i
    have h1 := hact₁ c
    have h2 := hact₂ c
    have h1' := hact₁ (c + v + u)
    have h2' := hact₂ (c + v + u)
    rw [hci] at h1 h2
    have hsub1 : c + v + u - v = c - u := by
      rw [evenWeightSubmodule_sub_eq_add, evenWeightSubmodule_sub_eq_add]
      calc
        c + v + u + v = c + u + (v + v) := by abel
        _ = c + u := by rw [evenWeightSubmodule_add_self, add_zero]
    have hsub2 : c + v + u - u = c - v := by
      rw [evenWeightSubmodule_sub_eq_add, evenWeightSubmodule_sub_eq_add]
      calc
        c + v + u + u = c + v + (u + u) := by abel
        _ = c + v := by rw [evenWeightSubmodule_add_self, add_zero]
    dsimp [g, inv]
    change evenCliffordCoordEquiv n act₁ (σ.symm (c + v + u)) *
        evenCliffordCoordEquiv n act₂ (σ.symm (c + v + u)) =
      -(evenCliffordCoordEquiv n act₁ i * evenCliffordCoordEquiv n act₂ i)
    rw [h1', h2', hsub1, hsub2, h1, h2]
    calc
      sgn₁ (c - u) * evenCliffordCoordEquiv n e (σ.symm (c - u)) *
          (sgn₂ (c - v) * evenCliffordCoordEquiv n e (σ.symm (c - v))) =
        (sgn₁ (c - u) * sgn₂ (c - v)) *
          (evenCliffordCoordEquiv n e (σ.symm (c - v)) *
            evenCliffordCoordEquiv n e (σ.symm (c - u))) := by ring
      _ = -(sgn₁ (c - v) * sgn₂ (c - u)) *
          (evenCliffordCoordEquiv n e (σ.symm (c - v)) *
            evenCliffordCoordEquiv n e (σ.symm (c - u))) := by rw [hcancel c, neg_neg]
      _ = -(sgn₁ (c - v) * evenCliffordCoordEquiv n e (σ.symm (c - v)) *
          (sgn₂ (c - u) * evenCliffordCoordEquiv n e (σ.symm (c - u)))) := by ring
  have hsum : (∑ i : Fin (2 ^ (n - 1)), g i) = ∑ i : Fin (2 ^ (n - 1)), -g i :=
    (Equiv.sum_comp inv g).symm.trans (Finset.sum_congr rfl fun i _ ↦ hneg i)
  rw [Finset.sum_neg_distrib] at hsum
  change ∑ i : Fin (2 ^ (n - 1)), g i = 0
  linarith

private lemma neg_one_pow_eq_one_or_neg_one (k : ℕ) :
    (-1 : ℝ) ^ k = 1 ∨ (-1 : ℝ) ^ k = -1 := by
  cases Nat.even_or_odd k with
  | inl h => exact Or.inl h.neg_one_pow
  | inr h => exact Or.inr h.neg_one_pow

private lemma int_coord_shift {n : ℕ} (e : even (realCliffordForm 0 n))
    (hint : ∀ i : Fin (2 ^ (n - 1)), ∃ z : ℤ, evenCliffordCoordEquiv n e i = (z : ℝ))
    (act : even (realCliffordForm 0 n)) (pre : evenWeightSubmodule n → evenWeightSubmodule n)
    (hact : ∀ c, ∃ exp : ℕ,
      evenCliffordCoordEquiv n act ((finTwoPowEquivEvenWeight n).symm c) =
        (-1 : ℝ) ^ exp * evenCliffordCoordEquiv n e ((finTwoPowEquivEvenWeight n).symm (pre c)))
    (i : Fin (2 ^ (n - 1))) :
    ∃ z : ℤ, evenCliffordCoordEquiv n act i = (z : ℝ) := by
  let σ := finTwoPowEquivEvenWeight n
  rw [← σ.symm_apply_apply i]
  obtain ⟨exp, hexp⟩ := hact (σ i)
  obtain ⟨z, hz⟩ := hint (σ.symm (pre (σ i)))
  rcases neg_one_pow_eq_one_or_neg_one exp with hs | hs
  · exact ⟨z, by rw [hexp, hs, one_mul, hz]⟩
  · exact ⟨-z, by rw [hexp, hs, hz]; push_cast; ring⟩

private lemma cliforth_aux {n n₀ N : ℕ} (hN : 0 < N) {V₀ : Finset (evenWeightSubmodule n)}
    (hcard : V₀.card = n₀)
    {e : even (realCliffordForm 0 n)}
    (hnorm : ‖WithLp.toLp 2 (evenCliffordCoordEquiv n e)‖ = Real.sqrt N)
    (act : evenWeightSubmodule n → even (realCliffordForm 0 n))
    (hact_norm : ∀ v, evenCliffordCoordEquiv n (act v) ⬝ᵥ evenCliffordCoordEquiv n (act v) =
      evenCliffordCoordEquiv n e ⬝ᵥ evenCliffordCoordEquiv n e)
    (hact_orth : ∀ u ∈ V₀, ∀ v ∈ V₀, u ≠ v →
      evenCliffordCoordEquiv n (act v) ⬝ᵥ evenCliffordCoordEquiv n (act u) = 0)
    (hact_int : ∀ v i, ∃ z : ℤ, evenCliffordCoordEquiv n (act v) i = (z : ℝ)) :
    ∃ S ∈ orthogonalIntSet (2 ^ (n - 1)) N n₀,
      ((fun x : Fin (2 ^ (n - 1)) → ℤ ↦ fun i ↦ (x i : ℝ)) '' (S : Set _) =
        (fun v ↦ evenCliffordCoordEquiv n (act v)) '' (V₀ : Set _)) := by
  classical
  have hsq_e : evenCliffordCoordEquiv n e ⬝ᵥ evenCliffordCoordEquiv n e = (N : ℝ) := by
    have hn2 := congrArg (· ^ 2) hnorm
    rw [EuclideanSpace.real_norm_sq_eq, Real.sq_sqrt (Nat.cast_nonneg N)] at hn2
    simpa only [dotProduct, sq] using hn2
  let vec : evenWeightSubmodule n → Fin (2 ^ (n - 1)) → ℤ :=
    fun v i ↦ (hact_int v i).choose
  have hvec : ∀ v i, (vec v i : ℝ) = evenCliffordCoordEquiv n (act v) i :=
    fun v i ↦ (hact_int v i).choose_spec.symm
  have hinj : Set.InjOn vec (V₀ : Set _) := by
    intro u hu v hv huv
    by_contra hne
    have hdot := hact_orth v hv u hu (Ne.symm hne)
    have heq : evenCliffordCoordEquiv n (act u) = evenCliffordCoordEquiv n (act v) :=
      funext fun i ↦ by rw [← hvec u i, ← hvec v i, huv]
    rw [heq, hact_norm v, hsq_e] at hdot
    exact (Nat.cast_ne_zero (R := ℝ)).mpr hN.ne' hdot
  let S : Finset (Fin (2 ^ (n - 1)) → ℤ) := V₀.image vec
  refine ⟨S, ?_, ?_⟩
  · rw [mem_orthogonalIntSet_iff_dotProduct]
    refine ⟨(Finset.card_image_of_injOn hinj).trans hcard, ?_, ?_⟩
    · intro w hw
      rcases Finset.mem_image.mp hw with ⟨v, _, rfl⟩
      rw [← Int.cast_inj (α := ℝ)]
      push_cast
      have hdv : ((vec v ⬝ᵥ vec v : ℤ) : ℝ) =
          evenCliffordCoordEquiv n (act v) ⬝ᵥ evenCliffordCoordEquiv n (act v) := by
        simp [dotProduct, ← hvec]
      rw [hdv, hact_norm v, hsq_e]
    · intro x hx y hy hxy
      rcases Finset.mem_image.mp hx with ⟨u, hu, rfl⟩
      rcases Finset.mem_image.mp hy with ⟨v, hv, rfl⟩
      have huv : u ≠ v := fun h ↦ hxy (congrArg vec h)
      rw [← Int.cast_inj (α := ℝ)]
      push_cast
      have hdv : ((vec u ⬝ᵥ vec v : ℤ) : ℝ) =
          evenCliffordCoordEquiv n (act u) ⬝ᵥ evenCliffordCoordEquiv n (act v) := by
        simp [dotProduct, ← hvec]
      rw [hdv]
      exact hact_orth v hv u hu (Ne.symm huv)
  · ext w
    simp only [Set.mem_image, Finset.mem_coe, S, Finset.mem_image]
    constructor
    · rintro ⟨x, ⟨v, hv, rfl⟩, rfl⟩
      exact ⟨v, hv, funext fun i ↦ (hvec v i).symm⟩
    · rintro ⟨v, hv, rfl⟩
      exact ⟨vec v, ⟨v, hv, rfl⟩, funext fun i ↦ hvec v i⟩

/-- Proposition  (`main.tex` lines 874–880): if $V_0 \subset V$ has
cardinality $n_0$ and $s(\vec{u}) + s(\vec{v}) + \vec{u} \cdot \vec{v}$ is odd for every pair of
distinct vectors $\vec{u}, \vec{v} \in V_0$, then for any $\mathbf{e} \in \mathcal{E}_n$ with
integral coordinates in $\mathcal{B}$ and norm $\sqrt{N}$ ($N > 0$), the set
$\{\phi(\mathbf{e}\mathbf{e}_{\vec{v}}) : \vec{v} \in V_0\}$ represents an orthogonal integral
set in $\mathcal{O}_{2^{n-1}}(N, n_0)$. -/
theorem cliforth {n n₀ N : ℕ} (hN : 0 < N) {V₀ : Finset (evenWeightSubmodule n)}
    (hcard : V₀.card = n₀)
    (hV₀ : (V₀ : Set (evenWeightSubmodule n)).Pairwise
      fun u v ↦ evenWeightHalf u + evenWeightHalf v + dotProduct u.1 v.1 = 1)
    {e : even (realCliffordForm 0 n)}
    (hint : ∀ i : Fin (2 ^ (n - 1)), ∃ z : ℤ, evenCliffordCoordEquiv n e i = (z : ℝ))
    (hnorm : ‖WithLp.toLp 2 (evenCliffordCoordEquiv n e)‖ = Real.sqrt N) :
    ∃ S ∈ orthogonalIntSet (2 ^ (n - 1)) N n₀,
      ((fun x : Fin (2 ^ (n - 1)) → ℤ ↦ fun i ↦ (x i : ℝ)) '' (S : Set _) =
        (fun v ↦ evenCliffordCoordEquiv n (e * evenCliffordGen n v)) '' (V₀ : Set _)) := by
  refine cliforth_aux hN hcard hnorm (fun v ↦ e * evenCliffordGen n v)
    (fun v ↦ dotProduct_evenCliffordCoordEquiv_shift_self (fun a ↦ cliffordSign a.1 v.1)
      (fun a ↦ cliffordSign_mul_self a.1 v.1) (evenCliffordCoordEquiv_mul_gen n e v))
    (fun u hu v hv huv ↦ dotProduct_evenCliffordCoordEquiv_shift_pair
      (fun a ↦ cliffordSign a.1 v.1) (fun a ↦ cliffordSign a.1 u.1)
      (evenCliffordCoordEquiv_mul_gen n e v) (evenCliffordCoordEquiv_mul_gen n e u)
      (fun c ↦ cliffordSign_pair_cancel (hV₀ hu hv huv)))
    (fun v ↦ int_coord_shift e hint (e * evenCliffordGen n v) (· - v)
      fun c ↦ ⟨cliffordExp (c - v).1 v.1, evenCliffordCoordEquiv_mul_gen n e v c⟩)

/-- Left-multiplication form of Proposition : under the same hypotheses on
$V_0$ and $\mathbf{e}$, $\{\phi(\mathbf{e}_{\vec{v}}\mathbf{e}) : \vec{v} \in V_0\}$ also lies in
$\mathcal{O}_{2^{n-1}}(N, n_0)$. -/
theorem cliforth_left {n n₀ N : ℕ} (hN : 0 < N) {V₀ : Finset (evenWeightSubmodule n)}
    (hcard : V₀.card = n₀)
    (hV₀ : (V₀ : Set (evenWeightSubmodule n)).Pairwise
      fun u v ↦ evenWeightHalf u + evenWeightHalf v + dotProduct u.1 v.1 = 1)
    {e : even (realCliffordForm 0 n)}
    (hint : ∀ i : Fin (2 ^ (n - 1)), ∃ z : ℤ, evenCliffordCoordEquiv n e i = (z : ℝ))
    (hnorm : ‖WithLp.toLp 2 (evenCliffordCoordEquiv n e)‖ = Real.sqrt N) :
    ∃ S ∈ orthogonalIntSet (2 ^ (n - 1)) N n₀,
      ((fun x : Fin (2 ^ (n - 1)) → ℤ ↦ fun i ↦ (x i : ℝ)) '' (S : Set _) =
        (fun v ↦ evenCliffordCoordEquiv n (evenCliffordGen n v * e)) '' (V₀ : Set _)) := by
  refine cliforth_aux hN hcard hnorm (fun v ↦ evenCliffordGen n v * e)
    (fun v ↦ dotProduct_evenCliffordCoordEquiv_shift_self (fun a ↦ cliffordSign v.1 a.1)
      (fun a ↦ cliffordSign_mul_self v.1 a.1) (evenCliffordCoordEquiv_gen_mul n v e))
    (fun u hu v hv huv ↦ dotProduct_evenCliffordCoordEquiv_shift_pair
      (fun a ↦ cliffordSign v.1 a.1) (fun a ↦ cliffordSign u.1 a.1)
      (evenCliffordCoordEquiv_gen_mul n v e) (evenCliffordCoordEquiv_gen_mul n u e)
      (fun c ↦ cliffordSign_pair_cancel_left (hV₀ hu hv huv)))
    (fun v ↦ int_coord_shift e hint (evenCliffordGen n v * e) (· - v)
      fun c ↦ ⟨cliffordExp v.1 (c - v).1, evenCliffordCoordEquiv_gen_mul n v e c⟩)

/-- Any $V_0 \subset V$ containing $0$ and satisfying the hypotheses of  proves
$\mathcal{C}_{2^{n-1}}(1, n_0) = \mathbb{Z}^+$. -/
theorem extendableNormSet_one_card_of_cliforth {n n₀ : ℕ} {V₀ : Finset (evenWeightSubmodule n)}
    (h0 : (0 : evenWeightSubmodule n) ∈ V₀) (hcard : V₀.card = n₀)
    (hV₀ : (V₀ : Set (evenWeightSubmodule n)).Pairwise
      fun u v ↦ evenWeightHalf u + evenWeightHalf v + dotProduct u.1 v.1 = 1) :
    extendableNormSet (2 ^ (n - 1)) 1 n₀ = Set.Ici 1 := by
  refine Set.Subset.antisymm (fun N hN ↦ (mem_extendableNormSet_iff.mp hN).1)
    fun N hN ↦ ?_
  have hNpos : 0 < N := hN
  rw [mem_extendableNormSet_iff]
  refine ⟨hNpos, fun S hS ↦ ?_⟩
  obtain ⟨w, rfl⟩ := Finset.card_eq_one.mp (mem_orthogonalIntSet_iff.mp hS).1
  have hw_norm :=
    (mem_orthogonalIntSet_iff.mp hS).2.1 w (Finset.mem_singleton_self w)
  let e : even (realCliffordForm 0 n) :=
    (evenCliffordCoordEquiv n).symm (fun i ↦ (w i : ℝ))
  have he_coord : evenCliffordCoordEquiv n e = fun i ↦ (w i : ℝ) :=
    (evenCliffordCoordEquiv n).apply_symm_apply _
  have hint : ∀ i, ∃ z : ℤ, evenCliffordCoordEquiv n e i = (z : ℝ) :=
    fun i ↦ ⟨w i, by rw [he_coord]⟩
  have hnorm : ‖WithLp.toLp 2 (evenCliffordCoordEquiv n e)‖ = Real.sqrt N := by
    rw [he_coord, ← intVecToEuclidean_def]
    exact hw_norm
  obtain ⟨S', hS', hS'_eq⟩ := cliforth hNpos hcard hV₀ hint hnorm
  refine ⟨S', hS', Finset.singleton_subset_iff.mpr ?_⟩
  have hw_img : (fun i ↦ (w i : ℝ)) ∈
      (fun v ↦ evenCliffordCoordEquiv n (e * evenCliffordGen n v)) '' (V₀ : Set _) :=
    ⟨0, h0, by dsimp; rw [evenCliffordGen_zero, mul_one, he_coord]⟩
  rw [← hS'_eq] at hw_img
  rcases hw_img with ⟨x, hx, hxw⟩
  have hxeq : x = w := funext fun i ↦ Int.cast_injective (congrFun hxw i)
  exact hxeq ▸ Finset.mem_coe.mp hx

end CliffordOrthogonality

/-! ### The dimension-$3$ isomorphism $\mathcal{E}_3 \simeq_{\mathbb{R}} \mathbb{H}[\mathbb{R}]$
(`main.tex` lines 883–892) -/

section CliffordThreeQuaternion

open Quaternion

/-- Index map for the four canonical even-weight vectors in `𝔽₂^3`. -/
def e3Elem : Fin 4 → evenWeightSubmodule 3
  | 0 => 0
  | 1 => ⟨![1, 1, 0], by decide⟩
  | 2 => ⟨![1, 0, 1], by decide⟩
  | 3 => ⟨![0, 1, 1], by decide⟩

/-- The four unit quaternions `(1, i, j, k)` matching `e3Elem`. -/
def q3Elem : Fin 4 → ℍ[ℝ]
  | 0 => 1
  | 1 => ⟨0, 1, 0, 0⟩
  | 2 => ⟨0, 0, 1, 0⟩
  | 3 => ⟨0, 0, 0, 1⟩

/-- Inverse index lookup `evenWeightSubmodule 3 → Fin 4` for `e3Elem`. -/
def e3Idx (v : evenWeightSubmodule 3) : Fin 4 :=
  if v = e3Elem 0 then 0
  else if v = e3Elem 1 then 1
  else if v = e3Elem 2 then 2
  else 3

theorem e3Elem_e3Idx (v : evenWeightSubmodule 3) : e3Elem (e3Idx v) = v := by
  decide +revert

theorem e3Idx_e3Elem (i : Fin 4) : e3Idx (e3Elem i) = i := by
  decide +revert

/-- Target map from even-weight vectors in `𝔽₂^3` to `ℍ[ℝ]`. -/
def evenCliffordThreeTarget (v : evenWeightSubmodule 3) : ℍ[ℝ] :=
  q3Elem (e3Idx v)

private def q3MulIdx (i j : Fin 4) : Fin 4 :=
  if i = 0 then j
  else if j = 0 then i
  else if i = j then 0
  else if (i = 1 ∧ j = 2) ∨ (i = 2 ∧ j = 1) then 3
  else if (i = 1 ∧ j = 3) ∨ (i = 3 ∧ j = 1) then 2
  else 1

private lemma e3Elem_add (i j : Fin 4) : e3Elem i + e3Elem j = e3Elem (q3MulIdx i j) := by
  decide +revert

private lemma cliffordExp_e3_mod2 (i j : Fin 4) :
    cliffordExp (e3Elem i).1 (e3Elem j).1 % 2 =
      if ((i = 1 ∧ (j = 1 ∨ j = 3)) ∨ (i = 2 ∧ (j = 1 ∨ j = 2)) ∨
          (i = 3 ∧ (j = 2 ∨ j = 3))) then 1 else 0 := by
  decide +revert

private lemma evenCliffordThreeTarget_mul (u v : evenWeightSubmodule 3) :
    evenCliffordThreeTarget u * evenCliffordThreeTarget v =
      cliffordSign u.1 v.1 • evenCliffordThreeTarget (u + v) := by
  rw [← e3Elem_e3Idx u, ← e3Elem_e3Idx v]
  generalize e3Idx u = i
  generalize e3Idx v = j
  simp only [evenCliffordThreeTarget, e3Idx_e3Elem]
  rw [e3Elem_add, e3Idx_e3Elem, cliffordSign_def,
    ← Nat.div_add_mod (cliffordExp (e3Elem i).1 (e3Elem j).1) 2, pow_add, pow_mul,
    cliffordExp_e3_mod2,
    show ((-1 : ℝ) ^ 2) ^ (cliffordExp (e3Elem i).1 (e3Elem j).1 / 2) = 1 by norm_num, one_mul]
  fin_cases i <;> fin_cases j <;> ext <;> simp [q3Elem, q3MulIdx]

/-- Real algebra homomorphism $\mathcal{E}_3 \to_{\mathbb{R}} \mathbb{H}[\mathbb{R}]$. -/
noncomputable def evenCliffordThreeToQuat :
    even (realCliffordForm 0 3) →ₐ[ℝ] ℍ[ℝ] :=
  AlgHom.ofLinearMap ((evenCliffordBasis 3).constr ℝ evenCliffordThreeTarget)
    (by
      have h0 : (1 : even (realCliffordForm 0 3)) = evenCliffordBasis 3 (e3Elem 0) := by
        rw [evenCliffordBasis_apply]; exact (evenCliffordGen_zero 3).symm
      rw [h0, Module.Basis.constr_basis, evenCliffordThreeTarget, e3Idx_e3Elem]
      rfl)
    (by
      let f := (evenCliffordBasis 3).constr ℝ evenCliffordThreeTarget
      have hmul : ∀ u v, f (evenCliffordBasis 3 u * evenCliffordBasis 3 v) =
          f (evenCliffordBasis 3 u) * f (evenCliffordBasis 3 v) := fun u v ↦ by
        dsimp [f]
        rw [Module.Basis.constr_basis, Module.Basis.constr_basis, evenCliffordBasis_apply,
          evenCliffordBasis_apply, evenCliffordGen_mul, map_smul, ← evenCliffordBasis_apply,
          Module.Basis.constr_basis, evenCliffordThreeTarget_mul]
      have hl : ∀ (u : evenWeightSubmodule 3) (y : even (realCliffordForm 0 3)),
          f (evenCliffordBasis 3 u * y) = f (evenCliffordBasis 3 u) * f y := by
        intro u y
        have eq1 : f.comp (LinearMap.mulLeft ℝ (evenCliffordBasis 3 u)) =
            (LinearMap.mulLeft ℝ (f (evenCliffordBasis 3 u))).comp f := by
          apply (evenCliffordBasis 3).ext
          intro v
          exact hmul u v
        exact LinearMap.congr_fun eq1 y
      intro x y
      have eq2 : f.comp (LinearMap.mulRight ℝ y) =
          (LinearMap.mulRight ℝ (f y)).comp f := by
        apply (evenCliffordBasis 3).ext
        intro u
        exact hl u y
      exact LinearMap.congr_fun eq2 x)

/-- Inverse linear map $\mathbb{H}[\mathbb{R}] \to_{\mathbb{R}} \mathcal{E}_3$. -/
noncomputable def quatToEvenCliffordThree :
    ℍ[ℝ] →ₗ[ℝ] even (realCliffordForm 0 3) where
  toFun q := q.re • evenCliffordGen 3 (e3Elem 0) + q.imI • evenCliffordGen 3 (e3Elem 1) +
    q.imJ • evenCliffordGen 3 (e3Elem 2) + q.imK • evenCliffordGen 3 (e3Elem 3)
  map_add' p q := by simp [add_smul]; abel
  map_smul' r q := by simp [smul_smul, smul_add]

/-- Algebra isomorphism $\mathcal{E}_3 \simeq_{\mathbb{R}} \mathbb{H}[\mathbb{R}]$
(`main.tex` lines 883–890), sending $\mathbf{e}_{(0,0,0)} \mapsto 1$,
$\mathbf{e}_{(1,1,0)} \mapsto \mathbf{i}$, $\mathbf{e}_{(1,0,1)} \mapsto \mathbf{j}$, and
$\mathbf{e}_{(0,1,1)} \mapsto \mathbf{k}$. -/
noncomputable def evenCliffordThreeEquivQuaternion :
    even (realCliffordForm 0 3) ≃ₐ[ℝ] ℍ[ℝ] :=
  AlgEquiv.ofLinearEquiv
    { toLinearMap := evenCliffordThreeToQuat.toLinearMap
      invFun := quatToEvenCliffordThree
      left_inv := fun x ↦ by
        have heq : quatToEvenCliffordThree.comp evenCliffordThreeToQuat.toLinearMap =
            LinearMap.id := by
          apply (evenCliffordBasis 3).ext
          intro v
          dsimp [evenCliffordThreeToQuat, quatToEvenCliffordThree]
          rw [Module.Basis.constr_basis, evenCliffordBasis_apply, ← e3Elem_e3Idx v]
          generalize e3Idx v = i
          simp only [evenCliffordThreeTarget, e3Idx_e3Elem]
          fin_cases i <;> simp [q3Elem]
        exact LinearMap.congr_fun heq x
      right_inv := fun q ↦ by
        dsimp [evenCliffordThreeToQuat, quatToEvenCliffordThree]
        simp only [map_add, map_smul, ← evenCliffordBasis_apply,
          Module.Basis.constr_basis, evenCliffordThreeTarget, e3Idx_e3Elem]
        ext <;> simp [q3Elem] }
    (map_one evenCliffordThreeToQuat) (map_mul evenCliffordThreeToQuat)

@[simp]
theorem evenCliffordThreeEquivQuaternion_zero :
    evenCliffordThreeEquivQuaternion (evenCliffordGen 3 ⟨![0, 0, 0], by decide⟩) = 1 := by
  have h : (⟨![0, 0, 0], by decide⟩ : evenWeightSubmodule 3) = e3Elem 0 := by decide
  rw [h, ← evenCliffordBasis_apply]
  change evenCliffordThreeToQuat (evenCliffordBasis 3 (e3Elem 0)) = 1
  simp [evenCliffordThreeToQuat, evenCliffordThreeTarget, e3Idx_e3Elem, q3Elem]

@[simp]
theorem evenCliffordThreeEquivQuaternion_I :
    evenCliffordThreeEquivQuaternion (evenCliffordGen 3 ⟨![1, 1, 0], by decide⟩) =
      ⟨0, 1, 0, 0⟩ := by
  have h : (⟨![1, 1, 0], by decide⟩ : evenWeightSubmodule 3) = e3Elem 1 := by decide
  rw [h, ← evenCliffordBasis_apply]
  change evenCliffordThreeToQuat (evenCliffordBasis 3 (e3Elem 1)) = ⟨0, 1, 0, 0⟩
  simp [evenCliffordThreeToQuat, evenCliffordThreeTarget, e3Idx_e3Elem, q3Elem]

@[simp]
theorem evenCliffordThreeEquivQuaternion_J :
    evenCliffordThreeEquivQuaternion (evenCliffordGen 3 ⟨![1, 0, 1], by decide⟩) =
      ⟨0, 0, 1, 0⟩ := by
  have h : (⟨![1, 0, 1], by decide⟩ : evenWeightSubmodule 3) = e3Elem 2 := by decide
  rw [h, ← evenCliffordBasis_apply]
  change evenCliffordThreeToQuat (evenCliffordBasis 3 (e3Elem 2)) = ⟨0, 0, 1, 0⟩
  simp [evenCliffordThreeToQuat, evenCliffordThreeTarget, e3Idx_e3Elem, q3Elem]

@[simp]
theorem evenCliffordThreeEquivQuaternion_K :
    evenCliffordThreeEquivQuaternion (evenCliffordGen 3 ⟨![0, 1, 1], by decide⟩) =
      ⟨0, 0, 0, 1⟩ := by
  have h : (⟨![0, 1, 1], by decide⟩ : evenWeightSubmodule 3) = e3Elem 3 := by decide
  rw [h, ← evenCliffordBasis_apply]
  change evenCliffordThreeToQuat (evenCliffordBasis 3 (e3Elem 3)) = ⟨0, 0, 0, 1⟩
  simp [evenCliffordThreeToQuat, evenCliffordThreeTarget, e3Idx_e3Elem, q3Elem]

end CliffordThreeQuaternion

/-! ### Dimension-$16$ example ($n = 5$) and $\mathcal{C}_{16}(1, 5) = \mathbb{Z}^+$
(`main.tex` lines 1010–1037) -/

section CliffordFiveExample

/-- The five distinguished vectors of $V_0 \subset V \subset \mathbb{F}_2^5$ (`main.tex` line
1012): $\vec{0}$, $(0,0,1,0,1)$, $(0,0,1,1,0)$, $(0,1,1,0,0)$, and $(1,0,1,0,0)$. -/
def cliffordFiveVec (i : Fin 5) : evenWeightSubmodule 5 :=
  match i with
  | 0 => 0
  | 1 => ⟨![0, 0, 1, 0, 1], by decide⟩
  | 2 => ⟨![0, 0, 1, 1, 0], by decide⟩
  | 3 => ⟨![0, 1, 1, 0, 0], by decide⟩
  | 4 => ⟨![1, 0, 1, 0, 0], by decide⟩

/-- The finset $V_0$ of cardinality $5$ for $n = 5$ ($d = 16$). -/
def cliffordFiveSet : Finset (evenWeightSubmodule 5) :=
  Finset.univ.image cliffordFiveVec

theorem cliffordFiveSet_card : cliffordFiveSet.card = 5 := by
  decide

theorem zero_mem_cliffordFiveSet : (0 : evenWeightSubmodule 5) ∈ cliffordFiveSet := by
  decide

theorem cliffordFiveSet_pairwise :
    (cliffordFiveSet : Set (evenWeightSubmodule 5)).Pairwise
      fun u v ↦ evenWeightHalf u + evenWeightHalf v + dotProduct u.1 v.1 = 1 := by
  intro u hu v hv huv
  revert u v hu hv huv
  decide

/-- The explicit $5 \times 16$ matrix $A = (A_1 \mid A_2)$ (`main.tex` lines 1014–1035). -/
def cliffordFiveMatrix {R : Type*} [Neg R] (x : Fin 16 → R) : Matrix (Fin 5) (Fin 16) R :=
  ![ ![x 0, x 1, x 2, x 3, x 4, x 5, x 6, x 7,
       x 8, x 9, x 10, x 11, x 12, x 13, x 14, x 15],
     ![-x 2, -x 3, x 0, x 1, x 6, x 7, -x 4, -x 5,
       x 10, x 11, -x 8, -x 9, -x 14, -x 15, x 12, x 13],
     ![-x 3, x 2, -x 1, x 0, -x 7, x 6, -x 5, x 4,
       -x 11, x 10, -x 9, x 8, -x 15, x 14, -x 13, x 12],
     ![-x 6, -x 7, x 4, x 5, -x 2, -x 3, x 0, x 1,
       -x 14, -x 15, x 12, x 13, -x 10, -x 11, x 8, x 9],
     ![-x 10, -x 11, x 8, x 9, x 14, x 15, -x 12, -x 13,
       -x 2, -x 3, x 0, x 1, x 6, x 7, -x 4, -x 5] ]

private def cliffordFiveLookup (i : Fin 5) (j : Fin 16) : Fin 16 × Bool :=
  match i with
  | 0 => ![(0, false), (1, false), (2, false), (3, false), (4, false), (5, false), (6, false),
      (7, false), (8, false), (9, false), (10, false), (11, false), (12, false), (13, false),
      (14, false), (15, false)] j
  | 1 => ![(2, true), (3, true), (0, false), (1, false), (6, false), (7, false), (4, true),
      (5, true), (10, false), (11, false), (8, true), (9, true), (14, true), (15, true),
      (12, false), (13, false)] j
  | 2 => ![(3, true), (2, false), (1, true), (0, false), (7, true), (6, false), (5, true),
      (4, false), (11, true), (10, false), (9, true), (8, false), (15, true), (14, false),
      (13, true), (12, false)] j
  | 3 => ![(6, true), (7, true), (4, false), (5, false), (2, true), (3, true), (0, false),
      (1, false), (14, true), (15, true), (12, false), (13, false), (10, true), (11, true),
      (8, false), (9, false)] j
  | 4 => ![(10, true), (11, true), (8, false), (9, false), (14, false), (15, false), (12, true),
      (13, true), (2, true), (3, true), (0, false), (1, false), (6, false), (7, false),
      (4, true), (5, true)] j

private lemma cliffordFiveMatrix_eq_lookup {R : Type*} [Neg R] (x : Fin 16 → R)
    (i : Fin 5) (j : Fin 16) :
    cliffordFiveMatrix x i j =
      if (cliffordFiveLookup i j).2 then -x (cliffordFiveLookup i j).1
      else x (cliffordFiveLookup i j).1 := by
  fin_cases i <;> fin_cases j <;> rfl

private lemma cliffordFiveMatrix_cast (x : Fin 16 → ℤ) (i : Fin 5) (j : Fin 16) :
    ((cliffordFiveMatrix (R := ℤ) x i j : ℤ) : ℝ) =
      cliffordFiveMatrix (fun k ↦ (x k : ℝ)) i j := by
  rw [cliffordFiveMatrix_eq_lookup, cliffordFiveMatrix_eq_lookup]
  split_ifs <;> simp

private lemma cliffordFiveLookup_fst_eq (i : Fin 5) (j : Fin 16) :
    (cliffordFiveLookup i j).1 =
      (finTwoPowEquivEvenWeight 5).symm
        (finTwoPowEquivEvenWeight 5 j - cliffordFiveVec i) := by
  decide +revert

private lemma cliffordFiveLookup_snd_eq (i : Fin 5) (j : Fin 16) :
    (cliffordFiveLookup i j).2 =
      decide (cliffordExp (cliffordFiveVec i).1
        (finTwoPowEquivEvenWeight 5 j - cliffordFiveVec i).1 % 2 = 1) := by
  decide +revert

/-- Row `i` of `cliffordFiveMatrix (evenCliffordCoordEquiv 5 e)` computes
`evenCliffordCoordEquiv 5 (evenCliffordGen 5 (cliffordFiveVec i) * e)`. -/
theorem evenCliffordCoordEquiv_cliffordFiveVec_mul (e : even (realCliffordForm 0 5))
    (i : Fin 5) (j : Fin 16) :
    evenCliffordCoordEquiv 5 (evenCliffordGen 5 (cliffordFiveVec i) * e) j =
      cliffordFiveMatrix (evenCliffordCoordEquiv 5 e) i j := by
  have hj : j = (finTwoPowEquivEvenWeight 5).symm (finTwoPowEquivEvenWeight 5 j) :=
    ((finTwoPowEquivEvenWeight 5).symm_apply_apply j).symm
  conv_lhs => rw [hj]
  rw [evenCliffordCoordEquiv_gen_mul, cliffordSign_def, cliffordFiveMatrix_eq_lookup,
    cliffordFiveLookup_fst_eq, cliffordFiveLookup_snd_eq]
  generalize cliffordExp (cliffordFiveVec i).1
    (finTwoPowEquivEvenWeight 5 j - cliffordFiveVec i).1 = k
  rw [← Nat.div_add_mod k 2, pow_add, pow_mul]
  norm_num
  rcases Nat.mod_two_eq_zero_or_one k with hm | hm <;> simp [hm]

/-- Explicit orthogonality of the rows of $A = (A_1 \mid A_2)$ when `x ⬝ᵥ x = N` with $N > 0$. -/
theorem cliffordFiveMatrix_rows_mem_orthogonalIntSet {N : ℕ} (hN : 0 < N)
    {x : Fin 16 → ℤ} (hx : x ⬝ᵥ x = (N : ℤ)) :
    (Finset.univ.image (fun i : Fin 5 ↦ cliffordFiveMatrix x i) : Finset (Fin 16 → ℤ)) ∈
      orthogonalIntSet 16 N 5 := by
  let e : even (realCliffordForm 0 5) :=
    (evenCliffordCoordEquiv 5).symm (fun i ↦ (x i : ℝ))
  have he_coord : evenCliffordCoordEquiv 5 e = fun i ↦ (x i : ℝ) :=
    (evenCliffordCoordEquiv 5).apply_symm_apply _
  have hint : ∀ i : Fin 16, ∃ z : ℤ, evenCliffordCoordEquiv 5 e i = (z : ℝ) :=
    fun i ↦ ⟨x i, by rw [he_coord]⟩
  have hnorm : ‖WithLp.toLp 2 (evenCliffordCoordEquiv 5 e)‖ = Real.sqrt N := by
    rw [he_coord, ← intVecToEuclidean_def]
    exact (norm_intVecToEuclidean_eq_sqrt_iff x N).mpr hx
  obtain ⟨S, hS, hSeq⟩ := cliforth_left hN cliffordFiveSet_card cliffordFiveSet_pairwise hint hnorm
  let castVec : (Fin 16 → ℤ) → (Fin 16 → ℝ) := fun y j ↦ (y j : ℝ)
  have hSeq' : castVec '' (S : Set (Fin 16 → ℤ)) =
      (fun v ↦ evenCliffordCoordEquiv 5 (evenCliffordGen 5 v * e)) '' (cliffordFiveSet : Set _) :=
    hSeq
  have hcast_eq : ∀ i : Fin 5,
      castVec (cliffordFiveMatrix x i) =
        evenCliffordCoordEquiv 5 (evenCliffordGen 5 (cliffordFiveVec i) * e) := by
    intro i
    ext j
    simp only [castVec]
    rw [evenCliffordCoordEquiv_cliffordFiveVec_mul, he_coord, cliffordFiveMatrix_cast]
  have hset_eq :
      (Finset.univ.image (fun i : Fin 5 ↦ fun j : Fin 16 ↦ cliffordFiveMatrix x i j) :
        Finset (Fin 16 → ℤ)) = S := by
    have hinj : Function.Injective castVec :=
      fun a b h ↦ funext fun j ↦ Int.cast_injective (congrFun h j)
    apply Finset.coe_injective
    apply hinj.image_injective
    rw [hSeq']
    ext y
    simp only [Set.mem_image, Finset.mem_coe, Finset.mem_image, Finset.mem_univ, true_and,
      cliffordFiveSet]
    constructor
    · rintro ⟨w, ⟨i, rfl⟩, rfl⟩
      exact ⟨cliffordFiveVec i, ⟨i, rfl⟩, (hcast_eq i).symm⟩
    · rintro ⟨v, ⟨i, rfl⟩, rfl⟩
      exact ⟨fun j ↦ cliffordFiveMatrix x i j, ⟨i, rfl⟩, hcast_eq i⟩
  have hmat_eq :
      (Finset.univ.image (fun i : Fin 5 ↦ cliffordFiveMatrix x i) : Finset (Fin 16 → ℤ)) =
        Finset.univ.image (fun i : Fin 5 ↦ fun j : Fin 16 ↦ cliffordFiveMatrix x i j) := by
    rfl
  rwa [hmat_eq, hset_eq]

/-- Dimension-$16$ Clifford-algebra consequence (`main.tex` line 1036):
$\mathcal{C}_{16}(1, 5) = \mathbb{Z}^+$. -/
theorem extendableNormSet_sixteen_one_five :
    extendableNormSet 16 1 5 = Set.Ici 1 := by
  simpa using extendableNormSet_one_card_of_cliforth
    zero_mem_cliffordFiveSet cliffordFiveSet_card cliffordFiveSet_pairwise

end CliffordFiveExample

end Papers.arxiv_2203_10635

end
