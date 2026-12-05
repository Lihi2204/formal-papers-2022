module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sergey Bravyi, Giuseppe Carleo, David
   Gosset, Yinchen Liu, "A rapidly mixing Markov chain from any gapped quantum many-body
   system", arXiv:2207.07044, https://arxiv.org/abs/2207.07044, DOI:
   https://doi.org/10.22331/q-2023-11-07-1173. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.GroupTheory.Perm.Sign
public import Papers.arxiv_2207_07044.Defs

import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.GroupTheory.Perm.Fin
import Mathlib.LinearAlgebra.Alternating.Basic
import Mathlib.LinearAlgebra.Determinant
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Majorana Operators, Pfaffians, and Fermionic Wick's Theorem (Appendix A Foundation)

Formalizes the Majorana fermion algebra, Pfaffian theory, and fermionic Wick's theorem
(`main.tex` L938–963) of Bravyi, Carleo, Gosset, and Liu (`arXiv:2207.07044`) unconditionally under
standard Lean axioms:

1. **Majorana fermion operators (`main.tex` L938–943)**:
   $\gamma_{2p-1} = Z_1 \cdots Z_{p-1} X_p$, $\gamma_{2p} = Z_1 \cdots Z_{p-1} Y_p$ (0-indexed),
   proving Hermiticity, CAR $\{\gamma_a, \gamma_b\} = 2 \delta_{ab} I$,
   parity anticommutation, and Hilbert-Schmidt orthogonality of Majorana monomials.
2. **Pfaffian & Fermionic Wick's theorem (`main.tex` L944–963)**:
   `pfaffian` defined via exact antisymmetrization over permutations, together with congruence
   $\mathrm{Pf}(O A O^T) = \det(O) \mathrm{Pf}(A)$, Laplace expansion, explicit 4-index formula,
   and `IsFreeFermionState` (unit vector obeying Wick's theorem Eq. (947)).
-/

public section

namespace Papers.arxiv_2207_07044

open scoped BigOperators Matrix

/-! ### 1. Majorana Operators, Parity, and Hilbert-Schmidt Expansion -/

section MajoranaAlgebra

private theorem pauliX_isHermitian : pauliX.IsHermitian := by
  ext b c; cases b <;> cases c <;> simp

private theorem pauliZ_isHermitian : pauliZ.IsHermitian := by
  ext b c; cases b <;> cases c <;> simp

private theorem pauliX_mul_self : pauliX * pauliX = 1 := by
  ext b c; cases b <;> cases c <;> simp [Matrix.mul_apply]

private theorem pauliZ_mul_self : pauliZ * pauliZ = 1 := by
  ext b c; cases b <;> cases c <;> simp [Matrix.mul_apply]

private theorem pauliX_mul_pauliZ : pauliX * pauliZ = -(pauliZ * pauliX) := by
  ext b c
  cases b <;> cases c <;> simp [Matrix.mul_apply]

private theorem pauliY_mul_pauliZ_anti : pauliY * pauliZ = -(pauliZ * pauliY) := by
  rw [pauliY_mul_pauliZ, pauliZ_mul_pauliY, neg_neg]

private theorem pauliX_mul_pauliY_anti : pauliX * pauliY = -(pauliY * pauliX) := by
  rw [pauliX_mul_pauliY, pauliY_mul_pauliX, neg_neg]

private theorem productOp_anticomm_of_unique {n : ℕ} (U V : Fin n → Matrix Bool Bool ℂ)
    (p : Fin n) (hp : U p * V p = -(V p * U p))
    (hother : ∀ j : Fin n, j ≠ p → U j * V j = V j * U j) :
    productOp U * productOp V = -(productOp V * productOp U) := by
  rw [productOp_mul, productOp_mul]
  ext x y
  simp only [productOp_apply, Matrix.neg_apply]
  rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ p),
    ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ p)]
  have hp_entry : (U p * V p) (x p) (y p) = -((V p * U p) (x p) (y p)) := by
    rw [hp, Matrix.neg_apply]
  have hrest : ∏ j ∈ Finset.univ.erase p, (U j * V j) (x j) (y j) =
      ∏ j ∈ Finset.univ.erase p, (V j * U j) (x j) (y j) := by
    refine Finset.prod_congr rfl fun j hj ↦ ?_
    rw [hother j (Finset.mem_erase.mp hj).1]
  rw [hp_entry, hrest, neg_mul]

/-- The $a$-th Majorana fermion operator $\gamma_{a+1}$ on $n$ qubits (`main.tex` L938–943):
for $a = 2p$, $\gamma_{2p+1} = Z_0 \cdots Z_{p-1} X_p$;
for $a = 2p + 1$, $\gamma_{2p+2} = Z_0 \cdots Z_{p-1} Y_p$. -/
noncomputable def majoranaOp {n : ℕ} (a : Fin (2 * n)) :
    Matrix (BitString n) (BitString n) ℂ :=
  productOp fun j : Fin n ↦
    if j.val < a.val / 2 then pauliZ
    else if j.val = a.val / 2 then (if a.val % 2 = 0 then pauliX else pauliY)
    else 1

/-- Total fermion parity operator $P = Z_0 Z_1 \cdots Z_{n-1}$. -/
noncomputable def parityOp (n : ℕ) : Matrix (BitString n) (BitString n) ℂ :=
  productOp fun _ : Fin n ↦ pauliZ

/-- Product of a list of Majorana operators $\gamma_{p_1} \gamma_{p_2} \cdots \gamma_{p_k}$. -/
noncomputable def majoranaProd {n : ℕ} (l : List (Fin (2 * n))) :
    Matrix (BitString n) (BitString n) ℂ :=
  (l.map majoranaOp).prod

theorem majoranaOp_eq {n : ℕ} (a : Fin (2 * n)) :
    majoranaOp a = productOp fun j : Fin n ↦
      if j.val < a.val / 2 then pauliZ
      else if j.val = a.val / 2 then (if a.val % 2 = 0 then pauliX else pauliY)
      else 1 := by
  simp [majoranaOp]

theorem majoranaOp_isHermitian {n : ℕ} (a : Fin (2 * n)) : (majoranaOp a).IsHermitian := by
  unfold Matrix.IsHermitian
  rw [majoranaOp_eq, productOp_conjTranspose]
  congr 1
  funext j
  split_ifs
  · exact pauliZ_isHermitian
  · exact pauliX_isHermitian
  · exact pauliY_isHermitian
  · simp

theorem majoranaOp_mul_self {n : ℕ} (a : Fin (2 * n)) : majoranaOp a * majoranaOp a = 1 := by
  rw [majoranaOp_eq, productOp_mul, ← productOp_one]
  congr 1
  funext j
  split_ifs
  · exact pauliZ_mul_self
  · exact pauliX_mul_self
  · exact pauliY_mul_self
  · simp

theorem majoranaOp_anticomm {n : ℕ} {a b : Fin (2 * n)} (hab : a ≠ b) :
    majoranaOp a * majoranaOp b = -(majoranaOp b * majoranaOp a) := by
  rw [majoranaOp_eq, majoranaOp_eq]
  by_cases hdiv : a.val / 2 = b.val / 2
  · have hmod : a.val % 2 ≠ b.val % 2 := by
      intro hm
      apply hab
      ext
      omega
    refine productOp_anticomm_of_unique _ _ ⟨a.val / 2, by omega⟩ ?_ ?_
    · simp only [lt_self_iff_false, ↓reduceIte, hdiv]
      have ha2 : a.val % 2 = 0 ∨ a.val % 2 = 1 := by omega
      have hb2 : b.val % 2 = 0 ∨ b.val % 2 = 1 := by omega
      rcases ha2 with ha0 | ha1 <;> rcases hb2 with hb0 | hb1
      · exact (hmod (ha0.trans hb0.symm)).elim
      · simp [ha0, hb1, pauliX_mul_pauliY_anti]
      · simp [ha1, hb0, pauliX_mul_pauliY_anti]
      · exact (hmod (ha1.trans hb1.symm)).elim
    · intro j hj
      have hjne : j.val ≠ b.val / 2 := fun h ↦ hj (Fin.ext (h.trans hdiv.symm))
      by_cases hlt : j.val < b.val / 2
      · simp [hdiv, hlt]
      · simp [hdiv, hlt, hjne]
  · rcases lt_or_gt_of_ne hdiv with hlt | hgt
    · refine productOp_anticomm_of_unique _ _ ⟨a.val / 2, by omega⟩ ?_ ?_
      · simp only [lt_self_iff_false, ↓reduceIte, hlt]
        split_ifs
        · exact pauliX_mul_pauliZ
        · exact pauliY_mul_pauliZ_anti
      · intro j hj
        have hjne : j.val ≠ a.val / 2 := fun h ↦ hj (Fin.ext h)
        by_cases h1 : j.val < a.val / 2
        · have h2 : j.val < b.val / 2 := lt_trans h1 hlt
          simp [h1, h2]
        · simp [h1, hjne]
    · refine productOp_anticomm_of_unique _ _ ⟨b.val / 2, by omega⟩ ?_ ?_
      · simp only [lt_self_iff_false, ↓reduceIte, hgt]
        split_ifs
        · rw [pauliX_mul_pauliZ, neg_neg]
        · rw [pauliY_mul_pauliZ_anti, neg_neg]
      · intro j hj
        have hjne : j.val ≠ b.val / 2 := fun h ↦ hj (Fin.ext h)
        by_cases h1 : j.val < b.val / 2
        · have h2 : j.val < a.val / 2 := lt_trans h1 hgt
          simp [h1, h2]
        · simp [h1, hjne]

theorem parityOp_apply {n : ℕ} (x y : BitString n) :
    parityOp n x y = if x = y then (-1 : ℂ) ^ hammingWeight x else 0 := by
  rw [parityOp, productOp_apply]
  by_cases h : x = y
  · subst h
    simp only [↓reduceIte]
    have hprod : ∏ i : Fin n, pauliZ (x i) (x i) =
        ∏ i : Fin n, if x i = true then (-1 : ℂ) else (1 : ℂ) := by
      refine Finset.prod_congr rfl fun i _ ↦ ?_
      cases x i <;> simp
    rw [hprod, Finset.prod_ite, Finset.prod_const_one, mul_one, Finset.prod_const, hammingWeight_eq]
  · simp only [h, ↓reduceIte]
    have hex : ∃ i : Fin n, x i ≠ y i := by
      by_contra hall; push Not at hall; exact h (funext hall)
    obtain ⟨i, hi⟩ := hex
    refine Finset.prod_eq_zero (Finset.mem_univ i) ?_
    cases hx : x i <;> cases hy : y i <;> simp_all

theorem parityOp_isHermitian (n : ℕ) : (parityOp n).IsHermitian := by
  unfold Matrix.IsHermitian
  rw [parityOp, productOp_conjTranspose]
  congr 1; funext _; exact pauliZ_isHermitian

theorem parityOp_mul_self (n : ℕ) : parityOp n * parityOp n = 1 := by
  rw [parityOp, productOp_mul, ← productOp_one]
  congr 1; funext _; exact pauliZ_mul_self

theorem parityOp_mul_majoranaOp {n : ℕ} (a : Fin (2 * n)) :
    parityOp n * majoranaOp a = -(majoranaOp a * parityOp n) := by
  rw [parityOp, majoranaOp_eq]
  refine productOp_anticomm_of_unique _ _ ⟨a.val / 2, by omega⟩ ?_ ?_
  · simp only [lt_self_iff_false, ↓reduceIte]
    split_ifs
    · rw [pauliX_mul_pauliZ, neg_neg]
    · rw [pauliY_mul_pauliZ_anti, neg_neg]
  · intro j hj
    have hjne : j.val ≠ a.val / 2 := fun h ↦ hj (Fin.ext h)
    simp only [hjne, ↓reduceIte]
    split_ifs <;> simp

theorem majoranaProd_nil (n : ℕ) : majoranaProd ([] : List (Fin (2 * n))) = 1 := by
  simp [majoranaProd]

theorem majoranaProd_cons {n : ℕ} (a : Fin (2 * n)) (l : List (Fin (2 * n))) :
    majoranaProd (a :: l) = majoranaOp a * majoranaProd l := by
  simp [majoranaProd]

theorem majoranaProd_append {n : ℕ} (l₁ l₂ : List (Fin (2 * n))) :
    majoranaProd (l₁ ++ l₂) = majoranaProd l₁ * majoranaProd l₂ := by
  simp [majoranaProd]

theorem parityOp_mul_majoranaProd {n : ℕ} (l : List (Fin (2 * n))) :
    parityOp n * majoranaProd l = (-1 : ℂ) ^ l.length • (majoranaProd l * parityOp n) := by
  induction l with
  | nil => simp [majoranaProd_nil]
  | cons a l ih =>
    rw [majoranaProd_cons, ← Matrix.mul_assoc, parityOp_mul_majoranaOp, Matrix.neg_mul,
      Matrix.mul_assoc, ih, Matrix.mul_smul, ← Matrix.mul_assoc, List.length_cons, pow_succ',
      mul_smul]
    simp

theorem majoranaOp_mul_majoranaProd_of_not_mem {n : ℕ} {a : Fin (2 * n)}
    {l : List (Fin (2 * n))} (ha : a ∉ l) :
    majoranaOp a * majoranaProd l = (-1 : ℂ) ^ l.length • (majoranaProd l * majoranaOp a) := by
  induction l with
  | nil => simp [majoranaProd_nil]
  | cons b l ih =>
    have hab : a ≠ b := fun h ↦ ha (h ▸ List.mem_cons_self)
    have hal : a ∉ l := fun h ↦ ha (List.mem_cons_of_mem b h)
    rw [majoranaProd_cons, ← Matrix.mul_assoc, majoranaOp_anticomm hab, Matrix.neg_mul,
      Matrix.mul_assoc, ih hal, Matrix.mul_smul, ← Matrix.mul_assoc, List.length_cons, pow_succ',
      mul_smul]
    simp

theorem majoranaOp_mul_majoranaProd_of_mem {n : ℕ} {a : Fin (2 * n)}
    {l : List (Fin (2 * n))} (hnodup : l.Nodup) (ha : a ∈ l) :
    majoranaOp a * majoranaProd l =
      (-1 : ℂ) ^ (l.length - 1) • (majoranaProd l * majoranaOp a) := by
  induction l with
  | nil => simp at ha
  | cons b l ih =>
    rw [List.nodup_cons] at hnodup
    rcases List.mem_cons.mp ha with rfl | hal
    · rw [majoranaProd_cons, ← Matrix.mul_assoc, majoranaOp_mul_self, Matrix.one_mul,
        List.length_cons, Nat.add_sub_cancel]
      have hcomm := majoranaOp_mul_majoranaProd_of_not_mem hnodup.1
      calc majoranaProd l
          = 1 * majoranaProd l := (Matrix.one_mul _).symm
        _ = (majoranaOp a * majoranaOp a) * majoranaProd l := by rw [majoranaOp_mul_self]
        _ = majoranaOp a * (majoranaOp a * majoranaProd l) := Matrix.mul_assoc _ _ _
        _ = majoranaOp a * ((-1 : ℂ) ^ l.length • (majoranaProd l * majoranaOp a)) := by rw [hcomm]
        _ = (-1 : ℂ) ^ l.length • (majoranaOp a * majoranaProd l * majoranaOp a) := by
          rw [Matrix.mul_smul, Matrix.mul_assoc]
    · have hab : a ≠ b := fun h ↦ hnodup.1 (h ▸ hal)
      have hlen : 1 ≤ l.length := List.length_pos_of_mem hal
      rw [majoranaProd_cons, ← Matrix.mul_assoc, majoranaOp_anticomm hab, Matrix.neg_mul,
        Matrix.mul_assoc, ih hnodup.2 hal, Matrix.mul_smul, ← Matrix.mul_assoc]
      have hpow : (-1 : ℂ) ^ ((b :: l).length - 1) = -((-1 : ℂ) ^ (l.length - 1)) := by
        simp only [List.length_cons, Nat.add_sub_cancel]
        have h1 : l.length = (l.length - 1) + 1 := by omega
        conv_lhs => rw [h1, pow_succ']
        ring
      rw [hpow, neg_smul]

theorem majoranaProd_conjTranspose {n : ℕ} (l : List (Fin (2 * n))) :
    (majoranaProd l)ᴴ = majoranaProd l.reverse := by
  induction l with
  | nil => simp [majoranaProd_nil]
  | cons a l ih =>
    rw [majoranaProd_cons, Matrix.conjTranspose_mul, ih, majoranaOp_isHermitian a,
      List.reverse_cons, majoranaProd_append, majoranaProd_cons, majoranaProd_nil, Matrix.mul_one]

theorem majoranaProd_conjTranspose_mul_self {n : ℕ} (l : List (Fin (2 * n))) :
    (majoranaProd l)ᴴ * majoranaProd l = 1 := by
  induction l with
  | nil => simp [majoranaProd_nil]
  | cons a l ih =>
    rw [majoranaProd_cons, Matrix.conjTranspose_mul, majoranaOp_isHermitian a, Matrix.mul_assoc,
      ← Matrix.mul_assoc (majoranaOp a), majoranaOp_mul_self, Matrix.one_mul, ih]

/-- Product of all $2n$ Majorana operators in ascending order equals $i^n P$. -/
theorem majoranaProd_finRange (n : ℕ) :
    majoranaProd (List.finRange (2 * n)) = Complex.I ^ n • parityOp n := by
  have hpair : ∀ p : Fin n,
      majoranaOp ⟨2 * p.val, by omega⟩ * majoranaOp ⟨2 * p.val + 1, by omega⟩ =
        productOp fun j : Fin n ↦ if j = p then Complex.I • pauliZ else 1 := by
    intro p
    rw [majoranaOp_eq, majoranaOp_eq, productOp_mul]
    congr 1; funext j
    have h1 : (2 * p.val) / 2 = p.val := by omega
    have h2 : (2 * p.val + 1) / 2 = p.val := by omega
    have h3 : (2 * p.val) % 2 = 0 := by omega
    have h4 : (2 * p.val + 1) % 2 = 1 := by omega
    simp only [h1, h2, h3, h4, ↓reduceIte, one_ne_zero]
    by_cases hlt : j.val < p.val
    · have hne : j ≠ p := fun h ↦ by subst h; exact lt_irrefl _ hlt
      simp [hlt, hne, pauliZ_mul_self]
    · by_cases heq : j.val = p.val
      · have hjp : j = p := Fin.ext heq
        simp [hjp, pauliX_mul_pauliY]
      · have hne : j ≠ p := fun h ↦ heq (congrArg Fin.val h)
        simp [hlt, heq, hne]
  have hprefix : ∀ (k : ℕ) (hk : k ≤ n),
      majoranaProd ((List.finRange (2 * k)).map fun i ↦ ⟨i.val, by omega⟩) =
        productOp fun j : Fin n ↦ if j.val < k then Complex.I • pauliZ else 1 := by
    intro k
    induction k with
    | zero =>
      intro _
      simp [majoranaProd_nil, productOp_one]
    | succ k ih =>
      intro hk
      have hsplit : (List.finRange (2 * (k + 1))).map (fun i : Fin (2 * (k + 1)) ↦
            (⟨i.val, by omega⟩ : Fin (2 * n))) =
          (List.finRange (2 * k)).map (fun i : Fin (2 * k) ↦ (⟨i.val, by omega⟩ : Fin (2 * n))) ++
            [⟨2 * k, by omega⟩, ⟨2 * k + 1, by omega⟩] := by
        apply List.ext_getElem
        · simp; omega
        · intro i h1 h2
          simp only [List.getElem_map, List.getElem_finRange, List.getElem_append,
            List.length_map, List.length_finRange]
          by_cases hi : i < 2 * k
          · simp [hi]
          · simp only [hi, ↓reduceDIte]
            have hcases : i - 2 * k = 0 ∨ i - 2 * k = 1 := by
              simp only [List.length_map, List.length_finRange] at h1
              omega
            rcases hcases with h0 | h1'
            · simp [h0]; omega
            · simp [h1']; omega
      rw [hsplit, majoranaProd_append, ih (by omega), majoranaProd_cons, majoranaProd_cons,
        majoranaProd_nil, Matrix.mul_one, hpair ⟨k, by omega⟩, productOp_mul]
      congr 1; funext j
      by_cases hj : j.val < k
      · have hne : j ≠ ⟨k, by omega⟩ := fun h ↦ by rw [h] at hj; exact lt_irrefl _ hj
        have hj' : j.val < k + 1 := by omega
        simp [hj, hne, hj']
      · by_cases hjk : j = ⟨k, by omega⟩
        · rw [hjk]; simp
        · have hjne : j.val ≠ k := fun h ↦ hjk (Fin.ext h)
          have hnot : ¬ j.val < k + 1 := by omega
          simp [hj, hjk, hnot]
  have hfull := hprefix n le_rfl
  have hid : ((List.finRange (2 * n)).map fun i : Fin (2 * n) ↦ (⟨i.val, i.isLt⟩ : Fin (2 * n))) =
      List.finRange (2 * n) := by
    apply List.ext_getElem <;> simp
  rw [hid] at hfull
  rw [hfull]
  ext x y
  simp only [productOp_apply, parityOp, Matrix.smul_apply, smul_eq_mul]
  have h1 : ∏ i : Fin n, (if i.val < n then Complex.I • pauliZ else 1) (x i) (y i) =
      ∏ i : Fin n, (Complex.I * pauliZ (x i) (y i)) := by
    refine Finset.prod_congr rfl fun i _ ↦ ?_
    simp [i.isLt]
  rw [h1, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]

/-- Helper: if a matrix `M` anticommutes with an involution `U` (`U * U = 1`, `U * M = -M * U`),
then `trace M = 0`. -/
private theorem trace_eq_zero_of_anticomm_involution {ι : Type*} [Fintype ι] [DecidableEq ι]
    {U M : Matrix ι ι ℂ} (hU : U * U = 1) (hanti : U * M = -(M * U)) :
    Matrix.trace M = 0 := by
  have h1 : Matrix.trace M = -Matrix.trace M := by
    calc Matrix.trace M = Matrix.trace (1 * M) := by rw [Matrix.one_mul]
      _ = Matrix.trace ((U * U) * M) := by rw [hU]
      _ = Matrix.trace (U * (U * M)) := by rw [Matrix.mul_assoc]
      _ = Matrix.trace (U * (-(M * U))) := by rw [hanti]
      _ = -Matrix.trace (U * (M * U)) := by rw [Matrix.mul_neg, Matrix.trace_neg]
      _ = -Matrix.trace ((M * U) * U) := by rw [Matrix.trace_mul_comm]
      _ = -Matrix.trace (M * (U * U)) := by rw [Matrix.mul_assoc]
      _ = -Matrix.trace M := by rw [hU, Matrix.mul_one]
  have h2 : (2 : ℂ) * Matrix.trace M = 0 := by
    calc (2 : ℂ) * Matrix.trace M = Matrix.trace M + Matrix.trace M := by ring
      _ = Matrix.trace M + -Matrix.trace M := congrArg (Matrix.trace M + ·) h1
      _ = 0 := add_neg_cancel _
  exact (mul_eq_zero.mp h2).resolve_left two_ne_zero

/-- The canonical Majorana monomial $\gamma_S = \prod_{a \in S} \gamma_a$ in ascending order. -/
noncomputable def majoranaSubset {n : ℕ} (S : Finset (Fin (2 * n))) :
    Matrix (BitString n) (BitString n) ℂ :=
  majoranaProd (S.sort (· ≤ ·))

theorem majoranaSubset_eq {n : ℕ} (S : Finset (Fin (2 * n))) :
    majoranaSubset S = majoranaProd (S.sort (· ≤ ·)) := by
  simp [majoranaSubset]

theorem majoranaSubset_conjTranspose_mul_self {n : ℕ} (S : Finset (Fin (2 * n))) :
    (majoranaSubset S)ᴴ * majoranaSubset S = 1 :=
  majoranaProd_conjTranspose_mul_self _

theorem trace_majoranaSubset_conjTranspose_mul {n : ℕ} {S T : Finset (Fin (2 * n))}
    (hST : S ≠ T) :
    Matrix.trace ((majoranaSubset S)ᴴ * majoranaSubset T) = 0 := by
  unfold majoranaSubset
  rw [majoranaProd_conjTranspose]
  let lS := (S.sort (· ≤ ·)).reverse
  let lT := T.sort (· ≤ ·)
  have hS_nodup : lS.Nodup := List.nodup_reverse.mpr (S.sort_nodup (· ≤ ·))
  have hT_nodup : lT.Nodup := T.sort_nodup (· ≤ ·)
  have hS_len : lS.length = S.card := by simp [lS]
  have hT_len : lT.length = T.card := by simp [lT]
  by_cases hpar : S.card % 2 ≠ T.card % 2
  · refine trace_eq_zero_of_anticomm_involution (parityOp_mul_self n) ?_
    rw [← Matrix.mul_assoc, parityOp_mul_majoranaProd lS, Matrix.smul_mul, Matrix.mul_assoc,
      parityOp_mul_majoranaProd lT, Matrix.mul_smul, smul_smul, ← pow_add, hS_len, hT_len,
      ← Matrix.mul_assoc]
    have hodd : Odd (S.card + T.card) := by
      rw [Nat.odd_iff]; omega
    rw [hodd.neg_one_pow, neg_one_smul]
  · push Not at hpar
    have hdiff : ∃ a : Fin (2 * n), (a ∈ S ∧ a ∉ T) ∨ (a ∉ S ∧ a ∈ T) := by
      by_contra hall
      push Not at hall
      apply hST
      ext a
      have ha := hall a
      tauto
    obtain ⟨a, ha⟩ := hdiff
    have ha_lS : a ∈ lS ↔ a ∈ S := by simp [lS]
    have ha_lT : a ∈ lT ↔ a ∈ T := by simp [lT]
    refine trace_eq_zero_of_anticomm_involution (majoranaOp_mul_self a) ?_
    rcases ha with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · have hSpos : 1 ≤ S.card := Finset.card_pos.mpr ⟨a, h1⟩
      rw [← Matrix.mul_assoc, majoranaOp_mul_majoranaProd_of_mem hS_nodup (ha_lS.mpr h1),
        Matrix.smul_mul, Matrix.mul_assoc,
        majoranaOp_mul_majoranaProd_of_not_mem (mt ha_lT.mp h2), Matrix.mul_smul, smul_smul,
        ← pow_add, hS_len, hT_len, ← Matrix.mul_assoc]
      have hodd : Odd (S.card - 1 + T.card) := by
        rw [Nat.odd_iff]; omega
      rw [hodd.neg_one_pow, neg_one_smul]
    · have hTpos : 1 ≤ T.card := Finset.card_pos.mpr ⟨a, h2⟩
      rw [← Matrix.mul_assoc, majoranaOp_mul_majoranaProd_of_not_mem (mt ha_lS.mp h1),
        Matrix.smul_mul, Matrix.mul_assoc,
        majoranaOp_mul_majoranaProd_of_mem hT_nodup (ha_lT.mpr h2), Matrix.mul_smul, smul_smul,
        ← pow_add, hS_len, hT_len, ← Matrix.mul_assoc]
      have hodd : Odd (S.card + (T.card - 1)) := by
        rw [Nat.odd_iff]; omega
      rw [hodd.neg_one_pow, neg_one_smul]

/-- Hilbert-Schmidt expansion of any $n$-qubit matrix in the Majorana monomial basis:
$A = 2^{-n} \sum_{S \subseteq [2n]} \mathrm{Tr}(\gamma_S^\dagger A) \, \gamma_S$. -/
theorem matrix_eq_sum_majoranaSubset {n : ℕ} (A : Matrix (BitString n) (BitString n) ℂ) :
    A = ((2 : ℂ) ^ n)⁻¹ •
      ∑ S : Finset (Fin (2 * n)), Matrix.trace ((majoranaSubset S)ᴴ * A) • majoranaSubset S := by
  have h2n_ne : (2 : ℂ) ^ n ≠ 0 := pow_ne_zero n two_ne_zero
  have htrace_self : ∀ S : Finset (Fin (2 * n)),
      Matrix.trace ((majoranaSubset S)ᴴ * majoranaSubset S) = (2 : ℂ) ^ n := by
    intro S
    rw [majoranaSubset_conjTranspose_mul_self, Matrix.trace_one, Fintype.card_fun,
      Fintype.card_bool, Fintype.card_fin]
    push_cast; rfl
  have hli : LinearIndependent ℂ (fun S : Finset (Fin (2 * n)) ↦ majoranaSubset S) := by
    rw [Fintype.linearIndependent_iff]
    intro c hc T
    have h0 : Matrix.trace ((majoranaSubset T)ᴴ * ∑ S, c S • majoranaSubset S) = 0 := by
      rw [hc, Matrix.mul_zero, Matrix.trace_zero]
    rw [Matrix.mul_sum, Matrix.trace_sum] at h0
    have hsingle : ∑ S : Finset (Fin (2 * n)),
        Matrix.trace ((majoranaSubset T)ᴴ * (c S • majoranaSubset S)) = c T * (2 : ℂ) ^ n := by
      rw [Finset.sum_eq_single T]
      · rw [Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul, htrace_self T, mul_comm]
      · intro S _ hST
        rw [Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul,
          trace_majoranaSubset_conjTranspose_mul hST.symm, mul_zero]
      · intro hT; exact (hT (Finset.mem_univ T)).elim
    rw [hsingle] at h0
    exact (mul_eq_zero.mp h0).resolve_right h2n_ne
  have hcard : Fintype.card (Finset (Fin (2 * n))) =
      Module.finrank ℂ (Matrix (BitString n) (BitString n) ℂ) := by
    rw [Fintype.card_finset, Fintype.card_fin, Module.finrank_matrix, Fintype.card_fun,
      Fintype.card_bool, Fintype.card_fin, Module.finrank_self, mul_one, ← pow_add, two_mul]
  have hspan : Submodule.span ℂ (Set.range fun S : Finset (Fin (2 * n)) ↦ majoranaSubset S) = ⊤ :=
    Submodule.eq_top_of_finrank_eq
      ((finrank_span_eq_card hli).trans hcard)
  have hmem : A ∈ Submodule.span ℂ (Set.range fun S : Finset (Fin (2 * n)) ↦ majoranaSubset S) := by
    rw [hspan]; trivial
  rw [Submodule.mem_span_range_iff_exists_fun] at hmem
  obtain ⟨c, rfl⟩ := hmem
  have hcoeff : ∀ T : Finset (Fin (2 * n)),
      Matrix.trace ((majoranaSubset T)ᴴ * ∑ S, c S • majoranaSubset S) =
        c T * (2 : ℂ) ^ n := by
    intro T
    rw [Matrix.mul_sum, Matrix.trace_sum, Finset.sum_eq_single T]
    · rw [Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul, htrace_self T, mul_comm]
    · intro S _ hST
      rw [Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul,
        trace_majoranaSubset_conjTranspose_mul hST.symm, mul_zero]
    · intro hT; exact (hT (Finset.mem_univ T)).elim
  rw [Finset.smul_sum]
  refine Finset.sum_congr rfl fun S _ ↦ ?_
  rw [hcoeff S, smul_smul]
  congr 1
  field_simp [h2n_ne]

end MajoranaAlgebra

/-! ### 2. Pfaffian: Congruence, Laplace Expansion, and Fermionic Wick's Theorem -/

section PfaffianAndWick

/-- The Pfaffian of a $2m \times 2m$ complex matrix $A$ defined by exact antisymmetrization over
all permutations (`main.tex` L950–962):
$$\mathrm{Pf}(A) = \frac{1}{2^m m!} \sum_{\sigma \in S_{2m}} \mathrm{sgn}(\sigma)
  \prod_{r=0}^{m-1} A_{\sigma(2r), \sigma(2r+1)}.$$ -/
noncomputable def pfaffian {m : ℕ} (A : Matrix (Fin (2 * m)) (Fin (2 * m)) ℂ) : ℂ :=
  ((2 ^ m * m.factorial : ℕ) : ℂ)⁻¹ *
    ∑ σ : Equiv.Perm (Fin (2 * m)),
      (Equiv.Perm.sign σ : ℂ) *
        ∏ r : Fin m, A (σ ⟨2 * r.val, by omega⟩) (σ ⟨2 * r.val + 1, by omega⟩)

theorem pfaffian_eq {m : ℕ} (A : Matrix (Fin (2 * m)) (Fin (2 * m)) ℂ) :
    pfaffian A = ((2 ^ m * m.factorial : ℕ) : ℂ)⁻¹ *
      ∑ σ : Equiv.Perm (Fin (2 * m)),
        (Equiv.Perm.sign σ : ℂ) *
          ∏ r : Fin m, A (σ ⟨2 * r.val, by omega⟩) (σ ⟨2 * r.val + 1, by omega⟩) := by
  simp [pfaffian]

theorem pfaffian_zero (A : Matrix (Fin (2 * 0)) (Fin (2 * 0)) ℂ) : pfaffian A = 1 := by
  rw [pfaffian_eq]
  simp

/-- Alternating $2m$-linear form underlying the Pfaffian congruence identity. -/
private noncomputable def pfaffianAlt {m : ℕ} (A : Matrix (Fin (2 * m)) (Fin (2 * m)) ℂ) :
    (Fin (2 * m) → ℂ) [⋀^Fin (2 * m)]→ₗ[ℂ] ℂ where
  toFun v :=
    ((2 ^ m * m.factorial : ℕ) : ℂ)⁻¹ *
      ∑ σ : Equiv.Perm (Fin (2 * m)),
        (Equiv.Perm.sign σ : ℂ) *
          ∏ r : Fin m,
            dotProduct (v (σ ⟨2 * r.val, by omega⟩)) (A *ᵥ v (σ ⟨2 * r.val + 1, by omega⟩))
  map_update_add' v k x y := by
    have hsum : ∀ σ : Equiv.Perm (Fin (2 * m)),
        ∏ r : Fin m, dotProduct (Function.update v k (x + y) (σ ⟨2 * r.val, by omega⟩))
            (A *ᵥ Function.update v k (x + y) (σ ⟨2 * r.val + 1, by omega⟩)) =
        ∏ r : Fin m, dotProduct (Function.update v k x (σ ⟨2 * r.val, by omega⟩))
            (A *ᵥ Function.update v k x (σ ⟨2 * r.val + 1, by omega⟩)) +
        ∏ r : Fin m, dotProduct (Function.update v k y (σ ⟨2 * r.val, by omega⟩))
            (A *ᵥ Function.update v k y (σ ⟨2 * r.val + 1, by omega⟩)) := by
      intro σ
      let idx := σ.symm k
      let r₀ : Fin m := ⟨idx.val / 2, by omega⟩
      have hother : ∀ r : Fin m, r ≠ r₀ →
          (σ ⟨2 * r.val, by omega⟩ ≠ k ∧ σ ⟨2 * r.val + 1, by omega⟩ ≠ k) := by
        intro r hr
        constructor <;> intro heq <;> apply hr <;> ext <;>
          have := congrArg σ.symm heq <;> simp only [Equiv.symm_apply_apply] at this <;>
          have := congrArg Fin.val this <;> dsimp [idx, r₀] at * <;> omega
      rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ r₀),
        ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ r₀),
        ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ r₀)]
      have hrest : ∀ u : Fin (2 * m) → ℂ,
          ∏ r ∈ Finset.univ.erase r₀,
              dotProduct (Function.update v k u (σ ⟨2 * r.val, by omega⟩))
                (A *ᵥ Function.update v k u (σ ⟨2 * r.val + 1, by omega⟩)) =
          ∏ r ∈ Finset.univ.erase r₀,
              dotProduct (v (σ ⟨2 * r.val, by omega⟩))
                (A *ᵥ v (σ ⟨2 * r.val + 1, by omega⟩)) := by
        intro u
        refine Finset.prod_congr rfl fun r hr ↦ ?_
        obtain ⟨h1, h2⟩ := hother r (Finset.mem_erase.mp hr).1
        simp [h1, h2]
      rw [hrest (x + y), hrest x, hrest y, ← add_mul]
      congr 1
      by_cases hpar : idx.val % 2 = 0
      · have h0 : σ ⟨2 * r₀.val, by omega⟩ = k := by
          have : (⟨2 * r₀.val, by omega⟩ : Fin (2 * m)) = idx := by ext; dsimp [r₀]; omega
          rw [this, Equiv.apply_symm_apply]
        have h1 : σ ⟨2 * r₀.val + 1, by omega⟩ ≠ k := by
          intro h; have := congrArg σ.symm h; simp only [Equiv.symm_apply_apply] at this
          have := congrArg Fin.val this; dsimp [idx, r₀] at *; omega
        simp only [h0, Function.update_self, Function.update_of_ne h1, add_dotProduct]
      · have h1 : σ ⟨2 * r₀.val + 1, by omega⟩ = k := by
          have : (⟨2 * r₀.val + 1, by omega⟩ : Fin (2 * m)) = idx := by ext; dsimp [r₀]; omega
          rw [this, Equiv.apply_symm_apply]
        have h0 : σ ⟨2 * r₀.val, by omega⟩ ≠ k := by
          intro h; have := congrArg σ.symm h; simp only [Equiv.symm_apply_apply] at this
          have := congrArg Fin.val this; dsimp [idx, r₀] at *; omega
        simp only [h1, Function.update_self, Function.update_of_ne h0, Matrix.mulVec_add,
          dotProduct_add]
    simp_rw [hsum, mul_add, Finset.sum_add_distrib, mul_add]
  map_update_smul' v k c x := by
    have hsum : ∀ σ : Equiv.Perm (Fin (2 * m)),
        ∏ r : Fin m, dotProduct (Function.update v k (c • x) (σ ⟨2 * r.val, by omega⟩))
            (A *ᵥ Function.update v k (c • x) (σ ⟨2 * r.val + 1, by omega⟩)) =
        c * ∏ r : Fin m, dotProduct (Function.update v k x (σ ⟨2 * r.val, by omega⟩))
            (A *ᵥ Function.update v k x (σ ⟨2 * r.val + 1, by omega⟩)) := by
      intro σ
      let idx := σ.symm k
      let r₀ : Fin m := ⟨idx.val / 2, by omega⟩
      have hother : ∀ r : Fin m, r ≠ r₀ →
          (σ ⟨2 * r.val, by omega⟩ ≠ k ∧ σ ⟨2 * r.val + 1, by omega⟩ ≠ k) := by
        intro r hr
        constructor <;> intro heq <;> apply hr <;> ext <;>
          have := congrArg σ.symm heq <;> simp only [Equiv.symm_apply_apply] at this <;>
          have := congrArg Fin.val this <;> dsimp [idx, r₀] at * <;> omega
      rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ r₀),
        ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ r₀)]
      have hrest : ∀ u : Fin (2 * m) → ℂ,
          ∏ r ∈ Finset.univ.erase r₀,
              dotProduct (Function.update v k u (σ ⟨2 * r.val, by omega⟩))
                (A *ᵥ Function.update v k u (σ ⟨2 * r.val + 1, by omega⟩)) =
          ∏ r ∈ Finset.univ.erase r₀,
              dotProduct (v (σ ⟨2 * r.val, by omega⟩))
                (A *ᵥ v (σ ⟨2 * r.val + 1, by omega⟩)) := by
        intro u
        refine Finset.prod_congr rfl fun r hr ↦ ?_
        obtain ⟨h1, h2⟩ := hother r (Finset.mem_erase.mp hr).1
        simp [h1, h2]
      rw [hrest (c • x), hrest x, ← mul_assoc]
      congr 1
      by_cases hpar : idx.val % 2 = 0
      · have h0 : σ ⟨2 * r₀.val, by omega⟩ = k := by
          have : (⟨2 * r₀.val, by omega⟩ : Fin (2 * m)) = idx := by ext; dsimp [r₀]; omega
          rw [this, Equiv.apply_symm_apply]
        have h1 : σ ⟨2 * r₀.val + 1, by omega⟩ ≠ k := by
          intro h; have := congrArg σ.symm h; simp only [Equiv.symm_apply_apply] at this
          have := congrArg Fin.val this; dsimp [idx, r₀] at *; omega
        simp only [h0, Function.update_self, Function.update_of_ne h1, smul_dotProduct, smul_eq_mul]
      · have h1 : σ ⟨2 * r₀.val + 1, by omega⟩ = k := by
          have : (⟨2 * r₀.val + 1, by omega⟩ : Fin (2 * m)) = idx := by ext; dsimp [r₀]; omega
          rw [this, Equiv.apply_symm_apply]
        have h0 : σ ⟨2 * r₀.val, by omega⟩ ≠ k := by
          intro h; have := congrArg σ.symm h; simp only [Equiv.symm_apply_apply] at this
          have := congrArg Fin.val this; dsimp [idx, r₀] at *; omega
        simp only [h1, Function.update_self, Function.update_of_ne h0, Matrix.mulVec_smul,
          dotProduct_smul, smul_eq_mul]
    simp_rw [hsum]
    simp only [RingHom.id_apply, smul_eq_mul]
    rw [← mul_assoc, mul_comm c, mul_assoc]
    congr 1
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun σ _ ↦ by ring
  map_eq_zero_of_eq' v i j hv hij := by
    let sw : Equiv.Perm (Fin (2 * m)) := Equiv.swap i j
    have hsw_v : ∀ a : Fin (2 * m), v (sw a) = v a := by
      intro a
      by_cases hai : a = i
      · subst hai; simp [sw, hv]
      · by_cases haj : a = j
        · subst haj; simp [sw, hv]
        · simp [sw, Equiv.swap_apply_of_ne_of_ne hai haj]
    have hsign_sw : Equiv.Perm.sign sw = -1 := Equiv.Perm.sign_swap hij
    let S : ℂ := ∑ σ : Equiv.Perm (Fin (2 * m)),
        (Equiv.Perm.sign σ : ℂ) * ∏ r : Fin m,
          dotProduct (v (σ ⟨2 * r.val, by omega⟩)) (A *ᵥ v (σ ⟨2 * r.val + 1, by omega⟩))
    have hneg : S = -S := by
      dsimp only [S]
      rw [← Finset.sum_neg_distrib]
      refine Fintype.sum_equiv (Equiv.mulLeft sw) _ _ fun σ ↦ ?_
      change (Equiv.Perm.sign σ : ℂ) * ∏ r : Fin m,
          dotProduct (v (σ ⟨2 * r.val, by omega⟩)) (A *ᵥ v (σ ⟨2 * r.val + 1, by omega⟩)) =
        -((Equiv.Perm.sign (sw * σ) : ℂ) * ∏ r : Fin m,
          dotProduct (v ((sw * σ) ⟨2 * r.val, by omega⟩))
            (A *ᵥ v ((sw * σ) ⟨2 * r.val + 1, by omega⟩)))
      simp only [Equiv.Perm.mul_apply, hsw_v, map_mul, hsign_sw, Units.val_neg, Int.cast_neg,
        neg_mul, neg_neg, one_mul]
    have hsum0 : S = 0 := by
      have h2 : (2 : ℂ) * S = 0 := by
        calc (2 : ℂ) * S = S + S := by ring
          _ = S + -S := congrArg (S + ·) hneg
          _ = 0 := add_neg_cancel S
      exact (mul_eq_zero.mp h2).resolve_left two_ne_zero
    change ((2 ^ m * m.factorial : ℕ) : ℂ)⁻¹ * S = 0
    rw [hsum0, mul_zero]

/-- **Pfaffian congruence identity**: for any $2m \times 2m$ complex matrices $O$ and $A$,
$\mathrm{Pf}(O A O^T) = \det(O) \, \mathrm{Pf}(A)$. -/
theorem pfaffian_congruence {m : ℕ} (O A : Matrix (Fin (2 * m)) (Fin (2 * m)) ℂ) :
    pfaffian (O * A * Oᵀ) = O.det * pfaffian A := by
  let e := Pi.basisFun ℂ (Fin (2 * m))
  have h1 := congrFun (congrArg DFunLike.coe ((pfaffianAlt A).eq_smul_basis_det e)) (fun i ↦ O i)
  have hlhs : pfaffianAlt A (fun i ↦ O i) = pfaffian (O * A * Oᵀ) := by
    simp only [pfaffianAlt, pfaffian_eq, AlternatingMap.coe_mk, MultilinearMap.coe_mk]
    congr 2; ext σ; congr 1
    refine Finset.prod_congr rfl fun r _ ↦ ?_
    simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.mulVec, dotProduct,
      Finset.mul_sum, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun l _ ↦ by ring
  have hrhs_e : pfaffianAlt A e = pfaffian A := by
    simp only [pfaffianAlt, pfaffian_eq, AlternatingMap.coe_mk, MultilinearMap.coe_mk]
    congr 2; ext σ; congr 1
    refine Finset.prod_congr rfl fun r _ ↦ ?_
    simp [e, Pi.basisFun_apply, Matrix.mulVec_single]
  have hdet : e.det (fun i ↦ O i) = O.det := by
    rw [Module.Basis.det_apply]
    have hmat : e.toMatrix (fun i ↦ O i) = Oᵀ := by
      ext i j
      simp [e, Module.Basis.toMatrix_apply]
    rw [hmat, Matrix.det_transpose]
  simp only [smul_apply, smul_eq_mul] at h1
  rw [hlhs, hrhs_e, hdet] at h1
  exact h1.trans (mul_comm _ _)

/-- Order-embedding skipping `0` and `j.succ` in `Fin (2 * m + 2)`. -/
def skipZeroAndSucc {m : ℕ} (j : Fin (2 * m + 1)) : Fin (2 * m) ↪o Fin (2 * (m + 1)) :=
  (Fin.succAboveOrderEmb j).trans (Fin.succOrderEmb (2 * m + 1))

theorem skipZeroAndSucc_apply {m : ℕ} (j : Fin (2 * m + 1)) (k : Fin (2 * m)) :
    skipZeroAndSucc j k = (j.succAbove k).succ := by
  simp [skipZeroAndSucc]

private theorem skipZeroAndSucc_ne_zero {m : ℕ} (j : Fin (2 * m + 1)) (k : Fin (2 * m)) :
    skipZeroAndSucc j k ≠ 0 := Fin.succ_ne_zero _

private theorem skipZeroAndSucc_ne_succ {m : ℕ} (j : Fin (2 * m + 1)) (k : Fin (2 * m)) :
    skipZeroAndSucc j k ≠ j.succ := fun h ↦
  Fin.succAbove_ne j k (Fin.succ_injective _ h)

/-- Embed `Perm (Fin n)` into `Perm (Fin (n + 1))` fixing `0` and shifting `k.succ ↦ (σ k).succ`. -/
private def liftSucc {n : ℕ} (σ : Equiv.Perm (Fin n)) : Equiv.Perm (Fin (n + 1)) :=
  Equiv.Perm.decomposeFin.symm (0, σ)

private theorem liftSucc_zero {n : ℕ} (σ : Equiv.Perm (Fin n)) : liftSucc σ 0 = 0 := by
  simp [liftSucc]

private theorem liftSucc_succ {n : ℕ} (σ : Equiv.Perm (Fin n)) (k : Fin n) :
    liftSucc σ k.succ = (σ k).succ := by
  simp [liftSucc]

private theorem liftSucc_one {n : ℕ} : liftSucc (1 : Equiv.Perm (Fin n)) = 1 := by
  ext x; cases x using Fin.cases with
  | zero => simp [liftSucc_zero]
  | succ k => simp [liftSucc_succ]

private theorem liftSucc_mul {n : ℕ} (σ₁ σ₂ : Equiv.Perm (Fin n)) :
    liftSucc (σ₁ * σ₂) = liftSucc σ₁ * liftSucc σ₂ := by
  ext x; cases x using Fin.cases with
  | zero => simp [liftSucc_zero]
  | succ k => simp [liftSucc_succ]

private theorem liftSucc_swap {n : ℕ} (a b : Fin n) :
    liftSucc (Equiv.swap a b) = Equiv.swap a.succ b.succ := by
  ext x; cases x using Fin.cases with
  | zero =>
    rw [liftSucc_zero,
      Equiv.swap_apply_of_ne_of_ne (Fin.succ_ne_zero a).symm (Fin.succ_ne_zero b).symm]
  | succ k =>
    rw [liftSucc_succ]
    by_cases hka : k = a
    · subst hka; simp
    · by_cases hkb : k = b
      · subst hkb; simp
      · rw [Equiv.swap_apply_of_ne_of_ne hka hkb,
          Equiv.swap_apply_of_ne_of_ne (Fin.succ_injective _ |>.ne hka)
            (Fin.succ_injective _ |>.ne hkb)]

private theorem sign_liftSucc {n : ℕ} (σ : Equiv.Perm (Fin n)) :
    Equiv.Perm.sign (liftSucc σ) = Equiv.Perm.sign σ := by
  induction σ using Equiv.Perm.swap_induction_on with
  | one => simp [liftSucc_one]
  | swap_mul f a b hab ih =>
    rw [liftSucc_mul, liftSucc_swap, map_mul, map_mul, ih,
      Equiv.Perm.sign_swap hab, Equiv.Perm.sign_swap ((Fin.succ_injective _).ne hab)]

private theorem liftSucc_injective {n : ℕ} : Function.Injective (@liftSucc n) := by
  intro σ₁ σ₂ h; ext k
  have h1 := congrArg (fun π : Equiv.Perm (Fin (n + 1)) ↦ π k.succ) h
  rw [liftSucc_succ, liftSucc_succ] at h1
  exact congrArg Fin.val (Fin.succ_injective _ h1)

private theorem exists_liftSucc_of_fix_zero {n : ℕ} {π : Equiv.Perm (Fin (n + 1))} (h0 : π 0 = 0) :
    ∃ σ : Equiv.Perm (Fin n), liftSucc σ = π := by
  rcases h : Equiv.Perm.decomposeFin π with ⟨a, σ⟩
  have hdec : Equiv.Perm.decomposeFin.symm (a, σ) = π := by
    rw [← h, Equiv.Perm.decomposeFin.symm_apply_apply]
  have ha : a = 0 := by
    have hval := congrArg (fun f : Equiv.Perm (Fin (n + 1)) ↦ f 0) hdec
    simpa [h0] using hval
  subst ha
  exact ⟨σ, hdec⟩

/-- Adjacent-transposition cycle `shiftPerm j`: sends `0 ↦ j`, `k.succ ↦ j.succAbove k`,
with sign `(-1)^j`. -/
private def shiftPerm {n : ℕ} : Fin (n + 1) → Equiv.Perm (Fin (n + 1)) :=
  Fin.induction (1 : Equiv.Perm (Fin (n + 1))) fun j acc ↦ Equiv.swap j.castSucc j.succ * acc

private theorem shiftPerm_zero {n : ℕ} (j : Fin (n + 1)) : shiftPerm j 0 = j := by
  induction j using Fin.induction with
  | zero => simp [shiftPerm]
  | succ j ih =>
    simp only [shiftPerm, Fin.induction_succ, Equiv.Perm.mul_apply]
    change Equiv.swap j.castSucc j.succ (shiftPerm j.castSucc 0) = j.succ
    rw [ih, Equiv.swap_apply_left]

private theorem shiftPerm_succ {n : ℕ} (j : Fin (n + 1)) (k : Fin n) :
    shiftPerm j k.succ = j.succAbove k := by
  induction j using Fin.induction with
  | zero => simp [shiftPerm]
  | succ j ih =>
    simp only [shiftPerm, Fin.induction_succ, Equiv.Perm.mul_apply]
    change Equiv.swap j.castSucc j.succ (shiftPerm j.castSucc k.succ) = j.succ.succAbove k
    rw [ih]
    by_cases hlt : k.val < j.val
    · have h1 : j.castSucc.succAbove k = k.castSucc :=
        Fin.succAbove_of_castSucc_lt _ _ (Fin.mk_lt_mk.mpr hlt)
      have h2 : j.succ.succAbove k = k.castSucc :=
        Fin.succAbove_of_castSucc_lt _ _ (Fin.mk_lt_mk.mpr (by omega))
      rw [h1, h2,
        Equiv.swap_apply_of_ne_of_ne
          (by intro h; have hv := congrArg Fin.val h; simp at hv; omega)
          (by intro h; have hv := congrArg Fin.val h; simp at hv; omega)]
    · by_cases heq : k.val = j.val
      · have h1 : j.castSucc.succAbove k = k.succ :=
          Fin.succAbove_of_le_castSucc _ _ (Fin.mk_le_mk.mpr (by omega))
        have h2 : j.succ.succAbove k = k.castSucc :=
          Fin.succAbove_of_castSucc_lt _ _ (Fin.mk_lt_mk.mpr (by omega))
        have hkj : k = j := Fin.ext heq
        rw [h1, h2, hkj, Equiv.swap_apply_right]
      · have h1 : j.castSucc.succAbove k = k.succ :=
          Fin.succAbove_of_le_castSucc _ _ (Fin.mk_le_mk.mpr (by omega))
        have h2 : j.succ.succAbove k = k.succ :=
          Fin.succAbove_of_le_castSucc _ _ (Fin.mk_le_mk.mpr (by omega))
        rw [h1, h2,
          Equiv.swap_apply_of_ne_of_ne
            (by intro h; have hv := congrArg Fin.val h; simp at hv; omega)
            (by intro h; have hv := congrArg Fin.val h; simp at hv; omega)]

private theorem sign_shiftPerm {n : ℕ} (j : Fin (n + 1)) :
    (Equiv.Perm.sign (shiftPerm j) : ℂ) = (-1 : ℂ) ^ j.val := by
  induction j using Fin.induction with
  | zero => simp [shiftPerm]
  | succ j ih =>
    simp only [shiftPerm, Fin.induction_succ, map_mul, Units.val_mul, Int.cast_mul]
    have hne : j.castSucc ≠ j.succ := by
      intro h; have := congrArg Fin.val h; simp at this
    rw [Equiv.Perm.sign_swap hne]
    simp only [Units.val_neg, Units.val_one, Int.cast_neg, Int.cast_one]
    change (-1 : ℂ) * (Equiv.Perm.sign (shiftPerm j.castSucc) : ℂ) = (-1 : ℂ) ^ (j.val + 1)
    rw [ih, Fin.val_castSucc, pow_succ']

/-- Helper permutation placing `0 ↦ 0`, `1 ↦ j.succ`, and `k + 2 ↦ (j.succAbove (τ k)).succ`. -/
private def laplaceBasePerm {m : ℕ} (j : Fin (2 * m + 1)) (τ : Equiv.Perm (Fin (2 * m))) :
    Equiv.Perm (Fin (2 * (m + 1))) :=
  liftSucc (shiftPerm j * liftSucc τ)

private theorem laplaceBasePerm_zero {m : ℕ} (j : Fin (2 * m + 1)) (τ : Equiv.Perm (Fin (2 * m))) :
    laplaceBasePerm j τ 0 = 0 :=
  liftSucc_zero _

private theorem laplaceBasePerm_one {m : ℕ} (j : Fin (2 * m + 1)) (τ : Equiv.Perm (Fin (2 * m))) :
    laplaceBasePerm j τ 1 = j.succ := by
  have h1 : (1 : Fin (2 * (m + 1))) = Fin.succ 0 := by
    ext; simp [Nat.mod_eq_of_lt (show 1 < 2 * (m + 1) by omega)]
  rw [h1, laplaceBasePerm, liftSucc_succ, Equiv.Perm.mul_apply, liftSucc_zero, shiftPerm_zero]

private theorem laplaceBasePerm_add_two {m : ℕ} (j : Fin (2 * m + 1))
    (τ : Equiv.Perm (Fin (2 * m))) (k : Fin (2 * m)) :
    laplaceBasePerm j τ ⟨k.val + 2, by omega⟩ = skipZeroAndSucc j (τ k) := by
  have hk : (⟨k.val + 2, by omega⟩ : Fin (2 * (m + 1))) = (k.succ).succ := by ext; simp
  rw [hk, laplaceBasePerm, liftSucc_succ, Equiv.Perm.mul_apply, liftSucc_succ, shiftPerm_succ,
    skipZeroAndSucc_apply]

private theorem sign_laplaceBasePerm {m : ℕ} (j : Fin (2 * m + 1)) (τ : Equiv.Perm (Fin (2 * m))) :
    (Equiv.Perm.sign (laplaceBasePerm j τ) : ℂ) =
      (-1 : ℂ) ^ j.val * (Equiv.Perm.sign τ : ℂ) := by
  rw [laplaceBasePerm, sign_liftSucc, map_mul, sign_liftSucc, Units.val_mul, Int.cast_mul,
    sign_shiftPerm]

private theorem val_one_fin_two_mul_succ (m : ℕ) : (1 : Fin (2 * (m + 1))).val = 1 := by
  change 1 % (2 * (m + 1)) = 1
  exact Nat.mod_eq_of_lt (by omega)

/-- Helper permutation moving slot `(r₀, b₀)` to slot `(0, false)`. -/
private def swapPairPerm {m : ℕ} (r₀ : Fin (m + 1)) (b₀ : Bool) :
    Equiv.Perm (Fin (2 * (m + 1))) :=
  let pairSwap : Equiv.Perm (Fin (2 * (m + 1))) :=
    if r₀.val = 0 then 1
    else Equiv.swap (0 : Fin (2 * (m + 1))) ⟨2 * r₀.val, by omega⟩ *
      Equiv.swap (1 : Fin (2 * (m + 1))) ⟨2 * r₀.val + 1, by omega⟩
  let bitFlip : Equiv.Perm (Fin (2 * (m + 1))) :=
    if b₀ then Equiv.swap (0 : Fin (2 * (m + 1))) (1 : Fin (2 * (m + 1))) else 1
  bitFlip * pairSwap

private theorem sign_swapPairPerm {m : ℕ} (r₀ : Fin (m + 1)) (b₀ : Bool) :
    (Equiv.Perm.sign (swapPairPerm r₀ b₀) : ℂ) = if b₀ then -1 else 1 := by
  unfold swapPairPerm
  have h1val := val_one_fin_two_mul_succ m
  have hps : Equiv.Perm.sign (if r₀.val = 0 then (1 : Equiv.Perm (Fin (2 * (m + 1))))
      else Equiv.swap (0 : Fin (2 * (m + 1))) ⟨2 * r₀.val, by omega⟩ *
        Equiv.swap (1 : Fin (2 * (m + 1))) ⟨2 * r₀.val + 1, by omega⟩) = 1 := by
    split_ifs with hr
    · simp
    · have hne0 : (0 : Fin (2 * (m + 1))) ≠ ⟨2 * r₀.val, by omega⟩ := by
        intro h; have hv := congrArg Fin.val h; change 0 = 2 * r₀.val at hv; omega
      have hne1 : (1 : Fin (2 * (m + 1))) ≠ ⟨2 * r₀.val + 1, by omega⟩ := by
        intro h; have hv := congrArg Fin.val h; rw [h1val] at hv; dsimp at hv; omega
      rw [map_mul, Equiv.Perm.sign_swap hne0, Equiv.Perm.sign_swap hne1]
      simp
  rw [map_mul, hps, mul_one]
  cases b₀
  · simp
  · have h01 : (0 : Fin (2 * (m + 1))) ≠ 1 := by
      intro h; have hv := congrArg Fin.val h; rw [h1val] at hv; simp at hv
    simp [Equiv.Perm.sign_swap h01]

private theorem swapPairPerm_apply_even {m : ℕ} (r₀ : Fin (m + 1)) (b₀ : Bool) :
    swapPairPerm r₀ b₀ ⟨2 * r₀.val, by omega⟩ = if b₀ then (1 : Fin (2 * (m + 1))) else 0 := by
  unfold swapPairPerm
  have h1val := val_one_fin_two_mul_succ m
  simp only [Equiv.Perm.mul_apply]
  have h1 : (if r₀.val = 0 then (1 : Equiv.Perm (Fin (2 * (m + 1))))
      else Equiv.swap (0 : Fin (2 * (m + 1))) ⟨2 * r₀.val, by omega⟩ *
        Equiv.swap (1 : Fin (2 * (m + 1))) ⟨2 * r₀.val + 1, by omega⟩)
      ⟨2 * r₀.val, by omega⟩ = 0 := by
    split_ifs with hr
    · ext; simp [hr]
    · simp only [Equiv.Perm.mul_apply]
      have hne1 : (⟨2 * r₀.val, by omega⟩ : Fin (2 * (m + 1))) ≠ 1 := by
        intro h; have hv := congrArg Fin.val h; rw [h1val] at hv; dsimp at hv; omega
      have hne2 : (⟨2 * r₀.val, by omega⟩ : Fin (2 * (m + 1))) ≠ ⟨2 * r₀.val + 1, by omega⟩ := by
        intro h; have hv := congrArg Fin.val h; dsimp at hv; omega
      rw [Equiv.swap_apply_of_ne_of_ne hne1 hne2, Equiv.swap_apply_right]
  rw [h1]
  cases b₀ <;> simp

private theorem swapPairPerm_apply_odd {m : ℕ} (r₀ : Fin (m + 1)) (b₀ : Bool) :
    swapPairPerm r₀ b₀ ⟨2 * r₀.val + 1, by omega⟩ = if b₀ then 0 else (1 : Fin (2 * (m + 1))) := by
  unfold swapPairPerm
  have h1val := val_one_fin_two_mul_succ m
  simp only [Equiv.Perm.mul_apply]
  have h1 : (if r₀.val = 0 then (1 : Equiv.Perm (Fin (2 * (m + 1))))
      else Equiv.swap (0 : Fin (2 * (m + 1))) ⟨2 * r₀.val, by omega⟩ *
        Equiv.swap (1 : Fin (2 * (m + 1))) ⟨2 * r₀.val + 1, by omega⟩) ⟨2 * r₀.val + 1, by omega⟩ =
      (1 : Fin (2 * (m + 1))) := by
    split_ifs with hr
    · ext; rw [h1val]; dsimp; omega
    · simp only [Equiv.Perm.mul_apply, Equiv.swap_apply_right]
      have hne0 : (1 : Fin (2 * (m + 1))) ≠ 0 := by
        intro h; have hv := congrArg Fin.val h; rw [h1val] at hv; simp at hv
      have hne2 : (1 : Fin (2 * (m + 1))) ≠ ⟨2 * r₀.val, by omega⟩ := by
        intro h; have hv := congrArg Fin.val h; rw [h1val] at hv; dsimp at hv; omega
      rw [Equiv.swap_apply_of_ne_of_ne hne0 hne2]
  rw [h1]
  cases b₀ <;> simp

/-- **Laplace expansion of the Pfaffian** along row `0` for any skew-symmetric $A$ ($A^T = -A$):
$$\mathrm{Pf}(A) = \sum_{j=0}^{2m} (-1)^j A_{0, j+1} \, \mathrm{Pf}(A_{\{0, j+1\}^c}).$$ -/
theorem pfaffian_laplace {m : ℕ} {A : Matrix (Fin (2 * (m + 1))) (Fin (2 * (m + 1))) ℂ}
    (hskew : Aᵀ = -A) :
    pfaffian A = ∑ j : Fin (2 * m + 1),
      (-1 : ℂ) ^ j.val * A 0 j.succ *
        pfaffian (A.submatrix (skipZeroAndSucc j) (skipZeroAndSucc j)) := by
  have h1val := val_one_fin_two_mul_succ m
  let toPerm : (Fin (m + 1) × Bool) × (Fin (2 * m + 1) × Equiv.Perm (Fin (2 * m))) →
      Equiv.Perm (Fin (2 * (m + 1))) := fun ⟨⟨r₀, b₀⟩, ⟨j, τ⟩⟩ ↦
    laplaceBasePerm j τ * swapPairPerm r₀ b₀
  have hbij : Function.Bijective toPerm := by
    refine ⟨?_, ?_⟩
    · intro ⟨⟨r₁, b₁⟩, ⟨j₁, τ₁⟩⟩ ⟨⟨r₂, b₂⟩, ⟨j₂, τ₂⟩⟩ hEq
      have h0 : toPerm ⟨⟨r₁, b₁⟩, ⟨j₁, τ₁⟩⟩ ⟨2 * r₁.val + if b₁ then 1 else 0, by
            cases b₁ <;> dsimp <;> omega⟩ = 0 := by
        dsimp [toPerm]
        cases b₁
        · simp [swapPairPerm_apply_even, laplaceBasePerm_zero]
        · simp [swapPairPerm_apply_odd, laplaceBasePerm_zero]
      have h0' : toPerm ⟨⟨r₂, b₂⟩, ⟨j₂, τ₂⟩⟩ ⟨2 * r₂.val + if b₂ then 1 else 0, by
            cases b₂ <;> dsimp <;> omega⟩ = 0 := by
        dsimp [toPerm]
        cases b₂
        · simp [swapPairPerm_apply_even, laplaceBasePerm_zero]
        · simp [swapPairPerm_apply_odd, laplaceBasePerm_zero]
      rw [hEq] at h0
      have hinj := (toPerm ⟨⟨r₂, b₂⟩, ⟨j₂, τ₂⟩⟩).injective (h0.trans h0'.symm)
      have hval := congrArg Fin.val hinj
      have hr : r₁ = r₂ := by
        ext; cases b₁ <;> cases b₂ <;> simp at hval <;> omega
      have hb : b₁ = b₂ := by
        cases b₁ <;> cases b₂ <;> simp at hval ⊢ <;> omega
      subst hr; subst hb
      have hbase : laplaceBasePerm j₁ τ₁ = laplaceBasePerm j₂ τ₂ := mul_right_cancel hEq
      have hj : j₁ = j₂ := by
        have h1 := congrArg (fun π : Equiv.Perm (Fin (2 * (m + 1))) ↦ π 1) hbase
        rw [laplaceBasePerm_one, laplaceBasePerm_one] at h1
        exact Fin.succ_injective _ h1
      subst hj
      have hτ : τ₁ = τ₂ := by
        have h2 := liftSucc_injective hbase
        exact liftSucc_injective (mul_left_cancel h2)
      subst hτ
      rfl
    · intro σ
      let idx := σ.symm 0
      let r₀ : Fin (m + 1) := ⟨idx.val / 2, by omega⟩
      let b₀ : Bool := decide (idx.val % 2 = 1)
      let σ' : Equiv.Perm (Fin (2 * (m + 1))) := σ * (swapPairPerm r₀ b₀)⁻¹
      have hidx_eq : idx = ⟨2 * r₀.val + if b₀ then 1 else 0, by cases b₀ <;> dsimp <;> omega⟩ := by
        ext
        dsimp [r₀, b₀]
        by_cases h : idx.val % 2 = 1 <;> simp [h] <;> omega
      have hσ'0 : σ' 0 = 0 := by
        dsimp [σ']
        have hsw : swapPairPerm r₀ b₀ idx = 0 := by
          rw [hidx_eq]
          cases hb : b₀
          · simp [swapPairPerm_apply_even]
          · simp [swapPairPerm_apply_odd]
        have hinv : (swapPairPerm r₀ b₀).symm 0 = idx := by
          rw [← hsw, Equiv.symm_apply_apply]
        change σ ((swapPairPerm r₀ b₀).symm 0) = 0
        rw [hinv]
        exact Equiv.apply_symm_apply σ 0
      obtain ⟨π, hπ⟩ := exists_liftSucc_of_fix_zero hσ'0
      let j : Fin (2 * m + 1) := π 0
      have hfix0 : ((shiftPerm j)⁻¹ * π) 0 = 0 := by
        change (shiftPerm j).symm (π 0) = 0
        have : π 0 = shiftPerm j 0 := (shiftPerm_zero j).symm
        rw [this, Equiv.symm_apply_apply]
      obtain ⟨τ, hτ⟩ := exists_liftSucc_of_fix_zero hfix0
      have hσ'_eq : σ' = laplaceBasePerm j τ := by
        rw [laplaceBasePerm, ← hπ]
        congr 1
        rw [hτ, mul_inv_cancel_left]
      refine ⟨⟨⟨r₀, b₀⟩, ⟨j, τ⟩⟩, ?_⟩
      dsimp [toPerm]
      rw [← hσ'_eq]
      simp [σ']
  let ePerm := Equiv.ofBijective toPerm hbij
  rw [pfaffian_eq, ← Equiv.sum_comp ePerm]
  have hterm : ∀ (r₀ : Fin (m + 1)) (b₀ : Bool) (j : Fin (2 * m + 1))
      (τ : Equiv.Perm (Fin (2 * m))),
      (Equiv.Perm.sign (toPerm ⟨⟨r₀, b₀⟩, ⟨j, τ⟩⟩) : ℂ) *
        ∏ r : Fin (m + 1),
          A (toPerm ⟨⟨r₀, b₀⟩, ⟨j, τ⟩⟩ ⟨2 * r.val, by omega⟩)
            (toPerm ⟨⟨r₀, b₀⟩, ⟨j, τ⟩⟩ ⟨2 * r.val + 1, by omega⟩) =
      (-1 : ℂ) ^ j.val * A 0 j.succ *
        ((Equiv.Perm.sign τ : ℂ) *
          ∏ r : Fin m,
            A (skipZeroAndSucc j (τ ⟨2 * r.val, by omega⟩))
              (skipZeroAndSucc j (τ ⟨2 * r.val + 1, by omega⟩))) := by
    intro r₀ b₀ j τ
    have hsign : (Equiv.Perm.sign (toPerm ⟨⟨r₀, b₀⟩, ⟨j, τ⟩⟩) : ℂ) =
        (-1 : ℂ) ^ j.val * (Equiv.Perm.sign τ : ℂ) * (if b₀ then -1 else 1) := by
      dsimp [toPerm]
      rw [map_mul, Units.val_mul, Int.cast_mul, sign_laplaceBasePerm, sign_swapPairPerm]
    rw [hsign, ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ r₀)]
    have hslot0 :
        A (toPerm ⟨⟨r₀, b₀⟩, ⟨j, τ⟩⟩ ⟨2 * r₀.val, by omega⟩)
          (toPerm ⟨⟨r₀, b₀⟩, ⟨j, τ⟩⟩ ⟨2 * r₀.val + 1, by omega⟩) =
        (if b₀ then -1 else 1) * A 0 j.succ := by
      dsimp [toPerm]
      rw [swapPairPerm_apply_even, swapPairPerm_apply_odd]
      cases b₀
      · simp [laplaceBasePerm_zero, laplaceBasePerm_one]
      · simp only [↓reduceIte, laplaceBasePerm_zero, laplaceBasePerm_one, neg_one_mul]
        have h := congrFun (congrFun hskew 0) j.succ
        simpa [Matrix.transpose_apply, Matrix.neg_apply] using h
    let pairMap : Fin m → Fin (m + 1) := fun r ↦
      if r₀.val = 0 then r.succ
      else if r.succ = r₀ then 0 else r.succ
    have hrest :
        ∏ r ∈ Finset.univ.erase r₀,
          A (toPerm ⟨⟨r₀, b₀⟩, ⟨j, τ⟩⟩ ⟨2 * r.val, by omega⟩)
            (toPerm ⟨⟨r₀, b₀⟩, ⟨j, τ⟩⟩ ⟨2 * r.val + 1, by omega⟩) =
        ∏ r : Fin m,
          A (skipZeroAndSucc j (τ ⟨2 * r.val, by omega⟩))
            (skipZeroAndSucc j (τ ⟨2 * r.val + 1, by omega⟩)) := by
      refine (Finset.prod_bij (fun (r : Fin m) _ ↦ pairMap r) ?_ ?_ ?_ ?_).symm
      · intro r _
        rw [Finset.mem_erase]
        refine ⟨?_, Finset.mem_univ _⟩
        dsimp [pairMap]
        split_ifs with h0 h1
        · intro h; rw [← h] at h0; simp at h0
        · intro h; exact h0 (congrArg Fin.val h.symm)
        · exact h1
      · intro r₁ _ r₂ _ hEq
        dsimp [pairMap] at hEq
        split_ifs at hEq with h0 h1 h2
        · exact Fin.succ_injective _ hEq
        · exact Fin.succ_injective _ (h1.trans h2.symm)
        · exact (Fin.succ_ne_zero r₂ hEq.symm).elim
        · exact (Fin.succ_ne_zero r₁ hEq).elim
        · exact Fin.succ_injective _ hEq
      · intro s hs
        rw [Finset.mem_erase] at hs
        have hne := hs.1
        by_cases h0 : r₀.val = 0
        · have hs0 : s ≠ 0 := fun h ↦ hne (by ext; simp [h, h0])
          obtain ⟨r, rfl⟩ := Fin.eq_succ_of_ne_zero hs0
          exact ⟨r, Finset.mem_univ r, by simp [pairMap, h0]⟩
        · by_cases hs0 : s = 0
          · have hr0 : r₀ ≠ 0 := fun h ↦ h0 (congrArg Fin.val h)
            obtain ⟨r, hr⟩ := Fin.eq_succ_of_ne_zero hr0
            exact ⟨r, Finset.mem_univ r, by simp [pairMap, h0, hr.symm, hs0]⟩
          · obtain ⟨r, rfl⟩ := Fin.eq_succ_of_ne_zero hs0
            exact ⟨r, Finset.mem_univ r, by simp [pairMap, h0, hne]⟩
      · intro r _
        have hne01 : (0 : Fin (2 * (m + 1))) ≠ 1 := by
          intro h; have hv := congrArg Fin.val h; rw [h1val] at hv; simp at hv
        have heven : swapPairPerm r₀ b₀ ⟨2 * (pairMap r).val, by omega⟩ =
            ⟨2 * r.val + 2, by omega⟩ := by
          unfold swapPairPerm
          simp only [Equiv.Perm.mul_apply]
          have hstep1 : (if r₀.val = 0 then (1 : Equiv.Perm (Fin (2 * (m + 1))))
              else Equiv.swap (0 : Fin (2 * (m + 1))) ⟨2 * r₀.val, by omega⟩ *
                Equiv.swap (1 : Fin (2 * (m + 1))) ⟨2 * r₀.val + 1, by omega⟩)
                ⟨2 * (pairMap r).val, by omega⟩ = ⟨2 * r.val + 2, by omega⟩ := by
            dsimp [pairMap]
            split_ifs with h0 h1
            · ext; simp; omega
            · subst h1
              have harg : (⟨2 * (0 : Fin (m + 1)).val, by omega⟩ : Fin (2 * (m + 1))) = 0 := by
                ext; simp
              rw [harg]
              simp only [Equiv.Perm.mul_apply]
              have hne2 : (0 : Fin (2 * (m + 1))) ≠ ⟨2 * r.succ.val + 1, by omega⟩ := by
                intro h; have hv := congrArg Fin.val h; change 0 = 2 * r.succ.val + 1 at hv; omega
              rw [Equiv.swap_apply_of_ne_of_ne hne01 hne2, Equiv.swap_apply_left]
              ext; simp; omega
            · simp only [Equiv.Perm.mul_apply]
              have hne0 : (⟨2 * r.succ.val, by omega⟩ : Fin (2 * (m + 1))) ≠ 0 := by
                intro h; have hv := congrArg Fin.val h; change 2 * r.succ.val = 0 at hv
                simp only [Fin.val_succ] at hv; omega
              have hne1 : (⟨2 * r.succ.val, by omega⟩ : Fin (2 * (m + 1))) ≠ 1 := by
                intro h; have hv := congrArg Fin.val h; rw [h1val] at hv
                change 2 * r.succ.val = 1 at hv; omega
              have hne2 : (⟨2 * r.succ.val, by omega⟩ : Fin (2 * (m + 1))) ≠
                  ⟨2 * r₀.val + 1, by omega⟩ := by
                intro h; have hv := congrArg Fin.val h
                change 2 * r.succ.val = 2 * r₀.val + 1 at hv; omega
              have hne3 : (⟨2 * r.succ.val, by omega⟩ : Fin (2 * (m + 1))) ≠
                  ⟨2 * r₀.val, by omega⟩ := by
                intro h; have hv := congrArg Fin.val h
                change 2 * r.succ.val = 2 * r₀.val at hv
                exact h1 (Fin.ext (by omega))
              rw [Equiv.swap_apply_of_ne_of_ne hne1 hne2, Equiv.swap_apply_of_ne_of_ne hne0 hne3]
              ext; simp; omega
          rw [hstep1]
          cases b₀
          · simp
          · simp only [↓reduceIte]
            have hne0 : (⟨2 * r.val + 2, by omega⟩ : Fin (2 * (m + 1))) ≠ 0 := by
              intro h; have hv := congrArg Fin.val h; simp only [Fin.val_zero] at hv; omega
            have hne1 : (⟨2 * r.val + 2, by omega⟩ : Fin (2 * (m + 1))) ≠ 1 := by
              intro h; have hv := congrArg Fin.val h; rw [h1val] at hv; dsimp at hv; omega
            exact Equiv.swap_apply_of_ne_of_ne hne0 hne1
        have hodd : swapPairPerm r₀ b₀ ⟨2 * (pairMap r).val + 1, by omega⟩ =
            ⟨2 * r.val + 3, by omega⟩ := by
          unfold swapPairPerm
          simp only [Equiv.Perm.mul_apply]
          have hstep1 : (if r₀.val = 0 then (1 : Equiv.Perm (Fin (2 * (m + 1))))
              else Equiv.swap (0 : Fin (2 * (m + 1))) ⟨2 * r₀.val, by omega⟩ *
                Equiv.swap (1 : Fin (2 * (m + 1))) ⟨2 * r₀.val + 1, by omega⟩)
                ⟨2 * (pairMap r).val + 1, by omega⟩ = ⟨2 * r.val + 3, by omega⟩ := by
            dsimp [pairMap]
            split_ifs with h0 h1
            · ext; simp; omega
            · subst h1
              have harg : (⟨2 * (0 : Fin (m + 1)).val + 1, by omega⟩ : Fin (2 * (m + 1))) = 1 := by
                ext; rw [h1val]; simp
              rw [harg]
              simp only [Equiv.Perm.mul_apply, Equiv.swap_apply_left]
              have hne0 : (⟨2 * r.succ.val + 1, by omega⟩ : Fin (2 * (m + 1))) ≠ 0 := by
                intro h; have hv := congrArg Fin.val h; simp only [Fin.val_zero] at hv; omega
              have hne2 : (⟨2 * r.succ.val + 1, by omega⟩ : Fin (2 * (m + 1))) ≠
                  ⟨2 * r.succ.val, by omega⟩ := by
                intro h; have hv := congrArg Fin.val h; dsimp at hv; omega
              rw [Equiv.swap_apply_of_ne_of_ne hne0 hne2]
              ext; simp; omega
            · simp only [Equiv.Perm.mul_apply]
              have hne0 : (⟨2 * r.succ.val + 1, by omega⟩ : Fin (2 * (m + 1))) ≠ 0 := by
                intro h; have hv := congrArg Fin.val h
                change 2 * r.succ.val + 1 = 0 at hv; omega
              have hne1 : (⟨2 * r.succ.val + 1, by omega⟩ : Fin (2 * (m + 1))) ≠ 1 := by
                intro h; have hv := congrArg Fin.val h; rw [h1val] at hv
                change 2 * r.succ.val + 1 = 1 at hv; simp only [Fin.val_succ] at hv; omega
              have hne2 : (⟨2 * r.succ.val + 1, by omega⟩ : Fin (2 * (m + 1))) ≠
                  ⟨2 * r₀.val + 1, by omega⟩ := by
                intro h; have hv := congrArg Fin.val h
                change 2 * r.succ.val + 1 = 2 * r₀.val + 1 at hv
                exact h1 (Fin.ext (by omega))
              have hne3 : (⟨2 * r.succ.val + 1, by omega⟩ : Fin (2 * (m + 1))) ≠
                  ⟨2 * r₀.val, by omega⟩ := by
                intro h; have hv := congrArg Fin.val h
                change 2 * r.succ.val + 1 = 2 * r₀.val at hv; omega
              rw [Equiv.swap_apply_of_ne_of_ne hne1 hne2, Equiv.swap_apply_of_ne_of_ne hne0 hne3]
              ext; simp; omega
          rw [hstep1]
          cases b₀
          · simp
          · simp only [↓reduceIte]
            have hne0 : (⟨2 * r.val + 3, by omega⟩ : Fin (2 * (m + 1))) ≠ 0 := by
              intro h; have hv := congrArg Fin.val h; simp only [Fin.val_zero] at hv; omega
            have hne1 : (⟨2 * r.val + 3, by omega⟩ : Fin (2 * (m + 1))) ≠ 1 := by
              intro h; have hv := congrArg Fin.val h; rw [h1val] at hv; dsimp at hv; omega
            exact Equiv.swap_apply_of_ne_of_ne hne0 hne1
        dsimp [toPerm]
        rw [heven, hodd]
        have hL := laplaceBasePerm_add_two j τ ⟨2 * r.val, by omega⟩
        have hR := laplaceBasePerm_add_two j τ ⟨2 * r.val + 1, by omega⟩
        have hEqR : (⟨2 * r.val + 3, by omega⟩ : Fin (2 * (m + 1))) =
            ⟨(2 * r.val + 1) + 2, by omega⟩ := by ext; simp
        rw [hEqR, hL, hR]
    rw [hslot0, hrest]
    cases b₀ <;> simp <;> ring
  simp only [ePerm, Equiv.ofBijective_apply, Fintype.sum_prod_type]
  have hrewrite :
      ∑ r₀ : Fin (m + 1), ∑ b₀ : Bool, ∑ j : Fin (2 * m + 1), ∑ τ : Equiv.Perm (Fin (2 * m)),
        (Equiv.Perm.sign (toPerm ⟨⟨r₀, b₀⟩, ⟨j, τ⟩⟩) : ℂ) *
          ∏ r : Fin (m + 1),
            A (toPerm ⟨⟨r₀, b₀⟩, ⟨j, τ⟩⟩ ⟨2 * r.val, by omega⟩)
              (toPerm ⟨⟨r₀, b₀⟩, ⟨j, τ⟩⟩ ⟨2 * r.val + 1, by omega⟩) =
      ((2 * (m + 1) : ℕ) : ℂ) *
        ∑ j : Fin (2 * m + 1), (-1 : ℂ) ^ j.val * A 0 j.succ *
          ∑ τ : Equiv.Perm (Fin (2 * m)), (Equiv.Perm.sign τ : ℂ) *
            ∏ r : Fin m,
              A (skipZeroAndSucc j (τ ⟨2 * r.val, by omega⟩))
                (skipZeroAndSucc j (τ ⟨2 * r.val + 1, by omega⟩)) := by
    simp_rw [hterm, ← Finset.mul_sum]
    simp [Finset.sum_const, Fintype.card_fin]
    ring
  rw [hrewrite, ← mul_assoc]
  have hfac : ((2 ^ (m + 1) * (m + 1).factorial : ℕ) : ℂ)⁻¹ * ((2 * (m + 1) : ℕ) : ℂ) =
      ((2 ^ m * m.factorial : ℕ) : ℂ)⁻¹ := by
    have hnat : 2 ^ (m + 1) * (m + 1).factorial = (2 * (m + 1)) * (2 ^ m * m.factorial) := by
      rw [pow_succ, Nat.factorial_succ]; ring
    have hne1 : ((2 * (m + 1) : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hne2 : ((2 ^ m * m.factorial : ℕ) : ℂ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (mul_ne_zero (pow_ne_zero m (by decide)) (Nat.factorial_ne_zero m))
    rw [hnat, Nat.cast_mul]
    field_simp [hne1, hne2]
  rw [hfac, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [pfaffian_eq]
  simp only [Matrix.submatrix_apply]
  ring

theorem pfaffian_one {A : Matrix (Fin (2 * 1)) (Fin (2 * 1)) ℂ} (hskew : Aᵀ = -A) :
    pfaffian A = A 0 1 := by
  rw [pfaffian_laplace hskew]
  simp [pfaffian_zero]

/-- Explicit 4-index Pfaffian formula matching `main.tex` L959–962:
$\mathrm{Pf}(A) = A_{01} A_{23} - A_{02} A_{13} + A_{03} A_{12}$. -/
theorem pfaffian_two {A : Matrix (Fin (2 * 2)) (Fin (2 * 2)) ℂ} (hskew : Aᵀ = -A) :
    pfaffian A = A 0 1 * A 2 3 - A 0 2 * A 1 3 + A 0 3 * A 1 2 := by
  rw [pfaffian_laplace hskew]
  have hsub : ∀ j : Fin 3,
      (A.submatrix (skipZeroAndSucc j) (skipZeroAndSucc j))ᵀ =
        -(A.submatrix (skipZeroAndSucc j) (skipZeroAndSucc j)) := by
    intro j; ext a b
    have h := congrFun (congrFun hskew (skipZeroAndSucc j a)) (skipZeroAndSucc j b)
    simpa [Matrix.transpose_apply, Matrix.submatrix_apply] using h
  rw [Fin.sum_univ_three, pfaffian_one (hsub 0), pfaffian_one (hsub 1), pfaffian_one (hsub 2)]
  simp only [Fin.val_zero, pow_zero, one_mul, Fin.val_one, pow_one, neg_mul, Fin.val_two,
    even_two, Even.neg_pow, one_pow, Matrix.submatrix_apply, skipZeroAndSucc_apply]
  have h01 : (0 : Fin 3).succ = 1 := rfl
  have h12 : (1 : Fin 3).succ = 2 := rfl
  have h23 : (2 : Fin 3).succ = 3 := rfl
  have ha0 : ((0 : Fin 3).succAbove 0).succ = 2 := by decide
  have ha1 : ((0 : Fin 3).succAbove 1).succ = 3 := by decide
  have hb0 : ((1 : Fin 3).succAbove 0).succ = 1 := by decide
  have hb1 : ((1 : Fin 3).succAbove 1).succ = 3 := by decide
  have hc0 : ((2 : Fin 3).succAbove 0).succ = 1 := by decide
  have hc1 : ((2 : Fin 3).succAbove 1).succ = 2 := by decide
  rw [h01, h12, h23, ha0, ha1, hb0, hb1, hc0, hc1]
  ring

/-- Skew-symmetric $2m \times 2m$ matrix with $2 \times 2$ diagonal blocks
$\begin{pmatrix} 0 & \mu_r \\ -\mu_r & 0 \end{pmatrix}$. -/
def skewBlockDiag2 {m : ℕ} (μ : Fin m → ℂ) : Matrix (Fin (2 * m)) (Fin (2 * m)) ℂ :=
  Matrix.of fun a b ↦
    if a.val / 2 = b.val / 2 then
      if a.val % 2 = 0 ∧ b.val % 2 = 1 then μ ⟨a.val / 2, by omega⟩
      else if a.val % 2 = 1 ∧ b.val % 2 = 0 then -μ ⟨a.val / 2, by omega⟩
      else 0
    else 0

theorem skewBlockDiag2_apply {m : ℕ} (μ : Fin m → ℂ) (a b : Fin (2 * m)) :
    skewBlockDiag2 μ a b =
      if a.val / 2 = b.val / 2 then
        if a.val % 2 = 0 ∧ b.val % 2 = 1 then μ ⟨a.val / 2, by omega⟩
        else if a.val % 2 = 1 ∧ b.val % 2 = 0 then -μ ⟨a.val / 2, by omega⟩
        else 0
      else 0 := by
  simp [skewBlockDiag2]

theorem skewBlockDiag2_skew {m : ℕ} (μ : Fin m → ℂ) :
    (skewBlockDiag2 μ)ᵀ = -skewBlockDiag2 μ := by
  ext a b
  simp only [Matrix.transpose_apply, Matrix.neg_apply, skewBlockDiag2, Matrix.of_apply]
  by_cases hd : b.val / 2 = a.val / 2
  · simp only [hd, ↓reduceIte]
    have ha : a.val % 2 = 0 ∨ a.val % 2 = 1 := by omega
    have hb : b.val % 2 = 0 ∨ b.val % 2 = 1 := by omega
    rcases ha with ha0 | ha1 <;> rcases hb with hb0 | hb1
    · simp only [ha0, hb0, zero_ne_one, and_false, false_and, ↓reduceIte, neg_zero]
    · simp only [ha0, hb1, zero_ne_one, one_ne_zero, and_self, ↓reduceIte]
    · simp only [ha1, hb0, zero_ne_one, one_ne_zero, and_self, ↓reduceIte, neg_neg]
    · simp only [ha1, hb1, one_ne_zero, and_false, false_and, ↓reduceIte, neg_zero]
  · have hd' : a.val / 2 ≠ b.val / 2 := Ne.symm hd
    simp only [hd, hd', ↓reduceIte, neg_zero]

theorem pfaffian_skewBlockDiag2 {m : ℕ} (μ : Fin m → ℂ) :
    pfaffian (skewBlockDiag2 μ) = ∏ r : Fin m, μ r := by
  induction m with
  | zero =>
    simp [pfaffian_zero]
  | succ m ih =>
    rw [pfaffian_laplace (skewBlockDiag2_skew μ)]
    rw [Finset.sum_eq_single (0 : Fin (2 * m + 1))]
    · have h01 : skewBlockDiag2 μ 0 (0 : Fin (2 * m + 1)).succ = μ 0 := by
        have h1val := val_one_fin_two_mul_succ m
        have hsucc : (0 : Fin (2 * m + 1)).succ = (1 : Fin (2 * (m + 1))) := by
          ext; rw [h1val]; rfl
        rw [hsucc, skewBlockDiag2_apply]
        simp only [Fin.val_zero, h1val, Nat.zero_div, Nat.zero_mod, Nat.one_mod, and_self,
          ↓reduceIte]
        rfl
      have hsub : (skewBlockDiag2 μ).submatrix (skipZeroAndSucc 0) (skipZeroAndSucc 0) =
          skewBlockDiag2 (fun r : Fin m ↦ μ r.succ) := by
        ext a b
        simp only [Matrix.submatrix_apply, skipZeroAndSucc_apply, skewBlockDiag2_apply]
        have ha : ((0 : Fin (2 * m + 1)).succAbove a).succ.val = a.val + 2 := by
          simp [Fin.succAbove]
        have hb : ((0 : Fin (2 * m + 1)).succAbove b).succ.val = b.val + 2 := by
          simp [Fin.succAbove]
        simp only [ha, hb]
        have hdiv : (a.val + 2) / 2 = (b.val + 2) / 2 ↔ a.val / 2 = b.val / 2 := by omega
        have hm1 : (a.val + 2) % 2 = a.val % 2 := by omega
        have hm2 : (b.val + 2) % 2 = b.val % 2 := by omega
        have hf : (⟨(a.val + 2) / 2, by omega⟩ : Fin (m + 1)) =
            (⟨a.val / 2, by omega⟩ : Fin m).succ := by ext; simp
        simp only [hdiv, hm1, hm2, hf]
      rw [h01, hsub, ih, Fin.prod_univ_succ]
      simp
    · intro j _ hj0
      have hjpos : 1 ≤ j.val := Nat.pos_of_ne_zero fun h ↦ hj0 (Fin.ext h)
      have hentry : skewBlockDiag2 μ 0 j.succ = 0 := by
        have hne : (0 : ℕ) ≠ (j.val + 1) / 2 := by omega
        simp [skewBlockDiag2_apply, hne]
      simp [hentry]
    · intro h0; exact (h0 (Finset.mem_univ 0)).elim

/-- Two-point Majorana expectation matrix
$A(\phi, p)_{i, j} = \langle\phi|\gamma_{p_i}\gamma_{p_j}|\phi\rangle$
(with zero diagonal) for a $2m$-tuple $p : \mathrm{Fin}(2m) \to \mathrm{Fin}(2n)$. -/
noncomputable def majoranaTwoPointMatrix {n m : ℕ} (φ : Cslib.Quantum.Qubits n)
    (p : Fin (2 * m) → Fin (2 * n)) : Matrix (Fin (2 * m)) (Fin (2 * m)) ℂ :=
  Matrix.of fun i j ↦
    if i = j then 0
    else inner ℂ φ ((majoranaOp (p i) * majoranaOp (p j)).toEuclideanLin φ)

theorem majoranaTwoPointMatrix_apply {n m : ℕ} (φ : Cslib.Quantum.Qubits n)
    (p : Fin (2 * m) → Fin (2 * n)) (i j : Fin (2 * m)) :
    majoranaTwoPointMatrix φ p i j =
      if i = j then 0
      else inner ℂ φ ((majoranaOp (p i) * majoranaOp (p j)).toEuclideanLin φ) := by
  simp [majoranaTwoPointMatrix]

/-- **Free fermion state (`main.tex` L944–956)**:
an $n$-qubit unit vector $|\phi\rangle$ obeying fermionic Wick's theorem Eq. (947) for every
strictly increasing tuple of Majorana operators $p_1 < p_2 < \dots < p_k$:
- for odd $k$, $\langle\phi|\gamma_{p_1}\cdots\gamma_{p_k}|\phi\rangle = 0$;
- for even $k = 2m$, $\langle\phi|\gamma_{p_1}\cdots\gamma_{p_{2m}}|\phi\rangle =
  \mathrm{Pf}((\langle\phi|\gamma_{p_i}\gamma_{p_j}|\phi\rangle)_{i,j})$. -/
def IsFreeFermionState {n : ℕ} (φ : Cslib.Quantum.Qubits n) : Prop :=
  ‖φ‖ = 1 ∧
  (∀ (k : ℕ) (p : Fin (2 * k + 1) ↪o Fin (2 * n)),
    inner ℂ φ ((majoranaProd (List.ofFn p)).toEuclideanLin φ) = 0) ∧
  (∀ (m : ℕ) (p : Fin (2 * m) ↪o Fin (2 * n)),
    inner ℂ φ ((majoranaProd (List.ofFn p)).toEuclideanLin φ) =
      pfaffian (majoranaTwoPointMatrix φ p))

theorem isFreeFermionState_iff {n : ℕ} {φ : Cslib.Quantum.Qubits n} :
    IsFreeFermionState φ ↔
      ‖φ‖ = 1 ∧
      (∀ (k : ℕ) (p : Fin (2 * k + 1) ↪o Fin (2 * n)),
        inner ℂ φ ((majoranaProd (List.ofFn p)).toEuclideanLin φ) = 0) ∧
      (∀ (m : ℕ) (p : Fin (2 * m) ↪o Fin (2 * n)),
        inner ℂ φ ((majoranaProd (List.ofFn p)).toEuclideanLin φ) =
          pfaffian (majoranaTwoPointMatrix φ p)) := by
  simp [IsFreeFermionState]

/-- A state has definite fermion parity if it is supported solely on even-weight bit strings or
solely on odd-weight bit strings (`parityOp n *ᵥ φ = ± φ`). -/
def HasDefiniteParity {n : ℕ} (φ : Cslib.Quantum.Qubits n) : Prop :=
  (∀ x : BitString n, hammingWeight x % 2 = 1 → φ.ofLp x = 0) ∨
  (∀ x : BitString n, hammingWeight x % 2 = 0 → φ.ofLp x = 0)

theorem hasDefiniteParity_iff {n : ℕ} {φ : Cslib.Quantum.Qubits n} :
    HasDefiniteParity φ ↔
      (∀ x : BitString n, hammingWeight x % 2 = 1 → φ.ofLp x = 0) ∨
      (∀ x : BitString n, hammingWeight x % 2 = 0 → φ.ofLp x = 0) := by
  simp [HasDefiniteParity]

theorem hasDefiniteParity_iff_parityOp_eigen {n : ℕ} {φ : Cslib.Quantum.Qubits n} :
    HasDefiniteParity φ ↔
      (parityOp n).toEuclideanLin φ = φ ∨ (parityOp n).toEuclideanLin φ = -φ := by
  have happly : ∀ x : BitString n,
      ((parityOp n).toEuclideanLin φ).ofLp x = (-1 : ℂ) ^ hammingWeight x * φ.ofLp x := by
    intro x
    change ∑ y : BitString n, parityOp n x y * φ.ofLp y = _
    rw [Finset.sum_eq_single x]
    · rw [parityOp_apply]; simp
    · intro y _ hyx; rw [parityOp_apply, ite_eq_right_iff.mpr fun h ↦ (hyx h.symm).elim, zero_mul]
    · intro hx; exact (hx (Finset.mem_univ x)).elim
  unfold HasDefiniteParity
  constructor
  · rintro (heven | hodd)
    · left; ext x; rw [happly x]
      by_cases h : hammingWeight x % 2 = 0
      · have hev : Even (hammingWeight x) := Nat.even_iff.mpr h
        rw [hev.neg_one_pow, one_mul]
      · have h1 : hammingWeight x % 2 = 1 := by omega
        rw [heven x h1, mul_zero]
    · right; ext x; rw [happly x]
      simp only [PiLp.neg_apply]
      by_cases h : hammingWeight x % 2 = 1
      · have hod : Odd (hammingWeight x) := Nat.odd_iff.mpr h
        rw [hod.neg_one_pow, neg_one_mul]
      · have h0 : hammingWeight x % 2 = 0 := by omega
        rw [hodd x h0, mul_zero, neg_zero]
  · rintro (hp | hm)
    · left; intro x hx
      have h1 := congrFun (congrArg WithLp.ofLp hp) x
      rw [happly x, (Nat.odd_iff.mpr hx).neg_one_pow, neg_one_mul] at h1
      have h2 : (2 : ℂ) * φ.ofLp x = 0 := by
        calc (2 : ℂ) * φ.ofLp x = φ.ofLp x + φ.ofLp x := by ring
          _ = φ.ofLp x + -(φ.ofLp x) := by conv_rhs => arg 2; rw [h1]
          _ = 0 := add_neg_cancel _
      exact (mul_eq_zero.mp h2).resolve_left two_ne_zero
    · right; intro x hx
      have h1 := congrFun (congrArg WithLp.ofLp hm) x
      simp only [PiLp.neg_apply] at h1
      rw [happly x, (Nat.even_iff.mpr hx).neg_one_pow, one_mul] at h1
      have h2 : (2 : ℂ) * φ.ofLp x = 0 := by
        calc (2 : ℂ) * φ.ofLp x = φ.ofLp x + φ.ofLp x := by ring
          _ = φ.ofLp x + -(φ.ofLp x) := by conv_rhs => arg 2; rw [← h1]
          _ = 0 := add_neg_cancel _
      exact (mul_eq_zero.mp h2).resolve_left two_ne_zero

end PfaffianAndWick

end Papers.arxiv_2207_07044
