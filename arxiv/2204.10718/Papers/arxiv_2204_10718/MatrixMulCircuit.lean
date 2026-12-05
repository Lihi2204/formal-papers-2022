module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Radu Curticapean, "Determinants from
   homomorphisms", arXiv:2204.10718 (v1), https://arxiv.org/abs/2204.10718. Original paper
   copyright (c) 2022 Radu Curticapean, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5 of
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   author is implied. See README.md.
-/

public import Papers.arxiv_2204_10718.ArithmeticCircuit
public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.Data.Matrix.Mul

import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Matrix Multiplication Arithmetic Circuits and the Exponent $\omega(R)$

This module formalizes $n \times n$ matrix multiplication circuits over commutative rings,
including the naive $O(\log n)$-depth / $O(n^3)$-size parallel circuit family, the unconditional
$n^2$ gate lower bound over nontrivial commutative rings, Strassen's $O(n^{\log_2 7})$ recursive
block multiplication circuit family, and the matrix multiplication exponent
$\omega(R) \in [2, \log_2 7] \subset [2, 3)$, formalized under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2204_10718.ComputesMatMul`,
  `Papers.arxiv_2204_10718.naiveMatMulCircuit`,
  `Papers.arxiv_2204_10718.computesMatMul_naiveMatMulCircuit`,
  `Papers.arxiv_2204_10718.size_naiveMatMulCircuit_le`,
  `Papers.arxiv_2204_10718.depth_naiveMatMulCircuit_le`: naive parallel $n \times n$ matrix
  multiplication circuits of gate size $\le 2n^3$ and depth $\le \lceil \log_2 n \rceil + 1$.
- `Papers.arxiv_2204_10718.card_sq_le_size_of_computesMatMul`: unconditional $n^2$ gate lower
  bound over nontrivial commutative rings for $n \ge 1$.
- `Papers.arxiv_2204_10718.strassenMatMulCircuit`,
  `Papers.arxiv_2204_10718.computesMatMul_strassenMatMulCircuit`,
  `Papers.arxiv_2204_10718.size_strassenMatMulCircuit_isBigO`: Strassen's recursive
  $O(n^{\log_2 7})$-size matrix multiplication circuit family over arbitrary commutative rings.
- `Papers.arxiv_2204_10718.IsMatMulExponent`,
  `Papers.arxiv_2204_10718.two_le_of_isMatMulExponent`,
  `Papers.arxiv_2204_10718.isMatMulExponent_three`,
  `Papers.arxiv_2204_10718.isMatMulExponent_strassen`,
  `Papers.arxiv_2204_10718.logb_two_seven_lt_three`,
  `Papers.arxiv_2204_10718.matrixMulExp`,
  `Papers.arxiv_2204_10718.two_le_matrixMulExp`,
  `Papers.arxiv_2204_10718.matrixMulExp_le_logb_two_seven`,
  `Papers.arxiv_2204_10718.matrixMulExp_lt_three`,
  `Papers.arxiv_2204_10718.exists_isMatMulExponent_lt_add`: achievable matrix multiplication
  exponents and the exponent $\omega(R) = \inf \{\tau \mid \mathrm{IsMatMulExponent}\, R\, \tau\}
  \in [2, \log_2 7] \subset [2, 3)$.

## Source correspondence

Corresponds to `simple-det.tex` (`arXiv:2204.10718v1`):

- Section 1 (Introduction, lines 115–120): the matrix multiplication exponent $\omega < 3$.
- Section 3 (`\label{sec:Algorithmic-applications}`, lines 386–446): $O(n^\omega)$ matrix
  multiplication circuits and $O(\log n)$-depth, $O(n^3)$-size parallel matrix multiplication.
-/

public section

namespace Papers.arxiv_2204_10718

/-! ### Matrix Multiplication Circuits and the $n^2$ Gate Lower Bound -/

/-- Predicate stating that an arithmetic circuit
$C : \mathrm{ArithCircuit}\, R\, (\mathrm{Fin}\, n \times \mathrm{Fin}\, n \oplus \mathrm{Fin}\, n
\times \mathrm{Fin}\, n)\, (\mathrm{Fin}\, n \times \mathrm{Fin}\, n)$ computes the $n \times n$
matrix product $A \cdot B$ for all $A, B \in \mathrm{Matrix}\, (\mathrm{Fin}\, n)\,
(\mathrm{Fin}\, n)\, R$. -/
@[expose] def ComputesMatMul {R : Type*} [CommRing R] {n : ℕ}
    (C : ArithCircuit R (Fin n × Fin n ⊕ Fin n × Fin n) (Fin n × Fin n)) : Prop :=
  ∀ A B : Matrix (Fin n) (Fin n) R,
    C.eval (Sum.elim (fun p ↦ A p.1 p.2) (fun p ↦ B p.1 p.2)) = fun p ↦ (A * B) p.1 p.2

/-- Definitional unfolding of `ComputesMatMul`. -/
lemma computesMatMul_def {R : Type*} [CommRing R] {n : ℕ}
    (C : ArithCircuit R (Fin n × Fin n ⊕ Fin n × Fin n) (Fin n × Fin n)) :
    ComputesMatMul C ↔
      ∀ A B : Matrix (Fin n) (Fin n) R,
        C.eval (Sum.elim (fun p ↦ A p.1 p.2) (fun p ↦ B p.1 p.2)) =
          fun p ↦ (A * B) p.1 p.2 := Iff.rfl

@[simp, grind =] lemma computesMatMul_iff {R : Type*} [CommRing R] {n : ℕ}
    {C : ArithCircuit R (Fin n × Fin n ⊕ Fin n × Fin n) (Fin n × Fin n)} :
    ComputesMatMul C ↔
      ∀ A B : Matrix (Fin n) (Fin n) R,
        C.eval (Sum.elim (fun p ↦ A p.1 p.2) (fun p ↦ B p.1 p.2)) =
          fun p ↦ (A * B) p.1 p.2 := Iff.rfl

/-- Naive $n \times n$ matrix multiplication circuit computing each entry $\sum_k A_{i,k} B_{k,j}$
via $n$ parallel multiplications followed by a balanced binary summation tree. -/
def naiveMatMulCircuit (R : Type*) [CommRing R] (n : ℕ) :
    ArithCircuit R (Fin n × Fin n ⊕ Fin n × Fin n) (Fin n × Fin n) :=
  (ArithCircuit.pi fun i : Fin n ↦
    (ArithCircuit.pi fun j : Fin n ↦
      (balancedSumCircuit R n).comp
        ((ArithCircuit.pi fun k : Fin n ↦
            ArithCircuit.mul2
              (ArithCircuit.inputScalar (Sum.inl (i, k)))
              (ArithCircuit.inputScalar (Sum.inr (k, j)))).mapOutput (fun k ↦ ⟨k, ()⟩))
      ).mapOutput (fun j ↦ ⟨j, ()⟩)).mapOutput (fun p ↦ ⟨p.1, p.2⟩)

/-- `naiveMatMulCircuit R n` computes $n \times n$ matrix multiplication over $R$. -/
theorem computesMatMul_naiveMatMulCircuit (R : Type*) [CommRing R] (n : ℕ) :
    ComputesMatMul (naiveMatMulCircuit R n) := by
  intro A B
  ext ⟨i, j⟩
  simp [naiveMatMulCircuit, Matrix.mul_apply]

/-- `naiveMatMulCircuit R n` uses at most $2 n^3$ arithmetic gates. -/
theorem size_naiveMatMulCircuit_le (R : Type*) [CommRing R] (n : ℕ) :
    (naiveMatMulCircuit R n).size ≤ 2 * n ^ 3 := by
  have hentry : ∀ i j : Fin n,
      ((balancedSumCircuit R n).comp
        ((ArithCircuit.pi fun k : Fin n ↦
            ArithCircuit.mul2
              (ArithCircuit.inputScalar (R := R) (Sum.inl (i, k)))
              (ArithCircuit.inputScalar (Sum.inr (k, j)))).mapOutput (fun k ↦ ⟨k, ()⟩))).size ≤
        2 * n := by
    intro i j
    simp only [ArithCircuit.size_comp, ArithCircuit.size_mapOutput, ArithCircuit.size_pi,
      ArithCircuit.size_mul2, ArithCircuit.size_inputScalar, zero_add, Finset.sum_const,
      Finset.card_univ, Fintype.card_fin, smul_eq_mul, mul_one]
    have hs := size_balancedSumCircuit_le R n
    omega
  simp only [naiveMatMulCircuit, ArithCircuit.size_mapOutput, ArithCircuit.size_pi]
  calc
    (∑ i : Fin n, ∑ j : Fin n, _)
      ≤ ∑ _i : Fin n, ∑ _j : Fin n, 2 * n :=
        Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ hentry i j
    _ = 2 * n ^ 3 := by
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
        ring

/-- `naiveMatMulCircuit R n` has combinational depth at most $\mathrm{Nat.clog}\, 2\, n + 1$. -/
theorem depth_naiveMatMulCircuit_le (R : Type*) [CommRing R] (n : ℕ) :
    (naiveMatMulCircuit R n).depth ≤ Nat.clog 2 n + 1 := by
  have hmul : ∀ i j k : Fin n,
      (ArithCircuit.mul2
        (ArithCircuit.inputScalar (R := R) (Sum.inl (i, k)))
        (ArithCircuit.inputScalar (Sum.inr (k, j)))).depth ≤ 1 := by
    intro i j k
    simpa using ArithCircuit.depth_mul2_le
      (ArithCircuit.inputScalar (R := R) (Sum.inl (i, k)))
      (ArithCircuit.inputScalar (Sum.inr (k, j)))
  rw [naiveMatMulCircuit]
  refine le_trans (ArithCircuit.depth_mapOutput_le _ _)
    (le_trans (ArithCircuit.depth_pi_le _) (Finset.sup_le fun i _ ↦ ?_))
  refine le_trans (ArithCircuit.depth_mapOutput_le _ _)
    (le_trans (ArithCircuit.depth_pi_le _) (Finset.sup_le fun j _ ↦ ?_))
  refine le_trans (ArithCircuit.depth_comp_le _ _) ?_
  have hp : ((ArithCircuit.pi fun k : Fin n ↦
      ArithCircuit.mul2
        (ArithCircuit.inputScalar (R := R) (Sum.inl (i, k)))
        (ArithCircuit.inputScalar (Sum.inr (k, j)))).mapOutput (fun k ↦ ⟨k, ()⟩)).depth ≤ 1 :=
    le_trans (ArithCircuit.depth_mapOutput_le _ _)
      (le_trans (ArithCircuit.depth_pi_le _) (Finset.sup_le fun k _ ↦ hmul i j k))
  have hs := depth_balancedSumCircuit_le R n
  omega

private def singleEntryMat (R : Type*) [Zero R] [One R] {n : ℕ} (a b : Fin n) :
    Matrix (Fin n) (Fin n) R :=
  Matrix.of fun i j ↦ if i = a ∧ j = b then 1 else 0

@[simp] private lemma singleEntryMat_apply (R : Type*) [Zero R] [One R] {n : ℕ}
    (a b i j : Fin n) :
    singleEntryMat R a b i j = if i = a ∧ j = b then 1 else 0 := rfl

private lemma singleEntryMat_mul_apply (R : Type*) [CommRing R] {n : ℕ}
    (a b c d i j : Fin n) :
    (singleEntryMat R a b * singleEntryMat R c d) i j =
      if i = a ∧ b = c ∧ j = d then 1 else 0 := by
  rw [Matrix.mul_apply]
  have hterm : ∀ k : Fin n,
      singleEntryMat R a b i k * singleEntryMat R c d k j =
        if k = b then (if i = a ∧ b = c ∧ j = d then 1 else 0) else 0 := by
    intro k
    simp only [singleEntryMat_apply]
    by_cases hkb : k = b
    · subst hkb
      by_cases hia : i = a <;> by_cases hbc : k = c <;> by_cases hjd : j = d <;> simp [*]
    · simp [hkb]
  simp_rw [hterm]
  simp

/-- Unconditional $n^2$ gate lower bound: over any nontrivial commutative ring $R$ and $n \ge 1$,
every arithmetic circuit computing $n \times n$ matrix multiplication has at least $n^2$ gates. -/
theorem card_sq_le_size_of_computesMatMul {R : Type*} [CommRing R] [Nontrivial R] {n : ℕ}
    (hn : 1 ≤ n) {C : ArithCircuit R (Fin n × Fin n ⊕ Fin n × Fin n) (Fin n × Fin n)}
    (hC : ComputesMatMul C) : n ^ 2 ≤ C.size := by
  let k₀ : Fin n := ⟨0, by omega⟩
  have heval : ∀ (A B : Matrix (Fin n) (Fin n) R) (p : Fin n × Fin n),
      C.wireVal (Sum.elim (fun q ↦ A q.1 q.2) (fun q ↦ B q.1 q.2)) (C.outputs p) =
        (A * B) p.1 p.2 :=
    fun A B p ↦ congrFun (hC A B) p
  have hnot_const : ∀ (p : Fin n × Fin n) (c : R), C.outputs p ≠ .const c := by
    intro ⟨i, j⟩ c hc
    have h0 := heval 0 0 (i, j)
    have h1 := heval (singleEntryMat R i k₀) (singleEntryMat R k₀ j) (i, j)
    rw [hc, ArithCircuit.wireVal_const, zero_mul, Matrix.zero_apply] at h0
    rw [hc, ArithCircuit.wireVal_const, singleEntryMat_mul_apply] at h1
    simp only [and_self, ↓reduceIte] at h1
    exact zero_ne_one (h0.symm.trans h1)
  have hnot_inl : ∀ (p q : Fin n × Fin n), C.outputs p ≠ .input (Sum.inl q) := by
    intro ⟨i, j⟩ ⟨r, s⟩ hq
    have h := heval (singleEntryMat R r s) 0 (i, j)
    rw [hq, ArithCircuit.wireVal_input, mul_zero, Matrix.zero_apply] at h
    simp only [Sum.elim_inl, singleEntryMat_apply, and_self, ↓reduceIte] at h
    exact one_ne_zero h
  have hnot_inr : ∀ (p q : Fin n × Fin n), C.outputs p ≠ .input (Sum.inr q) := by
    intro ⟨i, j⟩ ⟨r, s⟩ hq
    have h := heval 0 (singleEntryMat R r s) (i, j)
    rw [hq, ArithCircuit.wireVal_input, zero_mul, Matrix.zero_apply] at h
    simp only [Sum.elim_inr, singleEntryMat_apply, and_self, ↓reduceIte] at h
    exact one_ne_zero h
  have hout_inj : Function.Injective C.outputs := by
    intro ⟨i₁, j₁⟩ ⟨i₂, j₂⟩ hp
    have h1 := heval (singleEntryMat R i₁ k₀) (singleEntryMat R k₀ j₁) (i₁, j₁)
    have h2 := heval (singleEntryMat R i₁ k₀) (singleEntryMat R k₀ j₁) (i₂, j₂)
    rw [hp] at h1
    have heq := h1.symm.trans h2
    rw [singleEntryMat_mul_apply, singleEntryMat_mul_apply] at heq
    simp only [and_self, ↓reduceIte, true_and] at heq
    split_ifs at heq with hij
    · exact Prod.ext hij.1.symm hij.2.symm
    · exact (one_ne_zero heq).elim
  let gateIdx : Fin n × Fin n → Fin C.size := fun p ↦
    match hw : C.outputs p with
    | .const c => (hnot_const p c hw).elim
    | .input (Sum.inl q) => (hnot_inl p q hw).elim
    | .input (Sum.inr q) => (hnot_inr p q hw).elim
    | .gate g => g
  have hgateIdx : ∀ p, C.outputs p = .gate (gateIdx p) := by
    intro p
    dsimp only [gateIdx]
    split
    · next c hw => exact (hnot_const p c hw).elim
    · next q hw => exact (hnot_inl p q hw).elim
    · next q hw => exact (hnot_inr p q hw).elim
    · next g hw => exact hw
  have hinj : Function.Injective gateIdx := by
    intro p₁ p₂ hg; apply hout_inj; rw [hgateIdx p₁, hgateIdx p₂, hg]
  have hcard := Fintype.card_le_of_injective gateIdx hinj
  simpa [Fintype.card_prod, Fintype.card_fin, sq] using hcard

/-! ### Strassen's $O(n^{\log_2 7})$ Matrix Multiplication Circuit Family -/

section Strassen

private def blockGrid {R α : Type*} (m : ℕ) (f : Fin m → Fin m → ArithCircuit R α Unit) :
    ArithCircuit R α (Fin m × Fin m) :=
  (ArithCircuit.pi fun i : Fin m ↦
    (ArithCircuit.pi fun j : Fin m ↦ f i j).mapOutput (fun j ↦ ⟨j, ()⟩)).mapOutput
    (fun p ↦ ⟨p.1, p.2⟩)

private lemma size_blockGrid {R α : Type*} (m : ℕ)
    (f : Fin m → Fin m → ArithCircuit R α Unit) (c : ℕ) (hc : ∀ i j, (f i j).size = c) :
    (blockGrid m f).size = c * m ^ 2 := by
  simp only [blockGrid, ArithCircuit.size_mapOutput, ArithCircuit.size_pi, hc, Finset.sum_const,
    Finset.card_univ, Fintype.card_fin, smul_eq_mul]
  ring

@[simp] private lemma eval_blockGrid {R α : Type*} [CommRing R] (m : ℕ)
    (f : Fin m → Fin m → ArithCircuit R α Unit) (x : α → R) (p : Fin m × Fin m) :
    (blockGrid m f).eval x p = (f p.1 p.2).eval x () := by
  simp [blockGrid]

private def blockVar {R α : Type*} (m : ℕ) (sel : Fin m × Fin m → α) :
    ArithCircuit R α (Fin m × Fin m) :=
  ArithCircuit.ofWires (fun p ↦ .input (sel p))

private def blockAdd {R α : Type*} (m : ℕ) (sel₁ sel₂ : Fin m × Fin m → α) :
    ArithCircuit R α (Fin m × Fin m) :=
  blockGrid m fun i j ↦
    ArithCircuit.add2 (ArithCircuit.inputScalar (sel₁ (i, j)))
      (ArithCircuit.inputScalar (sel₂ (i, j)))

private def blockSub {R α : Type*} (m : ℕ) (sel₁ sel₂ : Fin m × Fin m → α) :
    ArithCircuit R α (Fin m × Fin m) :=
  blockGrid m fun i j ↦
    ArithCircuit.sub2 (ArithCircuit.inputScalar (sel₁ (i, j)))
      (ArithCircuit.inputScalar (sel₂ (i, j)))

@[simp] private lemma size_blockVar {R α : Type*} (m : ℕ) (sel : Fin m × Fin m → α) :
    (blockVar (R := R) m sel).size = 0 := by simp [blockVar]

@[simp] private lemma size_blockAdd {R α : Type*} (m : ℕ) (sel₁ sel₂ : Fin m × Fin m → α) :
    (blockAdd (R := R) m sel₁ sel₂).size = m ^ 2 := by
  rw [blockAdd, size_blockGrid m _ 1 (fun _ _ ↦ by simp), one_mul]

@[simp] private lemma size_blockSub {R α : Type*} (m : ℕ) (sel₁ sel₂ : Fin m × Fin m → α) :
    (blockSub (R := R) m sel₁ sel₂).size = m ^ 2 := by
  rw [blockSub, size_blockGrid m _ 1 (fun _ _ ↦ by simp), one_mul]

@[simp] private lemma eval_blockVar {R α : Type*} [CommRing R] (m : ℕ) (sel : Fin m × Fin m → α)
    (x : α → R) (p : Fin m × Fin m) :
    (blockVar m sel).eval x p = x (sel p) := by simp [blockVar]

@[simp] private lemma eval_blockAdd {R α : Type*} [CommRing R] (m : ℕ)
    (sel₁ sel₂ : Fin m × Fin m → α) (x : α → R) (p : Fin m × Fin m) :
    (blockAdd m sel₁ sel₂).eval x p = x (sel₁ p) + x (sel₂ p) := by simp [blockAdd]

@[simp] private lemma eval_blockSub {R α : Type*} [CommRing R] (m : ℕ)
    (sel₁ sel₂ : Fin m × Fin m → α) (x : α → R) (p : Fin m × Fin m) :
    (blockSub m sel₁ sel₂).eval x p = x (sel₁ p) - x (sel₂ p) := by simp [blockSub]

private def castMatPair {m n : ℕ} (h : m = n) :
    Fin m × Fin m ⊕ Fin m × Fin m → Fin n × Fin n ⊕ Fin n × Fin n
  | Sum.inl (i, j) => Sum.inl (i.cast h, j.cast h)
  | Sum.inr (i, j) => Sum.inr (i.cast h, j.cast h)

private def strassenPost (R : Type*) (m : ℕ) :
    ArithCircuit R (Σ _ : Fin 7, Fin m × Fin m) (Fin (2 * m) × Fin (2 * m)) :=
  let mAt (r : Fin 7) (p : Fin m × Fin m) : Σ _ : Fin 7, Fin m × Fin m := ⟨r, p⟩
  let c11 : ArithCircuit R (Σ _ : Fin 7, Fin m × Fin m) (Fin m × Fin m) :=
    blockGrid m fun i j ↦
      ArithCircuit.add2
        (ArithCircuit.sub2
          (ArithCircuit.add2
            (ArithCircuit.inputScalar (mAt 0 (i, j)))
            (ArithCircuit.inputScalar (mAt 3 (i, j))))
          (ArithCircuit.inputScalar (mAt 4 (i, j))))
        (ArithCircuit.inputScalar (mAt 6 (i, j)))
  let c12 := blockAdd m (mAt 2) (mAt 4)
  let c21 := blockAdd m (mAt 1) (mAt 3)
  let c22 : ArithCircuit R (Σ _ : Fin 7, Fin m × Fin m) (Fin m × Fin m) :=
    blockGrid m fun i j ↦
      ArithCircuit.add2
        (ArithCircuit.add2
          (ArithCircuit.sub2
            (ArithCircuit.inputScalar (mAt 0 (i, j)))
            (ArithCircuit.inputScalar (mAt 1 (i, j))))
          (ArithCircuit.inputScalar (mAt 2 (i, j))))
        (ArithCircuit.inputScalar (mAt 5 (i, j)))
  ((c11.prod c12).prod (c21.prod c22)).mapOutput fun p ↦
    if hr : p.1.val < m then
      if hc : p.2.val < m then
        Sum.inl (Sum.inl (⟨p.1.val, hr⟩, ⟨p.2.val, hc⟩))
      else
        Sum.inl (Sum.inr (⟨p.1.val, hr⟩, ⟨p.2.val - m, by omega⟩))
    else
      if hc : p.2.val < m then
        Sum.inr (Sum.inl (⟨p.1.val - m, by omega⟩, ⟨p.2.val, hc⟩))
      else
        Sum.inr (Sum.inr (⟨p.1.val - m, by omega⟩, ⟨p.2.val - m, by omega⟩))

private lemma size_strassenPost (R : Type*) (m : ℕ) :
    (strassenPost R m).size = 8 * m ^ 2 := by
  rw [strassenPost]
  simp only [ArithCircuit.size_mapOutput, ArithCircuit.size_prod, size_blockAdd]
  rw [size_blockGrid m _ 3 (fun _ _ ↦ by simp), size_blockGrid m _ 3 (fun _ _ ↦ by simp)]
  ring

private def strassenBranch (R : Type*) (m : ℕ)
    (recC : ArithCircuit R (Fin m × Fin m ⊕ Fin m × Fin m) (Fin m × Fin m)) :
    Fin 7 → ArithCircuit R (Fin (2 * m) × Fin (2 * m) ⊕ Fin (2 * m) × Fin (2 * m))
      (Fin m × Fin m) :=
  let a11 (p : Fin m × Fin m) : Fin (2 * m) × Fin (2 * m) ⊕ Fin (2 * m) × Fin (2 * m) :=
    Sum.inl (⟨p.1.val, by omega⟩, ⟨p.2.val, by omega⟩)
  let a12 (p : Fin m × Fin m) : Fin (2 * m) × Fin (2 * m) ⊕ Fin (2 * m) × Fin (2 * m) :=
    Sum.inl (⟨p.1.val, by omega⟩, ⟨m + p.2.val, by omega⟩)
  let a21 (p : Fin m × Fin m) : Fin (2 * m) × Fin (2 * m) ⊕ Fin (2 * m) × Fin (2 * m) :=
    Sum.inl (⟨m + p.1.val, by omega⟩, ⟨p.2.val, by omega⟩)
  let a22 (p : Fin m × Fin m) : Fin (2 * m) × Fin (2 * m) ⊕ Fin (2 * m) × Fin (2 * m) :=
    Sum.inl (⟨m + p.1.val, by omega⟩, ⟨m + p.2.val, by omega⟩)
  let b11 (p : Fin m × Fin m) : Fin (2 * m) × Fin (2 * m) ⊕ Fin (2 * m) × Fin (2 * m) :=
    Sum.inr (⟨p.1.val, by omega⟩, ⟨p.2.val, by omega⟩)
  let b12 (p : Fin m × Fin m) : Fin (2 * m) × Fin (2 * m) ⊕ Fin (2 * m) × Fin (2 * m) :=
    Sum.inr (⟨p.1.val, by omega⟩, ⟨m + p.2.val, by omega⟩)
  let b21 (p : Fin m × Fin m) : Fin (2 * m) × Fin (2 * m) ⊕ Fin (2 * m) × Fin (2 * m) :=
    Sum.inr (⟨m + p.1.val, by omega⟩, ⟨p.2.val, by omega⟩)
  let b22 (p : Fin m × Fin m) : Fin (2 * m) × Fin (2 * m) ⊕ Fin (2 * m) × Fin (2 * m) :=
    Sum.inr (⟨m + p.1.val, by omega⟩, ⟨m + p.2.val, by omega⟩)
  fun
  | ⟨0, _⟩ => recC.comp ((blockAdd m a11 a22).prod (blockAdd m b11 b22))
  | ⟨1, _⟩ => recC.comp ((blockAdd m a21 a22).prod (blockVar m b11))
  | ⟨2, _⟩ => recC.comp ((blockVar m a11).prod (blockSub m b12 b22))
  | ⟨3, _⟩ => recC.comp ((blockVar m a22).prod (blockSub m b21 b11))
  | ⟨4, _⟩ => recC.comp ((blockAdd m a11 a12).prod (blockVar m b22))
  | ⟨5, _⟩ => recC.comp ((blockSub m a21 a11).prod (blockAdd m b11 b12))
  | ⟨6, _⟩ => recC.comp ((blockSub m a12 a22).prod (blockAdd m b21 b22))

private def strassenPow (R : Type*) [CommRing R] :
    (k : ℕ) → ArithCircuit R
      (Fin (2 ^ k) × Fin (2 ^ k) ⊕ Fin (2 ^ k) × Fin (2 ^ k))
      (Fin (2 ^ k) × Fin (2 ^ k))
  | 0 =>
    (ArithCircuit.mul2
      (ArithCircuit.inputScalar (Sum.inl (0, 0)))
      (ArithCircuit.inputScalar (Sum.inr (0, 0)))).mapOutput (fun _ ↦ ())
  | k + 1 =>
    have hm : 2 * 2 ^ k = 2 ^ (k + 1) := by ring
    (((strassenPost R (2 ^ k)).comp
        (ArithCircuit.pi (strassenBranch R (2 ^ k) (strassenPow R k)))).mapInput
          (castMatPair hm)).mapOutput
      (fun p ↦ (p.1.cast hm.symm, p.2.cast hm.symm))

private lemma size_strassenPow_succ (R : Type*) [CommRing R] (k : ℕ) :
    (strassenPow R (k + 1)).size = 7 * (strassenPow R k).size + 18 * 4 ^ k := by
  have h4 : (2 ^ k) ^ 2 = 4 ^ k := by
    calc
      (2 ^ k) ^ 2 = 2 ^ k * 2 ^ k := sq (2 ^ k)
      _ = (2 * 2) ^ k := (Nat.mul_pow 2 2 k).symm
      _ = 4 ^ k := rfl
  simp only [strassenPow, strassenBranch, ArithCircuit.size_mapOutput, ArithCircuit.size_mapInput,
    ArithCircuit.size_comp, size_strassenPost, ArithCircuit.size_pi]
  rw [Fin.sum_univ_seven]
  simp only [ArithCircuit.size_comp, ArithCircuit.size_prod, size_blockAdd, size_blockSub,
    size_blockVar, h4]
  ring

private lemma size_strassenPow_closed (R : Type*) [CommRing R] (k : ℕ) :
    (strassenPow R k).size + 6 * 4 ^ k = 7 * 7 ^ k := by
  induction k with
  | zero => simp [strassenPow]
  | succ k ih =>
    rw [size_strassenPow_succ]
    have hpow4 : 4 ^ (k + 1) = 4 * 4 ^ k := by ring
    have hpow7 : 7 ^ (k + 1) = 7 * 7 ^ k := by ring
    omega

private lemma size_strassenPow_le (R : Type*) [CommRing R] (k : ℕ) :
    (strassenPow R k).size ≤ 7 * 7 ^ k := by
  have h := size_strassenPow_closed R k; omega

private def quad00 {R : Type*} (m : ℕ) (M : Matrix (Fin (2 * m)) (Fin (2 * m)) R) :
    Matrix (Fin m) (Fin m) R :=
  Matrix.of fun i j ↦ M ⟨i.val, by omega⟩ ⟨j.val, by omega⟩

private def quad01 {R : Type*} (m : ℕ) (M : Matrix (Fin (2 * m)) (Fin (2 * m)) R) :
    Matrix (Fin m) (Fin m) R :=
  Matrix.of fun i j ↦ M ⟨i.val, by omega⟩ ⟨m + j.val, by omega⟩

private def quad10 {R : Type*} (m : ℕ) (M : Matrix (Fin (2 * m)) (Fin (2 * m)) R) :
    Matrix (Fin m) (Fin m) R :=
  Matrix.of fun i j ↦ M ⟨m + i.val, by omega⟩ ⟨j.val, by omega⟩

private def quad11 {R : Type*} (m : ℕ) (M : Matrix (Fin (2 * m)) (Fin (2 * m)) R) :
    Matrix (Fin m) (Fin m) R :=
  Matrix.of fun i j ↦ M ⟨m + i.val, by omega⟩ ⟨m + j.val, by omega⟩

private lemma eval_strassenPost_eq_mul {R : Type*} [CommRing R] (m : ℕ)
    (A' B' : Matrix (Fin (2 * m)) (Fin (2 * m)) R)
    (g : (Σ _ : Fin 7, Fin m × Fin m) → R)
    (hb0 : ∀ u v, g ⟨0, (u, v)⟩ = ((quad00 m A' + quad11 m A') * (quad00 m B' + quad11 m B')) u v)
    (hb1 : ∀ u v, g ⟨1, (u, v)⟩ = ((quad10 m A' + quad11 m A') * quad00 m B') u v)
    (hb2 : ∀ u v, g ⟨2, (u, v)⟩ = (quad00 m A' * (quad01 m B' - quad11 m B')) u v)
    (hb3 : ∀ u v, g ⟨3, (u, v)⟩ = (quad11 m A' * (quad10 m B' - quad00 m B')) u v)
    (hb4 : ∀ u v, g ⟨4, (u, v)⟩ = ((quad00 m A' + quad01 m A') * quad11 m B') u v)
    (hb5 : ∀ u v, g ⟨5, (u, v)⟩ = ((quad10 m A' - quad00 m A') * (quad00 m B' + quad01 m B')) u v)
    (hb6 : ∀ u v, g ⟨6, (u, v)⟩ = ((quad01 m A' - quad11 m A') * (quad10 m B' + quad11 m B')) u v)
    (r' c' : Fin (2 * m)) :
    (strassenPost R m).eval g (r', c') = (A' * B') r' c' := by
  rw [Matrix.mul_apply,
    sum_fin_split (by omega : m + m = 2 * m) (fun q : Fin (2 * m) ↦ A' r' q * B' q c')]
  dsimp only [strassenPost]
  simp only [ArithCircuit.eval_mapOutput, Function.comp_apply]
  by_cases hr : r'.val < m <;> by_cases hc : c'.val < m
  · simp only [hr, hc, ↓reduceDIte, ArithCircuit.eval_prod, Sum.elim_inl, eval_blockGrid,
      ArithCircuit.eval_add2, ArithCircuit.eval_sub2, ArithCircuit.eval_inputScalar]
    rw [hb0, hb3, hb4, hb6]
    simp only [Matrix.mul_apply, Matrix.add_apply, Matrix.sub_apply, quad00, quad01, quad10,
      quad11, Matrix.of_apply, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun q _ ↦ ?_
    have hr_eq : (⟨r'.val, by omega⟩ : Fin (2 * m)) = r' := by ext; rfl
    have hc_eq : (⟨c'.val, by omega⟩ : Fin (2 * m)) = c' := by ext; rfl
    rw [hr_eq, hc_eq]; ring
  · simp only [hr, hc, ↓reduceDIte, ArithCircuit.eval_prod, Sum.elim_inl, Sum.elim_inr,
      eval_blockAdd]
    rw [hb2, hb4]
    simp only [Matrix.mul_apply, Matrix.add_apply, Matrix.sub_apply, quad00, quad01, quad11,
      Matrix.of_apply, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun q _ ↦ ?_
    have hr_eq : (⟨r'.val, by omega⟩ : Fin (2 * m)) = r' := by ext; rfl
    have hc_eq : (⟨m + (c'.val - m), by omega⟩ : Fin (2 * m)) = c' := by ext; dsimp; omega
    rw [hr_eq, hc_eq]; ring
  · simp only [hr, hc, ↓reduceDIte, ArithCircuit.eval_prod, Sum.elim_inl, Sum.elim_inr,
      eval_blockAdd]
    rw [hb1, hb3]
    simp only [Matrix.mul_apply, Matrix.add_apply, Matrix.sub_apply, quad00, quad10, quad11,
      Matrix.of_apply, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun q _ ↦ ?_
    have hr_eq : (⟨m + (r'.val - m), by omega⟩ : Fin (2 * m)) = r' := by ext; dsimp; omega
    have hc_eq : (⟨c'.val, by omega⟩ : Fin (2 * m)) = c' := by ext; rfl
    rw [hr_eq, hc_eq]; ring
  · simp only [hr, hc, ↓reduceDIte, ArithCircuit.eval_prod, Sum.elim_inr, eval_blockGrid,
      ArithCircuit.eval_add2, ArithCircuit.eval_sub2, ArithCircuit.eval_inputScalar]
    rw [hb0, hb1, hb2, hb5]
    simp only [Matrix.mul_apply, Matrix.add_apply, Matrix.sub_apply, quad00, quad01, quad10,
      quad11, Matrix.of_apply, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun q _ ↦ ?_
    have hr_eq : (⟨m + (r'.val - m), by omega⟩ : Fin (2 * m)) = r' := by ext; dsimp; omega
    have hc_eq : (⟨m + (c'.val - m), by omega⟩ : Fin (2 * m)) = c' := by ext; dsimp; omega
    rw [hr_eq, hc_eq]; ring

private lemma eval_strassenStep {R : Type*} [CommRing R] (m : ℕ)
    (recC : ArithCircuit R (Fin m × Fin m ⊕ Fin m × Fin m) (Fin m × Fin m))
    (hrec : ComputesMatMul recC)
    (A' B' : Matrix (Fin (2 * m)) (Fin (2 * m)) R) (r' c' : Fin (2 * m)) :
    ((strassenPost R m).comp (ArithCircuit.pi (strassenBranch R m recC))).eval
      (Sum.elim (fun p : Fin (2 * m) × Fin (2 * m) ↦ A' p.1 p.2) (fun p ↦ B' p.1 p.2))
      (r', c') = (A' * B') r' c' := by
  let x' := Sum.elim (fun p : Fin (2 * m) × Fin (2 * m) ↦ A' p.1 p.2)
    (fun p : Fin (2 * m) × Fin (2 * m) ↦ B' p.1 p.2)
  rw [ArithCircuit.eval_comp]
  refine eval_strassenPost_eq_mul m A' B' ((ArithCircuit.pi (strassenBranch R m recC)).eval x')
    (fun u v ↦ ?_) (fun u v ↦ ?_) (fun u v ↦ ?_) (fun u v ↦ ?_) (fun u v ↦ ?_) (fun u v ↦ ?_)
    (fun u v ↦ ?_) r' c'
  · rw [ArithCircuit.eval_pi]; dsimp [strassenBranch]
    rw [ArithCircuit.eval_comp, ArithCircuit.eval_prod, ← congrFun (hrec _ _) (u, v)]
    congr 1; ext s; cases s <;> simp [x', quad00, quad11]
  · rw [ArithCircuit.eval_pi]; dsimp [strassenBranch]
    rw [ArithCircuit.eval_comp, ArithCircuit.eval_prod, ← congrFun (hrec _ _) (u, v)]
    congr 1; ext s; cases s <;> simp [x', quad00, quad10, quad11]
  · rw [ArithCircuit.eval_pi]; dsimp [strassenBranch]
    rw [ArithCircuit.eval_comp, ArithCircuit.eval_prod, ← congrFun (hrec _ _) (u, v)]
    congr 1; ext s; cases s <;> simp [x', quad00, quad01, quad11]
  · rw [ArithCircuit.eval_pi]; dsimp [strassenBranch]
    rw [ArithCircuit.eval_comp, ArithCircuit.eval_prod, ← congrFun (hrec _ _) (u, v)]
    congr 1; ext s; cases s <;> simp [x', quad00, quad10, quad11]
  · rw [ArithCircuit.eval_pi]; dsimp [strassenBranch]
    rw [ArithCircuit.eval_comp, ArithCircuit.eval_prod, ← congrFun (hrec _ _) (u, v)]
    congr 1; ext s; cases s <;> simp [x', quad00, quad01, quad11]
  · rw [ArithCircuit.eval_pi]; dsimp [strassenBranch]
    rw [ArithCircuit.eval_comp, ArithCircuit.eval_prod, ← congrFun (hrec _ _) (u, v)]
    congr 1; ext s; cases s <;> simp [x', quad00, quad01, quad10]
  · rw [ArithCircuit.eval_pi]; dsimp [strassenBranch]
    rw [ArithCircuit.eval_comp, ArithCircuit.eval_prod, ← congrFun (hrec _ _) (u, v)]
    congr 1; ext s; cases s <;> simp [x', quad01, quad10, quad11]

private lemma computesMatMul_strassenPow (R : Type*) [CommRing R] (k : ℕ) :
    ComputesMatMul (strassenPow R k) := by
  induction k with
  | zero =>
    intro A B
    ext ⟨i, j⟩
    have hi : i = 0 := Fin.ext (by omega)
    have hj : j = 0 := Fin.ext (by omega)
    subst hi hj
    simp [strassenPow, Matrix.mul_apply]
  | succ k ih =>
    intro A B
    have hm : 2 * 2 ^ k = 2 ^ (k + 1) := by ring
    let A' : Matrix (Fin (2 * 2 ^ k)) (Fin (2 * 2 ^ k)) R :=
      Matrix.of fun i j ↦ A (i.cast hm) (j.cast hm)
    let B' : Matrix (Fin (2 * 2 ^ k)) (Fin (2 * 2 ^ k)) R :=
      Matrix.of fun i j ↦ B (i.cast hm) (j.cast hm)
    have hinput :
        (Sum.elim (fun p : Fin (2 ^ (k + 1)) × Fin (2 ^ (k + 1)) ↦ A p.1 p.2)
            (fun p ↦ B p.1 p.2)) ∘ castMatPair hm =
          Sum.elim (fun p : Fin (2 * 2 ^ k) × Fin (2 * 2 ^ k) ↦ A' p.1 p.2)
            (fun p ↦ B' p.1 p.2) := by
      ext s; cases s with
      | inl p => simp [castMatPair, A']
      | inr p => simp [castMatPair, B']
    ext ⟨r, c⟩
    simp only [strassenPow, ArithCircuit.eval_mapOutput, ArithCircuit.eval_mapInput,
      Function.comp_apply, hinput]
    rw [eval_strassenStep (2 ^ k) (strassenPow R k) ih A' B' (r.cast hm.symm) (c.cast hm.symm),
      Matrix.mul_apply, Matrix.mul_apply]
    exact Finset.sum_bij (fun q _ ↦ q.cast hm) (fun _ _ ↦ Finset.mem_univ _)
      (fun _ _ _ _ h ↦ Fin.ext (by simpa using congrArg Fin.val h))
      (fun q _ ↦ ⟨q.cast hm.symm, Finset.mem_univ _, by ext; simp⟩)
      (fun _ _ ↦ by simp [A', B'])

private def strassenPadIn (R : Type*) [Zero R] (n k : ℕ) :
    ArithCircuit R (Fin n × Fin n ⊕ Fin n × Fin n)
      (Fin (2 ^ k) × Fin (2 ^ k) ⊕ Fin (2 ^ k) × Fin (2 ^ k)) :=
  ArithCircuit.ofWires fun s ↦
    match s with
    | Sum.inl (i, j) =>
      if h : i.val < n ∧ j.val < n then .input (Sum.inl (⟨i.val, h.1⟩, ⟨j.val, h.2⟩))
      else .const 0
    | Sum.inr (i, j) =>
      if h : i.val < n ∧ j.val < n then .input (Sum.inr (⟨i.val, h.1⟩, ⟨j.val, h.2⟩))
      else .const 0

/-- Strassen's $O(n^{\log_2 7})$-size arithmetic circuit for $n \times n$ matrix multiplication,
obtained by zero-padding $n \times n$ inputs to $2^{\lceil \log_2 n \rceil} \times
2^{\lceil \log_2 n \rceil}$ and applying recursive $7$-product block multiplication. -/
def strassenMatMulCircuit (R : Type*) [CommRing R] (n : ℕ) :
    ArithCircuit R (Fin n × Fin n ⊕ Fin n × Fin n) (Fin n × Fin n) :=
  if hn0 : n = 0 then
    ArithCircuit.ofWires (fun p ↦ Fin.elim0 (hn0 ▸ p.1))
  else
    let k := Nat.clog 2 n
    have hle : n ≤ 2 ^ k := Nat.le_pow_clog (by decide) n
    ((strassenPow R k).comp (strassenPadIn R n k)).mapOutput
      (fun (p : Fin n × Fin n) ↦ (p.1.castLE hle, p.2.castLE hle))

@[simp] lemma size_strassenMatMulCircuit_zero (R : Type*) [CommRing R] :
    (strassenMatMulCircuit R 0).size = 0 := by
  simp [strassenMatMulCircuit]

/-- `strassenMatMulCircuit R n` computes $n \times n$ matrix multiplication over $R$. -/
theorem computesMatMul_strassenMatMulCircuit (R : Type*) [CommRing R] (n : ℕ) :
    ComputesMatMul (strassenMatMulCircuit R n) := by
  by_cases hn0 : n = 0
  · subst hn0; intro A B; ext ⟨i, _⟩; exact Fin.elim0 i
  · intro A B
    ext ⟨i, j⟩
    set k := Nat.clog 2 n
    have hle : n ≤ 2 ^ k := Nat.le_pow_clog (by decide) n
    let Apad : Matrix (Fin (2 ^ k)) (Fin (2 ^ k)) R :=
      Matrix.of fun r c ↦ if h : r.val < n ∧ c.val < n then A ⟨r.val, h.1⟩ ⟨c.val, h.2⟩ else 0
    let Bpad : Matrix (Fin (2 ^ k)) (Fin (2 ^ k)) R :=
      Matrix.of fun r c ↦ if h : r.val < n ∧ c.val < n then B ⟨r.val, h.1⟩ ⟨c.val, h.2⟩ else 0
    simp only [strassenMatMulCircuit, hn0, ↓reduceDIte, ArithCircuit.eval_mapOutput,
      Function.comp_apply, ArithCircuit.eval_comp]
    have hpad_eq :
        (strassenPadIn R n k).eval
          (Sum.elim (fun p : Fin n × Fin n ↦ A p.1 p.2) (fun p ↦ B p.1 p.2)) =
          Sum.elim (fun p : Fin (2 ^ k) × Fin (2 ^ k) ↦ Apad p.1 p.2) (fun p ↦ Bpad p.1 p.2) := by
      ext s; cases s with
      | inl p =>
        simp only [strassenPadIn, ArithCircuit.eval_ofWires, Sum.elim_inl, Apad, Matrix.of_apply]
        split_ifs <;> rfl
      | inr p =>
        simp only [strassenPadIn, ArithCircuit.eval_ofWires, Sum.elim_inr, Bpad, Matrix.of_apply]
        split_ifs <;> rfl
    rw [hpad_eq, congrFun (computesMatMul_strassenPow R k Apad Bpad) (i.castLE hle, j.castLE hle)]
    simp only [Matrix.mul_apply]
    rw [sum_fin_split (Nat.add_sub_of_le hle : n + (2 ^ k - n) = 2 ^ k)]
    have htail :
        (∑ q : Fin (2 ^ k - n),
          Apad (i.castLE hle) ⟨n + q.val, by omega⟩ *
            Bpad ⟨n + q.val, by omega⟩ (j.castLE hle)) = 0 := by
      refine Finset.sum_eq_zero fun q _ ↦ ?_
      have hnot : ¬ (i.val < n ∧ n + q.val < n) := by omega
      simp [Apad]
    rw [htail, add_zero]
    refine Finset.sum_congr rfl fun q _ ↦ ?_
    have hiq : (i.castLE hle).val < n ∧ q.val < n := ⟨i.isLt, q.isLt⟩
    simp [Apad, Bpad, hiq]

private lemma pow_clog_two_le_two_mul {n : ℕ} (hn : 1 ≤ n) :
    2 ^ Nat.clog 2 n ≤ 2 * n := by
  by_cases hn1 : n = 1
  · subst hn1; simp
  · have hlt : 1 < n := by omega
    have hpos : 0 < Nat.clog 2 n := Nat.clog_pos (by decide) hlt
    have hpred : 2 ^ (Nat.clog 2 n - 1) < n := by
      by_contra hle
      have hclog : Nat.clog 2 n ≤ Nat.clog 2 n - 1 :=
        (Nat.clog_le_iff_le_pow (by decide)).mpr (by omega)
      omega
    have heq : Nat.clog 2 n = (Nat.clog 2 n - 1) + 1 := by omega
    rw [heq, Nat.pow_succ']; omega

/-- Strassen's circuit family has asymptotic gate size $O(n^{\log_2 7})$ as $n \to \infty$. -/
theorem size_strassenMatMulCircuit_isBigO (R : Type*) [CommRing R] :
    (fun n : ℕ ↦ ((strassenMatMulCircuit R n).size : ℝ)) =O[Filter.atTop]
      (fun n : ℕ ↦ (n : ℝ) ^ Real.logb 2 7) := by
  refine Asymptotics.IsBigO.of_bound 49 ?_
  filter_upwards [Filter.eventually_ge_atTop 1] with n hn
  have hn0 : n ≠ 0 := by omega
  set k := Nat.clog 2 n
  have hsize_le : (strassenMatMulCircuit R n).size ≤ 7 * 7 ^ k := by
    simp only [strassenMatMulCircuit, strassenPadIn, hn0, ↓reduceDIte, ArithCircuit.size_mapOutput,
      ArithCircuit.size_comp, ArithCircuit.size_ofWires, zero_add]
    exact size_strassenPow_le R k
  set τ := Real.logb 2 7
  have hτ_nonneg : 0 ≤ τ := Real.logb_nonneg (by norm_num) (by norm_num)
  have h2τ : (2 : ℝ) ^ τ = 7 := Real.rpow_logb (by norm_num) (by norm_num) (by norm_num)
  have h7k : (7 : ℝ) ^ k = ((2 : ℝ) ^ k) ^ τ := by
    rw [← h2τ, ← Real.rpow_natCast ((2 : ℝ) ^ τ) k, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2),
      mul_comm, Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2), Real.rpow_natCast]
  have h2k_le : ((2 : ℝ) ^ k) ≤ 2 * (n : ℝ) := by exact_mod_cast pow_clog_two_le_two_mul hn
  have hrpow_le : ((2 : ℝ) ^ k) ^ τ ≤ 7 * (n : ℝ) ^ τ := by
    calc
      ((2 : ℝ) ^ k) ^ τ ≤ (2 * (n : ℝ)) ^ τ :=
        Real.rpow_le_rpow (by positivity) h2k_le hτ_nonneg
      _ = (2 : ℝ) ^ τ * (n : ℝ) ^ τ := Real.mul_rpow (by norm_num) (Nat.cast_nonneg n)
      _ = 7 * (n : ℝ) ^ τ := by rw [h2τ]
  rw [Real.norm_of_nonneg (Nat.cast_nonneg _),
    Real.norm_of_nonneg (Real.rpow_nonneg (Nat.cast_nonneg n) τ)]
  calc
    ((strassenMatMulCircuit R n).size : ℝ) ≤ (7 : ℝ) * (7 : ℝ) ^ k := by exact_mod_cast hsize_le
    _ = 7 * ((2 : ℝ) ^ k) ^ τ := by rw [h7k]
    _ ≤ 7 * (7 * (n : ℝ) ^ τ) := by linarith
    _ = 49 * (n : ℝ) ^ τ := by ring

end Strassen

/-! ### The Matrix Multiplication Exponent $\omega(R)$ -/

/-- An exponent $\tau \in \mathbb{R}$ is an achievable matrix multiplication exponent over $R$ if
there exists a family of arithmetic circuits computing $n \times n$ matrix multiplication over $R$
whose gate size is $O(n^\tau)$ as $n \to \infty$. -/
@[expose] def IsMatMulExponent (R : Type*) [CommRing R] (τ : ℝ) : Prop :=
  ∃ M : ∀ n : ℕ, ArithCircuit R (Fin n × Fin n ⊕ Fin n × Fin n) (Fin n × Fin n),
    (∀ n, ComputesMatMul (M n)) ∧
      (fun n : ℕ ↦ ((M n).size : ℝ)) =O[Filter.atTop] (fun n : ℕ ↦ (n : ℝ) ^ τ)

/-- Definitional unfolding of `IsMatMulExponent`. -/
lemma isMatMulExponent_def (R : Type*) [CommRing R] (τ : ℝ) :
    IsMatMulExponent R τ ↔
      ∃ M : ∀ n : ℕ, ArithCircuit R (Fin n × Fin n ⊕ Fin n × Fin n) (Fin n × Fin n),
        (∀ n, ComputesMatMul (M n)) ∧
          (fun n : ℕ ↦ ((M n).size : ℝ)) =O[Filter.atTop] (fun n : ℕ ↦ (n : ℝ) ^ τ) := Iff.rfl

@[simp, grind =] lemma isMatMulExponent_iff {R : Type*} [CommRing R] {τ : ℝ} :
    IsMatMulExponent R τ ↔
      ∃ M : ∀ n : ℕ, ArithCircuit R (Fin n × Fin n ⊕ Fin n × Fin n) (Fin n × Fin n),
        (∀ n, ComputesMatMul (M n)) ∧
          (fun n : ℕ ↦ ((M n).size : ℝ)) =O[Filter.atTop] (fun n : ℕ ↦ (n : ℝ) ^ τ) := Iff.rfl

/-- Upward monotonicity of achievable matrix multiplication exponents. -/
lemma IsMatMulExponent.mono {R : Type*} [CommRing R] {τ₁ τ₂ : ℝ}
    (h : IsMatMulExponent R τ₁) (hle : τ₁ ≤ τ₂) : IsMatMulExponent R τ₂ := by
  rcases h with ⟨M, hM, hO⟩
  refine ⟨M, hM, hO.trans (Asymptotics.IsBigO.of_bound 1 ?_)⟩
  filter_upwards [Filter.eventually_ge_atTop 1] with n hn
  have hn1 : (1 : ℝ) ≤ (n : ℝ) := Nat.one_le_cast.mpr hn
  rw [one_mul, Real.norm_of_nonneg (Real.rpow_nonneg (by positivity) _),
    Real.norm_of_nonneg (Real.rpow_nonneg (by positivity) _)]
  exact Real.rpow_le_rpow_of_exponent_le hn1 hle

/-- Over any nontrivial commutative ring $R$, every achievable matrix multiplication exponent
satisfies $\tau \ge 2$. -/
theorem two_le_of_isMatMulExponent {R : Type*} [CommRing R] [Nontrivial R] {τ : ℝ}
    (hτ : IsMatMulExponent R τ) : 2 ≤ τ := by
  by_contra hlt
  push Not at hlt
  rcases hτ with ⟨M, hM, hO⟩
  rw [Asymptotics.isBigO_iff] at hO
  rcases hO with ⟨c, hc⟩
  have hbound : ∀ᶠ n : ℕ in Filter.atTop, (n : ℝ) ^ (2 - τ) ≤ c := by
    filter_upwards [hc, Filter.eventually_ge_atTop 1] with n hn hn1
    have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
    have hsq : (n : ℝ) ^ (2 : ℝ) ≤ ((M n).size : ℝ) := by
      have hnat := card_sq_le_size_of_computesMatMul hn1 (hM n)
      have hcast : ((n ^ 2 : ℕ) : ℝ) ≤ ((M n).size : ℝ) := Nat.cast_le.mpr hnat
      simpa [Real.rpow_ofNat] using hcast
    rw [Real.norm_of_nonneg (Nat.cast_nonneg _),
      Real.norm_of_nonneg (Real.rpow_nonneg hn_pos.le τ)] at hn
    have hmul : (n : ℝ) ^ (2 : ℝ) ≤ c * (n : ℝ) ^ τ := le_trans hsq hn
    have hrpow_pos : 0 < (n : ℝ) ^ (-τ) := Real.rpow_pos_of_pos hn_pos (-τ)
    have hmul' := mul_le_mul_of_nonneg_right hmul hrpow_pos.le
    have hleft : (n : ℝ) ^ (2 : ℝ) * (n : ℝ) ^ (-τ) = (n : ℝ) ^ (2 - τ) := by
      rw [← Real.rpow_add hn_pos, sub_eq_add_neg]
    have hright : c * (n : ℝ) ^ τ * (n : ℝ) ^ (-τ) = c := by
      rw [mul_assoc, ← Real.rpow_add hn_pos, add_neg_cancel, Real.rpow_zero, mul_one]
    linarith
  have htend : Filter.Tendsto (fun n : ℕ ↦ (n : ℝ) ^ (2 - τ)) Filter.atTop Filter.atTop :=
    (tendsto_rpow_atTop (by linarith : 0 < 2 - τ)).comp tendsto_natCast_atTop_atTop
  have hgt : ∀ᶠ n : ℕ in Filter.atTop, c < (n : ℝ) ^ (2 - τ) :=
    htend.eventually_gt_atTop c
  rcases (hbound.and hgt).exists with ⟨n, hle, hgt_n⟩
  linarith

/-- The cubic exponent $3$ is an achievable matrix multiplication exponent over every commutative
ring $R$, witnessed by `naiveMatMulCircuit`. -/
theorem isMatMulExponent_three (R : Type*) [CommRing R] : IsMatMulExponent R 3 := by
  refine ⟨naiveMatMulCircuit R, computesMatMul_naiveMatMulCircuit R,
    Asymptotics.IsBigO.of_bound 2 ?_⟩
  filter_upwards [Filter.eventually_ge_atTop 1] with n _
  rw [Real.norm_of_nonneg (Nat.cast_nonneg _),
    Real.norm_of_nonneg (Real.rpow_nonneg (Nat.cast_nonneg n) 3)]
  have hnat := size_naiveMatMulCircuit_le R n
  have hcast : ((naiveMatMulCircuit R n).size : ℝ) ≤ 2 * ((n : ℝ) ^ (3 : ℕ)) := by
    exact_mod_cast hnat
  simpa [Real.rpow_ofNat] using hcast

/-- Strassen's exponent $\log_2 7$ is an achievable matrix multiplication exponent over every
commutative ring $R$. -/
theorem isMatMulExponent_strassen (R : Type*) [CommRing R] :
    IsMatMulExponent R (Real.logb 2 7) :=
  ⟨strassenMatMulCircuit R, computesMatMul_strassenMatMulCircuit R,
    size_strassenMatMulCircuit_isBigO R⟩

/-- Strict upper bound $\log_2 7 < 3$ since $7 < 2^3 = 8$. -/
theorem logb_two_seven_lt_three : Real.logb 2 7 < 3 := by
  rw [Real.logb_lt_iff_lt_rpow (by norm_num) (by norm_num)]
  norm_num

/-- The matrix multiplication exponent $\omega(R)$ over a commutative ring $R$, defined as the
infimum of all achievable matrix multiplication exponents $\tau \in \mathbb{R}$. -/
@[expose] noncomputable def matrixMulExp (R : Type*) [CommRing R] : ℝ :=
  sInf { τ : ℝ | IsMatMulExponent R τ }

/-- Definitional unfolding of `matrixMulExp`. -/
lemma matrixMulExp_def (R : Type*) [CommRing R] :
    matrixMulExp R = sInf { τ : ℝ | IsMatMulExponent R τ } := rfl

/-- Over any nontrivial commutative ring $R$, the matrix multiplication exponent satisfies
$2 \le \omega(R)$. -/
theorem two_le_matrixMulExp (R : Type*) [CommRing R] [Nontrivial R] :
    2 ≤ matrixMulExp R :=
  le_csInf ⟨Real.logb 2 7, isMatMulExponent_strassen R⟩
    (fun _ hτ ↦ two_le_of_isMatMulExponent hτ)

/-- Over every commutative ring $R$, the matrix multiplication exponent satisfies
$\omega(R) \le \log_2 7$. -/
theorem matrixMulExp_le_logb_two_seven (R : Type*) [CommRing R] :
    matrixMulExp R ≤ Real.logb 2 7 := by
  rw [matrixMulExp_def]
  by_cases hbdd : BddBelow { τ : ℝ | IsMatMulExponent R τ }
  · exact csInf_le hbdd (isMatMulExponent_strassen R)
  · rw [Real.sInf_of_not_bddBelow hbdd]
    exact Real.logb_nonneg (by norm_num) (by norm_num)

/-- Over every commutative ring $R$, the matrix multiplication exponent satisfies
$\omega(R) < 3$. -/
theorem matrixMulExp_lt_three (R : Type*) [CommRing R] : matrixMulExp R < 3 :=
  lt_of_le_of_lt (matrixMulExp_le_logb_two_seven R) logb_two_seven_lt_three

/-- For every $\varepsilon > 0$, there exists an achievable matrix multiplication exponent
$\tau < \omega(R) + \varepsilon$. -/
theorem exists_isMatMulExponent_lt_add (R : Type*) [CommRing R] {ε : ℝ} (hε : 0 < ε) :
    ∃ τ : ℝ, IsMatMulExponent R τ ∧ τ < matrixMulExp R + ε := by
  rw [matrixMulExp_def]
  by_cases hbdd : BddBelow { τ : ℝ | IsMatMulExponent R τ }
  · have hlt : sInf { τ : ℝ | IsMatMulExponent R τ } <
        sInf { τ : ℝ | IsMatMulExponent R τ } + ε := by linarith
    rcases exists_lt_of_csInf_lt ⟨Real.logb 2 7, isMatMulExponent_strassen R⟩ hlt with
      ⟨τ, hτ, hτ_lt⟩
    exact ⟨τ, hτ, hτ_lt⟩
  · have hex : ∃ τ ∈ { τ : ℝ | IsMatMulExponent R τ }, τ < 0 := by
      by_contra hall
      push Not at hall
      exact hbdd ⟨0, hall⟩
    rcases hex with ⟨τ, hτ, hτ0⟩
    rw [Real.sInf_of_not_bddBelow hbdd]
    exact ⟨τ, hτ, by linarith⟩

end Papers.arxiv_2204_10718
