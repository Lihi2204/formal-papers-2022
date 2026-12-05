module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Brynmor Chapman and R. Ryan Williams,
   "Smaller ACC0 Circuits for Symmetric Functions", lipics-itcs-2022-38, DOI:
   https://doi.org/10.4230/LIPIcs.ITCS.2022.38. Original paper copyright (c) the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.lipics_itcs_2022_38.ExtProgramOps
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.GCongr

/-!
# Alternating Arithmetic Circuits over `ZMod p` (Lemma 13)

This module defines layered alternating arithmetic circuits over `ZMod p` and proves:

* `lemma13_depth2_mul_counterexample`: compiling witness that no depth-2 `Π ∘ Σ` arithmetic
  circuit over `ZMod 2` computes `e₂(x₀, x₁, x₂)` on `{0, 1}³`.
* **Lemma 13** (`lemma13_esymm_arithmetic_circuit`): alternating depth-`d` (`d = 2 * h ≥ 2` even,
  `+` at output) arithmetic circuits over `ZMod p` of size `(n + 2)^{O_h(i^{2/d})}` computing the
  `i`-th elementary symmetric polynomial `e_i` on `n` variables.
-/

public section

namespace Papers.lipics_itcs_2022_38

open Finset

/-! ### Alternating Arithmetic Circuits over `ZMod p` -/

/-- A single multiplication gate over `ZMod p` with `prev` input wires: computes
`const * ∏ a, inputs (wires a)`. -/
structure ArithMulGate (p prev : ℕ) where
  /-- Constant scalar multiplier. -/
  const : ZMod p
  /-- Number of wire inputs. -/
  arity : ℕ
  /-- Input wires from the preceding layer. -/
  wires : Fin arity → Fin prev

/-- Evaluate a multiplication gate on a vector of preceding-layer values. -/
@[expose] def ArithMulGate.eval {p prev : ℕ} (g : ArithMulGate p prev)
    (v : Fin prev → ZMod p) : ZMod p :=
  g.const * ∏ a : Fin g.arity, v (g.wires a)

/-- A single addition gate over `ZMod p` with `prev` input wires: computes
`const + ∑ a, coeffs a * inputs (wires a)`. -/
structure ArithAddGate (p prev : ℕ) where
  /-- Constant additive term. -/
  const : ZMod p
  /-- Number of wire inputs. -/
  arity : ℕ
  /-- Scalar weights for each input wire. -/
  coeffs : Fin arity → ZMod p
  /-- Input wires from the preceding multiplication layer. -/
  wires : Fin arity → Fin prev

/-- Evaluate an addition gate on a vector of preceding-layer values. -/
@[expose] def ArithAddGate.eval {p prev : ℕ} (g : ArithAddGate p prev)
    (v : Fin prev → ZMod p) : ZMod p :=
  g.const + ∑ a : Fin g.arity, g.coeffs a * v (g.wires a)

/-- A layered alternating arithmetic circuit over `ZMod p` on `n` inputs of depth `2 * h`
(`h` pairs of alternating `(×, +)` layers, with `+` at the output when `h ≥ 1`). -/
inductive AltArithLayer (p n : ℕ) : ℕ → ℕ → Type
  /-- Depth `0`: the `n` input wires. -/
  | inputs : AltArithLayer p n 0 n
  /-- Add a `(×, +)` pair of layers on top of a depth-`2 * h` circuit. -/
  | step {h prev : ℕ} (base : AltArithLayer p n h prev)
      (mCount aCount : ℕ)
      (mulGates : Fin mCount → ArithMulGate p prev)
      (addGates : Fin aCount → ArithAddGate p mCount) :
      AltArithLayer p n (h + 1) aCount

/-- Total number of arithmetic gates (`×` and `+`) in an `AltArithLayer`. -/
@[expose] def AltArithLayer.size {p n h out : ℕ} : AltArithLayer p n h out → ℕ
  | .inputs => 0
  | .step base mCount aCount _ _ => base.size + mCount + aCount

/-- Evaluate all output wires of an `AltArithLayer` on an input vector `x : Fin n → ZMod p`. -/
@[expose] def AltArithLayer.eval {p n h out : ℕ} :
    AltArithLayer p n h out → (Fin n → ZMod p) → Fin out → ZMod p
  | .inputs, x => x
  | .step base _ _ mulGates addGates, x =>
    let prevVal := base.eval x
    let mulVal := fun j => (mulGates j).eval prevVal
    fun a => (addGates a).eval mulVal

/-- A single-output alternating arithmetic circuit over `ZMod p` of depth `2 * h` (`+` at output
when `h ≥ 1`). -/
structure AltArithCircuit (p n h : ℕ) where
  /-- Number of gates in the top `+` layer. -/
  outCount : ℕ
  /-- The layered alternating arithmetic DAG. -/
  layers : AltArithLayer p n h outCount
  /-- Designated output wire in the top `+` layer. -/
  output : Fin outCount

/-- Evaluate an `AltArithCircuit` on `x : Fin n → ZMod p`. -/
@[expose] def AltArithCircuit.eval {p n h : ℕ} (C : AltArithCircuit p n h)
    (x : Fin n → ZMod p) : ZMod p :=
  C.layers.eval x C.output

/-- Evaluate an `AltArithCircuit` on a Boolean vector `x : BitString n` (embedding `Bool` into
`{0, 1} ⊆ ZMod p`). -/
@[expose] def AltArithCircuit.evalBool {p n h : ℕ} (C : AltArithCircuit p n h)
    (x : Cslib.BitString n) : ZMod p :=
  C.eval (fun i => ((x i).toNat : ZMod p))

/-- Gate count of an `AltArithCircuit`. -/
@[expose] def AltArithCircuit.size {p n h : ℕ} (C : AltArithCircuit p n h) : ℕ :=
  C.layers.size

/-- Characterization of `ArithMulGate.eval`. -/
theorem ArithMulGate.eval_eq {p prev : ℕ} (g : ArithMulGate p prev) (v : Fin prev → ZMod p) :
    g.eval v = g.const * ∏ a : Fin g.arity, v (g.wires a) := rfl

/-- Characterization of `ArithAddGate.eval`. -/
theorem ArithAddGate.eval_eq {p prev : ℕ} (g : ArithAddGate p prev) (v : Fin prev → ZMod p) :
    g.eval v = g.const + ∑ a : Fin g.arity, g.coeffs a * v (g.wires a) := rfl

/-- Size of the input layer of an `AltArithLayer`. -/
@[simp] theorem AltArithLayer.size_inputs {p n : ℕ} :
    (AltArithLayer.inputs : AltArithLayer p n 0 n).size = 0 := rfl

/-- Size of a `step` layer of an `AltArithLayer`. -/
@[simp] theorem AltArithLayer.size_step {p n h prev mCount aCount : ℕ}
    (base : AltArithLayer p n h prev) (mulGates : Fin mCount → ArithMulGate p prev)
    (addGates : Fin aCount → ArithAddGate p mCount) :
    (AltArithLayer.step base mCount aCount mulGates addGates).size =
      base.size + mCount + aCount := rfl

/-- Evaluation of the input layer of an `AltArithLayer`. -/
@[simp] theorem AltArithLayer.eval_inputs {p n : ℕ} (x : Fin n → ZMod p) :
    (AltArithLayer.inputs : AltArithLayer p n 0 n).eval x = x := rfl

/-- Evaluation of a `step` layer of an `AltArithLayer`. -/
@[simp] theorem AltArithLayer.eval_step {p n h prev mCount aCount : ℕ}
    (base : AltArithLayer p n h prev) (mulGates : Fin mCount → ArithMulGate p prev)
    (addGates : Fin aCount → ArithAddGate p mCount) (x : Fin n → ZMod p) (a : Fin aCount) :
    (AltArithLayer.step base mCount aCount mulGates addGates).eval x a =
      (addGates a).eval (fun j => (mulGates j).eval (base.eval x)) := rfl

/-- Characterization of `AltArithCircuit.evalBool`. -/
theorem AltArithCircuit.evalBool_eq {p n h : ℕ} (C : AltArithCircuit p n h)
    (x : Cslib.BitString n) :
    C.evalBool x = C.eval (fun i => ((x i).toNat : ZMod p)) := rfl

/-- Characterization of `AltArithCircuit.size`. -/
theorem AltArithCircuit.size_eq {p n h : ℕ} (C : AltArithCircuit p n h) :
    C.size = C.layers.size := rfl

/-! ### Compiling Witness for the Lemma 13 Output-Gate Orientation (`Π ∘ Σ` Counterexample) -/

/-- **Lemma 13 counterexample (`d = 2, p = 2, n = 3, i = 2`)**: No depth-2 `Π ∘ Σ` arithmetic
circuit over `ZMod 2` (product of affine-linear forms) computes the elementary symmetric polynomial
`e₂(x₀, x₁, x₂) = x₀ x₁ + x₀ x₂ + x₁ x₂` on `{0, 1}³`. Hence Lemma 13 holds with `+` at the
output (`Σ ∘ Π`), matching the hypothesis of Lemmas 20 and 21. -/
theorem lemma13_depth2_mul_counterexample :
    ¬ ∃ (k : ℕ) (c : Fin k → ZMod 2) (a : Fin k → Fin 3 → ZMod 2),
      ∀ x : Fin 3 → ZMod 2,
        (∏ j : Fin k, (c j + ∑ r : Fin 3, a j r * x r)) =
          x 0 * x 1 + x 0 * x 2 + x 1 * x 2 := by
  rintro ⟨k, c, a, h⟩
  have h111 : (∏ j : Fin k, (c j + a j 0 + a j 1 + a j 2)) = 1 := by
    have h0 := h (fun _ => 1)
    simp only [Fin.sum_univ_three, mul_one] at h0
    have hrhs : (1 : ZMod 2) + 1 + 1 = 1 := by decide
    rw [hrhs] at h0
    convert h0 using 2 with j
    ring
  have h110 : (∏ j : Fin k, (c j + a j 0 + a j 1)) = 1 := by
    have h0 := h (fun r => if r = 2 then 0 else 1)
    convert h0 using 2 with j
    · simp only [Fin.sum_univ_three, Fin.isValue, show (0 : Fin 3) ≠ 2 by decide,
        show (1 : Fin 3) ≠ 2 by decide, ↓reduceIte, mul_one, mul_zero, add_zero]
      ring
    · decide
  have h101 : (∏ j : Fin k, (c j + a j 0 + a j 2)) = 1 := by
    have h0 := h (fun r => if r = 1 then 0 else 1)
    convert h0 using 2 with j
    · simp only [Fin.sum_univ_three, Fin.isValue, show (0 : Fin 3) ≠ 1 by decide,
        show (2 : Fin 3) ≠ 1 by decide, ↓reduceIte, mul_one, mul_zero, add_zero]
      ring
    · decide
  have h011 : (∏ j : Fin k, (c j + a j 1 + a j 2)) = 1 := by
    have h0 := h (fun r => if r = 0 then 0 else 1)
    convert h0 using 2 with j
    · simp only [Fin.sum_univ_three, Fin.isValue, show (1 : Fin 3) ≠ 0 by decide,
        show (2 : Fin 3) ≠ 0 by decide, ↓reduceIte, mul_one, mul_zero]
      ring
    · decide
  have hprod_one : ∀ (f : Fin k → ZMod 2), (∏ j, f j) = 1 → ∀ j, f j = 1 := by
    intro f hf j
    by_contra hne
    have h0 : f j = 0 := by
      have hlt : (f j).val < 2 := ZMod.val_lt (f j)
      have hv1 : (f j).val ≠ 1 := fun h1 => hne (by rw [← ZMod.natCast_zmod_val (f j), h1]; rfl)
      have hv0 : (f j).val = 0 := by omega
      rw [← ZMod.natCast_zmod_val (f j), hv0]; rfl
    have hzero : (∏ i, f i) = 0 := Finset.prod_eq_zero (mem_univ j) h0
    rw [hzero] at hf
    exact zero_ne_one hf
  have hc_one : ∀ j : Fin k, c j = 1 := by
    intro j
    have e1 := hprod_one _ h111 j
    have e2 := hprod_one _ h110 j
    have e3 := hprod_one _ h101 j
    have e4 := hprod_one _ h011 j
    have ha2 : a j 2 = 0 := by linear_combination e1 - e2
    have ha1 : a j 1 = 0 := by linear_combination e1 - e3
    have ha0 : a j 0 = 0 := by linear_combination e1 - e4
    linear_combination e1 - ha0 - ha1 - ha2
  have h000 : (∏ j : Fin k, c j) = 0 := by
    have h0 := h (fun _ => 0)
    simpa [Fin.sum_univ_three] using h0
  have h1 : (∏ j : Fin k, c j) = 1 := by simp [hc_one]
  rw [h1] at h000
  exact one_ne_zero h000

/-! ### Lemma 13: Alternating Arithmetic Circuits for Elementary Symmetric Polynomials -/

/-- The `k`-th elementary symmetric polynomial over the sub-interval `[l, r)` of `Fin n`. -/
@[expose] def esymmInterval {p n : ℕ} (x : Fin n → ZMod p) (l r k : ℕ) : ZMod p :=
  ∑ S ∈ ((Finset.univ : Finset (Fin n)).filter fun u => l ≤ u.val ∧ u.val < r).powersetCard k,
    ∏ u ∈ S, x u

/-- On the full interval `[0, n)`, `esymmInterval x 0 n k` agrees with
`MvPolynomial.eval x (MvPolynomial.esymm (Fin n) (ZMod p) k)`. -/
theorem esymmInterval_full {p n : ℕ} (x : Fin n → ZMod p) (k : ℕ) :
    esymmInterval x 0 n k = MvPolynomial.eval x (MvPolynomial.esymm (Fin n) (ZMod p) k) := by
  simp only [esymmInterval, MvPolynomial.esymm, map_sum, map_prod, MvPolynomial.eval_X]
  congr 1
  ext S
  simp only [Finset.mem_powersetCard, Finset.subset_iff, Finset.mem_filter, Finset.mem_univ,
    true_and, Nat.zero_le, Fin.is_lt, and_self, implies_true]

/-- Helper: `Nat.choose n k ≤ (n + 1) ^ k` for all `n, k`. -/
private lemma nat_choose_le_succ_pow (n k : ℕ) : n.choose k ≤ (n + 1) ^ k :=
  calc n.choose k ≤ n.descFactorial k := by
        rw [Nat.descFactorial_eq_factorial_mul_choose]
        exact Nat.le_mul_of_pos_left _ (Nat.factorial_pos k)
    _ ≤ n ^ k := Nat.descFactorial_le_pow n k
    _ ≤ (n + 1) ^ k := Nat.pow_le_pow_left (Nat.le_succ n) k

/-- Helper: `S.sort (· ≤ ·)` is strictly increasing on a `Finset (Fin n)`. -/
private lemma sort_pairwise_lt {n : ℕ} (S : Finset (Fin n)) :
    (S.sort (· ≤ ·)).Pairwise (· < ·) := by
  have hle : (S.sort (· ≤ ·)).Pairwise (· ≤ ·) := S.pairwise_sort (· ≤ ·)
  have hnd : (S.sort (· ≤ ·)).Nodup := S.sort_nodup (· ≤ ·)
  exact (hle.and hnd).imp fun {a b} ⟨hab, hne⟩ => lt_of_le_of_ne hab hne

/-- Single-pivot splitting of `esymmInterval x l r (s + 1 + m)` at the `(s + 1)`-th element. -/
private lemma esymmInterval_split_one {p n : ℕ} (x : Fin n → ZMod p) (l r s m : ℕ) :
    esymmInterval x l r (s + 1 + m) =
      ∑ u ∈ (Finset.univ : Finset (Fin n)).filter (fun u => l ≤ u.val ∧ u.val < r),
        x u * esymmInterval x l u.val s * esymmInterval x (u.val + 1) r m := by
  let I : Finset (Fin n) := Finset.univ.filter fun u => l ≤ u.val ∧ u.val < r
  let As (u : Fin n) : Finset (Finset (Fin n)) :=
    (Finset.univ.filter fun a : Fin n => l ≤ a.val ∧ a.val < u.val).powersetCard s
  let Bs (u : Fin n) : Finset (Finset (Fin n)) :=
    (Finset.univ.filter fun b : Fin n => u.val + 1 ≤ b.val ∧ b.val < r).powersetCard m
  let T := (u : Fin n) × Finset (Fin n) × Finset (Fin n)
  let dom : Finset T := I.sigma fun u => (As u) ×ˢ (Bs u)
  have hmem_dom : ∀ (u : Fin n) (A B : Finset (Fin n)), (⟨u, (A, B)⟩ : T) ∈ dom ↔
      (l ≤ u.val ∧ u.val < r) ∧
      (∀ a ∈ A, l ≤ a.val ∧ a.val < u.val) ∧ #A = s ∧
      (∀ b ∈ B, u.val + 1 ≤ b.val ∧ b.val < r) ∧ #B = m := by
    intro u A B
    rw [show (⟨u, (A, B)⟩ ∈ dom) ↔ u ∈ I ∧ (A, B) ∈ As u ×ˢ Bs u from Finset.mem_sigma]
    rw [Finset.mem_product]
    simp only [I, As, Bs, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_powersetCard,
      Finset.subset_iff]
    tauto
  have hrhs :
      (∑ u ∈ I, x u * esymmInterval x l u.val s * esymmInterval x (u.val + 1) r m) =
      ∑ t ∈ dom, (x t.1 * ∏ a ∈ t.2.1, x a) * ∏ b ∈ t.2.2, x b := by
    have h1 :
        (∑ u ∈ I, x u * esymmInterval x l u.val s * esymmInterval x (u.val + 1) r m) =
        ∑ u ∈ I, ∑ A ∈ As u, ∑ B ∈ Bs u, (x u * ∏ a ∈ A, x a) * ∏ b ∈ B, x b := by
      refine Finset.sum_congr rfl fun u _ => ?_
      simp only [esymmInterval, As, Bs, Finset.mul_sum, Finset.sum_mul]
      rw [Finset.sum_comm]
    rw [h1, Finset.sum_sigma]
    refine Finset.sum_congr rfl fun u _ => ?_
    rw [Finset.sum_product]
  rw [hrhs, esymmInterval]
  symm
  refine Finset.sum_bij (fun (t : T) _ => insert t.1 (t.2.1 ∪ t.2.2)) ?_ ?_ ?_ ?_
  · intro ⟨u, A, B⟩ ht
    obtain ⟨⟨hlu, hur⟩, hAsub, hAcard, hBsub, hBcard⟩ := (hmem_dom u A B).1 ht
    have hdisj : Disjoint A B := Finset.disjoint_left.2 fun a ha hb => by
      have ha' := hAsub a ha; have hb' := hBsub a hb; omega
    have huAB : u ∉ A ∪ B := by
      intro hu
      rcases Finset.mem_union.1 hu with hA | hB
      · have := hAsub u hA; omega
      · have := hBsub u hB; omega
    rw [Finset.mem_powersetCard]
    refine ⟨?_, ?_⟩
    · intro z hz
      simp only [Finset.mem_insert, Finset.mem_union] at hz
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      rcases hz with rfl | hA | hB
      · exact ⟨hlu, hur⟩
      · have := hAsub z hA; omega
      · have := hBsub z hB; omega
    · rw [Finset.card_insert_of_notMem huAB, Finset.card_union_of_disjoint hdisj, hAcard, hBcard]
      omega
  · intro ⟨u₁, A₁, B₁⟩ h1 ⟨u₂, A₂, B₂⟩ h2 heq
    obtain ⟨_, hA1sub, hA1card, hB1sub, _⟩ := (hmem_dom u₁ A₁ B₁).1 h1
    obtain ⟨_, hA2sub, hA2card, hB2sub, _⟩ := (hmem_dom u₂ A₂ B₂).1 h2
    have hlt1 : (insert u₁ (A₁ ∪ B₁)).filter (· < u₁) = A₁ := by
      ext z
      simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_union]
      constructor
      · rintro ⟨rfl | hA | hB, hlt⟩
        · exact absurd hlt (lt_irrefl _)
        · exact hA
        · have := hB1sub z hB; exact absurd hlt (by rw [Fin.lt_def]; omega)
      · intro hA
        have := hA1sub z hA; exact ⟨Or.inr (Or.inl hA), by rw [Fin.lt_def]; omega⟩
    have hlt2 : (insert u₂ (A₂ ∪ B₂)).filter (· < u₂) = A₂ := by
      ext z
      simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_union]
      constructor
      · rintro ⟨rfl | hA | hB, hlt⟩
        · exact absurd hlt (lt_irrefl _)
        · exact hA
        · have := hB2sub z hB; exact absurd hlt (by rw [Fin.lt_def]; omega)
      · intro hA
        have := hA2sub z hA; exact ⟨Or.inr (Or.inl hA), by rw [Fin.lt_def]; omega⟩
    have hu_eq : u₁ = u₂ := by
      by_contra hne
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · have hsub : insert u₁ A₁ ⊆ (insert u₂ (A₂ ∪ B₂)).filter (· < u₂) := by
          intro z hz
          rw [Finset.mem_filter]
          have hz' : z ∈ insert u₁ (A₁ ∪ B₁) := by
            simp only [Finset.mem_insert, Finset.mem_union] at hz ⊢
            rcases hz with rfl | hA <;> [exact Or.inl rfl; exact Or.inr (Or.inl hA)]
          rw [heq] at hz'
          refine ⟨hz', ?_⟩
          rcases Finset.mem_insert.1 hz with rfl | hA
          · exact hlt
          · have := hA1sub z hA; exact lt_trans (by rw [Fin.lt_def]; omega) hlt
        have hu1A1 : u₁ ∉ A₁ := fun hu => by have := hA1sub u₁ hu; omega
        have hle := Finset.card_le_card hsub
        rw [Finset.card_insert_of_notMem hu1A1, hA1card, hlt2, hA2card] at hle
        omega
      · have hsub : insert u₂ A₂ ⊆ (insert u₁ (A₁ ∪ B₁)).filter (· < u₁) := by
          intro z hz
          rw [Finset.mem_filter]
          have hz' : z ∈ insert u₂ (A₂ ∪ B₂) := by
            simp only [Finset.mem_insert, Finset.mem_union] at hz ⊢
            rcases hz with rfl | hA <;> [exact Or.inl rfl; exact Or.inr (Or.inl hA)]
          rw [← heq] at hz'
          refine ⟨hz', ?_⟩
          rcases Finset.mem_insert.1 hz with rfl | hA
          · exact hgt
          · have := hA2sub z hA; exact lt_trans (by rw [Fin.lt_def]; omega) hgt
        have hu2A2 : u₂ ∉ A₂ := fun hu => by have := hA2sub u₂ hu; omega
        have hle := Finset.card_le_card hsub
        rw [Finset.card_insert_of_notMem hu2A2, hA2card, hlt1, hA1card] at hle
        omega
    subst hu_eq
    have hAeq : A₁ = A₂ := by rw [← hlt1, heq, hlt2]
    have hgt1 : (insert u₁ (A₁ ∪ B₁)).filter (u₁ < ·) = B₁ := by
      ext z
      simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_union]
      constructor
      · rintro ⟨rfl | hA | hB, hgt⟩
        · exact absurd hgt (lt_irrefl _)
        · have := hA1sub z hA; exact absurd hgt (by rw [Fin.lt_def]; omega)
        · exact hB
      · intro hB
        have := hB1sub z hB; exact ⟨Or.inr (Or.inr hB), by rw [Fin.lt_def]; omega⟩
    have hgt2 : (insert u₁ (A₂ ∪ B₂)).filter (u₁ < ·) = B₂ := by
      ext z
      simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_union]
      constructor
      · rintro ⟨rfl | hA | hB, hgt⟩
        · exact absurd hgt (lt_irrefl _)
        · have := hA2sub z hA; exact absurd hgt (by rw [Fin.lt_def]; omega)
        · exact hB
      · intro hB
        have := hB2sub z hB; exact ⟨Or.inr (Or.inr hB), by rw [Fin.lt_def]; omega⟩
    have hBeq : B₁ = B₂ := by rw [← hgt1, heq, hgt2]
    subst hAeq; subst hBeq; rfl
  · intro S hS
    rw [Finset.mem_powersetCard] at hS
    rcases hS with ⟨hSsub, hScard⟩
    let v := S.sort (· ≤ ·)
    have hv_len : v.length = s + 1 + m := by rw [Finset.length_sort, hScard]
    have hs_lt : s < v.length := by omega
    let u := v[s]'hs_lt
    have huS : u ∈ S := (Finset.mem_sort (· ≤ ·)).1 (List.getElem_mem hs_lt)
    have huI : l ≤ u.val ∧ u.val < r := (Finset.mem_filter.1 (hSsub huS)).2
    let A := S.filter (· < u)
    let B := S.filter (u < ·)
    have hv_sorted : v.Pairwise (· < ·) := sort_pairwise_lt S
    have hA_card : #A = s := by
      have hmemA : ∀ z : Fin n, z ∈ A ↔ ∃ i : Fin v.length, i.val < s ∧ v[i.val] = z := by
        intro z
        simp only [A, Finset.mem_filter]
        constructor
        · rintro ⟨hzS, hzu⟩
          obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.1 ((Finset.mem_sort (· ≤ ·)).2 hzS)
          refine ⟨⟨i, hi⟩, ?_, rfl⟩
          by_contra hge
          push Not at hge
          rcases eq_or_lt_of_le hge with rfl | hgt
          · exact lt_irrefl _ hzu
          · exact not_lt_of_gt hzu (List.pairwise_iff_getElem.1 hv_sorted s i hs_lt hi hgt)
        · rintro ⟨⟨i, hi⟩, hlt, rfl⟩
          exact ⟨(Finset.mem_sort (· ≤ ·)).1 (List.getElem_mem hi),
            List.pairwise_iff_getElem.1 hv_sorted i s hi hs_lt hlt⟩
      let getA : Fin s → Fin n := fun j => v[j.val]'(lt_trans j.isLt hs_lt)
      have hA_eq : A = (Finset.univ : Finset (Fin s)).image getA := by
        ext z
        rw [hmemA, Finset.mem_image]
        constructor
        · rintro ⟨⟨i, hi⟩, hlt, rfl⟩
          exact ⟨⟨i, hlt⟩, Finset.mem_univ _, rfl⟩
        · rintro ⟨⟨i, hlt⟩, _, rfl⟩
          exact ⟨⟨i, lt_trans hlt hs_lt⟩, hlt, rfl⟩
      rw [hA_eq, Finset.card_image_of_injective]
      · simp
      · intro ⟨i₁, hi₁⟩ ⟨i₂, hi₂⟩ heq
        ext; dsimp only [getA] at heq
        by_contra hne
        rcases lt_or_gt_of_ne hne with hlt | hgt
        · exact ne_of_lt (List.pairwise_iff_getElem.1 hv_sorted i₁ i₂
            (lt_trans hi₁ hs_lt) (lt_trans hi₂ hs_lt) hlt) heq
        · exact ne_of_gt (List.pairwise_iff_getElem.1 hv_sorted i₂ i₁
            (lt_trans hi₂ hs_lt) (lt_trans hi₁ hs_lt) hgt) heq
    have hS_eq : insert u (A ∪ B) = S := by
      ext z
      simp only [A, B, Finset.mem_insert, Finset.mem_union, Finset.mem_filter]
      constructor
      · rintro (rfl | ⟨hz, _⟩ | ⟨hz, _⟩) <;> assumption
      · intro hz
        rcases lt_trichotomy z u with hlt | rfl | hgt
        · exact Or.inr (Or.inl ⟨hz, hlt⟩)
        · exact Or.inl rfl
        · exact Or.inr (Or.inr ⟨hz, hgt⟩)
    have hdisj : Disjoint A B := Finset.disjoint_left.2 fun z hA hB =>
      lt_asymm (Finset.mem_filter.1 hA).2 (Finset.mem_filter.1 hB).2
    have huAB : u ∉ A ∪ B := by simp [A, B]
    have hB_card : #B = m := by
      have hc := congrArg Finset.card hS_eq
      rw [Finset.card_insert_of_notMem huAB, Finset.card_union_of_disjoint hdisj,
        hA_card, hScard] at hc
      omega
    refine ⟨⟨u, A, B⟩, (hmem_dom u A B).2 ⟨huI, ?_, hA_card, ?_, hB_card⟩, hS_eq⟩
    · intro z hz
      have ⟨hzS, hzu⟩ := Finset.mem_filter.1 hz
      have hzI := (Finset.mem_filter.1 (hSsub hzS)).2
      exact ⟨hzI.1, by rw [Fin.lt_def] at hzu; omega⟩
    · intro z hz
      have ⟨hzS, huz⟩ := Finset.mem_filter.1 hz
      have hzI := (Finset.mem_filter.1 (hSsub hzS)).2
      exact ⟨by rw [Fin.lt_def] at huz; omega, hzI.2⟩
  · intro ⟨u, A, B⟩ ht
    obtain ⟨_, hAsub, _, hBsub, _⟩ := (hmem_dom u A B).1 ht
    have hdisj : Disjoint A B := Finset.disjoint_left.2 fun a ha hb => by
      have ha' := hAsub a ha; have hb' := hBsub a hb; omega
    have huAB : u ∉ A ∪ B := by
      intro hu
      rcases Finset.mem_union.1 hu with hA | hB
      · have := hAsub u hA; omega
      · have := hBsub u hB; omega
    rw [Finset.prod_insert huAB, Finset.prod_union hdisj, mul_assoc]

/-- Pivot-splitting identity for elementary symmetric polynomials on an interval `[l, r)`:
splitting `k = q * (s + 1) + rem` at `q` strictly increasing pivots `p_1 < ... < p_q` in `[l, r)`
decomposes `esymmInterval x l r k` into products of `x_{p_t}` and sub-interval elementary symmetric
polynomials of degrees `s` and `rem`. -/
theorem esymmInterval_pivot_split {p n : ℕ} (x : Fin n → ZMod p) (l r s rem : ℕ) :
    ∀ q : ℕ,
      esymmInterval x l r (q * (s + 1) + rem) =
        ∑ piv ∈ ((Finset.univ : Finset (Fin n)).filter
            fun u => l ≤ u.val ∧ u.val < r).powersetCard q,
          (∏ u ∈ piv, x u) *
          (let v := (piv.sort (· ≤ ·)).map Fin.val
           (∏ t : Fin q,
             let lo := if t.val = 0 then l else v.getD (t.val - 1) 0 + 1
             let hi := v.getD t.val 0
             esymmInterval x lo hi s) *
           (let lastLo := if q = 0 then l else v.getD (q - 1) 0 + 1
            esymmInterval x lastLo r rem)) := by
  intro q
  induction q generalizing l with
  | zero =>
    simp only [zero_mul, zero_add, Finset.powersetCard_zero, Finset.sum_singleton,
      Finset.prod_empty, one_mul, Finset.univ_eq_empty, ↓reduceIte]
  | succ q ih =>
    let I : Finset (Fin n) := Finset.univ.filter fun u => l ≤ u.val ∧ u.val < r
    have hk_eq : (q + 1) * (s + 1) + rem = s + 1 + (q * (s + 1) + rem) := by ring
    rw [hk_eq, esymmInterval_split_one]
    have hrew :
        (∑ u ∈ I, x u * esymmInterval x l u.val s *
          esymmInterval x (u.val + 1) r (q * (s + 1) + rem)) =
        ∑ u ∈ I, ∑ piv' ∈ (Finset.univ.filter
            fun w : Fin n => u.val + 1 ≤ w.val ∧ w.val < r).powersetCard q,
          (x u * ∏ w ∈ piv', x w) *
          (esymmInterval x l u.val s *
            (let v' := (piv'.sort (· ≤ ·)).map Fin.val
             (∏ t : Fin q,
               let lo := if t.val = 0 then u.val + 1 else v'.getD (t.val - 1) 0 + 1
               let hi := v'.getD t.val 0
               esymmInterval x lo hi s) *
             (let lastLo := if q = 0 then u.val + 1 else v'.getD (q - 1) 0 + 1
              esymmInterval x lastLo r rem))) := by
      refine Finset.sum_congr rfl fun u _ => ?_
      rw [ih (u.val + 1), Finset.mul_sum]
      refine Finset.sum_congr rfl fun piv' _ => by ring
    rw [hrew]
    let fSig : ((u : Fin n) × Finset (Fin n)) → ZMod p := fun pair =>
      (x pair.1 * ∏ w ∈ pair.2, x w) *
        (esymmInterval x l pair.1.val s *
          ((let v' := (pair.2.sort (· ≤ ·)).map Fin.val
            ∏ t : Fin q,
              let lo := if t.val = 0 then pair.1.val + 1 else v'.getD (t.val - 1) 0 + 1
              let hi := v'.getD t.val 0
              esymmInterval x lo hi s) *
           (let v' := (pair.2.sort (· ≤ ·)).map Fin.val
            let lastLo := if q = 0 then pair.1.val + 1 else v'.getD (q - 1) 0 + 1
            esymmInterval x lastLo r rem)))
    change (∑ u ∈ I, ∑ piv' ∈ (Finset.univ.filter fun w : Fin n =>
        u.val + 1 ≤ w.val ∧ w.val < r).powersetCard q, fSig ⟨u, piv'⟩) = _
    rw [← Finset.sum_sigma]
    dsimp only [fSig]
    refine Finset.sum_bij (fun (pair : (u : Fin n) × Finset (Fin n)) _ => insert pair.1 pair.2)
      ?_ ?_ ?_ ?_
    · intro ⟨u, piv'⟩ hp
      have hp' := Finset.mem_sigma.1 hp
      dsimp only at hp'
      have huI := (Finset.mem_filter.1 hp'.1).2
      have ⟨hsub, hcard⟩ := Finset.mem_powersetCard.1 hp'.2
      have hu_nmem : u ∉ piv' := fun hu => by
        have := (Finset.mem_filter.1 (hsub hu)).2; omega
      rw [Finset.mem_powersetCard]
      refine ⟨?_, by rw [Finset.card_insert_of_notMem hu_nmem, hcard]⟩
      intro z hz
      rcases Finset.mem_insert.1 hz with rfl | hz'
      · exact Finset.mem_filter.2 ⟨Finset.mem_univ _, huI⟩
      · have := (Finset.mem_filter.1 (hsub hz')).2
        exact Finset.mem_filter.2 ⟨Finset.mem_univ _, by omega, this.2⟩
    · intro ⟨u₁, piv₁⟩ h1 ⟨u₂, piv₂⟩ h2 heq
      have h1' := Finset.mem_sigma.1 h1
      have h2' := Finset.mem_sigma.1 h2
      dsimp only at h1' h2'
      have hsub1 := (Finset.mem_powersetCard.1 h1'.2).1
      have hsub2 := (Finset.mem_powersetCard.1 h2'.2).1
      have hmin1 : ∀ z ∈ insert u₁ piv₁, u₁ ≤ z := fun z hz => by
        rcases Finset.mem_insert.1 hz with rfl | hz'
        · exact le_rfl
        · have := (Finset.mem_filter.1 (hsub1 hz')).2; rw [Fin.le_def]; omega
      have hmin2 : ∀ z ∈ insert u₂ piv₂, u₂ ≤ z := fun z hz => by
        rcases Finset.mem_insert.1 hz with rfl | hz'
        · exact le_rfl
        · have := (Finset.mem_filter.1 (hsub2 hz')).2; rw [Fin.le_def]; omega
      have hu_eq : u₁ = u₂ := le_antisymm
        (hmin1 u₂ (heq ▸ Finset.mem_insert_self u₂ piv₂))
        (hmin2 u₁ (heq.symm ▸ Finset.mem_insert_self u₁ piv₁))
      subst hu_eq
      have hu1 : u₁ ∉ piv₁ := fun hu => by
        have := (Finset.mem_filter.1 (hsub1 hu)).2; omega
      have hu2 : u₁ ∉ piv₂ := fun hu => by
        have := (Finset.mem_filter.1 (hsub2 hu)).2; omega
      have hpiv_eq : piv₁ = piv₂ := by
        have := congrArg (Finset.erase · u₁) heq
        simpa [Finset.erase_insert hu1, Finset.erase_insert hu2] using this
      subst hpiv_eq; rfl
    · intro piv hpiv
      rw [Finset.mem_powersetCard] at hpiv
      rcases hpiv with ⟨hsub, hcard⟩
      have hne : piv.Nonempty := Finset.card_pos.1 (by omega)
      let u := piv.min' hne
      let piv' := piv.erase u
      have hu_mem : u ∈ piv := Finset.min'_mem piv hne
      have huI : u ∈ I := hsub hu_mem
      refine ⟨⟨u, piv'⟩, ?_, Finset.insert_erase hu_mem⟩
      rw [Finset.mem_sigma, Finset.mem_powersetCard]
      dsimp only
      refine ⟨huI, ?_, by rw [Finset.card_erase_of_mem hu_mem, hcard]; omega⟩
      intro z hz
      have hne_z := (Finset.mem_erase.1 hz).1
      have hz_piv := (Finset.mem_erase.1 hz).2
      have hlt_z : u < z := lt_of_le_of_ne (Finset.min'_le piv z hz_piv) (Ne.symm hne_z)
      have hzI := (Finset.mem_filter.1 (hsub hz_piv)).2
      exact Finset.mem_filter.2 ⟨Finset.mem_univ _, by rw [Fin.lt_def] at hlt_z; omega, hzI.2⟩
    · intro ⟨u, piv'⟩ hp
      have hp' := Finset.mem_sigma.1 hp
      dsimp only at hp'
      have ⟨hsub, _⟩ := Finset.mem_powersetCard.1 hp'.2
      have hu_nmem : u ∉ piv' := fun hu => by
        have := (Finset.mem_filter.1 (hsub hu)).2; omega
      have hsort : (insert u piv').sort (· ≤ ·) = u :: piv'.sort (· ≤ ·) := by
        refine List.Perm.eq_of_pairwise (fun _ _ _ _ => le_antisymm)
          (Finset.pairwise_sort _ _) ?_ ?_
        · rw [List.pairwise_cons]
          refine ⟨fun z hz => ?_, Finset.pairwise_sort _ _⟩
          have hz' := (Finset.mem_sort (· ≤ ·)).1 hz
          have := (Finset.mem_filter.1 (hsub hz')).2
          rw [Fin.le_def]; omega
        · exact ((Finset.sort_perm_toList _ _).trans (Finset.toList_insert hu_nmem)).trans
            (List.Perm.cons u (Finset.sort_perm_toList _ _).symm)
      rw [Finset.prod_insert hu_nmem, hsort, List.map_cons]
      congr 1
      rw [Fin.prod_univ_succ]
      simp only [Fin.val_zero, ↓reduceIte, List.getD_cons_zero]
      rw [mul_assoc]
      congr 1
      congr 1
      · refine Finset.prod_congr rfl fun t _ => ?_
        simp only [Fin.val_succ, Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte,
          Nat.add_sub_cancel, List.getD_cons_succ]
        by_cases ht0 : t.val = 0
        · simp [ht0]
        · simp only [ht0, ↓reduceIte]
          obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero ht0
          simp [hm]
      · by_cases hq0 : q = 0
        · subst hq0; simp
        · simp only [hq0, ↓reduceIte, Nat.add_eq_zero_iff, one_ne_zero, and_false,
            Nat.add_sub_cancel]
          obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero hq0
          simp [hm]

/-- **Core inductive builder for Lemma 13**: for every prime `p`, input length `n`, branching
factor `B ≥ 2`, and depth parameter `h ≥ 1`, there is an `AltArithLayer p n h outCount` that
simultaneously computes `esymmInterval x l r k` for all `l, r ≤ n` and all `k < B ^ h`, with
`size ≤ h * (n + 1) ^ 2 * B ^ h * ((n + 1) ^ B + 1)`. -/
theorem exists_altArithLayer_esymm_all (p n B : ℕ) (hB : 2 ≤ B) :
    ∀ h : ℕ, 1 ≤ h →
      ∃ (outCount : ℕ) (L : AltArithLayer p n h outCount)
        (idx : Fin (n + 1) → Fin (n + 1) → Fin (B ^ h) → Fin outCount),
        L.size ≤ h * (n + 1) ^ 2 * B ^ h * ((n + 1) ^ B + 1) ∧
        ∀ (x : Fin n → ZMod p) (l r : Fin (n + 1)) (k : Fin (B ^ h)),
          L.eval x (idx l r k) = esymmInterval x l.val r.val k.val := by
  intro h hh
  induction h with
  | zero => omega
  | succ h' ih =>
    cases h' with
    | zero =>
      let key := Fin (n + 1) × Fin (n + 1) × Fin (B ^ 1)
      let outCount := Fintype.card key
      let eOut : Fin outCount ≃ key := (Fintype.equivFinOfCardEq rfl).symm
      let subSet (c : key) : Finset (Finset (Fin n)) :=
        ((Finset.univ : Finset (Fin n)).filter
          fun u => c.1.val ≤ u.val ∧ u.val < c.2.1.val).powersetCard c.2.2.val
      let mulKey := Σ c : key, { S : Finset (Fin n) // S ∈ subSet c }
      let mCount := Fintype.card mulKey
      let eMul : Fin mCount ≃ mulKey := (Fintype.equivFinOfCardEq rfl).symm
      let eElem (S : Finset (Fin n)) : Fin #S ≃ { u : Fin n // u ∈ S } :=
        (Fintype.equivFinOfCardEq (Fintype.card_coe S)).symm
      let mulGates (j : Fin mCount) : ArithMulGate p n :=
        let S := (eMul j).2.1
        { const := 1, arity := #S, wires := fun a => (eElem S a).1 }
      let eSub (c : key) : Fin #(subSet c) ≃ { S : Finset (Fin n) // S ∈ subSet c } :=
        (Fintype.equivFinOfCardEq (Fintype.card_coe (subSet c))).symm
      let addGates (a : Fin outCount) : ArithAddGate p mCount :=
        let c := eOut a
        { const := 0
          arity := #(subSet c)
          coeffs := fun _ => 1
          wires := fun t => eMul.symm ⟨c, eSub c t⟩ }
      let L : AltArithLayer p n 1 outCount :=
        AltArithLayer.step AltArithLayer.inputs mCount outCount mulGates addGates
      have hsub_le : ∀ c : key, #(subSet c) ≤ (n + 1) ^ B := fun c => by
        calc #(subSet c)
            ≤ #((Finset.univ : Finset (Fin n)).powersetCard c.2.2.val) :=
              Finset.card_le_card (Finset.powersetCard_mono (Finset.filter_subset _ _))
          _ = n.choose c.2.2.val := by simp
          _ ≤ (n + 1) ^ c.2.2.val := nat_choose_le_succ_pow n c.2.2.val
          _ ≤ (n + 1) ^ B := Nat.pow_le_pow_right (Nat.succ_pos n) (by
              have := c.2.2.isLt; simp only [pow_one] at this; omega)
      have hout_eq : outCount = (n + 1) ^ 2 * B ^ 1 := by
        simp only [outCount, key, Fintype.card_prod, Fintype.card_fin]; ring
      have hm_le : mCount ≤ outCount * (n + 1) ^ B := by
        calc mCount = ∑ c : key, #(subSet c) := by
              simp [mCount, mulKey, Fintype.card_sigma, Fintype.card_coe]
          _ ≤ ∑ _c : key, (n + 1) ^ B := Finset.sum_le_sum fun c _ => hsub_le c
          _ = outCount * (n + 1) ^ B := by simp [outCount]
      refine ⟨outCount, L, fun l r k => eOut.symm (l, r, k), ?_, ?_⟩
      · simp only [L, AltArithLayer.size, zero_add]
        calc mCount + outCount ≤ outCount * (n + 1) ^ B + outCount := Nat.add_le_add_right hm_le _
          _ = outCount * ((n + 1) ^ B + 1) := by ring
          _ = 1 * (n + 1) ^ 2 * B ^ 1 * ((n + 1) ^ B + 1) := by rw [hout_eq]; ring
      · intro x l r k
        have hmul_val : ∀ j : Fin mCount,
            (mulGates j).eval x = ∏ u ∈ (eMul j).2.1, x u := by
          intro j
          simp only [mulGates, ArithMulGate.eval, one_mul]
          rw [← Finset.prod_attach (eMul j).2.1]
          exact Fintype.prod_equiv (eElem (eMul j).2.1) _ _ fun _ => rfl
        have hadd_val : ∀ a : Fin outCount,
            (addGates a).eval (fun j => (mulGates j).eval x) =
              ∑ S ∈ subSet (eOut a), ∏ u ∈ S, x u := by
          intro a
          simp only [ArithAddGate.eval, addGates, zero_add, one_mul]
          have hsum_eq :
              (∑ t : Fin #(subSet (eOut a)),
                (mulGates (eMul.symm ⟨eOut a, eSub (eOut a) t⟩)).eval x) =
              ∑ t : Fin #(subSet (eOut a)), ∏ u ∈ (eSub (eOut a) t).1, x u := by
            refine Finset.sum_congr rfl fun t _ => ?_
            rw [hmul_val, Equiv.apply_symm_apply]
          rw [hsum_eq, ← Finset.sum_attach (subSet (eOut a))]
          exact Fintype.sum_equiv (eSub (eOut a)) _ _ fun _ => rfl
        have hres := hadd_val (eOut.symm (l, r, k))
        rw [Equiv.apply_symm_apply] at hres
        exact hres
    | succ h0 =>
      let hPrev := h0 + 1
      obtain ⟨prevOut, Lprev, idxPrev, hszPrev, hevalPrev⟩ := ih (by omega)
      have hBh_pos : 0 < B ^ hPrev := Nat.pow_pos (by omega)
      let s : ℕ := B ^ hPrev - 1
      have hs_succ : s + 1 = B ^ hPrev := Nat.sub_add_cancel hBh_pos
      let key := Fin (n + 1) × Fin (n + 1) × Fin (B ^ (hPrev + 1))
      let outCount := Fintype.card key
      let eOut : Fin outCount ≃ key := (Fintype.equivFinOfCardEq rfl).symm
      let pivSet (c : key) : Finset (Finset (Fin n)) :=
        ((Finset.univ : Finset (Fin n)).filter
          fun u => c.1.val ≤ u.val ∧ u.val < c.2.1.val).powersetCard (c.2.2.val / B ^ hPrev)
      let mulKey := Σ c : key, { P : Finset (Fin n) // P ∈ pivSet c }
      let mCount := Fintype.card mulKey
      let eMul : Fin mCount ≃ mulKey := (Fintype.equivFinOfCardEq rfl).symm
      have hone_lt : 1 < B ^ hPrev := by
        calc 1 < 2 := by omega
          _ ≤ B := hB
          _ = B ^ 1 := (pow_one B).symm
          _ ≤ B ^ hPrev := Nat.pow_le_pow_right (by omega) (by omega)
      have hx_eq : ∀ (x : Fin n → ZMod p) (u : Fin n),
          Lprev.eval x (idxPrev ⟨u.val, by omega⟩ ⟨u.val + 1, by omega⟩ ⟨1, hone_lt⟩) = x u := by
        intro x u
        rw [hevalPrev]
        simp only [esymmInterval]
        have hfilt : (Finset.univ.filter fun w : Fin n => u.val ≤ w.val ∧ w.val < u.val + 1) =
            {u} := by
          ext w
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton,
            Fin.ext_iff]
          omega
        rw [hfilt, Finset.powersetCard_one]
        simp
      let mulGates (j : Fin mCount) : ArithMulGate p prevOut :=
        let c := (eMul j).1
        let P := (eMul j).2.1
        let hP := (eMul j).2.2
        let q := c.2.2.val / B ^ hPrev
        let rem := c.2.2.val % B ^ hPrev
        have hrem_lt : rem < B ^ hPrev := Nat.mod_lt _ hBh_pos
        have hs_lt : s < B ^ hPrev := by omega
        let v := P.sort (· ≤ ·)
        have hv_len : v.length = q := by
          rw [Finset.length_sort, (Finset.mem_powersetCard.1 hP).2]
        let vNat := v.map Fin.val
        { const := 1
          arity := q + q + 1
          wires := fun a =>
            if h1 : a.val < q then
              let u := v[a.val]'(by omega)
              idxPrev ⟨u.val, by omega⟩ ⟨u.val + 1, by omega⟩ ⟨1, hone_lt⟩
            else if h2 : a.val < q + q then
              let t := a.val - q
              let lo := if t = 0 then c.1.val else vNat.getD (t - 1) 0 + 1
              let hi := vNat.getD t 0
              idxPrev ⟨min lo n, by omega⟩ ⟨min hi n, by omega⟩ ⟨s, hs_lt⟩
            else
              let lastLo := if q = 0 then c.1.val else vNat.getD (q - 1) 0 + 1
              idxPrev ⟨min lastLo n, by omega⟩ c.2.1 ⟨rem, hrem_lt⟩ }
      let ePiv (c : key) : Fin #(pivSet c) ≃ { P : Finset (Fin n) // P ∈ pivSet c } :=
        (Fintype.equivFinOfCardEq (Fintype.card_coe (pivSet c))).symm
      let addGates (a : Fin outCount) : ArithAddGate p mCount :=
        let c := eOut a
        { const := 0
          arity := #(pivSet c)
          coeffs := fun _ => 1
          wires := fun t => eMul.symm ⟨c, ePiv c t⟩ }
      let L : AltArithLayer p n (hPrev + 1) outCount :=
        AltArithLayer.step Lprev mCount outCount mulGates addGates
      have hpiv_le : ∀ c : key, #(pivSet c) ≤ (n + 1) ^ B := fun c => by
        have hq_lt : c.2.2.val / B ^ hPrev < B := by
          rw [Nat.div_lt_iff_lt_mul hBh_pos]
          simpa [pow_succ'] using c.2.2.isLt
        calc #(pivSet c)
            ≤ #((Finset.univ : Finset (Fin n)).powersetCard (c.2.2.val / B ^ hPrev)) :=
              Finset.card_le_card (Finset.powersetCard_mono (Finset.filter_subset _ _))
          _ = n.choose (c.2.2.val / B ^ hPrev) := by simp
          _ ≤ (n + 1) ^ (c.2.2.val / B ^ hPrev) := nat_choose_le_succ_pow n _
          _ ≤ (n + 1) ^ B := Nat.pow_le_pow_right (Nat.succ_pos n) (by omega)
      have hout_eq : outCount = (n + 1) ^ 2 * B ^ (hPrev + 1) := by
        simp only [outCount, key, Fintype.card_prod, Fintype.card_fin]; ring
      have hm_le : mCount ≤ outCount * (n + 1) ^ B := by
        calc mCount = ∑ c : key, #(pivSet c) := by
              simp [mCount, mulKey, Fintype.card_sigma, Fintype.card_coe]
          _ ≤ ∑ _c : key, (n + 1) ^ B := Finset.sum_le_sum fun c _ => hpiv_le c
          _ = outCount * (n + 1) ^ B := by simp [outCount]
      refine ⟨outCount, L, fun l r k => eOut.symm (l, r, k), ?_, ?_⟩
      · simp only [L, AltArithLayer.size]
        have hprev_le :
            Lprev.size ≤ hPrev * (n + 1) ^ 2 * B ^ (hPrev + 1) * ((n + 1) ^ B + 1) := by
          refine hszPrev.trans ?_
          have hpow : B ^ hPrev ≤ B ^ (hPrev + 1) :=
            Nat.pow_le_pow_right (by omega) (Nat.le_succ hPrev)
          gcongr
        have hcur_le : mCount + outCount ≤ (n + 1) ^ 2 * B ^ (hPrev + 1) * ((n + 1) ^ B + 1) := by
          calc mCount + outCount ≤ outCount * (n + 1) ^ B + outCount := Nat.add_le_add_right hm_le _
            _ = outCount * ((n + 1) ^ B + 1) := by ring
            _ = (n + 1) ^ 2 * B ^ (hPrev + 1) * ((n + 1) ^ B + 1) := by rw [hout_eq]
        calc Lprev.size + mCount + outCount
            = Lprev.size + (mCount + outCount) := by ring
          _ ≤ hPrev * (n + 1) ^ 2 * B ^ (hPrev + 1) * ((n + 1) ^ B + 1) +
              (n + 1) ^ 2 * B ^ (hPrev + 1) * ((n + 1) ^ B + 1) := Nat.add_le_add hprev_le hcur_le
          _ = (hPrev + 1) * (n + 1) ^ 2 * B ^ (hPrev + 1) * ((n + 1) ^ B + 1) := by ring
      · intro x l r k
        have hmul_val : ∀ j : Fin mCount,
            let c := (eMul j).1
            let P := (eMul j).2.1
            let q := c.2.2.val / B ^ hPrev
            let rem := c.2.2.val % B ^ hPrev
            let vNat := (P.sort (· ≤ ·)).map Fin.val
            (mulGates j).eval (Lprev.eval x) =
              (∏ u ∈ P, x u) *
              ((∏ i : Fin q,
                  let lo := if i.val = 0 then c.1.val else vNat.getD (i.val - 1) 0 + 1
                  let hi := vNat.getD i.val 0
                  esymmInterval x lo hi s) *
                (let lastLo := if q = 0 then c.1.val else vNat.getD (q - 1) 0 + 1
                 esymmInterval x lastLo c.2.1.val rem)) := by
          intro j
          dsimp only
          let c := (eMul j).1
          let P := (eMul j).2.1
          let hP := (eMul j).2.2
          let q := c.2.2.val / B ^ hPrev
          let rem := c.2.2.val % B ^ hPrev
          have hP_card : #P = q := (Finset.mem_powersetCard.1 hP).2
          let v := P.sort (· ≤ ·)
          have hv_len : v.length = q := by rw [Finset.length_sort, hP_card]
          let vNat := v.map Fin.val
          have hvNat_le : ∀ idx : ℕ, idx < q → vNat.getD idx 0 < n := fun idx hidx => by
            have hlen : idx < vNat.length := by simp [vNat, hv_len, hidx]
            rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlen, Option.getD_some]
            simp only [vNat, List.getElem_map]
            exact (v[idx]'(by omega)).isLt
          have hs_lt : s < B ^ hPrev := Nat.sub_lt hBh_pos Nat.one_pos
          simp only [mulGates, ArithMulGate.eval, one_mul]
          rw [Fin.prod_univ_castSucc, Fin.prod_univ_add]
          have hfac1 :
              (∏ i : Fin q,
                Lprev.eval x
                  (if h1 : (Fin.castAdd q i).castSucc.val < q then
                    let u := v[(Fin.castAdd q i).castSucc.val]'(by omega)
                    idxPrev ⟨u.val, by omega⟩ ⟨u.val + 1, by omega⟩ ⟨1, hone_lt⟩
                  else if h2 : (Fin.castAdd q i).castSucc.val < q + q then
                    let idx := (Fin.castAdd q i).castSucc.val - q
                    let lo := if idx = 0 then c.1.val else vNat.getD (idx - 1) 0 + 1
                    let hi := vNat.getD idx 0
                    idxPrev ⟨min lo n, by omega⟩ ⟨min hi n, by omega⟩ ⟨s, hs_lt⟩
                  else
                    let lastLo := if q = 0 then c.1.val else vNat.getD (q - 1) 0 + 1
                    idxPrev ⟨min lastLo n, by omega⟩ c.2.1 ⟨rem, Nat.mod_lt _ hBh_pos⟩)) =
              ∏ u ∈ P, x u := by
            have h1 :
                (∏ i : Fin q,
                  Lprev.eval x
                    (if h1 : (Fin.castAdd q i).castSucc.val < q then
                      let u := v[(Fin.castAdd q i).castSucc.val]'(by omega)
                      idxPrev ⟨u.val, by omega⟩ ⟨u.val + 1, by omega⟩ ⟨1, hone_lt⟩
                    else if h2 : (Fin.castAdd q i).castSucc.val < q + q then
                      let idx := (Fin.castAdd q i).castSucc.val - q
                      let lo := if idx = 0 then c.1.val else vNat.getD (idx - 1) 0 + 1
                      let hi := vNat.getD idx 0
                      idxPrev ⟨min lo n, by omega⟩ ⟨min hi n, by omega⟩ ⟨s, hs_lt⟩
                    else
                      let lastLo := if q = 0 then c.1.val else vNat.getD (q - 1) 0 + 1
                      idxPrev ⟨min lastLo n, by omega⟩ c.2.1 ⟨rem, Nat.mod_lt _ hBh_pos⟩)) =
                ∏ i : Fin q, x (v[i.val]'(by omega)) := by
              refine Finset.prod_congr rfl fun i _ => ?_
              have hi : (Fin.castAdd q i).castSucc.val < q := by simp
              simp only [hi, ↓reduceDIte]
              exact hx_eq x _
            rw [h1]
            have hlist : (∏ i : Fin q, x (v[i.val]'(by omega))) = (v.map x).prod := by
              rw [← List.prod_ofFn]
              congr 1
              refine List.ext_getElem (by simp [hv_len]) fun i h1 h2 => ?_
              simp
            rw [hlist, ((Finset.sort_perm_toList P (· ≤ ·)).map x).prod_eq,
              ← Multiset.prod_coe, ← Multiset.map_coe, Finset.coe_toList,
              Finset.prod_eq_multiset_prod]
          have hfac2 :
              (∏ i : Fin q,
                Lprev.eval x
                  (if h1 : (Fin.natAdd q i).castSucc.val < q then
                    let u := v[(Fin.natAdd q i).castSucc.val]'(by omega)
                    idxPrev ⟨u.val, by omega⟩ ⟨u.val + 1, by omega⟩ ⟨1, hone_lt⟩
                  else if h2 : (Fin.natAdd q i).castSucc.val < q + q then
                    let idx := (Fin.natAdd q i).castSucc.val - q
                    let lo := if idx = 0 then c.1.val else vNat.getD (idx - 1) 0 + 1
                    let hi := vNat.getD idx 0
                    idxPrev ⟨min lo n, by omega⟩ ⟨min hi n, by omega⟩ ⟨s, hs_lt⟩
                  else
                    let lastLo := if q = 0 then c.1.val else vNat.getD (q - 1) 0 + 1
                    idxPrev ⟨min lastLo n, by omega⟩ c.2.1 ⟨rem, Nat.mod_lt _ hBh_pos⟩)) =
              ∏ i : Fin q,
                let lo := if i.val = 0 then c.1.val else vNat.getD (i.val - 1) 0 + 1
                let hi := vNat.getD i.val 0
                esymmInterval x lo hi s := by
            refine Finset.prod_congr rfl fun i _ => ?_
            have h1 : ¬ (Fin.natAdd q i).castSucc.val < q := by simp
            have h2 : (Fin.natAdd q i).castSucc.val < q + q := by simp
            simp only [h1, h2, ↓reduceDIte]
            rw [hevalPrev]
            simp only [Fin.val_castSucc, Fin.val_natAdd, Nat.add_sub_cancel_left]
            have hhi_le : vNat.getD i.val 0 ≤ n := le_of_lt (hvNat_le i.val i.isLt)
            have hlo_le : (if i.val = 0 then c.1.val else vNat.getD (i.val - 1) 0 + 1) ≤ n := by
              split_ifs with h0
              · omega
              · exact hvNat_le (i.val - 1) (by omega)
            rw [min_eq_left hlo_le, min_eq_left hhi_le]
          have hfac3 :
              Lprev.eval x
                (if h1 : (Fin.last (q + q)).val < q then
                  let u := v[(Fin.last (q + q)).val]'(by omega)
                  idxPrev ⟨u.val, by omega⟩ ⟨u.val + 1, by omega⟩ ⟨1, hone_lt⟩
                else if h2 : (Fin.last (q + q)).val < q + q then
                  let idx := (Fin.last (q + q)).val - q
                  let lo := if idx = 0 then c.1.val else vNat.getD (idx - 1) 0 + 1
                  let hi := vNat.getD idx 0
                  idxPrev ⟨min lo n, by omega⟩ ⟨min hi n, by omega⟩ ⟨s, hs_lt⟩
                else
                  let lastLo := if q = 0 then c.1.val else vNat.getD (q - 1) 0 + 1
                  idxPrev ⟨min lastLo n, by omega⟩ c.2.1 ⟨rem, Nat.mod_lt _ hBh_pos⟩) =
              (let lastLo := if q = 0 then c.1.val else vNat.getD (q - 1) 0 + 1
               esymmInterval x lastLo c.2.1.val rem) := by
            have h1 : ¬ (Fin.last (q + q)).val < q := by simp
            have h2 : ¬ (Fin.last (q + q)).val < q + q := by simp
            simp only [h1, h2, ↓reduceDIte]
            rw [hevalPrev]
            have hlo_le : (if q = 0 then c.1.val else vNat.getD (q - 1) 0 + 1) ≤ n := by
              split_ifs with hq
              · omega
              · exact hvNat_le (q - 1) (by omega)
            dsimp only
            rw [min_eq_left hlo_le]
          rw [hfac1, hfac2, hfac3, mul_assoc]
        have hadd_val : ∀ a : Fin outCount,
            (addGates a).eval (fun j => (mulGates j).eval (Lprev.eval x)) =
              esymmInterval x (eOut a).1.val (eOut a).2.1.val (eOut a).2.2.val := by
          intro a
          simp only [ArithAddGate.eval, addGates, zero_add, one_mul]
          let c := eOut a
          let q := c.2.2.val / B ^ hPrev
          let rem := c.2.2.val % B ^ hPrev
          have hk_split : c.2.2.val = q * (s + 1) + rem := by
            rw [hs_succ]; exact (Nat.div_add_mod' c.2.2.val (B ^ hPrev)).symm
          rw [hk_split, esymmInterval_pivot_split x c.1.val c.2.1.val s rem q]
          rw [← Finset.sum_attach (pivSet c)]
          refine Fintype.sum_equiv (ePiv c) _ _ fun t => ?_
          have hm := hmul_val (eMul.symm ⟨c, ePiv c t⟩)
          rw [Equiv.apply_symm_apply] at hm
          exact hm
        have hres := hadd_val (eOut.symm (l, r, k))
        rw [Equiv.apply_symm_apply] at hres
        exact hres

/-- **Lemma 13**: For every prime `p` and every even depth `d = 2 * h` (`h ≥ 1`), there is a
constant `C > 0` (depending on `h`) such that for all `n, i ∈ ℕ`, there is an alternating
arithmetic circuit over `ZMod p` of depth `2 * h` (`+` at output) computing the `i`-th elementary
symmetric polynomial `e_i` on `n` inputs, with size at most
`(n + 2) ^ (C * (max i 1) ^ (1 / h))` (i.e., `(n + 2)^{O(i^{2/d})}`). -/
theorem lemma13_esymm_arithmetic_circuit (p : ℕ) (_hp : p.Prime) (h : ℕ) (hh : 1 ≤ h) :
    ∃ C : ℝ, 0 < C ∧ ∀ (n i : ℕ),
      ∃ Ckt : AltArithCircuit p n h,
        (Ckt.size : ℝ) ≤ ((n + 2 : ℕ) : ℝ) ^ (C * ((max i 1 : ℕ) : ℝ) ^ (1 / (h : ℝ))) ∧
        ∀ x : Fin n → ZMod p,
          Ckt.eval x = MvPolynomial.eval x (MvPolynomial.esymm (Fin n) (ZMod p) i) := by
  refine ⟨(3 * h + 10 : ℝ), by positivity, fun n i => ?_⟩
  let i1 : ℕ := max i 1
  have hi1_ge1 : 1 ≤ i1 := by omega
  have hrpow_ge1 : (1 : ℝ) ≤ (i1 : ℝ) ^ (1 / (h : ℝ)) :=
    Real.one_le_rpow (by exact_mod_cast hi1_ge1) (by positivity)
  have hn2_ge2 : (2 : ℝ) ≤ ((n + 2 : ℕ) : ℝ) := by exact_mod_cast (show 2 ≤ n + 2 by omega)
  have hn2_pos : (0 : ℝ) < ((n + 2 : ℕ) : ℝ) := by positivity
  by_cases hi_gt : n < i
  · have buildZero : ∀ k : ℕ, 1 ≤ k →
        ∃ (L : AltArithLayer p n k 1), L.size = 2 * k ∧
          ∀ x : Fin n → ZMod p, L.eval x ⟨0, by omega⟩ = 0 := by
      intro k hk
      induction k with
      | zero => omega
      | succ k ih =>
        cases k with
        | zero =>
          refine ⟨AltArithLayer.step AltArithLayer.inputs 1 1
            (fun _ => ⟨0, 0, Fin.elim0⟩) (fun _ => ⟨0, 0, Fin.elim0, Fin.elim0⟩), rfl, fun x => ?_⟩
          simp [AltArithLayer.eval, ArithAddGate.eval]
        | succ k' =>
          obtain ⟨L0, hsz0, hev0⟩ := ih (by omega)
          refine ⟨AltArithLayer.step L0 1 1
            (fun _ => ⟨0, 0, Fin.elim0⟩) (fun _ => ⟨0, 0, Fin.elim0, Fin.elim0⟩),
            by simp [AltArithLayer.size, hsz0]; omega, fun x => ?_⟩
          simp [AltArithLayer.eval, ArithAddGate.eval]
    obtain ⟨L0, hsz0, hev0⟩ := buildZero h hh
    refine ⟨⟨1, L0, ⟨0, by omega⟩⟩, ?_, fun x => ?_⟩
    · simp only [AltArithCircuit.size, hsz0]
      have h2h_le : ((2 * h : ℕ) : ℝ) ≤ ((n + 2 : ℕ) : ℝ) ^ (2 * h : ℕ) := by
        have hnat : 2 * h ≤ 2 ^ (2 * h) := Nat.le_of_lt Nat.lt_two_pow_self
        have hnat2 : 2 ^ (2 * h) ≤ (n + 2) ^ (2 * h) := Nat.pow_le_pow_left (by omega) (2 * h)
        exact_mod_cast hnat.trans hnat2
      calc ((2 * h : ℕ) : ℝ)
          ≤ ((n + 2 : ℕ) : ℝ) ^ (2 * h : ℕ) := h2h_le
        _ = ((n + 2 : ℕ) : ℝ) ^ ((2 * h : ℕ) : ℝ) := (Real.rpow_natCast _ _).symm
        _ ≤ ((n + 2 : ℕ) : ℝ) ^ ((3 * h + 10 : ℝ) * (i1 : ℝ) ^ (1 / (h : ℝ))) := by
            refine Real.rpow_le_rpow_of_exponent_le (by linarith) ?_
            have h1 : ((2 * h : ℕ) : ℝ) ≤ (3 * h + 10 : ℝ) := by push_cast; linarith
            nlinarith
    · rw [AltArithCircuit.eval, hev0, ← esymmInterval_full, esymmInterval]
      have hemp :
          ((Finset.univ : Finset (Fin n)).filter fun u => 0 ≤ u.val ∧ u.val < n).powersetCard i =
            ∅ := by
        rw [Finset.powersetCard_eq_empty]
        calc #((Finset.univ : Finset (Fin n)).filter fun u => 0 ≤ u.val ∧ u.val < n)
            ≤ #(Finset.univ : Finset (Fin n)) := Finset.card_le_card (Finset.filter_subset _ _)
          _ = n := by simp
          _ < i := hi_gt
      rw [hemp, Finset.sum_empty]
  · push Not at hi_gt
    let B : ℕ := Nat.ceil ((i1 : ℝ) ^ (1 / (h : ℝ))) + 1
    have hB_ge2 : 2 ≤ B := by
      have hc : 1 ≤ Nat.ceil ((i1 : ℝ) ^ (1 / (h : ℝ))) := Nat.one_le_iff_ne_zero.2 fun h0 => by
        have := Nat.le_ceil ((i1 : ℝ) ^ (1 / (h : ℝ)))
        rw [h0] at this; norm_num at this
        rw [one_div] at hrpow_ge1; linarith
      omega
    have hB_le : (B : ℝ) ≤ 3 * (i1 : ℝ) ^ (1 / (h : ℝ)) := by
      have hc : (Nat.ceil ((i1 : ℝ) ^ (1 / (h : ℝ))) : ℝ) < (i1 : ℝ) ^ (1 / (h : ℝ)) + 1 :=
        Nat.ceil_lt_add_one (by positivity)
      dsimp only [B]; push_cast; linarith
    have hi_lt_Bh : i < B ^ h := by
      have h1 : ((i1 : ℝ) ^ (1 / (h : ℝ))) < (B : ℝ) := by
        have := Nat.le_ceil ((i1 : ℝ) ^ (1 / (h : ℝ)))
        dsimp only [B]; push_cast; linarith
      have h2 : (i1 : ℝ) < (B : ℝ) ^ h := by
        have hr : ((i1 : ℝ) ^ (1 / (h : ℝ))) ^ h = (i1 : ℝ) := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]
          have hh0 : (h : ℝ) ≠ 0 := by exact_mod_cast (show h ≠ 0 by omega)
          rw [one_div_mul_cancel hh0, Real.rpow_one]
        rw [← hr]
        exact pow_lt_pow_left₀ h1 (by positivity) (by omega)
      have h3 : i1 < B ^ h := by exact_mod_cast h2
      omega
    obtain ⟨outCount, L, idx, hsz, heval⟩ := exists_altArithLayer_esymm_all p n B hB_ge2 h hh
    refine ⟨⟨outCount, L, idx ⟨0, by omega⟩ ⟨n, by omega⟩ ⟨i, hi_lt_Bh⟩⟩, ?_, fun x => ?_⟩
    · simp only [AltArithCircuit.size]
      have hsz_r : (L.size : ℝ) ≤
          (h : ℝ) * ((n + 1 : ℕ) : ℝ) ^ 2 * (B : ℝ) ^ h * (((n + 1 : ℕ) : ℝ) ^ B + 1) := by
        exact_mod_cast hsz
      have hBh_le : (B : ℝ) ^ h ≤ (3 : ℝ) ^ h * (i1 : ℝ) := by
        calc (B : ℝ) ^ h
            ≤ (3 * (i1 : ℝ) ^ (1 / (h : ℝ))) ^ h := pow_le_pow_left₀ (by positivity) hB_le h
          _ = (3 : ℝ) ^ h * ((i1 : ℝ) ^ (1 / (h : ℝ))) ^ h := mul_pow _ _ _
          _ = (3 : ℝ) ^ h * (i1 : ℝ) := by
              congr 1
              rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]
              have hh0 : (h : ℝ) ≠ 0 := by exact_mod_cast (show h ≠ 0 by omega)
              rw [one_div_mul_cancel hh0, Real.rpow_one]
      have hi1_le : (i1 : ℝ) ≤ ((n + 2 : ℕ) : ℝ) := by
        exact_mod_cast (show i1 ≤ n + 2 by omega)
      have h3h_le : (3 : ℝ) ^ h ≤ ((n + 2 : ℕ) : ℝ) ^ (2 * h : ℕ) := by
        have h3_le4 : (3 : ℝ) ≤ ((n + 2 : ℕ) : ℝ) ^ 2 := by nlinarith
        calc (3 : ℝ) ^ h ≤ (((n + 2 : ℕ) : ℝ) ^ 2) ^ h := pow_le_pow_left₀ (by positivity) h3_le4 h
          _ = ((n + 2 : ℕ) : ℝ) ^ (2 * h) := (pow_mul _ _ _).symm
      have hh_le : (h : ℝ) ≤ ((n + 2 : ℕ) : ℝ) ^ h := by
        have hnat : h ≤ 2 ^ h := Nat.le_of_lt Nat.lt_two_pow_self
        have hnat2 : 2 ^ h ≤ (n + 2) ^ h := Nat.pow_le_pow_left (by omega) h
        exact_mod_cast hnat.trans hnat2
      have hn1_le : ((n + 1 : ℕ) : ℝ) ≤ ((n + 2 : ℕ) : ℝ) := by
        exact_mod_cast (show n + 1 ≤ n + 2 by omega)
      have hlast_le : ((n + 1 : ℕ) : ℝ) ^ B + 1 ≤ ((n + 2 : ℕ) : ℝ) ^ (B + 1) := by
        have h1 : ((n + 1 : ℕ) : ℝ) ^ B ≤ ((n + 2 : ℕ) : ℝ) ^ B :=
          pow_le_pow_left₀ (by positivity) hn1_le B
        have h2 : (1 : ℝ) ≤ ((n + 2 : ℕ) : ℝ) ^ B := one_le_pow₀ (by linarith)
        calc ((n + 1 : ℕ) : ℝ) ^ B + 1
            ≤ ((n + 2 : ℕ) : ℝ) ^ B + ((n + 2 : ℕ) : ℝ) ^ B := by linarith
          _ = 2 * ((n + 2 : ℕ) : ℝ) ^ B := by ring
          _ ≤ ((n + 2 : ℕ) : ℝ) * ((n + 2 : ℕ) : ℝ) ^ B := by gcongr
          _ = ((n + 2 : ℕ) : ℝ) ^ (B + 1) := (pow_succ' _ _).symm
      have hprod : (L.size : ℝ) ≤ ((n + 2 : ℕ) : ℝ) ^ (h + 2 + 2 * h + 1 + (B + 1)) := by
        calc (L.size : ℝ)
            ≤ (h : ℝ) * ((n + 1 : ℕ) : ℝ) ^ 2 * (B : ℝ) ^ h *
                (((n + 1 : ℕ) : ℝ) ^ B + 1) := hsz_r
          _ ≤ ((n + 2 : ℕ) : ℝ) ^ h * ((n + 2 : ℕ) : ℝ) ^ 2 *
                (((n + 2 : ℕ) : ℝ) ^ (2 * h) * ((n + 2 : ℕ) : ℝ)) *
                ((n + 2 : ℕ) : ℝ) ^ (B + 1) := by
              have hBh2 : (B : ℝ) ^ h ≤ ((n + 2 : ℕ) : ℝ) ^ (2 * h) * ((n + 2 : ℕ) : ℝ) :=
                hBh_le.trans (mul_le_mul h3h_le hi1_le (by positivity) (by positivity))
              have hn1_sq : ((n + 1 : ℕ) : ℝ) ^ 2 ≤ ((n + 2 : ℕ) : ℝ) ^ 2 :=
                pow_le_pow_left₀ (by positivity) hn1_le 2
              gcongr
          _ = ((n + 2 : ℕ) : ℝ) ^ (h + 2 + 2 * h + 1 + (B + 1)) := by ring
      refine hprod.trans ?_
      rw [← Real.rpow_natCast]
      refine Real.rpow_le_rpow_of_exponent_le (by linarith) ?_
      have hi1_cast : ((max i 1 : ℕ) : ℝ) = (i1 : ℝ) := rfl
      rw [hi1_cast]
      have hcast : ((h + 2 + 2 * h + 1 + (B + 1) : ℕ) : ℝ) = 3 * (h : ℝ) + (B : ℝ) + 4 := by
        push_cast; ring
      rw [hcast]
      nlinarith
    · rw [AltArithCircuit.eval, heval, esymmInterval_full]

end Papers.lipics_itcs_2022_38
