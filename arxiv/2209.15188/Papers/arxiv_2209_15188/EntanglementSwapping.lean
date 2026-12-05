module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Haesol Han, Jeonghyeon Shin, Minjin Choi,
   Byung Chan Kim, Soojoon Lee, "Quantum advantage through the magic pentagram problem",
   arXiv:2209.15188, https://arxiv.org/abs/2209.15188, DOI:
   https://doi.org/10.1007/s11128-022-03684-6. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2209_15188.MagicPentagramProblem
import CslibFrontier.Computability.Circuit.Quantum.GateMatrix
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Instance Slices `S_{k, l}` and Entanglement Swapping (Remarks 2 and 3)

Formalization of the instance slices `S_{k, l}`, full instance subset `S = ⋃_{k < l} S_{k, l}`,
and Remarks 2 and 3 (`\label{Rmk:gMPG}`, `main.tex:434-444, 476-519`) of
Haesol Han, Jeonghyeon Shin, Minjin Choi, Byung Chan Kim, and Soojoon Lee,
"Quantum advantage through the magic pentagram problem" (`arXiv:2209.15188`).

## Scope and main results

- Instance slices `instanceSlice n k l` (`S_{k, l}`) and `instanceSet n` (`S = ⋃_{k < l} S_{k, l}`).
- Contiguous parity range `xorRange` encoding `∏_{j=k}^{l-1}` on `{+1, -1}`.
- Exact entanglement-swapping amplitude reduction along the chain of Bell measurements between
  blocks `k` and `l`, yielding **Remarks 2 & 3** (`isMPPSolution_implies_fullGeneralizedAccepts`):
  every valid MPP output `Z^{out}` on `X^{in} ∈ S_{k, l}` satisfies the full `5 × 5` generalized
  magic pentagram acceptance condition `fullGeneralizedAccepts α β u v` with
  `α_s = ∏_{j=k}^{l-1} w_j^s` and `β_s = ∏_{j=k}^{l-1} z_{j+1}^s`.
-/

public section

namespace Papers.arxiv_2209_15188

open Matrix Cslib.Quantum Cslib.BitString
open scoped Kronecker

/-! ### Instance slices `S_{k, l}` and contiguous parity ranges -/

/-- The instance slice `S_{k, l}` (`main.tex:476-477`): `6n`-bit strings with
`x_k, y_l ∈ {000, 001, 010, 011, 100}`, `x_i = 111` for `i ≠ k`, and `y_j = 111` for `j ≠ l`. -/
@[expose] def instanceInput (n : ℕ) (k l : Fin n) (u v : Fin 5) : Fin (6 * n) → Bool :=
  mppJoin n (fun i => if i = k then encodeEdge u else allOnes3)
            (fun j => if j = l then encodeEdge v else allOnes3)

theorem instanceInput_qubitIdx_false (n : ℕ) (k l : Fin n) (u v : Fin 5) (i : Fin n) (s : Fin 3) :
    instanceInput n k l u v (qubitIdx n i false s) =
      (if i = k then encodeEdge u else allOnes3) s := by
  simp [instanceInput]

theorem instanceInput_qubitIdx_true (n : ℕ) (k l : Fin n) (u v : Fin 5) (j : Fin n) (s : Fin 3) :
    instanceInput n k l u v (qubitIdx n j true s) =
      (if j = l then encodeEdge v else allOnes3) s := by
  simp [instanceInput]

/-- The set `S_{k, l}` as a `Finset (Fin (6 * n) → Bool)`. -/
@[expose] def instanceSlice (n : ℕ) (k l : Fin n) : Finset (Fin (6 * n) → Bool) :=
  (Finset.univ : Finset (Fin 5 × Fin 5)).image fun p => instanceInput n k l p.1 p.2

theorem instanceSlice_eq_image (n : ℕ) (k l : Fin n) :
    instanceSlice n k l =
      (Finset.univ : Finset (Fin 5 × Fin 5)).image fun p => instanceInput n k l p.1 p.2 := rfl

/-- Pairs `(k, l)` with `0 ≤ k < l < n`. -/
@[expose] def orderedBlockPairs (n : ℕ) : Finset (Fin n × Fin n) :=
  Finset.univ.filter fun p => p.1 < p.2

theorem mem_orderedBlockPairs_iff {n : ℕ} {p : Fin n × Fin n} :
    p ∈ orderedBlockPairs n ↔ p.1 < p.2 := by
  simp [orderedBlockPairs]

theorem orderedBlockPairs_zero : orderedBlockPairs 0 = ∅ := by
  simp [orderedBlockPairs]

/-- The full instance subset `S = ⋃_{k < l} S_{k, l}` (`main.tex:482-485`). -/
@[expose] def instanceSet (n : ℕ) : Finset (Fin (6 * n) → Bool) :=
  (orderedBlockPairs n).biUnion fun p => instanceSlice n p.1 p.2

theorem instanceSet_eq_biUnion (n : ℕ) :
    instanceSet n = (orderedBlockPairs n).biUnion fun p => instanceSlice n p.1 p.2 := rfl

/-- XOR over a contiguous index range `[k, k + m)`: encodes `∏_{j=k}^{l-1}` on signs `{+1, -1}`
(`main.tex:500-503`). -/
@[expose] def xorRange (f : ℕ → Bool) (k : ℕ) : ℕ → Bool
  | 0 => false
  | m + 1 => xorRange f k m ^^ f (k + m)

theorem xorRange_xor (f g : ℕ → Bool) (k m : ℕ) :
    xorRange (fun i => f i ^^ g i) k m = (xorRange f k m ^^ xorRange g k m) := by
  induction m with
  | zero => rfl
  | succ m ih =>
    simp only [xorRange, ih]
    cases xorRange f k m <;> cases xorRange g k m <;>
      cases f (k + m) <;> cases g (k + m) <;> rfl

/-! ### Bell-basis measurement amplitudes and 1-qubit entanglement swapping -/

/-- Single-qubit Bell measurement amplitude `⟨a, b | M | r, t⟩` where `M = (H ⊗ I) CNOT`. -/
private noncomputable def bellMeasAmp (a b r t : Bool) : ℂ :=
  if b = (t ^^ r) then (if a && r then -1 else 1) * ((Real.sqrt 2)⁻¹ : ℝ) else 0

private theorem bellChangeCircuit_matrix_apply (y x : Fin 6 → Bool) :
    (Cslib.Quantum.Circuit.matrix bellChangeCircuit :
        Matrix (Fin 6 → Bool) (Fin 6 → Bool) ℂ) y x =
      ∏ s : Fin 3, bellMeasAmp (y ⟨s.val, by omega⟩) (y ⟨s.val + 3, by omega⟩)
        (x ⟨s.val, by omega⟩) (x ⟨s.val + 3, by omega⟩) := by
  let w0 : Fin 1 ↪ Fin 2 := ⟨fun _ => 0, fun a b _ => Subsingleton.elim a b⟩
  let pairCirc : Cslib.Quantum.Circuit 2 :=
    [⟨2, Gate.cnot, Function.Embedding.refl _⟩, ⟨1, Gate.hadamard, w0⟩]
  have hpair_mat (a b : Fin 2 → Bool) :
      (Cslib.Quantum.Circuit.matrix pairCirc : Matrix (Fin 2 → Bool) (Fin 2 → Bool) ℂ) a b =
        bellMeasAmp (a 0) (a 1) (b 0) (b 1) := by
    have hrefl : (⇑(Function.Embedding.refl (Fin 2)) : Fin 2 → Fin 2) = id := rfl
    simp only [pairCirc, Cslib.Quantum.Circuit.matrix_cons, Cslib.Quantum.Circuit.matrix_nil,
      one_mul, Submonoid.coe_mul, Matrix.mul_apply, PlacedGate.matrix_apply, Gate.cnot_apply,
      Gate.hadamard_apply, hrefl, Function.comp_id, id_eq]
    let z₀ : Fin 2 → Bool := Function.update b 1 (b 1 ^^ b 0)
    rw [Finset.sum_eq_single z₀]
    · have h1 : ∀ j : Fin 2, (¬∃ i : Fin 2, i = j) → z₀ j = b j := fun j hj =>
        absurd ⟨j, rfl⟩ hj
      have h2 : z₀ = Function.update b 1 (b 1 ^^ b 0) := rfl
      have h3 : (∀ j : Fin 2, (¬∃ i : Fin 1, w0 i = j) → a j = z₀ j) ↔
          a 1 = (b 1 ^^ b 0) := by
        constructor
        · intro h
          have h1' := h 1 (fun ⟨_, h0⟩ => by
            change (0 : Fin 2) = 1 at h0; exact absurd h0 (by decide))
          simpa [z₀] using h1'
        · intro h j hj; fin_cases j
          · exact absurd ⟨0, rfl⟩ hj
          · simpa [z₀] using h
      rw [ite_eq_left h1, ite_eq_left h2, if_congr h3 rfl rfl]
      have hz0 : z₀ 0 = b 0 := by simp [z₀]
      change (if a 1 = (b 1 ^^ b 0) then
          (if (a 0 && z₀ 0) = true then -1 else 1) * (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) else 0) * 1 =
        bellMeasAmp (a 0) (a 1) (b 0) (b 1)
      rw [hz0, mul_one, bellMeasAmp]
    · intro z _ hz
      have hnot : z ≠ Function.update b 1 (b 1 ^^ b 0) := hz
      rw [ite_eq_right hnot, ite_self, mul_zero]
    · intro h; exact absurd (Finset.mem_univ z₀) h
  have hbc_eq :
      Cslib.Quantum.Circuit.matrix bellChangeCircuit =
        Cslib.Quantum.Circuit.matrix
          ([(gmpgBellPairEmb 0, pairCirc), (gmpgBellPairEmb 1, pairCirc),
            (gmpgBellPairEmb 2, pairCirc)].flatMap fun p =>
              Cslib.Quantum.Circuit.mapWires p.1 p.2) := by
    have hcomm_pair (s₁ s₂ : Fin 3) (hne : s₁ ≠ s₂) :
        (⟨1, Gate.hadamard, ⟨fun _ => ⟨s₁.val, by omega⟩,
            fun a b _ => Subsingleton.elim a b⟩⟩ : PlacedGate 6).matrix *
          (⟨2, Gate.cnot, gmpgBellPairEmb s₂⟩ : PlacedGate 6).matrix =
        (⟨2, Gate.cnot, gmpgBellPairEmb s₂⟩ : PlacedGate 6).matrix *
          (⟨1, Gate.hadamard, ⟨fun _ => ⟨s₁.val, by omega⟩,
            fun a b _ => Subsingleton.elim a b⟩⟩ : PlacedGate 6).matrix := by
      refine placedGate_commute_of_disjoint fun i₁ i₂ heq => hne ?_
      change (⟨s₁.val, by omega⟩ : Fin 6) = gmpgBellPairEmb s₂ i₂ at heq
      fin_cases i₂ <;> simp [Fin.ext_iff] at heq <;> exact Fin.ext (by omega)
    simp only [bellChangeCircuit_eq_list, pairCirc, List.flatMap_cons, List.flatMap_nil,
      List.append_nil,
      Cslib.Quantum.Circuit.mapWires_cons, Cslib.Quantum.Circuit.mapWires_nil, PlacedGate.mapWires,
      List.cons_append, List.nil_append, Cslib.Quantum.Circuit.matrix_cons,
      Cslib.Quantum.Circuit.matrix_nil, one_mul]
    have hg_eq (s : Fin 3) :
        (⟨1, Gate.hadamard, w0.trans (gmpgBellPairEmb s)⟩ : PlacedGate 6) =
        ⟨1, Gate.hadamard, ⟨fun _ => ⟨s.val, by omega⟩, fun a b _ => Subsingleton.elim a b⟩⟩ := by
      congr 1; ext i
      change (gmpgBellPairEmb s 0).val = s.val
      simp
    have hc_eq (s : Fin 3) :
        (⟨2, Gate.cnot, (Function.Embedding.refl (Fin 2)).trans (gmpgBellPairEmb s)⟩ :
          PlacedGate 6) = ⟨2, Gate.cnot, gmpgBellPairEmb s⟩ := by
      congr 1
    simp only [hg_eq, hc_eq, Fin.val_zero, Fin.val_one, Fin.val_two]
    set H0 := (⟨1, Gate.hadamard, ⟨fun _ => ⟨0, by omega⟩,
      fun a b _ => Subsingleton.elim a b⟩⟩ : PlacedGate 6).matrix
    set H1 := (⟨1, Gate.hadamard, ⟨fun _ => ⟨1, by omega⟩,
      fun a b _ => Subsingleton.elim a b⟩⟩ : PlacedGate 6).matrix
    set H2 := (⟨1, Gate.hadamard, ⟨fun _ => ⟨2, by omega⟩,
      fun a b _ => Subsingleton.elim a b⟩⟩ : PlacedGate 6).matrix
    set C0 := (⟨2, Gate.cnot, gmpgBellPairEmb 0⟩ : PlacedGate 6).matrix
    set C1 := (⟨2, Gate.cnot, gmpgBellPairEmb 1⟩ : PlacedGate 6).matrix
    set C2 := (⟨2, Gate.cnot, gmpgBellPairEmb 2⟩ : PlacedGate 6).matrix
    have hH0C1 : H0 * C1 = C1 * H0 := hcomm_pair 0 1 (by decide)
    have hH0C2 : H0 * C2 = C2 * H0 := hcomm_pair 0 2 (by decide)
    have hH1C2 : H1 * C2 = C2 * H1 := hcomm_pair 1 2 (by decide)
    calc H2 * H1 * H0 * C2 * C1 * C0
        = H2 * H1 * (H0 * C2) * C1 * C0 := by simp only [mul_assoc]
      _ = H2 * H1 * (C2 * H0) * C1 * C0 := by rw [hH0C2]
      _ = H2 * (H1 * C2) * H0 * C1 * C0 := by simp only [mul_assoc]
      _ = H2 * (C2 * H1) * H0 * C1 * C0 := by rw [hH1C2]
      _ = H2 * C2 * H1 * (H0 * C1) * C0 := by simp only [mul_assoc]
      _ = H2 * C2 * H1 * (C1 * H0) * C0 := by rw [hH0C1]
      _ = H2 * C2 * H1 * C1 * H0 * C0 := by simp only [mul_assoc]
  rw [hbc_eq]
  have hpw : ([(gmpgBellPairEmb 0, pairCirc), (gmpgBellPairEmb 1, pairCirc),
      (gmpgBellPairEmb 2, pairCirc)] : List ((Fin 2 ↪ Fin 6) × Cslib.Quantum.Circuit 2)).Pairwise
      fun a b => ∀ i j, a.1 i ≠ b.1 j := by
    simp only [List.pairwise_cons, List.Pairwise.nil, List.mem_cons, List.not_mem_nil, or_false,
      false_implies, implies_true, and_true, forall_eq, forall_eq_or_imp]
    refine ⟨⟨?_, ?_⟩, ?_⟩ <;>
      (intro i j h; fin_cases i <;> fin_cases j <;> simp [Fin.ext_iff] at h)
  rw [circuit_matrix_flatMap_disjoint _ hpw y x]
  have hcover : ∀ j : Fin 6,
      (∀ p ∈ ([(gmpgBellPairEmb 0, pairCirc), (gmpgBellPairEmb 1, pairCirc),
        (gmpgBellPairEmb 2, pairCirc)] : List ((Fin 2 ↪ Fin 6) × Cslib.Quantum.Circuit 2)),
        ∀ i, p.1 i ≠ j) → y j = x j := by
    intro j hj
    exfalso
    rcases j with ⟨j, hjlt⟩
    interval_cases j
    · exact hj (gmpgBellPairEmb 0, pairCirc) (by simp) 0 (by simp)
    · exact hj (gmpgBellPairEmb 1, pairCirc) (by simp) 0 (by simp)
    · exact hj (gmpgBellPairEmb 2, pairCirc) (by simp) 0 (by simp)
    · exact hj (gmpgBellPairEmb 0, pairCirc) (by simp) 1 (by simp)
    · exact hj (gmpgBellPairEmb 1, pairCirc) (by simp) 1 (by simp)
    · exact hj (gmpgBellPairEmb 2, pairCirc) (by simp) 1 (by simp)
  rw [ite_eq_left hcover]
  simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one, hpair_mat,
    Fin.prod_univ_three, Function.comp_apply, gmpgBellPairEmb_zero, gmpgBellPairEmb_one,
    Fin.val_zero, Fin.val_one, Fin.val_two]
  ring

/-- Single entanglement-swapping step on one qubit pair:
`∑_{r, t} bellParam(α, β)(a, r) · bell(t, b) · M((w, z), (r, t))`
`= (1/2) · signVal(w ∧ β) · bellParam(α ⊕ w, β ⊕ z)(a, b)`. -/
private theorem single_swap_step (α β w z a b : Bool) :
    ∑ r : Bool, ∑ t : Bool,
      (bellParam α β).ofLp (a, r) * bell.ofLp (t, b) * bellMeasAmp w z r t =
      (1 / 2 : ℂ) * (signVal (w && β) : ℂ) * (bellParam (α ^^ w) (β ^^ z)).ofLp (a, b) := by
  have h2 : ((Real.sqrt 2 : ℂ)⁻¹) * ((Real.sqrt 2 : ℂ)⁻¹) = 1 / 2 := by
    rw [← mul_inv, ← Complex.ofReal_mul, Real.mul_self_sqrt (by norm_num)]
    norm_num
  have h3 : ((Real.sqrt 2 : ℂ)⁻¹) ^ 3 = ((Real.sqrt 2 : ℂ)⁻¹) * (1 / 2) := by
    rw [pow_succ, pow_two, mul_assoc, h2]
  rw [Fintype.sum_bool]
  simp only [Fintype.sum_bool, bellParam_apply, bell_apply, bellMeasAmp, signVal,
    Complex.ofReal_inv]
  cases α <;> cases β <;> cases w <;> cases z <;> cases a <;> cases b <;>
    simp only [Bool.and_false, Bool.and_true, Bool.xor_false, Bool.xor_true, Bool.not_false,
      Bool.not_true, Bool.false_eq_true, Bool.true_eq_false, ↓reduceIte, mul_zero, zero_mul,
      add_zero, zero_add, one_mul, mul_one, neg_mul, mul_neg, Complex.ofReal_zero,
      Complex.ofReal_one, Complex.ofReal_neg, Complex.ofReal_inv] <;>
    (ring_nf; first | done | (rw [h3]; first | done | ring))

/-- Inductive 1-qubit chain swapping amplitude over `m` swaps (`k, …, k + m - 1`). -/
private noncomputable def swapChain1 (w z : ℕ → Bool) (k : ℕ) : ℕ → Bool → Bool → ℂ
  | 0, a, b => bell.ofLp (a, b)
  | m + 1, a, b =>
      ∑ r : Bool, ∑ t : Bool,
        swapChain1 w z k m a r * bell.ofLp (t, b) * bellMeasAmp (w (k + m)) (z (k + m)) r t

private theorem swapChain1_eq (w z : ℕ → Bool) (k m : ℕ) :
    ∃ c : ℂ, c ≠ 0 ∧ ∀ a b : Bool,
      swapChain1 w z k m a b = c * (bellParam (xorRange w k m) (xorRange z k m)).ofLp (a, b) := by
  induction m with
  | zero =>
    refine ⟨1, one_ne_zero, fun a b => ?_⟩
    simp [swapChain1, xorRange, bellParam_false_false]
  | succ m ih =>
    obtain ⟨c, hc, hcm⟩ := ih
    refine ⟨c * ((1 / 2 : ℂ) * (signVal (w (k + m) && xorRange z k m) : ℂ)), ?_, ?_⟩
    · refine mul_ne_zero hc (mul_ne_zero (by norm_num) ?_)
      cases w (k + m) && xorRange z k m <;> simp [signVal]
    · intro a b
      simp only [swapChain1, hcm, xorRange]
      have hfactor :
          ∑ r : Bool, ∑ t : Bool,
            c * (bellParam (xorRange w k m) (xorRange z k m)).ofLp (a, r) *
              bell.ofLp (t, b) * bellMeasAmp (w (k + m)) (z (k + m)) r t =
          c * ∑ r : Bool, ∑ t : Bool,
            (bellParam (xorRange w k m) (xorRange z k m)).ofLp (a, r) *
              bell.ofLp (t, b) * bellMeasAmp (w (k + m)) (z (k + m)) r t := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun r _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun t _ => by ring
      rw [hfactor, single_swap_step]
      ring

private theorem swapChain1_sum_eq (w z : ℕ → Bool) (k m' : ℕ) (a0 bm : Bool) :
    (∑ f : Fin m' → Bool × Bool,
      (∏ i : Fin m', bellMeasAmp (w (k + i.val)) (z (k + i.val)) (f i).1 (f i).2) *
      bell.ofLp (a0, (if h : 0 < m' then (f ⟨0, h⟩).1 else bm)) *
      (∏ i : Fin m',
        bell.ofLp ((f i).2, if h : i.val + 1 < m' then (f ⟨i.val + 1, h⟩).1 else bm))) =
    if m' = 0 then bell.ofLp (a0, bm)
    else swapChain1 w z k m' a0 bm := by
  induction m' generalizing bm with
  | zero =>
    simp
  | succ m' ih =>
    simp only [Nat.succ_ne_zero, ↓reduceIte, swapChain1]
    let eSnoc : (Fin (m' + 1) → Bool × Bool) ≃ (Fin m' → Bool × Bool) × (Bool × Bool) :=
      { toFun := fun f => (fun i => f i.castSucc, f (Fin.last m'))
        invFun := fun p => Fin.snoc (α := fun _ => Bool × Bool) p.1 p.2
        left_inv := fun f => by
          funext i; refine Fin.lastCases ?_ (fun j => ?_) i <;> simp
        right_inv := fun ⟨g, x⟩ => by ext i <;> simp }
    rw [← Fintype.sum_equiv eSnoc.symm _ _ (fun _ => rfl), Fintype.sum_prod_type]
    rw [Finset.sum_comm, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun t _ => ?_
    have hbody (g : Fin m' → Bool × Bool) :
        (∏ i : Fin (m' + 1),
          bellMeasAmp (w (k + i.val)) (z (k + i.val))
            (Fin.snoc (α := fun _ => Bool × Bool) g (r, t) i).1
            (Fin.snoc (α := fun _ => Bool × Bool) g (r, t) i).2) *
        bell.ofLp (a0, (Fin.snoc (α := fun _ => Bool × Bool) g (r, t)
          ⟨0, Nat.zero_lt_succ m'⟩).1) *
        (∏ i : Fin (m' + 1),
          bell.ofLp ((Fin.snoc (α := fun _ => Bool × Bool) g (r, t) i).2,
            if h : i.val + 1 < m' + 1 then
              (Fin.snoc (α := fun _ => Bool × Bool) g (r, t) ⟨i.val + 1, h⟩).1
            else bm)) =
        ((∏ i : Fin m',
            bellMeasAmp (w (k + i.val)) (z (k + i.val)) (g i).1 (g i).2) *
          bell.ofLp (a0, if h : 0 < m' then (g ⟨0, h⟩).1 else r) *
          (∏ i : Fin m',
            bell.ofLp ((g i).2, if h : i.val + 1 < m' then (g ⟨i.val + 1, h⟩).1 else r))) *
        (bell.ofLp (t, bm) * bellMeasAmp (w (k + m')) (z (k + m')) r t) := by
      rw [Fin.prod_univ_castSucc, Fin.prod_univ_castSucc]
      simp only [Fin.snoc_castSucc, Fin.snoc_last, Fin.val_castSucc, Fin.val_last,
        lt_self_iff_false, ↓reduceDIte]
      have h0eq : (Fin.snoc (α := fun _ => Bool × Bool) g (r, t) ⟨0, Nat.zero_lt_succ m'⟩).1 =
          if h : 0 < m' then (g ⟨0, h⟩).1 else r := by
        cases m' with
        | zero => rfl
        | succ m'' =>
          change (Fin.snoc (α := fun _ => Bool × Bool) g (r, t)
            (Fin.castSucc ⟨0, Nat.zero_lt_succ m''⟩)).1 = _
          simp
      have hprod2 :
          (∏ i : Fin m',
            bell.ofLp ((g i).2,
              if h : i.val + 1 < m' + 1 then
                (Fin.snoc (α := fun _ => Bool × Bool) g (r, t) ⟨i.val + 1, h⟩).1
              else bm)) =
          ∏ i : Fin m',
            bell.ofLp ((g i).2, if h : i.val + 1 < m' then (g ⟨i.val + 1, h⟩).1 else r) := by
        refine Finset.prod_congr rfl fun i _ => ?_
        rw [dite_eq_left (Nat.succ_lt_succ i.isLt)]
        by_cases hi : i.val + 1 < m'
        · have hcast : (⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩ : Fin (m' + 1)) =
              Fin.castSucc ⟨i.val + 1, hi⟩ := rfl
          rw [hcast, Fin.snoc_castSucc, dite_eq_left hi]
        · have hlast : (⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩ : Fin (m' + 1)) = Fin.last m' :=
            Fin.ext (by dsimp; omega)
          rw [hlast, Fin.snoc_last, dite_eq_right hi]
      rw [h0eq, hprod2]
      ring
    have hconv :
        ∑ g : Fin m' → Bool × Bool,
          (∏ i : Fin (m' + 1),
            bellMeasAmp (w (k + i.val)) (z (k + i.val))
              (eSnoc.symm (g, (r, t)) i).1 (eSnoc.symm (g, (r, t)) i).2) *
          bell.ofLp (a0, (eSnoc.symm (g, (r, t)) ⟨0, Nat.zero_lt_succ m'⟩).1) *
          (∏ i : Fin (m' + 1),
            bell.ofLp ((eSnoc.symm (g, (r, t)) i).2,
              if h : i.val + 1 < m' + 1 then (eSnoc.symm (g, (r, t)) ⟨i.val + 1, h⟩).1
              else bm)) =
        (∑ g : Fin m' → Bool × Bool,
          (∏ i : Fin m',
            bellMeasAmp (w (k + i.val)) (z (k + i.val)) (g i).1 (g i).2) *
          bell.ofLp (a0, if h : 0 < m' then (g ⟨0, h⟩).1 else r) *
          (∏ i : Fin m',
            bell.ofLp ((g i).2, if h : i.val + 1 < m' then (g ⟨i.val + 1, h⟩).1 else r))) *
        (bell.ofLp (t, bm) * bellMeasAmp (w (k + m')) (z (k + m')) r t) := by
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun g _ => hbody g
    simp only [Nat.zero_lt_succ, ↓reduceDIte]
    rw [hconv, ih r]
    cases m' <;> simp [swapChain1, mul_assoc]

/-! ### Stage-level amplitude factorization for `𝒞^{MPP}` on `S_{k, l}` -/

private theorem mppStage12_eval_ket (n : ℕ) (X q : Fin (6 * n) → Bool) :
    (Cslib.Quantum.Circuit.eval (mppStage12 n X) (ket (fun _ => false))).ofLp q =
      ∏ j : Fin n,
        (Cslib.Quantum.Circuit.run (mppBlockCircuit ((mppSplit n X).1 j) ((mppSplit n X).2 j))
          (fun _ => false)).ofLp (q ∘ mppBlockEmb n j) := by
  set xs := (mppSplit n X).1
  set ys := (mppSplit n X).2
  rw [Cslib.Quantum.Circuit.eval_ket_apply]
  have hpw : ((List.finRange n).map fun j =>
      (mppBlockEmb n j, mppBlockCircuit (xs j) (ys j))).Pairwise
      fun a b => ∀ i₁ i₂, a.1 i₁ ≠ b.1 i₂ := by
    rw [List.pairwise_map]
    exact (List.nodup_finRange n).imp fun hne => mppBlockEmb_disjoint n hne
  have hflat : mppStage12 n X =
      ((List.finRange n).map fun j => (mppBlockEmb n j, mppBlockCircuit (xs j) (ys j))).flatMap
        fun p => Cslib.Quantum.Circuit.mapWires p.1 p.2 := by
    simp [mppStage12_eq_flatMap, xs, ys, List.flatMap_map]
  rw [hflat, circuit_matrix_flatMap_disjoint _ hpw q (fun _ => false)]
  have hcover : ∀ idx : Fin (6 * n),
      (∀ p ∈ ((List.finRange n).map fun j => (mppBlockEmb n j, mppBlockCircuit (xs j) (ys j))),
        ∀ i, p.1 i ≠ idx) → q idx = false := by
    intro idx hidx
    exfalso
    let p := (qubitEquiv n).symm idx
    have hmem : (mppBlockEmb n p.1, mppBlockCircuit (xs p.1) (ys p.1)) ∈
        (List.finRange n).map fun j => (mppBlockEmb n j, mppBlockCircuit (xs j) (ys j)) :=
      List.mem_map.mpr ⟨p.1, List.mem_finRange _, rfl⟩
    let a : Fin 6 := if p.2.1 then ⟨p.2.2.val + 3, by omega⟩ else ⟨p.2.2.val, by omega⟩
    have ha : mppBlockEmb n p.1 a = idx := by
      have hright : qubitIdx n p.1 p.2.1 p.2.2 = idx := (qubitEquiv n).right_inv idx
      cases hside : p.2.1
      · have hlt : p.2.2.val < 3 := p.2.2.isLt
        simpa [a, hside, mppBlockEmb_apply_lt, hlt] using hright
      · have hge : ¬ p.2.2.val + 3 < 3 := by omega
        simpa [a, hside, mppBlockEmb_apply_ge, hge] using hright
    exact hidx _ hmem a ha
  rw [ite_eq_left hcover, List.map_map]
  have hprod_finRange (m : ℕ) (f : Fin m → ℂ) :
      ((List.finRange m).map f).prod = ∏ j : Fin m, f j := by
    rw [Finset.prod_eq_multiset_prod, Fin.univ_def, Multiset.map_coe, Multiset.prod_coe]
  rw [hprod_finRange]
  refine Finset.prod_congr rfl fun j _ => ?_
  simp [Cslib.Quantum.Circuit.run, Cslib.Quantum.Circuit.eval_ket_apply, Function.comp_def]

private theorem mppStage3_matrix_apply {n : ℕ} (hn : 0 < n) (X Z q : Fin (6 * n) → Bool) :
    (Cslib.Quantum.Circuit.matrix (mppStage3 n X) :
        Matrix (Fin (6 * n) → Bool) (Fin (6 * n) → Bool) ℂ) Z q =
      (if (∀ s : Fin 3, Z (qubitIdx n ⟨0, hn⟩ false s) = q (qubitIdx n ⟨0, hn⟩ false s)) ∧
          (∀ s : Fin 3, Z (qubitIdx n ⟨n - 1, by omega⟩ true s) =
            q (qubitIdx n ⟨n - 1, by omega⟩ true s)) then
        ∏ j : Fin (n - 1),
          (Cslib.Quantum.Circuit.matrix
            (circuitV ((mppSplit n X).2 ⟨j.val, by omega⟩)
              ((mppSplit n X).1 ⟨j.val + 1, by omega⟩)) :
              Matrix _ _ ℂ) (Z ∘ mppSwapEmb n j) (q ∘ mppSwapEmb n j)
      else 0) := by
  set xs := (mppSplit n X).1
  set ys := (mppSplit n X).2
  have hpw : ((List.finRange (n - 1)).map fun j =>
      (mppSwapEmb n j, circuitV (ys ⟨j.val, by omega⟩) (xs ⟨j.val + 1, by omega⟩))).Pairwise
      fun a b => ∀ i₁ i₂, a.1 i₁ ≠ b.1 i₂ := by
    rw [List.pairwise_map]
    exact (List.nodup_finRange (n - 1)).imp fun hne => mppSwapEmb_disjoint n hne
  have hflat : mppStage3 n X =
      ((List.finRange (n - 1)).map fun j =>
        (mppSwapEmb n j, circuitV (ys ⟨j.val, by omega⟩) (xs ⟨j.val + 1, by omega⟩))).flatMap
        fun p => Cslib.Quantum.Circuit.mapWires p.1 p.2 := by
    simp [mppStage3_eq_flatMap, xs, ys, List.flatMap_map]
  rw [hflat, circuit_matrix_flatMap_disjoint _ hpw Z q]
  have hcond_iff :
      (∀ idx : Fin (6 * n),
        (∀ p ∈ ((List.finRange (n - 1)).map fun j =>
          (mppSwapEmb n j, circuitV (ys ⟨j.val, by omega⟩) (xs ⟨j.val + 1, by omega⟩))),
          ∀ i, p.1 i ≠ idx) → Z idx = q idx) ↔
      (∀ s : Fin 3, Z (qubitIdx n ⟨0, hn⟩ false s) = q (qubitIdx n ⟨0, hn⟩ false s)) ∧
      (∀ s : Fin 3, Z (qubitIdx n ⟨n - 1, by omega⟩ true s) =
        q (qubitIdx n ⟨n - 1, by omega⟩ true s)) := by
    constructor
    · intro h
      refine ⟨fun s => h _ ?_, fun s => h _ ?_⟩
      · intro p hp i heq
        rw [List.mem_map] at hp; obtain ⟨j, _, rfl⟩ := hp
        by_cases hi : i.val < 3
        · rw [mppSwapEmb_apply_lt n j i hi, Fin.ext_iff, qubitIdx_val, qubitIdx_val] at heq
          simp only [↓reduceIte, Bool.false_eq_true] at heq; omega
        · rw [mppSwapEmb_apply_ge n j i hi, Fin.ext_iff, qubitIdx_val, qubitIdx_val] at heq
          simp only [↓reduceIte, Bool.false_eq_true] at heq; omega
      · intro p hp i heq
        rw [List.mem_map] at hp; obtain ⟨j, _, rfl⟩ := hp
        have hj := j.isLt
        by_cases hi : i.val < 3
        · rw [mppSwapEmb_apply_lt n j i hi, Fin.ext_iff, qubitIdx_val, qubitIdx_val] at heq
          simp only [↓reduceIte] at heq; omega
        · rw [mppSwapEmb_apply_ge n j i hi, Fin.ext_iff, qubitIdx_val, qubitIdx_val] at heq
          simp only [↓reduceIte, Bool.false_eq_true] at heq; omega
    · rintro ⟨h0, hlast⟩ idx hidx
      let p := (qubitEquiv n).symm idx
      have hright : qubitIdx n p.1 p.2.1 p.2.2 = idx := (qubitEquiv n).right_inv idx
      cases hside : p.2.1
      · by_cases hp0 : p.1.val = 0
        · have hpeq : p.1 = ⟨0, hn⟩ := Fin.ext hp0
          have hidx_eq : idx = qubitIdx n ⟨0, hn⟩ false p.2.2 :=
            hright.symm.trans (by rw [hside, hpeq])
          rw [hidx_eq]; exact h0 p.2.2
        · exfalso
          let j : Fin (n - 1) := ⟨p.1.val - 1, by have := p.1.isLt; omega⟩
          have hmem : (mppSwapEmb n j,
              circuitV (ys ⟨j.val, by omega⟩) (xs ⟨j.val + 1, by omega⟩)) ∈
              ((List.finRange (n - 1)).map fun j =>
                (mppSwapEmb n j, circuitV (ys ⟨j.val, by omega⟩) (xs ⟨j.val + 1, by omega⟩))) :=
            List.mem_map.mpr ⟨j, List.mem_finRange _, rfl⟩
          have ha : mppSwapEmb n j ⟨p.2.2.val + 3, by omega⟩ = idx := by
            have hge : ¬ p.2.2.val + 3 < 3 := by omega
            have hjeq : (⟨j.val + 1, by omega⟩ : Fin n) = p.1 := Fin.ext (by dsimp [j]; omega)
            rw [mppSwapEmb_apply_ge n j _ hge]
            simpa [hjeq, hside] using hright
          exact hidx _ hmem _ ha
      · by_cases hplast : p.1.val = n - 1
        · have hpeq : p.1 = ⟨n - 1, by omega⟩ := Fin.ext hplast
          have hidx_eq : idx = qubitIdx n ⟨n - 1, by omega⟩ true p.2.2 :=
            hright.symm.trans (by rw [hside, hpeq])
          rw [hidx_eq]; exact hlast p.2.2
        · exfalso
          let j : Fin (n - 1) := ⟨p.1.val, by have := p.1.isLt; omega⟩
          have hmem : (mppSwapEmb n j,
              circuitV (ys ⟨j.val, by omega⟩) (xs ⟨j.val + 1, by omega⟩)) ∈
              ((List.finRange (n - 1)).map fun j =>
                (mppSwapEmb n j, circuitV (ys ⟨j.val, by omega⟩) (xs ⟨j.val + 1, by omega⟩))) :=
            List.mem_map.mpr ⟨j, List.mem_finRange _, rfl⟩
          have ha : mppSwapEmb n j ⟨p.2.2.val, by omega⟩ = idx := by
            have hlt : p.2.2.val < 3 := p.2.2.isLt
            have hjeq : (⟨j.val, by omega⟩ : Fin n) = p.1 := Fin.ext rfl
            rw [mppSwapEmb_apply_lt n j _ hlt]
            simpa [hjeq, hside] using hright
          exact hidx _ hmem _ ha
  rw [if_congr hcond_iff rfl rfl]
  split_ifs
  · rw [List.map_map]
    have hprod_finRange (m : ℕ) (f : Fin m → ℂ) :
        ((List.finRange m).map f).prod = ∏ j : Fin m, f j := by
      rw [Finset.prod_eq_multiset_prod, Fin.univ_def, Multiset.map_coe, Multiset.prod_coe]
    rw [hprod_finRange]
    rfl
  · rfl

private theorem mppBlock_run_allOnes (a b : Fin 3 → Bool) :
    (Cslib.Quantum.Circuit.run (mppBlockCircuit allOnes3 allOnes3) (fun _ => false)).ofLp
      (fin6EquivPair3.symm (a, b)) =
      ∏ s : Fin 3, bell.ofLp (a s, b s) := by
  have h1 : mppBlockCircuit allOnes3 allOnes3 = mppBlockCircuit (encodeEdge 1) (encodeEdge 1) := by
    rw [mppBlockCircuit_eq_gmpgCircuit, mppBlockCircuit_eq_gmpgCircuit]
    exact gmpgCircuit_congr (circuitU_allOnes3.trans circuitU_encodeEdge_one.symm)
      (circuitU_allOnes3.trans circuitU_encodeEdge_one.symm)
  rw [h1, ← fin6EquivPair3_symm_false, mppBlockCircuit_eq_gmpgCircuit, gmpgCircuit_run_apply,
    Equiv.apply_symm_apply]
  simp [gmpgFinalState_apply, unitaryU_encodeEdge_one, Matrix.one_apply, bellParam3_apply,
    bellParam_false_false]

private theorem mppBlock_run_left (u : Fin 5) (a b : Fin 3 → Bool) :
    (Cslib.Quantum.Circuit.run (mppBlockCircuit (encodeEdge u) allOnes3) (fun _ => false)).ofLp
      (fin6EquivPair3.symm (a, b)) =
      ∑ r : Fin 3 → Bool,
        (unitaryU (encodeEdge u) : Matrix _ _ ℂ) a r * ∏ s : Fin 3, bell.ofLp (r s, b s) := by
  have h1 : mppBlockCircuit (encodeEdge u) allOnes3 =
      mppBlockCircuit (encodeEdge u) (encodeEdge 1) := by
    rw [mppBlockCircuit_eq_gmpgCircuit, mppBlockCircuit_eq_gmpgCircuit]
    exact gmpgCircuit_congr rfl (circuitU_allOnes3.trans circuitU_encodeEdge_one.symm)
  rw [h1, ← fin6EquivPair3_symm_false, mppBlockCircuit_eq_gmpgCircuit, gmpgCircuit_run_apply,
    Equiv.apply_symm_apply]
  simp [gmpgFinalState_apply, unitaryU_encodeEdge_one, Matrix.one_apply, bellParam3_apply,
    bellParam_false_false]

private theorem mppBlock_run_right (v : Fin 5) (a b : Fin 3 → Bool) :
    (Cslib.Quantum.Circuit.run (mppBlockCircuit allOnes3 (encodeEdge v)) (fun _ => false)).ofLp
      (fin6EquivPair3.symm (a, b)) =
      ∑ t : Fin 3 → Bool,
        (unitaryU (encodeEdge v) : Matrix _ _ ℂ) b t * ∏ s : Fin 3, bell.ofLp (a s, t s) := by
  have h1 : mppBlockCircuit allOnes3 (encodeEdge v) =
      mppBlockCircuit (encodeEdge 1) (encodeEdge v) := by
    rw [mppBlockCircuit_eq_gmpgCircuit, mppBlockCircuit_eq_gmpgCircuit]
    exact gmpgCircuit_congr (circuitU_allOnes3.trans circuitU_encodeEdge_one.symm) rfl
  rw [h1, ← fin6EquivPair3_symm_false, mppBlockCircuit_eq_gmpgCircuit, gmpgCircuit_run_apply,
    Equiv.apply_symm_apply]
  simp [gmpgFinalState_apply, unitaryU_encodeEdge_one, Matrix.one_apply, bellParam3_apply,
    bellParam_false_false]

/-- Predicate picking out the middle blocks `k ≤ j ≤ l` using `ℕ` inequalities for `omega`. -/
private abbrev IsMidBlock {n : ℕ} (k l j : Fin n) : Prop :=
  k.val ≤ j.val ∧ j.val ≤ l.val

/-- Predicate picking out the active entanglement-swapping bridges `k ≤ j < l`. -/
private abbrev IsMidSwap {n : ℕ} (k l : Fin n) (j : Fin (n - 1)) : Prop :=
  k.val ≤ j.val ∧ j.val < l.val

/-- The middle-segment amplitude sum over internal computational-basis states on blocks `k..l`. -/
private noncomputable def mppMidSum {n : ℕ} (k l : Fin n) (hkl : k < l) (u v : Fin 5)
    (Z : Fin (6 * n) → Bool) : ℂ :=
  let X := instanceInput n k l u v
  let xs := (mppSplit n X).1
  let ys := (mppSplit n X).2
  let zs := (mppSplit n Z).1
  let ws := (mppSplit n Z).2
  ∑ qM : {j : Fin n // IsMidBlock k l j} → Fin 6 → Bool,
    (if (∀ s : Fin 3, zs k s = qM ⟨k, le_rfl, le_of_lt hkl⟩ ⟨s.val, by omega⟩) ∧
        (∀ s : Fin 3, ws l s = qM ⟨l, le_of_lt hkl, le_rfl⟩ ⟨s.val + 3, by omega⟩)
     then 1 else 0) *
    (∏ j : {j : Fin n // IsMidBlock k l j},
      (Cslib.Quantum.Circuit.run (mppBlockCircuit (xs j.1) (ys j.1))
        (fun _ => false)).ofLp (qM j)) *
    (∏ j : {j : Fin (n - 1) // IsMidSwap k l j},
      ∏ s : Fin 3, bellMeasAmp
        (ws ⟨j.1.val, by omega⟩ s) (zs ⟨j.1.val + 1, by omega⟩ s)
        (qM ⟨⟨j.1.val, by omega⟩, j.2.1, le_of_lt j.2.2⟩ ⟨s.val + 3, by omega⟩)
        (qM ⟨⟨j.1.val + 1, by omega⟩, by dsimp; have := j.2.1; omega, j.2.2⟩
          ⟨s.val, by omega⟩))

/-- Because `V_{k-1} = I` and `V_l = I` decouple the middle segment `[k, l]` from the rest of
the circuit, any nonzero MPP amplitude implies `mppMidSum k l hkl u v Z ≠ 0`. -/
private theorem mppMidSum_ne_zero {n : ℕ} {k l : Fin n} (hkl : k < l) (u v : Fin 5)
    (Z : Fin (6 * n) → Bool) (hsol : IsMPPSolution n (instanceInput n k l u v) Z) :
    mppMidSum k l hkl u v Z ≠ 0 := by
  set X := instanceInput n k l u v
  set xs := (mppSplit n X).1
  set ys := (mppSplit n X).2
  set zs := (mppSplit n Z).1
  set ws := (mppSplit n Z).2
  have hn : 0 < n := by have := l.isLt; omega
  have hxs : ∀ i : Fin n, xs i = if i = k then encodeEdge u else allOnes3 := by
    intro i; funext s; simp [xs, X, instanceInput, mppSplit_fst_apply]
  have hys : ∀ j : Fin n, ys j = if j = l then encodeEdge v else allOnes3 := by
    intro j; funext s; simp [ys, X, instanceInput, mppSplit_snd_apply]
  have hnz : (Cslib.Quantum.Circuit.run (mppCircuit n X) (fun _ => false)).ofLp Z ≠ 0 := by
    intro h0; exact (ne_of_gt hsol) (by rw [h0, norm_zero, sq, zero_mul])
  have hamp_nonzero :
      (∑ q : Fin (6 * n) → Bool,
        (Cslib.Quantum.Circuit.matrix (mppStage3 n X) :
          Matrix (Fin (6 * n) → Bool) (Fin (6 * n) → Bool) ℂ) Z q *
        (Cslib.Quantum.Circuit.eval (mppStage12 n X) (ket (fun _ => false))).ofLp q) ≠ 0 := by
    rw [Cslib.Quantum.Circuit.run, mppCircuit_eq_append, Cslib.Quantum.Circuit.eval_append] at hnz
    simpa only [Cslib.Quantum.Circuit.eval, unitaryEquiv_apply, Matrix.mulVec, dotProduct] using hnz
  have hV_mid (j : Fin (n - 1)) (hkj : k.val ≤ j.val) (hjl : j.val < l.val) :
      circuitV (ys ⟨j.val, by omega⟩) (xs ⟨j.val + 1, by omega⟩) = bellChangeCircuit := by
    have hj_ne_l : (⟨j.val, by omega⟩ : Fin n) ≠ l := fun h => by
      have := congrArg Fin.val h; dsimp at this; omega
    have hj1_ne_k : (⟨j.val + 1, by omega⟩ : Fin n) ≠ k := fun h => by
      have := congrArg Fin.val h; dsimp at this; omega
    rw [hys, ite_eq_right hj_ne_l, hxs, ite_eq_right hj1_ne_k]
    exact circuitV_allOnes3
  have hV_cutL (j : Fin (n - 1)) (hjk : j.val + 1 = k.val) :
      circuitV (ys ⟨j.val, by omega⟩) (xs ⟨j.val + 1, by omega⟩) = [] := by
    have hj_ne_l : (⟨j.val, by omega⟩ : Fin n) ≠ l := fun h => by
      have := congrArg Fin.val h; dsimp at this; have := hkl; omega
    have hj1_eq_k : (⟨j.val + 1, by omega⟩ : Fin n) = k := Fin.ext hjk
    rw [hys, ite_eq_right hj_ne_l, hxs, ite_eq_left hj1_eq_k]
    exact circuitV_allOnes3_encodeEdge u
  have hV_cutR (j : Fin (n - 1)) (hjl : j.val = l.val) :
      circuitV (ys ⟨j.val, lt_trans j.isLt (Nat.sub_lt hn Nat.one_pos)⟩)
        (xs ⟨j.val + 1, Nat.add_lt_of_lt_sub j.isLt⟩) = [] := by
    have hj_eq_l : (⟨j.val, lt_trans j.isLt (Nat.sub_lt hn Nat.one_pos)⟩ : Fin n) = l :=
      Fin.ext hjl
    have hj1_ne_k : (⟨j.val + 1, Nat.add_lt_of_lt_sub j.isLt⟩ : Fin n) ≠ k := fun h => by
      have := congrArg Fin.val h; dsimp at this; have := hkl; omega
    rw [hys, ite_eq_left hj_eq_l, hxs, ite_eq_right hj1_ne_k]
    exact circuitV_encodeEdge_allOnes3 v
  let eqBlocks : (Fin (6 * n) → Bool) ≃ (Fin n → Fin 6 → Bool) :=
    { toFun := fun q j a => q (mppBlockEmb n j a)
      invFun := fun f idx =>
        let p := (qubitEquiv n).symm idx
        f p.1 (if p.2.1 then ⟨p.2.2.val + 3, by omega⟩ else ⟨p.2.2.val, by omega⟩)
      left_inv := fun q => by
        funext idx
        let p := (qubitEquiv n).symm idx
        have hright : qubitIdx n p.1 p.2.1 p.2.2 = idx := (qubitEquiv n).right_inv idx
        cases hside : p.2.1
        · have hlt : p.2.2.val < 3 := p.2.2.isLt
          simpa [p, mppBlockEmb_apply_lt, hside, hlt] using congrArg q hright
        · have hge : ¬ p.2.2.val + 3 < 3 := by omega
          simpa [p, mppBlockEmb_apply_ge, hside, hge] using congrArg q hright
      right_inv := fun f => by
        funext j a
        by_cases ha : a.val < 3
        · have hinv : (qubitEquiv n).symm (qubitIdx n j false ⟨a.val, ha⟩) =
              (j, false, ⟨a.val, ha⟩) := (qubitEquiv n).left_inv (j, false, ⟨a.val, ha⟩)
          have ha' : (⟨a.val, by omega⟩ : Fin 6) = a := Fin.ext rfl
          simp [mppBlockEmb_apply_lt, ha, hinv, ha']
        · have hinv : (qubitEquiv n).symm (qubitIdx n j true ⟨a.val - 3, by omega⟩) =
              (j, true, ⟨a.val - 3, by omega⟩) :=
            (qubitEquiv n).left_inv (j, true, ⟨a.val - 3, by omega⟩)
          have ha' : (⟨a.val - 3 + 3, by omega⟩ : Fin 6) = a := Fin.ext (by dsimp; omega)
          simp [mppBlockEmb_apply_ge, ha, hinv, ha'] }
  intro hmid0
  apply hamp_nonzero
  let eSplit : (Fin n → Fin 6 → Bool) ≃
      ({j : Fin n // IsMidBlock k l j} → Fin 6 → Bool) ×
      ({j : Fin n // ¬ IsMidBlock k l j} → Fin 6 → Bool) :=
    Equiv.piEquivPiSubtypeProd (IsMidBlock k l) (fun _ => Fin 6 → Bool)
  rw [← Fintype.sum_equiv (eqBlocks.trans eSplit).symm _ _ (fun _ => rfl), Fintype.sum_prod_type]
  rw [Finset.sum_comm]
  refine Finset.sum_eq_zero fun qO _ => ?_
  let outCond : Prop :=
    (∀ h : k.val ≠ 0, ∀ s : Fin 3, zs ⟨0, hn⟩ s =
      qO ⟨⟨0, hn⟩, fun hm => h (by have := hm.1; dsimp at this; omega)⟩ ⟨s.val, by omega⟩) ∧
    (∀ h : l.val ≠ n - 1, ∀ s : Fin 3, ws ⟨n - 1, by omega⟩ s =
      qO ⟨⟨n - 1, by omega⟩, fun hm => h (by have := hm.2; dsimp at this; omega)⟩
        ⟨s.val + 3, by omega⟩) ∧
    (∀ h : 0 < k.val, ∀ s : Fin 3, ws ⟨k.val - 1, by omega⟩ s =
      qO ⟨⟨k.val - 1, by omega⟩, fun hm => by have := hm.1; dsimp at this; omega⟩
        ⟨s.val + 3, by omega⟩) ∧
    (∀ h : l.val + 1 < n, ∀ s : Fin 3, zs ⟨l.val + 1, h⟩ s =
      qO ⟨⟨l.val + 1, h⟩, fun hm => by have := hm.2; dsimp at this; omega⟩ ⟨s.val, by omega⟩)
  let outTerm : ℂ :=
    (if outCond then 1 else 0) *
    (∏ j : {j : Fin n // ¬ IsMidBlock k l j},
      (Cslib.Quantum.Circuit.run (mppBlockCircuit (xs j.1) (ys j.1))
        (fun _ => false)).ofLp (qO j)) *
    (∏ j : {j : Fin (n - 1) // j.val + 1 < k.val ∨ l.val < j.val},
      (Cslib.Quantum.Circuit.matrix
        (circuitV (ys ⟨j.1.val, by omega⟩) (xs ⟨j.1.val + 1, by omega⟩)) :
          Matrix _ _ ℂ)
        (Z ∘ mppSwapEmb n j.1)
        (fin6EquivPair3.symm
          (fun s => qO ⟨⟨j.1.val, by omega⟩, fun hm => by
              rcases j.2 with hlt | hgt <;>
                [exact absurd hm.1 (by dsimp; omega); exact absurd hm.2 (by dsimp; omega)]⟩
              ⟨s.val + 3, by omega⟩,
           fun s => qO ⟨⟨j.1.val + 1, by omega⟩, fun hm => by
              rcases j.2 with hlt | hgt <;>
                [exact absurd hm.1 (by dsimp; omega); exact absurd hm.2 (by dsimp; omega)]⟩
              ⟨s.val, by omega⟩)))
  have hterm_eq (qM : {j : Fin n // IsMidBlock k l j} → Fin 6 → Bool) :
      (Cslib.Quantum.Circuit.matrix (mppStage3 n X) :
          Matrix (Fin (6 * n) → Bool) (Fin (6 * n) → Bool) ℂ)
        Z ((eqBlocks.trans eSplit).symm (qM, qO)) *
      (Cslib.Quantum.Circuit.eval (mppStage12 n X) (ket (fun _ => false))).ofLp
        ((eqBlocks.trans eSplit).symm (qM, qO)) =
      outTerm *
        ((if (∀ s : Fin 3, zs k s = qM ⟨k, le_rfl, le_of_lt hkl⟩ ⟨s.val, by omega⟩) ∧
            (∀ s : Fin 3, ws l s = qM ⟨l, le_of_lt hkl, le_rfl⟩ ⟨s.val + 3, by omega⟩)
         then 1 else 0) *
        (∏ j : {j : Fin n // IsMidBlock k l j},
          (Cslib.Quantum.Circuit.run (mppBlockCircuit (xs j.1) (ys j.1))
            (fun _ => false)).ofLp (qM j)) *
        (∏ j : {j : Fin (n - 1) // IsMidSwap k l j},
          ∏ s : Fin 3, bellMeasAmp
            (ws ⟨j.1.val, by omega⟩ s) (zs ⟨j.1.val + 1, by omega⟩ s)
            (qM ⟨⟨j.1.val, by omega⟩, j.2.1, le_of_lt j.2.2⟩ ⟨s.val + 3, by omega⟩)
            (qM ⟨⟨j.1.val + 1, by omega⟩, by dsimp; have := j.2.1; omega, j.2.2⟩
              ⟨s.val, by omega⟩))) := by
    set q := (eqBlocks.trans eSplit).symm (qM, qO)
    have hq_block (j : Fin n) (a : Fin 6) :
        q (mppBlockEmb n j a) =
          if h : IsMidBlock k l j then qM ⟨j, h⟩ a else qO ⟨j, h⟩ a := by
      have h1 : eqBlocks q j a = q (mppBlockEmb n j a) := rfl
      rw [← h1]
      have h2 : eqBlocks q = eSplit.symm (qM, qO) := by
        simp [q, Equiv.symm_trans_apply]
      rw [h2]
      by_cases hj : IsMidBlock k l j
      · simp only [eSplit, Equiv.piEquivPiSubtypeProd_symm_apply, dite_eq_left hj]
      · simp only [eSplit, Equiv.piEquivPiSubtypeProd_symm_apply, dite_eq_right hj]
    have hq_left (j : Fin n) (s : Fin 3) :
        q (qubitIdx n j false s) =
          if h : IsMidBlock k l j then qM ⟨j, h⟩ ⟨s.val, by omega⟩
          else qO ⟨j, h⟩ ⟨s.val, by omega⟩ := by
      have := hq_block j ⟨s.val, by omega⟩
      simpa [mppBlockEmb_apply_lt, s.isLt] using this
    have hq_right (j : Fin n) (s : Fin 3) :
        q (qubitIdx n j true s) =
          if h : IsMidBlock k l j then qM ⟨j, h⟩ ⟨s.val + 3, by omega⟩
          else qO ⟨j, h⟩ ⟨s.val + 3, by omega⟩ := by
      have := hq_block j ⟨s.val + 3, by omega⟩
      have hge : ¬ s.val + 3 < 3 := by omega
      simpa [mppBlockEmb_apply_ge, hge] using this
    rw [mppStage3_matrix_apply hn X Z q, mppStage12_eval_ket n X q]
    have hprod12 :
        (∏ j : Fin n,
          (Cslib.Quantum.Circuit.run (mppBlockCircuit (xs j) (ys j)) (fun _ => false)).ofLp
            (q ∘ mppBlockEmb n j)) =
        (∏ j : {j : Fin n // IsMidBlock k l j},
          (Cslib.Quantum.Circuit.run (mppBlockCircuit (xs j.1) (ys j.1))
            (fun _ => false)).ofLp (qM j)) *
        (∏ j : {j : Fin n // ¬ IsMidBlock k l j},
          (Cslib.Quantum.Circuit.run (mppBlockCircuit (xs j.1) (ys j.1))
            (fun _ => false)).ofLp (qO j)) := by
      rw [← Fintype.prod_subtype_mul_prod_subtype (IsMidBlock k l)
        (fun j => (Cslib.Quantum.Circuit.run (mppBlockCircuit (xs j) (ys j))
          (fun _ => false)).ofLp (q ∘ mppBlockEmb n j))]
      refine congrArg₂ (· * ·) ?_ ?_
      · refine Finset.prod_congr rfl fun j _ =>
          congrArg
            (Cslib.Quantum.Circuit.run (mppBlockCircuit (xs j.1) (ys j.1))
              (fun _ => false)).ofLp
            (funext fun a => by rw [Function.comp_apply, hq_block, dite_eq_left j.2])
      · refine Finset.prod_congr rfl fun j _ =>
          congrArg
            (Cslib.Quantum.Circuit.run (mppBlockCircuit (xs j.1) (ys j.1))
              (fun _ => false)).ofLp
            (funext fun a => by rw [Function.comp_apply, hq_block, dite_eq_right j.2])
    let PswapCut (j : Fin (n - 1)) : Prop := j.val + 1 = k.val ∨ j.val = l.val
    have hswap_part :
        (∏ j : Fin (n - 1),
          (Cslib.Quantum.Circuit.matrix
            (circuitV (ys ⟨j.val, by omega⟩) (xs ⟨j.val + 1, by omega⟩)) :
              Matrix _ _ ℂ) (Z ∘ mppSwapEmb n j) (q ∘ mppSwapEmb n j)) =
        (∏ j : {j : Fin (n - 1) // IsMidSwap k l j},
          ∏ s : Fin 3, bellMeasAmp
            (ws ⟨j.1.val, by omega⟩ s) (zs ⟨j.1.val + 1, by omega⟩ s)
            (qM ⟨⟨j.1.val, by omega⟩, j.2.1, le_of_lt j.2.2⟩ ⟨s.val + 3, by omega⟩)
            (qM ⟨⟨j.1.val + 1, by omega⟩, by dsimp; have := j.2.1; omega, j.2.2⟩
              ⟨s.val, by omega⟩)) *
        (∏ j : {j : Fin (n - 1) // PswapCut j},
          if Z ∘ mppSwapEmb n j.1 = q ∘ mppSwapEmb n j.1 then (1 : ℂ) else 0) *
        (∏ j : {j : Fin (n - 1) // j.val + 1 < k.val ∨ l.val < j.val},
          (Cslib.Quantum.Circuit.matrix
            (circuitV (ys ⟨j.1.val, by omega⟩) (xs ⟨j.1.val + 1, by omega⟩)) :
              Matrix _ _ ℂ)
            (Z ∘ mppSwapEmb n j.1)
            (fin6EquivPair3.symm
              (fun s => qO ⟨⟨j.1.val, by omega⟩, fun hm => by
                  rcases j.2 with hlt | hgt <;>
                    [exact absurd hm.1 (by dsimp; omega); exact absurd hm.2 (by dsimp; omega)]⟩
                  ⟨s.val + 3, by omega⟩,
               fun s => qO ⟨⟨j.1.val + 1, by omega⟩, fun hm => by
                  rcases j.2 with hlt | hgt <;>
                    [exact absurd hm.1 (by dsimp; omega); exact absurd hm.2 (by dsimp; omega)]⟩
                  ⟨s.val, by omega⟩))) := by
      let Vterm (j : Fin (n - 1)) : ℂ :=
        (Cslib.Quantum.Circuit.matrix
          (circuitV (ys ⟨j.val, by omega⟩) (xs ⟨j.val + 1, by omega⟩)) :
            Matrix (Fin 6 → Bool) (Fin 6 → Bool) ℂ) (Z ∘ mppSwapEmb n j) (q ∘ mppSwapEmb n j)
      have hsplit1 : (∏ j : Fin (n - 1), Vterm j) =
          (∏ j : {j : Fin (n - 1) // IsMidSwap k l j}, Vterm j.1) *
          (∏ j : {j : Fin (n - 1) // ¬ IsMidSwap k l j}, Vterm j.1) :=
        (Fintype.prod_subtype_mul_prod_subtype (IsMidSwap k l) Vterm).symm
      have hrest :
          (∏ j : {j : Fin (n - 1) // ¬ IsMidSwap k l j}, Vterm j.1) =
          (∏ j : {j : Fin (n - 1) // PswapCut j},
            if Z ∘ mppSwapEmb n j.1 = q ∘ mppSwapEmb n j.1 then (1 : ℂ) else 0) *
          (∏ j : {j : Fin (n - 1) // j.val + 1 < k.val ∨ l.val < j.val},
            (Cslib.Quantum.Circuit.matrix
              (circuitV (ys ⟨j.1.val, by omega⟩) (xs ⟨j.1.val + 1, by omega⟩)) :
                Matrix _ _ ℂ)
              (Z ∘ mppSwapEmb n j.1)
              (fin6EquivPair3.symm
                (fun s => qO ⟨⟨j.1.val, by omega⟩, fun hm => by
                    rcases j.2 with hlt | hgt <;>
                      [exact absurd hm.1 (by dsimp; omega); exact absurd hm.2 (by dsimp; omega)]⟩
                    ⟨s.val + 3, by omega⟩,
                 fun s => qO ⟨⟨j.1.val + 1, by omega⟩, fun hm => by
                    rcases j.2 with hlt | hgt <;>
                      [exact absurd hm.1 (by dsimp; omega); exact absurd hm.2 (by dsimp; omega)]⟩
                    ⟨s.val, by omega⟩))) := by
        rw [← Fintype.prod_subtype_mul_prod_subtype
          (fun j : {j : Fin (n - 1) // ¬ IsMidSwap k l j} => PswapCut j.1)
          (fun j => Vterm j.1)]
        refine congrArg₂ (· * ·) ?_ ?_
        · refine Fintype.prod_equiv
            { toFun := fun ⟨⟨j, _⟩, hc⟩ => ⟨j, hc⟩
              invFun := fun ⟨j, hc⟩ => ⟨⟨j, fun hm => by
                rcases hc with h1 | h2 <;>
                  [exact absurd hm.1 (by omega); exact absurd hm.2 (by omega)]⟩, hc⟩
              left_inv := fun ⟨⟨_, _⟩, _⟩ => rfl
              right_inv := fun ⟨_, _⟩ => rfl } _ _ fun ⟨⟨j, _⟩, hc⟩ => ?_
          dsimp only [Vterm]
          rcases hc with h1 | h2
          · rw [hV_cutL j h1, Cslib.Quantum.Circuit.matrix_nil, Submonoid.coe_one, Matrix.one_apply]
            rfl
          · rw [hV_cutR j h2, Cslib.Quantum.Circuit.matrix_nil, Submonoid.coe_one, Matrix.one_apply]
            rfl
        · refine Fintype.prod_equiv
            { toFun := fun ⟨⟨j, hnm⟩, hnc⟩ => ⟨j, by
                simp only [IsMidSwap, PswapCut, not_and_or, not_or, not_le, not_lt] at hnm hnc
                omega⟩
              invFun := fun ⟨j, hout⟩ => ⟨⟨j, fun hm => by
                rcases hout with h1 | h2 <;>
                  [exact absurd hm.1 (by omega); exact absurd hm.2 (by omega)]⟩,
                fun hc => by
                  dsimp only [PswapCut] at hc
                  rcases hout with h1 | h2 <;> rcases hc with hc1 | hc2 <;> omega⟩
              left_inv := fun ⟨⟨_, _⟩, _⟩ => rfl
              right_inv := fun ⟨_, _⟩ => rfl } _ _ fun ⟨⟨j, hnm⟩, hnc⟩ => ?_
          have hout : j.val + 1 < k.val ∨ l.val < j.val := by
            simp only [IsMidSwap, PswapCut, not_and_or, not_or, not_le, not_lt] at hnm hnc; omega
          dsimp only [Vterm]
          refine congrArg
            ((Cslib.Quantum.Circuit.matrix
              (circuitV (ys ⟨j.val, by omega⟩) (xs ⟨j.val + 1, by omega⟩)) :
                Matrix (Fin 6 → Bool) (Fin 6 → Bool) ℂ) (Z ∘ mppSwapEmb n j)) ?_
          funext a
          by_cases ha : a.val < 3
          · have hnp : ¬ IsMidBlock k l ⟨j.val, by omega⟩ := fun hm => by
              rcases hout with h1 | h2 <;>
                [exact absurd hm.1 (by dsimp; omega); exact absurd hm.2 (by dsimp; omega)]
            simp [Function.comp_apply, mppSwapEmb_apply_lt, ha, hq_right, dite_eq_right hnp,
              fin6EquivPair3_symm_apply_lt]
          · have hnp : ¬ IsMidBlock k l ⟨j.val + 1, by omega⟩ := fun hm => by
              rcases hout with h1 | h2 <;>
                [exact absurd hm.1 (by dsimp; omega); exact absurd hm.2 (by dsimp; omega)]
            simp [Function.comp_apply, mppSwapEmb_apply_ge, ha, hq_left, dite_eq_right hnp,
              fin6EquivPair3_symm_apply_ge]
      have hmid_eq :
          (∏ j : {j : Fin (n - 1) // IsMidSwap k l j}, Vterm j.1) =
          (∏ j : {j : Fin (n - 1) // IsMidSwap k l j},
            ∏ s : Fin 3, bellMeasAmp
              (ws ⟨j.1.val, by omega⟩ s) (zs ⟨j.1.val + 1, by omega⟩ s)
              (qM ⟨⟨j.1.val, by omega⟩, j.2.1, le_of_lt j.2.2⟩ ⟨s.val + 3, by omega⟩)
              (qM ⟨⟨j.1.val + 1, by omega⟩, by dsimp; have := j.2.1; omega, j.2.2⟩
                ⟨s.val, by omega⟩)) := by
        refine Finset.prod_congr rfl fun j _ => ?_
        dsimp only [Vterm]
        rw [hV_mid j.1 j.2.1 j.2.2, bellChangeCircuit_matrix_apply]
        refine Finset.prod_congr rfl fun s _ => ?_
        have hs : s.val < 3 := s.isLt
        have hge : ¬ s.val + 3 < 3 := by omega
        have hp1 : IsMidBlock k l ⟨j.1.val, by omega⟩ := ⟨j.2.1, le_of_lt j.2.2⟩
        have hp2 : IsMidBlock k l ⟨j.1.val + 1, by omega⟩ :=
          ⟨by dsimp; have := j.2.1; omega, j.2.2⟩
        simp [Function.comp_apply, mppSwapEmb_apply_lt, mppSwapEmb_apply_ge, hs, hge, ws, zs,
          mppSplit_fst_apply, mppSplit_snd_apply, hq_right, hq_left, dite_eq_left hp1,
          dite_eq_left hp2]
      exact hsplit1.trans ((congrArg₂ (· * ·) hmid_eq hrest).trans (mul_assoc _ _ _).symm)
    let midCond : Prop :=
      (∀ s : Fin 3, zs k s = qM ⟨k, le_rfl, le_of_lt hkl⟩ ⟨s.val, by omega⟩) ∧
      (∀ s : Fin 3, ws l s = qM ⟨l, le_of_lt hkl, le_rfl⟩ ⟨s.val + 3, by omega⟩)
    have hcut_iff :
        ((∀ s : Fin 3, Z (qubitIdx n ⟨0, hn⟩ false s) = q (qubitIdx n ⟨0, hn⟩ false s)) ∧
         (∀ s : Fin 3, Z (qubitIdx n ⟨n - 1, by omega⟩ true s) =
           q (qubitIdx n ⟨n - 1, by omega⟩ true s)) ∧
         (∀ j : {j : Fin (n - 1) // PswapCut j}, Z ∘ mppSwapEmb n j.1 = q ∘ mppSwapEmb n j.1)) ↔
        outCond ∧ midCond := by
      have hswap_eq (j : Fin (n - 1)) :
          Z ∘ mppSwapEmb n j = q ∘ mppSwapEmb n j ↔
          (∀ s : Fin 3, ws ⟨j.val, by omega⟩ s = q (qubitIdx n ⟨j.val, by omega⟩ true s)) ∧
          (∀ s : Fin 3, zs ⟨j.val + 1, by omega⟩ s =
            q (qubitIdx n ⟨j.val + 1, by omega⟩ false s)) := by
        rw [funext_iff]
        constructor
        · intro h
          refine ⟨fun s => ?_, fun s => ?_⟩
          · have := h ⟨s.val, by omega⟩
            simpa [mppSwapEmb_apply_lt, s.isLt, ws, mppSplit_snd_apply] using this
          · have := h ⟨s.val + 3, by omega⟩
            have hge : ¬ s.val + 3 < 3 := by omega
            simpa [mppSwapEmb_apply_ge, hge, zs, mppSplit_fst_apply] using this
        · rintro ⟨hw, hz⟩ a
          by_cases ha : a.val < 3
          · simpa [mppSwapEmb_apply_lt, ha, ws, mppSplit_snd_apply] using hw ⟨a.val, ha⟩
          · simpa [mppSwapEmb_apply_ge, ha, zs, mppSplit_fst_apply] using hz ⟨a.val - 3, by omega⟩
      constructor
      · rintro ⟨h0, hlast, hcuts⟩
        refine ⟨⟨?_, ?_, ?_, ?_⟩, ?_, ?_⟩
        · intro hk0 s
          have hnp : ¬ IsMidBlock k l ⟨0, hn⟩ := fun hm =>
            hk0 (by have := hm.1; dsimp at this; omega)
          simpa [zs, mppSplit_fst_apply, hq_left, dite_eq_right hnp] using h0 s
        · intro hln s
          have hnp : ¬ IsMidBlock k l ⟨n - 1, by omega⟩ := fun hm =>
            hln (by have := hm.2; dsimp at this; omega)
          simpa [ws, mppSplit_snd_apply, hq_right, dite_eq_right hnp] using hlast s
        · intro hkpos s
          let j : Fin (n - 1) := ⟨k.val - 1, by have := k.isLt; omega⟩
          have hc := (hswap_eq j).mp (hcuts ⟨j, Or.inl (by dsimp [j]; omega)⟩)
          have hnp : ¬ IsMidBlock k l ⟨k.val - 1, by omega⟩ := fun hm => by
            have := hm.1; dsimp at this; omega
          simpa [j, hq_right, dite_eq_right hnp] using hc.1 s
        · intro hlt s
          let j : Fin (n - 1) := ⟨l.val, by omega⟩
          have hc := (hswap_eq j).mp (hcuts ⟨j, Or.inr rfl⟩)
          have hnp : ¬ IsMidBlock k l ⟨l.val + 1, hlt⟩ := fun hm => by
            have := hm.2; dsimp at this; omega
          simpa [j, hq_left, dite_eq_right hnp] using hc.2 s
        · intro s
          by_cases hk0 : k.val = 0
          · have hkeq : (⟨0, hn⟩ : Fin n) = k := Fin.ext hk0.symm
            have hp : IsMidBlock k l k := ⟨le_rfl, le_of_lt hkl⟩
            simpa [hkeq, zs, mppSplit_fst_apply, hq_left, dite_eq_left hp] using h0 s
          · let j : Fin (n - 1) := ⟨k.val - 1, by have := k.isLt; omega⟩
            have hc := (hswap_eq j).mp (hcuts ⟨j, Or.inl (by dsimp [j]; omega)⟩)
            have hkeq : (⟨j.val + 1, by omega⟩ : Fin n) = k := Fin.ext (by dsimp [j]; omega)
            have hp : IsMidBlock k l k := ⟨le_rfl, le_of_lt hkl⟩
            simpa [hkeq, hq_left, dite_eq_left hp] using hc.2 s
        · intro s
          by_cases hln : l.val = n - 1
          · have hleq : (⟨n - 1, by omega⟩ : Fin n) = l := Fin.ext hln.symm
            have hp : IsMidBlock k l l := ⟨le_of_lt hkl, le_rfl⟩
            simpa [hleq, ws, mppSplit_snd_apply, hq_right, dite_eq_left hp] using hlast s
          · let j : Fin (n - 1) := ⟨l.val, by have := l.isLt; omega⟩
            have hc := (hswap_eq j).mp (hcuts ⟨j, Or.inr rfl⟩)
            have hleq : (⟨j.val, by omega⟩ : Fin n) = l := Fin.ext rfl
            have hp : IsMidBlock k l l := ⟨le_of_lt hkl, le_rfl⟩
            simpa [hleq, hq_right, dite_eq_left hp] using hc.1 s
      · rintro ⟨⟨h0, hlast, hcutL, hcutR⟩, hzk, hwl⟩
        refine ⟨fun s => ?_, fun s => ?_, fun ⟨j, hj⟩ => (hswap_eq j).mpr ?_⟩
        · by_cases hk0 : k.val = 0
          · have hkeq : (⟨0, hn⟩ : Fin n) = k := Fin.ext hk0.symm
            have hp : IsMidBlock k l k := ⟨le_rfl, le_of_lt hkl⟩
            simpa [hkeq, zs, mppSplit_fst_apply, hq_left, dite_eq_left hp] using hzk s
          · have hnp : ¬ IsMidBlock k l ⟨0, hn⟩ := fun hm =>
              hk0 (by have := hm.1; dsimp at this; omega)
            simpa [zs, mppSplit_fst_apply, hq_left, dite_eq_right hnp] using h0 hk0 s
        · by_cases hln : l.val = n - 1
          · have hleq : (⟨n - 1, by omega⟩ : Fin n) = l := Fin.ext hln.symm
            have hp : IsMidBlock k l l := ⟨le_of_lt hkl, le_rfl⟩
            simpa [hleq, ws, mppSplit_snd_apply, hq_right, dite_eq_left hp] using hwl s
          · have hnp : ¬ IsMidBlock k l ⟨n - 1, by omega⟩ := fun hm =>
              hln (by have := hm.2; dsimp at this; omega)
            simpa [ws, mppSplit_snd_apply, hq_right, dite_eq_right hnp] using hlast hln s
        · rcases hj with hjk | hjl
          · refine ⟨fun s => ?_, fun s => ?_⟩
            · have hjeq : (⟨j.val, by omega⟩ : Fin n) = ⟨k.val - 1, by omega⟩ :=
                Fin.ext (by dsimp; omega)
              have hnp : ¬ IsMidBlock k l ⟨k.val - 1, by omega⟩ := fun hm => by
                have := hm.1; dsimp at this; omega
              simpa [hjeq, hq_right, dite_eq_right hnp] using hcutL (by omega) s
            · have hkeq : (⟨j.val + 1, by omega⟩ : Fin n) = k := Fin.ext hjk
              have hp : IsMidBlock k l k := ⟨le_rfl, le_of_lt hkl⟩
              simpa [hkeq, hq_left, dite_eq_left hp] using hzk s
          · refine ⟨fun s => ?_, fun s => ?_⟩
            · have hleq : (⟨j.val, by omega⟩ : Fin n) = l := Fin.ext hjl
              have hp : IsMidBlock k l l := ⟨le_of_lt hkl, le_rfl⟩
              simpa [hleq, hq_right, dite_eq_left hp] using hwl s
            · have hlt : l.val + 1 < n := by omega
              have hjeq : (⟨j.val + 1, by omega⟩ : Fin n) = ⟨l.val + 1, hlt⟩ :=
                Fin.ext (by dsimp; omega)
              have hnp : ¬ IsMidBlock k l ⟨l.val + 1, hlt⟩ := fun hm => by
                have := hm.2; dsimp at this; omega
              simpa [hjeq, hq_left, dite_eq_right hnp] using hcutR hlt s
    have hcut_prod :
        (∏ j : {j : Fin (n - 1) // PswapCut j},
          if Z ∘ mppSwapEmb n j.1 = q ∘ mppSwapEmb n j.1 then (1 : ℂ) else 0) =
        if ∀ j : {j : Fin (n - 1) // PswapCut j}, Z ∘ mppSwapEmb n j.1 = q ∘ mppSwapEmb n j.1
        then 1 else 0 := by
      by_cases hall : ∀ j : {j : Fin (n - 1) // PswapCut j},
          Z ∘ mppSwapEmb n j.1 = q ∘ mppSwapEmb n j.1
      · rw [ite_eq_left hall]; refine Finset.prod_eq_one fun j _ => ite_eq_left (hall j)
      · rw [ite_eq_right hall]; push Not at hall; obtain ⟨j, hj⟩ := hall
        exact Finset.prod_eq_zero (Finset.mem_univ j) (ite_eq_right hj)
    rw [hprod12, hswap_part, hcut_prod]
    by_cases h1 : (∀ s : Fin 3, Z (qubitIdx n ⟨0, hn⟩ false s) = q (qubitIdx n ⟨0, hn⟩ false s)) ∧
        (∀ s : Fin 3, Z (qubitIdx n ⟨n - 1, by omega⟩ true s) =
          q (qubitIdx n ⟨n - 1, by omega⟩ true s))
    · by_cases h2 : ∀ j : {j : Fin (n - 1) // PswapCut j},
          Z ∘ mppSwapEmb n j.1 = q ∘ mppSwapEmb n j.1
      · obtain ⟨hO, hM⟩ := hcut_iff.mp ⟨h1.1, h1.2, h2⟩
        have hM' : (∀ s : Fin 3, zs k s = qM ⟨k, le_rfl, le_of_lt hkl⟩ ⟨s.val, by omega⟩) ∧
            (∀ s : Fin 3, ws l s = qM ⟨l, le_of_lt hkl, le_rfl⟩ ⟨s.val + 3, by omega⟩) := hM
        rw [ite_eq_left h1, ite_eq_left h2, ite_eq_left hM']
        simp only [outTerm, ite_eq_left hO, one_mul, mul_one]
        ring
      · have hnot : ¬ (outCond ∧ midCond) := fun h => h2 (hcut_iff.mpr h).2.2
        rw [ite_eq_left h1, ite_eq_right h2, mul_zero, zero_mul, zero_mul]
        by_cases hO : outCond
        · have hM' : ¬ ((∀ s : Fin 3, zs k s = qM ⟨k, le_rfl, le_of_lt hkl⟩ ⟨s.val, by omega⟩) ∧
              (∀ s : Fin 3, ws l s = qM ⟨l, le_of_lt hkl, le_rfl⟩ ⟨s.val + 3, by omega⟩)) :=
            fun hm => hnot ⟨hO, hm⟩
          rw [ite_eq_right hM', zero_mul, zero_mul, mul_zero]
        · simp [outTerm, hO]
    · have hnot : ¬ (outCond ∧ midCond) := fun h =>
        h1 ⟨(hcut_iff.mpr h).1, (hcut_iff.mpr h).2.1⟩
      rw [ite_eq_right h1, zero_mul]
      by_cases hO : outCond
      · have hM' : ¬ ((∀ s : Fin 3, zs k s = qM ⟨k, le_rfl, le_of_lt hkl⟩ ⟨s.val, by omega⟩) ∧
            (∀ s : Fin 3, ws l s = qM ⟨l, le_of_lt hkl, le_rfl⟩ ⟨s.val + 3, by omega⟩)) :=
          fun hm => hnot ⟨hO, hm⟩
        rw [ite_eq_right hM', zero_mul, zero_mul, mul_zero]
      · simp [outTerm, hO]
  simp_rw [hterm_eq, ← Finset.mul_sum]
  change outTerm * mppMidSum k l hkl u v Z = 0
  rw [hmid0, mul_zero]

/-- Exact collapse of `mppMidSum k l hkl u v Z` via the 3 parallel entanglement-swapping chains
to `C · (gmpgFinalState α β u v).ofLp (z_k, w_l)` with `α_s = ∏_{j=k}^{l-1} w_j^s` and
`β_s = ∏_{j=k}^{l-1} z_{j+1}^s`. -/
private theorem mppMidSum_eq_mul_gmpgFinalState {n : ℕ} {k l : Fin n} (hkl : k < l)
    (u v : Fin 5) (Z : Fin (6 * n) → Bool) :
    let (zs, ws) := mppSplit n Z
    let α : Fin 3 → Bool := fun s =>
      xorRange (fun i => if hi : i < n then ws ⟨i, hi⟩ s else false) k.val (l.val - k.val)
    let β : Fin 3 → Bool := fun s =>
      xorRange (fun i => if hi : i + 1 < n then zs ⟨i + 1, hi⟩ s else false) k.val (l.val - k.val)
    ∃ C : ℂ, mppMidSum k l hkl u v Z = C * (gmpgFinalState α β u v).ofLp (zs k, ws l) := by
  set X := instanceInput n k l u v
  set xs := (mppSplit n X).1
  set ys := (mppSplit n X).2
  set zs := (mppSplit n Z).1
  set ws := (mppSplit n Z).2
  let m := l.val - k.val
  have hm_pos : 0 < m := by omega
  let wN (s : Fin 3) (i : ℕ) : Bool := if hi : i < n then ws ⟨i, hi⟩ s else false
  let zN (s : Fin 3) (i : ℕ) : Bool := if hi : i + 1 < n then zs ⟨i + 1, hi⟩ s else false
  set α : Fin 3 → Bool := fun s => xorRange (wN s) k.val m
  set β : Fin 3 → Bool := fun s => xorRange (zN s) k.val m
  have hxs : ∀ i : Fin n, xs i = if i = k then encodeEdge u else allOnes3 := by
    intro i; funext s; simp [xs, X, instanceInput, mppSplit_fst_apply]
  have hys : ∀ j : Fin n, ys j = if j = l then encodeEdge v else allOnes3 := by
    intro j; funext s; simp [ys, X, instanceInput, mppSplit_snd_apply]
  obtain ⟨c0, _, hc0⟩ := swapChain1_eq (wN 0) (zN 0) k.val m
  obtain ⟨c1, _, hc1⟩ := swapChain1_eq (wN 1) (zN 1) k.val m
  obtain ⟨c2, _, hc2⟩ := swapChain1_eq (wN 2) (zN 2) k.val m
  refine ⟨c0 * c1 * c2, ?_⟩
  let eMid : ({j : Fin n // IsMidBlock k l j} → Fin 6 → Bool) ≃
      ((Fin 3 → Bool) × (Fin 3 → Bool)) × (Fin 3 → Fin m → Bool × Bool) :=
    { toFun := fun qM =>
        ((fun s => qM ⟨k, le_rfl, le_of_lt hkl⟩ ⟨s.val, by omega⟩,
          fun s => qM ⟨l, le_of_lt hkl, le_rfl⟩ ⟨s.val + 3, by omega⟩),
         fun s i =>
          (qM ⟨⟨k.val + i.val, by omega⟩, by dsimp; omega, by dsimp; omega⟩
            ⟨s.val + 3, by omega⟩,
           qM ⟨⟨k.val + i.val + 1, by omega⟩, by dsimp; omega, by dsimp; omega⟩
            ⟨s.val, by omega⟩))
      invFun := fun ⟨⟨a0, bm⟩, F⟩ j c =>
        if hc : c.val < 3 then
          if hj : j.1.val = k.val then a0 ⟨c.val, hc⟩
          else (F ⟨c.val, hc⟩ ⟨j.1.val - k.val - 1, by have := j.2.1; have := j.2.2; omega⟩).2
        else
          if hj : j.1.val = l.val then bm ⟨c.val - 3, by omega⟩
          else (F ⟨c.val - 3, by omega⟩
            ⟨j.1.val - k.val, by have := j.2.1; have := j.2.2; omega⟩).1
      left_inv := fun qM => by
        funext j c
        by_cases hc : c.val < 3
        · by_cases hj : j.1.val = k.val
          · have hj' : j = ⟨k, le_rfl, le_of_lt hkl⟩ := Subtype.ext (Fin.ext hj)
            subst hj'; simp [hc]
          · have hjeq : (⟨⟨k.val + (j.1.val - k.val - 1) + 1, by omega⟩,
                by dsimp; omega, by dsimp; omega⟩ : {j : Fin n // IsMidBlock k l j}) = j :=
              Subtype.ext (Fin.ext (by have := j.2.1; have := j.2.2; dsimp; omega))
            simp [hc, hj, hjeq]
        · by_cases hj : j.1.val = l.val
          · have hj' : j = ⟨l, le_of_lt hkl, le_rfl⟩ := Subtype.ext (Fin.ext hj)
            subst hj'
            have hc' : (⟨c.val - 3 + 3, by omega⟩ : Fin 6) = c := Fin.ext (by dsimp; omega)
            simp [hc, hc']
          · have hjeq : (⟨⟨k.val + (j.1.val - k.val), by omega⟩,
                by dsimp; omega, by dsimp; omega⟩ : {j : Fin n // IsMidBlock k l j}) = j :=
              Subtype.ext (Fin.ext (by have := j.2.1; have := j.2.2; dsimp; omega))
            have hc' : (⟨c.val - 3 + 3, by omega⟩ : Fin 6) = c := Fin.ext (by dsimp; omega)
            simp [hc, hj, hjeq, hc']
      right_inv := fun ⟨⟨a0, bm⟩, F⟩ => by
        ext s i
        · simp [s.isLt]
        · have hge : ¬ s.val + 3 < 3 := by omega
          simp [hge]
        · have hge : ¬ s.val + 3 < 3 := by omega
          have hne : k.val + i.val ≠ l.val := by have := i.isLt; omega
          simp [hge, hne]
        · have hne : k.val + i.val + 1 ≠ k.val := by omega
          have hi' : (⟨k.val + i.val + 1 - k.val - 1, by omega⟩ : Fin m) = i :=
            Fin.ext (by dsimp; omega)
          simp [s.isLt, hne, hi'] }
  dsimp only [mppMidSum]
  rw [← Fintype.sum_equiv eMid.symm _ _ (fun _ => rfl), Fintype.sum_prod_type]
  rw [Finset.sum_eq_single (zs k, ws l)]
  · have heval_F (F : Fin 3 → Fin m → Bool × Bool) :
        (if (∀ s : Fin 3, zs k s =
              eMid.symm ((zs k, ws l), F) ⟨k, le_rfl, le_of_lt hkl⟩ ⟨s.val, by omega⟩) ∧
            (∀ s : Fin 3, ws l s =
              eMid.symm ((zs k, ws l), F) ⟨l, le_of_lt hkl, le_rfl⟩ ⟨s.val + 3, by omega⟩)
         then (1 : ℂ) else 0) *
        (∏ j : {j : Fin n // IsMidBlock k l j},
          (Cslib.Quantum.Circuit.run (mppBlockCircuit (xs j.1) (ys j.1))
            (fun _ => false)).ofLp (eMid.symm ((zs k, ws l), F) j)) *
        (∏ j : {j : Fin (n - 1) // IsMidSwap k l j},
          ∏ s : Fin 3, bellMeasAmp
            (ws ⟨j.1.val, by omega⟩ s) (zs ⟨j.1.val + 1, by omega⟩ s)
            (eMid.symm ((zs k, ws l), F) ⟨⟨j.1.val, by omega⟩, j.2.1, le_of_lt j.2.2⟩
              ⟨s.val + 3, by omega⟩)
            (eMid.symm ((zs k, ws l), F)
              ⟨⟨j.1.val + 1, by omega⟩, by dsimp; have := j.2.1; omega, j.2.2⟩
              ⟨s.val, by omega⟩)) =
        ∑ r : Fin 3 → Bool, ∑ t : Fin 3 → Bool,
          (unitaryU (encodeEdge u) : Matrix _ _ ℂ) (zs k) r *
          (unitaryU (encodeEdge v) : Matrix _ _ ℂ) (ws l) t *
          ∏ s : Fin 3,
            ((∏ i : Fin m, bellMeasAmp (wN s (k.val + i.val)) (zN s (k.val + i.val))
                (F s i).1 (F s i).2) *
             bell.ofLp (r s, if h : 0 < m then (F s ⟨0, h⟩).1 else t s) *
             (∏ i : Fin m,
                bell.ofLp ((F s i).2,
                  if h : i.val + 1 < m then (F s ⟨i.val + 1, h⟩).1 else t s))) := by
      have hcond : (∀ s : Fin 3, zs k s =
            eMid.symm ((zs k, ws l), F) ⟨k, le_rfl, le_of_lt hkl⟩ ⟨s.val, by omega⟩) ∧
          (∀ s : Fin 3, ws l s =
            eMid.symm ((zs k, ws l), F) ⟨l, le_of_lt hkl, le_rfl⟩ ⟨s.val + 3, by omega⟩) := by
        refine ⟨fun s => ?_, fun s => ?_⟩
        · simp [eMid, s.isLt]
        · have hge : ¬ s.val + 3 < 3 := by omega
          simp [eMid, hge]
      rw [ite_eq_left hcond, one_mul]
      let jk : {j : Fin n // IsMidBlock k l j} := ⟨k, le_rfl, le_of_lt hkl⟩
      let jl : {j : Fin n // IsMidBlock k l j} := ⟨l, le_of_lt hkl, le_rfl⟩
      have hjkl : jk ≠ jl := fun h => ne_of_lt hkl (congrArg Subtype.val h)
      rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ jk),
        ← Finset.mul_prod_erase _ _ (Finset.mem_erase.mpr ⟨hjkl.symm, Finset.mem_univ jl⟩)]
      have hfk : eMid.symm ((zs k, ws l), F) jk =
          fin6EquivPair3.symm (zs k, fun s => (F s ⟨0, hm_pos⟩).1) := by
        funext c; by_cases hc : c.val < 3
        · simp [eMid, jk, hc, fin6EquivPair3_symm_apply_lt]
        · have hne : k.val ≠ l.val := ne_of_lt hkl
          simp [eMid, jk, hc, hne, fin6EquivPair3_symm_apply_ge]
      have hfl : eMid.symm ((zs k, ws l), F) jl =
          fin6EquivPair3.symm (fun s => (F s ⟨m - 1, by omega⟩).2, ws l) := by
        funext c; by_cases hc : c.val < 3
        · have hne : l.val ≠ k.val := ne_of_gt hkl
          simp [eMid, jl, hc, hne, fin6EquivPair3_symm_apply_lt, m]
        · simp [eMid, jl, hc, fin6EquivPair3_symm_apply_ge]
      have hxk : xs k = encodeEdge u := by rw [hxs, ite_eq_left rfl]
      have hyk : ys k = allOnes3 := by rw [hys, ite_eq_right (ne_of_lt hkl)]
      have hxl : xs l = allOnes3 := by rw [hxs, ite_eq_right (ne_of_gt hkl)]
      have hyl : ys l = encodeEdge v := by rw [hys, ite_eq_left rfl]
      have hbk : (Cslib.Quantum.Circuit.run (mppBlockCircuit (xs k) (ys k)) (fun _ => false)).ofLp
          (eMid.symm ((zs k, ws l), F) jk) =
          ∑ r : Fin 3 → Bool,
            (unitaryU (encodeEdge u) : Matrix _ _ ℂ) (zs k) r *
              ∏ s : Fin 3, bell.ofLp (r s, (F s ⟨0, hm_pos⟩).1) := by
        rw [hxk, hyk, hfk, mppBlock_run_left]
      have hbl : (Cslib.Quantum.Circuit.run (mppBlockCircuit (xs l) (ys l)) (fun _ => false)).ofLp
          (eMid.symm ((zs k, ws l), F) jl) =
          ∑ t : Fin 3 → Bool,
            (unitaryU (encodeEdge v) : Matrix _ _ ℂ) (ws l) t *
              ∏ s : Fin 3, bell.ofLp ((F s ⟨m - 1, by omega⟩).2, t s) := by
        rw [hxl, hyl, hfl, mppBlock_run_right]
      have hint :
          (∏ j ∈ (Finset.univ.erase jk).erase jl,
            (Cslib.Quantum.Circuit.run (mppBlockCircuit (xs j.1) (ys j.1))
              (fun _ => false)).ofLp (eMid.symm ((zs k, ws l), F) j)) =
          ∏ s : Fin 3, ∏ i : Fin (m - 1),
            bell.ofLp ((F s ⟨i.val, by omega⟩).2, (F s ⟨i.val + 1, by omega⟩).1) := by
        rw [Finset.prod_comm]
        let eInt : {j : {j : Fin n // IsMidBlock k l j} //
              j ∈ (Finset.univ.erase jk).erase jl} ≃ Fin (m - 1) :=
          { toFun := fun ⟨j, hj⟩ =>
              ⟨j.1.val - k.val - 1, by
                have hne1 : j ≠ jl := (Finset.mem_erase.mp hj).1
                have hne2 : j ≠ jk := (Finset.mem_erase.mp (Finset.mem_erase.mp hj).2).1
                have h1 : j.1.val ≠ l.val := fun h => hne1 (Subtype.ext (Fin.ext h))
                have h2 : j.1.val ≠ k.val := fun h => hne2 (Subtype.ext (Fin.ext h))
                have := j.2.1; have := j.2.2; omega⟩
            invFun := fun i =>
              ⟨⟨⟨k.val + i.val + 1, by omega⟩, by dsimp; omega, by dsimp; omega⟩, by
                refine Finset.mem_erase.mpr ⟨?_, Finset.mem_erase.mpr ⟨?_, Finset.mem_univ _⟩⟩
                · intro h; have := congrArg (fun x : {j : Fin n // IsMidBlock k l j} => x.1.val) h
                  dsimp [jl] at this; have := i.isLt; omega
                · intro h; have := congrArg (fun x : {j : Fin n // IsMidBlock k l j} => x.1.val) h
                  dsimp [jk] at this; omega⟩
            left_inv := fun ⟨j, hj⟩ => by
              apply Subtype.ext; apply Subtype.ext; apply Fin.ext
              have hne2 : j ≠ jk := (Finset.mem_erase.mp (Finset.mem_erase.mp hj).2).1
              have h2 : j.1.val ≠ k.val := fun h => hne2 (Subtype.ext (Fin.ext h))
              have := j.2.1; dsimp; omega
            right_inv := fun i => Fin.ext (by dsimp; omega) }
        rw [← Finset.prod_coe_sort ((Finset.univ.erase jk).erase jl)]
        rw [Fintype.prod_equiv eInt _
          (fun i => ∏ s : Fin 3,
            bell.ofLp ((F s ⟨i.val, by omega⟩).2, (F s ⟨i.val + 1, by omega⟩).1))
          fun ⟨j, hj⟩ => ?_]
        have hne1 : j ≠ jl := (Finset.mem_erase.mp hj).1
        have hne2 : j ≠ jk := (Finset.mem_erase.mp (Finset.mem_erase.mp hj).2).1
        have h1 : j.1 ≠ l := fun h => hne1 (Subtype.ext h)
        have h2 : j.1 ≠ k := fun h => hne2 (Subtype.ext h)
        rw [hxs, ite_eq_right h2, hys, ite_eq_right h1]
        have hfj : eMid.symm ((zs k, ws l), F) j =
            fin6EquivPair3.symm
              (fun s => (F s ⟨(eInt ⟨j, hj⟩).val, by omega⟩).2,
               fun s => (F s ⟨(eInt ⟨j, hj⟩).val + 1, by omega⟩).1) := by
          funext c
          have hne1v : j.1.val ≠ l.val := fun h => h1 (Fin.ext h)
          have hne2v : j.1.val ≠ k.val := fun h => h2 (Fin.ext h)
          by_cases hc : c.val < 3
          · simp [eMid, hc, hne2v, fin6EquivPair3_symm_apply_lt, eInt]
          · have hi' : (⟨j.1.val - k.val, by omega⟩ : Fin m) =
                ⟨(eInt ⟨j, hj⟩).val + 1, by omega⟩ :=
              Fin.ext (by dsimp [eInt]; have := j.2.1; omega)
            simp [eMid, hc, hne1v, fin6EquivPair3_symm_apply_ge, hi']
        rw [hfj, mppBlock_run_allOnes]
      have hswap :
          (∏ j : {j : Fin (n - 1) // IsMidSwap k l j},
            ∏ s : Fin 3, bellMeasAmp
              (ws ⟨j.1.val, by omega⟩ s) (zs ⟨j.1.val + 1, by omega⟩ s)
              (eMid.symm ((zs k, ws l), F) ⟨⟨j.1.val, by omega⟩, j.2.1, le_of_lt j.2.2⟩
                ⟨s.val + 3, by omega⟩)
              (eMid.symm ((zs k, ws l), F)
                ⟨⟨j.1.val + 1, by omega⟩, by dsimp; have := j.2.1; omega, j.2.2⟩
                ⟨s.val, by omega⟩)) =
          ∏ s : Fin 3, ∏ i : Fin m,
            bellMeasAmp (wN s (k.val + i.val)) (zN s (k.val + i.val)) (F s i).1 (F s i).2 := by
        rw [Finset.prod_comm]
        refine Finset.prod_congr rfl fun s _ => ?_
        let eSw : {j : Fin (n - 1) // IsMidSwap k l j} ≃ Fin m :=
          { toFun := fun j => ⟨j.1.val - k.val, by have := j.2.1; have := j.2.2; omega⟩
            invFun := fun i => ⟨⟨k.val + i.val, by have := i.isLt; have := l.isLt; omega⟩,
              by dsimp; omega, by dsimp; have := i.isLt; omega⟩
            left_inv := fun j => Subtype.ext (Fin.ext (by have := j.2.1; dsimp; omega))
            right_inv := fun i => Fin.ext (by dsimp; omega) }
        refine Fintype.prod_equiv eSw _ _ fun j => ?_
        have hge : ¬ s.val + 3 < 3 := by omega
        have hne_l : j.1.val ≠ l.val := ne_of_lt j.2.2
        have hne_k : j.1.val + 1 ≠ k.val := by have := j.2.1; omega
        have hkj : k.val + (j.1.val - k.val) = j.1.val := by have := j.2.1; omega
        have hkn1 : k.val + (j.1.val - k.val) < n := by omega
        have hkn2 : k.val + (j.1.val - k.val) + 1 < n := by omega
        have hj1 : (⟨k.val + (j.1.val - k.val), hkn1⟩ : Fin n) = ⟨j.1.val, by omega⟩ :=
          Fin.ext hkj
        have hj2 : (⟨k.val + (j.1.val - k.val) + 1, hkn2⟩ : Fin n) =
            ⟨j.1.val + 1, by omega⟩ := Fin.ext (by dsimp; omega)
        have hsub : j.1.val + 1 - k.val - 1 = j.1.val - k.val := by have := j.2.1; omega
        simp [eSw, eMid, hge, s.isLt, hne_l, hne_k, wN, zN, hkn1, hkn2, hj1, hj2, hsub]
      rw [hbk, hbl, hint, hswap]
      rw [Finset.sum_mul, Finset.sum_mul]
      refine Finset.sum_congr rfl fun r _ => ?_
      rw [Finset.sum_mul, Finset.mul_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun t _ => ?_
      have hbell_merge (s : Fin 3) :
          bell.ofLp ((F s ⟨m - 1, by omega⟩).2, t s) *
            (∏ i : Fin (m - 1),
              bell.ofLp ((F s ⟨i.val, by omega⟩).2, (F s ⟨i.val + 1, by omega⟩).1)) =
          ∏ i : Fin m,
            bell.ofLp ((F s i).2,
              if h : i.val + 1 < m then (F s ⟨i.val + 1, h⟩).1 else t s) := by
        have hm_eq : m = (m - 1) + 1 := by omega
        have hsplit :
            (∏ i : Fin m,
              bell.ofLp ((F s i).2,
                if h : i.val + 1 < m then (F s ⟨i.val + 1, h⟩).1 else t s)) =
            (∏ i : Fin (m - 1),
              bell.ofLp ((F s ⟨i.val, by omega⟩).2, (F s ⟨i.val + 1, by omega⟩).1)) *
            bell.ofLp ((F s ⟨m - 1, by omega⟩).2, t s) := by
          let eM : Fin ((m - 1) + 1) ≃ Fin m := finCongr hm_eq.symm
          rw [← Fintype.prod_equiv eM _ _ (fun _ => rfl), Fin.prod_univ_castSucc]
          congr 1
          · refine Finset.prod_congr rfl fun i _ => ?_
            have hi : i.val + 1 < m := by omega
            have h1 : Fin.cast hm_eq.symm i.castSucc = ⟨i.val, by omega⟩ := Fin.ext rfl
            simp [eM, hi, h1]
          · have hlast : ¬ (m - 1) + 1 < m := by omega
            have h2 : Fin.cast hm_eq.symm (Fin.last (m - 1)) = ⟨m - 1, by omega⟩ := Fin.ext rfl
            simp [eM, hlast, h2]
        rw [hsplit, mul_comm]
      have hprod_comb :
          (∏ s : Fin 3, bell.ofLp (r s, (F s ⟨0, hm_pos⟩).1)) *
          ((∏ s : Fin 3, bell.ofLp ((F s ⟨m - 1, by omega⟩).2, t s)) *
           (∏ s : Fin 3, ∏ i : Fin (m - 1),
             bell.ofLp ((F s ⟨i.val, by omega⟩).2, (F s ⟨i.val + 1, by omega⟩).1))) *
          (∏ s : Fin 3, ∏ i : Fin m,
            bellMeasAmp (wN s (k.val + i.val)) (zN s (k.val + i.val)) (F s i).1 (F s i).2) =
          ∏ s : Fin 3,
            ((∏ i : Fin m, bellMeasAmp (wN s (k.val + i.val)) (zN s (k.val + i.val))
                (F s i).1 (F s i).2) *
             bell.ofLp (r s, if h : 0 < m then (F s ⟨0, h⟩).1 else t s) *
             (∏ i : Fin m,
                bell.ofLp ((F s i).2,
                  if h : i.val + 1 < m then (F s ⟨i.val + 1, h⟩).1 else t s))) := by
        rw [← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
        refine Finset.prod_congr rfl fun s _ => ?_
        rw [dite_eq_left hm_pos, ← hbell_merge s]
        ring
      calc (unitaryU (encodeEdge u) : Matrix _ _ ℂ) (zs k) r *
            (∏ s : Fin 3, bell.ofLp (r s, (F s ⟨0, hm_pos⟩).1)) *
            ((unitaryU (encodeEdge v) : Matrix _ _ ℂ) (ws l) t *
              (∏ s : Fin 3, bell.ofLp ((F s ⟨m - 1, by omega⟩).2, t s)) *
              (∏ s : Fin 3, ∏ i : Fin (m - 1),
                bell.ofLp ((F s ⟨i.val, by omega⟩).2, (F s ⟨i.val + 1, by omega⟩).1))) *
            (∏ s : Fin 3, ∏ i : Fin m,
              bellMeasAmp (wN s (k.val + i.val)) (zN s (k.val + i.val)) (F s i).1 (F s i).2)
          = (unitaryU (encodeEdge u) : Matrix _ _ ℂ) (zs k) r *
            (unitaryU (encodeEdge v) : Matrix _ _ ℂ) (ws l) t *
            ((∏ s : Fin 3, bell.ofLp (r s, (F s ⟨0, hm_pos⟩).1)) *
             ((∏ s : Fin 3, bell.ofLp ((F s ⟨m - 1, by omega⟩).2, t s)) *
              (∏ s : Fin 3, ∏ i : Fin (m - 1),
                bell.ofLp ((F s ⟨i.val, by omega⟩).2, (F s ⟨i.val + 1, by omega⟩).1))) *
             (∏ s : Fin 3, ∏ i : Fin m,
               bellMeasAmp (wN s (k.val + i.val)) (zN s (k.val + i.val))
                 (F s i).1 (F s i).2)) := by
            ring
        _ = _ := by rw [hprod_comb]
    have hsum_F :
        (∑ F : Fin 3 → Fin m → Bool × Bool,
          (if (∀ s : Fin 3, zs k s =
                eMid.symm ((zs k, ws l), F) ⟨k, le_rfl, le_of_lt hkl⟩ ⟨s.val, by omega⟩) ∧
              (∀ s : Fin 3, ws l s =
                eMid.symm ((zs k, ws l), F) ⟨l, le_of_lt hkl, le_rfl⟩ ⟨s.val + 3, by omega⟩)
           then (1 : ℂ) else 0) *
          (∏ j : {j : Fin n // IsMidBlock k l j},
            (Cslib.Quantum.Circuit.run (mppBlockCircuit (xs j.1) (ys j.1))
              (fun _ => false)).ofLp (eMid.symm ((zs k, ws l), F) j)) *
          (∏ j : {j : Fin (n - 1) // IsMidSwap k l j},
            ∏ s : Fin 3, bellMeasAmp
              (ws ⟨j.1.val, by omega⟩ s) (zs ⟨j.1.val + 1, by omega⟩ s)
              (eMid.symm ((zs k, ws l), F)
                ⟨⟨j.1.val, by omega⟩, j.2.1, le_of_lt j.2.2⟩ ⟨s.val + 3, by omega⟩)
              (eMid.symm ((zs k, ws l), F)
                ⟨⟨j.1.val + 1, by omega⟩, by dsimp; have := j.2.1; omega, j.2.2⟩
                ⟨s.val, by omega⟩))) =
        ∑ F : Fin 3 → Fin m → Bool × Bool, ∑ r : Fin 3 → Bool, ∑ t : Fin 3 → Bool,
          (unitaryU (encodeEdge u) : Matrix _ _ ℂ) (zs k) r *
          (unitaryU (encodeEdge v) : Matrix _ _ ℂ) (ws l) t *
          ∏ s : Fin 3,
            ((∏ i : Fin m, bellMeasAmp (wN s (k.val + i.val)) (zN s (k.val + i.val))
                (F s i).1 (F s i).2) *
             bell.ofLp (r s, if h : 0 < m then (F s ⟨0, h⟩).1 else t s) *
             (∏ i : Fin m,
                bell.ofLp ((F s i).2,
                  if h : i.val + 1 < m then (F s ⟨i.val + 1, h⟩).1 else t s))) :=
      Finset.sum_congr rfl fun F _ => heval_F F
    rw [hsum_F]
    rw [Finset.sum_comm]
    have hswap2 :
        ∑ r : Fin 3 → Bool, ∑ F : Fin 3 → Fin m → Bool × Bool, ∑ t : Fin 3 → Bool,
          (unitaryU (encodeEdge u) : Matrix _ _ ℂ) (zs k) r *
          (unitaryU (encodeEdge v) : Matrix _ _ ℂ) (ws l) t *
          ∏ s : Fin 3,
            ((∏ i : Fin m, bellMeasAmp (wN s (k.val + i.val)) (zN s (k.val + i.val))
                (F s i).1 (F s i).2) *
             bell.ofLp (r s, if h : 0 < m then (F s ⟨0, h⟩).1 else t s) *
             (∏ i : Fin m,
                bell.ofLp ((F s i).2,
                  if h : i.val + 1 < m then (F s ⟨i.val + 1, h⟩).1 else t s))) =
        ∑ r : Fin 3 → Bool, ∑ t : Fin 3 → Bool,
          (unitaryU (encodeEdge u) : Matrix _ _ ℂ) (zs k) r *
          (unitaryU (encodeEdge v) : Matrix _ _ ℂ) (ws l) t *
          (c0 * c1 * c2 * (bellParam3 α β).ofLp (r, t)) := by
      refine Finset.sum_congr rfl fun r _ => ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun t _ => ?_
      rw [← Finset.mul_sum]
      refine congrArg₂ (· * ·) rfl ?_
      let g (s : Fin 3) (f : Fin m → Bool × Bool) : ℂ :=
        (∏ i : Fin m, bellMeasAmp (wN s (k.val + i.val)) (zN s (k.val + i.val))
          (f i).1 (f i).2) *
        bell.ofLp (r s, if h : 0 < m then (f ⟨0, h⟩).1 else t s) *
        (∏ i : Fin m,
          bell.ofLp ((f i).2,
            if h : i.val + 1 < m then (f ⟨i.val + 1, h⟩).1 else t s))
      change (∑ F : Fin 3 → Fin m → Bool × Bool, ∏ s : Fin 3, g s (F s)) = _
      rw [← Fintype.prod_sum g]
      have hwire (s : Fin 3) :
          (∑ f : Fin m → Bool × Bool, g s f) =
          swapChain1 (wN s) (zN s) k.val m (r s) (t s) := by
        rw [swapChain1_sum_eq (wN s) (zN s) k.val m (r s) (t s), ite_eq_right (by omega)]
      simp_rw [hwire]
      simp only [Fin.prod_univ_three, bellParam3_apply, hc0, hc1, hc2, α, β]
      ring
    rw [hswap2, gmpgFinalState_apply, Finset.mul_sum]
    refine Finset.sum_congr rfl fun r _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun t _ => ?_
    have heq : (unitaryU (encodeEdge u) : Matrix _ _ ℂ) (zs k) r *
          (unitaryU (encodeEdge v) : Matrix _ _ ℂ) (ws l) t *
          (c0 * c1 * c2 * (bellParam3 α β).ofLp (r, t)) =
        c0 * c1 * c2 * ((unitaryU (encodeEdge u) : Matrix _ _ ℂ) (zs k) r *
          (unitaryU (encodeEdge v) : Matrix _ _ ℂ) (ws l) t *
          (bellParam3 α β).ofLp (r, t)) := by ring
    exact heq
  · intro ab _ hab
    refine Finset.sum_eq_zero fun F _ => ?_
    have hneg : ¬ ((∀ s : Fin 3, zs k s =
          eMid.symm (ab, F) ⟨k, le_rfl, le_of_lt hkl⟩ ⟨s.val, by omega⟩) ∧
        (∀ s : Fin 3, ws l s =
          eMid.symm (ab, F) ⟨l, le_of_lt hkl, le_rfl⟩ ⟨s.val + 3, by omega⟩)) := by
      rintro ⟨h1, h2⟩; apply hab; ext s
      · simpa [eMid, s.isLt] using (h1 s).symm
      · have hge : ¬ s.val + 3 < 3 := by omega
        simpa [eMid, hge] using (h2 s).symm
    rw [ite_eq_right hneg, zero_mul, zero_mul]
  · intro h; exact absurd (Finset.mem_univ _) h

/-- **Remarks 2 & 3 (`\label{Rmk:gMPG}`, `main.tex:434-444, 487-519`)**:
for any `X^{in} = instanceInput n k l u v ∈ S_{k, l}` with `k < l`, every output string
`Z^{out}` with `IsMPPSolution n X^{in} Z^{out}` satisfies `fullGeneralizedAccepts α β u v`
on `(complete4 u z_k, complete4 v w_l)` where
`α_s = ∏_{j=k}^{l-1} w_j^s` and `β_s = ∏_{j=k}^{l-1} z_{j+1}^s`. -/
theorem isMPPSolution_implies_fullGeneralizedAccepts {n : ℕ} {k l : Fin n} (hkl : k < l)
    (u v : Fin 5) (Z : Fin (6 * n) → Bool)
    (hsol : IsMPPSolution n (instanceInput n k l u v) Z) :
    let (zs, ws) := mppSplit n Z
    let α : Fin 3 → Bool := fun s =>
      xorRange (fun i => if hi : i < n then ws ⟨i, hi⟩ s else false) k.val (l.val - k.val)
    let β : Fin 3 → Bool := fun s =>
      xorRange (fun i => if hi : i + 1 < n then zs ⟨i + 1, hi⟩ s else false) k.val (l.val - k.val)
    fullGeneralizedAccepts α β u v (complete4 u (zs k)) (complete4 v (ws l)) := by
  have hmid_ne : mppMidSum k l hkl u v Z ≠ 0 := mppMidSum_ne_zero hkl u v Z hsol
  obtain ⟨C, hC⟩ := mppMidSum_eq_mul_gmpgFinalState hkl u v Z
  refine fullGeneralizedAccepts_of_gmpgFinalState_ne_zero _ _ u v _ _ fun h0 => ?_
  exact hmid_ne (by rw [hC, h0, mul_zero])

end Papers.arxiv_2209_15188
