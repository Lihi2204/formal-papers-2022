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

public import CslibFrontier.Computability.Circuit.Quantum.Basic
public import CslibFrontier.Computability.Circuit.Quantum.GateMatrix
public import CslibFrontier.Computability.Circuit.Quantum.PhaseGates
public import CslibFrontier.Foundations.Quantum.Bell
public import CslibFrontier.Foundations.Quantum.Pauli
public import Papers.arxiv_2209_15188.MagicPentagramGame
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Magic Pentagram Pauli Observables, Basis-Change Circuits, and Generalized Bell States

Formalization of the 3-qubit Pauli observables (`Figure 2(a)`, Appendix B), basis-change circuits
`U(x)` (`Figure 3(b)`, `Figure 5`, Appendix D), and generalized Bell states `|Φ_{α,β}⟩`
(Appendices C–D) of
Haesol Han, Jeonghyeon Shin, Minjin Choi, Byung Chan Kim, and Soojoon Lee,
"Quantum advantage through the magic pentagram problem" (`arXiv:2209.15188`).

## Scope and main results

- 3-bit encoding `encodeEdge` of hyperedges `Fin 5` and ancilla bitstring predicate
  `isAncillaBits`.
- 3-qubit Pauli observables `pentagramObservable s t` (`Figure 2(a)`): Hermitian involutions that
  commute along every hyperedge `s`, multiply to `e(s) · I` along `s`, and satisfy
  `(O_{s,t} ⊗ O_{s,t}) |Φ_{α,β}⟩^{⊗ 3} = ℒ_{s,t}(α, β) |Φ_{α,β}⟩^{⊗ 3}`.
- Explicit constant-depth 1- and 2-qubit basis-change circuits `circuitU x` (`Figure 3(b)` and
  `Figure 5`) and unitaries `unitaryU x` satisfying `U(s)† Z_j U(s) = O_{s, o_s⁻¹(j)}` for
  `j ∈ {0, 1, 2}` and `U(s)† (e(s) Z₀ Z₁ Z₂) U(s) = O_{s, o_s⁻¹(3)}`.
- Generalized Bell states `bellParam a b` (`|Φ_{α,β}⟩ = (Z^{(1-α)/2} X^{(1-β)/2} ⊗ I) |Φ⟩`) and
  3-copy state `bellParam3 α β`, together with the computational-basis, `X`-basis (Eq. (2)), and
  `CNOT (H ⊗ I)` circuit-preparation identities of Appendices C and D.
-/

public section

namespace Papers.arxiv_2209_15188

open Matrix Cslib.Quantum Cslib.BitString
open scoped Kronecker

/-! ### 3-bit encoding of hyperedges -/

/-- Canonical 3-bit string encoding of hyperedge `s ∈ Fin 5`:
`0 ↦ 000, 1 ↦ 001, 2 ↦ 010, 3 ↦ 011, 4 ↦ 100`. -/
@[expose] def encodeEdge (s : Fin 5) : Fin 3 → Bool :=
  match s with
  | 0 => ![false, false, false]
  | 1 => ![false, false, true]
  | 2 => ![false, true, false]
  | 3 => ![false, true, true]
  | 4 => ![true, false, false]

/-- Whether a 3-bit string `x` lies in `{101, 110, 111}` (unused in the game, triggering
entanglement swapping in `V`). -/
@[expose] def isAncillaBits (x : Fin 3 → Bool) : Bool :=
  x 0 && (x 1 || x 2)

/-- The canonical ancilla string `111` used in `S_{k,l}`. -/
@[expose] def allOnes3 : Fin 3 → Bool :=
  ![true, true, true]

theorem isAncillaBits_encodeEdge (s : Fin 5) : isAncillaBits (encodeEdge s) = false := by
  fin_cases s <;> decide

theorem isAncillaBits_allOnes3 : isAncillaBits allOnes3 = true := by
  decide

theorem encodeEdge_injective : Function.Injective encodeEdge := by
  intro s₁ s₂ h
  fin_cases s₁ <;> fin_cases s₂ <;> first
    | rfl
    | exact absurd (congrFun h 0) (by decide)
    | exact absurd (congrFun h 1) (by decide)
    | exact absurd (congrFun h 2) (by decide)

theorem encodeEdge_ne_allOnes3 (s : Fin 5) : encodeEdge s ≠ allOnes3 := by
  intro h
  have := congrArg isAncillaBits h
  rw [isAncillaBits_encodeEdge, isAncillaBits_allOnes3] at this
  exact Bool.false_ne_true this

/-! ### 1-qubit and 3-qubit Pauli observables -/

/-- Single-qubit Pauli labels `{I, X, Z}` used in the magic pentagram observables. -/
inductive Pauli1 : Type
  | I : Pauli1
  | X : Pauli1
  | Z : Pauli1
  deriving DecidableEq

/-- Single-qubit `2 × 2` Pauli matrix on `Bool`. -/
noncomputable def pauli1Mat : Pauli1 → Matrix Bool Bool ℂ
  | .I => 1
  | .X => pauliX
  | .Z => pauliZ

theorem pauli1Mat_isHermitian (p : Pauli1) : (pauli1Mat p).IsHermitian := by
  cases p
  · exact Matrix.isHermitian_one
  · exact pauliX_isHermitian
  · exact pauliZ_isHermitian

theorem pauli1Mat_mul_self (p : Pauli1) : pauli1Mat p * pauli1Mat p = 1 := by
  cases p
  · exact Matrix.one_mul 1
  · exact pauliX_mul_self
  · exact pauliZ_mul_self

private def pauli1Anticomm (p q : Pauli1) : Bool :=
  (p == .X && q == .Z) || (p == .Z && q == .X)

private theorem pauli1Mat_mul_comm_sign (p q : Pauli1) :
    pauli1Mat p * pauli1Mat q =
      (signVal (pauli1Anticomm p q) : ℂ) • (pauli1Mat q * pauli1Mat p) := by
  cases p <;> cases q <;>
    simp [pauli1Mat, pauli1Anticomm, signVal, pauliZ_mul_pauliX]

/-- Three-qubit Pauli tensor product `P₀ ⊗ P₁ ⊗ P₂` on `Fin 3 → Bool`. -/
noncomputable def pauli3Mat (p : Fin 3 → Pauli1) :
    Matrix (Fin 3 → Bool) (Fin 3 → Bool) ℂ :=
  Matrix.of fun y x => ∏ i : Fin 3, pauli1Mat (p i) (y i) (x i)

@[simp]
theorem pauli3Mat_apply (p : Fin 3 → Pauli1) (y x : Fin 3 → Bool) :
    pauli3Mat p y x = ∏ i : Fin 3, pauli1Mat (p i) (y i) (x i) := by rfl

theorem pauli3Mat_one : pauli3Mat (fun _ => .I) = 1 := by
  ext y x
  simp only [pauli3Mat_apply, pauli1Mat, Matrix.one_apply]
  by_cases h : y = x
  · subst h; simp
  · rw [ite_eq_right h]
    have hex : ∃ i : Fin 3, y i ≠ x i := by
      by_contra hall; push Not at hall; exact h (funext hall)
    obtain ⟨i, hi⟩ := hex
    exact Finset.prod_eq_zero (Finset.mem_univ i) (ite_eq_right hi)

theorem pauli3Mat_mul (p q : Fin 3 → Pauli1) :
    pauli3Mat p * pauli3Mat q =
      Matrix.of fun y x => ∏ i : Fin 3, (pauli1Mat (p i) * pauli1Mat (q i)) (y i) (x i) := by
  ext y x
  simp only [Matrix.mul_apply, pauli3Mat_apply, Matrix.of_apply]
  have hfactor (z : Fin 3 → Bool) :
      (∏ i : Fin 3, pauli1Mat (p i) (y i) (z i)) *
        (∏ i : Fin 3, pauli1Mat (q i) (z i) (x i)) =
      ∏ i : Fin 3, pauli1Mat (p i) (y i) (z i) * pauli1Mat (q i) (z i) (x i) :=
    (Finset.prod_mul_distrib).symm
  simp_rw [hfactor]
  rw [← Fintype.prod_sum (fun (i : Fin 3) (b : Bool) =>
    pauli1Mat (p i) (y i) b * pauli1Mat (q i) b (x i))]

theorem pauli3Mat_isHermitian (p : Fin 3 → Pauli1) : (pauli3Mat p).IsHermitian := by
  ext y x
  simp only [Matrix.conjTranspose_apply, pauli3Mat_apply, star_prod]
  refine Finset.prod_congr rfl fun i _ => ?_
  have h := congrFun (congrFun (pauli1Mat_isHermitian (p i)).eq (y i)) (x i)
  simpa only [Matrix.conjTranspose_apply] using h

theorem pauli3Mat_mul_self (p : Fin 3 → Pauli1) : pauli3Mat p * pauli3Mat p = 1 := by
  rw [pauli3Mat_mul]
  have h : (Matrix.of fun y x : Fin 3 → Bool =>
      ∏ i : Fin 3, (pauli1Mat (p i) * pauli1Mat (p i)) (y i) (x i)) =
      pauli3Mat (fun _ => .I) := by
    ext y x
    simp only [Matrix.of_apply, pauli3Mat_apply, pauli1Mat_mul_self]
    rfl
  rw [h, pauli3Mat_one]

/-- Single-qubit Pauli `Z` on qubit `q ∈ Fin 3`. -/
noncomputable def pauliZ3 (q : Fin 3) : Matrix (Fin 3 → Bool) (Fin 3 → Bool) ℂ :=
  pauli3Mat (Function.update (fun _ => .I) q .Z)

/-- Single-qubit Pauli `X` on qubit `q ∈ Fin 3`. -/
noncomputable def pauliX3 (q : Fin 3) : Matrix (Fin 3 → Bool) (Fin 3 → Bool) ℂ :=
  pauli3Mat (Function.update (fun _ => .I) q .X)

theorem pauliZ3_apply (q : Fin 3) (y x : Fin 3 → Bool) :
    pauliZ3 q y x = if y = x then (signVal (y q) : ℂ) else 0 := by
  rw [pauliZ3, pauli3Mat_apply]
  by_cases h : y = x
  · subst h
    rw [ite_eq_left rfl, ← Finset.mul_prod_erase _ _ (Finset.mem_univ q)]
    have hrest : ∏ i ∈ Finset.univ.erase q,
        pauli1Mat (Function.update (fun _ => Pauli1.I) q Pauli1.Z i) (y i) (y i) = 1 := by
      refine Finset.prod_eq_one fun i hi => ?_
      have hne : i ≠ q := (Finset.mem_erase.mp hi).1
      simp [Function.update_of_ne hne, pauli1Mat]
    rw [hrest, mul_one, Function.update_self, pauli1Mat, pauliZ_apply, ite_eq_left rfl]
    cases y q <;> simp [signVal]
  · rw [ite_eq_right h]
    have hex : ∃ i : Fin 3, y i ≠ x i := by
      by_contra hall; push Not at hall; exact h (funext hall)
    obtain ⟨i, hi⟩ := hex
    refine Finset.prod_eq_zero (Finset.mem_univ i) ?_
    by_cases hiq : i = q
    · subst hiq
      rw [Function.update_self, pauli1Mat, pauliZ_apply, ite_eq_right hi]
    · rw [Function.update_of_ne hiq, pauli1Mat, Matrix.one_apply, ite_eq_right hi]

theorem pauliZ3_mulVec (q : Fin 3) (v : (Fin 3 → Bool) → ℂ) (y : Fin 3 → Bool) :
    (pauliZ3 q *ᵥ v) y = (signVal (y q) : ℂ) * v y := by
  simp only [Matrix.mulVec, dotProduct, pauliZ3_apply, ite_mul, zero_mul, Finset.sum_ite_eq,
    Finset.mem_univ, ↓reduceIte]

/-- The 10 Pauli observables of the magic pentagram (`Figure 2(a)`), derived directly from
`paramAlphaMask` (`X_i` factors) and `paramBetaMask` (`Z_i` factors). -/
@[expose] def pentagramPauli (s t : Fin 5) (i : Fin 3) : Pauli1 :=
  if paramAlphaMask s t i then .X
  else if paramBetaMask s t i then .Z
  else .I

/-- The 3-qubit Hermitian involutive observable at the intersection vertex `s ∩ t`
(`Figure 2(a)`). -/
noncomputable def pentagramObservable (s t : Fin 5) :
    Matrix (Fin 3 → Bool) (Fin 3 → Bool) ℂ :=
  pauli3Mat (pentagramPauli s t)

theorem pentagramObservable_symm (s t : Fin 5) :
    pentagramObservable s t = pentagramObservable t s := by
  have h : pentagramPauli s t = pentagramPauli t s := by
    revert s t; decide
  rw [pentagramObservable, pentagramObservable, h]

theorem pentagramObservable_isHermitian (s t : Fin 5) :
    (pentagramObservable s t).IsHermitian :=
  pauli3Mat_isHermitian _

theorem pentagramObservable_mul_self (s t : Fin 5) :
    pentagramObservable s t * pentagramObservable s t = 1 :=
  pauli3Mat_mul_self _

/-- Along every hyperedge `s`, the four observables commute pairwise (Appendix B). -/
theorem pentagramObservable_commute (s : Fin 5) (j₁ j₂ : Fin 4) :
    Commute (pentagramObservable s (otherEdge s j₁))
      (pentagramObservable s (otherEdge s j₂)) := by
  have heven :
      ((pauli1Anticomm (pentagramPauli s (otherEdge s j₁) 0)
          (pentagramPauli s (otherEdge s j₂) 0) ^^
        pauli1Anticomm (pentagramPauli s (otherEdge s j₁) 1)
          (pentagramPauli s (otherEdge s j₂) 1)) ^^
       pauli1Anticomm (pentagramPauli s (otherEdge s j₁) 2)
          (pentagramPauli s (otherEdge s j₂) 2)) = false := by
    revert s j₁ j₂; decide
  unfold Commute SemiconjBy pentagramObservable
  rw [pauli3Mat_mul, pauli3Mat_mul]
  ext y x
  simp only [Matrix.of_apply]
  have hterm (i : Fin 3) :
      (pauli1Mat (pentagramPauli s (otherEdge s j₁) i) *
        pauli1Mat (pentagramPauli s (otherEdge s j₂) i)) (y i) (x i) =
      (signVal (pauli1Anticomm (pentagramPauli s (otherEdge s j₁) i)
          (pentagramPauli s (otherEdge s j₂) i)) : ℂ) *
        (pauli1Mat (pentagramPauli s (otherEdge s j₂) i) *
          pauli1Mat (pentagramPauli s (otherEdge s j₁) i)) (y i) (x i) := by
    rw [pauli1Mat_mul_comm_sign]
    rfl
  simp_rw [hterm, Finset.prod_mul_distrib]
  have hprod_sign :
      (∏ i : Fin 3, (signVal (pauli1Anticomm (pentagramPauli s (otherEdge s j₁) i)
        (pentagramPauli s (otherEdge s j₂) i)) : ℂ)) = 1 := by
    rw [Fin.prod_univ_three, ← Complex.ofReal_mul, ← Complex.ofReal_mul,
      ← signVal_xor, ← signVal_xor, heven, signVal_false, Complex.ofReal_one]
  rw [hprod_sign, one_mul]

/-- Along every hyperedge `s`, the product of the four observables equals `e(s) · I`
(Appendix B). -/
theorem pentagramObservable_hyperedge_prod (s : Fin 5) :
    pentagramObservable s (otherEdge s 0) * pentagramObservable s (otherEdge s 1) *
      pentagramObservable s (otherEdge s 2) * pentagramObservable s (otherEdge s 3) =
      (signVal (edgeSign s) : ℂ) • (1 : Matrix (Fin 3 → Bool) (Fin 3 → Bool) ℂ) := by
  have hmul4 (p0 p1 p2 p3 : Fin 3 → Pauli1) :
      pauli3Mat p0 * pauli3Mat p1 * pauli3Mat p2 * pauli3Mat p3 =
        Matrix.of fun y x => ∏ i : Fin 3,
          (pauli1Mat (p0 i) * pauli1Mat (p1 i) * pauli1Mat (p2 i) * pauli1Mat (p3 i))
            (y i) (x i) := by
    have hmul_of (A B : Fin 3 → Matrix Bool Bool ℂ) :
        (Matrix.of fun y x : Fin 3 → Bool => ∏ i : Fin 3, A i (y i) (x i)) *
          (Matrix.of fun y x : Fin 3 → Bool => ∏ i : Fin 3, B i (y i) (x i)) =
        Matrix.of fun y x : Fin 3 → Bool => ∏ i : Fin 3, (A i * B i) (y i) (x i) := by
      ext y x
      simp only [Matrix.mul_apply, Matrix.of_apply]
      have hf (z : Fin 3 → Bool) :
          (∏ i : Fin 3, A i (y i) (z i)) * (∏ i : Fin 3, B i (z i) (x i)) =
          ∏ i : Fin 3, A i (y i) (z i) * B i (z i) (x i) := (Finset.prod_mul_distrib).symm
      simp_rw [hf]
      rw [← Fintype.prod_sum (fun (i : Fin 3) (b : Bool) => A i (y i) b * B i b (x i))]
    rw [pauli3Mat, pauli3Mat, pauli3Mat, pauli3Mat, hmul_of, hmul_of, hmul_of]
  have h1id : (Matrix.of fun y x : Fin 3 → Bool =>
      ∏ i : Fin 3, (1 : Matrix Bool Bool ℂ) (y i) (x i)) = 1 := pauli3Mat_one
  unfold pentagramObservable
  rw [hmul4]
  have hcomp (i : Fin 3) :
      pauli1Mat (pentagramPauli s (otherEdge s 0) i) *
      pauli1Mat (pentagramPauli s (otherEdge s 1) i) *
      pauli1Mat (pentagramPauli s (otherEdge s 2) i) *
      pauli1Mat (pentagramPauli s (otherEdge s 3) i) =
      if s = 4 ∧ i = 1 then -(1 : Matrix Bool Bool ℂ) else 1 := by
    have htuple :
        (pentagramPauli s (otherEdge s 0) i, pentagramPauli s (otherEdge s 1) i,
         pentagramPauli s (otherEdge s 2) i, pentagramPauli s (otherEdge s 3) i) =
        match s, i with
        | 0, 0 => (.Z, .I, .I, .Z) | 0, 1 => (.I, .X, .I, .X) | 0, 2 => (.I, .I, .X, .X)
        | 1, 0 => (.Z, .I, .I, .Z) | 1, 1 => (.I, .Z, .I, .Z) | 1, 2 => (.I, .I, .Z, .Z)
        | 2, 0 => (.X, .I, .I, .X) | 2, 1 => (.I, .X, .I, .X) | 2, 2 => (.I, .I, .Z, .Z)
        | 3, 0 => (.X, .I, .I, .X) | 3, 1 => (.I, .Z, .I, .Z) | 3, 2 => (.I, .I, .X, .X)
        | 4, 0 => (.Z, .X, .X, .Z) | 4, 1 => (.X, .Z, .X, .Z) | 4, 2 => (.X, .X, .Z, .Z) := by
      revert s i; decide
    have hxzx : pauliX * pauliZ * pauliX = -pauliZ := by
      rw [mul_assoc, pauliZ_mul_pauliX, mul_neg, ← mul_assoc, pauliX_mul_self, one_mul]
    fin_cases s <;> fin_cases i <;>
      simp only [Prod.mk.injEq] at htuple <;>
      obtain ⟨h0, h1, h2, h3⟩ := htuple <;>
      rw [h0, h1, h2, h3] <;>
      simp only [pauli1Mat, Matrix.one_mul, Matrix.mul_one, pauliX_mul_self, pauliZ_mul_self]
    all_goals first
      | exact (ite_eq_right (by decide)).symm
      | rw [ite_eq_right (by decide), mul_assoc pauliZ pauliX pauliX, pauliX_mul_self,
          Matrix.mul_one, pauliZ_mul_self]
      | rw [ite_eq_left (by decide), hxzx, neg_mul, pauliZ_mul_self]
  ext y x
  simp only [Matrix.of_apply, hcomp, Matrix.smul_apply, smul_eq_mul, signVal_edgeSign]
  have h1x := congrFun (congrFun h1id y) x
  simp only [Matrix.of_apply] at h1x
  rw [← h1x]
  fin_cases s <;> simp [Fin.prod_univ_three]

/-! ### Basis-change quantum circuits `circuitU` and unitaries `unitaryU` (`Figures 3(b), 5`) -/

/-- The 2-qubit controlled-`Z` gate `CZ = diag(1, 1, 1, -1)`. -/
noncomputable def gateCZ : Gate 2 :=
  Gate.controlled Gate.pauliZ

theorem gateCZ_apply (y x : Fin 2 → Bool) :
    (gateCZ : Matrix (Fin 2 → Bool) (Fin 2 → Bool) ℂ) y x =
      if y = x then (if x 0 && x 1 then -1 else 1) else 0 := by
  simp only [gateCZ, Gate.controlled_apply, Gate.pauliZ_apply]
  by_cases h : y = x
  · subst h
    cases y 0 <;> cases y 1 <;> simp
  · rw [ite_eq_right h]
    by_cases h0 : y 0 = x 0
    · have h1 : y 1 ≠ x 1 := fun h1 => h (funext fun i => by fin_cases i <;> assumption)
      cases hx0 : x 0 <;> simp [h0, h1, hx0]
    · simp [h0]

/-- Single-qubit Hadamard gate placed on wire `q` of a 3-qubit register. -/
@[expose] noncomputable def placedH3 (q : Fin 3) : PlacedGate 3 where
  arity := 1
  gate := Gate.hadamard
  wires := ⟨fun _ => q, fun a b _ => Subsingleton.elim a b⟩

/-- Two-qubit `CZ` gate placed on distinct wires `q₁, q₂` of a 3-qubit register. -/
@[expose] noncomputable def placedCZ3 (q₁ q₂ : Fin 3) (h : q₁ ≠ q₂) : PlacedGate 3 where
  arity := 2
  gate := gateCZ
  wires := ⟨fun i => if i = 0 then q₁ else q₂, by
    intro a b hab
    fin_cases a <;> fin_cases b <;> simp_all⟩

/-- Basis-change 3-qubit circuit `U(x)` (`Figure 3(b)`, `Figure 5`) composed purely of
1-qubit Hadamard and 2-qubit `CZ` gates:
- `000` (`s = 0`): `I ⊗ H ⊗ H`
- `001` (`s = 1`): `I ⊗ I ⊗ I`
- `010` (`s = 2`): `H ⊗ H ⊗ I`
- `011` (`s = 3`): `H ⊗ I ⊗ H`
- `100` (`s = 4`): `H^{⊗ 3} CZ_{01} CZ_{12} CZ_{02} H^{⊗ 3}`
- `101, 110, 111`: `I^{⊗ 3}`. -/
@[expose] noncomputable def circuitU (x : Fin 3 → Bool) : Cslib.Quantum.Circuit 3 :=
  match x 0, x 1, x 2 with
  | false, false, false => [placedH3 1, placedH3 2]
  | false, false, true => []
  | false, true, false => [placedH3 0, placedH3 1]
  | false, true, true => [placedH3 0, placedH3 2]
  | true, false, false =>
      [placedH3 0, placedH3 1, placedH3 2,
       placedCZ3 0 1 (by decide), placedCZ3 1 2 (by decide), placedCZ3 0 2 (by decide),
       placedH3 0, placedH3 1, placedH3 2]
  | _, _, _ => []

/-- The 3-qubit basis-change unitary `U(x)` associated with `circuitU x`. -/
@[expose] noncomputable def unitaryU (x : Fin 3 → Bool) : Gate 3 :=
  Cslib.Quantum.Circuit.matrix (circuitU x)

theorem circuitU_encodeEdge_zero :
    circuitU (encodeEdge 0) = [placedH3 1, placedH3 2] := by rfl

theorem circuitU_encodeEdge_one :
    circuitU (encodeEdge 1) = [] := by rfl

theorem circuitU_encodeEdge_two :
    circuitU (encodeEdge 2) = [placedH3 0, placedH3 1] := by rfl

theorem circuitU_encodeEdge_three :
    circuitU (encodeEdge 3) = [placedH3 0, placedH3 2] := by rfl

theorem circuitU_encodeEdge_four :
    circuitU (encodeEdge 4) =
      [placedH3 0, placedH3 1, placedH3 2,
       placedCZ3 0 1 (by decide), placedCZ3 1 2 (by decide), placedCZ3 0 2 (by decide),
       placedH3 0, placedH3 1, placedH3 2] := by rfl

theorem circuitU_allOnes3 : circuitU allOnes3 = [] := by rfl

theorem circuitU_eq_match (x : Fin 3 → Bool) :
    circuitU x =
      match x 0, x 1, x 2 with
      | false, false, false => [placedH3 1, placedH3 2]
      | false, false, true => []
      | false, true, false => [placedH3 0, placedH3 1]
      | false, true, true => [placedH3 0, placedH3 2]
      | true, false, false =>
          [placedH3 0, placedH3 1, placedH3 2,
           placedCZ3 0 1 (by decide), placedCZ3 1 2 (by decide), placedCZ3 0 2 (by decide),
           placedH3 0, placedH3 1, placedH3 2]
      | _, _, _ => [] := rfl

theorem unitaryU_encodeEdge_one :
    (unitaryU (encodeEdge 1) : Matrix (Fin 3 → Bool) (Fin 3 → Bool) ℂ) = 1 := by
  simp [unitaryU, circuitU_encodeEdge_one]

private theorem placedH3_matrix_apply (q : Fin 3) (y x : Fin 3 → Bool) :
    ((placedH3 q).matrix : Matrix (Fin 3 → Bool) (Fin 3 → Bool) ℂ) y x =
      ∏ i : Fin 3, (if i = q then Gate.hadamardMatrix else 1) (y i) (x i) := by
  classical
  set w : Fin 1 ↪ Fin 3 := (placedH3 q).wires
  have hw0 : w 0 = q := rfl
  rw [PlacedGate.matrix_apply]
  change (if ∀ j : Fin 3, (¬∃ i : Fin 1, w i = j) → y j = x j then
      (Gate.hadamard : Matrix (Fin 1 → Bool) (Fin 1 → Bool) ℂ) (y ∘ w) (x ∘ w) else 0) = _
  have hcond : (∀ j : Fin 3, (¬∃ i : Fin 1, w i = j) → y j = x j) ↔
      ∀ j : Fin 3, j ≠ q → y j = x j := by
    constructor
    · intro h j hj
      exact h j fun ⟨i, heq⟩ => hj (by rw [Fin.eq_zero i] at heq; exact heq.symm.trans hw0)
    · intro h j hj; exact h j fun heq => hj ⟨0, hw0.trans heq.symm⟩
  by_cases h : ∀ j : Fin 3, j ≠ q → y j = x j
  · rw [ite_eq_left (hcond.mpr h), ← Finset.mul_prod_erase _ _ (Finset.mem_univ q)]
    have hrest : ∏ i ∈ Finset.univ.erase q,
        (if i = q then Gate.hadamardMatrix else 1) (y i) (x i) = 1 := by
      refine Finset.prod_eq_one fun i hi => ?_
      have hne : i ≠ q := (Finset.mem_erase.mp hi).1
      rw [ite_eq_right hne, Matrix.one_apply, ite_eq_left (h i hne)]
    rw [hrest, mul_one, ite_eq_left rfl]
    simp [Gate.hadamard_apply, Gate.hadamardMatrix, hw0]
  · rw [ite_eq_right (mt hcond.mp h)]
    push Not at h
    obtain ⟨j, hne, hyx⟩ := h
    symm
    refine Finset.prod_eq_zero (Finset.mem_univ j) ?_
    rw [ite_eq_right hne, Matrix.one_apply, ite_eq_right hyx]

private theorem placedH3_hermitian (q : Fin 3) :
    ((placedH3 q).matrix : Matrix (Fin 3 → Bool) (Fin 3 → Bool) ℂ).IsHermitian := by
  ext y x
  simp only [Matrix.conjTranspose_apply, placedH3_matrix_apply, star_prod]
  refine Finset.prod_congr rfl fun i _ => ?_
  split_ifs
  · have h := congrFun (congrFun Gate.star_hadamardMatrix (y i)) (x i)
    simpa only [Matrix.star_apply] using h
  · have h := congrFun (congrFun (Matrix.isHermitian_one (n := Bool) (α := ℂ)).eq (y i)) (x i)
    simpa only [Matrix.conjTranspose_apply] using h

private theorem placedCZ3_matrix_apply (q₁ q₂ : Fin 3) (hq : q₁ ≠ q₂) (y x : Fin 3 → Bool) :
    ((placedCZ3 q₁ q₂ hq).matrix : Matrix (Fin 3 → Bool) (Fin 3 → Bool) ℂ) y x =
      if y = x then (if x q₁ && x q₂ then -1 else 1) else 0 := by
  classical
  set w : Fin 2 ↪ Fin 3 := (placedCZ3 q₁ q₂ hq).wires
  have hw0 : w 0 = q₁ := rfl
  have hw1 : w 1 = q₂ := rfl
  rw [PlacedGate.matrix_apply]
  change (if ∀ j : Fin 3, (¬∃ i : Fin 2, w i = j) → y j = x j then
      (gateCZ : Matrix (Fin 2 → Bool) (Fin 2 → Bool) ℂ) (y ∘ w) (x ∘ w) else 0) = _
  rw [gateCZ_apply]
  by_cases h : y = x
  · subst h
    simp [hw0, hw1]
  · rw [ite_eq_right h]
    by_cases hoff : ∀ j : Fin 3, (¬∃ i : Fin 2, w i = j) → y j = x j
    · rw [ite_eq_left hoff]
      by_cases hcomp : y ∘ w = x ∘ w
      · exfalso; apply h; funext j
        by_cases h1 : j = q₁
        · subst h1; simpa [hw0] using congrFun hcomp 0
        · by_cases h2 : j = q₂
          · subst h2; simpa [hw1] using congrFun hcomp 1
          · exact hoff j fun ⟨i, hi⟩ => by
              fin_cases i
              · exact h1 (hw0.symm.trans hi).symm
              · exact h2 (hw1.symm.trans hi).symm
      · exact ite_eq_right hcomp
    · exact ite_eq_right hoff

private theorem placedCZ3_hermitian (q₁ q₂ : Fin 3) (hq : q₁ ≠ q₂) :
    ((placedCZ3 q₁ q₂ hq).matrix : Matrix (Fin 3 → Bool) (Fin 3 → Bool) ℂ).IsHermitian := by
  ext y x
  simp only [Matrix.conjTranspose_apply, placedCZ3_matrix_apply]
  by_cases h : y = x
  · subst h; cases y q₁ <;> cases y q₂ <;> simp
  · simp [h, Ne.symm h]

private theorem hadamard_conj_pauli (p : Pauli1) :
    Gate.hadamardMatrix * pauli1Mat p * Gate.hadamardMatrix =
      pauli1Mat (match p with | .I => .I | .X => .Z | .Z => .X) := by
  have hsq2 : ((Real.sqrt 2 : ℂ) ^ 2) = 2 := by
    rw [← Complex.ofReal_pow, Real.sq_sqrt (by norm_num)]
    norm_num
  have hsq : ∀ b c : Bool,
      ((Gate.hadamardMatrix * pauli1Mat p * Gate.hadamardMatrix) b c) =
      (pauli1Mat (match p with | .I => .I | .X => .Z | .Z => .X) b c) := by
    intro b c
    cases p <;> cases b <;> cases c <;>
      simp [Matrix.mul_apply, Gate.hadamardMatrix, pauli1Mat, pauliX_apply, pauliZ_apply] <;>
      ring_nf <;> simp [hsq2]
  ext b c; exact hsq b c

private theorem placedH3_conj_pauli3 (q : Fin 3) (p : Fin 3 → Pauli1) :
    ((placedH3 q).matrix : Matrix (Fin 3 → Bool) (Fin 3 → Bool) ℂ) * pauli3Mat p *
      (placedH3 q).matrix =
      pauli3Mat (Function.update p q (match p q with | .I => .I | .X => .Z | .Z => .X)) := by
  have hmul (A B : Fin 3 → Matrix Bool Bool ℂ) :
      (Matrix.of fun y x : Fin 3 → Bool => ∏ i : Fin 3, A i (y i) (x i)) *
        (Matrix.of fun y x : Fin 3 → Bool => ∏ i : Fin 3, B i (y i) (x i)) =
      Matrix.of fun y x : Fin 3 → Bool => ∏ i : Fin 3, (A i * B i) (y i) (x i) := by
    ext y x
    simp only [Matrix.mul_apply, Matrix.of_apply]
    have hf (z : Fin 3 → Bool) :
        (∏ i : Fin 3, A i (y i) (z i)) * (∏ i : Fin 3, B i (z i) (x i)) =
        ∏ i : Fin 3, A i (y i) (z i) * B i (z i) (x i) := (Finset.prod_mul_distrib).symm
    simp_rw [hf]
    rw [← Fintype.prod_sum (fun (i : Fin 3) (b : Bool) => A i (y i) b * B i b (x i))]
  have hH : ((placedH3 q).matrix : Matrix (Fin 3 → Bool) (Fin 3 → Bool) ℂ) =
      Matrix.of fun y x : Fin 3 → Bool =>
        ∏ i : Fin 3, (if i = q then Gate.hadamardMatrix else 1) (y i) (x i) := by
    ext y x; exact placedH3_matrix_apply q y x
  rw [hH, pauli3Mat, hmul, hmul]
  ext y x
  simp only [Matrix.of_apply, pauli3Mat_apply]
  refine Finset.prod_congr rfl fun i _ => ?_
  by_cases hi : i = q
  · subst hi; simp [hadamard_conj_pauli]
  · simp [hi]

private theorem cz_conj_triple_X (q : Fin 3) :
    ((placedCZ3 0 2 (by decide)).matrix : Matrix (Fin 3 → Bool) (Fin 3 → Bool) ℂ) *
      ((placedCZ3 1 2 (by decide)).matrix : Matrix (Fin 3 → Bool) (Fin 3 → Bool) ℂ) *
      ((placedCZ3 0 1 (by decide)).matrix : Matrix (Fin 3 → Bool) (Fin 3 → Bool) ℂ) *
      pauliX3 q *
      ((placedCZ3 0 1 (by decide)).matrix : Matrix (Fin 3 → Bool) (Fin 3 → Bool) ℂ) *
      ((placedCZ3 1 2 (by decide)).matrix : Matrix (Fin 3 → Bool) (Fin 3 → Bool) ℂ) *
      ((placedCZ3 0 2 (by decide)).matrix : Matrix (Fin 3 → Bool) (Fin 3 → Bool) ℂ) =
      pauli3Mat (fun i => if i = q then .X else .Z) := by
  have hcz (q₁ q₂ : Fin 3) (hq : q₁ ≠ q₂) :
      ((placedCZ3 q₁ q₂ hq).matrix : Matrix (Fin 3 → Bool) (Fin 3 → Bool) ℂ) =
      Matrix.diagonal (fun x : Fin 3 → Bool => if x q₁ && x q₂ then (-1 : ℂ) else 1) := by
    ext y x
    rw [placedCZ3_matrix_apply, Matrix.diagonal_apply]
    by_cases h : y = x <;> simp [h]
  rw [hcz 0 2, hcz 1 2, hcz 0 1]
  simp only [Matrix.mul_assoc, Matrix.diagonal_mul_diagonal]
  ext y x
  simp only [Matrix.mul_diagonal, Matrix.diagonal_mul, pauliX3, pauli3Mat_apply,
    Fin.prod_univ_three]
  fin_cases q <;>
    cases y 0 <;> cases y 1 <;> cases y 2 <;>
    cases x 0 <;> cases x 1 <;> cases x 2 <;>
    simp [Function.update, pauli1Mat, pauliX_apply, pauliZ_apply]

/-- **Key diagonalization theorem (`Figure 3(b)`, `Figure 5`, Appendix D)**:
for every hyperedge `s : Fin 5` and index `j : Fin 3`, conjugating `Z_j` by `U(s)` yields the
`j`-th observable on hyperedge `s`: `U(s)† Z_j U(s) = O_{s, o_s⁻¹(j)}`. -/
theorem unitaryU_conj_pauliZ3 (s : Fin 5) (j : Fin 3) :
    ((unitaryU (encodeEdge s) : Matrix (Fin 3 → Bool) (Fin 3 → Bool) ℂ)ᴴ) *
      pauliZ3 j * (unitaryU (encodeEdge s) : Matrix (Fin 3 → Bool) (Fin 3 → Bool) ℂ) =
      pentagramObservable s (otherEdge s j.castSucc) := by
  have hstar : ∀ (q : Fin 3),
      ((placedH3 q).matrix : Matrix (Fin 3 → Bool) (Fin 3 → Bool) ℂ)ᴴ = (placedH3 q).matrix :=
    fun q => (placedH3_hermitian q).eq
  have hczstar : ∀ (q₁ q₂ : Fin 3) (hq : q₁ ≠ q₂),
      ((placedCZ3 q₁ q₂ hq).matrix : Matrix (Fin 3 → Bool) (Fin 3 → Bool) ℂ)ᴴ =
        (placedCZ3 q₁ q₂ hq).matrix :=
    fun q₁ q₂ hq => (placedCZ3_hermitian q₁ q₂ hq).eq
  fin_cases s <;> dsimp only
  · -- s = 0: U = H_2 * H_1
    have hU : circuitU (encodeEdge ⟨0, by decide⟩) = [placedH3 1, placedH3 2] := rfl
    rw [unitaryU, hU, pentagramObservable]
    simp only [Cslib.Quantum.Circuit.matrix_cons, Cslib.Quantum.Circuit.matrix_nil, one_mul,
      Submonoid.coe_mul, Matrix.conjTranspose_mul, hstar]
    have hstep :
        (placedH3 1).matrix.1 * (placedH3 2).matrix.1 *
          pauliZ3 j * ((placedH3 2).matrix.1 * (placedH3 1).matrix.1) =
        (placedH3 1).matrix.1 *
          ((placedH3 2).matrix.1 * pauliZ3 j * (placedH3 2).matrix.1) *
          (placedH3 1).matrix.1 := by simp only [Matrix.mul_assoc]
    rw [hstep, pauliZ3, placedH3_conj_pauli3, placedH3_conj_pauli3]
    congr 1; fin_cases j <;> decide
  · -- s = 1: U = I
    have hU : circuitU (encodeEdge ⟨1, by decide⟩) = [] := rfl
    rw [unitaryU, hU, pentagramObservable]
    simp only [Cslib.Quantum.Circuit.matrix_nil, OneMemClass.coe_one, Matrix.conjTranspose_one,
      Matrix.one_mul, Matrix.mul_one, pauliZ3]
    congr 1; fin_cases j <;> decide
  · -- s = 2: U = H_1 * H_0
    have hU : circuitU (encodeEdge ⟨2, by decide⟩) = [placedH3 0, placedH3 1] := rfl
    rw [unitaryU, hU, pentagramObservable]
    simp only [Cslib.Quantum.Circuit.matrix_cons, Cslib.Quantum.Circuit.matrix_nil, one_mul,
      Submonoid.coe_mul, Matrix.conjTranspose_mul, hstar]
    have hstep :
        (placedH3 0).matrix.1 * (placedH3 1).matrix.1 *
          pauliZ3 j * ((placedH3 1).matrix.1 * (placedH3 0).matrix.1) =
        (placedH3 0).matrix.1 *
          ((placedH3 1).matrix.1 * pauliZ3 j * (placedH3 1).matrix.1) *
          (placedH3 0).matrix.1 := by simp only [Matrix.mul_assoc]
    rw [hstep, pauliZ3, placedH3_conj_pauli3, placedH3_conj_pauli3]
    congr 1; fin_cases j <;> decide
  · -- s = 3: U = H_2 * H_0
    have hU : circuitU (encodeEdge ⟨3, by decide⟩) = [placedH3 0, placedH3 2] := rfl
    rw [unitaryU, hU, pentagramObservable]
    simp only [Cslib.Quantum.Circuit.matrix_cons, Cslib.Quantum.Circuit.matrix_nil, one_mul,
      Submonoid.coe_mul, Matrix.conjTranspose_mul, hstar]
    have hstep :
        (placedH3 0).matrix.1 * (placedH3 2).matrix.1 *
          pauliZ3 j * ((placedH3 2).matrix.1 * (placedH3 0).matrix.1) =
        (placedH3 0).matrix.1 *
          ((placedH3 2).matrix.1 * pauliZ3 j * (placedH3 2).matrix.1) *
          (placedH3 0).matrix.1 := by simp only [Matrix.mul_assoc]
    rw [hstep, pauliZ3, placedH3_conj_pauli3, placedH3_conj_pauli3]
    congr 1; fin_cases j <;> decide
  · -- s = 4: U = H_2 H_1 H_0 CZ_{02} CZ_{12} CZ_{01} H_2 H_1 H_0
    have hU : circuitU (encodeEdge ⟨4, by decide⟩) =
        [placedH3 0, placedH3 1, placedH3 2,
         placedCZ3 0 1 (by decide), placedCZ3 1 2 (by decide), placedCZ3 0 2 (by decide),
         placedH3 0, placedH3 1, placedH3 2] := rfl
    rw [unitaryU, hU, pentagramObservable]
    simp only [Cslib.Quantum.Circuit.matrix_cons, Cslib.Quantum.Circuit.matrix_nil, one_mul,
      Submonoid.coe_mul, Matrix.conjTranspose_mul, hstar, hczstar]
    set H0 : Matrix (Fin 3 → Bool) (Fin 3 → Bool) ℂ := (placedH3 0).matrix.1
    set H1 : Matrix (Fin 3 → Bool) (Fin 3 → Bool) ℂ := (placedH3 1).matrix.1
    set H2 : Matrix (Fin 3 → Bool) (Fin 3 → Bool) ℂ := (placedH3 2).matrix.1
    set C01 : Matrix (Fin 3 → Bool) (Fin 3 → Bool) ℂ := (placedCZ3 0 1 (by decide)).matrix.1
    set C12 : Matrix (Fin 3 → Bool) (Fin 3 → Bool) ℂ := (placedCZ3 1 2 (by decide)).matrix.1
    set C02 : Matrix (Fin 3 → Bool) (Fin 3 → Bool) ℂ := (placedCZ3 0 2 (by decide)).matrix.1
    have hinner : H0 * (H1 * (H2 * pauliZ3 j * H2) * H1) * H0 = pauliX3 j := by
      rw [pauliZ3, placedH3_conj_pauli3, placedH3_conj_pauli3, placedH3_conj_pauli3]
      unfold pauliX3
      congr 1; fin_cases j <;> decide
    have hmid : C02 * C12 * C01 * pauliX3 j * C01 * C12 * C02 =
        pauli3Mat (fun i => if i = j then .X else .Z) := cz_conj_triple_X j
    have houter :
        H0 * (H1 * (H2 * pauli3Mat (fun i => if i = j then .X else .Z) * H2) * H1) * H0 =
          pauli3Mat (fun i => if i = j then .Z else .X) := by
      rw [placedH3_conj_pauli3, placedH3_conj_pauli3, placedH3_conj_pauli3]
      congr 1; fin_cases j <;> decide
    have hcz_comm (a b c d : Fin 3) (hab : a ≠ b) (hcd : c ≠ d) :
        ((placedCZ3 a b hab).matrix : Matrix (Fin 3 → Bool) (Fin 3 → Bool) ℂ) *
          (placedCZ3 c d hcd).matrix =
        ((placedCZ3 c d hcd).matrix : Matrix (Fin 3 → Bool) (Fin 3 → Bool) ℂ) *
          (placedCZ3 a b hab).matrix := by
      ext y x
      simp only [Matrix.mul_apply, placedCZ3_matrix_apply, ite_mul, zero_mul, mul_ite, mul_zero,
        Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
      by_cases h : y = x
      · subst h; simp only [↓reduceIte]; cases y a && y b <;> cases y c && y d <;> simp
      · simp [h]
    have hcz_rev : C01 * (C12 * C02) = C02 * (C12 * C01) := by
      calc C01 * (C12 * C02) = C01 * (C02 * C12) := by rw [hcz_comm 1 2 0 2]
        _ = (C01 * C02) * C12 := (Matrix.mul_assoc _ _ _).symm
        _ = (C02 * C01) * C12 := by rw [hcz_comm 0 1 0 2]
        _ = C02 * (C01 * C12) := Matrix.mul_assoc _ _ _
        _ = C02 * (C12 * C01) := by rw [hcz_comm 0 1 1 2]
    have hreassoc :
        H0 * (H1 * (H2 * (C01 * (C12 * (C02 * (H0 * (H1 * H2))))))) * pauliZ3 j *
          (H2 * H1 * H0 * C02 * C12 * C01 * H2 * H1 * H0) =
        H0 * (H1 * (H2 * (C02 * C12 * C01 *
          (H0 * (H1 * (H2 * pauliZ3 j * H2) * H1) * H0) *
          C01 * C12 * C02) * H2) * H1) * H0 := by
      have hL : (C01 * (C12 * C02)) * (H0 * (H1 * (H2 * (pauliZ3 j *
          (H2 * (H1 * (H0 * ((C02 * (C12 * C01)) * (H2 * (H1 * H0)))))))))) =
          (C02 * (C12 * C01)) * (H0 * (H1 * (H2 * (pauliZ3 j *
          (H2 * (H1 * (H0 * ((C01 * (C12 * C02)) * (H2 * (H1 * H0)))))))))) := by
        rw [hcz_rev]
      calc _ = H0 * (H1 * (H2 * ((C01 * (C12 * C02)) * (H0 * (H1 * (H2 * (pauliZ3 j *
                (H2 * (H1 * (H0 * ((C02 * (C12 * C01)) * (H2 * (H1 * H0))))))))))))) := by
              simp only [Matrix.mul_assoc]
        _ = H0 * (H1 * (H2 * ((C02 * (C12 * C01)) * (H0 * (H1 * (H2 * (pauliZ3 j *
                (H2 * (H1 * (H0 * ((C01 * (C12 * C02)) * (H2 * (H1 * H0))))))))))))) := by
              rw [hL]
        _ = _ := by simp only [Matrix.mul_assoc]
    rw [hreassoc, hinner, hmid, houter]
    congr 1; fin_cases j <;> decide

/-- For the 4th observable `j = 3` on hyperedge `s`,
`U(s)† (e(s) Z₀ Z₁ Z₂) U(s) = O_{s, o_s⁻¹(3)}`. -/
theorem unitaryU_conj_pauliZ_prod (s : Fin 5) :
    ((unitaryU (encodeEdge s) : Matrix (Fin 3 → Bool) (Fin 3 → Bool) ℂ)ᴴ) *
      ((signVal (edgeSign s) : ℂ) • (pauliZ3 0 * pauliZ3 1 * pauliZ3 2)) *
      (unitaryU (encodeEdge s) : Matrix (Fin 3 → Bool) (Fin 3 → Bool) ℂ) =
      pentagramObservable s (otherEdge s 3) := by
  set U : Matrix (Fin 3 → Bool) (Fin 3 → Bool) ℂ := (unitaryU (encodeEdge s)).1
  have hU_mul : U * Uᴴ = 1 := by
    have h := (unitaryU (encodeEdge s)).2
    rw [Matrix.mem_unitaryGroup_iff, star_eq_conjTranspose] at h
    exact h
  have h0 := unitaryU_conj_pauliZ3 s 0
  have h1 := unitaryU_conj_pauliZ3 s 1
  have h2 := unitaryU_conj_pauliZ3 s 2
  have hprod :
      Uᴴ * (pauliZ3 0 * pauliZ3 1 * pauliZ3 2) * U =
        pentagramObservable s (otherEdge s 0) * pentagramObservable s (otherEdge s 1) *
          pentagramObservable s (otherEdge s 2) := by
    calc Uᴴ * (pauliZ3 0 * pauliZ3 1 * pauliZ3 2) * U
        = (Uᴴ * pauliZ3 0 * U) * (Uᴴ * pauliZ3 1 * U) * (Uᴴ * pauliZ3 2 * U) := by
          simp only [Matrix.mul_assoc]
          rw [← Matrix.mul_assoc U Uᴴ, hU_mul, Matrix.one_mul,
            ← Matrix.mul_assoc U Uᴴ, hU_mul, Matrix.one_mul]
      _ = pentagramObservable s (otherEdge s 0) * pentagramObservable s (otherEdge s 1) *
            pentagramObservable s (otherEdge s 2) := by rw [h0, h1, h2]; rfl
  have hsign : (signVal (edgeSign s) : ℂ) * (signVal (edgeSign s) : ℂ) = 1 := by
    rw [← Complex.ofReal_mul, signVal_mul_self, Complex.ofReal_one]
  have hp := pentagramObservable_hyperedge_prod s
  calc Uᴴ * ((signVal (edgeSign s) : ℂ) • (pauliZ3 0 * pauliZ3 1 * pauliZ3 2)) * U
      = (signVal (edgeSign s) : ℂ) • (Uᴴ * (pauliZ3 0 * pauliZ3 1 * pauliZ3 2) * U) := by
        simp only [Matrix.mul_smul, Matrix.smul_mul]
    _ = (signVal (edgeSign s) : ℂ) •
          (pentagramObservable s (otherEdge s 0) * pentagramObservable s (otherEdge s 1) *
            pentagramObservable s (otherEdge s 2)) := by rw [hprod]
    _ = (signVal (edgeSign s) : ℂ) •
          ((pentagramObservable s (otherEdge s 0) * pentagramObservable s (otherEdge s 1) *
            pentagramObservable s (otherEdge s 2) * pentagramObservable s (otherEdge s 3)) *
            pentagramObservable s (otherEdge s 3)) := by
        rw [Matrix.mul_assoc _ (pentagramObservable s (otherEdge s 3)),
          pentagramObservable_mul_self, Matrix.mul_one]
    _ = pentagramObservable s (otherEdge s 3) := by
        rw [hp, Matrix.smul_mul, Matrix.one_mul, smul_smul, hsign, one_smul]

/-- For every basis string `z : Fin 3 → Bool`, `U(s) O_{s, t}` acts on the left of `⟨z|` by the
scalar `signVal (complete4 s z (orderFun s t))`. -/
theorem unitaryU_mul_observable_apply (s : Fin 5) (j : Fin 4) (z x : Fin 3 → Bool) :
    ((unitaryU (encodeEdge s) : Matrix (Fin 3 → Bool) (Fin 3 → Bool) ℂ) *
      pentagramObservable s (otherEdge s j)) z x =
      (signVal (complete4 s z j) : ℂ) *
        (unitaryU (encodeEdge s) : Matrix (Fin 3 → Bool) (Fin 3 → Bool) ℂ) z x := by
  set U : Matrix (Fin 3 → Bool) (Fin 3 → Bool) ℂ := (unitaryU (encodeEdge s)).1
  have hU_mul : U * Uᴴ = 1 := by
    have h := (unitaryU (encodeEdge s)).2
    rw [Matrix.mem_unitaryGroup_iff, star_eq_conjTranspose] at h
    exact h
  have hZ (q : Fin 3) (M : Matrix (Fin 3 → Bool) (Fin 3 → Bool) ℂ) :
      (pauliZ3 q * M) z x = (signVal (z q) : ℂ) * M z x := by
    simp only [Matrix.mul_apply, pauliZ3_apply, ite_mul, zero_mul, Finset.sum_ite_eq,
      Finset.mem_univ, ↓reduceIte]
  fin_cases j <;> dsimp only
  · have h : Uᴴ * pauliZ3 0 * U = pentagramObservable s (otherEdge s (0 : Fin 3).castSucc) :=
      unitaryU_conj_pauliZ3 s 0
    have hUO : U * pentagramObservable s (otherEdge s (0 : Fin 3).castSucc) = pauliZ3 0 * U := by
      rw [← h, ← Matrix.mul_assoc U (Uᴴ * pauliZ3 0), ← Matrix.mul_assoc U Uᴴ, hU_mul,
        Matrix.one_mul]
    change (U * pentagramObservable s (otherEdge s (0 : Fin 3).castSucc)) z x = _
    rw [hUO, hZ 0]; rfl
  · have h : Uᴴ * pauliZ3 1 * U = pentagramObservable s (otherEdge s (1 : Fin 3).castSucc) :=
      unitaryU_conj_pauliZ3 s 1
    have hUO : U * pentagramObservable s (otherEdge s (1 : Fin 3).castSucc) = pauliZ3 1 * U := by
      rw [← h, ← Matrix.mul_assoc U (Uᴴ * pauliZ3 1), ← Matrix.mul_assoc U Uᴴ, hU_mul,
        Matrix.one_mul]
    change (U * pentagramObservable s (otherEdge s (1 : Fin 3).castSucc)) z x = _
    rw [hUO, hZ 1]; rfl
  · have h : Uᴴ * pauliZ3 2 * U = pentagramObservable s (otherEdge s (2 : Fin 3).castSucc) :=
      unitaryU_conj_pauliZ3 s 2
    have hUO : U * pentagramObservable s (otherEdge s (2 : Fin 3).castSucc) = pauliZ3 2 * U := by
      rw [← h, ← Matrix.mul_assoc U (Uᴴ * pauliZ3 2), ← Matrix.mul_assoc U Uᴴ, hU_mul,
        Matrix.one_mul]
    change (U * pentagramObservable s (otherEdge s (2 : Fin 3).castSucc)) z x = _
    rw [hUO, hZ 2]; rfl
  · have h : Uᴴ * ((signVal (edgeSign s) : ℂ) • (pauliZ3 0 * pauliZ3 1 * pauliZ3 2)) * U =
        pentagramObservable s (otherEdge s 3) := unitaryU_conj_pauliZ_prod s
    have hUO : U * pentagramObservable s (otherEdge s 3) =
        ((signVal (edgeSign s) : ℂ) • (pauliZ3 0 * pauliZ3 1 * pauliZ3 2)) * U := by
      rw [← h, ← Matrix.mul_assoc U (Uᴴ * _), ← Matrix.mul_assoc U Uᴴ, hU_mul, Matrix.one_mul]
    change (U * pentagramObservable s (otherEdge s 3)) z x = (signVal (complete4 s z 3) : ℂ) * U z x
    rw [hUO, Matrix.smul_mul, Matrix.smul_apply, smul_eq_mul,
      Matrix.mul_assoc, Matrix.mul_assoc, hZ 0, hZ 1, hZ 2]
    have hc3 : (signVal (complete4 s z 3) : ℂ) =
        (signVal (z 0) : ℂ) * (signVal (z 1) : ℂ) * (signVal (z 2) : ℂ) *
          (signVal (edgeSign s) : ℂ) := by
      rw [complete4_three]; simp only [signVal_xor, Complex.ofReal_mul]
    rw [hc3]
    ring

/-! ### Generalized Bell states `|Φ_{α,β}⟩` and Appendices C–D identities -/

/-- `Z^{(1-α)/2}` for `a = (1 - α)/2 ∈ Bool`. -/
noncomputable def pauliZPow (a : Bool) : Matrix Bool Bool ℂ :=
  if a then pauliZ else 1

/-- `X^{(1-β)/2}` for `b = (1 - β)/2 ∈ Bool`. -/
noncomputable def pauliXPow (b : Bool) : Matrix Bool Bool ℂ :=
  if b then pauliX else 1

/-- The generalized Bell state `|Φ_{α,β}⟩ = (Z^{(1-α)/2} X^{(1-β)/2} ⊗ I) |Φ⟩` (`main.tex:352`),
indexed by `a = (1-α)/2 : Bool` and `b = (1-β)/2 : Bool`. -/
noncomputable def bellParam (a b : Bool) : EuclideanSpace ℂ (Bool × Bool) :=
  WithLp.toLp 2 (((pauliZPow a * pauliXPow b) ⊗ₖ (1 : Matrix Bool Bool ℂ)) *ᵥ bell.ofLp)

theorem bellParam_apply (a b u v : Bool) :
    (bellParam a b).ofLp (u, v) =
      if u = (v ^^ b) then (if a && u then -1 else 1) * ((Real.sqrt 2)⁻¹ : ℝ) else 0 := by
  simp only [bellParam, Matrix.mulVec, dotProduct, Fintype.sum_prod_type, Fintype.sum_bool,
    kroneckerMap_apply, bell_apply, pauliZPow, pauliXPow]
  cases a <;> cases b <;> cases u <;> cases v <;>
    simp [Matrix.mul_apply, pauliX_apply, pauliZ_apply]

theorem bellParam_false_false : bellParam false false = bell := by
  ext ⟨u, v⟩
  rw [bellParam_apply, bell_apply]
  cases u <;> cases v <;> simp

theorem norm_bellParam (a b : Bool) : ‖bellParam a b‖ = 1 := by
  rw [← sq_eq_sq₀ (norm_nonneg _) zero_le_one, one_pow, EuclideanSpace.norm_sq_eq,
    Fintype.sum_prod_type, Fintype.sum_bool]
  simp only [Fintype.sum_bool, bellParam_apply]
  cases a <;> cases b <;> simp <;> norm_num

/-- **Appendix D (`main.tex:675-676`)**:
`|Φ_{α,β}⟩ = CNOT (H ⊗ I) |(1-α)/2, (1-β)/2⟩`. -/
theorem bellParam_eq_cnot_hadamard (a b : Bool) :
    (bellParam a b).ofLp =
      Gate.cnotMatrix *ᵥ ((Gate.hadamardMatrix ⊗ₖ (1 : Matrix Bool Bool ℂ)) *ᵥ
        (ket (a, b)).ofLp) := by
  funext ⟨u, v⟩
  rw [bellParam_apply, Gate.cnotMatrix_mulVec]
  simp only [Matrix.mulVec, dotProduct, Fintype.sum_prod_type, Fintype.sum_bool,
    kroneckerMap_apply, ket_apply, Gate.hadamardMatrix]
  cases a <;> cases b <;> cases u <;> cases v <;> simp [Matrix.one_apply]

/-- **Appendix C (`main.tex:649-650`)**: computational-basis expansion of `|Φ_{α,β}⟩`. -/
theorem bellParam_eq_comp_basis (a b : Bool) :
    bellParam a b =
      (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) •
        (((if a && b then (-1 : ℂ) else 1) • ket (b, false)) +
         ((if a && !b then (-1 : ℂ) else 1) • ket (!b, true))) := by
  ext ⟨u, v⟩
  simp only [bellParam_apply, WithLp.ofLp_smul, WithLp.ofLp_add, Pi.smul_apply, Pi.add_apply,
    smul_eq_mul, ket_apply]
  cases a <;> cases b <;> cases u <;> cases v <;> simp

/-- **Appendix C, Eq. (2) (`main.tex:659-660`)**: `X`-eigenbasis expansion of `|Φ_{α,β}⟩`,
where `|k_x⟩ = (|0⟩ + (-1)^k |1⟩)/√2` is the `(-1)^k`-eigenstate of `X`. -/
theorem bellParam_eq_x_basis (a b : Bool) :
    let ketX (k : Bool) : Bool → ℂ := fun u =>
      ((Real.sqrt 2)⁻¹ : ℝ) * (if k && u then -1 else 1)
    ∀ u v : Bool, (bellParam a b).ofLp (u, v) =
      ((Real.sqrt 2)⁻¹ : ℝ) *
        (ketX a u * ketX false v + (signVal b : ℂ) * (ketX (!a) u * ketX true v)) := by
  intro ketX u v
  have hsq2 : ((Real.sqrt 2 : ℂ) ^ 2) = 2 := by
    rw [← Complex.ofReal_pow, Real.sq_sqrt (by norm_num)]
    norm_num
  have h3 : (((Real.sqrt 2 : ℂ) ^ 3)⁻¹) * 2 = (Real.sqrt 2 : ℂ)⁻¹ := by
    rw [pow_succ', hsq2, mul_inv]
    ring
  rw [bellParam_apply]
  cases a <;> cases b <;> cases u <;> cases v <;>
    simp only [ketX, signVal, Bool.and_false, Bool.and_true,
      Bool.not_false, Bool.not_true, Bool.xor_false, Bool.xor_true, ↓reduceIte,
      Bool.false_eq_true, Bool.true_eq_false, Complex.ofReal_one, Complex.ofReal_neg] <;>
    ring_nf <;> simp [h3]

/-- `(Z ⊗ Z) |Φ_{α,β}⟩ = β |Φ_{α,β}⟩` (Appendix C). -/
theorem pauliZ_kron_pauliZ_bellParam (a b : Bool) :
    (pauliZ ⊗ₖ pauliZ) *ᵥ (bellParam a b).ofLp = (signVal b : ℂ) • (bellParam a b).ofLp := by
  funext ⟨u, v⟩
  simp only [Matrix.mulVec, dotProduct, Fintype.sum_prod_type, Fintype.sum_bool,
    kroneckerMap_apply, pauliZ_apply, bellParam_apply, Pi.smul_apply, smul_eq_mul, signVal]
  cases a <;> cases b <;> cases u <;> cases v <;> simp

/-- `(X ⊗ X) |Φ_{α,β}⟩ = α |Φ_{α,β}⟩` (Appendix C). -/
theorem pauliX_kron_pauliX_bellParam (a b : Bool) :
    (pauliX ⊗ₖ pauliX) *ᵥ (bellParam a b).ofLp = (signVal a : ℂ) • (bellParam a b).ofLp := by
  funext ⟨u, v⟩
  simp only [Matrix.mulVec, dotProduct, Fintype.sum_prod_type, Fintype.sum_bool,
    kroneckerMap_apply, pauliX_apply, bellParam_apply, Pi.smul_apply, smul_eq_mul, signVal]
  cases a <;> cases b <;> cases u <;> cases v <;> simp

/-- Three copies `⊗_{s=1}^3 |Φ_{α_s, β_s}⟩` on Alice's 3 qubits and Bob's 3 qubits. -/
noncomputable def bellParam3 (α β : Fin 3 → Bool) :
    EuclideanSpace ℂ ((Fin 3 → Bool) × (Fin 3 → Bool)) :=
  WithLp.toLp 2 fun p => ∏ i : Fin 3, (bellParam (α i) (β i)).ofLp (p.1 i, p.2 i)

theorem bellParam3_apply (α β : Fin 3 → Bool) (x y : Fin 3 → Bool) :
    (bellParam3 α β).ofLp (x, y) =
      ∏ i : Fin 3, (bellParam (α i) (β i)).ofLp (x i, y i) := by rfl

private def pairFin3Equiv : ((Fin 3 → Bool) × (Fin 3 → Bool)) ≃ (Fin 3 → Bool × Bool) where
  toFun p i := (p.1 i, p.2 i)
  invFun f := (fun i => (f i).1, fun i => (f i).2)
  left_inv _ := rfl
  right_inv _ := rfl

theorem norm_bellParam3 (α β : Fin 3 → Bool) : ‖bellParam3 α β‖ = 1 := by
  rw [← sq_eq_sq₀ (norm_nonneg _) zero_le_one, one_pow, EuclideanSpace.norm_sq_eq,
    Fintype.sum_prod_type]
  have hterm (x y : Fin 3 → Bool) :
      ‖(bellParam3 α β).ofLp (x, y)‖ ^ 2 =
        ∏ i : Fin 3, ‖(bellParam (α i) (β i)).ofLp (x i, y i)‖ ^ 2 := by
    rw [bellParam3_apply, norm_prod, Finset.prod_pow]
  simp_rw [hterm]
  have hpair :
      ∑ x : Fin 3 → Bool, ∑ y : Fin 3 → Bool,
        ∏ i : Fin 3, ‖(bellParam (α i) (β i)).ofLp (x i, y i)‖ ^ 2 =
      ∏ i : Fin 3, ∑ p : Bool × Bool, ‖(bellParam (α i) (β i)).ofLp p‖ ^ 2 := by
    rw [← Fintype.sum_prod_type (f := fun p : (Fin 3 → Bool) × (Fin 3 → Bool) =>
      ∏ i : Fin 3, ‖(bellParam (α i) (β i)).ofLp (p.1 i, p.2 i)‖ ^ 2)]
    refine (Fintype.sum_equiv pairFin3Equiv _
      (fun f => ∏ i : Fin 3, ‖(bellParam (α i) (β i)).ofLp (f i)‖ ^ 2) (fun _ => rfl)).trans ?_
    exact (Fintype.prod_sum fun i p => ‖(bellParam (α i) (β i)).ofLp p‖ ^ 2).symm
  rw [hpair]
  refine Finset.prod_eq_one fun i _ => ?_
  have hn := norm_bellParam (α i) (β i)
  rw [← sq_eq_sq₀ (norm_nonneg _) zero_le_one, one_pow, EuclideanSpace.norm_sq_eq] at hn
  exact hn

/-- Sign eigenvalue of `P ⊗ P` on `|Φ_{α,β}⟩` for a single-qubit Pauli `P ∈ {I, X, Z}`. -/
private def pauli1BellSign (p : Pauli1) (a b : Bool) : Bool :=
  match p with
  | .I => false
  | .X => a
  | .Z => b

private theorem pauli1_kron_bellParam (p : Pauli1) (a b : Bool) :
    (pauli1Mat p ⊗ₖ pauli1Mat p) *ᵥ (bellParam a b).ofLp =
      (signVal (pauli1BellSign p a b) : ℂ) • (bellParam a b).ofLp := by
  cases p
  · simp [pauli1Mat, pauli1BellSign]
  · exact pauliX_kron_pauliX_bellParam a b
  · exact pauliZ_kron_pauliZ_bellParam a b

/-- Eigenvalue equation `(O_{s,t} ⊗ O_{s,t}) |Φ_{α,β}⟩^{⊗ 3} = ℒ_{s,t}(α, β) |Φ_{α,β}⟩^{⊗ 3}`
(Appendix C). -/
theorem pentagramObservable_kron_bellParam3 (s t : Fin 5) (α β : Fin 3 → Bool) :
    (pentagramObservable s t ⊗ₖ pentagramObservable s t) *ᵥ (bellParam3 α β).ofLp =
      (signVal (paramSign s t α β) : ℂ) • (bellParam3 α β).ofLp := by
  have hgen (p : Fin 3 → Pauli1) :
      (pauli3Mat p ⊗ₖ pauli3Mat p) *ᵥ (bellParam3 α β).ofLp =
        (∏ i : Fin 3, (signVal (pauli1BellSign (p i) (α i) (β i)) : ℂ)) •
          (bellParam3 α β).ofLp := by
    funext ⟨x, y⟩
    simp only [Matrix.mulVec, dotProduct, kroneckerMap_apply, pauli3Mat_apply, bellParam3_apply,
      Pi.smul_apply, smul_eq_mul]
    have hrewrite (q : (Fin 3 → Bool) × (Fin 3 → Bool)) :
        (∏ i : Fin 3, pauli1Mat (p i) (x i) (q.1 i)) *
          (∏ i : Fin 3, pauli1Mat (p i) (y i) (q.2 i)) *
          (∏ i : Fin 3, (bellParam (α i) (β i)).ofLp (q.1 i, q.2 i)) =
        ∏ i : Fin 3, (pauli1Mat (p i) ⊗ₖ pauli1Mat (p i)) (x i, y i) (pairFin3Equiv q i) *
          (bellParam (α i) (β i)).ofLp (pairFin3Equiv q i) := by
      rw [← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun i _ => ?_
      simp [pairFin3Equiv, kroneckerMap_apply]
    refine (Finset.sum_congr rfl fun q _ => hrewrite q).trans ?_
    rw [Fintype.sum_equiv pairFin3Equiv _
      (fun f => ∏ i : Fin 3, (pauli1Mat (p i) ⊗ₖ pauli1Mat (p i)) (x i, y i) (f i) *
        (bellParam (α i) (β i)).ofLp (f i)) (fun _ => rfl)]
    rw [← Fintype.prod_sum (fun i b =>
      (pauli1Mat (p i) ⊗ₖ pauli1Mat (p i)) (x i, y i) b * (bellParam (α i) (β i)).ofLp b),
      ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun i _ => ?_
    have hi := congrFun (pauli1_kron_bellParam (p i) (α i) (β i)) (x i, y i)
    simpa only [Matrix.mulVec, dotProduct, Pi.smul_apply, smul_eq_mul] using hi
  rw [pentagramObservable, hgen]
  congr 1
  have hdisj : ∀ i : Fin 3, ¬ (paramAlphaMask s t i = true ∧ paramBetaMask s t i = true) := by
    intro i; revert s t i; decide
  have hbit (i : Fin 3) :
      pauli1BellSign (pentagramPauli s t i) (α i) (β i) =
        ((paramAlphaMask s t i && α i) ^^ (paramBetaMask s t i && β i)) := by
    have hd := hdisj i
    unfold pentagramPauli
    cases ha : paramAlphaMask s t i <;> cases hb : paramBetaMask s t i
    · rfl
    · simp [pauli1BellSign]
    · simp [pauli1BellSign]
    · exact absurd ⟨ha, hb⟩ hd
  rw [Fin.prod_univ_three, hbit 0, hbit 1, hbit 2]
  simp only [paramSign_eq_fold, signVal_xor, Complex.ofReal_mul]

end Papers.arxiv_2209_15188
