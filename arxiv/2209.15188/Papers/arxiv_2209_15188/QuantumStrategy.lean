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
public import CslibFrontier.Computability.PCP.TwoProverGame.Quantum
public import CslibFrontier.Foundations.Quantum.Algebra.Involution
public import Papers.arxiv_2209_15188.Observables
import CslibFrontier.Probability.PMF.Event
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Quantum Strategies and Game Circuit for the Generalized Magic Pentagram Game

Formalization of Propositions 2, 3, and 4 and Appendix D of
Haesol Han, Jeonghyeon Shin, Minjin Choi, Byung Chan Kim, and Soojoon Lee,
"Quantum advantage through the magic pentagram problem" (`arXiv:2209.15188`).

## Scope and main results

- Post-circuit state `gmpgFinalState` and support characterization
  `fullGeneralizedAccepts_of_gmpgFinalState_ne_zero` (covering both `x ≠ y` and `x = y`).
- Projective observable measurement POVM `hyperedgePOVM` and its exact equivalence with the
  `U(s)`-rotated computational-basis measurement (`hyperedgeObservableEffect_eq_unitaryU`).
- **Proposition 3** (`prop_quantum_strategy`, `prop_quantum_strategy_full`) and
  **Proposition 2** (`prop_MPGquantum`, `prop_MPGquantum_full`): winning probability `1`.
- 6-qubit circuit `gmpgCircuit` (`Figure 3(a)`) and **Proposition 4** (`prop_gMPG`):
  exact distributional equivalence between `gmpgCircuit` and `generalizedQuantumStrategy`.
-/

public section

namespace Papers.arxiv_2209_15188

open Matrix Cslib.Quantum Cslib.PCP Cslib.BitString
open scoped Kronecker ComplexOrder

private theorem xor4_iff_last (z : Fin 4 → Bool) (e : Bool) :
    xor4 z = e ↔ (((z 0 ^^ z 1) ^^ z 2) ^^ e) = z 3 := by
  simp only [xor4_eq_fold]
  generalize z 0 = b0, z 1 = b1, z 2 = b2, z 3 = b3
  revert b0 b1 b2 b3 e; decide

private theorem complete4_of_xor4 (s : Fin 5) (z : Fin 4 → Bool) (h : xor4 z = edgeSign s) :
    complete4 s (fun i : Fin 3 => z i.castSucc) = z := by
  funext j
  fin_cases j <;> try rfl
  change (((z 0 ^^ z 1) ^^ z 2) ^^ edgeSign s) = z 3
  simp only [xor4_eq_fold] at h
  generalize z 0 = b0, z 1 = b1, z 2 = b2, z 3 = b3, edgeSign s = e at h ⊢
  revert b0 b1 b2 b3 e; decide

/-! ### Support characterization of `U(x) ⊗ U(y)` acting on `bellParam3 α β` -/

/-- The post-circuit state `(U(x) ⊗ U(y)) (⊗_{s=1}^3 |Φ_{α_s, β_s}⟩)` of Figure 3(a). -/
noncomputable def gmpgFinalState (α β : Fin 3 → Bool) (x y : Fin 5) :
    EuclideanSpace ℂ ((Fin 3 → Bool) × (Fin 3 → Bool)) :=
  WithLp.toLp 2
    ((((unitaryU (encodeEdge x) : Matrix _ _ ℂ) ⊗ₖ (unitaryU (encodeEdge y) : Matrix _ _ ℂ)) *ᵥ
      (bellParam3 α β).ofLp))

theorem gmpgFinalState_apply (α β : Fin 3 → Bool) (x y : Fin 5) (z w : Fin 3 → Bool) :
    (gmpgFinalState α β x y).ofLp (z, w) =
      ∑ r : Fin 3 → Bool, ∑ t : Fin 3 → Bool,
        (unitaryU (encodeEdge x) : Matrix _ _ ℂ) z r *
          (unitaryU (encodeEdge y) : Matrix _ _ ℂ) w t *
          (bellParam3 α β).ofLp (r, t) := by
  simp only [gmpgFinalState, Matrix.mulVec, dotProduct, Fintype.sum_prod_type,
    kroneckerMap_apply]

theorem norm_gmpgFinalState (α β : Fin 3 → Bool) (x y : Fin 5) :
    ‖gmpgFinalState α β x y‖ = 1 := by
  have hu : ((unitaryU (encodeEdge x) : Matrix _ _ ℂ) ⊗ₖ
      (unitaryU (encodeEdge y) : Matrix _ _ ℂ)) ∈
      unitaryGroup ((Fin 3 → Bool) × (Fin 3 → Bool)) ℂ :=
    kronecker_mem_unitary (unitaryU (encodeEdge x)).2 (unitaryU (encodeEdge y)).2
  have heq : gmpgFinalState α β x y = unitaryEquiv ⟨_, hu⟩ (bellParam3 α β) := rfl
  rw [heq, (unitaryEquiv ⟨_, hu⟩).norm_map, norm_bellParam3]

/-- **Core support theorem for `U(x) ⊗ U(y)` on `bellParam3 α β`**:
whenever `(z, w)` has nonzero amplitude in `(U(x) ⊗ U(y)) |Φ_{α,β}⟩^{⊗ 3}`, the completed
4-tuples `complete4 x z` and `complete4 y w` satisfy `fullGeneralizedAccepts α β x y`
(covering both `x ≠ y` and `x = y`). -/
theorem fullGeneralizedAccepts_of_gmpgFinalState_ne_zero (α β : Fin 3 → Bool) (x y : Fin 5)
    (z w : Fin 3 → Bool) (hne : (gmpgFinalState α β x y).ofLp (z, w) ≠ 0) :
    fullGeneralizedAccepts α β x y (complete4 x z) (complete4 y w) := by
  have hmatch (jx jy : Fin 4)
      (hobs : pentagramObservable x (otherEdge x jx) = pentagramObservable y (otherEdge y jy)) :
      (complete4 x z jx ^^ complete4 y w jy) = paramSign x (otherEdge x jx) α β := by
    set Ux : Matrix (Fin 3 → Bool) (Fin 3 → Bool) ℂ := (unitaryU (encodeEdge x)).1
    set Uy : Matrix (Fin 3 → Bool) (Fin 3 → Bool) ℂ := (unitaryU (encodeEdge y)).1
    set Ox := pentagramObservable x (otherEdge x jx)
    set Oy := pentagramObservable y (otherEdge y jy)
    have hLHS :
        (((Ux * Ox) ⊗ₖ (Uy * Oy)) *ᵥ (bellParam3 α β).ofLp) (z, w) =
          (signVal (complete4 x z jx) : ℂ) * (signVal (complete4 y w jy) : ℂ) *
            (gmpgFinalState α β x y).ofLp (z, w) := by
      simp only [Matrix.mulVec, dotProduct, kroneckerMap_apply, gmpgFinalState]
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun p _ => ?_
      have h1 : (Ux * Ox) z p.1 = (signVal (complete4 x z jx) : ℂ) * Ux z p.1 :=
        unitaryU_mul_observable_apply x jx z p.1
      have h2 : (Uy * Oy) w p.2 = (signVal (complete4 y w jy) : ℂ) * Uy w p.2 :=
        unitaryU_mul_observable_apply y jy w p.2
      rw [h1, h2]
      ring
    have hRHS :
        (((Ux * Ox) ⊗ₖ (Uy * Oy)) *ᵥ (bellParam3 α β).ofLp) (z, w) =
          (signVal (paramSign x (otherEdge x jx) α β) : ℂ) *
            (gmpgFinalState α β x y).ofLp (z, w) := by
      rw [mul_kronecker_mul, ← mulVec_mulVec, ← hobs, pentagramObservable_kron_bellParam3,
        mulVec_smul, Pi.smul_apply, smul_eq_mul]
      rfl
    have hscal :
        (signVal (complete4 x z jx) : ℂ) * (signVal (complete4 y w jy) : ℂ) =
          (signVal (paramSign x (otherEdge x jx) α β) : ℂ) :=
      mul_right_cancel₀ hne (hLHS.symm.trans hRHS)
    rw [← Complex.ofReal_mul, ← signVal_xor] at hscal
    have hreal : signVal (complete4 x z jx ^^ complete4 y w jy) =
        signVal (paramSign x (otherEdge x jx) α β) := Complex.ofReal_injective hscal
    cases hb1 : complete4 x z jx ^^ complete4 y w jy <;>
      cases hb2 : paramSign x (otherEdge x jx) α β <;>
      simp only [hb1, hb2, signVal_false, signVal_true] at hreal
    · rfl
    · norm_num at hreal
    · norm_num at hreal
    · rfl
  refine ⟨xor4_complete4 x z, xor4_complete4 y w, ?_⟩
  split_ifs with hxy
  · subst hxy
    intro j
    exact hmatch j j rfl
  · have h := hmatch (orderFun x y) (orderFun y x) (by
      rw [otherEdge_orderFun hxy, otherEdge_orderFun (Ne.symm hxy), pentagramObservable_symm])
    rwa [otherEdge_orderFun hxy] at h

/-! ### Projective observable POVM and Propositions 2, 3, and 4 -/

/-- Joint projective POVM of the four commuting observables on hyperedge `s` (`Figure 2(a)`):
the effect for outcome `z : Fin 4 → Bool` is
`∏_{j=0}^3 signProj (O_{s, o_s⁻¹(j)}) (z j)`. -/
noncomputable def hyperedgeObservableEffect (s : Fin 5) (z : Fin 4 → Bool) :
    Matrix (Fin 3 → Bool) (Fin 3 → Bool) ℂ :=
  signProj (pentagramObservable s (otherEdge s 0)) (z 0) *
    signProj (pentagramObservable s (otherEdge s 1)) (z 1) *
    signProj (pentagramObservable s (otherEdge s 2)) (z 2) *
    signProj (pentagramObservable s (otherEdge s 3)) (z 3)

/-- Exact equivalence between the joint observable projector and the `U(s)`-rotated
computational-basis rank-1 projector (Proposition 4 / Appendix D). -/
theorem hyperedgeObservableEffect_eq_unitaryU (s : Fin 5) (z : Fin 4 → Bool) :
    hyperedgeObservableEffect s z =
      if xor4 z = edgeSign s then
        ((unitaryU (encodeEdge s) : Matrix _ _ ℂ)ᴴ) *
          Matrix.single (fun i : Fin 3 => z i.castSucc) (fun i : Fin 3 => z i.castSucc) 1 *
          (unitaryU (encodeEdge s) : Matrix _ _ ℂ)
      else 0 := by
  set U : Matrix (Fin 3 → Bool) (Fin 3 → Bool) ℂ := (unitaryU (encodeEdge s)).1
  have hU_mul : U * Uᴴ = 1 := by
    have h := (unitaryU (encodeEdge s)).2
    rw [Matrix.mem_unitaryGroup_iff, star_eq_conjTranspose] at h
    exact h
  have hU_mul' : Uᴴ * U = 1 := by
    have h := (unitaryU (encodeEdge s)).2
    rw [Matrix.mem_unitaryGroup_iff', star_eq_conjTranspose] at h
    exact h
  have hconj_signProj (A : Matrix (Fin 3 → Bool) (Fin 3 → Bool) ℂ) (b : Bool) :
      signProj (Uᴴ * A * U) b = Uᴴ * signProj A b * U := by
    simp only [signProj, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_add, Matrix.add_mul,
      Matrix.mul_one, hU_mul']
  have h0 : pentagramObservable s (otherEdge s 0) = Uᴴ * pauliZ3 0 * U :=
    (unitaryU_conj_pauliZ3 s 0).symm
  have h1 : pentagramObservable s (otherEdge s 1) = Uᴴ * pauliZ3 1 * U :=
    (unitaryU_conj_pauliZ3 s 1).symm
  have h2 : pentagramObservable s (otherEdge s 2) = Uᴴ * pauliZ3 2 * U :=
    (unitaryU_conj_pauliZ3 s 2).symm
  have h3 : pentagramObservable s (otherEdge s 3) =
      Uᴴ * ((signVal (edgeSign s) : ℂ) • (pauliZ3 0 * pauliZ3 1 * pauliZ3 2)) * U :=
    (unitaryU_conj_pauliZ_prod s).symm
  rw [hyperedgeObservableEffect, h0, h1, h2, h3,
    hconj_signProj, hconj_signProj, hconj_signProj, hconj_signProj]
  have hcollapse :
      (Uᴴ * signProj (pauliZ3 0) (z 0) * U) *
      (Uᴴ * signProj (pauliZ3 1) (z 1) * U) *
      (Uᴴ * signProj (pauliZ3 2) (z 2) * U) *
      (Uᴴ * signProj ((signVal (edgeSign s) : ℂ) •
        (pauliZ3 0 * pauliZ3 1 * pauliZ3 2)) (z 3) * U) =
      Uᴴ * (signProj (pauliZ3 0) (z 0) * signProj (pauliZ3 1) (z 1) * signProj (pauliZ3 2) (z 2) *
        signProj ((signVal (edgeSign s) : ℂ) •
          (pauliZ3 0 * pauliZ3 1 * pauliZ3 2)) (z 3)) * U := by
    simp only [Matrix.mul_assoc]
    rw [← Matrix.mul_assoc U Uᴴ, hU_mul, Matrix.one_mul,
      ← Matrix.mul_assoc U Uᴴ, hU_mul, Matrix.one_mul,
      ← Matrix.mul_assoc U Uᴴ, hU_mul, Matrix.one_mul]
  rw [hcollapse]
  have hdiag :
      signProj (pauliZ3 0) (z 0) * signProj (pauliZ3 1) (z 1) * signProj (pauliZ3 2) (z 2) *
        signProj ((signVal (edgeSign s) : ℂ) • (pauliZ3 0 * pauliZ3 1 * pauliZ3 2)) (z 3) =
      if xor4 z = edgeSign s then
        Matrix.single (fun i : Fin 3 => z i.castSucc) (fun i : Fin 3 => z i.castSucc) 1
      else 0 := by
    have hspZ (q : Fin 3) (b : Bool) (y x : Fin 3 → Bool) :
        signProj (pauliZ3 q) b y x = if y = x then (if y q = b then 1 else 0) else 0 := by
      simp only [signProj, Matrix.smul_apply, Matrix.add_apply, Matrix.one_apply, pauliZ3_apply,
        smul_eq_mul]
      by_cases h : y = x
      · subst h
        cases y q <;> cases b <;> simp [signVal] <;> norm_num
      · simp [h]
    have hsp3 (b : Bool) (y x : Fin 3 → Bool) :
        signProj ((signVal (edgeSign s) : ℂ) • (pauliZ3 0 * pauliZ3 1 * pauliZ3 2)) b y x =
          if y = x then
            (if (((y 0 ^^ y 1) ^^ y 2) ^^ edgeSign s) = b then 1 else 0)
          else 0 := by
      have hZprod (y x : Fin 3 → Bool) :
          (pauliZ3 0 * pauliZ3 1 * pauliZ3 2) y x =
            if y = x then (signVal ((y 0 ^^ y 1) ^^ y 2) : ℂ) else 0 := by
        simp only [Matrix.mul_apply, pauliZ3_apply, ite_mul, zero_mul, mul_ite, mul_zero,
          Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
        by_cases h : y = x
        · subst h; simp [signVal_xor, Complex.ofReal_mul, mul_assoc]
        · simp [h]
      simp only [signProj, Matrix.smul_apply, Matrix.add_apply, Matrix.one_apply, hZprod,
        smul_eq_mul]
      by_cases h : y = x
      · subst h
        rw [ite_eq_left rfl, ite_eq_left rfl, ← Complex.ofReal_mul, ← Complex.ofReal_mul,
          ← signVal_xor, ← signVal_xor, Bool.xor_comm (edgeSign s)]
        generalize (((y 0 ^^ y 1) ^^ y 2) ^^ edgeSign s) = e
        cases e <;> cases b <;> simp [signVal] <;> norm_num
      · simp [h]
    ext y x
    simp only [Matrix.mul_apply, hspZ, hsp3, ite_mul, zero_mul, mul_ite, mul_zero,
      Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    by_cases hpar : xor4 z = edgeSign s
    · rw [ite_eq_left hpar]
      simp only [Matrix.single, Matrix.of_apply]
      by_cases hyx : y = x
      · subst hyx
        simp only [↓reduceIte, and_self]
        by_cases hyz : y = (fun i : Fin 3 => z i.castSucc)
        · subst hyz
          have h3 : (((z 0 ^^ z 1) ^^ z 2) ^^ edgeSign s) = z 3 :=
            (xor4_iff_last z (edgeSign s)).mp hpar
          rw [ite_eq_left (by simp only; exact h3)]
          simp
        · rw [ite_eq_right (Ne.symm hyz)]
          have hex : ∃ i : Fin 3, y i ≠ z i.castSucc := by
            by_contra hall; push Not at hall; exact hyz (funext hall)
          obtain ⟨i, hi⟩ := hex
          fin_cases i
          · change y 0 ≠ z 0 at hi; simp [hi]
          · change y 1 ≠ z 1 at hi; simp [hi]
          · change y 2 ≠ z 2 at hi; simp [hi]
      · have hne : ¬ ((fun i : Fin 3 => z i.castSucc) = y ∧ (fun i : Fin 3 => z i.castSucc) = x) :=
          fun ⟨h1, h2⟩ => hyx (h1.symm.trans h2)
        simp [hyx, hne]
    · rw [ite_eq_right hpar]
      simp only [Matrix.zero_apply]
      by_cases hyx : y = x
      · subst hyx
        by_cases h0 : y 0 = z 0 <;> by_cases h1 : y 1 = z 1 <;> by_cases h2 : y 2 = z 2
        · have h3 : (((y 0 ^^ y 1) ^^ y 2) ^^ edgeSign s) ≠ z 3 := by
            rw [h0, h1, h2]
            exact mt (xor4_iff_last z (edgeSign s)).mpr hpar
          rw [ite_eq_right h3]
        · simp [h2]
        · simp [h1]
        · simp [h1]
        · simp [h0]
        · simp [h0]
        · simp [h0]
        · simp [h0]
      · simp [hyx]
  rw [hdiag]
  split_ifs <;> simp

/-- The projective observable measurement POVM on hyperedge `s` (`Figure 2(a)`). -/
noncomputable def hyperedgePOVM (s : Fin 5) : POVM (Fin 4 → Bool) (Fin 3 → Bool) where
  effect := hyperedgeObservableEffect s
  posSemidef z := by
    rw [hyperedgeObservableEffect_eq_unitaryU]
    split_ifs
    · rw [← POVM.basis_effect]
      exact (POVM.basis.posSemidef (fun i : Fin 3 => z i.castSucc)).conjTranspose_mul_mul_same
        (unitaryU (encodeEdge s)).1
    · exact PosSemidef.zero
  sum_effect := by
    simp_rw [hyperedgeObservableEffect_eq_unitaryU]
    rw [← Finset.sum_filter]
    have hbij :
        ∑ z ∈ Finset.univ.filter (fun z : Fin 4 → Bool => xor4 z = edgeSign s),
          ((unitaryU (encodeEdge s) : Matrix _ _ ℂ)ᴴ) *
            Matrix.single (fun i : Fin 3 => z i.castSucc) (fun i : Fin 3 => z i.castSucc) 1 *
            (unitaryU (encodeEdge s) : Matrix _ _ ℂ) =
        ∑ w : Fin 3 → Bool,
          ((unitaryU (encodeEdge s) : Matrix _ _ ℂ)ᴴ) *
            Matrix.single w w 1 *
            (unitaryU (encodeEdge s) : Matrix _ _ ℂ) := by
      refine Finset.sum_nbij' (fun z i => z i.castSucc) (complete4 s) ?_ ?_ ?_ ?_ ?_
      · intro _ _; exact Finset.mem_univ _
      · intro w _; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, xor4_complete4 s w⟩
      · intro z hz
        exact complete4_of_xor4 s z (Finset.mem_filter.mp hz).2
      · intro w _; funext i; fin_cases i <;> rfl
      · intro _ _; rfl
    rw [hbij, ← Finset.sum_mul, ← Finset.mul_sum]
    have hsum1 : ∑ w : Fin 3 → Bool, Matrix.single w w (1 : ℂ) = 1 := Matrix.sum_single_one
    rw [hsum1, Matrix.mul_one]
    have h := (unitaryU (encodeEdge s)).2
    rw [Matrix.mem_unitaryGroup_iff', star_eq_conjTranspose] at h
    exact h

/-- Quantum strategy of Proposition 3: players share
`⊗_{s=1}^3 |Φ_{α_s, β_s}⟩` and measure the observables of `Figure 2(a)`. -/
noncomputable def generalizedQuantumStrategy (α β : Fin 3 → Bool) :
    QuantumStrategy (Fin 5) (Fin 5) (Fin 4 → Bool) (Fin 4 → Bool)
      (Fin 3 → Bool) (Fin 3 → Bool) where
  state := bellParam3 α β
  norm_state := norm_bellParam3 α β
  alice := hyperedgePOVM
  bob := hyperedgePOVM

/-- Quantum strategy of Proposition 2: players share `|Φ⟩^{⊗ 3}`
(`α_s = β_s = +1`) and measure the observables of `Figure 2(a)`. -/
noncomputable def magicPentagramQuantumStrategy :
    QuantumStrategy (Fin 5) (Fin 5) (Fin 4 → Bool) (Fin 4 → Bool)
      (Fin 3 → Bool) (Fin 3 → Bool) :=
  generalizedQuantumStrategy (fun _ => false) (fun _ => false)

/-- Exact outcome probability of `generalizedQuantumStrategy α β` in terms of the circuit state
`gmpgFinalState α β x y`. -/
theorem generalizedQuantumStrategy_prob_eq (α β : Fin 3 → Bool) (x y : Fin 5)
    (z w : Fin 4 → Bool) :
    (generalizedQuantumStrategy α β).prob x y z w =
      if xor4 z = edgeSign x ∧ xor4 w = edgeSign y then
        ‖(gmpgFinalState α β x y).ofLp
          (fun i : Fin 3 => z i.castSucc, fun i : Fin 3 => w i.castSucc)‖ ^ 2
      else 0 := by
  rw [QuantumStrategy.prob_eq]
  simp only [generalizedQuantumStrategy, hyperedgePOVM, hyperedgeObservableEffect_eq_unitaryU]
  by_cases h1 : xor4 z = edgeSign x <;> by_cases h2 : xor4 w = edgeSign y
  · rw [ite_eq_left h1, ite_eq_left h2, ite_eq_left ⟨h1, h2⟩]
    set Ux : Matrix (Fin 3 → Bool) (Fin 3 → Bool) ℂ := (unitaryU (encodeEdge x)).1
    set Uy : Matrix (Fin 3 → Bool) (Fin 3 → Bool) ℂ := (unitaryU (encodeEdge y)).1
    have hkron :
        (Uxᴴ * Matrix.single (fun i : Fin 3 => z i.castSucc) (fun i : Fin 3 => z i.castSucc) 1 *
          Ux) ⊗ₖ
        (Uyᴴ * Matrix.single (fun i : Fin 3 => w i.castSucc) (fun i : Fin 3 => w i.castSucc) 1 *
          Uy) =
        (Ux ⊗ₖ Uy)ᴴ *
          Matrix.single (fun i : Fin 3 => z i.castSucc, fun i : Fin 3 => w i.castSucc)
            (fun i : Fin 3 => z i.castSucc, fun i : Fin 3 => w i.castSucc) 1 *
          (Ux ⊗ₖ Uy) := by
      rw [mul_kronecker_mul, mul_kronecker_mul, Matrix.conjTranspose_kronecker]
      congr 2
      ext ⟨a₁, a₂⟩ ⟨b₁, b₂⟩
      simp only [kroneckerMap_apply, Matrix.single, Matrix.of_apply, Prod.mk.injEq]
      by_cases h : ((fun i => z i.castSucc) = a₁ ∧ (fun i => z i.castSucc) = b₁) ∧
        ((fun i => w i.castSucc) = a₂ ∧ (fun i => w i.castSucc) = b₂)
      · rcases h with ⟨⟨rfl, rfl⟩, ⟨rfl, rfl⟩⟩; simp
      · simp only [not_and_or] at h
        rcases h with (h | h) | (h | h) <;> simp [h]
    rw [hkron]
    have hprob := POVM.prob_comap POVM.basis (Ux ⊗ₖ Uy)
      (kronecker_mem_unitary (unitaryU (encodeEdge x)).2 (unitaryU (encodeEdge y)).2)
      (bellParam3 α β) (fun i : Fin 3 => z i.castSucc, fun i : Fin 3 => w i.castSucc)
    rw [POVM.prob_basis] at hprob
    simpa only [POVM.prob, POVM.comap, POVM.basis_effect, gmpgFinalState] using hprob
  · rw [ite_eq_left h1, ite_eq_right h2, ite_eq_right (fun h => h2 h.2)]
    simp
  · rw [ite_eq_right h1, ite_eq_left h2, ite_eq_right (fun h => h1 h.1)]
    simp
  · rw [ite_eq_right h1, ite_eq_right h2, ite_eq_right (fun h => h1 h.1)]
    simp

/-- **Proposition 3 (`\label{prop:quantum_strategy}`, `main.tex:356-360`)** on the full `5 × 5`
generalized magic pentagram game: the quantum strategy wins with probability `1`. -/
theorem prop_quantum_strategy_full (α β : Fin 3 → Bool) :
    (fullGeneralizedMagicPentagramGame α β).quantumWinProb
      (generalizedQuantumStrategy α β) = 1 := by
  classical
  rw [TwoProverGame.quantumWinProb_eq_sum]
  have hinner (x y : Fin 5) :
      (∑ z : Fin 4 → Bool, ∑ w : Fin 4 → Bool,
        if (fullGeneralizedMagicPentagramGame α β).accepts x y z w then
          (star (generalizedQuantumStrategy α β).state.ofLp ⬝ᵥ
            ((((generalizedQuantumStrategy α β).alice x).effect z ⊗ₖ
              ((generalizedQuantumStrategy α β).bob y).effect w) *ᵥ
              (generalizedQuantumStrategy α β).state.ofLp)).re
        else 0) = 1 := by
    have hsum1 := (generalizedQuantumStrategy α β).sum_prob x y
    rw [← hsum1]
    refine Finset.sum_congr rfl fun z _ => Finset.sum_congr rfl fun w _ => ?_
    rw [← QuantumStrategy.prob_eq, fullGeneralizedMagicPentagramGame_accepts]
    split_ifs with hacc
    · rfl
    · symm
      rw [generalizedQuantumStrategy_prob_eq]
      split_ifs with hpar
      · have hcomp_z := complete4_of_xor4 x z hpar.1
        have hcomp_w := complete4_of_xor4 y w hpar.2
        by_contra hnz
        have hne : (gmpgFinalState α β x y).ofLp
            (fun i : Fin 3 => z i.castSucc, fun i : Fin 3 => w i.castSucc) ≠ 0 := by
          intro h0; exact hnz (by rw [h0, norm_zero, sq, zero_mul])
        have hok := fullGeneralizedAccepts_of_gmpgFinalState_ne_zero α β x y _ _ hne
        rw [hcomp_z, hcomp_w] at hok
        exact hacc hok
      · rfl
  simp_rw [hinner, mul_one]
  simp only [fullGeneralizedMagicPentagramGame_questions,
    Cslib.Probability.PMF.uniformOfFintype_apply, Fintype.card_prod, Fintype.card_fin]
  norm_num

/-- **Proposition 3 (`\label{prop:quantum_strategy}`, `main.tex:356-360`)**:
players win the generalized magic pentagram game with certainty by sharing
`⊗_{s=1}^3 |Φ_{α_s, β_s}⟩` and measuring the observables in Figure 2(a). -/
theorem prop_quantum_strategy (α β : Fin 3 → Bool) :
    (generalizedMagicPentagramGame α β).quantumWinProb (generalizedQuantumStrategy α β) = 1 := by
  classical
  rw [TwoProverGame.quantumWinProb_eq_sum]
  have hinner (x y : Fin 5) (hxy : x ≠ y) :
      (∑ z : Fin 4 → Bool, ∑ w : Fin 4 → Bool,
        if (generalizedMagicPentagramGame α β).accepts x y z w then
          (star (generalizedQuantumStrategy α β).state.ofLp ⬝ᵥ
            ((((generalizedQuantumStrategy α β).alice x).effect z ⊗ₖ
              ((generalizedQuantumStrategy α β).bob y).effect w) *ᵥ
              (generalizedQuantumStrategy α β).state.ofLp)).re
        else 0) = 1 := by
    have hsum1 := (generalizedQuantumStrategy α β).sum_prob x y
    rw [← hsum1]
    refine Finset.sum_congr rfl fun z _ => Finset.sum_congr rfl fun w _ => ?_
    rw [← QuantumStrategy.prob_eq]
    split_ifs with hacc
    · rfl
    · symm
      rw [generalizedQuantumStrategy_prob_eq]
      split_ifs with hpar
      · have hcomp_z := complete4_of_xor4 x z hpar.1
        have hcomp_w := complete4_of_xor4 y w hpar.2
        by_contra hnz
        have hne : (gmpgFinalState α β x y).ofLp
            (fun i : Fin 3 => z i.castSucc, fun i : Fin 3 => w i.castSucc) ≠ 0 := by
          intro h0; exact hnz (by rw [h0, norm_zero, sq, zero_mul])
        have hok := fullGeneralizedAccepts_of_gmpgFinalState_ne_zero α β x y _ _ hne
        rw [hcomp_z, hcomp_w] at hok
        exact hacc
          ((generalizedMagicPentagramGame_accepts α β x y z w).mpr
            (fullGeneralizedAccepts_of_ne hxy hok))
      · rfl
  have hsum :
      ∑ x : Fin 5, ∑ y : Fin 5,
        ((generalizedMagicPentagramGame α β).questions (x, y)).toReal *
          (∑ z : Fin 4 → Bool, ∑ w : Fin 4 → Bool,
            if (generalizedMagicPentagramGame α β).accepts x y z w then
              (star (generalizedQuantumStrategy α β).state.ofLp ⬝ᵥ
                ((((generalizedQuantumStrategy α β).alice x).effect z ⊗ₖ
                  ((generalizedQuantumStrategy α β).bob y).effect w) *ᵥ
                  (generalizedQuantumStrategy α β).state.ofLp)).re
            else 0) =
      ∑ _q ∈ distinctHyperedges, (1 / 20 : ℝ) := by
    rw [← Fintype.sum_prod_type (f := fun q : Fin 5 × Fin 5 =>
      ((generalizedMagicPentagramGame α β).questions q).toReal *
        ∑ z : Fin 4 → Bool, ∑ w : Fin 4 → Bool,
          if (generalizedMagicPentagramGame α β).accepts q.1 q.2 z w then
            (star (generalizedQuantumStrategy α β).state.ofLp ⬝ᵥ
              ((((generalizedQuantumStrategy α β).alice q.1).effect z ⊗ₖ
                ((generalizedQuantumStrategy α β).bob q.2).effect w) *ᵥ
                (generalizedQuantumStrategy α β).state.ofLp)).re
          else 0)]
    rw [← Finset.sum_subset (Finset.subset_univ distinctHyperedges)]
    · refine Finset.sum_congr rfl fun ⟨x, y⟩ hq => ?_
      have hxy : x ≠ y := (Finset.mem_filter.mp hq).2
      rw [hinner x y hxy, mul_one]
      simp only [generalizedMagicPentagramGame_questions,
        Cslib.Probability.PMF.uniformOfFinset_apply, hq, ↓reduceIte, card_distinctHyperedges]
      norm_num
    · intro ⟨x, y⟩ _ hq
      simp only [generalizedMagicPentagramGame_questions,
        Cslib.Probability.PMF.uniformOfFinset_apply, hq, ↓reduceIte, ENNReal.toReal_zero, zero_mul]
  rw [hsum, Finset.sum_const, card_distinctHyperedges]
  norm_num

/-- **Proposition 2 (`\label{MPGquantum}`, `main.tex:262-265`)**:
players win the magic pentagram game with certainty by sharing `|Φ⟩^{⊗ 3}` and measuring the
observables of Figure 2(a). -/
theorem prop_MPGquantum :
    magicPentagramGame.quantumWinProb magicPentagramQuantumStrategy = 1 :=
  prop_quantum_strategy (fun _ => false) (fun _ => false)

/-- Proposition 2 also wins the full `5 × 5` magic pentagram game with certainty (yielding a
strict quantum separation `23/25 < 1`). -/
theorem prop_MPGquantum_full :
    fullMagicPentagramGame.quantumWinProb magicPentagramQuantumStrategy = 1 :=
  prop_quantum_strategy_full (fun _ => false) (fun _ => false)

/-! ### Quantum circuit for the generalized magic pentagram game (Proposition 4, `Figure 3(a)`) -/

/-- Embedding of Alice's 3 qubits `{0, 1, 2}` into the 6-qubit circuit of `Figure 3(a)`. -/
def gmpgAliceEmb : Fin 3 ↪ Fin 6 :=
  ⟨fun i => ⟨i.val, by omega⟩, fun a b h => Fin.ext (by simpa using congrArg Fin.val h)⟩

@[simp]
theorem gmpgAliceEmb_apply (i : Fin 3) : gmpgAliceEmb i = ⟨i.val, by omega⟩ := by rfl

/-- Embedding of Bob's 3 qubits `{3, 4, 5}` into the 6-qubit circuit of `Figure 3(a)`. -/
def gmpgBobEmb : Fin 3 ↪ Fin 6 :=
  ⟨fun i => ⟨i.val + 3, by omega⟩, fun a b h => Fin.ext (by
    have := congrArg Fin.val h; dsimp at this; omega)⟩

@[simp]
theorem gmpgBobEmb_apply (i : Fin 3) : gmpgBobEmb i = ⟨i.val + 3, by omega⟩ := by rfl

/-- Embedding of the `s`-th Bell pair `(s, s + 3)` into the 6-qubit circuit of `Figure 3(a)`. -/
def gmpgBellPairEmb (s : Fin 3) : Fin 2 ↪ Fin 6 :=
  ⟨fun i => if i = 0 then ⟨s.val, by omega⟩ else ⟨s.val + 3, by omega⟩, by
    intro a b h
    fin_cases a <;> fin_cases b <;> simp_all [Fin.ext_iff]⟩

@[simp]
theorem gmpgBellPairEmb_zero (s : Fin 3) : gmpgBellPairEmb s 0 = ⟨s.val, by omega⟩ := by rfl

@[simp]
theorem gmpgBellPairEmb_one (s : Fin 3) : gmpgBellPairEmb s 1 = ⟨s.val + 3, by omega⟩ := by rfl

/-- Equivalence identifying 6-qubit basis strings `Fin 6 → Bool` with pairs of 3-qubit strings
`(z, w) : (Fin 3 → Bool) × (Fin 3 → Bool)`. -/
@[expose] def fin6EquivPair3 : (Fin 6 → Bool) ≃ (Fin 3 → Bool) × (Fin 3 → Bool) where
  toFun f := (fun i => f (gmpgAliceEmb i), fun i => f (gmpgBobEmb i))
  invFun p k := if h : k.val < 3 then p.1 ⟨k.val, h⟩ else p.2 ⟨k.val - 3, by omega⟩
  left_inv f := by
    funext k
    by_cases h : k.val < 3
    · simp [h]
    · simp only [h, ↓reduceDIte, gmpgBobEmb_apply]
      congr 1; apply Fin.ext; dsimp; omega
  right_inv p := by
    ext i
    · simp [i.isLt]
    · have h : ¬ (i.val + 3 < 3) := by omega
      simp [h]

theorem fin6EquivPair3_symm_apply_lt (a b : Fin 3 → Bool) (i : Fin 6) (hi : i.val < 3) :
    fin6EquivPair3.symm (a, b) i = a ⟨i.val, hi⟩ := by
  simp [fin6EquivPair3, hi]

theorem fin6EquivPair3_symm_apply_ge (a b : Fin 3 → Bool) (i : Fin 6) (hi : ¬ i.val < 3) :
    fin6EquivPair3.symm (a, b) i = b ⟨i.val - 3, by omega⟩ := by
  simp [fin6EquivPair3, hi]

theorem fin6EquivPair3_symm_false :
    fin6EquivPair3.symm (fun _ => false, fun _ => false) = fun _ => false := by
  funext i; by_cases h : i.val < 3 <;> simp [fin6EquivPair3, h]

/-- Placed gate on `Fin 6` preparing the `s`-th Bell pair: `H` on qubit `s`, then `CNOT(s, s+3)`. -/
@[expose] noncomputable def gmpgBellPrepPair (s : Fin 3) : Cslib.Quantum.Circuit 6 :=
  [⟨1, Gate.hadamard, ⟨fun _ => ⟨s.val, by omega⟩, fun a b _ => Subsingleton.elim a b⟩⟩,
   ⟨2, Gate.cnot, gmpgBellPairEmb s⟩]

theorem gmpgBellPrepPair_eq_list (s : Fin 3) :
    gmpgBellPrepPair s =
      [⟨1, Gate.hadamard, ⟨fun _ => ⟨s.val, by omega⟩, fun a b _ => Subsingleton.elim a b⟩⟩,
       ⟨2, Gate.cnot, gmpgBellPairEmb s⟩] := rfl

/-- The 6-qubit quantum circuit of `Figure 3(a)` preparing `⊗_{s=1}^3 |Φ_{α_s, β_s}⟩` from the
computational basis state `|α₁, α₂, α₃, β₁, β₂, β₃⟩` and applying `U(x) ⊗ U(y)`. -/
@[expose] noncomputable def gmpgCircuit (x y : Fin 3 → Bool) : Cslib.Quantum.Circuit 6 :=
  gmpgBellPrepPair 0 ++ gmpgBellPrepPair 1 ++ gmpgBellPrepPair 2 ++
    (circuitU x).map (fun g => ⟨g.arity, g.gate, g.wires.trans gmpgAliceEmb⟩) ++
    (circuitU y).map (fun g => ⟨g.arity, g.gate, g.wires.trans gmpgBobEmb⟩)

theorem gmpgCircuit_eq_append (x y : Fin 3 → Bool) :
    gmpgCircuit x y =
      gmpgBellPrepPair 0 ++ gmpgBellPrepPair 1 ++ gmpgBellPrepPair 2 ++
        (circuitU x).map (fun g => ⟨g.arity, g.gate, g.wires.trans gmpgAliceEmb⟩) ++
        (circuitU y).map (fun g => ⟨g.arity, g.gate, g.wires.trans gmpgBobEmb⟩) := rfl

theorem gmpgCircuit_congr {x₁ y₁ x₂ y₂ : Fin 3 → Bool}
    (hx : circuitU x₁ = circuitU x₂) (hy : circuitU y₁ = circuitU y₂) :
    gmpgCircuit x₁ y₁ = gmpgCircuit x₂ y₂ := by
  simp [gmpgCircuit, hx, hy]

private theorem matrix_map_emb {m N : ℕ} (e : Fin m ↪ Fin N) (C : Cslib.Quantum.Circuit m)
    (y x : Fin N → Bool) :
    (Cslib.Quantum.Circuit.matrix (C.map fun g => ⟨g.arity, g.gate, g.wires.trans e⟩) :
        Matrix (Fin N → Bool) (Fin N → Bool) ℂ) y x =
      if ∀ j, (∀ i, e i ≠ j) → y j = x j then
        (Cslib.Quantum.Circuit.matrix C : Matrix _ _ ℂ) (y ∘ e) (x ∘ e)
      else 0 := by
  classical
  induction C generalizing y x with
  | nil =>
    simp only [List.map_nil, Cslib.Quantum.Circuit.matrix_nil, OneMemClass.coe_one,
      Matrix.one_apply]
    by_cases hyx : y = x
    · subst hyx; simp
    · rw [ite_eq_right hyx]
      split_ifs with h1 h2
      · exfalso; apply hyx; funext j
        by_cases hj : ∃ i, e i = j
        · obtain ⟨i, rfl⟩ := hj; exact congrFun h2 i
        · exact h1 j fun i hi => hj ⟨i, hi⟩
      · rfl
      · rfl
  | cons g C ih =>
    simp only [List.map_cons, Cslib.Quantum.Circuit.matrix_cons, Submonoid.coe_mul,
      Matrix.mul_apply, ih, PlacedGate.matrix_apply, ite_mul, zero_mul, mul_ite, mul_zero]
    have hg (z : Fin N → Bool) :
        (∀ j, (¬∃ i, (g.wires.trans e) i = j) → z j = x j) ↔
        (∀ j, (∀ i, e i ≠ j) → z j = x j) ∧
          (∀ k, (¬∃ i, g.wires i = k) → (z ∘ e) k = (x ∘ e) k) := by
      constructor
      · intro h
        refine ⟨fun j hj => h j fun ⟨i, hi⟩ => hj (g.wires i) hi,
          fun k hk => h (e k) fun ⟨i, hi⟩ => hk ⟨i, e.injective hi⟩⟩
      · rintro ⟨h1, h2⟩ j hj
        by_cases he : ∃ k, e k = j
        · obtain ⟨k, rfl⟩ := he
          exact h2 k fun ⟨i, hi⟩ => hj ⟨i, congrArg e hi⟩
        · exact h1 j fun k hk => he ⟨k, hk⟩
    by_cases hyx : ∀ j, (∀ i, e i ≠ j) → y j = x j
    · rw [ite_eq_left hyx]
      have hswap (z : Fin N → Bool) :
          (if ∀ j, (¬∃ i, (g.wires.trans e) i = j) → z j = x j then
            if ∀ j, (∀ i, e i ≠ j) → y j = z j then
              (Cslib.Quantum.Circuit.matrix C : Matrix _ _ ℂ) (y ∘ e) (z ∘ e) *
                (g.gate : Matrix _ _ ℂ) (z ∘ g.wires.trans e) (x ∘ g.wires.trans e)
            else 0
          else 0) =
          if ∀ j, (∀ i, e i ≠ j) → y j = z j then
            if ∀ j, (¬∃ i, (g.wires.trans e) i = j) → z j = x j then
              (Cslib.Quantum.Circuit.matrix C : Matrix _ _ ℂ) (y ∘ e) (z ∘ e) *
                (g.gate : Matrix _ _ ℂ) (z ∘ g.wires.trans e) (x ∘ g.wires.trans e)
            else 0
          else 0 := by
        split_ifs <;> rfl
      refine (Finset.sum_congr rfl fun z _ => hswap z).trans ?_
      have hrewrite :
          ∑ z : Fin N → Bool,
            (if ∀ j, (∀ i, e i ≠ j) → y j = z j then
              if ∀ j, (¬∃ i, (g.wires.trans e) i = j) → z j = x j then
                (Cslib.Quantum.Circuit.matrix C : Matrix _ _ ℂ) (y ∘ e) (z ∘ e) *
                  (g.gate : Matrix _ _ ℂ) (z ∘ g.wires.trans e) (x ∘ g.wires.trans e)
              else 0
            else 0) =
          ∑ w : Fin m → Bool,
            if ∀ k, (¬∃ i, g.wires i = k) → w k = (x ∘ e) k then
              (Cslib.Quantum.Circuit.matrix C : Matrix _ _ ℂ) (y ∘ e) w *
                (g.gate : Matrix _ _ ℂ) (w ∘ g.wires) ((x ∘ e) ∘ g.wires)
            else 0 := by
        rw [← Finset.sum_filter]
        let glueFun (w : Fin m → Bool) : Fin N → Bool :=
          fun j => if h : ∃ i, e i = j then w h.choose else x j
        refine Finset.sum_nbij' (· ∘ e) glueFun ?_ ?_ ?_ ?_ ?_
        · intro _ _; exact Finset.mem_univ _
        · intro w _
          refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun j hj => ?_⟩
          have hno : ¬ ∃ i, e i = j := fun ⟨i, hi⟩ => hj i hi
          simp only [glueFun, dite_eq_right hno]
          exact hyx j hj
        · intro z hz
          have hzy : ∀ j, (∀ i, e i ≠ j) → y j = z j := (Finset.mem_filter.mp hz).2
          funext j
          by_cases hj : ∃ i, e i = j
          · simp only [glueFun, dite_eq_left hj, Function.comp_apply, hj.choose_spec]
          · simp only [glueFun, dite_eq_right hj]
            have h1 := hyx j (fun i hi => hj ⟨i, hi⟩)
            have h2 := hzy j (fun i hi => hj ⟨i, hi⟩)
            exact h1.symm.trans h2
        · intro w _
          funext i
          have hex : ∃ i', e i' = e i := ⟨i, rfl⟩
          simp only [Function.comp_apply, glueFun, dite_eq_left hex, e.injective hex.choose_spec]
        · intro z hz
          have hzy : ∀ j, (∀ i, e i ≠ j) → y j = z j := (Finset.mem_filter.mp hz).2
          have hzx : ∀ j, (∀ i, e i ≠ j) → z j = x j := fun j hj =>
            (hzy j hj).symm.trans (hyx j hj)
          have hiff : (∀ j, (¬∃ i, (g.wires.trans e) i = j) → z j = x j) ↔
              ∀ k, (¬∃ i, g.wires i = k) → (z ∘ e) k = (x ∘ e) k :=
            ⟨fun h => ((hg z).mp h).2, fun h => (hg z).mpr ⟨hzx, h⟩⟩
          exact if_congr hiff rfl rfl
      exact hrewrite
    · rw [ite_eq_right hyx]
      refine Finset.sum_eq_zero fun z _ => ?_
      split_ifs with h1 h2
      · exfalso; apply hyx; intro j hj
        exact (h2 j hj).trans (((hg z).mp h1).1 j hj)
      · rfl
      · rfl

private theorem gmpgBellPrepPair_eval (s : Fin 3) (ψ : Qubits 6) (y : Fin 6 → Bool) :
    (Cslib.Quantum.Circuit.eval (gmpgBellPrepPair s) ψ).ofLp y =
      ∑ a : Bool, ∑ b : Bool,
        (bellParam a b).ofLp (y ⟨s.val, by omega⟩, y ⟨s.val + 3, by omega⟩) *
          ψ.ofLp (Function.update (Function.update y ⟨s.val, by omega⟩ a)
            ⟨s.val + 3, by omega⟩ b) := by
  have hneq : (⟨s.val, by omega⟩ : Fin 6) ≠ ⟨s.val + 3, by omega⟩ := by
    intro h; have := congrArg Fin.val h; dsimp at this; omega
  simp only [gmpgBellPrepPair, Cslib.Quantum.Circuit.eval_cons, Cslib.Quantum.Circuit.eval_nil]
  have hcnot (φ : Qubits 6) (z : Fin 6 → Bool) :
      ((⟨2, Gate.cnot, gmpgBellPairEmb s⟩ : PlacedGate 6).eval φ).ofLp z =
        φ.ofLp (Function.update z ⟨s.val + 3, by omega⟩
          (z ⟨s.val + 3, by omega⟩ ^^ z ⟨s.val, by omega⟩)) := by
    simp only [PlacedGate.eval, unitaryEquiv_apply, Matrix.mulVec, dotProduct,
      PlacedGate.matrix_apply, Gate.cnot_apply]
    let z' : Fin 6 → Bool :=
      Function.update z ⟨s.val + 3, by omega⟩ (z ⟨s.val + 3, by omega⟩ ^^ z ⟨s.val, by omega⟩)
    rw [Finset.sum_eq_single z']
    · have h1 : ∀ j : Fin 6, (¬∃ i : Fin 2, gmpgBellPairEmb s i = j) → z j = z' j := by
        intro j hj
        have hne2 : j ≠ ⟨s.val + 3, by omega⟩ := fun h =>
          hj ⟨1, (gmpgBellPairEmb_one s).trans h.symm⟩
        simp [z', hne2]
      have h2 : z ∘ gmpgBellPairEmb s =
          Function.update (z' ∘ gmpgBellPairEmb s) 1
            ((z' ∘ gmpgBellPairEmb s) 1 ^^ (z' ∘ gmpgBellPairEmb s) 0) := by
        funext i
        fin_cases i
        · simp [z', hneq]
        · change z (gmpgBellPairEmb s 1) =
            Function.update (z' ∘ gmpgBellPairEmb s) 1
              ((z' ∘ gmpgBellPairEmb s) 1 ^^ (z' ∘ gmpgBellPairEmb s) 0) 1
          simp only [Function.update_self, Function.comp_apply, gmpgBellPairEmb_zero,
            gmpgBellPairEmb_one, z', Function.update_of_ne hneq]
          generalize z ⟨s.val, by omega⟩ = b0, z ⟨s.val + 3, by omega⟩ = b1
          revert b0 b1; decide
      rw [ite_eq_left h1, ite_eq_left h2, one_mul]
    · intro x _ hx
      split_ifs with h1 h2
      · exfalso; apply hx; funext j
        by_cases hj1 : j = ⟨s.val, by omega⟩
        · subst hj1
          have := congrFun h2 0
          simp only [Function.comp_apply, gmpgBellPairEmb_zero,
            Function.update_of_ne (by decide : (0 : Fin 2) ≠ 1)] at this
          simp [z', hneq, this.symm]
        · by_cases hj2 : j = ⟨s.val + 3, by omega⟩
          · subst hj2
            have h0 := congrFun h2 0
            have h1' := congrFun h2 1
            simp only [Function.comp_apply, gmpgBellPairEmb_zero, gmpgBellPairEmb_one,
              Function.update_of_ne (by decide : (0 : Fin 2) ≠ 1), Function.update_self] at h0 h1'
            simp only [z', Function.update_self, h0, h1']
            generalize x ⟨s.val, by omega⟩ = b0, x ⟨s.val + 3, by omega⟩ = b1
            revert b0 b1; decide
          · have hno : ¬ ∃ i : Fin 2, gmpgBellPairEmb s i = j := by
              rintro ⟨i, rfl⟩
              fin_cases i
              · exact hj1 (gmpgBellPairEmb_zero s)
              · exact hj2 (gmpgBellPairEmb_one s)
            have := h1 j hno
            simp [z', hj2, this]
      · simp
      · simp
    · intro h; exact absurd (Finset.mem_univ z') h
  have hhad (φ : Qubits 6) (z : Fin 6 → Bool) :
      ((⟨1, Gate.hadamard, ⟨fun _ => ⟨s.val, by omega⟩,
          fun a b _ => Subsingleton.elim a b⟩⟩ : PlacedGate 6).eval φ).ofLp z =
        ∑ a : Bool, Gate.hadamardMatrix (z ⟨s.val, by omega⟩) a *
          φ.ofLp (Function.update z ⟨s.val, by omega⟩ a) := by
    let wH : Fin 1 ↪ Fin 6 :=
      ⟨fun _ => ⟨s.val, by omega⟩, fun a b _ => Subsingleton.elim a b⟩
    have hwH0 : wH 0 = ⟨s.val, by omega⟩ := rfl
    change (({ arity := 1, gate := Gate.hadamard, wires := wH } : PlacedGate 6).eval φ).ofLp z = _
    simp only [PlacedGate.eval, unitaryEquiv_apply, Matrix.mulVec, dotProduct,
      PlacedGate.matrix_apply, Gate.hadamard_apply]
    let f (a : Bool) : Fin 6 → Bool := Function.update z ⟨s.val, by omega⟩ a
    rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.image f))]
    · rw [Finset.sum_image (fun a _ b _ hab => by
        simpa [f] using congrFun hab ⟨s.val, by omega⟩)]
      refine Finset.sum_congr rfl fun a _ => ?_
      have hoff : ∀ j : Fin 6, (¬∃ i : Fin 1, wH i = j) → z j = f a j := by
        intro j hj
        have hne : j ≠ ⟨s.val, by omega⟩ := fun h => hj ⟨0, hwH0.trans h.symm⟩
        simp [f, hne]
      rw [ite_eq_left hoff]
      simp [f, hwH0, Gate.hadamardMatrix]
    · intro x _ hx
      by_cases hoff : ∀ j : Fin 6, (¬∃ i : Fin 1, wH i = j) → z j = x j
      · exfalso; apply hx
        refine Finset.mem_image.mpr ⟨x ⟨s.val, by omega⟩, Finset.mem_univ _, ?_⟩
        funext j
        by_cases hj : j = ⟨s.val, by omega⟩
        · subst hj; simp [f]
        · have hno : ¬ ∃ i : Fin 1, wH i = j := fun ⟨i, hi⟩ =>
            hj (by rw [Fin.eq_zero i] at hi; exact hi.symm.trans hwH0)
          simp [f, hj, hoff j hno]
      · rw [ite_eq_right hoff, zero_mul]
  rw [hcnot, hhad]
  have hupd_comm (a b : Bool) :
      Function.update (Function.update y ⟨s.val + 3, by omega⟩ b) ⟨s.val, by omega⟩ a =
        Function.update (Function.update y ⟨s.val, by omega⟩ a) ⟨s.val + 3, by omega⟩ b :=
    Function.update_comm hneq.symm _ _ y
  simp only [Function.update_of_ne hneq, hupd_comm]
  rw [Finset.sum_comm]
  have hinner (a : Bool) :
      Gate.hadamardMatrix (y ⟨s.val, by omega⟩) a *
        ψ.ofLp (Function.update (Function.update y ⟨s.val, by omega⟩ a)
          ⟨s.val + 3, by omega⟩ (y ⟨s.val + 3, by omega⟩ ^^ y ⟨s.val, by omega⟩)) =
      ∑ b : Bool, (bellParam a b).ofLp (y ⟨s.val, by omega⟩, y ⟨s.val + 3, by omega⟩) *
        ψ.ofLp (Function.update (Function.update y ⟨s.val, by omega⟩ a)
          ⟨s.val + 3, by omega⟩ b) := by
    rw [Finset.sum_eq_single (y ⟨s.val + 3, by omega⟩ ^^ y ⟨s.val, by omega⟩)]
    · congr 1
      rw [bellParam_apply]
      cases a <;> cases y ⟨s.val, by omega⟩ <;> cases y ⟨s.val + 3, by omega⟩ <;>
        simp [Gate.hadamardMatrix]
    · intro b _ hb
      have hne : y ⟨s.val, by omega⟩ ≠ (y ⟨s.val + 3, by omega⟩ ^^ b) := by
        intro heq; apply hb
        cases h0 : y ⟨s.val, by omega⟩ <;> cases h1 : y ⟨s.val + 3, by omega⟩ <;>
          cases b <;> simp_all
      rw [bellParam_apply, ite_eq_right hne, Complex.ofReal_zero, zero_mul]
    · intro h; exact absurd (Finset.mem_univ _) h
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun a _ => hinner a

/-- Running `gmpgCircuit (encodeEdge x) (encodeEdge y)` on the computational basis input
`|α, β⟩` produces exactly `gmpgFinalState α β x y` (up to `fin6EquivPair3`). -/
theorem gmpgCircuit_run_apply (α β : Fin 3 → Bool) (x y : Fin 5) (q : Fin 6 → Bool) :
    (Cslib.Quantum.Circuit.run (gmpgCircuit (encodeEdge x) (encodeEdge y))
        (fin6EquivPair3.symm (α, β))).ofLp q =
      (gmpgFinalState α β x y).ofLp (fin6EquivPair3 q) := by
  set input6 : Fin 6 → Bool := fin6EquivPair3.symm (α, β)
  have hbell (z : Fin 6 → Bool) :
      (Cslib.Quantum.Circuit.eval
          (gmpgBellPrepPair 0 ++ gmpgBellPrepPair 1 ++ gmpgBellPrepPair 2)
          (ket input6)).ofLp z =
        (bellParam3 α β).ofLp (fin6EquivPair3 z) := by
    rw [Cslib.Quantum.Circuit.eval_append, Cslib.Quantum.Circuit.eval_append,
      gmpgBellPrepPair_eval 2]
    simp_rw [gmpgBellPrepPair_eval 1, gmpgBellPrepPair_eval 0, ket_apply]
    simp only [Fin.val_zero, Fin.val_one, Fin.val_two]
    have hfin (a0 b0 a1 b1 a2 b2 : Bool) :
        (Function.update (Function.update
          (Function.update (Function.update
            (Function.update (Function.update z ⟨2, by omega⟩ a2) ⟨5, by omega⟩ b2)
            ⟨1, by omega⟩ a1) ⟨4, by omega⟩ b1)
          ⟨0, by omega⟩ a0) ⟨3, by omega⟩ b0 = input6) ↔
        (a0 = α 0 ∧ b0 = β 0 ∧ a1 = α 1 ∧ b1 = β 1 ∧ a2 = α 2 ∧ b2 = β 2) := by
      rw [funext_iff]
      constructor
      · intro h
        exact ⟨by simpa [input6, fin6EquivPair3] using h 0,
               by simpa [input6, fin6EquivPair3] using h 3,
               by simpa [input6, fin6EquivPair3] using h 1,
               by simpa [input6, fin6EquivPair3] using h 4,
               by simpa [input6, fin6EquivPair3] using h 2,
               by simpa [input6, fin6EquivPair3] using h 5⟩
      · rintro ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ k
        fin_cases k <;> simp [input6, fin6EquivPair3]
    simp_rw [hfin]
    rw [Finset.sum_eq_single (α 2)]
    · rw [Finset.sum_eq_single (β 2)]
      · rw [Finset.sum_eq_single (α 1)]
        · rw [Finset.sum_eq_single (β 1)]
          · rw [Finset.sum_eq_single (α 0)]
            · rw [Finset.sum_eq_single (β 0)]
              · simp [bellParam3_apply, Fin.prod_univ_three, fin6EquivPair3, Function.update]
                ring
              · intro b0 _ hb0; simp [hb0]
              · intro h; exact absurd (Finset.mem_univ _) h
            · intro a0 _ ha0; simp [ha0]
            · intro h; exact absurd (Finset.mem_univ _) h
          · intro b1 _ hb1; simp [hb1]
          · intro h; exact absurd (Finset.mem_univ _) h
        · intro a1 _ ha1; simp [ha1]
        · intro h; exact absurd (Finset.mem_univ _) h
      · intro b2 _ hb2; simp [hb2]
      · intro h; exact absurd (Finset.mem_univ _) h
    · intro a2 _ ha2; simp [ha2]
    · intro h; exact absurd (Finset.mem_univ _) h
  rw [Cslib.Quantum.Circuit.run, gmpgCircuit,
    Cslib.Quantum.Circuit.eval_append, Cslib.Quantum.Circuit.eval_append]
  have hU_apply (φ : Qubits 6) (z : Fin 6 → Bool) :
      (Cslib.Quantum.Circuit.eval
          ((circuitU (encodeEdge y)).map fun g => ⟨g.arity, g.gate, g.wires.trans gmpgBobEmb⟩)
          (Cslib.Quantum.Circuit.eval
            ((circuitU (encodeEdge x)).map fun g =>
              ⟨g.arity, g.gate, g.wires.trans gmpgAliceEmb⟩) φ)).ofLp z =
      ∑ a : Fin 3 → Bool, ∑ b : Fin 3 → Bool,
        (unitaryU (encodeEdge x) : Matrix _ _ ℂ) (fin6EquivPair3 z).1 a *
          (unitaryU (encodeEdge y) : Matrix _ _ ℂ) (fin6EquivPair3 z).2 b *
          φ.ofLp (fin6EquivPair3.symm (a, b)) := by
    simp only [Cslib.Quantum.Circuit.eval, unitaryEquiv_apply, Matrix.mulVec, dotProduct]
    simp_rw [matrix_map_emb]
    have hstep1 (w : Fin 6 → Bool) :
        ∑ v : Fin 6 → Bool,
          (if ∀ j, (∀ i, gmpgAliceEmb i ≠ j) → w j = v j then
            (unitaryU (encodeEdge x) : Matrix _ _ ℂ) (w ∘ gmpgAliceEmb) (v ∘ gmpgAliceEmb)
          else 0) * φ.ofLp v =
        ∑ a : Fin 3 → Bool,
          (unitaryU (encodeEdge x) : Matrix _ _ ℂ) (fin6EquivPair3 w).1 a *
            φ.ofLp (fin6EquivPair3.symm (a, (fin6EquivPair3 w).2)) := by
      rw [← Fintype.sum_equiv fin6EquivPair3.symm _ _ (fun _ => rfl), Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [Finset.sum_eq_single (fin6EquivPair3 w).2]
      · have hoff : ∀ j : Fin 6, (∀ i : Fin 3, gmpgAliceEmb i ≠ j) →
            w j = fin6EquivPair3.symm (a, (fin6EquivPair3 w).2) j := by
          intro j hj
          have hge : ¬ j.val < 3 := fun hlt => hj ⟨j.val, hlt⟩ (Fin.ext rfl)
          simp only [fin6EquivPair3, Equiv.coe_fn_symm_mk, Equiv.coe_fn_mk, hge, ↓reduceDIte,
            gmpgBobEmb_apply]
          congr 1; apply Fin.ext; simp only; omega
        have hcomp : fin6EquivPair3.symm (a, (fin6EquivPair3 w).2) ∘ gmpgAliceEmb = a := by
          funext i; simp [fin6EquivPair3, i.isLt]
        rw [ite_eq_left hoff, hcomp]; rfl
      · intro b _ hb
        have hno : ¬ ∀ j : Fin 6, (∀ i : Fin 3, gmpgAliceEmb i ≠ j) →
            w j = fin6EquivPair3.symm (a, b) j := by
          intro hoff; apply hb; funext i
          have := hoff (gmpgBobEmb i) (fun k hk => by
            have hv := congrArg Fin.val hk
            simp only [gmpgAliceEmb_apply, gmpgBobEmb_apply] at hv
            omega)
          have hnot : ¬ (i.val + 3 < 3) := by omega
          simpa [fin6EquivPair3, hnot] using this.symm
        rw [ite_eq_right hno, zero_mul]
      · intro h; exact absurd (Finset.mem_univ _) h
    refine (Finset.sum_congr rfl fun w _ => congrArg _ (hstep1 w)).trans ?_
    rw [← Fintype.sum_equiv fin6EquivPair3.symm _ _ (fun _ => rfl), Fintype.sum_prod_type]
    rw [Finset.sum_eq_single (fin6EquivPair3 z).1]
    · simp_rw [Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun a _ => ?_
      refine Finset.sum_congr rfl fun b _ => ?_
      have hoff : ∀ j : Fin 6, (∀ i : Fin 3, gmpgBobEmb i ≠ j) →
          z j = fin6EquivPair3.symm ((fin6EquivPair3 z).1, b) j := by
        intro j hj
        have hlt : j.val < 3 := by
          by_contra hge
          exact hj ⟨j.val - 3, by omega⟩ (Fin.ext (by simp only [gmpgBobEmb_apply]; omega))
        simp [fin6EquivPair3, hlt]
      have hcomp : fin6EquivPair3.symm ((fin6EquivPair3 z).1, b) ∘ gmpgBobEmb = b := by
        funext i
        have hnot : ¬ (i.val + 3 < 3) := by omega
        simp only [Function.comp_apply, gmpgBobEmb_apply, fin6EquivPair3, Equiv.coe_fn_symm_mk,
          hnot, ↓reduceDIte, Nat.add_sub_cancel]
      have hfst : (fin6EquivPair3 (fin6EquivPair3.symm ((fin6EquivPair3 z).1, b))).1 =
          (fin6EquivPair3 z).1 := by rw [Equiv.apply_symm_apply]
      have hsnd : (fin6EquivPair3 (fin6EquivPair3.symm ((fin6EquivPair3 z).1, b))).2 = b := by
        rw [Equiv.apply_symm_apply]
      rw [ite_eq_left hoff, hcomp, hfst, hsnd]
      change (unitaryU (encodeEdge y) : Matrix _ _ ℂ) (fin6EquivPair3 z).2 b *
          ((unitaryU (encodeEdge x) : Matrix _ _ ℂ) (fin6EquivPair3 z).1 a *
            φ.ofLp (fin6EquivPair3.symm (a, b))) = _
      ring
    · intro a' _ ha'
      refine Finset.sum_eq_zero fun b _ => ?_
      have hno : ¬ ∀ j : Fin 6, (∀ i : Fin 3, gmpgBobEmb i ≠ j) →
          z j = fin6EquivPair3.symm (a', b) j := by
        intro hoff; apply ha'; funext i
        have := hoff (gmpgAliceEmb i) (fun k hk => by
          have hv := congrArg Fin.val hk
          simp only [gmpgAliceEmb_apply, gmpgBobEmb_apply] at hv
          omega)
        simpa [fin6EquivPair3, i.isLt] using this.symm
      rw [ite_eq_right hno, zero_mul]
    · intro h; exact absurd (Finset.mem_univ _) h
  rw [hU_apply]
  simp only [gmpgFinalState, Matrix.mulVec, dotProduct, Fintype.sum_prod_type, kroneckerMap_apply]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
  rw [hbell, Equiv.apply_symm_apply]

/-- **Proposition 4 (`\label{prop:gMPG}`, `main.tex:388-391`)**:
the measurement distribution of the quantum circuit `gmpgCircuit` (`Figure 3(a)`) started in
`|α, β⟩`, mapped to 4-bit hyperedge assignments via `complete4`, coincides identically with the
answer distribution of the observable strategy in Proposition 3 (`generalizedQuantumStrategy`). -/
theorem prop_gMPG (α β : Fin 3 → Bool) (x y : Fin 5) :
    (Cslib.Quantum.Circuit.measure (gmpgCircuit (encodeEdge x) (encodeEdge y))
      (fin6EquivPair3.symm (α, β))).map
        (fun q => (complete4 x (fin6EquivPair3 q).1, complete4 y (fin6EquivPair3 q).2)) =
      (generalizedQuantumStrategy α β).answers x y := by
  classical
  ext ⟨z, w⟩
  rw [PMF.map_apply, QuantumStrategy.answers_apply, ← QuantumStrategy.prob_eq, tsum_fintype,
    generalizedQuantumStrategy_prob_eq]
  split_ifs with hpar
  · let q₀ : Fin 6 → Bool := fin6EquivPair3.symm (fun i : Fin 3 => z i.castSucc,
      fun i : Fin 3 => w i.castSucc)
    have hcomp_z := complete4_of_xor4 x z hpar.1
    have hcomp_w := complete4_of_xor4 y w hpar.2
    rw [Finset.sum_eq_single q₀]
    · have hq0 : fin6EquivPair3 q₀ =
          (fun i : Fin 3 => z i.castSucc, fun i : Fin 3 => w i.castSucc) :=
        Equiv.apply_symm_apply _ _
      rw [ite_eq_left (by rw [hq0, hcomp_z, hcomp_w]), Cslib.Quantum.Circuit.measure_apply,
        gmpgCircuit_run_apply, hq0]
    · intro q _ hq
      rw [ite_eq_right]
      intro heq
      apply hq
      rw [Prod.mk.injEq] at heq
      apply fin6EquivPair3.injective
      rw [Equiv.apply_symm_apply]
      ext i
      · have h1 := (congrFun heq.1 i.castSucc).symm
        fin_cases i <;> exact h1
      · have h2 := (congrFun heq.2 i.castSucc).symm
        fin_cases i <;> exact h2
    · intro h; exact absurd (Finset.mem_univ q₀) h
  · rw [ENNReal.ofReal_zero]
    refine Finset.sum_eq_zero fun q _ => ?_
    rw [ite_eq_right]
    intro heq
    rw [Prod.mk.injEq] at heq
    exact hpar ⟨heq.1 ▸ xor4_complete4 x _, heq.2 ▸ xor4_complete4 y _⟩

end Papers.arxiv_2209_15188
