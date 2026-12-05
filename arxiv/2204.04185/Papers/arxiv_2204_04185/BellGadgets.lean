module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dhruv Devulapalli, Eddie Schoute, Aniruddha
   Bapat, Andrew M. Childs, Alexey V. Gorshkov, "Quantum Routing with Teleportation",
   arXiv:2204.04185, https://arxiv.org/abs/2204.04185, DOI:
   https://doi.org/10.1103/PhysRevResearch.6.033313. Original paper copyright (c) 2022 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2204_04185.QuantumLOCC

import CslibFrontier.Computability.Circuit.Quantum.GateMatrix
import CslibFrontier.Computability.Circuit.Quantum.Teleportation
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Bell-Pair Creation and Single-Hop Teleportation Gadgets

Formalizes the Bell-pair configuration invariant `bellConfigMatrix` and the two primitive quantum
gadgets needed to compile teleportation routing into adaptive `LOCCProtocol`s:
1. Edge Bell-pair creation `bellCreateUnitary = CNOT · (H ⊗ I)` using `Cslib.Quantum.Gate`.
2. Single-hop depth-0 teleportation `teleportHopLOCC` (4-outcome local Bell measurement and reset
   at Alice paired with Pauli correction `Z^{m₁} X^{m₂}` at Bob via
   `Cslib.Quantum.teleportCorrection`).

## Main definitions

* `Papers.arxiv_2204_04185.bellCreateUnitary`: 2-qubit unitary creating `|Φ⁺⟩` from `|0, 0⟩`.
* `Papers.arxiv_2204_04185.bellConfigMatrix`: amplitude matrix tracking data-qubit locations
  and active Bell pairs.
* `Papers.arxiv_2204_04185.teleportHopLOCC`: 4-outcome depth-0 local LOCC instrument for one
  teleportation hop.

## Main results

* `Papers.arxiv_2204_04185.bellCreateGate_mul_bellConfigMatrix`: applying `bellCreateUnitary` on
  an idle edge adds a Bell pair to `bellConfigMatrix`.
* `Papers.arxiv_2204_04185.teleportHop_mul_bellConfigMatrix`: one teleportation hop moves a data
  token across a Bell pair and resets the measured qubits to `|0⟩` for all 4 measurement outcomes.
-/

public section

namespace Papers.arxiv_2204_04185

open SimpleGraph Cslib.Quantum Cslib.Quantum.Gate
open scoped Matrix Kronecker

section BellConfig

variable {V : Type*} {a : ℕ}

/-- The 2-qubit Bell-pair creation unitary `CNOT · (H ⊗ I)` mapping `|0, 0⟩ ↦ |Φ⁺⟩`. -/
noncomputable def bellCreateUnitary : Matrix.unitaryGroup (Bool × Bool) ℂ :=
  ⟨cnotMatrix, cnotMatrix_mem_unitaryGroup⟩ *
    onFirst ⟨hadamardMatrix, hadamardMatrix_mem_unitaryGroup⟩

theorem bellCreateUnitary_apply_false_false (b₁ b₂ : Bool) :
    (bellCreateUnitary : Matrix (Bool × Bool) (Bool × Bool) ℂ) (b₁, b₂) (false, false) =
      if b₁ = b₂ then (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) else 0 := by
  have h1 : (bellCreateUnitary : Matrix (Bool × Bool) (Bool × Bool) ℂ) =
      cnotMatrix * (hadamardMatrix ⊗ₖ (1 : Matrix Bool Bool ℂ)) := by
    simp [bellCreateUnitary, Submonoid.coe_mul, coe_onFirst]
  rw [h1, Matrix.mul_apply]
  cases b₁ <;> cases b₂ <;>
    simp [Fintype.sum_prod_type, cnotMatrix_apply, Matrix.kroneckerMap_apply,
      hadamardMatrix, Matrix.one_apply]

/-- Amplitude matrix `|x⟩_data ↦ ⨂_v |x v⟩_{loc v} ⊗ ⨂_{p ∈ pairs} |Φ⁺⟩_p ⊗ |0⟩_{rest}`
tracking intermediate states of Bell-pair preparation and multi-hop teleportation. -/
noncomputable def bellConfigMatrix (loc : V → V × Fin (a + 1))
    (pairs : List ((V × Fin (a + 1)) × (V × Fin (a + 1)))) :
    Matrix (Reg V a) (V → Bool) ℂ :=
  Matrix.of fun y x ↦
    @ite ℂ ((∀ v : V, y (loc v).1 (loc v).2 = x v) ∧
       (∀ p ∈ pairs, y p.1.1 p.1.2 = y p.2.1 p.2.2) ∧
       (∀ s : V × Fin (a + 1), (∀ v, loc v ≠ s) →
         (∀ p ∈ pairs, p.1 ≠ s ∧ p.2 ≠ s) → y s.1 s.2 = false))
      (Classical.propDecidable _)
      ((((Real.sqrt 2)⁻¹ : ℝ) : ℂ) ^ pairs.length) 0

theorem bellConfigMatrix_apply (loc : V → V × Fin (a + 1))
    (pairs : List ((V × Fin (a + 1)) × (V × Fin (a + 1)))) (y : Reg V a) (x : V → Bool) :
    bellConfigMatrix loc pairs y x =
      @ite ℂ ((∀ v : V, y (loc v).1 (loc v).2 = x v) ∧
         (∀ p ∈ pairs, y p.1.1 p.1.2 = y p.2.1 p.2.2) ∧
         (∀ s : V × Fin (a + 1), (∀ v, loc v ≠ s) →
           (∀ p ∈ pairs, p.1 ≠ s ∧ p.2 ≠ s) → y s.1 s.2 = false))
        (Classical.propDecidable _)
        ((((Real.sqrt 2)⁻¹ : ℝ) : ℂ) ^ pairs.length) 0 := by
  rfl

theorem bellConfigMatrix_nil_zero [Fintype V] :
    bellConfigMatrix (V := V) (a := a) (fun v ↦ (v, 0)) [] = LOCCProtocol.embedZero V a := by
  ext y x
  rw [bellConfigMatrix_apply, LOCCProtocol.embedZero_apply]
  simp only [List.length_nil, pow_zero]
  have hiff :
      ((∀ v : V, y v 0 = x v) ∧
        (∀ p ∈ ([] : List ((V × Fin (a + 1)) × (V × Fin (a + 1)))),
          y p.1.1 p.1.2 = y p.2.1 p.2.2) ∧
        ∀ s : V × Fin (a + 1), (∀ v : V, (v, 0) ≠ s) →
          (∀ p ∈ ([] : List ((V × Fin (a + 1)) × (V × Fin (a + 1)))), p.1 ≠ s ∧ p.2 ≠ s) →
          y s.1 s.2 = false) ↔
      ((∀ v : V, y v 0 = x v) ∧ ∀ v : V, ∀ k : Fin a, y v k.succ = false) := by
    constructor
    · rintro ⟨h0, _, hrest⟩
      refine ⟨h0, fun v k ↦
        hrest (v, k.succ) (fun w hw ↦ Fin.succ_ne_zero k (congrArg Prod.snd hw).symm)
          (fun _ hp ↦ (List.not_mem_nil hp).elim)⟩
    · rintro ⟨h0, ha⟩
      refine ⟨h0, fun _ hp ↦ (List.not_mem_nil hp).elim, fun ⟨w, k⟩ hne _ ↦ ?_⟩
      cases k using Fin.cases with
      | zero => exact (hne w rfl).elim
      | succ j => exact ha w j
  split_ifs with h1 h2 h2
  · rfl
  · exact (h2 (hiff.mp h1)).elim
  · exact (h1 (hiff.mpr h2)).elim
  · rfl

theorem bellConfigMatrix_perm (loc : V → V × Fin (a + 1))
    {ps₁ ps₂ : List ((V × Fin (a + 1)) × (V × Fin (a + 1)))} (hperm : ps₁.Perm ps₂) :
    bellConfigMatrix loc ps₁ = bellConfigMatrix loc ps₂ := by
  ext y x
  rw [bellConfigMatrix_apply, bellConfigMatrix_apply, hperm.length_eq]
  have hiff : (∀ p ∈ ps₁, y p.1.1 p.1.2 = y p.2.1 p.2.2) ↔
      (∀ p ∈ ps₂, y p.1.1 p.1.2 = y p.2.1 p.2.2) :=
    ⟨fun h p hp ↦ h p (hperm.mem_iff.mpr hp), fun h p hp ↦ h p (hperm.mem_iff.mp hp)⟩
  have hiff2 :
      (∀ s, (∀ v, loc v ≠ s) → (∀ p ∈ ps₁, p.1 ≠ s ∧ p.2 ≠ s) → y s.1 s.2 = false) ↔
      (∀ s, (∀ v, loc v ≠ s) → (∀ p ∈ ps₂, p.1 ≠ s ∧ p.2 ≠ s) → y s.1 s.2 = false) := by
    constructor <;> intro h s hns hnp
    · exact h s hns fun p hp ↦ hnp p (hperm.mem_iff.mp hp)
    · exact h s hns fun p hp ↦ hnp p (hperm.mem_iff.mpr hp)
  split_ifs with h1 h2 h2
  · rfl
  · exact (h2 ⟨h1.1, hiff.mp h1.2.1, hiff2.mp h1.2.2⟩).elim
  · exact (h1 ⟨h2.1, hiff.mpr h2.2.1, hiff2.mpr h2.2.2⟩).elim
  · rfl

/-- Validity of a `bellConfigMatrix` state: `loc` is injective, all pair endpoints are pairwise
distinct and disjoint from `Set.range loc`. -/
def ValidBellConfig (loc : V → V × Fin (a + 1))
    (pairs : List ((V × Fin (a + 1)) × (V × Fin (a + 1)))) : Prop :=
  Function.Injective loc ∧
    (pairs.flatMap fun p ↦ [p.1, p.2]).Nodup ∧
    ∀ v : V, ∀ p ∈ pairs, loc v ≠ p.1 ∧ loc v ≠ p.2

theorem validBellConfig_iff (loc : V → V × Fin (a + 1))
    (pairs : List ((V × Fin (a + 1)) × (V × Fin (a + 1)))) :
    ValidBellConfig loc pairs ↔
      Function.Injective loc ∧
        (pairs.flatMap fun p ↦ [p.1, p.2]).Nodup ∧
        ∀ v : V, ∀ p ∈ pairs, loc v ≠ p.1 ∧ loc v ≠ p.2 := by
  rfl

end BellConfig

section BellGadgets

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} {a : ℕ}

/-- Local permutation transforms `bellConfigMatrix` by transporting `loc` and `pairs`. -/
theorem localPerm_mul_bellConfigMatrix (σ : V → Equiv.Perm (Fin (a + 1)))
    (loc : V → V × Fin (a + 1)) (pairs : List ((V × Fin (a + 1)) × (V × Fin (a + 1)))) :
    let f := SwapLayer.localSitePerm σ
    sitePermMatrix f * bellConfigMatrix loc pairs =
      bellConfigMatrix (fun v ↦ f (loc v)) (pairs.map fun p ↦ (f p.1, f p.2)) := by
  intro f
  ext y x
  rw [Matrix.mul_apply]
  let z₀ : Reg V a := fun v k ↦ y (f (v, k)).1 (f (v, k)).2
  rw [Finset.sum_eq_single z₀]
  · have hz₀ : sitePermMatrix f y z₀ = 1 := by
      rw [sitePermMatrix_apply]
      split_ifs with h
      · rfl
      · exact (h fun _ _ ↦ rfl).elim
    rw [hz₀, one_mul, bellConfigMatrix_apply, bellConfigMatrix_apply]
    simp only [List.length_map]
    have hiff :
        ((∀ v, z₀ (loc v).1 (loc v).2 = x v) ∧
         (∀ p ∈ pairs, z₀ p.1.1 p.1.2 = z₀ p.2.1 p.2.2) ∧
         (∀ s, (∀ v, loc v ≠ s) → (∀ p ∈ pairs, p.1 ≠ s ∧ p.2 ≠ s) → z₀ s.1 s.2 = false)) ↔
        ((∀ v, y (f (loc v)).1 (f (loc v)).2 = x v) ∧
         (∀ q ∈ pairs.map (fun p ↦ (f p.1, f p.2)), y q.1.1 q.1.2 = y q.2.1 q.2.2) ∧
         (∀ s, (∀ v, f (loc v) ≠ s) →
           (∀ q ∈ pairs.map (fun p ↦ (f p.1, f p.2)), q.1 ≠ s ∧ q.2 ≠ s) → y s.1 s.2 = false)) := by
      constructor
      · rintro ⟨h1, h2, h3⟩
        refine ⟨h1, ?_, ?_⟩
        · intro q hq
          rcases List.mem_map.mp hq with ⟨p, hp, rfl⟩
          exact h2 p hp
        · intro s hns hnp
          have h := h3 (f.symm s) (fun v hv ↦ hns v (by rw [hv, Equiv.apply_symm_apply]))
            (fun p hp ↦
              ⟨fun h1' ↦ (hnp _ (List.mem_map.mpr ⟨p, hp, rfl⟩)).1
                  (by rw [h1', Equiv.apply_symm_apply]),
               fun h2' ↦ (hnp _ (List.mem_map.mpr ⟨p, hp, rfl⟩)).2
                  (by rw [h2', Equiv.apply_symm_apply])⟩)
          simpa [z₀, Equiv.apply_symm_apply] using h
      · rintro ⟨h1, h2, h3⟩
        refine ⟨h1, fun p hp ↦ h2 _ (List.mem_map.mpr ⟨p, hp, rfl⟩), fun s hns hnp ↦ ?_⟩
        exact h3 (f s) (fun v hv ↦ hns v (f.injective hv)) (fun q hq ↦ by
          rcases List.mem_map.mp hq with ⟨p, hp, rfl⟩
          exact ⟨fun h1' ↦ (hnp p hp).1 (f.injective h1'),
            fun h2' ↦ (hnp p hp).2 (f.injective h2')⟩)
    split_ifs with h1 h2 h2
    · rfl
    · exact (h2 (hiff.mp h1)).elim
    · exact (h1 (hiff.mpr h2)).elim
    · rfl
  · intro z _ hz
    have hnot : ¬∀ v k, y (f (v, k)).1 (f (v, k)).2 = z v k :=
      fun h ↦ hz (funext fun v ↦ funext fun k ↦ (h v k).symm)
    rw [sitePermMatrix_apply]
    split_ifs
    exact zero_mul _
  · simp

/-- Applying `bellCreateUnitary` on an edge `(u, v)` whose data qubits `(u, 0)` and `(v, 0)` are
currently unused `|0⟩` sites adds `((u, 0), (v, 0))` to the Bell-pair list. -/
theorem bellCreateGate_mul_bellConfigMatrix {u v : V} (hadj : G.Adj u v)
    (loc : V → V × Fin (a + 1)) (pairs : List ((V × Fin (a + 1)) × (V × Fin (a + 1))))
    (hu_loc : ∀ w, loc w ≠ (u, 0)) (hv_loc : ∀ w, loc w ≠ (v, 0))
    (hu_pairs : ∀ p ∈ pairs, p.1 ≠ (u, 0) ∧ p.2 ≠ (u, 0))
    (hv_pairs : ∀ p ∈ pairs, p.1 ≠ (v, 0) ∧ p.2 ≠ (v, 0)) :
    ({ u := u, v := v, adj := hadj, gate := bellCreateUnitary } : EdgeGate G).toMatrix a *
        bellConfigMatrix loc pairs =
      bellConfigMatrix loc (((u, 0), (v, 0)) :: pairs) := by
  let g : EdgeGate G := ⟨u, v, hadj, bellCreateUnitary⟩
  ext y x
  rw [edgeGate_toMatrix_mul_apply]
  have hzero : ∀ p : Bool × Bool, p ∈ Finset.univ → p ≠ (false, false) →
      (g.gate : Matrix _ _ ℂ) (y u 0, y v 0) p *
        bellConfigMatrix loc pairs (updatePair g y p) x = 0 := by
    intro p _ hp
    have hnot : ¬(∀ s : V × Fin (a + 1), (∀ w, loc w ≠ s) →
        (∀ q ∈ pairs, q.1 ≠ s ∧ q.2 ≠ s) → updatePair g y p s.1 s.2 = false) := by
      intro hall
      apply hp
      have h1 := hall (u, 0) hu_loc hu_pairs
      have h2 := hall (v, 0) hv_loc hv_pairs
      rw [updatePair_u] at h1
      rw [updatePair_v] at h2
      exact Prod.ext h1 h2
    rw [bellConfigMatrix_apply]
    split_ifs with h
    · exact (hnot h.2.2).elim
    · exact mul_zero _
  rw [Finset.sum_eq_single (false, false) hzero (by simp)]
  have hgate : (g.gate : Matrix _ _ ℂ) (y u 0, y v 0) (false, false) =
      if y u 0 = y v 0 then (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) else 0 :=
    bellCreateUnitary_apply_false_false (y u 0) (y v 0)
  rw [hgate]
  have hother : ∀ s : V × Fin (a + 1), s ≠ (u, 0) → s ≠ (v, 0) →
      updatePair g y (false, false) s.1 s.2 = y s.1 s.2 := by
    intro ⟨w, k⟩ hsu hsv
    apply updatePair_other
    rintro ⟨rfl | rfl, rfl⟩
    · exact hsu rfl
    · exact hsv rfl
  rw [bellConfigMatrix_apply, bellConfigMatrix_apply]
  simp only [List.length_cons, pow_succ']
  have hcond_iff :
      ((∀ w, updatePair g y (false, false) (loc w).1 (loc w).2 = x w) ∧
       (∀ q ∈ pairs, updatePair g y (false, false) q.1.1 q.1.2 =
         updatePair g y (false, false) q.2.1 q.2.2) ∧
       (∀ s, (∀ w, loc w ≠ s) → (∀ q ∈ pairs, q.1 ≠ s ∧ q.2 ≠ s) →
         updatePair g y (false, false) s.1 s.2 = false)) ↔
      ((∀ w, y (loc w).1 (loc w).2 = x w) ∧
       (∀ q ∈ pairs, y q.1.1 q.1.2 = y q.2.1 q.2.2) ∧
       (∀ s, (∀ w, loc w ≠ s) →
         (∀ q ∈ (((u, 0), (v, 0)) :: pairs), q.1 ≠ s ∧ q.2 ≠ s) → y s.1 s.2 = false)) := by
    constructor
    · rintro ⟨h1, h2, h3⟩
      refine ⟨fun w ↦ ?_, fun q hq ↦ ?_, fun s hns hnp ↦ ?_⟩
      · rw [← hother (loc w) (hu_loc w) (hv_loc w)]; exact h1 w
      · rw [← hother q.1 (hu_pairs q hq).1 (hv_pairs q hq).1,
          ← hother q.2 (hu_pairs q hq).2 (hv_pairs q hq).2]
        exact h2 q hq
      · have hsu : s ≠ (u, 0) := (hnp _ List.mem_cons_self).1.symm
        have hsv : s ≠ (v, 0) := (hnp _ List.mem_cons_self).2.symm
        rw [← hother s hsu hsv]
        exact h3 s hns (fun q hq ↦ hnp q (List.mem_cons_of_mem _ hq))
    · rintro ⟨h1, h2, h3⟩
      refine ⟨fun w ↦ ?_, fun q hq ↦ ?_, fun s hns hnp ↦ ?_⟩
      · rw [hother (loc w) (hu_loc w) (hv_loc w)]; exact h1 w
      · rw [hother q.1 (hu_pairs q hq).1 (hv_pairs q hq).1,
          hother q.2 (hu_pairs q hq).2 (hv_pairs q hq).2]
        exact h2 q hq
      · by_cases hsu : s = (u, 0)
        · subst hsu; exact updatePair_u g y (false, false)
        · by_cases hsv : s = (v, 0)
          · subst hsv; exact updatePair_v g y (false, false)
          · rw [hother s hsu hsv]
            refine h3 s hns fun q hq ↦ ?_
            rcases List.mem_cons.mp hq with rfl | hq'
            · exact ⟨Ne.symm hsu, Ne.symm hsv⟩
            · exact hnp q hq'
  by_cases hyuv : y u 0 = y v 0
  · simp only [hyuv, ↓reduceIte]
    split_ifs with h1 h2 h2
    · rfl
    · exfalso
      have h1' := hcond_iff.mp h1
      apply h2
      refine ⟨h1'.1, fun q hq ↦ ?_, h1'.2.2⟩
      rcases List.mem_cons.mp hq with rfl | hq'
      · exact hyuv
      · exact h1'.2.1 q hq'
    · exfalso
      apply h1
      exact hcond_iff.mpr ⟨h2.1, fun q hq ↦ h2.2.1 q (List.mem_cons_of_mem _ hq), h2.2.2⟩
    · exact mul_zero _
  · simp only [hyuv, ↓reduceIte, zero_mul]
    split_ifs with h2
    · exact (hyuv (h2.2.1 ((u, 0), (v, 0)) List.mem_cons_self)).elim
    · rfl

/-- Alice's local Bell-measurement-and-reset Kraus matrix at a single vertex on distinct local slots
`(s₁, s₂)` for measurement outcome `(m₁, m₂) : Bool × Bool`. -/
noncomputable def aliceBellKraus (s₁ s₂ : Fin (a + 1)) (m₁ m₂ : Bool) :
    Matrix (LocalBasis a) (LocalBasis a) ℂ :=
  Matrix.of fun y x ↦
    if (∀ k : Fin (a + 1), k ≠ s₁ → k ≠ s₂ → y k = x k) ∧ y s₁ = false ∧ y s₂ = false then
      if x s₂ = (x s₁ ^^ m₂) then
        (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) * (if m₁ && x s₁ then -1 else 1)
      else 0
    else 0

/-- Bob's local Pauli teleportation correction `Z^{m₁} X^{m₂}` (`Cslib.Quantum.teleportCorrection`)
applied to local slot `t` at Bob's vertex. -/
noncomputable def bobCorrMatrix (t : Fin (a + 1)) (m₁ m₂ : Bool) :
    Matrix (LocalBasis a) (LocalBasis a) ℂ :=
  Matrix.of fun y x ↦
    if ∀ k : Fin (a + 1), k ≠ t → y k = x k then
      (teleportCorrection m₁ m₂ : Matrix Bool Bool ℂ) (y t) (x t)
    else 0

private theorem teleportCorrection_entry (m₁ m₂ b c : Bool) :
    (teleportCorrection m₁ m₂ : Matrix Bool Bool ℂ) b c =
      if c = (b ^^ m₂) then (if m₁ && b then -1 else 1) else 0 := by
  have hmv := teleportCorrection_mulVec m₁ m₂ (fun d ↦ if d = c then (1 : ℂ) else 0) b
  rw [Matrix.mulVec, dotProduct] at hmv
  simp only [Fintype.sum_bool] at hmv
  cases m₁ <;> cases m₂ <;> cases b <;> cases c <;>
    (simp only [Bool.bne_false, Bool.bne_true, bne_self_eq_false, Bool.not_false,
      Bool.and_true, Bool.and_false, Bool.and_self, Bool.false_eq_true, Bool.true_eq_false,
      ↓reduceIte, mul_one, mul_zero, zero_add, add_zero] at hmv ⊢; exact hmv)

private theorem bobCorrMatrix_conjTranspose_mul (t : Fin (a + 1)) (m₁ m₂ : Bool) :
    (bobCorrMatrix t m₁ m₂)ᴴ * bobCorrMatrix t m₁ m₂ = 1 := by
  ext y x
  rw [Matrix.mul_apply, Matrix.one_apply]
  let z0 : LocalBasis a := Function.update y t false
  let z1 : LocalBasis a := Function.update y t true
  have hzero : ∀ z : LocalBasis a, z ∈ Finset.univ → z ∉ ({z0, z1} : Finset (LocalBasis a)) →
      (bobCorrMatrix t m₁ m₂)ᴴ y z * bobCorrMatrix t m₁ m₂ z x = 0 := by
    intro z _ hz
    have hnot : ¬∀ k, k ≠ t → z k = y k := by
      intro hall
      apply hz
      cases hzt : z t
      · exact Finset.mem_insert_self _ _ |> fun h ↦ by
          convert h using 1
          funext k; by_cases hk : k = t
          · subst hk; simp [z0, hzt]
          · simp [z0, hk, hall k hk]
      · exact Finset.mem_insert_of_mem (Finset.mem_singleton_self _) |> fun h ↦ by
          convert h using 1
          funext k; by_cases hk : k = t
          · subst hk; simp [z1, hzt]
          · simp [z1, hk, hall k hk]
    simp only [Matrix.conjTranspose_apply, bobCorrMatrix, Matrix.of_apply]
    split_ifs <;> simp
  rw [← Finset.sum_subset (Finset.subset_univ {z0, z1}) hzero]
  have hne : z0 ≠ z1 := fun h ↦ by
    have := congrFun h t; simp [z0, z1] at this
  rw [Finset.sum_pair hne]
  by_cases hother : ∀ k, k ≠ t → y k = x k
  · have hz0y : ∀ k, k ≠ t → z0 k = y k := fun k hk ↦ by simp [z0, hk]
    have hz1y : ∀ k, k ≠ t → z1 k = y k := fun k hk ↦ by simp [z1, hk]
    have hz0x : ∀ k, k ≠ t → z0 k = x k := fun k hk ↦ (hz0y k hk).trans (hother k hk)
    have hz1x : ∀ k, k ≠ t → z1 k = x k := fun k hk ↦ (hz1y k hk).trans (hother k hk)
    have hz0t : z0 t = false := by simp [z0]
    have hz1t : z1 t = true := by simp [z1]
    simp only [Matrix.conjTranspose_apply, bobCorrMatrix, Matrix.of_apply]
    have hterm0 :
        star (if ∀ k, k ≠ t → z0 k = y k then
            (teleportCorrection m₁ m₂ : Matrix Bool Bool ℂ) (z0 t) (y t) else 0) *
          (if ∀ k, k ≠ t → z0 k = x k then
            (teleportCorrection m₁ m₂ : Matrix Bool Bool ℂ) (z0 t) (x t) else 0) =
        star ((teleportCorrection m₁ m₂ : Matrix Bool Bool ℂ) false (y t)) *
          (teleportCorrection m₁ m₂ : Matrix Bool Bool ℂ) false (x t) := by
      split_ifs; simp [hz0t]
    have hterm1 :
        star (if ∀ k, k ≠ t → z1 k = y k then
            (teleportCorrection m₁ m₂ : Matrix Bool Bool ℂ) (z1 t) (y t) else 0) *
          (if ∀ k, k ≠ t → z1 k = x k then
            (teleportCorrection m₁ m₂ : Matrix Bool Bool ℂ) (z1 t) (x t) else 0) =
        star ((teleportCorrection m₁ m₂ : Matrix Bool Bool ℂ) true (y t)) *
          (teleportCorrection m₁ m₂ : Matrix Bool Bool ℂ) true (x t) := by
      split_ifs; simp [hz1t]
    rw [hterm0, hterm1]
    have hmul :
        star ((teleportCorrection m₁ m₂ : Matrix Bool Bool ℂ) false (y t)) *
            (teleportCorrection m₁ m₂ : Matrix Bool Bool ℂ) false (x t) +
          star ((teleportCorrection m₁ m₂ : Matrix Bool Bool ℂ) true (y t)) *
            (teleportCorrection m₁ m₂ : Matrix Bool Bool ℂ) true (x t) =
          (star (teleportCorrection m₁ m₂ : Matrix Bool Bool ℂ) *
            (teleportCorrection m₁ m₂ : Matrix Bool Bool ℂ)) (y t) (x t) := by
      rw [Matrix.mul_apply, Fintype.sum_bool]
      simp [add_comm]
    rw [hmul, (teleportCorrection m₁ m₂).2.1, Matrix.one_apply]
    have hiff : y t = x t ↔ y = x :=
      ⟨fun ht ↦ funext fun k ↦ if hk : k = t then hk ▸ ht else hother k hk, fun h ↦ by rw [h]⟩
    split_ifs with h1 h2 h2
    · rfl
    · exact (h2 (hiff.mp h1)).elim
    · exact (h1 (hiff.mpr h2)).elim
    · rfl
  · have hyx : y ≠ x := fun h ↦ hother (fun _ _ ↦ by rw [h])
    have hnot0 : ¬∀ k, k ≠ t → z0 k = x k := fun h ↦ hother fun k hk ↦ by
      simpa [z0, hk] using h k hk
    have hnot1 : ¬∀ k, k ≠ t → z1 k = x k := fun h ↦ hother fun k hk ↦ by
      simpa [z1, hk] using h k hk
    simp only [Matrix.conjTranspose_apply, bobCorrMatrix, Matrix.of_apply, hyx, ↓reduceIte]
    split_ifs <;> simp

private theorem sum_aliceBellKraus_conjTranspose_mul {s₁ s₂ : Fin (a + 1)} (hs : s₁ ≠ s₂) :
    ∑ m : Bool × Bool, (aliceBellKraus s₁ s₂ m.1 m.2)ᴴ * aliceBellKraus s₁ s₂ m.1 m.2 = 1 := by
  ext y x
  simp only [Matrix.sum_apply, Matrix.mul_apply, Matrix.one_apply]
  have hterm : ∀ m : Bool × Bool,
      ∑ z : LocalBasis a,
        (aliceBellKraus s₁ s₂ m.1 m.2)ᴴ y z * aliceBellKraus s₁ s₂ m.1 m.2 z x =
      if (∀ k, k ≠ s₁ → k ≠ s₂ → y k = x k) ∧ y s₂ = (y s₁ ^^ m.2) ∧ x s₂ = (x s₁ ^^ m.2) then
        (1 / 2 : ℂ) * (if m.1 && y s₁ then -1 else 1) * (if m.1 && x s₁ then -1 else 1)
      else 0 := by
    intro ⟨m₁, m₂⟩
    let z₀ : LocalBasis a := Function.update (Function.update y s₁ false) s₂ false
    rw [Finset.sum_eq_single z₀]
    · have hz₀y : (∀ k, k ≠ s₁ → k ≠ s₂ → z₀ k = y k) ∧ z₀ s₁ = false ∧ z₀ s₂ = false :=
        ⟨fun k h1 h2 ↦ by simp [z₀, h1, h2], by simp [z₀, hs], by simp [z₀]⟩
      have hz₀x_iff :
          ((∀ k, k ≠ s₁ → k ≠ s₂ → z₀ k = x k) ∧ z₀ s₁ = false ∧ z₀ s₂ = false) ↔
          (∀ k, k ≠ s₁ → k ≠ s₂ → y k = x k) := by
        refine ⟨fun h k h1 h2 ↦ (hz₀y.1 k h1 h2).symm.trans (h.1 k h1 h2),
          fun h ↦ ⟨fun k h1 h2 ↦ (hz₀y.1 k h1 h2).trans (h k h1 h2), hz₀y.2⟩⟩
      simp only [Matrix.conjTranspose_apply, aliceBellKraus, Matrix.of_apply]
      have hsq : (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) * (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) = 1 / 2 := by
        rw [← Complex.ofReal_mul, ← mul_inv, Real.mul_self_sqrt (by norm_num)]
        norm_num
      have hsq' : (starRingEnd ℂ) (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) *
          (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) = 1 / 2 := by
        rw [Complex.conj_ofReal, hsq]
      by_cases hother : ∀ k, k ≠ s₁ → k ≠ s₂ → y k = x k
      · have hz₀x : (∀ k, k ≠ s₁ → k ≠ s₂ → z₀ k = x k) ∧ z₀ s₁ = false ∧ z₀ s₂ = false :=
          hz₀x_iff.mpr hother
        simp only [eq_true hz₀y, eq_true hz₀x, ↓reduceIte]
        by_cases hy2 : y s₂ = (y s₁ ^^ m₂)
        · by_cases hx2 : x s₂ = (x s₁ ^^ m₂)
          · simp only [eq_true hother, hy2, hx2, and_self, ↓reduceIte]
            have hsq2 : ((Real.sqrt 2 : ℂ)⁻¹) * ((Real.sqrt 2 : ℂ)⁻¹) = 2⁻¹ := by
              rw [← mul_inv, ← Complex.ofReal_mul, Real.mul_self_sqrt (by norm_num)]
              norm_num
            cases m₁ <;> cases y s₁ <;> cases x s₁ <;> simp [hsq2]
          · simp [hy2, hx2]
        · simp [hy2]
      · have hnotx : ¬((∀ k, k ≠ s₁ → k ≠ s₂ → z₀ k = x k) ∧ z₀ s₁ = false ∧ z₀ s₂ = false) :=
          fun h ↦ hother (hz₀x_iff.mp h)
        have hnotc : ¬((∀ k, k ≠ s₁ → k ≠ s₂ → y k = x k) ∧
            y s₂ = (y s₁ ^^ m₂) ∧ x s₂ = (x s₁ ^^ m₂)) :=
          fun h ↦ hother h.1
        simp only [eq_false hnotx, eq_false hnotc, ↓reduceIte, mul_zero]
    · intro z _ hz
      have hnot : ¬((∀ k, k ≠ s₁ → k ≠ s₂ → z k = y k) ∧ z s₁ = false ∧ z s₂ = false) := by
        intro ⟨h1, h2, h3⟩
        apply hz
        funext k
        by_cases hk2 : k = s₂
        · subst hk2; simp [z₀, h3]
        · by_cases hk1 : k = s₁
          · subst hk1; simp [z₀, hk2, h2]
          · simp [z₀, hk1, hk2, h1 k hk1 hk2]
      simp only [Matrix.conjTranspose_apply, aliceBellKraus, Matrix.of_apply]
      split_ifs <;> simp
    · simp
  simp_rw [hterm]
  by_cases hother : ∀ k, k ≠ s₁ → k ≠ s₂ → y k = x k
  · have hiff : (y s₁ = x s₁ ∧ y s₂ = x s₂) ↔ y = x := by
      constructor
      · rintro ⟨h1, h2⟩
        funext k
        by_cases hk1 : k = s₁
        · subst hk1; exact h1
        · by_cases hk2 : k = s₂
          · subst hk2; exact h2
          · exact hother k hk1 hk2
      · rintro rfl; exact ⟨rfl, rfl⟩
    have hsum_eq : ∀ m : Bool × Bool,
        (if (∀ k, k ≠ s₁ → k ≠ s₂ → y k = x k) ∧ y s₂ = (y s₁ ^^ m.2) ∧ x s₂ = (x s₁ ^^ m.2) then
          (1 / 2 : ℂ) * (if m.1 && y s₁ then -1 else 1) * (if m.1 && x s₁ then -1 else 1)
        else 0) =
        if y s₂ = (y s₁ ^^ m.2) ∧ x s₂ = (x s₁ ^^ m.2) then
          (1 / 2 : ℂ) * (if m.1 && y s₁ then -1 else 1) * (if m.1 && x s₁ then -1 else 1)
        else 0 := fun m ↦ by split_ifs <;> simp_all
    simp_rw [hsum_eq]
    by_cases h12 : y s₁ = x s₁ ∧ y s₂ = x s₂
    · have hyx : y = x := hiff.mp h12
      simp only [hyx, ↓reduceIte]
      cases hy1 : y s₁ <;> cases hy2 : y s₂ <;> cases hx1 : x s₁ <;> cases hx2 : x s₂
      all_goals
        simp only [Fintype.sum_prod_type, Fintype.sum_bool, hy1, hy2, hx1, hx2,
          Bool.bne_false, Bool.bne_true, bne_self_eq_false, Bool.not_false,
          Bool.and_true, Bool.and_false, Bool.false_eq_true, Bool.true_eq_false, ↓reduceIte,
          and_self, and_false, and_true] at h12 ⊢
      all_goals norm_num
    · have hyx : y ≠ x := fun h ↦ h12 (hiff.mpr h)
      simp only [hyx, ↓reduceIte]
      cases hy1 : y s₁ <;> cases hy2 : y s₂ <;> cases hx1 : x s₁ <;> cases hx2 : x s₂
      all_goals
        simp only [Fintype.sum_prod_type, Fintype.sum_bool, hy1, hy2, hx1, hx2,
          Bool.bne_false, Bool.bne_true, bne_self_eq_false, Bool.not_false,
          Bool.and_true, Bool.and_false, Bool.false_eq_true, Bool.true_eq_false, ↓reduceIte,
          and_self, and_false, and_true] at h12 ⊢
      all_goals first | exact (h12 trivial).elim | norm_num
  · have hyx : y ≠ x := fun h ↦ hother fun _ _ _ ↦ by rw [h]
    simp only [hyx, ↓reduceIte]
    refine Finset.sum_eq_zero fun m _ ↦ ?_
    rw [ite_eq_right_iff]
    intro h
    exact (hother h.1).elim

/-- One-hop depth-0 teleportation `LocalLOCC` (4 outcomes): Alice at vertex `x` performs a Bell
measurement + reset on `(s₁, s₂)`, and Bob at vertex `y` (`x ≠ y`) applies `Z^{m₁} X^{m₂}` on `t`.
-/
@[expose] noncomputable def teleportHopLOCC {x y : V} (hxy : x ≠ y)
    {s₁ s₂ : Fin (a + 1)} (hs : s₁ ≠ s₂) (t : Fin (a + 1)) : LocalLOCC V a where
  nOutcomes := 4
  kraus ω w :=
    let m : Bool × Bool := (ω.1 / 2 == 1, ω.1 % 2 == 1)
    if w = x then aliceBellKraus s₁ s₂ m.1 m.2
    else if w = y then bobCorrMatrix t m.1 m.2
    else 1
  complete := by
    let e4 : Fin 4 ≃ Bool × Bool :=
      { toFun := fun ω ↦ (ω.1 / 2 == 1, ω.1 % 2 == 1)
        invFun := fun m ↦ ⟨(if m.1 then 2 else 0) + (if m.2 then 1 else 0), by
          cases m.1 <;> cases m.2 <;> decide⟩
        left_inv := fun ω ↦ by fin_cases ω <;> rfl
        right_inv := fun ⟨b₁, b₂⟩ ↦ by cases b₁ <;> cases b₂ <;> rfl }
    have hreidx1 : ∀ ω : Fin 4, (ω.1 / 2 == 1) = (e4 ω).1 := fun _ ↦ rfl
    have hreidx2 : ∀ ω : Fin 4, (ω.1 % 2 == 1) = (e4 ω).2 := fun _ ↦ rfl
    simp_rw [hreidx1, hreidx2]
    rw [Equiv.sum_comp e4 (fun m : Bool × Bool ↦
      (vertexTensorMatrix (fun w ↦
        if w = x then aliceBellKraus s₁ s₂ m.1 m.2
        else if w = y then bobCorrMatrix t m.1 m.2
        else 1))ᴴ *
      vertexTensorMatrix (fun w ↦
        if w = x then aliceBellKraus s₁ s₂ m.1 m.2
        else if w = y then bobCorrMatrix t m.1 m.2
        else 1))]
    have hprod : ∀ m : Bool × Bool,
        (vertexTensorMatrix (fun w ↦
          if w = x then aliceBellKraus s₁ s₂ m.1 m.2
          else if w = y then bobCorrMatrix t m.1 m.2
          else 1))ᴴ *
        vertexTensorMatrix (fun w ↦
          if w = x then aliceBellKraus s₁ s₂ m.1 m.2
          else if w = y then bobCorrMatrix t m.1 m.2
          else 1) =
        vertexTensorMatrix (fun w ↦
          if w = x then (aliceBellKraus s₁ s₂ m.1 m.2)ᴴ * aliceBellKraus s₁ s₂ m.1 m.2
          else 1) := by
      intro m
      rw [vertexTensorMatrix_conjTranspose, vertexTensorMatrix_mul]
      congr 1
      funext w
      by_cases hwx : w = x
      · subst hwx; simp
      · by_cases hwy : w = y
        · subst hwy; simp [hxy.symm, bobCorrMatrix_conjTranspose_mul]
        · simp [hwx, hwy]
    simp_rw [hprod]
    ext r c
    rw [Matrix.sum_apply, Matrix.one_apply]
    have hsplit : ∀ m : Bool × Bool,
        vertexTensorMatrix (fun w ↦
          if w = x then (aliceBellKraus s₁ s₂ m.1 m.2)ᴴ * aliceBellKraus s₁ s₂ m.1 m.2
          else 1) r c =
        ((aliceBellKraus s₁ s₂ m.1 m.2)ᴴ * aliceBellKraus s₁ s₂ m.1 m.2) (r x) (c x) *
          (if ∀ w : V, w ≠ x → r w = c w then 1 else 0) := by
      intro m
      rw [vertexTensorMatrix_apply, ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ x)]
      simp only [↓reduceIte]
      congr 1
      by_cases hother : ∀ w : V, w ≠ x → r w = c w
      · simp only [eq_true hother, ↓reduceIte]
        refine Finset.prod_eq_one fun w hw ↦ ?_
        have hwx : w ≠ x := (Finset.mem_erase.mp hw).1
        simp only [hwx, ↓reduceIte]
        rw [hother w hwx]
        exact Matrix.one_apply_eq (c w)
      · simp only [eq_false hother, ↓reduceIte]
        push Not at hother
        rcases hother with ⟨w, hwx, hne⟩
        refine Finset.prod_eq_zero (Finset.mem_erase.mpr ⟨hwx, Finset.mem_univ w⟩) ?_
        simp only [hwx, ↓reduceIte]
        exact Matrix.one_apply_ne hne
    simp_rw [hsplit, ← Finset.sum_mul]
    have hsumA := congrFun (congrFun (sum_aliceBellKraus_conjTranspose_mul hs) (r x)) (c x)
    simp only [Matrix.sum_apply, Matrix.one_apply] at hsumA
    rw [hsumA]
    have hiff : (r x = c x ∧ ∀ w : V, w ≠ x → r w = c w) ↔ r = c :=
      ⟨fun ⟨hx, ho⟩ ↦ funext fun w ↦ if hw : w = x then hw ▸ hx else ho w hw,
        fun h ↦ by subst h; exact ⟨rfl, fun _ _ ↦ rfl⟩⟩
    split_ifs with h1 h2 h3 h3 h2 h3 h3
    · exact mul_one _
    · exact (h3 (hiff.mp ⟨h1, h2⟩)).elim
    · exact (h2 (hiff.mpr h3).2).elim
    · exact mul_zero _
    · exact (h1 (hiff.mpr h3).1).elim
    · exact zero_mul _
    · exact (h1 (hiff.mpr h3).1).elim
    · exact zero_mul _

/-- Soundness of one teleportation hop on `bellConfigMatrix`: moving data token `u₀` from
`loc u₀ = (vx, s₁)` across the Bell pair `((vx, s₂), (vy, t))` (`vx ≠ vy`, `s₁ ≠ s₂`) leaves
the token at `(vy, t)`, consumes that Bell pair, resets `(vx, s₁)` and `(vx, s₂)` to `|0⟩`, and
scales the amplitude by `1 / 2` for every outcome `ω : Fin 4` (using `teleportCorrection_mulVec`).
-/
theorem teleportHop_mul_bellConfigMatrix {vx vy : V} (hxy : vx ≠ vy)
    {s₁ s₂ : Fin (a + 1)} (hs : s₁ ≠ s₂) (t : Fin (a + 1))
    (u₀ : V) (loc : V → V × Fin (a + 1))
    (pairs : List ((V × Fin (a + 1)) × (V × Fin (a + 1))))
    (hloc_u₀ : loc u₀ = (vx, s₁))
    (hvalid : ValidBellConfig loc (((vx, s₂), (vy, t)) :: pairs))
    (ω : Fin 4) :
    vertexTensorMatrix ((teleportHopLOCC hxy hs t).kraus ω) *
        bellConfigMatrix loc (((vx, s₂), (vy, t)) :: pairs) =
      (1 / 2 : ℂ) • bellConfigMatrix (Function.update loc u₀ (vy, t)) pairs := by
  let m₁ : Bool := ω.1 / 2 == 1
  let m₂ : Bool := ω.1 % 2 == 1
  have hval := (validBellConfig_iff _ _).mp hvalid
  have hnd := hval.2.1
  simp only [List.flatMap_cons, List.cons_append, List.nil_append, List.nodup_cons, List.mem_cons,
    not_or] at hnd
  have hpairs_disj : ∀ p ∈ pairs, p.1 ≠ (vx, s₂) ∧ p.2 ≠ (vx, s₂) ∧
      p.1 ≠ (vy, t) ∧ p.2 ≠ (vy, t) := by
    intro p hp
    have h1 : (vx, s₂) ∉ pairs.flatMap fun q ↦ [q.1, q.2] := hnd.1.2
    have h2 : (vy, t) ∉ pairs.flatMap fun q ↦ [q.1, q.2] := hnd.2.1
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro h; apply h1; exact List.mem_flatMap.mpr ⟨p, hp, by simp [h]⟩
    · intro h; apply h1; exact List.mem_flatMap.mpr ⟨p, hp, by simp [h]⟩
    · intro h; apply h2; exact List.mem_flatMap.mpr ⟨p, hp, by simp [h]⟩
    · intro h; apply h2; exact List.mem_flatMap.mpr ⟨p, hp, by simp [h]⟩
  have hloc_disj : ∀ v : V, loc v ≠ (vx, s₂) ∧ loc v ≠ (vy, t) :=
    fun v ↦ hval.2.2 v _ List.mem_cons_self
  have hloc_ne_u₀ : ∀ v : V, v ≠ u₀ → loc v ≠ (vx, s₁) :=
    fun v hv h ↦ hv (hval.1 (h.trans hloc_u₀.symm))
  have hpairs_ne_s₁ : ∀ p ∈ pairs, p.1 ≠ (vx, s₁) ∧ p.2 ≠ (vx, s₁) := by
    intro p hp
    have := hval.2.2 u₀ p (List.mem_cons_of_mem _ hp)
    rw [hloc_u₀] at this
    exact ⟨this.1.symm, this.2.symm⟩
  ext y x
  rw [Matrix.mul_apply, Matrix.smul_apply, smul_eq_mul]
  let z₀ : Reg V a := fun w k ↦
    if w = vx ∧ k = s₁ then x u₀
    else if w = vx ∧ k = s₂ then x u₀ ^^ m₂
    else if w = vy ∧ k = t then y vy t ^^ m₂
    else y w k
  have hzero : ∀ z : Reg V a, z ∈ Finset.univ → z ≠ z₀ →
      vertexTensorMatrix ((teleportHopLOCC hxy hs t).kraus ω) y z *
        bellConfigMatrix loc (((vx, s₂), (vy, t)) :: pairs) z x = 0 := by
    intro z _ hz
    by_contra hnz
    have hK_nz : vertexTensorMatrix ((teleportHopLOCC hxy hs t).kraus ω) y z ≠ 0 :=
      left_ne_zero_of_mul hnz
    have hB_nz : bellConfigMatrix loc (((vx, s₂), (vy, t)) :: pairs) z x ≠ 0 :=
      right_ne_zero_of_mul hnz
    have hB_cond : (∀ v, z (loc v).1 (loc v).2 = x v) ∧
        (∀ p ∈ (((vx, s₂), (vy, t)) :: pairs), z p.1.1 p.1.2 = z p.2.1 p.2.2) := by
      rw [bellConfigMatrix_apply] at hB_nz
      split_ifs at hB_nz with hc
      · exact ⟨hc.1, hc.2.1⟩
      · exact (hB_nz rfl).elim
    have hK_all : ∀ w : V, (teleportHopLOCC hxy hs t).kraus ω w (y w) (z w) ≠ 0 := by
      intro w h0
      apply hK_nz
      rw [vertexTensorMatrix_apply]
      exact Finset.prod_eq_zero (Finset.mem_univ w) h0
    apply hz
    funext w k
    by_cases hwx : w = vx
    · rcases hwx with rfl
      have hAx := hK_all w
      have hAx' : aliceBellKraus s₁ s₂ m₁ m₂ (y w) (z w) ≠ 0 := by
        simpa [teleportHopLOCC, m₁, m₂] using hAx
      simp only [aliceBellKraus, Matrix.of_apply] at hAx'
      have ha : (∀ k : Fin (a + 1), k ≠ s₁ → k ≠ s₂ → y w k = z w k) ∧
          y w s₁ = false ∧ y w s₂ = false := by
        by_contra hc; simp only [eq_false hc, ↓reduceIte] at hAx'; exact hAx' rfl
      have hb : z w s₂ = (z w s₁ ^^ m₂) := by
        by_contra hc; simp only [eq_true ha, eq_false hc, ↓reduceIte] at hAx'; exact hAx' rfl
      by_cases hk1 : k = s₁
      · rcases hk1 with rfl
        have := hB_cond.1 u₀
        rw [hloc_u₀] at this
        simpa [z₀] using this
      · by_cases hk2 : k = s₂
        · rcases hk2 with rfl
          have hu := hB_cond.1 u₀
          rw [hloc_u₀] at hu
          simp [z₀, hk1, hb, hu]
        · simp [z₀, hk1, hk2, hxy, (ha.1 k hk1 hk2).symm]
    · by_cases hwy : w = vy
      · rcases hwy with rfl
        have hBy := hK_all w
        have hBy' : bobCorrMatrix t m₁ m₂ (y w) (z w) ≠ 0 := by
          simpa [teleportHopLOCC, hwx, m₁, m₂] using hBy
        simp only [bobCorrMatrix, Matrix.of_apply, teleportCorrection_entry] at hBy'
        have ha : ∀ k : Fin (a + 1), k ≠ t → y w k = z w k := by
          by_contra hc; simp only [eq_false hc, ↓reduceIte] at hBy'; exact hBy' rfl
        have hb : z w t = (y w t ^^ m₂) := by
          by_contra hc; simp only [eq_true ha, eq_false hc, ↓reduceIte] at hBy'; exact hBy' rfl
        by_cases hkt : k = t
        · rcases hkt with rfl
          simp [z₀, hwx, hb]
        · simp [z₀, hwx, hkt, (ha k hkt).symm]
      · have hOw := hK_all w
        have hOw' : (1 : Matrix (LocalBasis a) (LocalBasis a) ℂ) (y w) (z w) ≠ 0 := by
          simpa [teleportHopLOCC, hwx, hwy] using hOw
        simp only [Matrix.one_apply] at hOw'
        split_ifs at hOw' with heq
        · simp [z₀, hwx, hwy, heq]
        · exact (hOw' rfl).elim
  rw [Finset.sum_eq_single z₀ hzero (by simp)]
  have hz₀_other : ∀ s : V × Fin (a + 1),
      s ≠ (vx, s₁) → s ≠ (vx, s₂) → s ≠ (vy, t) → z₀ s.1 s.2 = y s.1 s.2 := by
    intro ⟨w, k⟩ h1 h2 h3
    have ha : ¬(w = vx ∧ k = s₁) := fun ⟨hw, hk⟩ ↦ h1 (Prod.ext hw hk)
    have hb : ¬(w = vx ∧ k = s₂) := fun ⟨hw, hk⟩ ↦ h2 (Prod.ext hw hk)
    have hc : ¬(w = vy ∧ k = t) := fun ⟨hw, hk⟩ ↦ h3 (Prod.ext hw hk)
    simp [z₀, ha, hb, hc]
  have hK_val :
      vertexTensorMatrix ((teleportHopLOCC hxy hs t).kraus ω) y z₀ =
        if y vx s₁ = false ∧ y vx s₂ = false then
          (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) * (if m₁ && x u₀ then -1 else 1) *
            (if m₁ && y vy t then -1 else 1)
        else 0 := by
    rw [vertexTensorMatrix_apply,
      ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ vx),
      ← Finset.mul_prod_erase (Finset.univ.erase vx) _
        (Finset.mem_erase.mpr ⟨hxy.symm, Finset.mem_univ vy⟩)]
    have hrest_prod :
        ∏ w ∈ (Finset.univ.erase vx).erase vy,
          (teleportHopLOCC hxy hs t).kraus ω w (y w) (z₀ w) = 1 := by
      refine Finset.prod_eq_one fun w hw ↦ ?_
      have hwy : w ≠ vy := (Finset.mem_erase.mp hw).1
      have hwx : w ≠ vx := (Finset.mem_erase.mp (Finset.mem_erase.mp hw).2).1
      have hzw : z₀ w = y w := funext fun k ↦ hz₀_other (w, k)
        (fun h ↦ hwx (congrArg Prod.fst h)) (fun h ↦ hwx (congrArg Prod.fst h))
        (fun h ↦ hwy (congrArg Prod.fst h))
      simp [teleportHopLOCC, hwx, hwy, hzw]
    rw [hrest_prod, mul_one]
    have hBob : (teleportHopLOCC hxy hs t).kraus ω vy (y vy) (z₀ vy) =
        if m₁ && y vy t then -1 else 1 := by
      have hk_other : ∀ k, k ≠ t → y vy k = z₀ vy k := fun k hk ↦
        (hz₀_other (vy, k) (fun h ↦ hxy (congrArg Prod.fst h).symm)
          (fun h ↦ hxy (congrArg Prod.fst h).symm) (fun h ↦ hk (congrArg Prod.snd h))).symm
      have hzt : z₀ vy t = (y vy t ^^ m₂) := by simp [z₀, Ne.symm hxy]
      have hvy : (teleportHopLOCC hxy hs t).kraus ω vy (y vy) (z₀ vy) =
          bobCorrMatrix t m₁ m₂ (y vy) (z₀ vy) := by
        simp [teleportHopLOCC, Ne.symm hxy, m₁, m₂]
      rw [hvy]
      simp only [bobCorrMatrix, Matrix.of_apply, teleportCorrection_entry, eq_true hk_other, hzt,
        ↓reduceIte]
    have hAlice : (teleportHopLOCC hxy hs t).kraus ω vx (y vx) (z₀ vx) =
        if y vx s₁ = false ∧ y vx s₂ = false then
          (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) * (if m₁ && x u₀ then -1 else 1)
        else 0 := by
      have hk_other : ∀ k, k ≠ s₁ → k ≠ s₂ → y vx k = z₀ vx k := fun k h1 h2 ↦
        (hz₀_other (vx, k) (fun h ↦ h1 (congrArg Prod.snd h))
          (fun h ↦ h2 (congrArg Prod.snd h)) (fun h ↦ hxy (congrArg Prod.fst h))).symm
      have hz1 : z₀ vx s₁ = x u₀ := by simp [z₀]
      have hz2 : z₀ vx s₂ = (x u₀ ^^ m₂) := by simp [z₀, hs.symm]
      have hvx : (teleportHopLOCC hxy hs t).kraus ω vx (y vx) (z₀ vx) =
          aliceBellKraus s₁ s₂ m₁ m₂ (y vx) (z₀ vx) := by
        simp [teleportHopLOCC, m₁, m₂]
      rw [hvx]
      simp only [aliceBellKraus, Matrix.of_apply, eq_true hk_other, hz1, hz2, true_and, ↓reduceIte]
    rw [hAlice, hBob]
    split_ifs <;> simp
  rw [hK_val]
  have hRHS_cond_iff :
      ((y vx s₁ = false ∧ y vx s₂ = false) ∧
       (∀ v, z₀ (loc v).1 (loc v).2 = x v) ∧
       (∀ p ∈ (((vx, s₂), (vy, t)) :: pairs), z₀ p.1.1 p.1.2 = z₀ p.2.1 p.2.2) ∧
       (∀ s, (∀ v, loc v ≠ s) →
         (∀ p ∈ (((vx, s₂), (vy, t)) :: pairs), p.1 ≠ s ∧ p.2 ≠ s) → z₀ s.1 s.2 = false)) ↔
      ((∀ v, y (Function.update loc u₀ (vy, t) v).1 (Function.update loc u₀ (vy, t) v).2 = x v) ∧
       (∀ p ∈ pairs, y p.1.1 p.1.2 = y p.2.1 p.2.2) ∧
       (∀ s, (∀ v, Function.update loc u₀ (vy, t) v ≠ s) →
         (∀ p ∈ pairs, p.1 ≠ s ∧ p.2 ≠ s) → y s.1 s.2 = false)) := by
    have hz_pair0 : z₀ vx s₂ = z₀ vy t ↔ y vy t = x u₀ := by
      have h1 : z₀ vx s₂ = (x u₀ ^^ m₂) := by simp [z₀, hs.symm]
      have h2 : z₀ vy t = (y vy t ^^ m₂) := by simp [z₀, Ne.symm hxy]
      rw [h1, h2]
      cases x u₀ <;> cases y vy t <;> cases m₂ <;> decide
    constructor
    · rintro ⟨⟨hy1, hy2⟩, h1, h2, h3⟩
      refine ⟨fun v ↦ ?_, fun p hp ↦ ?_, fun s hns hnp ↦ ?_⟩
      · by_cases hvu : v = u₀
        · subst hvu
          simp only [Function.update_self]
          exact hz_pair0.mp (h2 _ List.mem_cons_self)
        · simp only [Function.update_of_ne hvu]
          rw [← hz₀_other (loc v) (hloc_ne_u₀ v hvu) (hloc_disj v).1 (hloc_disj v).2]
          exact h1 v
      · have hpd := hpairs_disj p hp
        have hps1 := hpairs_ne_s₁ p hp
        rw [← hz₀_other p.1 hps1.1 hpd.1 hpd.2.2.1, ← hz₀_other p.2 hps1.2 hpd.2.1 hpd.2.2.2]
        exact h2 p (List.mem_cons_of_mem _ hp)
      · by_cases hs1 : s = (vx, s₁)
        · subst hs1; exact hy1
        · by_cases hs2 : s = (vx, s₂)
          · subst hs2; exact hy2
          · have hst : s ≠ (vy, t) := fun h ↦ hns u₀ (by simp [h])
            rw [← hz₀_other s hs1 hs2 hst]
            refine h3 s (fun v hv ↦ ?_) ?_
            · by_cases hvu : v = u₀
              · subst hvu; exact hs1 (hv.symm.trans hloc_u₀)
              · exact hns v (by simp [hvu, hv])
            · intro p hp
              rcases List.mem_cons.mp hp with rfl | hp'
              · exact ⟨Ne.symm hs2, Ne.symm hst⟩
              · exact hnp p hp'
    · rintro ⟨h1, h2, h3⟩
      have hy_vyt : y vy t = x u₀ := by simpa using h1 u₀
      have hy1 : y vx s₁ = false := by
        refine h3 (vx, s₁) (fun v hv ↦ ?_) hpairs_ne_s₁
        by_cases hvu : v = u₀
        · subst hvu; simp only [Function.update_self] at hv
          exact hxy (congrArg Prod.fst hv).symm
        · simp only [Function.update_of_ne hvu] at hv
          exact hloc_ne_u₀ v hvu hv
      have hy2 : y vx s₂ = false := by
        refine h3 (vx, s₂) (fun v hv ↦ ?_)
          (fun p hp ↦ ⟨(hpairs_disj p hp).1, (hpairs_disj p hp).2.1⟩)
        by_cases hvu : v = u₀
        · subst hvu; simp only [Function.update_self] at hv
          exact hxy (congrArg Prod.fst hv).symm
        · simp only [Function.update_of_ne hvu] at hv
          exact (hloc_disj v).1 hv
      refine ⟨⟨hy1, hy2⟩, fun v ↦ ?_, ?_, fun s hns hnp ↦ ?_⟩
      · by_cases hvu : v = u₀
        · subst hvu; rw [hloc_u₀]; simp [z₀]
        · rw [hz₀_other (loc v) (hloc_ne_u₀ v hvu) (hloc_disj v).1 (hloc_disj v).2]
          simpa [Function.update_of_ne hvu] using h1 v
      · intro p hp
        rcases List.mem_cons.mp hp with rfl | hp'
        · exact hz_pair0.mpr hy_vyt
        · have hpd := hpairs_disj p hp'
          have hps1 := hpairs_ne_s₁ p hp'
          rw [hz₀_other p.1 hps1.1 hpd.1 hpd.2.2.1, hz₀_other p.2 hps1.2 hpd.2.1 hpd.2.2.2]
          exact h2 p hp'
      · have hs1 : s ≠ (vx, s₁) := fun h ↦ hns u₀ (hloc_u₀.trans h.symm)
        have hs2 : s ≠ (vx, s₂) := (hnp _ List.mem_cons_self).1.symm
        have hst : s ≠ (vy, t) := (hnp _ List.mem_cons_self).2.symm
        rw [hz₀_other s hs1 hs2 hst]
        refine h3 s (fun v hv ↦ ?_) (fun p hp ↦ hnp p (List.mem_cons_of_mem _ hp))
        by_cases hvu : v = u₀
        · subst hvu; simp only [Function.update_self] at hv; exact hst hv.symm
        · simp only [Function.update_of_ne hvu] at hv; exact hns v hv
  rw [bellConfigMatrix_apply, bellConfigMatrix_apply]
  simp only [List.length_cons, pow_succ']
  by_cases h3 :
      (∀ v, y (Function.update loc u₀ (vy, t) v).1 (Function.update loc u₀ (vy, t) v).2 = x v) ∧
      (∀ p ∈ pairs, y p.1.1 p.1.2 = y p.2.1 p.2.2) ∧
      (∀ s, (∀ v, Function.update loc u₀ (vy, t) v ≠ s) →
        (∀ p ∈ pairs, p.1 ≠ s ∧ p.2 ≠ s) → y s.1 s.2 = false)
  · have h12 := hRHS_cond_iff.mpr h3
    simp only [eq_true h12.1, eq_true h12.2, eq_true h3, ↓reduceIte]
    have hy_vyt : y vy t = x u₀ := by simpa using h3.1 u₀
    rw [hy_vyt]
    have hsq : (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) * (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) = 1 / 2 := by
      rw [← Complex.ofReal_mul, ← mul_inv, Real.mul_self_sqrt (by norm_num)]
      norm_num
    have hsign : (if m₁ && x u₀ then (-1 : ℂ) else 1) * (if m₁ && x u₀ then -1 else 1) = 1 := by
      cases m₁ <;> cases x u₀ <;> norm_num
    calc (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) * (if m₁ && x u₀ then -1 else 1) *
            (if m₁ && x u₀ then -1 else 1) *
            ((((Real.sqrt 2)⁻¹ : ℝ) : ℂ) * (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) ^ pairs.length)
        = ((((Real.sqrt 2)⁻¹ : ℝ) : ℂ) * (((Real.sqrt 2)⁻¹ : ℝ) : ℂ)) *
            ((if m₁ && x u₀ then -1 else 1) * (if m₁ && x u₀ then -1 else 1)) *
            (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) ^ pairs.length := by ring
      _ = (1 / 2 : ℂ) * (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) ^ pairs.length := by rw [hsq, hsign, mul_one]
  · simp only [eq_false h3, ↓reduceIte, mul_zero]
    by_cases h1 : y vx s₁ = false ∧ y vx s₂ = false
    · have h2 : ¬((∀ v, z₀ (loc v).1 (loc v).2 = x v) ∧
          (∀ p ∈ (((vx, s₂), (vy, t)) :: pairs), z₀ p.1.1 p.1.2 = z₀ p.2.1 p.2.2) ∧
          (∀ s, (∀ v, loc v ≠ s) →
            (∀ p ∈ (((vx, s₂), (vy, t)) :: pairs), p.1 ≠ s ∧ p.2 ≠ s) → z₀ s.1 s.2 = false)) :=
        fun h2 ↦ h3 (hRHS_cond_iff.mp ⟨h1, h2⟩)
      simp only [eq_true h1, eq_false h2, ↓reduceIte, mul_zero]
    · simp only [eq_false h1, ↓reduceIte, zero_mul]

end BellGadgets

end Papers.arxiv_2204_04185
