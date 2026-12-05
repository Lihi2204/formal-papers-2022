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

public import Papers.arxiv_2204_04185.Defs

import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Quantum LOCC Matrix Algebra and Swap Compilation

Establishes unitarity of edge-gate layers, branch completeness for adaptive `LOCCProtocol`s,
clean-ancilla sequential composition, and exact-depth compilation of `SwapProtocol` into
`LOCCProtocol`.

## Main results

* `Papers.arxiv_2204_04185.LOCCProtocol.sum_branches_conjTranspose_mul`: branch completeness
  `∑ b ∈ P.branches, b.opᴴ * b.op = 1` for every adaptive `LOCCProtocol`.
* `Papers.arxiv_2204_04185.LOCCProtocol.exists_branch_nonzero`: every implementing LOCC protocol
  has a measurement branch with nonzero ancilla state.
* `Papers.arxiv_2204_04185.LOCCProtocol.ImplementsClean.append`: sequential composition of
  clean-ancilla adaptive LOCC protocols.
* `Papers.arxiv_2204_04185.SwapProtocol.toLOCC`: exact-depth compilation of swap routing into
  adaptive LOCC.
-/

public section

namespace Papers.arxiv_2204_04185

open SimpleGraph
open scoped Matrix

/-! ### 1. Matrix algebra for `vertexTensorMatrix`, `EdgeGate`, `GateLayer`, and `LocalLOCC` -/

section VertexTensor

variable {V : Type*} [Fintype V] {a : ℕ}

theorem vertexTensorMatrix_one :
    vertexTensorMatrix (V := V) (a := a) (fun _ ↦ 1) = 1 := by
  classical
  ext y x
  rw [vertexTensorMatrix_apply, Matrix.one_apply]
  by_cases h : y = x
  · subst h
    simp
  · simp only [h, ↓reduceIte]
    have ⟨v, hv⟩ : ∃ v, y v ≠ x v := by
      by_contra hall
      push Not at hall
      exact h (funext hall)
    exact Finset.prod_eq_zero (Finset.mem_univ v) (by simp [hv])

theorem vertexTensorMatrix_conjTranspose
    (K : V → Matrix (LocalBasis a) (LocalBasis a) ℂ) :
    (vertexTensorMatrix K)ᴴ = vertexTensorMatrix (fun v ↦ (K v)ᴴ) := by
  ext y x
  simp [Matrix.conjTranspose_apply, vertexTensorMatrix_apply]

theorem vertexTensorMatrix_mul [DecidableEq V]
    (K₁ K₂ : V → Matrix (LocalBasis a) (LocalBasis a) ℂ) :
    vertexTensorMatrix K₁ * vertexTensorMatrix K₂ =
      vertexTensorMatrix (fun v ↦ K₁ v * K₂ v) := by
  ext y x
  simp only [Matrix.mul_apply, vertexTensorMatrix_apply]
  trans ∑ z : Reg V a, ∏ v : V, K₁ v (y v) (z v) * K₂ v (z v) (x v)
  · refine Finset.sum_congr rfl fun z _ ↦ ?_
    rw [Finset.prod_mul_distrib]
  · exact (Fintype.prod_sum (fun v b ↦ K₁ v (y v) b * K₂ v b (x v))).symm

end VertexTensor

section UpdatePair

variable {V : Type*} [DecidableEq V] {G : SimpleGraph V} {a : ℕ}

/-- Update the two data qubits at `(g.u, 0)` and `(g.v, 0)` of a register state `x`. -/
def updatePair (g : EdgeGate G) (x : Reg V a) (p : Bool × Bool) : Reg V a :=
  fun w k ↦
    if w = g.u ∧ k = 0 then p.1
    else if w = g.v ∧ k = 0 then p.2
    else x w k

theorem updatePair_u (g : EdgeGate G) (x : Reg V a) (p : Bool × Bool) :
    updatePair g x p g.u 0 = p.1 := by
  simp [updatePair]

theorem updatePair_v (g : EdgeGate G) (x : Reg V a) (p : Bool × Bool) :
    updatePair g x p g.v 0 = p.2 := by
  have hne : g.v ≠ g.u := g.adj.ne.symm
  simp [updatePair, hne]

theorem updatePair_other (g : EdgeGate G) (x : Reg V a) (p : Bool × Bool)
    {w : V} {k : Fin (a + 1)} (h : ¬((w = g.u ∨ w = g.v) ∧ k = 0)) :
    updatePair g x p w k = x w k := by
  have h1 : ¬(w = g.u ∧ k = 0) := fun ⟨hu, hk⟩ ↦ h ⟨Or.inl hu, hk⟩
  have h2 : ¬(w = g.v ∧ k = 0) := fun ⟨hv, hk⟩ ↦ h ⟨Or.inr hv, hk⟩
  simp [updatePair, h1, h2]

theorem updatePair_self (g : EdgeGate G) (x : Reg V a) :
    updatePair g x (x g.u 0, x g.v 0) = x := by
  funext w k
  by_cases h1 : w = g.u ∧ k = 0
  · rcases h1 with ⟨rfl, rfl⟩; simp [updatePair]
  · by_cases h2 : w = g.v ∧ k = 0
    · rcases h2 with ⟨rfl, rfl⟩; simp [updatePair, g.adj.ne.symm]
    · simp [updatePair, h1, h2]

theorem updatePair_updatePair (g : EdgeGate G) (x : Reg V a) (p q : Bool × Bool) :
    updatePair g (updatePair g x p) q = updatePair g x q := by
  funext w k
  by_cases h1 : w = g.u ∧ k = 0
  · rcases h1 with ⟨rfl, rfl⟩; simp [updatePair]
  · by_cases h2 : w = g.v ∧ k = 0
    · rcases h2 with ⟨rfl, rfl⟩; simp [updatePair, g.adj.ne.symm]
    · simp [updatePair, h1, h2]

theorem updatePair_injective (g : EdgeGate G) (x : Reg V a) :
    Function.Injective (updatePair g x) := by
  intro p q h
  have h1 : p.1 = q.1 := by
    have := congrFun (congrFun h g.u) 0
    simpa [updatePair_u] using this
  have h2 : p.2 = q.2 := by
    have := congrFun (congrFun h g.v) 0
    simpa [updatePair_v] using this
  exact Prod.ext h1 h2

end UpdatePair

section MatrixAlgebra

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} {a : ℕ}

theorem edgeGate_toMatrix_mul_apply {ι : Type*} (g : EdgeGate G)
    (M : Matrix (Reg V a) ι ℂ) (y : Reg V a) (x : ι) :
    (g.toMatrix a * M) y x =
      ∑ p : Bool × Bool,
        (g.gate : Matrix (Bool × Bool) (Bool × Bool) ℂ) (y g.u 0, y g.v 0) p *
          M (updatePair g y p) x := by
  rw [Matrix.mul_apply]
  let S : Finset (Reg V a) := Finset.univ.image (updatePair g y)
  have hzero : ∀ z ∈ Finset.univ, z ∉ S → g.toMatrix a y z * M z x = 0 := by
    intro z _ hzS
    have hnot :
        ¬∀ w : V, ∀ k : Fin (a + 1), ¬((w = g.u ∨ w = g.v) ∧ k = 0) → y w k = z w k := by
      intro hall
      apply hzS
      rw [Finset.mem_image]
      refine ⟨(z g.u 0, z g.v 0), Finset.mem_univ _, ?_⟩
      funext w k
      by_cases h1 : w = g.u ∧ k = 0
      · rcases h1 with ⟨rfl, rfl⟩; simp [updatePair]
      · by_cases h2 : w = g.v ∧ k = 0
        · rcases h2 with ⟨rfl, rfl⟩; simp [updatePair, g.adj.ne.symm]
        · rw [updatePair_other]
          · exact hall w k (fun ⟨huv, hk⟩ ↦ by rcases huv with rfl | rfl <;> tauto)
          · intro ⟨huv, hk⟩; rcases huv with rfl | rfl <;> tauto
    rw [EdgeGate.toMatrix_apply]
    split_ifs
    exact zero_mul _
  rw [← Finset.sum_subset (Finset.subset_univ S) hzero]
  rw [Finset.sum_image (fun p _ q _ h ↦ updatePair_injective g y h)]
  refine Finset.sum_congr rfl fun p _ ↦ ?_
  have hcond : ∀ w : V, ∀ k : Fin (a + 1), ¬((w = g.u ∨ w = g.v) ∧ k = 0) →
      y w k = updatePair g y p w k := fun w k h ↦ (updatePair_other g y p h).symm
  rw [EdgeGate.toMatrix_apply]
  split_ifs
  rw [updatePair_u, updatePair_v]

theorem edgeGate_toMatrix_conjTranspose (g : EdgeGate G) :
    (g.toMatrix a)ᴴ =
      ({ u := g.u, v := g.v, adj := g.adj, gate := star g.gate } : EdgeGate G).toMatrix a := by
  ext y x
  rw [Matrix.conjTranspose_apply, EdgeGate.toMatrix_apply, EdgeGate.toMatrix_apply]
  split_ifs with h1 h2 h2
  · rfl
  · exact (h2 fun w k hk ↦ (h1 w k hk).symm).elim
  · exact (h1 fun w k hk ↦ (h2 w k hk).symm).elim
  · exact star_zero _

theorem edgeGate_toMatrix_conjTranspose_mul (g : EdgeGate G) :
    (g.toMatrix a)ᴴ * g.toMatrix a = 1 := by
  let gs : EdgeGate G := { u := g.u, v := g.v, adj := g.adj, gate := star g.gate }
  have hup : ∀ (y : Reg V a) (p : Bool × Bool), updatePair gs y p = updatePair g y p :=
    fun _ _ ↦ rfl
  rw [edgeGate_toMatrix_conjTranspose]
  ext y x
  change (gs.toMatrix a * g.toMatrix a) y x = (1 : Matrix (Reg V a) (Reg V a) ℂ) y x
  rw [edgeGate_toMatrix_mul_apply, Matrix.one_apply]
  simp_rw [hup]
  by_cases hother :
      ∀ w : V, ∀ k : Fin (a + 1), ¬((w = g.u ∨ w = g.v) ∧ k = 0) → y w k = x w k
  · have hterm : ∀ p : Bool × Bool,
        g.toMatrix a (updatePair g y p) x =
          (g.gate : Matrix (Bool × Bool) (Bool × Bool) ℂ) p (x g.u 0, x g.v 0) := by
      intro p
      have hcond : ∀ w : V, ∀ k : Fin (a + 1), ¬((w = g.u ∨ w = g.v) ∧ k = 0) →
          updatePair g y p w k = x w k := by
        intro w k hk
        rw [updatePair_other g y p hk]
        exact hother w k hk
      rw [EdgeGate.toMatrix_apply]
      split_ifs
      rw [updatePair_u, updatePair_v]
    simp_rw [hterm]
    have hmul :
        ∑ p : Bool × Bool,
          (gs.gate : Matrix (Bool × Bool) (Bool × Bool) ℂ) (y g.u 0, y g.v 0) p *
            (g.gate : Matrix (Bool × Bool) (Bool × Bool) ℂ) p (x g.u 0, x g.v 0) =
          (star (g.gate : Matrix (Bool × Bool) (Bool × Bool) ℂ) *
            (g.gate : Matrix (Bool × Bool) (Bool × Bool) ℂ))
            (y g.u 0, y g.v 0) (x g.u 0, x g.v 0) := by
      rw [Matrix.mul_apply]; rfl
    rw [hmul, g.gate.2.1, Matrix.one_apply]
    have heq : (y g.u 0, y g.v 0) = (x g.u 0, x g.v 0) ↔ y = x := by
      constructor
      · intro hp
        funext w k
        by_cases h1 : w = g.u ∧ k = 0
        · rcases h1 with ⟨rfl, rfl⟩; exact congrArg Prod.fst hp
        · by_cases h2 : w = g.v ∧ k = 0
          · rcases h2 with ⟨rfl, rfl⟩; exact congrArg Prod.snd hp
          · exact hother w k (fun ⟨huv, hk⟩ ↦ by rcases huv with rfl | rfl <;> tauto)
      · rintro rfl; rfl
    simp [heq]
  · have hyx : y ≠ x := by
      rintro rfl
      exact hother (fun _ _ _ ↦ rfl)
    simp only [hyx, ↓reduceIte]
    refine Finset.sum_eq_zero fun p _ ↦ ?_
    have hnot : ¬∀ w : V, ∀ k : Fin (a + 1), ¬((w = g.u ∨ w = g.v) ∧ k = 0) →
        updatePair g y p w k = x w k := by
      intro hall
      apply hother
      intro w k hk
      rw [← updatePair_other g y p hk]
      exact hall w k hk
    rw [EdgeGate.toMatrix_apply]
    split_ifs
    exact mul_zero _

theorem gateLayer_toMatrix_conjTranspose_mul (L : GateLayer G) :
    (L.toMatrix a)ᴴ * L.toMatrix a = 1 := by
  rw [GateLayer.toMatrix_eq_foldl]
  suffices h : ∀ (gs : List (EdgeGate G)) (U : Matrix (Reg V a) (Reg V a) ℂ),
      Uᴴ * U = 1 →
      (gs.foldl (fun acc g ↦ g.toMatrix a * acc) U)ᴴ *
        gs.foldl (fun acc g ↦ g.toMatrix a * acc) U = 1 by
    exact h L.gates 1 (by simp)
  intro gs
  induction gs with
  | nil => intro U hU; exact hU
  | cons g tl ih =>
    intro U hU
    apply ih
    calc (g.toMatrix a * U)ᴴ * (g.toMatrix a * U)
        = Uᴴ * ((g.toMatrix a)ᴴ * g.toMatrix a) * U := by
            rw [Matrix.conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc (g.toMatrix a)ᴴ,
              ← Matrix.mul_assoc Uᴴ]
      _ = Uᴴ * 1 * U := by rw [edgeGate_toMatrix_conjTranspose_mul]
      _ = 1 := by rw [Matrix.mul_one, hU]

private theorem list_sum_flatMap {α β : Type*} [AddCommMonoid β] (l : List α) (f : α → List β) :
    (l.flatMap f).sum = (l.map fun x ↦ (f x).sum).sum := by
  induction l with
  | nil => rfl
  | cons x tl ih => simp [List.flatMap_cons, List.sum_append, ih]

/-- Branch completeness: for every adaptive LOCC protocol `P`, `∑ b ∈ P.branches, b.opᴴ * b.op = 1`.
-/
theorem LOCCProtocol.sum_branches_conjTranspose_mul {d : ℕ} (P : LOCCProtocol G a d) :
    (P.branches.map fun b ↦ b.opᴴ * b.op).sum = 1 := by
  induction P with
  | base loc =>
    rw [LOCCProtocol.branches_base]
    simp only [List.map_map, Function.comp_def]
    rw [← Fin.sum_univ_def]
    exact loc.complete
  | step loc layer next ih =>
    rw [LOCCProtocol.branches_step, List.map_flatMap, list_sum_flatMap]
    simp only [List.map_map, Function.comp_def]
    rw [← Fin.sum_univ_def]
    have hinner : ∀ ω : Fin loc.nOutcomes,
        ((next ω).branches.map fun b ↦
          (b.op * (layer ω).toMatrix a * vertexTensorMatrix (loc.kraus ω))ᴴ *
            (b.op * (layer ω).toMatrix a * vertexTensorMatrix (loc.kraus ω))).sum =
          (vertexTensorMatrix (loc.kraus ω))ᴴ * vertexTensorMatrix (loc.kraus ω) := by
      intro ω
      let U := (layer ω).toMatrix a
      let K := vertexTensorMatrix (loc.kraus ω)
      have hterm : ∀ b : LOCCBranch G a,
          (b.op * U * K)ᴴ * (b.op * U * K) = Kᴴ * (Uᴴ * (b.opᴴ * b.op) * U) * K := by
        intro b
        simp only [Matrix.conjTranspose_mul, Matrix.mul_assoc]
      have hmap : ((next ω).branches.map fun b ↦ (b.op * U * K)ᴴ * (b.op * U * K)).sum =
          Kᴴ * (Uᴴ * ((next ω).branches.map fun b ↦ b.opᴴ * b.op).sum * U) * K := by
        induction (next ω).branches with
        | nil => simp
        | cons b tl ihl =>
          rw [List.map_cons, List.sum_cons, List.map_cons, List.sum_cons, ihl, hterm]
          simp only [Matrix.mul_add, Matrix.add_mul]
      rw [hmap, ih ω, Matrix.mul_one, gateLayer_toMatrix_conjTranspose_mul, Matrix.mul_one]
    simp_rw [hinner]
    exact loc.complete

theorem LOCCProtocol.embedZero_conjTranspose_mul :
    (LOCCProtocol.embedZero V a)ᴴ * LOCCProtocol.embedZero V a = 1 := by
  ext y x
  rw [Matrix.mul_apply, Matrix.one_apply]
  let r₀ : Reg V a := fun v k ↦ if k = 0 then x v else false
  have hzero : ∀ z : Reg V a, z ∈ Finset.univ → z ≠ r₀ →
      (LOCCProtocol.embedZero V a)ᴴ y z * LOCCProtocol.embedZero V a z x = 0 := by
    intro z _ hz
    have hnot : ¬((∀ v : V, z v 0 = x v) ∧ (∀ v : V, ∀ k : Fin a, z v k.succ = false)) := by
      intro ⟨h0, ha⟩
      apply hz
      funext v k
      refine Fin.cases ?_ ?_ k
      · simp [r₀, h0 v]
      · intro j; simp [r₀, ha v j]
    rw [LOCCProtocol.embedZero_apply]
    split_ifs
    exact mul_zero _
  rw [Finset.sum_eq_single r₀ hzero (by simp)]
  have hr₀ : (∀ v : V, r₀ v 0 = x v) ∧ (∀ v : V, ∀ k : Fin a, r₀ v k.succ = false) :=
    ⟨fun v ↦ by simp [r₀], fun v k ↦ by simp [r₀]⟩
  have hiff : ((∀ v : V, r₀ v 0 = y v) ∧ (∀ v : V, ∀ k : Fin a, r₀ v k.succ = false)) ↔
      y = x := by
    constructor
    · intro ⟨h0, _⟩
      funext v
      have := h0 v
      simpa [r₀] using this.symm
    · rintro rfl
      exact hr₀
  rw [Matrix.conjTranspose_apply, LOCCProtocol.embedZero_apply, LOCCProtocol.embedZero_apply]
  split_ifs with h1 h3 h3
  · simp
  · exact (h3 (hiff.mp h1)).elim
  · exact (h1 (hiff.mpr h3)).elim
  · simp

/-- Every implementing `LOCCProtocol` has a measurement branch with a nonzero ancilla state `φ`. -/
theorem LOCCProtocol.exists_branch_nonzero {d : ℕ} {P : LOCCProtocol G a d} {π : Equiv.Perm V}
    (hP : P.Implements π) :
    ∃ b ∈ P.branches, ∃ φ : (V → Fin a → Bool) → ℂ,
      (∃ z₀, φ z₀ ≠ 0) ∧
      ∀ (y : Reg V a) (x : V → Bool),
        (b.op * embedZero V a) y x =
          permMatrix π (fun v ↦ y v 0) x * φ (fun v k ↦ y v k.succ) := by
  have hsum :
      (P.branches.map fun b ↦ (b.op * embedZero V a)ᴴ * (b.op * embedZero V a)).sum = 1 := by
    have hpull :
        (P.branches.map fun b ↦ (b.op * embedZero V a)ᴴ * (b.op * embedZero V a)).sum =
          (embedZero V a)ᴴ * (P.branches.map fun b ↦ b.opᴴ * b.op).sum * embedZero V a := by
      induction P.branches with
      | nil => simp
      | cons b tl ih =>
        rw [List.map_cons, List.sum_cons, List.map_cons, List.sum_cons, ih]
        simp only [Matrix.conjTranspose_mul, Matrix.mul_assoc, Matrix.mul_add, Matrix.add_mul]
    rw [hpull, sum_branches_conjTranspose_mul, Matrix.mul_one, embedZero_conjTranspose_mul]
  have hne : ∃ b ∈ P.branches, b.op * embedZero V a ≠ 0 := by
    by_contra hall
    push Not at hall
    have h0 :
        (P.branches.map fun b ↦ (b.op * embedZero V a)ᴴ * (b.op * embedZero V a)).sum = 0 := by
      apply List.sum_eq_zero
      intro M hM
      rw [List.mem_map] at hM
      rcases hM with ⟨b, hb, rfl⟩
      simp [hall b hb]
    rw [h0] at hsum
    have h01 : (0 : ℂ) = 1 := by
      have := congrFun (congrFun hsum (fun _ ↦ false)) (fun _ ↦ false)
      simp at this
    norm_num at h01
  rcases hne with ⟨b, hb, hbnz⟩
  obtain ⟨φ, hφ⟩ := (LOCCProtocol.implements_iff P π).mp hP b hb
  refine ⟨b, hb, φ, ?_, hφ⟩
  by_contra hφ0
  push Not at hφ0
  apply hbnz
  ext y x
  rw [hφ y x, hφ0 _, mul_zero, Matrix.zero_apply]

end MatrixAlgebra

/-! ### 2. Clean-ancilla `LOCCProtocol` composition and `LocalLOCC` combinators -/

section LOCCCombinators

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} {a : ℕ}

/-- A stronger implementation condition: every measurement branch leaves all ancillas cleanly in
`|0⟩` (up to a branch-dependent scalar `c_b`). Composes directly under sequential protocol
concatenation. -/
def LOCCProtocol.ImplementsClean {d : ℕ} (P : LOCCProtocol G a d) (π : Equiv.Perm V) : Prop :=
  ∀ b ∈ P.branches, ∃ c : ℂ,
    ∀ (y : Reg V a) (x : V → Bool),
      (b.op * LOCCProtocol.embedZero V a) y x =
        c * (LOCCProtocol.permMatrix π (fun v ↦ y v 0) x *
          if ∀ v : V, ∀ k : Fin a, y v k.succ = false then 1 else 0)

theorem LOCCProtocol.implementsClean_iff {d : ℕ} (P : LOCCProtocol G a d) (π : Equiv.Perm V) :
    P.ImplementsClean π ↔
      ∀ b ∈ P.branches, ∃ c : ℂ,
        ∀ (y : Reg V a) (x : V → Bool),
          (b.op * LOCCProtocol.embedZero V a) y x =
            c * (LOCCProtocol.permMatrix π (fun v ↦ y v 0) x *
              if ∀ v : V, ∀ k : Fin a, y v k.succ = false then 1 else 0) := by
  rfl

theorem LOCCProtocol.ImplementsClean.toImplements {d : ℕ} {P : LOCCProtocol G a d}
    {π : Equiv.Perm V} (h : P.ImplementsClean π) : P.Implements π := by
  rw [LOCCProtocol.implements_iff]
  intro b hb
  rcases h b hb with ⟨c, hc⟩
  refine ⟨fun z ↦ c * (if ∀ v : V, ∀ k : Fin a, z v k = false then 1 else 0), fun y x ↦ ?_⟩
  rw [hc y x]
  ring

/-- Deterministic 1-outcome local unitary `LocalLOCC`. -/
@[expose] def LocalLOCC.ofUnitary
    (U : V → Matrix.unitaryGroup (LocalBasis a) ℂ) : LocalLOCC V a where
  nOutcomes := 1
  kraus _ v := (U v : Matrix (LocalBasis a) (LocalBasis a) ℂ)
  complete := by
    have h1 : ∀ v : V,
        (U v : Matrix (LocalBasis a) (LocalBasis a) ℂ)ᴴ *
          (U v : Matrix (LocalBasis a) (LocalBasis a) ℂ) = 1 := fun v ↦ (U v).2.1
    simp only [Fin.sum_univ_one, vertexTensorMatrix_conjTranspose, vertexTensorMatrix_mul, h1,
      vertexTensorMatrix_one]

@[simp]
theorem LocalLOCC.ofUnitary_kraus (U : V → Matrix.unitaryGroup (LocalBasis a) ℂ)
    (ω : Fin (LocalLOCC.ofUnitary U).nOutcomes) (v : V) :
    (LocalLOCC.ofUnitary U).kraus ω v = (U v : Matrix (LocalBasis a) (LocalBasis a) ℂ) := by
  rfl

end LOCCCombinators

/-- Identity depth-0 `LocalLOCC`. -/
@[expose] def LocalLOCC.id (V : Type*) [Fintype V] [DecidableEq V] (a : ℕ) : LocalLOCC V a :=
  LocalLOCC.ofUnitary (fun _ ↦ 1)

section LOCCCombinators

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} {a : ℕ}

@[simp]
theorem LocalLOCC.id_kraus (ω : Fin (LocalLOCC.id V a).nOutcomes) (v : V) :
    (LocalLOCC.id V a).kraus ω v = 1 := by
  rfl

/-- Sequential composition of two `LocalLOCC` instruments (`L₁` first, then `L₂`). -/
@[expose] def LocalLOCC.comp (L₁ L₂ : LocalLOCC V a) : LocalLOCC V a where
  nOutcomes := L₁.nOutcomes * L₂.nOutcomes
  kraus ω v :=
    let p := finProdFinEquiv.symm ω
    L₂.kraus p.2 v * L₁.kraus p.1 v
  complete := by
    let f : Fin L₁.nOutcomes × Fin L₂.nOutcomes → Matrix (Reg V a) (Reg V a) ℂ := fun p ↦
      (vertexTensorMatrix (fun v ↦ L₂.kraus p.2 v * L₁.kraus p.1 v))ᴴ *
        vertexTensorMatrix (fun v ↦ L₂.kraus p.2 v * L₁.kraus p.1 v)
    have hsum : ∑ ω : Fin (L₁.nOutcomes * L₂.nOutcomes), f (finProdFinEquiv.symm ω) =
        ∑ p : Fin L₁.nOutcomes × Fin L₂.nOutcomes, f p :=
      Equiv.sum_comp finProdFinEquiv.symm f
    change ∑ ω : Fin (L₁.nOutcomes * L₂.nOutcomes), f (finProdFinEquiv.symm ω) = 1
    rw [hsum, Fintype.sum_prod_type]
    have hinner : ∀ ω₁ : Fin L₁.nOutcomes,
        ∑ ω₂ : Fin L₂.nOutcomes, f (ω₁, ω₂) =
          (vertexTensorMatrix (L₁.kraus ω₁))ᴴ * vertexTensorMatrix (L₁.kraus ω₁) := by
      intro ω₁
      have hrew : ∀ ω₂ : Fin L₂.nOutcomes,
          f (ω₁, ω₂) =
            (vertexTensorMatrix (L₁.kraus ω₁))ᴴ *
              ((vertexTensorMatrix (L₂.kraus ω₂))ᴴ * vertexTensorMatrix (L₂.kraus ω₂)) *
              vertexTensorMatrix (L₁.kraus ω₁) := by
        intro ω₂
        simp only [f]
        rw [← vertexTensorMatrix_mul, Matrix.conjTranspose_mul, Matrix.mul_assoc,
          ← Matrix.mul_assoc (vertexTensorMatrix (L₂.kraus ω₂))ᴴ,
          ← Matrix.mul_assoc (vertexTensorMatrix (L₁.kraus ω₁))ᴴ]
      simp_rw [hrew, ← Finset.sum_mul, ← Finset.mul_sum, L₂.complete, Matrix.mul_one]
    simp_rw [hinner]
    exact L₁.complete

theorem LocalLOCC.comp_kraus (L₁ L₂ : LocalLOCC V a)
    (ω : Fin (L₁.nOutcomes * L₂.nOutcomes)) (v : V) :
    (L₁.comp L₂).kraus ω v =
      L₂.kraus (finProdFinEquiv.symm ω).2 v * L₁.kraus (finProdFinEquiv.symm ω).1 v := by
  rfl

/-- Pre-compose an `LOCCProtocol` with a depth-0 `LocalLOCC` instrument (no depth increase). -/
def LOCCProtocol.preComp {d : ℕ} (L₀ : LocalLOCC V a) : LOCCProtocol G a d → LOCCProtocol G a d
  | .base loc => .base (L₀.comp loc)
  | .step loc layer next =>
    .step (L₀.comp loc)
      (fun ω ↦ layer (finProdFinEquiv.symm ω).2)
      (fun ω ↦ next (finProdFinEquiv.symm ω).2)

/-- Transport an `LOCCProtocol` across a depth equality without altering its branches. -/
def LOCCProtocol.castDepth {d₁ d₂ : ℕ} (h : d₁ = d₂) (P : LOCCProtocol G a d₁) :
    LOCCProtocol G a d₂ :=
  h ▸ P

theorem LOCCProtocol.branches_castDepth {d₁ d₂ : ℕ} (h : d₁ = d₂) (P : LOCCProtocol G a d₁) :
    (P.castDepth h).branches = P.branches := by
  subst h; rfl

/-- Sequential composition of two adaptive `LOCCProtocol`s (`P₁` first, then `P₂`), adding depths.
-/
def LOCCProtocol.append {d₁ d₂ : ℕ} :
    LOCCProtocol G a d₁ → LOCCProtocol G a d₂ → LOCCProtocol G a (d₁ + d₂)
  | .base loc, P₂ => (P₂.preComp loc).castDepth (Nat.zero_add _).symm
  | .step loc layer next, P₂ =>
    (LOCCProtocol.step loc layer (fun ω ↦ (next ω).append P₂)).castDepth (Nat.succ_add _ _).symm

theorem LOCCProtocol.mem_branches_preComp {d : ℕ} (L₀ : LocalLOCC V a)
    (P : LOCCProtocol G a d) {b : LOCCBranch G a} (hb : b ∈ (P.preComp L₀).branches) :
    ∃ (ω₀ : Fin L₀.nOutcomes) (b' : LOCCBranch G a), b' ∈ P.branches ∧
      b.op = b'.op * vertexTensorMatrix (L₀.kraus ω₀) := by
  cases P with
  | base loc =>
    rw [preComp, branches_base, List.mem_map] at hb
    rcases hb with ⟨ω, _, rfl⟩
    let p : Fin L₀.nOutcomes × Fin loc.nOutcomes := finProdFinEquiv.symm ω
    refine ⟨p.1, ⟨[], vertexTensorMatrix (loc.kraus p.2)⟩, ?_, ?_⟩
    · rw [branches_base]
      exact List.mem_map.mpr ⟨p.2, List.mem_finRange _, rfl⟩
    · exact (vertexTensorMatrix_mul _ _).symm
  | step loc layer next =>
    rw [preComp, branches_step, List.mem_flatMap] at hb
    rcases hb with ⟨ω, _, hb'⟩
    rw [List.mem_map] at hb'
    rcases hb' with ⟨b', hb', rfl⟩
    let p : Fin L₀.nOutcomes × Fin loc.nOutcomes := finProdFinEquiv.symm ω
    refine ⟨p.1, ⟨layer p.2 :: b'.layers,
        b'.op * (layer p.2).toMatrix a * vertexTensorMatrix (loc.kraus p.2)⟩, ?_, ?_⟩
    · rw [branches_step]
      exact List.mem_flatMap.mpr ⟨p.2, List.mem_finRange _, List.mem_map.mpr ⟨b', hb', rfl⟩⟩
    · change b'.op * (layer p.2).toMatrix a *
          vertexTensorMatrix (fun v ↦ loc.kraus p.2 v * L₀.kraus p.1 v) =
        b'.op * (layer p.2).toMatrix a * vertexTensorMatrix (loc.kraus p.2) *
          vertexTensorMatrix (L₀.kraus p.1)
      rw [← vertexTensorMatrix_mul, ← Matrix.mul_assoc]

theorem LOCCProtocol.mem_branches_append {d₁ d₂ : ℕ}
    (P₁ : LOCCProtocol G a d₁) (P₂ : LOCCProtocol G a d₂)
    {b : LOCCBranch G a} (hb : b ∈ (P₁.append P₂).branches) :
    ∃ b₁ ∈ P₁.branches, ∃ b₂ ∈ P₂.branches, b.op = b₂.op * b₁.op := by
  induction P₁ generalizing b with
  | base loc =>
    rw [LOCCProtocol.append, branches_castDepth] at hb
    obtain ⟨ω₀, b₂, hb₂, hop⟩ := mem_branches_preComp loc P₂ hb
    refine ⟨⟨[], vertexTensorMatrix (loc.kraus ω₀)⟩, ?_, b₂, hb₂, hop⟩
    rw [branches_base]
    exact List.mem_map.mpr ⟨ω₀, List.mem_finRange _, rfl⟩
  | step loc layer next ih =>
    rw [LOCCProtocol.append, branches_castDepth, branches_step, List.mem_flatMap] at hb
    rcases hb with ⟨ω, _, hb''⟩
    rw [List.mem_map] at hb''
    rcases hb'' with ⟨bsub, hbsub, rfl⟩
    obtain ⟨b₁, hb₁, b₂, hb₂, hop⟩ := ih ω hbsub
    refine ⟨⟨layer ω :: b₁.layers,
        b₁.op * (layer ω).toMatrix a * vertexTensorMatrix (loc.kraus ω)⟩, ?_, b₂, hb₂, ?_⟩
    · rw [branches_step]
      exact List.mem_flatMap.mpr ⟨ω, List.mem_finRange _, List.mem_map.mpr ⟨b₁, hb₁, rfl⟩⟩
    · simp only [hop, Matrix.mul_assoc]

theorem LOCCProtocol.ImplementsClean.append {d₁ d₂ : ℕ}
    {P₁ : LOCCProtocol G a d₁} {P₂ : LOCCProtocol G a d₂} {π₁ π₂ : Equiv.Perm V}
    (h₁ : P₁.ImplementsClean π₁) (h₂ : P₂.ImplementsClean π₂) :
    (P₁.append P₂).ImplementsClean (π₁.trans π₂) := by
  intro b hb
  obtain ⟨b₁, hb₁, b₂, hb₂, hop⟩ := mem_branches_append P₁ P₂ hb
  obtain ⟨c₁, hc₁⟩ := h₁ b₁ hb₁
  obtain ⟨c₂, hc₂⟩ := h₂ b₂ hb₂
  refine ⟨c₂ * c₁, fun y x ↦ ?_⟩
  rw [hop, Matrix.mul_assoc, Matrix.mul_apply]
  let z₀ : Reg V a := fun v k ↦ if k = 0 then x (π₁.symm v) else false
  have hzero : ∀ z : Reg V a, z ∈ Finset.univ → z ≠ z₀ →
      b₂.op y z * (b₁.op * embedZero V a) z x = 0 := by
    intro z _ hz
    rw [hc₁ z x, permMatrix_apply]
    have hnot :
        ¬((∀ v : V, z (π₁ v) 0 = x v) ∧ (∀ v : V, ∀ k : Fin a, z v k.succ = false)) := by
      intro ⟨h0, ha⟩
      apply hz
      funext v k
      refine Fin.cases ?_ ?_ k
      · have := h0 (π₁.symm v)
        simpa [z₀] using this
      · intro j; simp [z₀, ha v j]
    split_ifs with h0 ha
    · exact (hnot ⟨h0, ha⟩).elim
    · simp
    · simp
    · simp
  rw [Finset.sum_eq_single z₀ hzero (by simp)]
  have hz₀_val : (b₁.op * embedZero V a) z₀ x = c₁ := by
    rw [hc₁ z₀ x, permMatrix_apply]
    have h0 : ∀ v : V, z₀ (π₁ v) 0 = x v := fun v ↦ by simp [z₀]
    have ha : ∀ v : V, ∀ k : Fin a, z₀ v k.succ = false := fun v k ↦ by simp [z₀]
    split_ifs <;> simp_all
  rw [hz₀_val]
  have hb₂_z₀ : b₂.op y z₀ = (b₂.op * embedZero V a) y (fun v ↦ x (π₁.symm v)) := by
    rw [Matrix.mul_apply]
    symm
    rw [Finset.sum_eq_single z₀]
    · have hz0 : embedZero V a z₀ (fun v ↦ x (π₁.symm v)) = 1 := by
        rw [embedZero_apply]
        have h0 : ∀ v : V, z₀ v 0 = x (π₁.symm v) := fun v ↦ by simp [z₀]
        have ha : ∀ v : V, ∀ k : Fin a, z₀ v k.succ = false := fun v k ↦ by simp [z₀]
        split_ifs <;> simp_all
      rw [hz0, mul_one]
    · intro z _ hz
      have hnot : ¬((∀ v : V, z v 0 = x (π₁.symm v)) ∧
          (∀ v : V, ∀ k : Fin a, z v k.succ = false)) := by
        intro ⟨h0, ha⟩
        apply hz
        funext v k
        refine Fin.cases ?_ ?_ k
        · simp [z₀, h0 v]
        · intro j; simp [z₀, ha v j]
      rw [embedZero_apply]
      split_ifs
      exact mul_zero _
    · simp
  rw [hb₂_z₀, hc₂ y (fun v ↦ x (π₁.symm v))]
  have hperm_eq :
      permMatrix π₂ (fun v ↦ y v 0) (fun v ↦ x (π₁.symm v)) =
        permMatrix (π₁.trans π₂) (fun v ↦ y v 0) x := by
    rw [permMatrix_apply, permMatrix_apply]
    split_ifs with h1 h2 h2
    · rfl
    · exfalso; apply h2; intro v; simpa using h1 (π₁ v)
    · exfalso; apply h1; intro v; have := h2 (π₁.symm v); simpa using this
    · rfl
  rw [hperm_eq]
  ring

end LOCCCombinators

/-! ### 3. Compiling `SwapProtocol G a` into `LOCCProtocol G a P.depth` -/

section SwapCompilation

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} {a : ℕ}

/-- Permutation unitary on `LocalBasis a` induced by a local slot permutation `σ`. -/
def localPermUnitary (σ : Equiv.Perm (Fin (a + 1))) : Matrix.unitaryGroup (LocalBasis a) ℂ :=
  ⟨Matrix.of fun y x ↦ if ∀ k : Fin (a + 1), y (σ k) = x k then 1 else 0, by
    constructor <;> ext y x <;> rw [Matrix.mul_apply, Matrix.one_apply]
    · let z₀ : LocalBasis a := fun k ↦ x (σ.symm k)
      rw [Finset.sum_eq_single z₀]
      · have hz₀ : ∀ k, z₀ (σ k) = x k := fun k ↦ by simp [z₀]
        have hiff : (∀ k, x k = y k) ↔ y = x :=
          ⟨fun h ↦ funext fun k ↦ (h k).symm, fun h k ↦ by rw [h]⟩
        simp [hz₀, hiff]
      · intro z _ hz
        have hnot : ¬∀ k, z (σ k) = x k := by
          intro h; apply hz; funext k; simpa [z₀] using h (σ.symm k)
        simp [hnot]
      · simp
    · let z₀ : LocalBasis a := fun k ↦ y (σ k)
      rw [Finset.sum_eq_single z₀]
      · have hz₀ : ∀ k, y (σ k) = z₀ k := fun _ ↦ rfl
        have hiff : (∀ k, x (σ k) = z₀ k) ↔ y = x := by
          constructor
          · intro h; funext k
            have := h (σ.symm k)
            simpa [z₀] using this.symm
          · rintro rfl; exact hz₀
        simp [hz₀, hiff]
      · intro z _ hz
        have hnot : ¬∀ k, y (σ k) = z k := fun h ↦ hz (funext fun k ↦ (h k).symm)
        simp [hnot]
      · simp⟩

theorem localPermUnitary_apply (σ : Equiv.Perm (Fin (a + 1))) (y x : LocalBasis a) :
    (localPermUnitary σ : Matrix (LocalBasis a) (LocalBasis a) ℂ) y x =
      if ∀ k : Fin (a + 1), y (σ k) = x k then 1 else 0 := by
  rfl

/-- The 2-qubit SWAP unitary on `Bool × Bool`. -/
def swapUnitary : Matrix.unitaryGroup (Bool × Bool) ℂ :=
  ⟨Matrix.of fun y x ↦ if y.1 = x.2 ∧ y.2 = x.1 then 1 else 0, by
    constructor <;> ext ⟨y₁, y₂⟩ ⟨x₁, x₂⟩ <;>
      cases y₁ <;> cases y₂ <;> cases x₁ <;> cases x₂ <;>
      simp [Matrix.mul_apply, Fintype.sum_prod_type]⟩

/-- A site-register permutation matrix `|x⟩ ↦ |x ∘ σ⁻¹⟩` on `Reg V a`. -/
def sitePermMatrix (σ : Equiv.Perm (V × Fin (a + 1))) : Matrix (Reg V a) (Reg V a) ℂ :=
  Matrix.of fun y x ↦
    if ∀ v : V, ∀ k : Fin (a + 1), y (σ (v, k)).1 (σ (v, k)).2 = x v k then 1 else 0

omit [DecidableEq V] in
theorem sitePermMatrix_apply (σ : Equiv.Perm (V × Fin (a + 1))) (y x : Reg V a) :
    sitePermMatrix σ y x =
      if ∀ v : V, ∀ k : Fin (a + 1), y (σ (v, k)).1 (σ (v, k)).2 = x v k then 1 else 0 := by
  rfl

theorem sitePermMatrix_mul (σ₁ σ₂ : Equiv.Perm (V × Fin (a + 1))) :
    sitePermMatrix σ₂ * sitePermMatrix σ₁ = sitePermMatrix (σ₁.trans σ₂) := by
  ext y x
  rw [Matrix.mul_apply]
  let z₀ : Reg V a := fun v k ↦ x (σ₁.symm (v, k)).1 (σ₁.symm (v, k)).2
  rw [Finset.sum_eq_single z₀]
  · have hz₀ : ∀ v k, z₀ (σ₁ (v, k)).1 (σ₁ (v, k)).2 = x v k := fun v k ↦ by
      simp [z₀]
    rw [sitePermMatrix_apply, sitePermMatrix_apply, sitePermMatrix_apply]
    split_ifs with h1 h3 h3
    · exact mul_one _
    · exfalso; apply h3; intro v k; simpa [z₀] using h1 (σ₁ (v, k)).1 (σ₁ (v, k)).2
    · exfalso; apply h1; intro v k
      have := h3 (σ₁.symm (v, k)).1 (σ₁.symm (v, k)).2
      simpa [z₀] using this
    · exact zero_mul _
  · intro z _ hz
    have hnot : ¬∀ v k, z (σ₁ (v, k)).1 (σ₁ (v, k)).2 = x v k := by
      intro h
      apply hz
      funext v k
      have := h (σ₁.symm (v, k)).1 (σ₁.symm (v, k)).2
      simpa [z₀] using this
    rw [sitePermMatrix_apply (σ := σ₁)]
    split_ifs with h
    · exact (hnot h).elim
    · exact mul_zero _
  · simp

omit [DecidableEq V] in
theorem vertexTensorMatrix_localPerm (loc : V → Equiv.Perm (Fin (a + 1))) :
    vertexTensorMatrix (fun v ↦ (localPermUnitary (loc v) : Matrix _ _ ℂ)) =
      sitePermMatrix (SwapLayer.localSitePerm loc) := by
  classical
  ext y x
  rw [vertexTensorMatrix_apply, sitePermMatrix_apply]
  simp only [SwapLayer.localSitePerm_apply]
  split_ifs with h
  · refine Finset.prod_eq_one fun v _ ↦ ?_
    rw [localPermUnitary_apply]
    split_ifs with hv
    · rfl
    · exact (hv (h v)).elim
  · push Not at h
    rcases h with ⟨v, k, hvk⟩
    refine Finset.prod_eq_zero (Finset.mem_univ v) ?_
    rw [localPermUnitary_apply]
    split_ifs with hv
    · exact (hvk (hv k)).elim
    · rfl

private noncomputable def swapSrcList (L : SwapLayer G) : List {u : V // L.perm u ≠ u} :=
  let e : V ≃ Fin (Fintype.card V) := Fintype.equivFin V
  ((Finset.univ.filter fun u : V ↦ e u < e (L.perm u)).attach).toList.map fun ⟨u, hu⟩ ↦
    ⟨u, fun h ↦ by
      have hlt : e u < e (L.perm u) := (Finset.mem_filter.mp hu).2
      rw [h] at hlt
      exact lt_irrefl _ hlt⟩

/-- Compile a `SwapLayer G` into a disjoint `GateLayer G` of 2-qubit SWAP gates. -/
noncomputable def SwapLayer.toGateLayer (L : SwapLayer G) : GateLayer G :=
  let e : V ≃ Fin (Fintype.card V) := Fintype.equivFin V
  { gates := (swapSrcList L).map fun u ↦ ⟨u.1, L.perm u.1, L.adj_of_ne u.1 u.2, swapUnitary⟩
    nodup_endpoints := by
      have hsrcs_nd : ((swapSrcList L).map Subtype.val).Nodup := by
        have hval : (swapSrcList L).map Subtype.val =
            (Finset.univ.filter fun u : V ↦ e u < e (L.perm u)).attach.toList.map Subtype.val := by
          simp [swapSrcList, List.map_map, Function.comp_def, e]
        rw [hval]
        exact (Finset.nodup_toList _).map Subtype.val_injective
      have hsrcs_lt : ∀ u ∈ swapSrcList L, e u.1 < e (L.perm u.1) := by
        intro u hu
        simp only [swapSrcList, List.mem_map] at hu
        rcases hu with ⟨⟨w, hw⟩, _, rfl⟩
        exact (Finset.mem_filter.mp hw).2
      have hgen : ∀ (l : List {u : V // L.perm u ≠ u}),
          (l.map Subtype.val).Nodup → (∀ u ∈ l, e u.1 < e (L.perm u.1)) →
          ((l.map fun u ↦
            (⟨u.1, L.perm u.1, L.adj_of_ne u.1 u.2, swapUnitary⟩ : EdgeGate G)).flatMap
            fun g ↦ [g.u, g.v]).Nodup := by
        intro l
        induction l with
        | nil => intro _ _; exact List.nodup_nil
        | cons u tl ih =>
          intro hnd_c hl_c
          rw [List.map_cons, List.nodup_cons] at hnd_c
          have hu_lt : e u.1 < e (L.perm u.1) := hl_c u List.mem_cons_self
          have htl_lt : ∀ w ∈ tl, e w.1 < e (L.perm w.1) :=
            fun w hw ↦ hl_c w (List.mem_cons_of_mem u hw)
          simp only [List.map_cons, List.flatMap_cons, List.cons_append, List.nil_append,
            List.nodup_cons, List.mem_cons, not_or]
          refine ⟨⟨u.2.symm, ?_⟩, ?_, ih hnd_c.2 htl_lt⟩
          · intro hmem
            rw [List.mem_flatMap] at hmem
            rcases hmem with ⟨g, hg, hgu⟩
            rw [List.mem_map] at hg
            rcases hg with ⟨w, hwtl, rfl⟩
            simp only [List.mem_cons, List.not_mem_nil, or_false] at hgu
            rcases hgu with hwu | hwu
            · exact hnd_c.1 (List.mem_map.mpr ⟨w, hwtl, hwu.symm⟩)
            · have hw_lt : e w.1 < e (L.perm w.1) := htl_lt w hwtl
              have he1 : L.perm u.1 = w.1 := by rw [hwu, L.involutive]
              have : e (L.perm u.1) = e w.1 := congrArg e he1
              have : e u.1 = e (L.perm w.1) := congrArg e hwu
              omega
          · intro hmem
            rw [List.mem_flatMap] at hmem
            rcases hmem with ⟨g, hg, hgu⟩
            rw [List.mem_map] at hg
            rcases hg with ⟨w, hwtl, rfl⟩
            simp only [List.mem_cons, List.not_mem_nil, or_false] at hgu
            rcases hgu with hwu | hwu
            · have hw_lt : e w.1 < e (L.perm w.1) := htl_lt w hwtl
              have he1 : u.1 = L.perm w.1 := by rw [← hwu, L.involutive]
              have : e (L.perm u.1) = e w.1 := congrArg e hwu
              have : e u.1 = e (L.perm w.1) := congrArg e he1
              omega
            · exact hnd_c.1 (List.mem_map.mpr ⟨w, hwtl, (L.perm.injective hwu).symm⟩)
      exact hgen (swapSrcList L) hsrcs_nd hsrcs_lt }

private theorem edgeGate_swapUnitary_eq_sitePerm (u v : V) (hadj : G.Adj u v) :
    ({ u := u, v := v, adj := hadj, gate := swapUnitary } : EdgeGate G).toMatrix a =
      sitePermMatrix ((SwapLayer.single hadj).toSitePerm a) := by
  ext y x
  rw [EdgeGate.toMatrix_apply, sitePermMatrix_apply]
  have hswap : (swapUnitary : Matrix (Bool × Bool) (Bool × Bool) ℂ) (y u 0, y v 0) (x u 0, x v 0) =
      if y u 0 = x v 0 ∧ y v 0 = x u 0 then 1 else 0 := rfl
  rw [hswap]
  have hiff :
      ((∀ w : V, ∀ k : Fin (a + 1), ¬((w = u ∨ w = v) ∧ k = 0) → y w k = x w k) ∧
        (y u 0 = x v 0 ∧ y v 0 = x u 0)) ↔
      (∀ w : V, ∀ k : Fin (a + 1),
        y ((SwapLayer.single hadj).toSitePerm a (w, k)).1
          ((SwapLayer.single hadj).toSitePerm a (w, k)).2 = x w k) := by
    constructor
    · rintro ⟨hother, h1, h2⟩ w k
      by_cases hk : k = 0
      · subst hk
        simp only [SwapLayer.toSitePerm_zero, SwapLayer.single_perm]
        by_cases hwu : w = u
        · subst hwu; simpa [Equiv.swap_apply_left] using h2
        · by_cases hwv : w = v
          · subst hwv; simpa [Equiv.swap_apply_right] using h1
          · rw [Equiv.swap_apply_of_ne_of_ne hwu hwv]
            exact hother w 0 (fun ⟨hor, _⟩ ↦ by rcases hor with rfl | rfl <;> tauto)
      · rw [SwapLayer.toSitePerm_ne_zero _ _ _ hk]
        exact hother w k (fun ⟨_, h0⟩ ↦ hk h0)
    · intro hall
      refine ⟨fun w k hnot ↦ ?_, ?_, ?_⟩
      · by_cases hk : k = 0
        · subst hk
          have hwu : w ≠ u := fun h ↦ hnot ⟨Or.inl h, rfl⟩
          have hwv : w ≠ v := fun h ↦ hnot ⟨Or.inr h, rfl⟩
          have := hall w 0
          simpa [SwapLayer.toSitePerm_zero, SwapLayer.single_perm,
            Equiv.swap_apply_of_ne_of_ne hwu hwv] using this
        · have := hall w k
          simpa [SwapLayer.toSitePerm_ne_zero _ _ _ hk] using this
      · have := hall v 0
        simpa [SwapLayer.toSitePerm_zero, SwapLayer.single_perm, Equiv.swap_apply_right] using this
      · have := hall u 0
        simpa [SwapLayer.toSitePerm_zero, SwapLayer.single_perm, Equiv.swap_apply_left] using this
  split_ifs with h1 h2 h3 h3 h3
  · rfl
  · exact (h3 (hiff.mp ⟨h1, h2⟩)).elim
  · exact (h2 (hiff.mpr h3).2).elim
  · rfl
  · exact (h1 (hiff.mpr h3).1).elim
  · rfl

theorem SwapLayer.toGateLayer_toMatrix (L : SwapLayer G) :
    (L.toGateLayer).toMatrix a = sitePermMatrix (L.toSitePerm a) := by
  let e : V ≃ Fin (Fintype.card V) := Fintype.equivFin V
  have hfold : ∀ (l : List {u : V // L.perm u ≠ u}) (σ : Equiv.Perm (V × Fin (a + 1))),
      (l.map fun u ↦ (⟨u.1, L.perm u.1, L.adj_of_ne u.1 u.2, swapUnitary⟩ : EdgeGate G)).foldl
        (fun acc g ↦ g.toMatrix a * acc) (sitePermMatrix σ) =
      sitePermMatrix (l.foldl
        (fun acc u ↦ acc.trans ((SwapLayer.single (L.adj_of_ne u.1 u.2)).toSitePerm a)) σ) := by
    intro l
    induction l with
    | nil => intro _; rfl
    | cons u tl ih =>
      intro σ
      simp only [List.map_cons, List.foldl_cons, edgeGate_swapUnitary_eq_sitePerm,
        sitePermMatrix_mul]
      exact ih _
  have h1 : (1 : Matrix (Reg V a) (Reg V a) ℂ) = sitePermMatrix (Equiv.refl _) := by
    ext y x
    rw [Matrix.one_apply, sitePermMatrix_apply]
    by_cases hyx : y = x
    · subst hyx; simp
    · simp only [hyx, ↓reduceIte]
      split_ifs with h2
      · exact (hyx (funext fun v ↦ funext fun k ↦ h2 v k)).elim
      · rfl
  rw [GateLayer.toMatrix_eq_foldl]
  unfold SwapLayer.toGateLayer
  dsimp only
  rw [h1, hfold (swapSrcList L) (Equiv.refl _)]
  congr 1
  have hstep : ∀ (l : List {u : V // L.perm u ≠ u}),
      (l.map Subtype.val).Nodup → (∀ u ∈ l, e u.1 < e (L.perm u.1)) →
      ∀ (v : V) (k : Fin (a + 1)),
        l.foldl (fun acc u ↦ acc.trans ((SwapLayer.single (L.adj_of_ne u.1 u.2)).toSitePerm a))
          (Equiv.refl _) (v, k) =
          if k = 0 ∧ (v ∈ l.map Subtype.val ∨ L.perm v ∈ l.map Subtype.val) then (L.perm v, 0)
          else (v, k) := by
    intro l
    induction l with
    | nil => intro _ _ v k; simp
    | cons u tl ih =>
      intro hnd hl v k
      rw [List.map_cons, List.nodup_cons] at hnd
      have hu_lt : e u.1 < e (L.perm u.1) := hl u List.mem_cons_self
      have htl_lt : ∀ w ∈ tl, e w.1 < e (L.perm w.1) := fun w hw ↦ hl w (List.mem_cons_of_mem u hw)
      have hfold_trans : ∀ (m : List {u : V // L.perm u ≠ u}) (σ : Equiv.Perm (V × Fin (a + 1))),
          m.foldl (fun acc w ↦
            acc.trans ((SwapLayer.single (L.adj_of_ne w.1 w.2)).toSitePerm a)) σ =
          σ.trans (m.foldl
            (fun acc w ↦ acc.trans ((SwapLayer.single (L.adj_of_ne w.1 w.2)).toSitePerm a))
            (Equiv.refl _)) := by
        intro m
        induction m with
        | nil => intro σ; simp
        | cons w rest ihm =>
          intro σ
          simp only [List.foldl_cons]
          rw [ihm, ihm ((Equiv.refl _).trans _), Equiv.refl_trans, Equiv.trans_assoc]
      simp only [List.foldl_cons, Equiv.refl_trans]
      rw [hfold_trans, Equiv.trans_apply, ih hnd.2 htl_lt]
      by_cases hk : k = 0
      · subst hk
        simp only [SwapLayer.toSitePerm_zero, SwapLayer.single_perm, true_and, List.map_cons,
          List.mem_cons]
        by_cases hvu : v = u.1
        · subst hvu
          have hnot1 : L.perm u.1 ∉ tl.map Subtype.val := by
            intro hm
            rw [List.mem_map] at hm
            rcases hm with ⟨w, hwtl, hw⟩
            have h1 := htl_lt w hwtl
            rw [hw, L.involutive] at h1
            omega
          have hnot2 : L.perm (L.perm u.1) ∉ tl.map Subtype.val := by
            rw [L.involutive]; exact hnd.1
          rw [Equiv.swap_apply_left]
          split_ifs with h1 h2 h2
          · exact (h1.elim hnot1 hnot2).elim
          · exact (h1.elim hnot1 hnot2).elim
          · rfl
          · exact (h2 (Or.inl (Or.inl rfl))).elim
        · by_cases hvlu : v = L.perm u.1
          · subst hvlu
            have hnot1 : u.1 ∉ tl.map Subtype.val := hnd.1
            have hnot2 : L.perm u.1 ∉ tl.map Subtype.val := by
              intro hm
              rw [List.mem_map] at hm
              rcases hm with ⟨w, hwtl, hw⟩
              have h1 := htl_lt w hwtl
              rw [hw, L.involutive] at h1
              omega
            rw [Equiv.swap_apply_right, L.involutive]
            split_ifs with h1 h2 h2
            · exact (h1.elim hnot1 hnot2).elim
            · exact (h1.elim hnot1 hnot2).elim
            · rfl
            · exact (h2 (Or.inr (Or.inl rfl))).elim
          · rw [Equiv.swap_apply_of_ne_of_ne hvu hvlu]
            have hlu : L.perm v ≠ u.1 := fun h ↦ hvlu (by rw [← h, L.involutive])
            simp [hvu, hlu]
      · simp [hk]
  have hsrcs_nd : ((swapSrcList L).map Subtype.val).Nodup := by
    have hval : (swapSrcList L).map Subtype.val =
        (Finset.univ.filter fun u : V ↦ e u < e (L.perm u)).attach.toList.map Subtype.val := by
      simp [swapSrcList, List.map_map, Function.comp_def, e]
    rw [hval]
    exact (Finset.nodup_toList _).map Subtype.val_injective
  have hsrcs_lt : ∀ u ∈ swapSrcList L, e u.1 < e (L.perm u.1) := by
    intro u hu
    simp only [swapSrcList, List.mem_map] at hu
    rcases hu with ⟨⟨w, hw⟩, _, rfl⟩
    exact (Finset.mem_filter.mp hw).2
  have hmem_iff : ∀ w : V, w ∈ (swapSrcList L).map Subtype.val ↔ e w < e (L.perm w) := by
    intro w
    simp only [swapSrcList, List.map_map, Function.comp_def, List.mem_map]
    constructor
    · rintro ⟨⟨x, hx⟩, _, rfl⟩
      exact (Finset.mem_filter.mp hx).2
    · intro hlt
      have hx : w ∈ Finset.univ.filter fun u : V ↦ e u < e (L.perm u) :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt⟩
      exact ⟨⟨w, hx⟩, Finset.mem_toList.mpr (Finset.mem_attach _ _), rfl⟩
  ext ⟨v, k⟩
  · rw [hstep (swapSrcList L) hsrcs_nd hsrcs_lt]
    by_cases hk : k = 0
    · subst hk
      by_cases hfix : L.perm v = v
      · simp [hfix]
      · have hor : v ∈ (swapSrcList L).map Subtype.val ∨
            L.perm v ∈ (swapSrcList L).map Subtype.val := by
          rw [hmem_iff, hmem_iff, L.involutive]
          exact lt_or_gt_of_ne (fun h ↦ hfix (e.injective h).symm)
        split_ifs with h
        · simp
        · exact (h ⟨rfl, hor⟩).elim
    · simp [hk]
  · rw [hstep (swapSrcList L) hsrcs_nd hsrcs_lt]
    by_cases hk : k = 0
    · subst hk
      by_cases hfix : L.perm v = v
      · simp [hfix]
      · have hor : v ∈ (swapSrcList L).map Subtype.val ∨
            L.perm v ∈ (swapSrcList L).map Subtype.val := by
          rw [hmem_iff, hmem_iff, L.involutive]
          exact lt_or_gt_of_ne (fun h ↦ hfix (e.injective h).symm)
        split_ifs with h
        · simp
        · exact (h ⟨rfl, hor⟩).elim
    · simp [hk]

/-- Compile a step list of a `SwapProtocol` into a deterministic `LOCCProtocol`. -/
private noncomputable def swapStepsToLOCC (lead : V → Equiv.Perm (Fin (a + 1))) :
    (s : List (SwapLayer G × (V → Equiv.Perm (Fin (a + 1))))) → LOCCProtocol G a s.length
  | [] => .base (LocalLOCC.ofUnitary (fun v ↦ localPermUnitary (lead v)))
  | (L, post) :: rest =>
    .step (LocalLOCC.ofUnitary (fun v ↦ localPermUnitary (lead v)))
      (fun _ ↦ L.toGateLayer)
      (fun _ ↦ swapStepsToLOCC post rest)

private theorem swapStepsToLOCC_branches (lead : V → Equiv.Perm (Fin (a + 1)))
    (s : List (SwapLayer G × (V → Equiv.Perm (Fin (a + 1)))))
    {b : LOCCBranch G a} (hb : b ∈ (swapStepsToLOCC lead s).branches) :
    b.op = sitePermMatrix ((SwapLayer.localSitePerm lead).trans (SwapProtocol.evalSteps s)) := by
  induction s generalizing lead b with
  | nil =>
    rw [swapStepsToLOCC, LOCCProtocol.branches_base, List.mem_map] at hb
    rcases hb with ⟨ω, _, rfl⟩
    change vertexTensorMatrix
      (fun v ↦ (localPermUnitary (lead v) : Matrix (LocalBasis a) (LocalBasis a) ℂ)) = _
    rw [vertexTensorMatrix_localPerm, SwapProtocol.evalSteps_nil, Equiv.trans_refl]
  | cons hd tl ih =>
    rcases hd with ⟨L, post⟩
    rw [swapStepsToLOCC, LOCCProtocol.branches_step, List.mem_flatMap] at hb
    rcases hb with ⟨ω, _, hb'⟩
    rw [List.mem_map] at hb'
    rcases hb' with ⟨b', hb', rfl⟩
    change b'.op * L.toGateLayer.toMatrix a *
        vertexTensorMatrix
          (fun v ↦ (localPermUnitary (lead v) : Matrix (LocalBasis a) (LocalBasis a) ℂ)) = _
    rw [ih post hb', L.toGateLayer_toMatrix, vertexTensorMatrix_localPerm, sitePermMatrix_mul,
      sitePermMatrix_mul, SwapProtocol.evalSteps_cons, Equiv.trans_assoc]

/-- Exact-depth compilation of any `SwapProtocol G a` to an `LOCCProtocol G a P.depth`. -/
noncomputable def SwapProtocol.toLOCC (P : SwapProtocol G a) : LOCCProtocol G a P.depth :=
  swapStepsToLOCC P.initLocal P.steps

theorem SwapProtocol.implementsClean_toLOCC {P : SwapProtocol G a} {π : Equiv.Perm V}
    (hP : P.Implements π) : P.toLOCC.ImplementsClean π := by
  have hP' : ∀ v : V, P.eval (v, 0) = (π v, 0) := (SwapProtocol.implements_iff P π).mp hP
  intro b hb
  have hop := swapStepsToLOCC_branches P.initLocal P.steps hb
  rw [← SwapProtocol.eval_eq] at hop
  refine ⟨1, fun y x ↦ ?_⟩
  rw [hop, one_mul, Matrix.mul_apply]
  let z₀ : Reg V a := fun v k ↦ if k = 0 then x v else false
  rw [Finset.sum_eq_single z₀]
  · have hz₀ : LOCCProtocol.embedZero V a z₀ x = 1 := by
      rw [LOCCProtocol.embedZero_apply]
      split_ifs with h
      · rfl
      · exact (h ⟨fun v ↦ by simp [z₀], fun v k ↦ by simp [z₀]⟩).elim
    rw [hz₀, mul_one, sitePermMatrix_apply, LOCCProtocol.permMatrix_apply]
    have hiff :
        (∀ v k, y (P.eval (v, k)).1 (P.eval (v, k)).2 = z₀ v k) ↔
        ((∀ v, y (π v) 0 = x v) ∧ (∀ v, ∀ k : Fin a, y v k.succ = false)) := by
      constructor
      · intro hall
        refine ⟨fun v ↦ ?_, fun v k ↦ ?_⟩
        · have := hall v 0
          rw [hP' v] at this
          simpa [z₀] using this
        · let p := P.eval.symm (v, k.succ)
          have hp_eq : P.eval p = (v, k.succ) := P.eval.apply_symm_apply _
          have hp2 : p.2 ≠ 0 := by
            intro hp0
            have h0 : P.eval p = (π p.1, 0) := by
              have : p = (p.1, 0) := Prod.ext rfl hp0
              rw [this, hP' p.1]
            rw [h0] at hp_eq
            exact Fin.succ_ne_zero k (congrArg Prod.snd hp_eq).symm
          have := hall p.1 p.2
          rw [Prod.mk.eta, hp_eq] at this
          simpa [z₀, hp2] using this
      · rintro ⟨h0, ha⟩ v k
        refine Fin.cases ?_ ?_ k
        · rw [hP' v]; simpa [z₀] using h0 v
        · intro j
          have hp2 : (P.eval (v, j.succ)).2 ≠ 0 := by
            intro heq
            let w := (P.eval (v, j.succ)).1
            have h1 : P.eval (v, j.succ) = (w, 0) := Prod.ext rfl heq
            have h2 : P.eval (π.symm w, 0) = (w, 0) := by simpa using hP' (π.symm w)
            have hinj := P.eval.injective (h1.trans h2.symm)
            exact Fin.succ_ne_zero j (congrArg Prod.snd hinj)
          obtain ⟨j', hj'⟩ := Fin.exists_succ_eq.mpr hp2
          simpa [z₀, ← hj'] using ha (P.eval (v, j.succ)).1 j'
    split_ifs with h1 h2 h3 h3 h2 h3 h3
    · ring
    · exact (h3 (hiff.mp h1).2).elim
    · exact (h2 (hiff.mp h1).1).elim
    · exact (h2 (hiff.mp h1).1).elim
    · exact (h1 (hiff.mpr ⟨h2, h3⟩)).elim
    · simp
    · simp
    · simp
  · intro z _ hz
    have hnot : ¬((∀ v : V, z v 0 = x v) ∧ (∀ v : V, ∀ k : Fin a, z v k.succ = false)) := by
      intro ⟨h0, ha⟩
      apply hz
      funext v k
      refine Fin.cases ?_ ?_ k
      · simp [z₀, h0 v]
      · intro j; simp [z₀, ha v j]
    rw [LOCCProtocol.embedZero_apply]
    split_ifs
    exact mul_zero _
  · simp

end SwapCompilation

end Papers.arxiv_2204_04185
