module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mika Göös, Siddhartha Jain, "Communication
   Complexity of Collision", arXiv:2208.00029, https://arxiv.org/abs/2208.00029. Original paper
   copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2208_00029.Defs
import Papers.arxiv_2208_00029.QuantumOps
import Mathlib.Analysis.InnerProductSpace.Orthonormal
import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional
import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.Ring

/-!
# Naimark Dilation and Post-Measurement Quantum Predicate Verification

This module provides a self-contained Naimark dilation lemma (`exists_naimark_unitary`) and a
general quantum post-verification wrapper (`QuantumProtocol.verifyPred`): given any quantum
protocol `P : QuantumProtocol X Y Z` with a `k`-bit encoding `e : Z ≃ BitString k`, Bob dilates
his final POVM into a unitary acting on an ancilla `Z`-register, transmits the `k` classical bits
of the measured outcome `z` to Alice (`2 * k` 1-qubit rounds), Alice returns 1 verification bit
`pA x z`, and Bob checks `pB y z ∧ pA x z` to output `some z` if both hold and `none` otherwise.

This eliminates false positives for factored search predicates `pA x z ∧ pB y z` at additive cost
`2 * k + 3` qubits, enabling the unconditional `ε = 1 / 3` quantum search reduction for Theorem 2
(`collision.tex:187-189`).

## Main definitions

* `Papers.arxiv_2208_00029.QuantumProtocol.verifyPred`: zero-false-positive quantum verifier for
  a factored predicate `pA x z ∧ pB y z`.

## Main results

* `Papers.arxiv_2208_00029.QuantumProtocol.outProb_verifyPred_some`: exact probability of
  outputting `some z`.
* `Papers.arxiv_2208_00029.QuantumProtocol.outProb_verifyPred_none`: exact probability of
  outputting `none`.
-/

public section

namespace Papers.arxiv_2208_00029

open Cslib Finset Matrix
open scoped MatrixOrder ComplexOrder

/-! ### Naimark unitary dilation of a finite POVM -/

/-- Any family of matrices `R : Z → Matrix α α ℂ` satisfying `∑ z, (R z)ᴴ * R z = 1` embeds as the
`z₀`-block column of a unitary matrix `U ∈ Matrix.unitaryGroup (α × Z) ℂ`. -/
private theorem exists_naimark_unitary {α Z : Type*} [Fintype α] [DecidableEq α]
    [Fintype Z] [DecidableEq Z] (z₀ : Z) (R : Z → Matrix α α ℂ)
    (hsum : ∑ z : Z, (R z)ᴴ * R z = 1) :
    ∃ U : Matrix (α × Z) (α × Z) ℂ,
      U ∈ Matrix.unitaryGroup (α × Z) ℂ ∧
      ∀ a₁ a₂ z, U (a₁, z) (a₂, z₀) = R z a₁ a₂ := by
  classical
  let E := EuclideanSpace ℂ (α × Z)
  let v : α → E := fun a₂ => WithLp.toLp 2 fun p => R p.2 p.1 a₂
  have hv_inner : ∀ a₂ a₂' : α, inner ℂ (v a₂) (v a₂') = if a₂ = a₂' then 1 else 0 := by
    intro a₂ a₂'
    rw [PiLp.inner_apply]
    simp only [v, RCLike.inner_apply, Fintype.sum_prod_type]
    rw [Finset.sum_comm]
    have hmul : ∑ z : Z, ∑ a₁ : α, R z a₁ a₂' * (starRingEnd ℂ) (R z a₁ a₂) =
        (∑ z : Z, (R z)ᴴ * R z) a₂ a₂' := by
      simp only [Matrix.sum_apply, Matrix.mul_apply, Matrix.conjTranspose_apply, Complex.star_def]
      refine Finset.sum_congr rfl fun z _ => Finset.sum_congr rfl fun a₁ _ => mul_comm _ _
    rw [hmul, hsum, Matrix.one_apply]
  have hv_orth : Orthonormal ℂ v := by
    rw [orthonormal_iff_ite]
    intro a₁ a₂
    simpa [eq_comm] using hv_inner a₁ a₂
  let W : Submodule ℂ E := Submodule.span ℂ (Set.range v)
  have hfin_W : Module.finrank ℂ W = Fintype.card α :=
    finrank_span_eq_card hv_orth.linearIndependent
  have hfin_E : Module.finrank ℂ E = Fintype.card (α × Z) := finrank_euclideanSpace
  have hfin_sum : Module.finrank ℂ W + Module.finrank ℂ Wᗮ = Fintype.card (α × Z) := by
    rw [Submodule.finrank_add_finrank_orthogonal W, hfin_E]
  have hcard_compl : Fintype.card {p : α × Z // p.2 ≠ z₀} = Module.finrank ℂ Wᗮ := by
    have h1 : Fintype.card {p : α × Z // p.2 = z₀} = Fintype.card α := by
      refine Fintype.card_congr
        { toFun := fun p => p.1.1
          invFun := fun a => ⟨(a, z₀), rfl⟩
          left_inv := fun ⟨⟨a, z⟩, hz⟩ => by subst hz; rfl
          right_inv := fun _ => rfl }
    have hdisj : Disjoint (Finset.univ.filter fun p : α × Z => p.2 = z₀)
        (Finset.univ.filter fun p : α × Z => p.2 ≠ z₀) :=
      Finset.disjoint_filter.mpr fun _ _ h1 h2 => h2 h1
    have hunion : (Finset.univ.filter fun p : α × Z => p.2 = z₀) ∪
        (Finset.univ.filter fun p : α × Z => p.2 ≠ z₀) = Finset.univ := by
      ext p; simp [em]
    have htot := congrArg Finset.card hunion
    rw [Finset.card_union_of_disjoint hdisj, Finset.card_univ, ← Fintype.card_subtype,
      ← Fintype.card_subtype, h1] at htot
    omega
  let bPerp := stdOrthonormalBasis ℂ Wᗮ
  let e : {p : α × Z // p.2 ≠ z₀} ≃ Fin (Module.finrank ℂ Wᗮ) :=
    Fintype.equivOfCardEq (by rw [Fintype.card_fin, hcard_compl])
  let cols : (α × Z) → E := fun p =>
    if hz : p.2 = z₀ then v p.1 else (bPerp (e ⟨p, hz⟩) : E)
  have hcols_inner : ∀ q₁ q₂ : α × Z, inner ℂ (cols q₁) (cols q₂) = if q₁ = q₂ then 1 else 0 := by
    intro ⟨a₁, z₁⟩ ⟨a₂, z₂⟩
    dsimp only [cols]
    by_cases h1 : z₁ = z₀ <;> by_cases h2 : z₂ = z₀
    · simp only [h1, h2, ↓reduceDIte]
      subst h1 h2
      rw [hv_inner]
      simp
    · simp only [h1, h2, ↓reduceDIte]
      subst h1
      have hm1 : v a₁ ∈ W := Submodule.subset_span ⟨a₁, rfl⟩
      have hm2 : (bPerp (e ⟨(a₂, z₂), h2⟩) : E) ∈ Wᗮ := (bPerp (e ⟨(a₂, z₂), h2⟩)).2
      have hne : (a₁, z₁) ≠ (a₂, z₂) := fun h => h2 (congrArg Prod.snd h).symm
      simp only [hne, ↓reduceIte]
      exact Submodule.inner_right_of_mem_orthogonal hm1 hm2
    · simp only [h1, h2, ↓reduceDIte]
      subst h2
      have hm1 : (bPerp (e ⟨(a₁, z₁), h1⟩) : E) ∈ Wᗮ := (bPerp (e ⟨(a₁, z₁), h1⟩)).2
      have hm2 : v a₂ ∈ W := Submodule.subset_span ⟨a₂, rfl⟩
      have hne : (a₁, z₁) ≠ (a₂, z₂) := fun h => h1 (congrArg Prod.snd h)
      simp only [hne, ↓reduceIte]
      exact Submodule.inner_left_of_mem_orthogonal hm2 hm1
    · simp only [h1, h2, ↓reduceDIte]
      change inner ℂ (bPerp (e ⟨(a₁, z₁), h1⟩)) (bPerp (e ⟨(a₂, z₂), h2⟩)) = _
      rw [orthonormal_iff_ite.mp bPerp.orthonormal]
      by_cases heq : (a₁, z₁) = (a₂, z₂)
      · simp [heq]
      · have hne : e ⟨(a₁, z₁), h1⟩ ≠ e ⟨(a₂, z₂), h2⟩ :=
          fun h => heq (congrArg Subtype.val (e.injective h))
        simp [heq, hne]
  let U : Matrix (α × Z) (α × Z) ℂ := fun p q => (cols q).ofLp p
  have hU_left : Uᴴ * U = 1 := by
    ext q₁ q₂
    rw [Matrix.mul_apply]
    simp only [U, Matrix.one_apply]
    have hi := hcols_inner q₁ q₂
    rw [PiLp.inner_apply] at hi
    simp only [RCLike.inner_apply] at hi ⊢
    rw [← hi]
    refine Finset.sum_congr rfl fun p _ => mul_comm _ _
  have hU_mem : U ∈ Matrix.unitaryGroup (α × Z) ℂ := by
    rw [Matrix.mem_unitaryGroup_iff', Matrix.star_eq_conjTranspose]
    exact hU_left
  refine ⟨U, hU_mem, fun a₁ a₂ z => ?_⟩
  simp [U, cols, v]

/-- Chosen Kraus factor `R` satisfying `Rᴴ * R = P.meas y z`. -/
noncomputable def measFactor {X Y Z : Type*} [Fintype Z]
    (P : QuantumProtocol X Y Z) (y : Y) (z : Z) : Matrix (P.HB × Bool) (P.HB × Bool) ℂ :=
  Classical.choose (CStarAlgebra.nonneg_iff_eq_star_mul_self.mp (P.meas_posSemidef y z).nonneg)

private theorem measFactor_mul_self {X Y Z : Type*} [Fintype Z]
    (P : QuantumProtocol X Y Z) (y : Y) (z : Z) :
    (measFactor P y z)ᴴ * measFactor P y z = P.meas y z := by
  have h := Classical.choose_spec
    (CStarAlgebra.nonneg_iff_eq_star_mul_self.mp (P.meas_posSemidef y z).nonneg)
  simpa [measFactor, Matrix.star_eq_conjTranspose] using h.symm

/-- Chosen Naimark unitary matrix dilating the Kraus factors of a protocol's POVM at Bob's input
`y`. -/
noncomputable def naimarkU {X Y Z : Type*} [Fintype Z] [DecidableEq Z]
    (P : QuantumProtocol X Y Z) (z₀ : Z) (y : Y) :
    Matrix ((P.HB × Bool) × Z) ((P.HB × Bool) × Z) ℂ :=
  Classical.choose (exists_naimark_unitary z₀ (fun z => measFactor P y z) (by
    simp_rw [measFactor_mul_self]
    exact P.meas_sum_eq_one y))

private theorem naimarkU_mem_unitaryGroup {X Y Z : Type*} [Fintype Z] [DecidableEq Z]
    (P : QuantumProtocol X Y Z) (z₀ : Z) (y : Y) :
    naimarkU P z₀ y ∈ Matrix.unitaryGroup ((P.HB × Bool) × Z) ℂ :=
  (Classical.choose_spec (exists_naimark_unitary z₀ (fun z => measFactor P y z) (by
    simp_rw [measFactor_mul_self]
    exact P.meas_sum_eq_one y))).1

private theorem naimarkU_apply {X Y Z : Type*} [Fintype Z] [DecidableEq Z]
    (P : QuantumProtocol X Y Z) (z₀ : Z) (y : Y) (bc₁ bc₂ : P.HB × Bool) (z : Z) :
    naimarkU P z₀ y (bc₁, z) (bc₂, z₀) = measFactor P y z bc₁ bc₂ :=
  (Classical.choose_spec (exists_naimark_unitary z₀ (fun z => measFactor P y z) (by
    simp_rw [measFactor_mul_self]
    exact P.meas_sum_eq_one y))).2 bc₁ bc₂ z

/-! ### Unitary permutation, tensor-identity, and diagonal-POVM helpers -/

/-- Permutation matrix induced by a bijection `σ : Equiv.Perm ι`. -/
@[expose] def permMat {ι : Type*} [DecidableEq ι] (σ : Equiv.Perm ι) : Matrix ι ι ℂ :=
  fun i j => if i = σ j then 1 else 0

private theorem permMat_mem_unitaryGroup {ι : Type*} [Fintype ι] [DecidableEq ι]
    (σ : Equiv.Perm ι) : permMat σ ∈ Matrix.unitaryGroup ι ℂ := by
  rw [Matrix.mem_unitaryGroup_iff', Matrix.star_eq_conjTranspose]
  ext i j
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, permMat, Matrix.one_apply]
  rw [Finset.sum_eq_single (σ i)]
  · by_cases hij : i = j
    · subst hij; simp
    · have hne : σ i ≠ σ j := fun h => hij (σ.injective h)
      simp [hij, hne]
  · intro k _ hne; simp [hne]
  · intro h; exact absurd (Finset.mem_univ _) h

/-- Lift a unitary `U` on `A × Bool` to `(A × Anc) × Bool`, acting as identity on `Anc`. -/
@[expose] def liftWithAnc {A Anc : Type*} [DecidableEq Anc]
    (U : Matrix (A × Bool) (A × Bool) ℂ) : Matrix ((A × Anc) × Bool) ((A × Anc) × Bool) ℂ :=
  fun p q => if p.1.2 = q.1.2 then U (p.1.1, p.2) (q.1.1, q.2) else 0

private theorem liftWithAnc_mem_unitaryGroup {A Anc : Type*} [Fintype A] [DecidableEq A]
    [Fintype Anc] [DecidableEq Anc] {U : Matrix (A × Bool) (A × Bool) ℂ}
    (hU : U ∈ Matrix.unitaryGroup (A × Bool) ℂ) :
    liftWithAnc (Anc := Anc) U ∈ Matrix.unitaryGroup ((A × Anc) × Bool) ℂ := by
  have hleft : Uᴴ * U = 1 := by
    simpa [Matrix.star_eq_conjTranspose] using Matrix.mem_unitaryGroup_iff'.mp hU
  rw [Matrix.mem_unitaryGroup_iff', Matrix.star_eq_conjTranspose]
  ext ⟨⟨a₁, anc₁⟩, c₁⟩ ⟨⟨a₂, anc₂⟩, c₂⟩
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, liftWithAnc, Matrix.one_apply,
    Fintype.sum_prod_type]
  by_cases hanc : anc₁ = anc₂
  · subst hanc
    have hinner : ∀ a' : A,
        ∑ anc' : Anc, ∑ c' : Bool,
          star (if anc' = anc₁ then U (a', c') (a₁, c₁) else 0) *
            (if anc' = anc₁ then U (a', c') (a₂, c₂) else 0) =
        ∑ c' : Bool, star (U (a', c') (a₁, c₁)) * U (a', c') (a₂, c₂) := by
      intro a'
      rw [Finset.sum_eq_single anc₁]
      · simp
      · intro anc' _ hne; simp [hne]
      · intro h; exact absurd (Finset.mem_univ _) h
    simp_rw [hinner]
    have hsum : ∑ a' : A, ∑ c' : Bool, star (U (a', c') (a₁, c₁)) * U (a', c') (a₂, c₂) =
        (Uᴴ * U) (a₁, c₁) (a₂, c₂) := by
      simp [Matrix.mul_apply, Matrix.conjTranspose_apply, Fintype.sum_prod_type]
    rw [hsum, hleft, Matrix.one_apply]
    simp [Prod.mk.injEq]
  · simp only [Prod.mk.injEq, hanc, and_false, false_and, ↓reduceIte]
    refine Finset.sum_eq_zero fun a' _ => Finset.sum_eq_zero fun anc' _ =>
      Finset.sum_eq_zero fun c' _ => ?_
    by_cases h1 : anc' = anc₁
    · subst h1; simp [hanc]
    · simp [h1]

/-- Lift a unitary `U` on `(B × Bool) × Z` to `(B × (Bool × Z)) × Bool`, acting as identity on the
outer channel `Bool`. -/
@[expose] def liftNaimarkBob {B Z : Type*}
    (U : Matrix ((B × Bool) × Z) ((B × Bool) × Z) ℂ) :
    Matrix ((B × (Bool × Z)) × Bool) ((B × (Bool × Z)) × Bool) ℂ :=
  fun p q => if p.2 = q.2 then U ((p.1.1, p.1.2.1), p.1.2.2) ((q.1.1, q.1.2.1), q.1.2.2) else 0

private theorem liftNaimarkBob_mem_unitaryGroup {B Z : Type*} [Fintype B] [DecidableEq B]
    [Fintype Z] [DecidableEq Z] {U : Matrix ((B × Bool) × Z) ((B × Bool) × Z) ℂ}
    (hU : U ∈ Matrix.unitaryGroup ((B × Bool) × Z) ℂ) :
    liftNaimarkBob U ∈ Matrix.unitaryGroup ((B × (Bool × Z)) × Bool) ℂ := by
  have hleft : Uᴴ * U = 1 := by
    simpa [Matrix.star_eq_conjTranspose] using Matrix.mem_unitaryGroup_iff'.mp hU
  rw [Matrix.mem_unitaryGroup_iff', Matrix.star_eq_conjTranspose]
  ext ⟨⟨b₁, bc₁, z₁⟩, c₁⟩ ⟨⟨b₂, bc₂, z₂⟩, c₂⟩
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, liftNaimarkBob, Matrix.one_apply]
  by_cases hc : c₁ = c₂
  · subst hc
    rw [Fintype.sum_prod_type, Finset.sum_comm, Finset.sum_eq_single c₁]
    · simp only [↓reduceIte]
      let e : B × Bool × Z ≃ (B × Bool) × Z := Equiv.prodAssoc B Bool Z |>.symm
      rw [← Equiv.sum_comp e.symm]
      have hsum : ∑ p : (B × Bool) × Z,
            star (U (( (e.symm p).1, (e.symm p).2.1), (e.symm p).2.2) ((b₁, bc₁), z₁)) *
              U (( (e.symm p).1, (e.symm p).2.1), (e.symm p).2.2) ((b₂, bc₂), z₂) =
          (Uᴴ * U) ((b₁, bc₁), z₁) ((b₂, bc₂), z₂) := by
        simp [Matrix.mul_apply, Matrix.conjTranspose_apply, e]
      rw [hsum, hleft, Matrix.one_apply]
      simp [Prod.mk.injEq, and_assoc]
    · intro c' _ hne; simp [hne]
    · intro h; exact absurd (Finset.mem_univ _) h
  · simp only [Prod.mk.injEq, hc, and_false, ↓reduceIte]
    refine Finset.sum_eq_zero fun p _ => ?_
    by_cases h1 : p.2 = c₁
    · simp [h1, hc]
    · simp [h1]

/-- Diagonal projection matrix on `ι` for a Boolean predicate `P : ι → Bool`. -/
@[expose] def diagProjMat {ι : Type*} [DecidableEq ι] (P : ι → Bool) : Matrix ι ι ℂ :=
  fun i j => if i = j ∧ P i = true then 1 else 0

private theorem diagProjMat_posSemidef {ι : Type*} [Finite ι] [DecidableEq ι] (P : ι → Bool) :
    (diagProjMat P).PosSemidef := by
  have := Fintype.ofFinite ι
  have heq : diagProjMat P = (diagProjMat P)ᴴ * diagProjMat P := by
    ext i j
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, diagProjMat]
    rw [Finset.sum_eq_single i]
    · by_cases hij : i = j
      · subst hij; cases P i <;> simp
      · simp [hij]
    · intro k _ hne; simp [hne]
    · intro h; exact absurd (Finset.mem_univ _) h
  rw [heq]
  exact Matrix.posSemidef_conjTranspose_mul_self (diagProjMat P)

/-! ### Permutation involutions for bit transmission and verification -/

/-- Swap channel `C` with Bob's `Bool` ancilla inside `(B × (Bool × Z)) × Bool`. -/
@[expose] def swapBobChanEquiv {B Z : Type*} :
    Equiv.Perm ((B × (Bool × Z)) × Bool) where
  toFun p := ((p.1.1, (p.2, p.1.2.2)), p.1.2.1)
  invFun p := ((p.1.1, (p.2, p.1.2.2)), p.1.2.1)
  left_inv _ := rfl
  right_inv _ := rfl

/-- Bob XORs bit `r` of `e z` into channel `C`. -/
@[expose] def bobXorBitEquiv {B Z : Type*} {k : ℕ} (e : Z ≃ BitString k) (r : Fin k) :
    Equiv.Perm ((B × (Bool × Z)) × Bool) where
  toFun p := (p.1, xor p.2 (e p.1.2.2 r))
  invFun p := (p.1, xor p.2 (e p.1.2.2 r))
  left_inv p := by simp
  right_inv p := by simp

/-- Alice swaps channel `C` with bit `r` of her `BitString k` ancilla. -/
@[expose] def aliceSwapBitEquiv {A : Type*} {k : ℕ} (r : Fin k) :
    Equiv.Perm ((A × BitString k) × Bool) where
  toFun p := ((p.1.1, Function.update p.1.2 r p.2), p.1.2 r)
  invFun p := ((p.1.1, Function.update p.1.2 r p.2), p.1.2 r)
  left_inv p := by
    ext
    · rfl
    · rename_i i
      by_cases hi : i = r <;> simp [hi]
    · simp
  right_inv p := by
    ext
    · rfl
    · rename_i i
      by_cases hi : i = r <;> simp [hi]
    · simp

/-- Alice XORs `pA x (e.symm anc)` into channel `C`. -/
@[expose] def aliceXorPredEquiv {X A Z : Type*} {k : ℕ} (e : Z ≃ BitString k)
    (pA : X → Z → Bool) (x : X) : Equiv.Perm ((A × BitString k) × Bool) where
  toFun p := (p.1, xor p.2 (pA x (e.symm p.1.2)))
  invFun p := (p.1, xor p.2 (pA x (e.symm p.1.2)))
  left_inv p := by simp
  right_inv p := by simp

/-! ### Verified quantum protocol `QuantumProtocol.verifyPred` -/

namespace QuantumProtocol

variable {X Y : Type*} {Z : Type} [Fintype Z] [DecidableEq Z]

private theorem stateAt_congr {Z' : Type*} [Fintype Z'] (P : QuantumProtocol X Y Z') (x : X)
    (y : Y) {k₁ k₂ : ℕ} (hk : k₁ = k₂) (h1 : k₁ ≤ P.qubits) (h2 : k₂ ≤ P.qubits) :
    P.stateAt x y k₁ h1 = P.stateAt x y k₂ h2 := by
  subst hk
  rfl

/-- Given a quantum protocol `P : QuantumProtocol X Y Z`, a bijection `e : Z ≃ BitString k`, and
local Boolean checks `pA : X → Z → Bool`, `pB : Y → Z → Bool`, build a quantum protocol
`P.verifyPred e pA pB : QuantumProtocol X Y (Option Z)` using `P.qubits + 2 * k + 3` qubits that
outputs `some z` with probability `P.outProb x y z` when `pA x z ∧ pB y z` holds and `0` otherwise,
and outputs `none` otherwise. -/
@[expose] noncomputable def verifyPred {k : ℕ} (P : QuantumProtocol X Y Z)
    (e : Z ≃ BitString k) (pA : X → Z → Bool) (pB : Y → Z → Bool) :
    QuantumProtocol X Y (Option Z) where
  HA := P.HA × BitString k
  HB := P.HB × (Bool × Z)
  instFintypeHA := inferInstance
  instFintypeHB := inferInstance
  instDecEqHA := inferInstance
  instDecEqHB := inferInstance
  qubits := P.qubits + 2 * k + 3
  init := WithLp.toLp 2 fun p =>
    if p.1.2 = (fun _ => false) ∧ p.2.2 = (false, e.symm (fun _ => false)) then
      P.init.ofLp (p.1.1, p.2.1)
    else 0
  init_norm := by
    have hsq : ‖WithLp.toLp 2 (fun p : (P.HA × BitString k) × (P.HB × Bool × Z) =>
        if p.1.2 = (fun _ => false) ∧ p.2.2 = (false, e.symm (fun _ => false)) then
          P.init.ofLp (p.1.1, p.2.1)
        else 0)‖ ^ 2 = 1 := by
      rw [EuclideanSpace.norm_sq_eq]
      simp only [Fintype.sum_prod_type]
      have hinner : ∀ a : P.HA,
          ∑ ancA : BitString k, ∑ b : P.HB, ∑ bc : Bool, ∑ z : Z,
            ‖if ancA = (fun _ => false) ∧ (bc, z) = (false, e.symm (fun _ => false)) then
              P.init.ofLp (a, b) else 0‖ ^ 2 =
          ∑ b : P.HB, ‖P.init.ofLp (a, b)‖ ^ 2 := by
        intro a
        rw [Finset.sum_eq_single (fun _ => false)]
        · refine Finset.sum_congr rfl fun b _ => ?_
          rw [Finset.sum_eq_single false]
          · rw [Finset.sum_eq_single (e.symm (fun _ => false))]
            · simp
            · intro z _ hne; simp [hne]
            · intro h; exact absurd (Finset.mem_univ _) h
          · intro bc _ hne
            exact Finset.sum_eq_zero fun z _ => by simp [hne]
          · intro h; exact absurd (Finset.mem_univ _) h
        · intro ancA _ hne
          exact Finset.sum_eq_zero fun b _ => Finset.sum_eq_zero fun bc _ =>
            Finset.sum_eq_zero fun z _ => by simp [hne]
        · intro h; exact absurd (Finset.mem_univ _) h
      simp_rw [hinner]
      rw [← Fintype.sum_prod_type', ← EuclideanSpace.norm_sq_eq, P.init_norm, one_pow]
    have hnn : 0 ≤ ‖WithLp.toLp 2 (fun p : (P.HA × BitString k) × (P.HB × Bool × Z) =>
        if p.1.2 = (fun _ => false) ∧ p.2.2 = (false, e.symm (fun _ => false)) then
          P.init.ofLp (p.1.1, p.2.1)
        else 0)‖ := norm_nonneg _
    nlinarith
  speaker t :=
    if h1 : t.val < P.qubits then P.speaker ⟨t.val, h1⟩
    else if t.val = P.qubits then true
    else if t.val = P.qubits + 1 then true
    else if t.val < P.qubits + 2 + 2 * k then
      decide ((t.val - (P.qubits + 2)) % 2 = 0)
    else false
  aliceU t x :=
    if h1 : t.val < P.qubits then
      liftWithAnc (P.aliceU ⟨t.val, h1⟩ x)
    else if h2 : t.val < P.qubits + 2 then 1
    else if h3 : t.val < P.qubits + 2 + 2 * k then
      if (t.val - (P.qubits + 2)) % 2 = 1 then
        permMat (aliceSwapBitEquiv ⟨(t.val - (P.qubits + 2)) / 2, by omega⟩)
      else 1
    else
      permMat (aliceXorPredEquiv e pA x)
  bobU t y :=
    if h1 : t.val < P.qubits then
      liftWithAnc (P.bobU ⟨t.val, h1⟩ y)
    else if h2 : t.val = P.qubits then
      permMat swapBobChanEquiv
    else if h2' : t.val = P.qubits + 1 then
      liftNaimarkBob (naimarkU P (e.symm (fun _ => false)) y)
    else if h3 : t.val < P.qubits + 2 + 2 * k then
      if (t.val - (P.qubits + 2)) % 2 = 0 then
        permMat (bobXorBitEquiv e ⟨(t.val - (P.qubits + 2)) / 2, by omega⟩)
      else 1
    else 1
  aliceU_unitary t x := by
    split_ifs
    · exact liftWithAnc_mem_unitaryGroup (P.aliceU_unitary _ x)
    · exact (Matrix.unitaryGroup _ ℂ).one_mem
    · exact permMat_mem_unitaryGroup _
    · exact (Matrix.unitaryGroup _ ℂ).one_mem
    · exact permMat_mem_unitaryGroup _
  bobU_unitary t y := by
    split_ifs
    · exact liftWithAnc_mem_unitaryGroup (P.bobU_unitary _ y)
    · exact permMat_mem_unitaryGroup _
    · exact liftNaimarkBob_mem_unitaryGroup (naimarkU_mem_unitaryGroup P _ y)
    · exact permMat_mem_unitaryGroup _
    · exact (Matrix.unitaryGroup _ ℂ).one_mem
    · exact (Matrix.unitaryGroup _ ℂ).one_mem
  meas y
    | some z => diagProjMat fun p => decide (p.1.2.2 = z ∧ pB y z = true ∧ p.2 = true)
    | none => diagProjMat fun p => decide (¬(pB y p.1.2.2 = true ∧ p.2 = true))
  meas_posSemidef y o := by
    cases o <;> exact diagProjMat_posSemidef _
  meas_sum_eq_one y := by
    ext p q
    simp only [Matrix.sum_apply, Fintype.sum_option, diagProjMat, Matrix.one_apply]
    by_cases hpq : p = q
    · subst hpq
      simp only [true_and, ↓reduceIte]
      by_cases hok : pB y p.1.2.2 = true ∧ p.2 = true
      · have hnone : ¬¬(pB y p.1.2.2 = true ∧ p.2 = true) := not_not.mpr hok
        simp only [hnone, decide_false, Bool.false_eq_true, ↓reduceIte, zero_add]
        rw [Finset.sum_eq_single p.1.2.2]
        · simp [hok]
        · intro z _ hne; simp [hne.symm]
        · intro h; exact absurd (Finset.mem_univ _) h
      · simp only [eq_false hok, not_false_eq_true, decide_true, ↓reduceIte]
        have hzero : ∑ z : Z, (if decide (p.1.2.2 = z ∧ pB y z = true ∧ p.2 = true) = true
            then (1 : ℂ) else 0) = 0 := by
          refine Finset.sum_eq_zero fun z _ => ?_
          by_cases hz : p.1.2.2 = z
          · subst hz; simp [hok]
          · simp [hz]
        rw [hzero, add_zero]
    · simp only [hpq, false_and, ↓reduceIte, Finset.sum_const_zero, add_zero]

@[simp] theorem qubits_verifyPred {k : ℕ} (P : QuantumProtocol X Y Z) (e : Z ≃ BitString k)
    (pA : X → Z → Bool) (pB : Y → Z → Bool) :
    (P.verifyPred e pA pB).qubits = P.qubits + 2 * k + 3 :=
  rfl

private theorem stateAt_verifyPred_phase1 {k : ℕ} (P : QuantumProtocol X Y Z)
    (e : Z ≃ BitString k) (pA : X → Z → Bool) (pB : Y → Z → Bool) (x : X) (y : Y)
    (s : ℕ) (hs : s ≤ P.qubits)
    (a : P.HA) (ancA : BitString k) (b : P.HB) (bc : Bool) (z : Z) (c : Bool) :
    ((P.verifyPred e pA pB).stateAt x y s (by simp; omega)).ofLp
        ((a, ancA), (b, bc, z), c) =
      if ancA = (fun _ => false) ∧ (bc, z) = (false, e.symm (fun _ => false)) then
        (P.stateAt x y s hs).ofLp (a, b, c)
      else 0 := by
  induction s generalizing a b c with
  | zero =>
    change (if c = false then (if ancA = (fun _ => false) ∧
        (bc, z) = (false, e.symm (fun _ => false)) then P.init.ofLp (a, b) else 0) else 0) =
      if ancA = (fun _ => false) ∧ (bc, z) = (false, e.symm (fun _ => false)) then
        (if c = false then P.init.ofLp (a, b) else 0) else 0
    split_ifs <;> simp
  | succ s ih =>
    have hs_lt : s < P.qubits := hs
    simp only [stateAt_succ]
    have hsp : (P.verifyPred e pA pB).speaker ⟨s, by simp; omega⟩ = P.speaker ⟨s, hs_lt⟩ := by
      simp [verifyPred, hs_lt]
    rw [hsp]
    by_cases hbool : P.speaker ⟨s, hs_lt⟩ = false
    · simp only [hbool, ↓reduceIte]
      have halice : (P.verifyPred e pA pB).aliceU ⟨s, by simp; omega⟩ x =
          liftWithAnc (P.aliceU ⟨s, hs_lt⟩ x) := by simp [verifyPred, hs_lt]
      rw [halice]
      simp only [applyAlice_ofLp]
      change ∑ p : P.HA × BitString k, ∑ c' : Bool,
          (if ancA = p.2 then P.aliceU ⟨s, hs_lt⟩ x (a, c) (p.1, c') else 0) *
            ((P.verifyPred e pA pB).stateAt x y s _).ofLp (p, (b, bc, z), c') = _
      rw [Fintype.sum_prod_type, Finset.sum_comm, Finset.sum_eq_single ancA]
      · simp only [↓reduceIte]
        have hstep : ∑ a' : P.HA, ∑ c' : Bool,
            P.aliceU ⟨s, hs_lt⟩ x (a, c) (a', c') *
              ((P.verifyPred e pA pB).stateAt x y s _).ofLp ((a', ancA), (b, bc, z), c') =
            ∑ a' : P.HA, ∑ c' : Bool,
              P.aliceU ⟨s, hs_lt⟩ x (a, c) (a', c') *
                (if ancA = (fun _ => false) ∧ (bc, z) = (false, e.symm (fun _ => false)) then
                  (P.stateAt x y s (Nat.le_of_succ_le hs)).ofLp (a', b, c')
                else 0) :=
          Finset.sum_congr rfl fun a' _ => Finset.sum_congr rfl fun c' _ => by
            rw [ih (Nat.le_of_succ_le hs)]
        refine hstep.trans ?_
        split_ifs with hcond
        · rfl
        · simp
      · intro anc' _ hne; simp [hne.symm]
      · intro h; exact absurd (Finset.mem_univ _) h
    · simp only [hbool, Bool.true_eq_false, ↓reduceIte]
      have hbob : (P.verifyPred e pA pB).bobU ⟨s, by simp; omega⟩ y =
          liftWithAnc (P.bobU ⟨s, hs_lt⟩ y) := by simp [verifyPred, hs_lt]
      rw [hbob]
      simp only [applyBob_ofLp]
      change ∑ p : P.HB × Bool × Z, ∑ c' : Bool,
          (if (bc, z) = p.2 then P.bobU ⟨s, hs_lt⟩ y (b, c) (p.1, c') else 0) *
            ((P.verifyPred e pA pB).stateAt x y s _).ofLp ((a, ancA), p, c') = _
      rw [Fintype.sum_prod_type, Finset.sum_comm, Finset.sum_eq_single (bc, z)]
      · simp only [↓reduceIte]
        have hstep : ∑ b' : P.HB, ∑ c' : Bool,
            P.bobU ⟨s, hs_lt⟩ y (b, c) (b', c') *
              ((P.verifyPred e pA pB).stateAt x y s _).ofLp ((a, ancA), (b', bc, z), c') =
            ∑ b' : P.HB, ∑ c' : Bool,
              P.bobU ⟨s, hs_lt⟩ y (b, c) (b', c') *
                (if ancA = (fun _ => false) ∧ (bc, z) = (false, e.symm (fun _ => false)) then
                  (P.stateAt x y s (Nat.le_of_succ_le hs)).ofLp (a, b', c')
                else 0) :=
          Finset.sum_congr rfl fun b' _ => Finset.sum_congr rfl fun c' _ => by
            rw [ih (Nat.le_of_succ_le hs)]
        refine hstep.trans ?_
        split_ifs with hcond
        · rfl
        · simp
      · intro anc' _ hne; simp [hne.symm]
      · intro h; exact absurd (Finset.mem_univ _) h

/-- Amplitude of `P.finalState` after applying `measFactor P y z` on Bob's register. -/
private noncomputable def branchAmp (P : QuantumProtocol X Y Z) (x : X) (y : Y)
    (a : P.HA) (b : P.HB) (bc : Bool) (z : Z) : ℂ :=
  ∑ b' : P.HB, ∑ c' : Bool,
    measFactor P y z (b, bc) (b', c') * (P.finalState x y).ofLp (a, b', c')

private theorem stateAt_verifyPred_after_naimark {k : ℕ} (P : QuantumProtocol X Y Z)
    (e : Z ≃ BitString k) (pA : X → Z → Bool) (pB : Y → Z → Bool) (x : X) (y : Y)
    (a : P.HA) (ancA : BitString k) (b : P.HB) (bc : Bool) (z : Z) (c : Bool) :
    ((P.verifyPred e pA pB).stateAt x y (P.qubits + 2) (by simp; omega)).ofLp
        ((a, ancA), (b, bc, z), c) =
      if ancA = (fun _ => false) ∧ c = false then branchAmp P x y a b bc z else 0 := by
  have hswap : ∀ b' bc' z' c',
      ((P.verifyPred e pA pB).stateAt x y (P.qubits + 1) (by simp; omega)).ofLp
          ((a, ancA), (b', bc', z'), c') =
        if ancA = (fun _ => false) ∧ c' = false ∧ z' = e.symm (fun _ => false) then
          (P.finalState x y).ofLp (a, b', bc')
        else 0 := by
    intro b' bc' z' c'
    rw [stateAt_succ]
    have hsp : (P.verifyPred e pA pB).speaker ⟨P.qubits, by simp; omega⟩ = true := by
      simp [verifyPred]
    have hbob : (P.verifyPred e pA pB).bobU ⟨P.qubits, by simp; omega⟩ y =
        permMat swapBobChanEquiv := by simp [verifyPred]
    rw [hsp]
    simp only [Bool.true_eq_false, ↓reduceIte]
    rw [hbob]
    change ∑ p : P.HB × Bool × Z, ∑ c'' : Bool,
        (if ((b', bc', z'), c') = swapBobChanEquiv (p, c'') then (1 : ℂ) else 0) *
          ((P.verifyPred e pA pB).stateAt x y P.qubits _).ofLp ((a, ancA), p, c'') = _
    rw [← Fintype.sum_prod_type', Finset.sum_eq_single (swapBobChanEquiv ((b', bc', z'), c'))]
    · rw [Prod.mk.eta]
      have hinv : ((b', bc', z'), c') =
          swapBobChanEquiv (swapBobChanEquiv ((b', bc', z'), c')) := rfl
      simp only [eq_true hinv, ↓reduceIte, one_mul]
      change ((P.verifyPred e pA pB).stateAt x y P.qubits _).ofLp
        ((a, ancA), (b', c', z'), bc') = _
      rw [stateAt_verifyPred_phase1 P e pA pB x y P.qubits le_rfl]
      simp only [finalState_eq_stateAt, Prod.mk.injEq]
    · intro q _ hne
      have hne' : ((b', bc', z'), c') ≠ swapBobChanEquiv q := fun h => hne (by
        rw [← swapBobChanEquiv.left_inv q]
        exact (congrArg swapBobChanEquiv h).symm)
      simp [hne']
    · intro h; exact absurd (Finset.mem_univ _) h
  change ((P.verifyPred e pA pB).stateAt x y ((P.qubits + 1) + 1) _).ofLp
    ((a, ancA), (b, bc, z), c) = _
  rw [stateAt_succ]
  have hsp : (P.verifyPred e pA pB).speaker ⟨P.qubits + 1, by simp; omega⟩ = true := by
    simp [verifyPred]
  have hbob : (P.verifyPred e pA pB).bobU ⟨P.qubits + 1, by simp; omega⟩ y =
      liftNaimarkBob (naimarkU P (e.symm (fun _ => false)) y) := by simp [verifyPred]
  rw [hsp]
  simp only [Bool.true_eq_false, ↓reduceIte, hbob]
  change ∑ p : P.HB × Bool × Z, ∑ c' : Bool,
      (if c = c' then naimarkU P (e.symm (fun _ => false)) y ((b, bc), z) ((p.1, p.2.1), p.2.2)
        else 0) *
        ((P.verifyPred e pA pB).stateAt x y (P.qubits + 1) _).ofLp ((a, ancA), p, c') = _
  rw [Finset.sum_comm, Finset.sum_eq_single c]
  · simp only [↓reduceIte, Fintype.sum_prod_type]
    have hstep : ∀ b' : P.HB, ∀ bc' : Bool, ∀ z' : Z,
        naimarkU P (e.symm (fun _ => false)) y ((b, bc), z) ((b', bc'), z') *
          ((P.verifyPred e pA pB).stateAt x y (P.qubits + 1) _).ofLp
            ((a, ancA), (b', bc', z'), c) =
        naimarkU P (e.symm (fun _ => false)) y ((b, bc), z) ((b', bc'), z') *
          (if ancA = (fun _ => false) ∧ c = false ∧ z' = e.symm (fun _ => false) then
            (P.finalState x y).ofLp (a, b', bc') else 0) :=
      fun b' bc' z' => by rw [hswap b' bc' z' c]
    simp_rw [hstep]
    by_cases hcond : ancA = (fun _ => false) ∧ c = false
    · simp only [hcond, true_and, ↓reduceIte, branchAmp]
      refine Finset.sum_congr rfl fun b' _ => Finset.sum_congr rfl fun bc' _ => ?_
      rw [Finset.sum_eq_single (e.symm (fun _ => false))]
      · simp only [↓reduceIte, naimarkU_apply]
      · intro z' _ hne; simp [hne]
      · intro h; exact absurd (Finset.mem_univ _) h
    · simp only [hcond, ↓reduceIte]
      refine Finset.sum_eq_zero fun b' _ => Finset.sum_eq_zero fun bc' _ =>
        Finset.sum_eq_zero fun z' _ => ?_
      have hnot : ¬(ancA = (fun _ => false) ∧ c = false ∧ z' = e.symm (fun _ => false)) :=
        fun ⟨h1, h2, _⟩ => hcond ⟨h1, h2⟩
      simp [hnot]
  · intro c' _ hne; simp [hne.symm]
  · intro h; exact absurd (Finset.mem_univ _) h

/-- Helper bitstring matching `e z` on coordinates `< r` and `false` on coordinates `≥ r`. -/
private def prefixBits {k : ℕ} (v : BitString k) (r : ℕ) : BitString k :=
  fun i => if i.val < r then v i else false

private theorem stateAt_verifyPred_sendBits {k : ℕ} (P : QuantumProtocol X Y Z)
    (e : Z ≃ BitString k) (pA : X → Z → Bool) (pB : Y → Z → Bool) (x : X) (y : Y)
    (r : ℕ) (hr : r ≤ k)
    (a : P.HA) (ancA : BitString k) (b : P.HB) (bc : Bool) (z : Z) (c : Bool) :
    ((P.verifyPred e pA pB).stateAt x y (P.qubits + 2 + 2 * r) (by simp; omega)).ofLp
        ((a, ancA), (b, bc, z), c) =
      if ancA = prefixBits (e z) r ∧ c = false then branchAmp P x y a b bc z else 0 := by
  induction r generalizing ancA c with
  | zero =>
    have h0 : prefixBits (e z) 0 = fun _ => false := by funext i; simp [prefixBits]
    rw [h0]
    exact stateAt_verifyPred_after_naimark P e pA pB x y a ancA b bc z c
  | succ r ih =>
    have hr_lt : r < k := hr
    have hstep1 : ∀ ancA' c',
        ((P.verifyPred e pA pB).stateAt x y (P.qubits + 2 + 2 * r + 1) (by simp; omega)).ofLp
            ((a, ancA'), (b, bc, z), c') =
          if ancA' = prefixBits (e z) r ∧ c' = e z ⟨r, hr_lt⟩ then
            branchAmp P x y a b bc z
          else 0 := by
      intro ancA' c'
      rw [stateAt_succ]
      have hlt : P.qubits + 2 + 2 * r < P.qubits + 2 + 2 * k := by omega
      have hmod : (P.qubits + 2 + 2 * r - (P.qubits + 2)) % 2 = 0 := by omega
      have hdiv : (P.qubits + 2 + 2 * r - (P.qubits + 2)) / 2 = r := by omega
      have hsp : (P.verifyPred e pA pB).speaker ⟨P.qubits + 2 + 2 * r, by simp; omega⟩ = true := by
        simp only [verifyPred, show ¬P.qubits + 2 + 2 * r < P.qubits by omega,
          show P.qubits + 2 + 2 * r ≠ P.qubits by omega,
          show P.qubits + 2 + 2 * r ≠ P.qubits + 1 by omega, hlt, ↓reduceDIte, ↓reduceIte, hmod,
          decide_true]
      have hbob : (P.verifyPred e pA pB).bobU ⟨P.qubits + 2 + 2 * r, by simp; omega⟩ y =
          permMat (bobXorBitEquiv e ⟨r, hr_lt⟩) := by
        simp only [verifyPred, show ¬P.qubits + 2 + 2 * r < P.qubits by omega,
          show P.qubits + 2 + 2 * r ≠ P.qubits by omega,
          show P.qubits + 2 + 2 * r ≠ P.qubits + 1 by omega, hlt, ↓reduceDIte, ↓reduceIte, hmod]
        congr 2; exact Fin.ext hdiv
      rw [hsp]
      simp only [Bool.true_eq_false, ↓reduceIte, hbob]
      change ∑ p : P.HB × Bool × Z, ∑ c'' : Bool,
          (if ((b, bc, z), c') = bobXorBitEquiv e ⟨r, hr_lt⟩ (p, c'') then (1 : ℂ) else 0) *
            ((P.verifyPred e pA pB).stateAt x y (P.qubits + 2 + 2 * r) _).ofLp
              ((a, ancA'), p, c'') = _
      rw [← Fintype.sum_prod_type',
        Finset.sum_eq_single (bobXorBitEquiv e ⟨r, hr_lt⟩ ((b, bc, z), c'))]
      · rw [Prod.mk.eta]
        have hinv : ((b, bc, z), c') =
            bobXorBitEquiv e ⟨r, hr_lt⟩ (bobXorBitEquiv e ⟨r, hr_lt⟩ ((b, bc, z), c')) :=
          ((bobXorBitEquiv e ⟨r, hr_lt⟩).right_inv _).symm
        simp only [eq_true hinv, ↓reduceIte, one_mul]
        change ((P.verifyPred e pA pB).stateAt x y (P.qubits + 2 + 2 * r) _).ofLp
          ((a, ancA'), (b, bc, z), xor c' (e z ⟨r, hr_lt⟩)) = _
        rw [ih (Nat.le_of_succ_le hr) ancA' (xor c' (e z ⟨r, hr_lt⟩))]
        have hxor : xor c' (e z ⟨r, hr_lt⟩) = false ↔ c' = e z ⟨r, hr_lt⟩ := by
          cases c' <;> cases e z ⟨r, hr_lt⟩ <;> decide
        simp only [hxor]
      · intro q _ hne
        have hne' : ((b, bc, z), c') ≠ bobXorBitEquiv e ⟨r, hr_lt⟩ q := fun h => hne (by
          rw [← (bobXorBitEquiv e ⟨r, hr_lt⟩).left_inv q]
          exact (congrArg (bobXorBitEquiv e ⟨r, hr_lt⟩) h).symm)
        simp [hne']
      · intro h; exact absurd (Finset.mem_univ _) h
    have hidx : P.qubits + 2 + 2 * (r + 1) = (P.qubits + 2 + 2 * r + 1) + 1 := by omega
    rw [stateAt_congr _ x y hidx (by simp; omega) (by simp; omega)]
    rw [stateAt_succ]
    have hlt : P.qubits + 2 + 2 * r + 1 < P.qubits + 2 + 2 * k := by omega
    have hmod : (P.qubits + 2 + 2 * r + 1 - (P.qubits + 2)) % 2 = 1 := by omega
    have hdiv : (P.qubits + 2 + 2 * r + 1 - (P.qubits + 2)) / 2 = r := by omega
    have hsp : (P.verifyPred e pA pB).speaker
        ⟨P.qubits + 2 + 2 * r + 1, by simp; omega⟩ = false := by
      simp only [verifyPred, show ¬P.qubits + 2 + 2 * r + 1 < P.qubits by omega,
        show P.qubits + 2 + 2 * r + 1 ≠ P.qubits by omega,
        show P.qubits + 2 + 2 * r + 1 ≠ P.qubits + 1 by omega, hlt, ↓reduceDIte, ↓reduceIte, hmod,
        show (1 : ℕ) ≠ 0 by decide, decide_false]
    have halice : (P.verifyPred e pA pB).aliceU
        ⟨P.qubits + 2 + 2 * r + 1, by simp; omega⟩ x =
        permMat (aliceSwapBitEquiv ⟨r, hr_lt⟩) := by
      simp only [verifyPred, show ¬P.qubits + 2 + 2 * r + 1 < P.qubits by omega,
        show ¬P.qubits + 2 + 2 * r + 1 < P.qubits + 2 by omega, hlt, ↓reduceDIte, hmod, ↓reduceIte]
      congr 2; exact Fin.ext hdiv
    rw [hsp]
    simp only [↓reduceIte, halice]
    change ∑ p : P.HA × BitString k, ∑ c'' : Bool,
        (if ((a, ancA), c) = aliceSwapBitEquiv ⟨r, hr_lt⟩ (p, c'') then (1 : ℂ) else 0) *
          ((P.verifyPred e pA pB).stateAt x y (P.qubits + 2 + 2 * r + 1) _).ofLp
            (p, (b, bc, z), c'') = _
    rw [← Fintype.sum_prod_type',
      Finset.sum_eq_single (aliceSwapBitEquiv ⟨r, hr_lt⟩ ((a, ancA), c))]
    · rw [Prod.mk.eta]
      have hinv : ((a, ancA), c) =
          aliceSwapBitEquiv ⟨r, hr_lt⟩ (aliceSwapBitEquiv ⟨r, hr_lt⟩ ((a, ancA), c)) :=
        ((aliceSwapBitEquiv ⟨r, hr_lt⟩).right_inv _).symm
      simp only [eq_true hinv, ↓reduceIte, one_mul]
      change ((P.verifyPred e pA pB).stateAt x y (P.qubits + 2 + 2 * r + 1) _).ofLp
        ((a, Function.update ancA ⟨r, hr_lt⟩ c), (b, bc, z), ancA ⟨r, hr_lt⟩) = _
      rw [hstep1 (Function.update ancA ⟨r, hr_lt⟩ c) (ancA ⟨r, hr_lt⟩)]
      have heq_cond : (Function.update ancA ⟨r, hr_lt⟩ c = prefixBits (e z) r ∧
            ancA ⟨r, hr_lt⟩ = e z ⟨r, hr_lt⟩) ↔
          (ancA = prefixBits (e z) (r + 1) ∧ c = false) := by
        constructor
        · rintro ⟨hupd, hbit⟩
          refine ⟨funext fun i => ?_, ?_⟩
          · by_cases hi : i = ⟨r, hr_lt⟩
            · subst hi; simp [prefixBits, hbit]
            · have := congrFun hupd i
              rw [Function.update_of_ne hi] at this
              rw [this]
              simp only [prefixBits]
              have hne : i.val ≠ r := fun h => hi (Fin.ext h)
              by_cases hlt' : i.val < r
              · simp [hlt', show i.val < r + 1 by omega]
              · simp [hlt', show ¬i.val < r + 1 by omega]
          · have := congrFun hupd ⟨r, hr_lt⟩
            simpa [prefixBits] using this
        · rintro ⟨hanc, hc⟩
          subst hanc hc
          refine ⟨funext fun i => ?_, by simp [prefixBits]⟩
          by_cases hi : i = ⟨r, hr_lt⟩
          · subst hi; simp [prefixBits]
          · rw [Function.update_of_ne hi]
            simp only [prefixBits]
            have hne : i.val ≠ r := fun h => hi (Fin.ext h)
            by_cases hlt' : i.val < r
            · simp [hlt', show i.val < r + 1 by omega]
            · simp [hlt', show ¬i.val < r + 1 by omega]
      simp only [heq_cond]
    · intro q _ hne
      have hne' : ((a, ancA), c) ≠ aliceSwapBitEquiv ⟨r, hr_lt⟩ q := fun h => hne (by
        rw [← (aliceSwapBitEquiv ⟨r, hr_lt⟩).left_inv q]
        exact (congrArg (aliceSwapBitEquiv ⟨r, hr_lt⟩) h).symm)
      simp [hne']
    · intro h; exact absurd (Finset.mem_univ _) h

private theorem finalState_verifyPred {k : ℕ} (P : QuantumProtocol X Y Z)
    (e : Z ≃ BitString k) (pA : X → Z → Bool) (pB : Y → Z → Bool) (x : X) (y : Y)
    (a : P.HA) (ancA : BitString k) (b : P.HB) (bc : Bool) (z : Z) (c : Bool) :
    ((P.verifyPred e pA pB).finalState x y).ofLp ((a, ancA), (b, bc, z), c) =
      if ancA = e z ∧ c = pA x z then branchAmp P x y a b bc z else 0 := by
  rw [finalState_eq_stateAt]
  have hidx : (P.verifyPred e pA pB).qubits = (P.qubits + 2 + 2 * k) + 1 := by
    simp [qubits_verifyPred]; omega
  rw [stateAt_congr _ x y hidx le_rfl (by simp; omega)]
  rw [stateAt_succ]
  have hsp : (P.verifyPred e pA pB).speaker ⟨P.qubits + 2 + 2 * k, by simp; omega⟩ = false := by
    simp only [verifyPred, show ¬P.qubits + 2 + 2 * k < P.qubits by omega,
      show P.qubits + 2 + 2 * k ≠ P.qubits by omega,
      show P.qubits + 2 + 2 * k ≠ P.qubits + 1 by omega,
      show ¬P.qubits + 2 + 2 * k < P.qubits + 2 + 2 * k by omega, ↓reduceDIte, ↓reduceIte]
  have halice : (P.verifyPred e pA pB).aliceU ⟨P.qubits + 2 + 2 * k, by simp; omega⟩ x =
      permMat (aliceXorPredEquiv e pA x) := by
    simp only [verifyPred, show ¬P.qubits + 2 + 2 * k < P.qubits by omega,
      show ¬P.qubits + 2 + 2 * k < P.qubits + 2 by omega,
      show ¬P.qubits + 2 + 2 * k < P.qubits + 2 + 2 * k by omega, ↓reduceDIte]
  rw [hsp]
  simp only [↓reduceIte, halice]
  change ∑ p : P.HA × BitString k, ∑ c'' : Bool,
      (if ((a, ancA), c) = aliceXorPredEquiv e pA x (p, c'') then (1 : ℂ) else 0) *
        ((P.verifyPred e pA pB).stateAt x y (P.qubits + 2 + 2 * k) _).ofLp
          (p, (b, bc, z), c'') = _
  rw [← Fintype.sum_prod_type',
    Finset.sum_eq_single (aliceXorPredEquiv e pA x ((a, ancA), c))]
  · rw [Prod.mk.eta]
    have hinv : ((a, ancA), c) =
        aliceXorPredEquiv e pA x (aliceXorPredEquiv e pA x ((a, ancA), c)) :=
      ((aliceXorPredEquiv e pA x).right_inv _).symm
    simp only [eq_true hinv, ↓reduceIte, one_mul]
    change ((P.verifyPred e pA pB).stateAt x y (P.qubits + 2 + 2 * k) _).ofLp
      ((a, ancA), (b, bc, z), xor c (pA x (e.symm ancA))) = _
    rw [stateAt_verifyPred_sendBits P e pA pB x y k le_rfl]
    have hpref : prefixBits (e z) k = e z := by funext i; simp [prefixBits, i.isLt]
    rw [hpref]
    by_cases hanc : ancA = e z
    · subst hanc
      simp only [true_and, Equiv.symm_apply_apply]
      have hxor : xor c (pA x z) = false ↔ c = pA x z := by
        cases c <;> cases pA x z <;> decide
      simp only [hxor]
    · simp [hanc]
  · intro q _ hne
    have hne' : ((a, ancA), c) ≠ aliceXorPredEquiv e pA x q := fun h => hne (by
      rw [← (aliceXorPredEquiv e pA x).left_inv q]
      exact (congrArg (aliceXorPredEquiv e pA x) h).symm)
    simp [hne']
  · intro h; exact absurd (Finset.mem_univ _) h

omit [DecidableEq Z] in
private theorem sum_branchAmp_norm_sq (P : QuantumProtocol X Y Z) (x : X) (y : Y) (z : Z) :
    (∑ a : P.HA, ∑ b : P.HB, ∑ bc : Bool,
      star (branchAmp P x y a b bc z) * branchAmp P x y a b bc z).re =
    P.outProb x y z := by
  rw [outProb_eq_re_sum]
  congr 1
  refine Finset.sum_congr rfl fun a _ => ?_
  have hsq : (measFactor P y z)ᴴ * measFactor P y z = P.meas y z := measFactor_mul_self P y z
  rw [← hsq]
  simp only [branchAmp, Matrix.mul_apply, Matrix.conjTranspose_apply, Fintype.sum_prod_type]
  have hlhs : ∑ b : P.HB, ∑ bc : Bool,
      star (∑ b₁ : P.HB, ∑ c₁ : Bool,
          measFactor P y z (b, bc) (b₁, c₁) * (P.finalState x y).ofLp (a, b₁, c₁)) *
        (∑ b₂ : P.HB, ∑ c₂ : Bool,
          measFactor P y z (b, bc) (b₂, c₂) * (P.finalState x y).ofLp (a, b₂, c₂)) =
      ∑ b₁ : P.HB, ∑ c₁ : Bool, ∑ b₂ : P.HB, ∑ c₂ : Bool,
        star ((P.finalState x y).ofLp (a, b₁, c₁)) *
          (∑ b : P.HB, ∑ bc : Bool,
            star (measFactor P y z (b, bc) (b₁, c₁)) *
              measFactor P y z (b, bc) (b₂, c₂)) *
          (P.finalState x y).ofLp (a, b₂, c₂) := by
    have hex : ∀ b : P.HB, ∀ bc : Bool,
        star (∑ b₁ : P.HB, ∑ c₁ : Bool,
            measFactor P y z (b, bc) (b₁, c₁) * (P.finalState x y).ofLp (a, b₁, c₁)) *
          (∑ b₂ : P.HB, ∑ c₂ : Bool,
            measFactor P y z (b, bc) (b₂, c₂) * (P.finalState x y).ofLp (a, b₂, c₂)) =
        ∑ b₁ : P.HB, ∑ c₁ : Bool, ∑ b₂ : P.HB, ∑ c₂ : Bool,
          star ((P.finalState x y).ofLp (a, b₁, c₁)) *
            (star (measFactor P y z (b, bc) (b₁, c₁)) *
              measFactor P y z (b, bc) (b₂, c₂)) *
            (P.finalState x y).ofLp (a, b₂, c₂) := by
      intro b bc
      rw [star_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun b₁ _ => ?_
      rw [star_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun c₁ _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun b₂ _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun c₂ _ => by rw [star_mul]; ring
    simp_rw [hex]
    rw [Finset.sum_comm]
    have h1 : ∀ bc : Bool,
        ∑ b : P.HB, ∑ b₁ : P.HB, ∑ c₁ : Bool, ∑ b₂ : P.HB, ∑ c₂ : Bool,
          star ((P.finalState x y).ofLp (a, b₁, c₁)) *
            (star (measFactor P y z (b, bc) (b₁, c₁)) *
              measFactor P y z (b, bc) (b₂, c₂)) *
            (P.finalState x y).ofLp (a, b₂, c₂) =
        ∑ b₁ : P.HB, ∑ c₁ : Bool, ∑ b₂ : P.HB, ∑ c₂ : Bool, ∑ b : P.HB,
          star ((P.finalState x y).ofLp (a, b₁, c₁)) *
            (star (measFactor P y z (b, bc) (b₁, c₁)) *
              measFactor P y z (b, bc) (b₂, c₂)) *
            (P.finalState x y).ofLp (a, b₂, c₂) := fun bc => by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun b₁ _ => ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun c₁ _ => ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun b₂ _ => Finset.sum_comm
    simp_rw [h1]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun b₁ _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun c₁ _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun b₂ _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun c₂ _ => ?_
    rw [Finset.sum_comm]
    have hpull1 : ∀ b : P.HB,
        ∑ bc : Bool,
          star ((P.finalState x y).ofLp (a, b₁, c₁)) *
            (star (measFactor P y z (b, bc) (b₁, c₁)) *
              measFactor P y z (b, bc) (b₂, c₂)) *
            (P.finalState x y).ofLp (a, b₂, c₂) =
        star ((P.finalState x y).ofLp (a, b₁, c₁)) *
          (∑ bc : Bool,
            star (measFactor P y z (b, bc) (b₁, c₁)) *
              measFactor P y z (b, bc) (b₂, c₂)) *
          (P.finalState x y).ofLp (a, b₂, c₂) := fun b => by
      rw [← Finset.sum_mul, ← Finset.mul_sum]
    simp_rw [hpull1]
    rw [← Finset.sum_mul, ← Finset.mul_sum]
  exact hlhs

/-- Exact output probability of `verifyPred` on `some z`: equals `P.outProb x y z` when both local
predicates `pA x z` and `pB y z` hold, and `0` otherwise. -/
theorem outProb_verifyPred_some {k : ℕ} (P : QuantumProtocol X Y Z) (e : Z ≃ BitString k)
    (pA : X → Z → Bool) (pB : Y → Z → Bool) (x : X) (y : Y) (z : Z) :
    (P.verifyPred e pA pB).outProb x y (some z) =
      if pA x z = true ∧ pB y z = true then P.outProb x y z else 0 := by
  conv_lhs => rw [outProb_eq_re_sum]
  change (∑ pA₀ : P.HA × BitString k, ∑ bc₁ : (P.HB × Bool × Z) × Bool,
    ∑ bc₂ : (P.HB × Bool × Z) × Bool,
      star (((P.verifyPred e pA pB).finalState x y).ofLp (pA₀, bc₁.1, bc₁.2)) *
        diagProjMat (fun p : (P.HB × Bool × Z) × Bool =>
          decide (p.1.2.2 = z ∧ pB y z = true ∧ p.2 = true)) bc₁ bc₂ *
        ((P.verifyPred e pA pB).finalState x y).ofLp (pA₀, bc₂.1, bc₂.2)).re = _
  have hdiag : ∀ pA₀ : P.HA × BitString k,
      ∑ bc₁ : (P.HB × Bool × Z) × Bool, ∑ bc₂ : (P.HB × Bool × Z) × Bool,
        star (((P.verifyPred e pA pB).finalState x y).ofLp (pA₀, bc₁.1, bc₁.2)) *
          diagProjMat (fun p : (P.HB × Bool × Z) × Bool =>
            decide (p.1.2.2 = z ∧ pB y z = true ∧ p.2 = true)) bc₁ bc₂ *
          ((P.verifyPred e pA pB).finalState x y).ofLp (pA₀, bc₂.1, bc₂.2) =
      ∑ bc₁ : (P.HB × Bool × Z) × Bool,
        if bc₁.1.2.2 = z ∧ pB y z = true ∧ bc₁.2 = true then
          star (((P.verifyPred e pA pB).finalState x y).ofLp (pA₀, bc₁.1, bc₁.2)) *
            ((P.verifyPred e pA pB).finalState x y).ofLp (pA₀, bc₁.1, bc₁.2)
        else 0 := by
    intro pA₀
    refine Finset.sum_congr rfl fun bc₁ _ => ?_
    rw [Finset.sum_eq_single bc₁]
    · simp only [diagProjMat, true_and, decide_eq_true_eq]
      split_ifs <;> ring
    · intro bc₂ _ hne; simp [diagProjMat, hne.symm]
    · intro h; exact absurd (Finset.mem_univ _) h
  simp_rw [hdiag, Fintype.sum_prod_type]
  have hcollapse : ∀ a : P.HA,
      ∑ ancA : BitString k, ∑ b : P.HB, ∑ bc : Bool, ∑ z' : Z, ∑ c : Bool,
        (if z' = z ∧ pB y z = true ∧ c = true then
          star (((P.verifyPred e pA pB).finalState x y).ofLp ((a, ancA), (b, bc, z'), c)) *
            ((P.verifyPred e pA pB).finalState x y).ofLp ((a, ancA), (b, bc, z'), c)
        else 0) =
      if pA x z = true ∧ pB y z = true then
        ∑ b : P.HB, ∑ bc : Bool, star (branchAmp P x y a b bc z) * branchAmp P x y a b bc z
      else 0 := by
    intro a
    rw [Finset.sum_eq_single (e z)]
    · by_cases hcond : pA x z = true ∧ pB y z = true
      · simp only [eq_true hcond, ↓reduceIte]
        refine Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun bc _ => ?_
        rw [Finset.sum_eq_single z]
        · rw [Finset.sum_eq_single true]
          · simp [finalState_verifyPred, hcond.1, hcond.2]
          · intro c _ hc; simp [hc]
          · intro h; exact absurd (Finset.mem_univ _) h
        · intro z' _ hne; simp [hne]
        · intro h; exact absurd (Finset.mem_univ _) h
      · simp only [eq_false hcond, ↓reduceIte]
        refine Finset.sum_eq_zero fun b _ => Finset.sum_eq_zero fun bc _ =>
          Finset.sum_eq_zero fun z' _ => Finset.sum_eq_zero fun c _ => ?_
        split_ifs with h1
        · rcases h1 with ⟨hz', hpB, rfl⟩
          subst hz'
          have hpA : pA x z' ≠ true := fun h => hcond ⟨h, hpB⟩
          simp [finalState_verifyPred, hpA]
        · rfl
    · intro ancA _ hne
      refine Finset.sum_eq_zero fun b _ => Finset.sum_eq_zero fun bc _ =>
        Finset.sum_eq_zero fun z' _ => Finset.sum_eq_zero fun c _ => ?_
      split_ifs with h1
      · rcases h1 with ⟨hz', _, _⟩
        subst hz'
        simp [finalState_verifyPred, hne]
      · rfl
    · intro h; exact absurd (Finset.mem_univ _) h
  simp_rw [hcollapse]
  by_cases hcond : pA x z = true ∧ pB y z = true
  · simp only [eq_true hcond, ↓reduceIte]
    exact sum_branchAmp_norm_sq P x y z
  · simp [hcond]

/-- Exact output probability of `verifyPred` on `none`: equals the total probability of `P`
outputting an outcome violating `pA x z ∧ pB y z`. -/
theorem outProb_verifyPred_none {k : ℕ} (P : QuantumProtocol X Y Z) (e : Z ≃ BitString k)
    (pA : X → Z → Bool) (pB : Y → Z → Bool) (x : X) (y : Y) :
    (P.verifyPred e pA pB).outProb x y none =
      ∑ z : Z, if pA x z = true ∧ pB y z = true then 0 else P.outProb x y z := by
  have h1 := (P.verifyPred e pA pB).sum_outProb_eq_one x y
  rw [Fintype.sum_option] at h1
  simp_rw [outProb_verifyPred_some] at h1
  have h2 := P.sum_outProb_eq_one x y
  have hsplit : ∑ z : Z, P.outProb x y z =
      (∑ z : Z, if pA x z = true ∧ pB y z = true then P.outProb x y z else 0) +
      (∑ z : Z, if pA x z = true ∧ pB y z = true then 0 else P.outProb x y z) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun z _ => by split_ifs <;> ring
  linarith

end QuantumProtocol

end Papers.arxiv_2208_00029
