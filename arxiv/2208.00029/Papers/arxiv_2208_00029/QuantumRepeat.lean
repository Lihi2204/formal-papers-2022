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

public import Papers.arxiv_2208_00029.QuantumOps
import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Independent sequential repetition and amplification for quantum protocols

This module defines `QuantumProtocol.repeatRun`, which executes `t` independent sequential copies
of a quantum communication protocol by capturing each copy's final channel qubit in a private Bob
ancilla (`t * (P.qubits + 1)` qubits total) and applying an arbitrary classical aggregator.

From `repeatRun` we prove exact product output probabilities (`outProb_repeatRun`), constant-factor
majority amplification (`ecomplexity_one_sixth_le_one_third`), and exponential-moment Bernoulli
threshold tail bounds (`bernoulli_upper_tail_le`, `bernoulli_lower_tail_le`).

## Main definitions

* `Papers.arxiv_2208_00029.QuantumProtocol.repeatRun`: `t`-fold independent repetition.

## Main results

* `Papers.arxiv_2208_00029.QuantumProtocol.outProb_repeatRun`: exact product output probability.
* `Papers.arxiv_2208_00029.QuantumProtocol.ecomplexity_one_sixth_le_one_third`: constant-factor
  error amplification from `1 / 3` to `1 / 6` for partial Boolean functions.
* `Papers.arxiv_2208_00029.QuantumProtocol.bernoulli_upper_tail_le`,
  `Papers.arxiv_2208_00029.QuantumProtocol.bernoulli_lower_tail_le`: exponential-moment tails.
-/

public section

namespace Papers.arxiv_2208_00029

open Cslib Finset Matrix
open scoped MatrixOrder ComplexOrder

namespace QuantumProtocol

variable {X Y Z : Type*} [Fintype Z]

private noncomputable def outProbC' (P : QuantumProtocol X Y Z) (x : X) (y : Y) (z : Z) : ℂ :=
  let ψ := P.finalState x y
  ∑ a : P.HA, ∑ bc₁ : P.HB × Bool, ∑ bc₂ : P.HB × Bool,
    star (ψ.ofLp (a, bc₁.1, bc₁.2)) * P.meas y z bc₁ bc₂ * ψ.ofLp (a, bc₂.1, bc₂.2)

private theorem outProbC'_eq_ofReal (P : QuantumProtocol X Y Z) (x : X) (y : Y) (z : Z) :
    P.outProbC' x y z = (P.outProb x y z : ℂ) := by
  have hnonneg : 0 ≤ P.outProbC' x y z := by
    unfold outProbC'
    refine Finset.sum_nonneg fun a _ => ?_
    let v : P.HB × Bool → ℂ := fun bc => (P.finalState x y).ofLp (a, bc.1, bc.2)
    have hpsd := (P.meas_posSemidef y z).dotProduct_mulVec_nonneg v
    have heq : ∑ bc₁ : P.HB × Bool, ∑ bc₂ : P.HB × Bool,
        star (v bc₁) * P.meas y z bc₁ bc₂ * v bc₂ = star v ⬝ᵥ (P.meas y z *ᵥ v) := by
      simp only [dotProduct, Matrix.mulVec, Pi.star_apply, mul_sum, mul_assoc]
    rw [← heq] at hpsd
    exact hpsd
  exact Complex.ext rfl (Complex.nonneg_iff.mp hnonneg).2.symm

private theorem stateAt_congr (P : QuantumProtocol X Y Z) (x : X) (y : Y)
    {k₁ k₂ : ℕ} (hk : k₁ = k₂) (h1 : k₁ ≤ P.qubits) (h2 : k₂ ≤ P.qubits) :
    P.stateAt x y k₁ h1 = P.stateAt x y k₂ h2 := by
  subst hk
  rfl

/-! ### Independent `t`-fold sequential repetition `repeatRun` -/

/-- Lift a matrix on `A × Bool` to act on coordinate `j : Fin t` of `(Fin t → A) × Bool`. -/
@[expose] def liftCoord {t : ℕ} {A : Type*} [DecidableEq A] (j : Fin t)
    (M : Matrix (A × Bool) (A × Bool) ℂ) :
    Matrix ((Fin t → A) × Bool) ((Fin t → A) × Bool) ℂ :=
  fun p q => if (∀ i : Fin t, i ≠ j → p.1 i = q.1 i) then M (p.1 j, p.2) (q.1 j, q.2) else 0

private theorem liftCoord_mem_unitaryGroup {t : ℕ} {A : Type*} [Fintype A] [DecidableEq A]
    (j : Fin t) {M : Matrix (A × Bool) (A × Bool) ℂ}
    (hM : M ∈ Matrix.unitaryGroup (A × Bool) ℂ) :
    liftCoord j M ∈ Matrix.unitaryGroup ((Fin t → A) × Bool) ℂ := by
  rw [Matrix.mem_unitaryGroup_iff', Matrix.star_eq_conjTranspose]
  ext ⟨a₁, c₁⟩ ⟨a₂, c₂⟩
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, liftCoord, Matrix.one_apply,
    Fintype.sum_prod_type]
  by_cases hrest : ∀ i : Fin t, i ≠ j → a₁ i = a₂ i
  · have hsum : ∑ a₃ : Fin t → A, ∑ c₃ : Bool,
        star (if ∀ i, i ≠ j → a₃ i = a₁ i then M (a₃ j, c₃) (a₁ j, c₁) else 0) *
          (if ∀ i, i ≠ j → a₃ i = a₂ i then M (a₃ j, c₃) (a₂ j, c₂) else 0) =
        ∑ a₃j : A, ∑ c₃ : Bool, star (M (a₃j, c₃) (a₁ j, c₁)) * M (a₃j, c₃) (a₂ j, c₂) := by
      rw [← Finset.sum_subset (s₁ := Finset.univ.image (fun x : A => Function.update a₁ j x))
        (Finset.subset_univ _)]
      · rw [Finset.sum_image]
        · refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun c₃ _ => ?_
          have h1 : ∀ i, i ≠ j → Function.update a₁ j x i = a₁ i :=
            fun i hi => Function.update_of_ne hi _ _
          have h2 : ∀ i, i ≠ j → Function.update a₁ j x i = a₂ i :=
            fun i hi => (Function.update_of_ne hi _ _).trans (hrest i hi)
          simp only [eq_true h1, eq_true h2, ↓reduceIte, Function.update_self]
        · intro x₁ _ x₂ _ heq
          have := congrFun heq j
          simpa using this
      · intro a₃ _ hnot
        have hfail : ¬∀ i, i ≠ j → a₃ i = a₁ i := by
          intro hall
          apply hnot
          refine Finset.mem_image.mpr ⟨a₃ j, Finset.mem_univ _, ?_⟩
          ext i
          by_cases hij : i = j
          · subst hij; simp
          · simp [Function.update_of_ne hij, hall i hij]
        simp [hfail]
    rw [hsum]
    have hUU : Mᴴ * M = 1 := by
      simpa [Matrix.star_eq_conjTranspose] using (Matrix.mem_unitaryGroup_iff').mp hM
    have hMM := congrFun (congrFun hUU (a₁ j, c₁)) (a₂ j, c₂)
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Fintype.sum_prod_type,
      Matrix.one_apply, Prod.mk.injEq] at hMM
    rw [hMM]
    have haeq : (a₁, c₁) = (a₂, c₂) ↔ a₁ j = a₂ j ∧ c₁ = c₂ := by
      simp only [Prod.mk.injEq]
      constructor
      · rintro ⟨rfl, rfl⟩; exact ⟨rfl, rfl⟩
      · rintro ⟨hj, rfl⟩
        refine ⟨funext fun i => ?_, rfl⟩
        by_cases hij : i = j
        · subst hij; exact hj
        · exact hrest i hij
    by_cases hp : (a₁, c₁) = (a₂, c₂)
    · have hp' := haeq.mp hp
      simp only [eq_true hp, eq_true hp', ↓reduceIte]
    · have hp' : ¬(a₁ j = a₂ j ∧ c₁ = c₂) := fun h => hp (haeq.mpr h)
      simp only [eq_false hp, eq_false hp', ↓reduceIte]
  · have hne : (a₁, c₁) ≠ (a₂, c₂) := by
      intro heq
      apply hrest
      intro i _
      exact congrFun (congrArg Prod.fst heq) i
    simp only [hne, ↓reduceIte]
    refine Finset.sum_eq_zero fun a₃ _ => Finset.sum_eq_zero fun c₃ _ => ?_
    by_cases h1 : ∀ i, i ≠ j → a₃ i = a₁ i
    · have h2 : ¬∀ i, i ≠ j → a₃ i = a₂ i := fun h2 =>
        hrest fun i hi => (h1 i hi).symm.trans (h2 i hi)
      simp only [h2, ↓reduceIte, mul_zero]
    · simp only [h1, ↓reduceIte, star_zero, zero_mul]

/-- Lift a Bob matrix on `B × Bool` to act on coordinate `j : Fin t` of `b` and `c`, leaving
all other `b i` and Bob's ancillas `anc` untouched. -/
@[expose] def liftBobCoord {t : ℕ} {B : Type*} [DecidableEq B] (j : Fin t)
    (M : Matrix (B × Bool) (B × Bool) ℂ) :
    Matrix (((Fin t → B) × (Fin t → Bool)) × Bool) (((Fin t → B) × (Fin t → Bool)) × Bool) ℂ :=
  fun p q =>
    if p.1.2 = q.1.2 ∧ ∀ i : Fin t, i ≠ j → p.1.1 i = q.1.1 i then
      M (p.1.1 j, p.2) (q.1.1 j, q.2)
    else 0

private theorem liftBobCoord_mem_unitaryGroup {t : ℕ} {B : Type*} [Fintype B] [DecidableEq B]
    (j : Fin t) {M : Matrix (B × Bool) (B × Bool) ℂ}
    (hM : M ∈ Matrix.unitaryGroup (B × Bool) ℂ) :
    liftBobCoord j M ∈ Matrix.unitaryGroup (((Fin t → B) × (Fin t → Bool)) × Bool) ℂ := by
  let e : ((Fin t → B) × (Fin t → Bool)) × Bool ≃ (Fin t → Bool) × ((Fin t → B) × Bool) :=
    { toFun := fun p => (p.1.2, (p.1.1, p.2))
      invFun := fun q => ((q.2.1, q.1), q.2.2)
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  have hre : liftBobCoord j M =
      Matrix.reindex e.symm e.symm (blockDiagMat fun _ : Fin t → Bool => liftCoord j M) := by
    ext ⟨⟨b₁, anc₁⟩, c₁⟩ ⟨⟨b₂, anc₂⟩, c₂⟩
    simp only [liftBobCoord, Matrix.reindex_apply, Matrix.submatrix_apply, blockDiagMat_apply,
      liftCoord, e]
    by_cases hanc : anc₁ = anc₂ <;> simp [hanc]
  rw [hre]
  exact reindex_mem_unitaryGroup e.symm
    (blockDiagMat_mem_unitaryGroup fun _ => liftCoord_mem_unitaryGroup j hM)

/-- Involution swapping Bob's `j`-th ancilla qubit `anc j` with the channel qubit `c`. -/
@[expose] def swapAncEquiv {t : ℕ} {B : Type*} (j : Fin t) :
    Equiv.Perm (((Fin t → B) × (Fin t → Bool)) × Bool) where
  toFun p := ((p.1.1, Function.update p.1.2 j p.2), p.1.2 j)
  invFun p := ((p.1.1, Function.update p.1.2 j p.2), p.1.2 j)
  left_inv p := by
    rcases p with ⟨⟨b, anc⟩, c⟩
    ext i
    · rfl
    · by_cases hij : i = j
      · subst hij; simp
      · simp [Function.update_of_ne hij]
    · simp
  right_inv p := by
    rcases p with ⟨⟨b, anc⟩, c⟩
    ext i
    · rfl
    · by_cases hij : i = j
      · subst hij; simp
      · simp [Function.update_of_ne hij]
    · simp

/-- Unitary matrix swapping Bob's `j`-th ancilla qubit with the channel qubit. -/
@[expose] def swapAncMat {t : ℕ} {B : Type*} [DecidableEq B] (j : Fin t) :
    Matrix (((Fin t → B) × (Fin t → Bool)) × Bool) (((Fin t → B) × (Fin t → Bool)) × Bool) ℂ :=
  fun p q => if p = swapAncEquiv j q then 1 else 0

private theorem swapAncMat_mem_unitaryGroup {t : ℕ} {B : Type*} [Fintype B] [DecidableEq B]
    (j : Fin t) :
    swapAncMat j ∈ Matrix.unitaryGroup (((Fin t → B) × (Fin t → Bool)) × Bool) ℂ := by
  have hinv : ∀ p : ((Fin t → B) × (Fin t → Bool)) × Bool,
      swapAncEquiv j (swapAncEquiv j p) = p := (swapAncEquiv (B := B) j).left_inv
  have hherm : (swapAncMat (B := B) j).IsHermitian := by
    ext p q
    simp only [Matrix.conjTranspose_apply, swapAncMat]
    have hiff : q = swapAncEquiv j p ↔ p = swapAncEquiv j q :=
      ⟨fun h => by rw [h, hinv], fun h => by rw [h, hinv]⟩
    by_cases h : p = swapAncEquiv j q
    · have h' : q = swapAncEquiv j p := hiff.mpr h
      simp only [eq_true h, eq_true h', ↓reduceIte, star_one]
    · have h' : q ≠ swapAncEquiv j p := mt hiff.mp h
      simp only [eq_false h, eq_false h', ↓reduceIte, star_zero]
  rw [Matrix.mem_unitaryGroup_iff', Matrix.star_eq_conjTranspose, hherm.eq]
  ext p q
  simp only [Matrix.mul_apply, swapAncMat, Matrix.one_apply, ite_mul, one_mul, zero_mul]
  rw [Finset.sum_eq_single (swapAncEquiv j p)]
  · have h1 : p = swapAncEquiv j (swapAncEquiv j p) := (hinv p).symm
    have h2 : swapAncEquiv j p = swapAncEquiv j q ↔ p = q := (swapAncEquiv j).injective.eq_iff
    simp only [eq_true h1, h2, ↓reduceIte]
  · intro r _ hne
    have hnr : p ≠ swapAncEquiv j r := fun h => hne (by rw [h, hinv])
    simp only [hnr, ↓reduceIte]
  · intro hmem; exact absurd (Finset.mem_univ _) hmem

/-- Tensor product of `t` matrices `M j` on `B × Bool`, tensored with `I_C` on the channel qubit. -/
@[expose] def prodMeasMat {t : ℕ} {B : Type*} (M : Fin t → Matrix (B × Bool) (B × Bool) ℂ) :
    Matrix (((Fin t → B) × (Fin t → Bool)) × Bool) (((Fin t → B) × (Fin t → Bool)) × Bool) ℂ :=
  fun p q => (if p.2 = q.2 then 1 else 0) * ∏ j : Fin t, M j (p.1.1 j, p.1.2 j) (q.1.1 j, q.1.2 j)

private theorem prodMeasMat_posSemidef {t : ℕ} {B : Type*} [Finite B]
    {M : Fin t → Matrix (B × Bool) (B × Bool) ℂ} (hM : ∀ j, (M j).PosSemidef) :
    (prodMeasMat M).PosSemidef := by
  classical
  have := Fintype.ofFinite B
  have hfac : ∀ j, ∃ R : Matrix (B × Bool) (B × Bool) ℂ, M j = Rᴴ * R := fun j => by
    obtain ⟨R, hR⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp (hM j).nonneg
    exact ⟨R, by simpa [Matrix.star_eq_conjTranspose] using hR⟩
  choose R hR using hfac
  let Rprod : Matrix (((Fin t → B) × (Fin t → Bool)) × Bool)
      (((Fin t → B) × (Fin t → Bool)) × Bool) ℂ := prodMeasMat R
  have heq : prodMeasMat M = Rprodᴴ * Rprod := by
    ext ⟨⟨b₁, anc₁⟩, c₁⟩ ⟨⟨b₂, anc₂⟩, c₂⟩
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Rprod, prodMeasMat,
      Fintype.sum_prod_type]
    have hsumc : ∀ c₃ : Bool,
        ∑ b₃ : Fin t → B, ∑ anc₃ : Fin t → Bool,
          star ((if c₃ = c₁ then (1 : ℂ) else 0) *
            ∏ j : Fin t, R j (b₃ j, anc₃ j) (b₁ j, anc₁ j)) *
          ((if c₃ = c₂ then (1 : ℂ) else 0) *
            ∏ j : Fin t, R j (b₃ j, anc₃ j) (b₂ j, anc₂ j)) =
        (if c₃ = c₁ ∧ c₃ = c₂ then (1 : ℂ) else 0) *
          ∏ j : Fin t, ∑ p₃ : B × Bool,
            star (R j p₃ (b₁ j, anc₁ j)) * R j p₃ (b₂ j, anc₂ j) := by
      intro c₃
      by_cases hc : c₃ = c₁ ∧ c₃ = c₂
      · rcases hc with ⟨rfl, rfl⟩
        simp only [and_self, ↓reduceIte, one_mul, star_prod, ← Finset.prod_mul_distrib]
        let e : (Fin t → B × Bool) ≃ (Fin t → B) × (Fin t → Bool) :=
          { toFun := fun f => (fun j => (f j).1, fun j => (f j).2)
            invFun := fun p j => (p.1 j, p.2 j)
            left_inv := fun _ => rfl
            right_inv := fun _ => rfl }
        rw [← Fintype.sum_prod_type', ← Equiv.sum_comp e]
        change ∑ f : Fin t → B × Bool,
            ∏ j : Fin t, star (R j (f j) (b₁ j, anc₁ j)) * R j (f j) (b₂ j, anc₂ j) = _
        exact (Fintype.prod_sum
          (f := fun (j : Fin t) (p₃ : B × Bool) =>
            star (R j p₃ (b₁ j, anc₁ j)) * R j p₃ (b₂ j, anc₂ j))).symm
      · have hzero : ∀ b₃ : Fin t → B, ∀ anc₃ : Fin t → Bool,
            star ((if c₃ = c₁ then (1 : ℂ) else 0) *
              ∏ j : Fin t, R j (b₃ j, anc₃ j) (b₁ j, anc₁ j)) *
            ((if c₃ = c₂ then (1 : ℂ) else 0) *
              ∏ j : Fin t, R j (b₃ j, anc₃ j) (b₂ j, anc₂ j)) = 0 := by
          intro b₃ anc₃
          by_cases h1 : c₃ = c₁
          · subst h1
            have h2 : c₃ ≠ c₂ := fun h2 => hc ⟨rfl, h2⟩
            simp only [h2, ↓reduceIte, zero_mul, mul_zero]
          · simp only [h1, ↓reduceIte, zero_mul, star_zero]
        simp only [hc, ↓reduceIte, zero_mul]
        exact Finset.sum_eq_zero fun b₃ _ => Finset.sum_eq_zero fun anc₃ _ => hzero b₃ anc₃
    have houter :
        ∑ x : Fin t → B, ∑ y : Fin t → Bool, ∑ z : Bool,
          star ((if z = c₁ then (1 : ℂ) else 0) * ∏ j : Fin t, R j (x j, y j) (b₁ j, anc₁ j)) *
            ((if z = c₂ then (1 : ℂ) else 0) * ∏ j : Fin t, R j (x j, y j) (b₂ j, anc₂ j)) =
        ∑ z : Bool, ∑ x : Fin t → B, ∑ y : Fin t → Bool,
          star ((if z = c₁ then (1 : ℂ) else 0) * ∏ j : Fin t, R j (x j, y j) (b₁ j, anc₁ j)) *
            ((if z = c₂ then (1 : ℂ) else 0) * ∏ j : Fin t, R j (x j, y j) (b₂ j, anc₂ j)) := by
      have hinner : ∀ x : Fin t → B,
          ∑ y : Fin t → Bool, ∑ z : Bool,
            star ((if z = c₁ then (1 : ℂ) else 0) * ∏ j : Fin t, R j (x j, y j) (b₁ j, anc₁ j)) *
              ((if z = c₂ then (1 : ℂ) else 0) * ∏ j : Fin t, R j (x j, y j) (b₂ j, anc₂ j)) =
          ∑ z : Bool, ∑ y : Fin t → Bool,
            star ((if z = c₁ then (1 : ℂ) else 0) * ∏ j : Fin t, R j (x j, y j) (b₁ j, anc₁ j)) *
              ((if z = c₂ then (1 : ℂ) else 0) * ∏ j : Fin t, R j (x j, y j) (b₂ j, anc₂ j)) :=
        fun _ => Finset.sum_comm
      simp_rw [hinner]
      exact Finset.sum_comm
    rw [houter]
    simp_rw [hsumc]
    have hbool : ∑ c₃ : Bool, (if c₃ = c₁ ∧ c₃ = c₂ then (1 : ℂ) else 0) =
        if c₁ = c₂ then 1 else 0 := by
      cases c₁ <;> cases c₂ <;> simp
    rw [← Finset.sum_mul, hbool]
    congr 1
    refine Finset.prod_congr rfl fun j _ => ?_
    rw [hR j, Matrix.mul_apply]
    simp only [Matrix.conjTranspose_apply]
  rw [heq]
  exact Matrix.posSemidef_conjTranspose_mul_self Rprod

/-- `t` independent sequential executions of `P`, capturing each run's channel qubit in a private
Bob ancilla and applying classical aggregator `agg : (Fin t → Z) → Z'`. Uses `t * (P.qubits + 1)`
qubits. -/
@[expose] noncomputable def repeatRun {Z' : Type*} [Fintype Z'] [DecidableEq Z']
    (P : QuantumProtocol X Y Z) (t : ℕ) (agg : (Fin t → Z) → Z') :
    QuantumProtocol X Y Z' where
  HA := Fin t → P.HA
  HB := (Fin t → P.HB) × (Fin t → Bool)
  instFintypeHA := inferInstance
  instFintypeHB := inferInstance
  instDecEqHA := inferInstance
  instDecEqHB := inferInstance
  qubits := t * (P.qubits + 1)
  init := WithLp.toLp 2 fun p =>
    if p.2.2 = fun _ => false then ∏ j : Fin t, P.init.ofLp (p.1 j, p.2.1 j) else 0
  init_norm := by
    rw [← sq_eq_sq₀ (norm_nonneg _) zero_le_one, one_pow, EuclideanSpace.norm_sq_eq]
    simp only [Fintype.sum_prod_type]
    have hanc : ∀ a : Fin t → P.HA, ∀ b : Fin t → P.HB,
        ∑ anc : Fin t → Bool,
          ‖if anc = fun _ => false then ∏ j : Fin t, P.init.ofLp (a j, b j) else 0‖ ^ 2 =
        ∏ j : Fin t, ‖P.init.ofLp (a j, b j)‖ ^ 2 := by
      intro a b
      rw [Finset.sum_eq_single (fun _ => false)]
      · simp only [↓reduceIte, norm_prod, Finset.prod_pow]
      · intro anc _ hne; simp [hne]
      · intro hmem; exact absurd (Finset.mem_univ _) hmem
    simp_rw [hanc]
    let e : (Fin t → P.HA × P.HB) ≃ (Fin t → P.HA) × (Fin t → P.HB) :=
      { toFun := fun f => (fun j => (f j).1, fun j => (f j).2)
        invFun := fun p j => (p.1 j, p.2 j)
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
    rw [← Fintype.sum_prod_type', ← Equiv.sum_comp e]
    change ∑ f : Fin t → P.HA × P.HB, ∏ j : Fin t, ‖P.init.ofLp (f j)‖ ^ 2 = 1
    rw [← Fintype.prod_sum (f := fun (_ : Fin t) (ab : P.HA × P.HB) => ‖P.init.ofLp ab‖ ^ 2),
      Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    have h1 : ∑ ab : P.HA × P.HB, ‖P.init.ofLp ab‖ ^ 2 = 1 := by
      rw [← EuclideanSpace.norm_sq_eq, P.init_norm, one_pow]
    rw [h1, one_pow]
  speaker r :=
    if h : r.val % (P.qubits + 1) < P.qubits then
      P.speaker ⟨r.val % (P.qubits + 1), h⟩
    else true
  aliceU r x :=
    if h : r.val % (P.qubits + 1) < P.qubits then
      have hlt : r.val < (P.qubits + 1) * t := Nat.lt_of_lt_of_eq r.isLt (mul_comm _ _)
      have hj : r.val / (P.qubits + 1) < t := Nat.div_lt_of_lt_mul hlt
      liftCoord ⟨r.val / (P.qubits + 1), hj⟩ (P.aliceU ⟨r.val % (P.qubits + 1), h⟩ x)
    else 1
  bobU r y :=
    have hlt : r.val < (P.qubits + 1) * t := Nat.lt_of_lt_of_eq r.isLt (mul_comm _ _)
    have hj : r.val / (P.qubits + 1) < t := Nat.div_lt_of_lt_mul hlt
    if h : r.val % (P.qubits + 1) < P.qubits then
      liftBobCoord ⟨r.val / (P.qubits + 1), hj⟩ (P.bobU ⟨r.val % (P.qubits + 1), h⟩ y)
    else swapAncMat ⟨r.val / (P.qubits + 1), hj⟩
  aliceU_unitary r x := by
    split_ifs with h
    · exact liftCoord_mem_unitaryGroup _ (P.aliceU_unitary _ x)
    · exact (Matrix.unitaryGroup _ ℂ).one_mem
  bobU_unitary r y := by
    split_ifs with h
    · exact liftBobCoord_mem_unitaryGroup _ (P.bobU_unitary _ y)
    · exact swapAncMat_mem_unitaryGroup _
  meas y z' :=
    ∑ v ∈ Finset.univ.filter (fun v : Fin t → Z => agg v = z'),
      prodMeasMat fun j => P.meas y (v j)
  meas_posSemidef y z' := by
    exact posSemidef_sum fun v _ => prodMeasMat_posSemidef fun j => P.meas_posSemidef y (v j)
  meas_sum_eq_one y := by
    ext ⟨⟨b₁, anc₁⟩, c₁⟩ ⟨⟨b₂, anc₂⟩, c₂⟩
    simp only [Matrix.sum_apply, prodMeasMat]
    have hpart : ∑ z' : Z', ∑ v ∈ Finset.univ.filter (fun v : Fin t → Z => agg v = z'),
        (if c₁ = c₂ then (1 : ℂ) else 0) *
          ∏ j : Fin t, P.meas y (v j) (b₁ j, anc₁ j) (b₂ j, anc₂ j) =
        ∑ v : Fin t → Z, (if c₁ = c₂ then (1 : ℂ) else 0) *
          ∏ j : Fin t, P.meas y (v j) (b₁ j, anc₁ j) (b₂ j, anc₂ j) := by
      rw [← Finset.sum_fiberwise_of_maps_to (g := agg) (fun _ _ => Finset.mem_univ _)]
    rw [hpart, ← Finset.mul_sum,
      ← Fintype.prod_sum (f := fun (j : Fin t) (z : Z) => P.meas y z (b₁ j, anc₁ j) (b₂ j, anc₂ j))]
    have hmeas1 : ∀ j : Fin t,
        ∑ z : Z, P.meas y z (b₁ j, anc₁ j) (b₂ j, anc₂ j) =
          if (b₁ j, anc₁ j) = (b₂ j, anc₂ j) then 1 else 0 := by
      intro j
      rw [← Matrix.sum_apply, P.meas_sum_eq_one y, Matrix.one_apply]
    simp_rw [hmeas1]
    by_cases heq : ((b₁, anc₁), c₁) = ((b₂, anc₂), c₂)
    · rcases Prod.mk.inj heq with ⟨hba, rfl⟩
      rcases Prod.mk.inj hba with ⟨rfl, rfl⟩
      simp
    · simp only [Matrix.one_apply, heq, ↓reduceIte]
      by_cases hc : c₁ = c₂
      · subst hc
        have hdiff : ∃ j : Fin t, (b₁ j, anc₁ j) ≠ (b₂ j, anc₂ j) := by
          by_contra hall
          push Not at hall
          apply heq
          refine Prod.ext (Prod.ext (funext fun j => (Prod.mk.inj (hall j)).1)
            (funext fun j => (Prod.mk.inj (hall j)).2)) rfl
        obtain ⟨j₀, hj₀⟩ := hdiff
        rw [Finset.prod_eq_zero (Finset.mem_univ j₀) (by simp [hj₀]), mul_zero]
      · simp [hc]

/-- `repeatRun` uses `t * (P.qubits + 1)` qubits. -/
@[simp] theorem qubits_repeatRun {Z' : Type*} [Fintype Z'] [DecidableEq Z']
    (P : QuantumProtocol X Y Z) (t : ℕ) (agg : (Fin t → Z) → Z') :
    (P.repeatRun t agg).qubits = t * (P.qubits + 1) := by
  rfl

/-- Helper advancing one inner round `s → s + 1` inside copy `m < t` of `repeatRun`. -/
private theorem stateAt_repeatRun_inner_succ {Z' : Type*} [Fintype Z'] [DecidableEq Z']
    (P : QuantumProtocol X Y Z) (t : ℕ) (agg : (Fin t → Z) → Z') (x : X) (y : Y)
    (m s : ℕ) (hm : m < t) (hs : s + 1 ≤ P.qubits)
    (hstep : m * (P.qubits + 1) + (s + 1) ≤ (P.repeatRun t agg).qubits)
    (hstep' : m * (P.qubits + 1) + s ≤ (P.repeatRun t agg).qubits)
    (ihs : ∀ (a : Fin t → P.HA) (b : Fin t → P.HB) (anc : Fin t → Bool) (c : Bool),
      ((P.repeatRun t agg).stateAt x y (m * (P.qubits + 1) + s) hstep').ofLp (a, (b, anc), c) =
        (∏ j ∈ Finset.univ.filter (fun j : Fin t => j.val < m),
            (P.finalState x y).ofLp (a j, b j, anc j)) *
        (if anc ⟨m, hm⟩ = false then
            (P.stateAt x y s (Nat.le_of_succ_le hs)).ofLp (a ⟨m, hm⟩, b ⟨m, hm⟩, c)
          else 0) *
        (∏ j ∈ Finset.univ.filter (fun j : Fin t => m < j.val),
            if anc j = false then P.init.ofLp (a j, b j) else 0))
    (a : Fin t → P.HA) (b : Fin t → P.HB) (anc : Fin t → Bool) (c : Bool) :
    ((P.repeatRun t agg).stateAt x y (m * (P.qubits + 1) + (s + 1)) hstep).ofLp (a, (b, anc), c) =
      (∏ j ∈ Finset.univ.filter (fun j : Fin t => j.val < m),
          (P.finalState x y).ofLp (a j, b j, anc j)) *
      (if anc ⟨m, hm⟩ = false then
          (P.stateAt x y (s + 1) hs).ofLp (a ⟨m, hm⟩, b ⟨m, hm⟩, c)
        else 0) *
      (∏ j ∈ Finset.univ.filter (fun j : Fin t => m < j.val),
          if anc j = false then P.init.ofLp (a j, b j) else 0) := by
  have hs_lt : s < P.qubits := hs
  have hdiv : (m * (P.qubits + 1) + s) / (P.qubits + 1) = m := by
    rw [mul_comm m, Nat.mul_add_div (Nat.succ_pos _), Nat.div_eq_of_lt (by omega), add_zero]
  have hmod : (m * (P.qubits + 1) + s) % (P.qubits + 1) = s := by
    rw [mul_comm m, Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega)]
  change ((P.repeatRun t agg).stateAt x y ((m * (P.qubits + 1) + s) + 1) hstep).ofLp
    (a, (b, anc), c) = _
  simp only [stateAt_succ]
  have hsp_eq : (P.repeatRun t agg).speaker ⟨m * (P.qubits + 1) + s, hstep⟩ =
      P.speaker ⟨s, hs_lt⟩ := by
    simp [repeatRun, hmod, hs_lt]
  rw [hsp_eq]
  by_cases hsp : P.speaker ⟨s, hs_lt⟩ = false
  · simp only [hsp, ↓reduceIte]
    have halice : (P.repeatRun t agg).aliceU ⟨m * (P.qubits + 1) + s, hstep⟩ x =
        liftCoord ⟨m, hm⟩ (P.aliceU ⟨s, hs_lt⟩ x) := by
      simp only [repeatRun, hmod, hs_lt, ↓reduceDIte, hdiv]
    rw [halice]
    simp only [applyAlice_ofLp]
    change ∑ a' : Fin t → P.HA, ∑ c' : Bool,
        (if ∀ i, i ≠ ⟨m, hm⟩ → a i = a' i then P.aliceU ⟨s, hs_lt⟩ x (a ⟨m, hm⟩, c) (a' ⟨m, hm⟩, c')
          else 0) *
          ((P.repeatRun t agg).stateAt x y (m * (P.qubits + 1) + s) hstep').ofLp
            (a', (b, anc), c') = _
    rw [← Finset.sum_subset (s₁ := Finset.univ.image
        (fun x₀ : P.HA => Function.update a ⟨m, hm⟩ x₀)) (Finset.subset_univ _)]
    · rw [Finset.sum_image]
      · have hterm : ∀ x₀ : P.HA,
            ∑ c' : Bool,
              (if ∀ i, i ≠ ⟨m, hm⟩ → a i = Function.update a ⟨m, hm⟩ x₀ i then
                P.aliceU ⟨s, hs_lt⟩ x (a ⟨m, hm⟩, c) (Function.update a ⟨m, hm⟩ x₀ ⟨m, hm⟩, c')
              else 0) *
              ((P.repeatRun t agg).stateAt x y (m * (P.qubits + 1) + s) hstep').ofLp
                (Function.update a ⟨m, hm⟩ x₀, (b, anc), c') =
            (∏ j ∈ Finset.univ.filter (fun j : Fin t => j.val < m),
                (P.finalState x y).ofLp (a j, b j, anc j)) *
            (if anc ⟨m, hm⟩ = false then
                ∑ c' : Bool, P.aliceU ⟨s, hs_lt⟩ x (a ⟨m, hm⟩, c) (x₀, c') *
                  (P.stateAt x y s (Nat.le_of_succ_le hs)).ofLp (x₀, b ⟨m, hm⟩, c')
              else 0) *
            (∏ j ∈ Finset.univ.filter (fun j : Fin t => m < j.val),
                if anc j = false then P.init.ofLp (a j, b j) else 0) := by
          intro x₀
          have hall : ∀ i : Fin t, i ≠ ⟨m, hm⟩ → a i = Function.update a ⟨m, hm⟩ x₀ i :=
            fun i hi => (Function.update_of_ne hi _ _).symm
          simp only [eq_true hall, ↓reduceIte, Function.update_self]
          simp_rw [ihs]
          have hprod1 : ∏ j ∈ Finset.univ.filter (fun j : Fin t => j.val < m),
              (P.finalState x y).ofLp (Function.update a ⟨m, hm⟩ x₀ j, b j, anc j) =
              ∏ j ∈ Finset.univ.filter (fun j : Fin t => j.val < m),
                (P.finalState x y).ofLp (a j, b j, anc j) := by
            refine Finset.prod_congr rfl fun j hj => ?_
            have hne : j ≠ ⟨m, hm⟩ := by
              simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
              intro h; have := congrArg Fin.val h; dsimp at this; omega
            rw [Function.update_of_ne hne]
          have hprod2 : ∏ j ∈ Finset.univ.filter (fun j : Fin t => m < j.val),
              (if anc j = false then P.init.ofLp (Function.update a ⟨m, hm⟩ x₀ j, b j) else 0) =
              ∏ j ∈ Finset.univ.filter (fun j : Fin t => m < j.val),
                if anc j = false then P.init.ofLp (a j, b j) else 0 := by
            refine Finset.prod_congr rfl fun j hj => ?_
            have hne : j ≠ ⟨m, hm⟩ := by
              simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
              intro h; have := congrArg Fin.val h; dsimp at this; omega
            rw [Function.update_of_ne hne]
          simp_rw [hprod1, hprod2, Function.update_self]
          by_cases hanc0 : anc ⟨m, hm⟩ = false
          · simp only [hanc0, ↓reduceIte, Finset.mul_sum, Finset.sum_mul]
            refine Finset.sum_congr rfl fun c' _ => by ring
          · simp [hanc0]
        simp_rw [hterm, ← Finset.sum_mul, ← Finset.mul_sum]
        by_cases hanc0 : anc ⟨m, hm⟩ = false
        · simp only [hanc0, ↓reduceIte]
        · simp [hanc0]
      · intro x₁ _ x₂ _ heq
        have := congrFun heq ⟨m, hm⟩
        simpa using this
    · intro a' _ hnot
      have hfail : ¬∀ i, i ≠ ⟨m, hm⟩ → a i = a' i := by
        intro hall
        apply hnot
        refine Finset.mem_image.mpr ⟨a' ⟨m, hm⟩, Finset.mem_univ _, ?_⟩
        ext i
        by_cases hij : i = ⟨m, hm⟩
        · subst hij; simp
        · simp [Function.update_of_ne hij, hall i hij]
      simp [hfail]
  · simp only [eq_false hsp, ↓reduceIte]
    have hbob : (P.repeatRun t agg).bobU ⟨m * (P.qubits + 1) + s, hstep⟩ y =
        liftBobCoord ⟨m, hm⟩ (P.bobU ⟨s, hs_lt⟩ y) := by
      simp only [repeatRun, hmod, hs_lt, ↓reduceDIte, hdiv]
    rw [hbob]
    simp only [applyBob_ofLp]
    change ∑ p : (Fin t → P.HB) × (Fin t → Bool), ∑ c' : Bool,
        (if anc = p.2 ∧ ∀ i, i ≠ ⟨m, hm⟩ → b i = p.1 i then
          P.bobU ⟨s, hs_lt⟩ y (b ⟨m, hm⟩, c) (p.1 ⟨m, hm⟩, c')
        else 0) *
          ((P.repeatRun t agg).stateAt x y (m * (P.qubits + 1) + s) hstep').ofLp
            (a, p, c') = _
    rw [Fintype.sum_prod_type]
    rw [← Finset.sum_subset (s₁ := Finset.univ.image
        (fun y₀ : P.HB => Function.update b ⟨m, hm⟩ y₀)) (Finset.subset_univ _)]
    · rw [Finset.sum_image]
      · have hterm : ∀ y₀ : P.HB,
            ∑ anc' : Fin t → Bool, ∑ c' : Bool,
              (if anc = anc' ∧ ∀ i, i ≠ ⟨m, hm⟩ → b i = Function.update b ⟨m, hm⟩ y₀ i then
                P.bobU ⟨s, hs_lt⟩ y (b ⟨m, hm⟩, c) (Function.update b ⟨m, hm⟩ y₀ ⟨m, hm⟩, c')
              else 0) *
              ((P.repeatRun t agg).stateAt x y (m * (P.qubits + 1) + s) hstep').ofLp
                (a, (Function.update b ⟨m, hm⟩ y₀, anc'), c') =
            (∏ j ∈ Finset.univ.filter (fun j : Fin t => j.val < m),
                (P.finalState x y).ofLp (a j, b j, anc j)) *
            (if anc ⟨m, hm⟩ = false then
                ∑ c' : Bool, P.bobU ⟨s, hs_lt⟩ y (b ⟨m, hm⟩, c) (y₀, c') *
                  (P.stateAt x y s (Nat.le_of_succ_le hs)).ofLp (a ⟨m, hm⟩, y₀, c')
              else 0) *
            (∏ j ∈ Finset.univ.filter (fun j : Fin t => m < j.val),
                if anc j = false then P.init.ofLp (a j, b j) else 0) := by
          intro y₀
          rw [Finset.sum_eq_single anc]
          · have hall : ∀ i : Fin t, i ≠ ⟨m, hm⟩ →
                b i = Function.update b ⟨m, hm⟩ y₀ i :=
              fun i hi => (Function.update_of_ne hi _ _).symm
            simp only [eq_true hall, and_self, ↓reduceIte, Function.update_self]
            simp_rw [ihs]
            have hprod1 : ∏ j ∈ Finset.univ.filter (fun j : Fin t => j.val < m),
                (P.finalState x y).ofLp (a j, Function.update b ⟨m, hm⟩ y₀ j, anc j) =
                ∏ j ∈ Finset.univ.filter (fun j : Fin t => j.val < m),
                  (P.finalState x y).ofLp (a j, b j, anc j) := by
              refine Finset.prod_congr rfl fun j hj => ?_
              have hne : j ≠ ⟨m, hm⟩ := by
                simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
                intro h; have := congrArg Fin.val h; dsimp at this; omega
              rw [Function.update_of_ne hne]
            have hprod2 : ∏ j ∈ Finset.univ.filter (fun j : Fin t => m < j.val),
                (if anc j = false then P.init.ofLp (a j, Function.update b ⟨m, hm⟩ y₀ j) else 0) =
                ∏ j ∈ Finset.univ.filter (fun j : Fin t => m < j.val),
                  if anc j = false then P.init.ofLp (a j, b j) else 0 := by
              refine Finset.prod_congr rfl fun j hj => ?_
              have hne : j ≠ ⟨m, hm⟩ := by
                simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
                intro h; have := congrArg Fin.val h; dsimp at this; omega
              rw [Function.update_of_ne hne]
            simp_rw [hprod1, hprod2, Function.update_self]
            by_cases hanc0 : anc ⟨m, hm⟩ = false
            · simp only [hanc0, ↓reduceIte, Finset.mul_sum, Finset.sum_mul]
              refine Finset.sum_congr rfl fun c' _ => by ring
            · simp [hanc0]
          · intro anc' _ hne
            simp [hne.symm]
          · intro hmem; exact absurd (Finset.mem_univ _) hmem
        simp_rw [hterm, ← Finset.sum_mul, ← Finset.mul_sum]
        by_cases hanc0 : anc ⟨m, hm⟩ = false
        · simp only [hanc0, ↓reduceIte]
        · simp [hanc0]
      · intro y₁ _ y₂ _ heq
        have := congrFun heq ⟨m, hm⟩
        simpa using this
    · intro b' _ hnot
      have hfail : ∀ anc', ¬(anc = anc' ∧ ∀ i, i ≠ ⟨m, hm⟩ → b i = b' i) := by
        rintro anc' ⟨_, hall⟩
        apply hnot
        refine Finset.mem_image.mpr ⟨b' ⟨m, hm⟩, Finset.mem_univ _, ?_⟩
        ext i
        by_cases hij : i = ⟨m, hm⟩
        · subst hij; simp
        · simp [Function.update_of_ne hij, hall i hij]
      simp [hfail]

/-- Closed-form invariant for `stateAt` of `repeatRun` at step `m * (P.qubits + 1) + s`. -/
private theorem stateAt_repeatRun_step {Z' : Type*} [Fintype Z'] [DecidableEq Z']
    (P : QuantumProtocol X Y Z) (t : ℕ) (agg : (Fin t → Z) → Z') (x : X) (y : Y)
    (m s : ℕ) (hm : m < t) (hs : s ≤ P.qubits)
    (hstep : m * (P.qubits + 1) + s ≤ (P.repeatRun t agg).qubits)
    (a : Fin t → P.HA) (b : Fin t → P.HB) (anc : Fin t → Bool) (c : Bool) :
    ((P.repeatRun t agg).stateAt x y (m * (P.qubits + 1) + s) hstep).ofLp (a, (b, anc), c) =
      (∏ j ∈ Finset.univ.filter (fun j : Fin t => j.val < m),
          (P.finalState x y).ofLp (a j, b j, anc j)) *
      (if anc ⟨m, hm⟩ = false then
          (P.stateAt x y s hs).ofLp (a ⟨m, hm⟩, b ⟨m, hm⟩, c)
        else 0) *
      (∏ j ∈ Finset.univ.filter (fun j : Fin t => m < j.val),
          if anc j = false then P.init.ofLp (a j, b j) else 0) := by
  induction m generalizing s a b anc c with
  | zero =>
    induction s generalizing a b anc c with
    | zero =>
      simp only [Nat.zero_mul, add_zero]
      change (if c = false then (if anc = fun _ => false then
          ∏ j : Fin t, P.init.ofLp (a j, b j) else 0) else 0) =
        (∏ j ∈ Finset.univ.filter (fun j : Fin t => j.val < 0),
          (P.finalState x y).ofLp (a j, b j, anc j)) *
        (if anc ⟨0, hm⟩ = false then
          (if c = false then P.init.ofLp (a ⟨0, hm⟩, b ⟨0, hm⟩) else 0) else 0) *
        (∏ j ∈ Finset.univ.filter (fun j : Fin t => 0 < j.val),
          if anc j = false then P.init.ofLp (a j, b j) else 0)
      have hlt0 : Finset.univ.filter (fun j : Fin t => j.val < 0) = ∅ := by ext j; simp
      rw [hlt0, Finset.prod_empty, one_mul]
      by_cases hanc : anc = fun _ => false
      · subst hanc
        simp only [↓reduceIte]
        by_cases hc : c = false
        · subst hc
          simp only [↓reduceIte]
          have hpart : Finset.univ = insert (⟨0, hm⟩ : Fin t)
              (Finset.univ.filter fun j : Fin t => 0 < j.val) := by
            ext j
            simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_filter, true_and, true_iff]
            by_cases hj : j.val = 0
            · left; exact Fin.ext hj
            · right; omega
          have hnotmem : (⟨0, hm⟩ : Fin t) ∉ Finset.univ.filter fun j : Fin t => 0 < j.val := by
            simp
          have hprod : ∏ j : Fin t, P.init.ofLp (a j, b j) =
              P.init.ofLp (a ⟨0, hm⟩, b ⟨0, hm⟩) *
                ∏ j ∈ Finset.univ.filter (fun j : Fin t => 0 < j.val), P.init.ofLp (a j, b j) := by
            conv_lhs => rw [hpart, Finset.prod_insert hnotmem]
          exact hprod
        · simp [hc]
      · simp only [hanc, ↓reduceIte]
        have hex : ∃ j : Fin t, anc j ≠ false := by
          by_contra hall; push Not at hall; exact hanc (funext hall)
        obtain ⟨j₀, hj₀⟩ := hex
        by_cases hj0 : j₀.val = 0
        · have hj0' : j₀ = ⟨0, hm⟩ := Fin.ext hj0; subst hj0'; simp [hj₀]
        · have hmem : j₀ ∈ Finset.univ.filter fun j : Fin t => 0 < j.val := by
            simp only [Finset.mem_filter, Finset.mem_univ, true_and]; omega
          rw [Finset.prod_eq_zero hmem (by simp [hj₀]), mul_zero]
          simp
    | succ s ihs =>
      exact stateAt_repeatRun_inner_succ P t agg x y 0 s hm hs hstep
        (Nat.le_of_succ_le hstep) (fun a' b' anc' c' => ihs (Nat.le_of_succ_le hs)
          (Nat.le_of_succ_le hstep) a' b' anc' c') a b anc c
  | succ m ihm =>
    induction s generalizing a b anc c with
    | zero =>
      have hm_prev : m < t := by omega
      have hstep_prev : m * (P.qubits + 1) + P.qubits ≤ (P.repeatRun t agg).qubits := by
        rw [qubits_repeatRun]
        have : (m + 1) * (P.qubits + 1) ≤ t * (P.qubits + 1) :=
          Nat.mul_le_mul_right _ (Nat.le_of_lt hm)
        rw [Nat.succ_mul] at this
        omega
      have hk_eq : (m + 1) * (P.qubits + 1) + 0 = (m * (P.qubits + 1) + P.qubits) + 1 := by
        rw [Nat.succ_mul]; omega
      have hstep_succ : (m * (P.qubits + 1) + P.qubits) + 1 ≤ (P.repeatRun t agg).qubits :=
        hk_eq ▸ hstep
      have hdiv : (m * (P.qubits + 1) + P.qubits) / (P.qubits + 1) = m := by
        rw [mul_comm m, Nat.mul_add_div (Nat.succ_pos _), Nat.div_eq_of_lt (Nat.lt_succ_self _),
          add_zero]
      have hmod : (m * (P.qubits + 1) + P.qubits) % (P.qubits + 1) = P.qubits := by
        rw [mul_comm m, Nat.mul_add_mod, Nat.mod_eq_of_lt (Nat.lt_succ_self _)]
      have hcast :
          ((P.repeatRun t agg).stateAt x y ((m + 1) * (P.qubits + 1) + 0) hstep).ofLp
            (a, (b, anc), c) =
          ((P.repeatRun t agg).stateAt x y ((m * (P.qubits + 1) + P.qubits) + 1) hstep_succ).ofLp
            (a, (b, anc), c) := by
        rw [stateAt_congr _ x y hk_eq hstep hstep_succ]
      rw [hcast]
      rw [stateAt_succ]
      have hsp_true : (P.repeatRun t agg).speaker
          ⟨m * (P.qubits + 1) + P.qubits, hstep_succ⟩ = true := by
        simp [repeatRun, hmod]
      rw [hsp_true]
      simp only [Bool.true_eq_false, ↓reduceIte]
      have hbob : (P.repeatRun t agg).bobU ⟨m * (P.qubits + 1) + P.qubits, hstep_succ⟩ y =
          swapAncMat ⟨m, hm_prev⟩ := by simp [repeatRun, hmod, hdiv]
      rw [hbob]
      let q₀ : ((Fin t → P.HB) × (Fin t → Bool)) × Bool :=
        swapAncEquiv ⟨m, hm_prev⟩ ((b, anc), c)
      change ∑ p : (Fin t → P.HB) × (Fin t → Bool), ∑ c' : Bool,
          (if ((b, anc), c) = swapAncEquiv ⟨m, hm_prev⟩ (p, c') then (1 : ℂ) else 0) *
            ((P.repeatRun t agg).stateAt x y (m * (P.qubits + 1) + P.qubits) hstep_prev).ofLp
              (a, p, c') = _
      rw [← Fintype.sum_prod_type', Finset.sum_eq_single q₀]
      · rw [Prod.mk.eta]
        have hq0 : ((b, anc), c) = swapAncEquiv ⟨m, hm_prev⟩ q₀ :=
          ((swapAncEquiv ⟨m, hm_prev⟩).left_inv _).symm
        simp only [eq_true hq0, ↓reduceIte, one_mul]
        have hq0_def : q₀ = ((b, Function.update anc ⟨m, hm_prev⟩ c), anc ⟨m, hm_prev⟩) := rfl
        rw [hq0_def, ihm P.qubits hm_prev le_rfl hstep_prev]
        have hlt_part : Finset.univ.filter (fun j : Fin t => j.val < m + 1) =
            insert (⟨m, hm_prev⟩ : Fin t) (Finset.univ.filter fun j : Fin t => j.val < m) := by
          ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]
          exact ⟨fun h => by by_cases heq : j.val = m; · exact Or.inl (Fin.ext heq)
                             · exact Or.inr (by omega),
                 fun h => by
                   rcases h with rfl | h
                   · dsimp; omega
                   · omega⟩
        have hlt_notmem : (⟨m, hm_prev⟩ : Fin t) ∉
            Finset.univ.filter fun j : Fin t => j.val < m := by simp
        have hgt_part : Finset.univ.filter (fun j : Fin t => m < j.val) =
            insert (⟨m + 1, hm⟩ : Fin t) (Finset.univ.filter fun j : Fin t => m + 1 < j.val) := by
          ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]
          exact ⟨fun h => by by_cases heq : j.val = m + 1; · exact Or.inl (Fin.ext heq)
                             · exact Or.inr (by omega),
                 fun h => by
                   rcases h with rfl | h
                   · dsimp; omega
                   · omega⟩
        have hgt_notmem : (⟨m + 1, hm⟩ : Fin t) ∉
            Finset.univ.filter fun j : Fin t => m + 1 < j.val := by simp
        have hprod1 : ∏ j ∈ Finset.univ.filter (fun j : Fin t => j.val < m),
            (P.finalState x y).ofLp (a j, b j, Function.update anc ⟨m, hm_prev⟩ c j) =
            ∏ j ∈ Finset.univ.filter (fun j : Fin t => j.val < m),
              (P.finalState x y).ofLp (a j, b j, anc j) := by
          refine Finset.prod_congr rfl fun j hj => ?_
          have hne : j ≠ ⟨m, hm_prev⟩ := by
            simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
            intro h; have := congrArg Fin.val h; dsimp at this; omega
          rw [Function.update_of_ne hne]
        have hprod2 : ∏ j ∈ Finset.univ.filter (fun j : Fin t => m + 1 < j.val),
            (if Function.update anc ⟨m, hm_prev⟩ c j = false then P.init.ofLp (a j, b j) else 0) =
            ∏ j ∈ Finset.univ.filter (fun j : Fin t => m + 1 < j.val),
              if anc j = false then P.init.ofLp (a j, b j) else 0 := by
          refine Finset.prod_congr rfl fun j hj => ?_
          have hne : j ≠ ⟨m, hm_prev⟩ := by
            simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
            intro h; have := congrArg Fin.val h; dsimp at this; omega
          rw [Function.update_of_ne hne]
        have hne_m : (⟨m + 1, hm⟩ : Fin t) ≠ ⟨m, hm_prev⟩ := by
          intro h; have := congrArg Fin.val h; dsimp at this; omega
        rw [hprod1, hgt_part, Finset.prod_insert hgt_notmem, hprod2, hlt_part,
          Finset.prod_insert hlt_notmem, Function.update_self, Function.update_of_ne hne_m]
        simp only [stateAt_zero, initState_ofLp, finalState_eq_stateAt]
        by_cases hc : c = false <;> by_cases hanc1 : anc ⟨m + 1, hm⟩ = false <;>
          simp [hc, hanc1]
        ring
      · intro r _ hne
        have : ((b, anc), c) ≠ swapAncEquiv ⟨m, hm_prev⟩ r := fun h =>
          hne (by
            rw [show q₀ = swapAncEquiv ⟨m, hm_prev⟩ ((b, anc), c) from rfl, h]
            exact ((swapAncEquiv ⟨m, hm_prev⟩).left_inv r).symm)
        simp [this]
      · intro hmem; exact absurd (Finset.mem_univ _) hmem
    | succ s ihs =>
      exact stateAt_repeatRun_inner_succ P t agg x y (m + 1) s hm hs hstep
        (Nat.le_of_succ_le hstep) (fun a' b' anc' c' => ihs (Nat.le_of_succ_le hs)
          (Nat.le_of_succ_le hstep) a' b' anc' c') a b anc c

/-- Final state of `repeatRun`: product of `t` independent copies of `P.finalState x y` in
`(A_j, B_j, anc_j)` tensored with `|0⟩_C`. -/
private theorem finalState_repeatRun {Z' : Type*} [Fintype Z'] [DecidableEq Z']
    (P : QuantumProtocol X Y Z) (t : ℕ) (agg : (Fin t → Z) → Z') (x : X) (y : Y)
    (a : Fin t → P.HA) (b : Fin t → P.HB) (anc : Fin t → Bool) (c : Bool) :
    ((P.repeatRun t agg).finalState x y).ofLp (a, (b, anc), c) =
      (if c = false then 1 else 0) * ∏ j : Fin t, (P.finalState x y).ofLp (a j, b j, anc j) := by
  cases t with
  | zero =>
    have hanc : anc = fun _ => false := funext fun i => i.elim0
    subst hanc
    rw [finalState_eq_stateAt]
    rw [stateAt_congr _ x y (show (P.repeatRun 0 agg).qubits = 0 by simp) le_rfl (by simp)]
    change (if c = false then (if (fun _ : Fin 0 => false) = fun _ => false then
        ∏ j : Fin 0, P.init.ofLp (a j, b j) else 0) else 0) = _
    simp
  | succ m =>
    have hm : m < m + 1 := Nat.lt_succ_self m
    have hstep_prev : m * (P.qubits + 1) + P.qubits ≤ (P.repeatRun (m + 1) agg).qubits := by
      rw [qubits_repeatRun, Nat.succ_mul]; omega
    have hk_eq : (P.repeatRun (m + 1) agg).qubits = (m * (P.qubits + 1) + P.qubits) + 1 := by
      rw [qubits_repeatRun, Nat.succ_mul]; omega
    have hstep_succ : (m * (P.qubits + 1) + P.qubits) + 1 ≤ (P.repeatRun (m + 1) agg).qubits :=
      hk_eq ▸ le_rfl
    have hdiv : (m * (P.qubits + 1) + P.qubits) / (P.qubits + 1) = m := by
      rw [mul_comm m, Nat.mul_add_div (Nat.succ_pos _), Nat.div_eq_of_lt (Nat.lt_succ_self _),
        add_zero]
    have hmod : (m * (P.qubits + 1) + P.qubits) % (P.qubits + 1) = P.qubits := by
      rw [mul_comm m, Nat.mul_add_mod, Nat.mod_eq_of_lt (Nat.lt_succ_self _)]
    have hcast :
        ((P.repeatRun (m + 1) agg).finalState x y).ofLp (a, (b, anc), c) =
        ((P.repeatRun (m + 1) agg).stateAt x y ((m * (P.qubits + 1) + P.qubits) + 1)
          hstep_succ).ofLp (a, (b, anc), c) := by
      rw [finalState_eq_stateAt]
      rw [stateAt_congr _ x y hk_eq le_rfl hstep_succ]
    rw [hcast]
    rw [stateAt_succ]
    have hsp_true : (P.repeatRun (m + 1) agg).speaker
        ⟨m * (P.qubits + 1) + P.qubits, hstep_succ⟩ = true := by
      simp [repeatRun, hmod]
    rw [hsp_true]
    simp only [Bool.true_eq_false, ↓reduceIte]
    have hbob : (P.repeatRun (m + 1) agg).bobU ⟨m * (P.qubits + 1) + P.qubits, hstep_succ⟩ y =
        swapAncMat ⟨m, hm⟩ := by
      simp [repeatRun, hmod, hdiv]
    rw [hbob]
    let q₀ : ((Fin (m + 1) → P.HB) × (Fin (m + 1) → Bool)) × Bool :=
      swapAncEquiv ⟨m, hm⟩ ((b, anc), c)
    change ∑ p : (Fin (m + 1) → P.HB) × (Fin (m + 1) → Bool), ∑ c' : Bool,
        (if ((b, anc), c) = swapAncEquiv ⟨m, hm⟩ (p, c') then (1 : ℂ) else 0) *
          ((P.repeatRun (m + 1) agg).stateAt x y (m * (P.qubits + 1) + P.qubits) hstep_prev).ofLp
            (a, p, c') = _
    rw [← Fintype.sum_prod_type', Finset.sum_eq_single q₀]
    · rw [Prod.mk.eta]
      have hq0 : ((b, anc), c) = swapAncEquiv ⟨m, hm⟩ q₀ :=
        ((swapAncEquiv ⟨m, hm⟩).left_inv _).symm
      simp only [eq_true hq0, ↓reduceIte, one_mul]
      have hq0_def : q₀ = ((b, Function.update anc ⟨m, hm⟩ c), anc ⟨m, hm⟩) := rfl
      rw [hq0_def, stateAt_repeatRun_step P (m + 1) agg x y m P.qubits hm le_rfl hstep_prev]
      have hgt_empty : Finset.univ.filter (fun j : Fin (m + 1) => m < j.val) = ∅ := by
        ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty,
          iff_false]; omega
      have huniv : Finset.univ = insert (⟨m, hm⟩ : Fin (m + 1))
          (Finset.univ.filter fun j : Fin (m + 1) => j.val < m) := by
        ext j; simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_filter, true_and,
          true_iff]
        by_cases heq : j.val = m
        · left; exact Fin.ext heq
        · right; omega
      have hnotmem : (⟨m, hm⟩ : Fin (m + 1)) ∉
          Finset.univ.filter fun j : Fin (m + 1) => j.val < m := by simp
      have hprod1 : ∏ j ∈ Finset.univ.filter (fun j : Fin (m + 1) => j.val < m),
          (P.finalState x y).ofLp (a j, b j, Function.update anc ⟨m, hm⟩ c j) =
          ∏ j ∈ Finset.univ.filter (fun j : Fin (m + 1) => j.val < m),
            (P.finalState x y).ofLp (a j, b j, anc j) := by
        refine Finset.prod_congr rfl fun j hj => ?_
        have hne : j ≠ ⟨m, hm⟩ := by
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
          intro h; have := congrArg Fin.val h; dsimp at this; omega
        rw [Function.update_of_ne hne]
      rw [hgt_empty, Finset.prod_empty, mul_one, hprod1, Function.update_self]
      conv_rhs => rw [huniv, Finset.prod_insert hnotmem]
      simp only [finalState_eq_stateAt]
      by_cases hc : c = false
      · simp [hc]; ring
      · simp [hc]
    · intro r _ hne
      have : ((b, anc), c) ≠ swapAncEquiv ⟨m, hm⟩ r := fun h =>
        hne (by
          rw [show q₀ = swapAncEquiv ⟨m, hm⟩ ((b, anc), c) from rfl, h]
          exact ((swapAncEquiv ⟨m, hm⟩).left_inv r).symm)
      simp [this]
    · intro hmem; exact absurd (Finset.mem_univ _) hmem

/-- Exact output probability of `repeatRun`: sum over all `t`-tuples of outcomes `v` aggregating
to `z'` of the product `∏ j, P.outProb x y (v j)`. -/
theorem outProb_repeatRun {Z' : Type*} [Fintype Z'] [DecidableEq Z']
    (P : QuantumProtocol X Y Z) (t : ℕ) (agg : (Fin t → Z) → Z') (x : X) (y : Y) (z' : Z') :
    (P.repeatRun t agg).outProb x y z' =
      ∑ v ∈ Finset.univ.filter (fun v : Fin t → Z => agg v = z'),
        ∏ j : Fin t, P.outProb x y (v j) := by
  have hc : (P.repeatRun t agg).outProbC' x y z' =
      ∑ v ∈ Finset.univ.filter (fun v : Fin t → Z => agg v = z'),
        ∏ j : Fin t, P.outProbC' x y (v j) := by
    dsimp only [outProbC']
    have hmeas : ∀ bc₁ bc₂ : ((Fin t → P.HB) × (Fin t → Bool)) × Bool,
        (P.repeatRun t agg).meas y z' bc₁ bc₂ =
          ∑ v ∈ Finset.univ.filter (fun v : Fin t → Z => agg v = z'),
            prodMeasMat (fun j => P.meas y (v j)) bc₁ bc₂ := fun bc₁ bc₂ => by
      simp only [repeatRun, Matrix.sum_apply]
    change ∑ a : Fin t → P.HA,
      ∑ bc₁ : ((Fin t → P.HB) × (Fin t → Bool)) × Bool,
      ∑ bc₂ : ((Fin t → P.HB) × (Fin t → Bool)) × Bool,
        star (((P.repeatRun t agg).finalState x y).ofLp (a, bc₁.1, bc₁.2)) *
          (P.repeatRun t agg).meas y z' bc₁ bc₂ *
          ((P.repeatRun t agg).finalState x y).ofLp (a, bc₂.1, bc₂.2) = _
    simp_rw [hmeas]
    simp_rw [Finset.mul_sum, Finset.sum_mul]
    rw [Finset.sum_comm]
    have hswap1 : ∀ a : Fin t → P.HA,
        ∑ bc₁ : ((Fin t → P.HB) × (Fin t → Bool)) × Bool,
          ∑ bc₂ : ((Fin t → P.HB) × (Fin t → Bool)) × Bool,
            ∑ v ∈ Finset.univ.filter (fun v : Fin t → Z => agg v = z'),
              star (((P.repeatRun t agg).finalState x y).ofLp (a, bc₁.1, bc₁.2)) *
                prodMeasMat (fun j => P.meas y (v j)) bc₁ bc₂ *
                ((P.repeatRun t agg).finalState x y).ofLp (a, bc₂.1, bc₂.2) =
        ∑ v ∈ Finset.univ.filter (fun v : Fin t → Z => agg v = z'),
          ∑ bc₁ : ((Fin t → P.HB) × (Fin t → Bool)) × Bool,
            ∑ bc₂ : ((Fin t → P.HB) × (Fin t → Bool)) × Bool,
              star (((P.repeatRun t agg).finalState x y).ofLp (a, bc₁.1, bc₁.2)) *
                prodMeasMat (fun j => P.meas y (v j)) bc₁ bc₂ *
                ((P.repeatRun t agg).finalState x y).ofLp (a, bc₂.1, bc₂.2) := by
      intro a
      have h1 : ∀ bc₁,
          ∑ bc₂ : ((Fin t → P.HB) × (Fin t → Bool)) × Bool,
            ∑ v ∈ Finset.univ.filter (fun v : Fin t → Z => agg v = z'),
              star (((P.repeatRun t agg).finalState x y).ofLp (a, bc₁.1, bc₁.2)) *
                prodMeasMat (fun j => P.meas y (v j)) bc₁ bc₂ *
                ((P.repeatRun t agg).finalState x y).ofLp (a, bc₂.1, bc₂.2) =
          ∑ v ∈ Finset.univ.filter (fun v : Fin t → Z => agg v = z'),
            ∑ bc₂ : ((Fin t → P.HB) × (Fin t → Bool)) × Bool,
              star (((P.repeatRun t agg).finalState x y).ofLp (a, bc₁.1, bc₁.2)) *
                prodMeasMat (fun j => P.meas y (v j)) bc₁ bc₂ *
                ((P.repeatRun t agg).finalState x y).ofLp (a, bc₂.1, bc₂.2) :=
        fun _ => Finset.sum_comm
      simp_rw [h1]
      exact Finset.sum_comm
    have houter :
        ∑ bc₁ : ((Fin t → P.HB) × (Fin t → Bool)) × Bool,
          ∑ a : Fin t → P.HA,
            ∑ bc₂ : ((Fin t → P.HB) × (Fin t → Bool)) × Bool,
              ∑ v ∈ Finset.univ.filter (fun v : Fin t → Z => agg v = z'),
                star (((P.repeatRun t agg).finalState x y).ofLp (a, bc₁.1, bc₁.2)) *
                  prodMeasMat (fun j => P.meas y (v j)) bc₁ bc₂ *
                  ((P.repeatRun t agg).finalState x y).ofLp (a, bc₂.1, bc₂.2) =
        ∑ v ∈ Finset.univ.filter (fun v : Fin t → Z => agg v = z'),
          ∑ a : Fin t → P.HA,
            ∑ bc₁ : ((Fin t → P.HB) × (Fin t → Bool)) × Bool,
              ∑ bc₂ : ((Fin t → P.HB) × (Fin t → Bool)) × Bool,
                star (((P.repeatRun t agg).finalState x y).ofLp (a, bc₁.1, bc₁.2)) *
                  prodMeasMat (fun j => P.meas y (v j)) bc₁ bc₂ *
                  ((P.repeatRun t agg).finalState x y).ofLp (a, bc₂.1, bc₂.2) := by
      rw [Finset.sum_comm]
      simp_rw [hswap1]
      exact Finset.sum_comm
    rw [houter]
    refine Finset.sum_congr rfl fun v _ => ?_
    have hterm : ∀ a : Fin t → P.HA,
        ∑ bc₁ : ((Fin t → P.HB) × (Fin t → Bool)) × Bool,
          ∑ bc₂ : ((Fin t → P.HB) × (Fin t → Bool)) × Bool,
            star (((P.repeatRun t agg).finalState x y).ofLp (a, bc₁.1, bc₁.2)) *
              prodMeasMat (fun j => P.meas y (v j)) bc₁ bc₂ *
              ((P.repeatRun t agg).finalState x y).ofLp (a, bc₂.1, bc₂.2) =
        ∏ j : Fin t, ∑ bc₁ : P.HB × Bool, ∑ bc₂ : P.HB × Bool,
          star ((P.finalState x y).ofLp (a j, bc₁.1, bc₁.2)) *
            P.meas y (v j) bc₁ bc₂ * (P.finalState x y).ofLp (a j, bc₂.1, bc₂.2) := by
      intro a
      simp only [Fintype.sum_prod_type]
      have hcollapse_c : ∀ b₁ anc₁ b₂ anc₂,
          ∑ c₁ : Bool, ∑ c₂ : Bool,
            star (((P.repeatRun t agg).finalState x y).ofLp (a, (b₁, anc₁), c₁)) *
              prodMeasMat (fun j => P.meas y (v j)) ((b₁, anc₁), c₁) ((b₂, anc₂), c₂) *
              ((P.repeatRun t agg).finalState x y).ofLp (a, (b₂, anc₂), c₂) =
          ∏ j : Fin t,
            star ((P.finalState x y).ofLp (a j, b₁ j, anc₁ j)) *
              P.meas y (v j) (b₁ j, anc₁ j) (b₂ j, anc₂ j) *
              (P.finalState x y).ofLp (a j, b₂ j, anc₂ j) := by
        intro b₁ anc₁ b₂ anc₂
        simp only [finalState_repeatRun, prodMeasMat, Fintype.sum_bool, ↓reduceIte,
          Bool.true_eq_false, zero_mul, mul_zero, star_zero, zero_add, one_mul,
          star_prod, ← Finset.prod_mul_distrib]
      have hrearr :
          ∑ b₁ : Fin t → P.HB, ∑ anc₁ : Fin t → Bool, ∑ c₁ : Bool,
            ∑ b₂ : Fin t → P.HB, ∑ anc₂ : Fin t → Bool, ∑ c₂ : Bool,
              star (((P.repeatRun t agg).finalState x y).ofLp (a, (b₁, anc₁), c₁)) *
                prodMeasMat (fun j => P.meas y (v j)) ((b₁, anc₁), c₁) ((b₂, anc₂), c₂) *
                ((P.repeatRun t agg).finalState x y).ofLp (a, (b₂, anc₂), c₂) =
          ∑ b₁ : Fin t → P.HB, ∑ anc₁ : Fin t → Bool,
            ∑ b₂ : Fin t → P.HB, ∑ anc₂ : Fin t → Bool,
              ∑ c₁ : Bool, ∑ c₂ : Bool,
                star (((P.repeatRun t agg).finalState x y).ofLp (a, (b₁, anc₁), c₁)) *
                  prodMeasMat (fun j => P.meas y (v j)) ((b₁, anc₁), c₁) ((b₂, anc₂), c₂) *
                  ((P.repeatRun t agg).finalState x y).ofLp (a, (b₂, anc₂), c₂) := by
        refine Finset.sum_congr rfl fun b₁ _ => Finset.sum_congr rfl fun anc₁ _ => ?_
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun b₂ _ => ?_
        rw [Finset.sum_comm]
      rw [hrearr]
      simp_rw [hcollapse_c]
      let e2 : (Fin t → (P.HB × Bool) × (P.HB × Bool)) ≃
          ((Fin t → P.HB) × (Fin t → Bool)) × ((Fin t → P.HB) × (Fin t → Bool)) :=
        { toFun := fun w => ((fun j => (w j).1.1, fun j => (w j).1.2),
            (fun j => (w j).2.1, fun j => (w j).2.2))
          invFun := fun p j => ((p.1.1 j, p.1.2 j), (p.2.1 j, p.2.2 j))
          left_inv := fun _ => rfl
          right_inv := fun _ => rfl }
      have hlhs :
          ∑ b₁ : Fin t → P.HB, ∑ anc₁ : Fin t → Bool,
            ∑ b₂ : Fin t → P.HB, ∑ anc₂ : Fin t → Bool,
              ∏ j : Fin t,
                star ((P.finalState x y).ofLp (a j, b₁ j, anc₁ j)) *
                  P.meas y (v j) (b₁ j, anc₁ j) (b₂ j, anc₂ j) *
                  (P.finalState x y).ofLp (a j, b₂ j, anc₂ j) =
          ∑ w : Fin t → (P.HB × Bool) × (P.HB × Bool),
            ∏ j : Fin t,
              star ((P.finalState x y).ofLp (a j, (w j).1.1, (w j).1.2)) *
                P.meas y (v j) (w j).1 (w j).2 *
                (P.finalState x y).ofLp (a j, (w j).2.1, (w j).2.2) := by
        rw [← Equiv.sum_comp e2.symm]
        simp only [Fintype.sum_prod_type]
        refine Finset.sum_congr rfl fun b₁ _ => Finset.sum_congr rfl fun anc₁ _ =>
          Finset.sum_congr rfl fun b₂ _ => Finset.sum_congr rfl fun anc₂ _ => rfl
      refine hlhs.trans ((Fintype.prod_sum
        (f := fun (j : Fin t) (w : (P.HB × Bool) × (P.HB × Bool)) =>
          star ((P.finalState x y).ofLp (a j, w.1.1, w.1.2)) * P.meas y (v j) w.1 w.2 *
            (P.finalState x y).ofLp (a j, w.2.1, w.2.2))).symm.trans ?_)
      refine Finset.prod_congr rfl fun j _ => by simp only [Fintype.sum_prod_type]
    simp_rw [hterm]
    exact (Fintype.prod_sum (f := fun (j : Fin t) (a₀ : P.HA) =>
      ∑ bc₁ : P.HB × Bool, ∑ bc₂ : P.HB × Bool,
        star ((P.finalState x y).ofLp (a₀, bc₁.1, bc₁.2)) * P.meas y (v j) bc₁ bc₂ *
          (P.finalState x y).ofLp (a₀, bc₂.1, bc₂.2))).symm
  have hre := congrArg Complex.re hc
  simp only [outProbC'_eq_ofReal, ← Complex.ofReal_prod, ← Complex.ofReal_sum,
    Complex.ofReal_re] at hre
  exact hre

/-! ### Majority amplification and exponential-moment threshold tail bounds -/

/-- Elementary majority tail bound on `2 * r` independent Bernoulli trials with error `p ≤ 1 / 2`:
the probability of at least `r` errors is at most `(4 * p * (1 - p)) ^ r`. -/
theorem bernoulli_majority_tail_le {r : ℕ} {p : ℝ} (hp0 : 0 ≤ p) (hp : p ≤ 1 / 2) :
    ∑ v ∈ Finset.univ.filter (fun v : Fin (2 * r) → Bool =>
        r ≤ (Finset.univ.filter fun j => v j = true).card),
      ∏ j : Fin (2 * r), (if v j = true then p else 1 - p) ≤ (4 * p * (1 - p)) ^ r := by
  have hterm : ∀ v : Fin (2 * r) → Bool,
      r ≤ (Finset.univ.filter fun j => v j = true).card →
      ∏ j : Fin (2 * r), (if v j = true then p else 1 - p) ≤ (p * (1 - p)) ^ r := by
    intro v hv
    let k := (Finset.univ.filter fun j => v j = true).card
    have hk_le : k ≤ 2 * r := (Finset.card_filter_le _ _).trans (by simp)
    have hprod : ∏ j : Fin (2 * r), (if v j = true then p else 1 - p) =
        p ^ k * (1 - p) ^ (2 * r - k) := by
      have hsplit := Finset.prod_filter_mul_prod_filter_not
        (s := (Finset.univ : Finset (Fin (2 * r))))
        (p := fun j => v j = true) (f := fun j => if v j = true then p else 1 - p)
      rw [← hsplit]
      have h1 : ∏ j ∈ Finset.univ.filter (fun j => v j = true),
          (if v j = true then p else 1 - p) = p ^ k := by
        calc ∏ j ∈ Finset.univ.filter (fun j => v j = true),
              (if v j = true then p else 1 - p)
            = ∏ _j ∈ Finset.univ.filter (fun j => v j = true), p :=
              Finset.prod_congr rfl fun j hj => by simp [(Finset.mem_filter.mp hj).2]
          _ = p ^ k := by simp [k]
      have h2 : ∏ j ∈ Finset.univ.filter (fun j => ¬v j = true),
          (if v j = true then p else 1 - p) = (1 - p) ^ (2 * r - k) := by
        calc ∏ j ∈ Finset.univ.filter (fun j => ¬v j = true),
              (if v j = true then p else 1 - p)
            = ∏ _j ∈ Finset.univ.filter (fun j => ¬v j = true), (1 - p) :=
              Finset.prod_congr rfl fun j hj => by simp [(Finset.mem_filter.mp hj).2]
          _ = (1 - p) ^ (Finset.univ.filter fun j : Fin (2 * r) => ¬v j = true).card := by
              rw [Finset.prod_const]
          _ = (1 - p) ^ (2 * r - k) := by
              congr 1
              have hdisj : Disjoint (Finset.univ.filter fun j : Fin (2 * r) => v j = true)
                  (Finset.univ.filter fun j : Fin (2 * r) => ¬v j = true) :=
                Finset.disjoint_filter.mpr fun _ _ h1 h2 => h2 h1
              have hunion : (Finset.univ.filter fun j : Fin (2 * r) => v j = true) ∪
                  (Finset.univ.filter fun j : Fin (2 * r) => ¬v j = true) = Finset.univ := by
                ext j; simp
              have hsum := congrArg Finset.card hunion
              rw [Finset.card_union_of_disjoint hdisj, Finset.card_univ, Fintype.card_fin] at hsum
              omega
      rw [h1, h2]
    rw [hprod]
    have hpow : p ^ k = p ^ r * p ^ (k - r) := by
      rw [← pow_add, show r + (k - r) = k by omega]
    have hle1 : p ^ (k - r) ≤ (1 - p) ^ (k - r) :=
      pow_le_pow_left₀ hp0 (by linarith) _
    have h1p : 0 ≤ 1 - p := by linarith
    calc p ^ k * (1 - p) ^ (2 * r - k)
        = p ^ r * (p ^ (k - r) * (1 - p) ^ (2 * r - k)) := by rw [hpow]; ring
      _ ≤ p ^ r * ((1 - p) ^ (k - r) * (1 - p) ^ (2 * r - k)) :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_right hle1 (pow_nonneg h1p _)) (pow_nonneg hp0 _)
      _ = (p * (1 - p)) ^ r := by
          rw [← pow_add, show k - r + (2 * r - k) = r by omega, mul_pow]
  calc ∑ v ∈ Finset.univ.filter (fun v : Fin (2 * r) → Bool =>
          r ≤ (Finset.univ.filter fun j => v j = true).card),
        ∏ j : Fin (2 * r), (if v j = true then p else 1 - p)
      ≤ ∑ _v ∈ Finset.univ.filter (fun v : Fin (2 * r) → Bool =>
          r ≤ (Finset.univ.filter fun j => v j = true).card), (p * (1 - p)) ^ r :=
        Finset.sum_le_sum fun v hv => hterm v (Finset.mem_filter.mp hv).2
    _ = ((Finset.univ.filter (fun v : Fin (2 * r) → Bool =>
          r ≤ (Finset.univ.filter fun j => v j = true).card)).card : ℝ) * (p * (1 - p)) ^ r := by
        simp
    _ ≤ (Fintype.card (Fin (2 * r) → Bool) : ℝ) * (p * (1 - p)) ^ r := by
        refine mul_le_mul_of_nonneg_right ?_ (pow_nonneg (by nlinarith) _)
        exact_mod_cast Finset.card_le_univ _
    _ = (4 * p * (1 - p)) ^ r := by
        rw [Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]
        push_cast
        rw [pow_mul, show (2 : ℝ) ^ 2 = 4 by norm_num, ← mul_pow]
        congr 1; ring

/-- Majority amplification for Boolean quantum protocols solving a partial Boolean function. -/
theorem solves_amplify_partial {f : X → Y → Option Bool} {ε : ℝ} {P : QuantumProtocol X Y Bool}
    (hP : P.Solves ε (partialRel f)) (hε : ε ≤ 1 / 2) (r : ℕ) :
    (P.repeatRun (2 * r) fun v =>
      decide (r < (Finset.univ.filter fun j => v j = true).card)).Solves
      ((4 * ε * (1 - ε)) ^ r) (partialRel f) := by
  let agg : (Fin (2 * r) → Bool) → Bool := fun v =>
    decide (r < (Finset.univ.filter fun j => v j = true).card)
  intro x y
  cases hf : f x y with
  | none =>
    have hzero : (P.repeatRun (2 * r) agg).errorProb (partialRel f) x y = 0 :=
      (P.repeatRun (2 * r) agg).errorProb_bool_of_eq_none hf
    rw [hzero]
    have hε0 : 0 ≤ ε := by
      have := hP x y
      have hge : (0 : ℝ) ≤ P.errorProb (partialRel f) x y := by
        rw [errorProb_eq_sum]
        exact Finset.sum_nonneg fun z _ => by
          split_ifs <;> [exact le_rfl; exact P.outProb_nonneg x y z]
      linarith
    exact pow_nonneg (by nlinarith) r
  | some b =>
    have hprob_sum := P.outProb_bool_add x y
    have hprob_nonneg := P.outProb_nonneg x y
    have herr := hP x y
    have hmono : ∀ p : ℝ, 0 ≤ p → p ≤ ε → (4 * p * (1 - p)) ^ r ≤ (4 * ε * (1 - ε)) ^ r := by
      intro p hp0 hpε
      refine pow_le_pow_left₀ (by nlinarith) ?_ r
      nlinarith
    cases b
    · rw [P.errorProb_bool_of_eq_some_false hf] at herr
      rw [(P.repeatRun (2 * r) agg).errorProb_bool_of_eq_some_false hf]
      rw [outProb_repeatRun]
      let p := P.outProb x y true
      have hp0 : 0 ≤ p := hprob_nonneg true
      have hpε : p ≤ ε := herr
      have hsub : Finset.univ.filter (fun v : Fin (2 * r) → Bool => agg v = true) ⊆
          Finset.univ.filter (fun v : Fin (2 * r) → Bool =>
            r ≤ (Finset.univ.filter fun j => v j = true).card) := by
        intro v hv
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, agg, decide_eq_true_eq] at hv ⊢
        omega
      have hrew : ∀ v : Fin (2 * r) → Bool,
          ∏ j : Fin (2 * r), P.outProb x y (v j) =
            ∏ j : Fin (2 * r), (if v j = true then p else 1 - p) := by
        intro v
        refine Finset.prod_congr rfl fun j _ => ?_
        cases v j
        · simp only [Bool.false_eq_true, ↓reduceIte]; linarith
        · simp [p]
      simp_rw [hrew]
      refine (Finset.sum_le_sum_of_subset_of_nonneg hsub fun v _ _ =>
        Finset.prod_nonneg fun j _ => by split_ifs <;> linarith).trans ?_
      exact (bernoulli_majority_tail_le hp0 (hpε.trans hε)).trans (hmono p hp0 hpε)
    · rw [P.errorProb_bool_of_eq_some_true hf] at herr
      rw [(P.repeatRun (2 * r) agg).errorProb_bool_of_eq_some_true hf]
      rw [outProb_repeatRun]
      let p := P.outProb x y false
      have hp0 : 0 ≤ p := hprob_nonneg false
      have hpε : p ≤ ε := herr
      let flip : (Fin (2 * r) → Bool) ≃ (Fin (2 * r) → Bool) :=
        { toFun := fun v j => !v j
          invFun := fun v j => !v j
          left_inv := fun v => funext fun j => Bool.not_not (v j)
          right_inv := fun v => funext fun j => Bool.not_not (v j) }
      have hcard_flip : ∀ v : Fin (2 * r) → Bool,
          (Finset.univ.filter fun j => v j = true).card +
            (Finset.univ.filter fun j => (!v j) = true).card = 2 * r := by
        intro v
        have hdisj : Disjoint (Finset.univ.filter fun j : Fin (2 * r) => v j = true)
            (Finset.univ.filter fun j : Fin (2 * r) => ¬v j = true) :=
          Finset.disjoint_filter.mpr fun _ _ h1 h2 => h2 h1
        have hunion : (Finset.univ.filter fun j : Fin (2 * r) => v j = true) ∪
            (Finset.univ.filter fun j : Fin (2 * r) => ¬v j = true) = Finset.univ := by
          ext j; simp
        have h := congrArg Finset.card hunion
        rw [Finset.card_union_of_disjoint hdisj, Finset.card_univ, Fintype.card_fin] at h
        have heq : (Finset.univ.filter fun j => ¬v j = true) =
            Finset.univ.filter fun j => (!v j) = true := by
          ext j; cases v j <;> simp
        rwa [← heq]
      have hsum_eq :
          ∑ v ∈ Finset.univ.filter (fun v : Fin (2 * r) → Bool => agg v = false),
            ∏ j : Fin (2 * r), P.outProb x y (v j) =
          ∑ w ∈ Finset.univ.filter (fun w : Fin (2 * r) → Bool =>
              r ≤ (Finset.univ.filter fun j => w j = true).card),
            ∏ j : Fin (2 * r), (if w j = true then p else 1 - p) := by
        refine Finset.sum_bij (fun v _ => flip v) ?_ ?_ ?_ ?_
        · intro v hv
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, agg, decide_eq_false_iff_not,
            not_lt] at hv ⊢
          have := hcard_flip v
          change r ≤ (Finset.univ.filter fun j => (!v j) = true).card
          omega
        · intro v₁ _ v₂ _ h; exact flip.injective h
        · intro w hw
          refine ⟨flip w, ?_, flip.right_inv w⟩
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, agg, decide_eq_false_iff_not,
            not_lt] at hw ⊢
          have := hcard_flip w
          change (Finset.univ.filter fun j => (!w j) = true).card ≤ r
          omega
        · intro v _
          refine Finset.prod_congr rfl fun j _ => ?_
          cases hvj : v j
          · simp [flip, hvj, p]
          · simp only [flip, Equiv.coe_fn_mk, hvj, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
            linarith
      rw [hsum_eq]
      exact (bernoulli_majority_tail_le hp0 (hpε.trans hε)).trans (hmono p hp0 hpε)

/-- Characterizing finite upper bounds on quantum communication complexity `Q*_ε(R) ≤ q`. -/
theorem ecomplexity_le_iff {ε : ℝ} {R : X → Y → Z → Prop} {q : ℕ} :
    QuantumProtocol.ecomplexity ε R ≤ (q : ℕ∞) ↔
      ∃ P : QuantumProtocol X Y Z, P.Solves ε R ∧ P.qubits ≤ q := by
  constructor
  · intro h
    have hlt : QuantumProtocol.ecomplexity ε R < ((q + 1 : ℕ) : ℕ∞) :=
      lt_of_le_of_lt h (Nat.cast_lt.mpr (Nat.lt_succ_self q))
    rw [QuantumProtocol.ecomplexity_eq_iInf, iInf_lt_iff] at hlt
    obtain ⟨⟨P, hP⟩, hPq⟩ := hlt
    exact ⟨P, hP, Nat.lt_succ_iff.mp (Nat.cast_lt.mp hPq)⟩
  · rintro ⟨P, hP, hPq⟩
    exact iInf_le_of_le ⟨P, hP⟩ (Nat.cast_le.mpr hPq)

/-- Amplifying a `1 / 3`-error Boolean quantum protocol to `1 / 6` error multiplies its qubit cost
by at most `32` (plus `32` channel-capture qubits). -/
theorem ecomplexity_one_sixth_le_one_third {f : X → Y → Option Bool} :
    QuantumProtocol.ecomplexity (1 / 6) (partialRel f) ≤
      32 * (QuantumProtocol.ecomplexity (1 / 3) (partialRel f) + 1) := by
  by_cases htop : QuantumProtocol.ecomplexity (1 / 3) (partialRel f) = ⊤
  · rw [htop]
    have hmul : (32 : ℕ∞) * (⊤ + 1) = ⊤ := by simp
    rw [hmul]
    exact le_top
  · obtain ⟨q, hq⟩ := ENat.ne_top_iff_exists.mp htop
    rw [← hq]
    obtain ⟨P, hP, hPq⟩ := QuantumProtocol.ecomplexity_le_iff.mp hq.ge
    have hamp := solves_amplify_partial hP (by norm_num) 16
    have h89 : ((4 * (1 / 3 : ℝ) * (1 - 1 / 3)) ^ 16) ≤ 1 / 6 := by norm_num
    have hsol : (P.repeatRun (2 * 16) fun v =>
        decide (16 < (Finset.univ.filter fun j => v j = true).card)).Solves
        (1 / 6) (partialRel f) := fun x y => (hamp x y).trans h89
    refine (QuantumProtocol.ecomplexity_le_iff.mpr ⟨_, hsol, le_rfl⟩).trans ?_
    rw [qubits_repeatRun]
    have hnat : 2 * 16 * (P.qubits + 1) ≤ 32 * (q + 1) := by omega
    calc ((2 * 16 * (P.qubits + 1) : ℕ) : ℕ∞) ≤ ((32 * (q + 1) : ℕ) : ℕ∞) := Nat.cast_le.mpr hnat
      _ = 32 * ((q : ℕ∞) + 1) := by push_cast; rfl

/-- Exponential-moment upper tail bound for `t` independent Bernoulli(`q`) trials (`q ≤ p`) and
any parameter `c ≥ 1`: `Pr[S ≥ k] ≤ c ^ (-k) * (p * c + (1 - p)) ^ t`. -/
theorem bernoulli_upper_tail_le {t k : ℕ} {q p c : ℝ} (hq0 : 0 ≤ q) (hq1 : q ≤ 1)
    (hqp : q ≤ p) (hc : 1 ≤ c) :
    ∑ v ∈ Finset.univ.filter (fun v : Fin t → Bool =>
        k ≤ (Finset.univ.filter fun j => v j = true).card),
      ∏ j : Fin t, (if v j = true then q else 1 - q) ≤
      (c ^ k)⁻¹ * (p * c + (1 - p)) ^ t := by
  have hcpos : 0 < c := by linarith
  have hckpos : 0 < c ^ k := pow_pos hcpos k
  rw [inv_mul_eq_div, le_div_iff₀ hckpos, Finset.sum_mul]
  have hle :
      ∑ v ∈ Finset.univ.filter (fun v : Fin t → Bool =>
          k ≤ (Finset.univ.filter fun j => v j = true).card),
        (∏ j : Fin t, (if v j = true then q else 1 - q)) * c ^ k ≤
      ∑ v : Fin t → Bool,
        ∏ j : Fin t, (if v j = true then q * c else 1 - q) := by
    refine (Finset.sum_le_sum fun v hv => ?_).trans
      (Finset.sum_le_univ_sum_of_nonneg fun v =>
        Finset.prod_nonneg fun j _ => by split_ifs <;> nlinarith)
    have hkv : k ≤ (Finset.univ.filter fun j => v j = true).card := (Finset.mem_filter.mp hv).2
    have hprod_c : ∏ j : Fin t, (if v j = true then q * c else 1 - q) =
        (∏ j : Fin t, (if v j = true then q else 1 - q)) *
          c ^ (Finset.univ.filter fun j => v j = true).card := by
      have hfactor : ∀ j : Fin t,
          (if v j = true then q * c else 1 - q) =
            (if v j = true then q else 1 - q) * (if v j = true then c else 1) := by
        intro j; split_ifs <;> ring
      simp_rw [hfactor, Finset.prod_mul_distrib]
      congr 1
      rw [← Finset.prod_filter_mul_prod_filter_not (p := fun j => v j = true)]
      have h1 : ∏ j ∈ Finset.univ.filter (fun j => v j = true), (if v j = true then c else 1) =
          c ^ (Finset.univ.filter fun j => v j = true).card := by
        have hc1 : ∏ j ∈ Finset.univ.filter (fun j => v j = true), (if v j = true then c else 1) =
            ∏ _j ∈ Finset.univ.filter (fun j => v j = true), c :=
          Finset.prod_congr rfl fun j hj => by simp [(Finset.mem_filter.mp hj).2]
        rw [hc1, Finset.prod_const]
      have h2 : ∏ j ∈ Finset.univ.filter (fun j => ¬v j = true), (if v j = true then c else 1) =
          1 := Finset.prod_eq_one fun j hj => by simp [(Finset.mem_filter.mp hj).2]
      rw [h1, h2, mul_one]
    rw [hprod_c]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hc hkv)
      (Finset.prod_nonneg fun j _ => by split_ifs <;> linarith)
  refine hle.trans ?_
  rw [← Fintype.prod_sum (f := fun (_ : Fin t) (b : Bool) => if b = true then q * c else 1 - q)]
  simp only [Fintype.sum_bool, ↓reduceIte, Bool.false_eq_true, Finset.prod_const, Finset.card_univ,
    Fintype.card_fin]
  refine pow_le_pow_left₀ (by nlinarith) ?_ t
  nlinarith

/-- Exponential-moment lower tail bound for `t` independent Bernoulli(`q`) trials (`p ≤ q`) and
any parameter `0 < c ≤ 1`: `Pr[S < k] ≤ c ^ (-k) * (p * c + (1 - p)) ^ t`. -/
theorem bernoulli_lower_tail_le {t k : ℕ} {q p c : ℝ} (hq0 : 0 ≤ q) (hq1 : q ≤ 1)
    (hpq : p ≤ q) (hc0 : 0 < c) (hc1 : c ≤ 1) :
    ∑ v ∈ Finset.univ.filter (fun v : Fin t → Bool =>
        (Finset.univ.filter fun j => v j = true).card < k),
      ∏ j : Fin t, (if v j = true then q else 1 - q) ≤
      (c ^ k)⁻¹ * (p * c + (1 - p)) ^ t := by
  have hckpos : 0 < c ^ k := pow_pos hc0 k
  rw [inv_mul_eq_div, le_div_iff₀ hckpos, Finset.sum_mul]
  have hle :
      ∑ v ∈ Finset.univ.filter (fun v : Fin t → Bool =>
          (Finset.univ.filter fun j => v j = true).card < k),
        (∏ j : Fin t, (if v j = true then q else 1 - q)) * c ^ k ≤
      ∑ v : Fin t → Bool,
        ∏ j : Fin t, (if v j = true then q * c else 1 - q) := by
    refine (Finset.sum_le_sum fun v hv => ?_).trans
      (Finset.sum_le_univ_sum_of_nonneg fun v =>
        Finset.prod_nonneg fun j _ => by split_ifs <;> nlinarith)
    have hkv : (Finset.univ.filter fun j => v j = true).card ≤ k :=
      le_of_lt (Finset.mem_filter.mp hv).2
    have hprod_c : ∏ j : Fin t, (if v j = true then q * c else 1 - q) =
        (∏ j : Fin t, (if v j = true then q else 1 - q)) *
          c ^ (Finset.univ.filter fun j => v j = true).card := by
      have hfactor : ∀ j : Fin t,
          (if v j = true then q * c else 1 - q) =
            (if v j = true then q else 1 - q) * (if v j = true then c else 1) := by
        intro j; split_ifs <;> ring
      simp_rw [hfactor, Finset.prod_mul_distrib]
      congr 1
      rw [← Finset.prod_filter_mul_prod_filter_not (p := fun j => v j = true)]
      have h1 : ∏ j ∈ Finset.univ.filter (fun j => v j = true), (if v j = true then c else 1) =
          c ^ (Finset.univ.filter fun j => v j = true).card := by
        have hc1 : ∏ j ∈ Finset.univ.filter (fun j => v j = true), (if v j = true then c else 1) =
            ∏ _j ∈ Finset.univ.filter (fun j => v j = true), c :=
          Finset.prod_congr rfl fun j hj => by simp [(Finset.mem_filter.mp hj).2]
        rw [hc1, Finset.prod_const]
      have h2 : ∏ j ∈ Finset.univ.filter (fun j => ¬v j = true), (if v j = true then c else 1) =
          1 := Finset.prod_eq_one fun j hj => by simp [(Finset.mem_filter.mp hj).2]
      rw [h1, h2, mul_one]
    rw [hprod_c]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one hc0.le hc1 hkv)
      (Finset.prod_nonneg fun j _ => by split_ifs <;> linarith)
  refine hle.trans ?_
  rw [← Fintype.prod_sum (f := fun (_ : Fin t) (b : Bool) => if b = true then q * c else 1 - q)]
  simp only [Fintype.sum_bool, ↓reduceIte, Bool.false_eq_true, Finset.prod_const, Finset.card_univ,
    Fintype.card_fin]
  refine pow_le_pow_left₀ (by nlinarith) ?_ t
  nlinarith

end QuantumProtocol

end Papers.arxiv_2208_00029
