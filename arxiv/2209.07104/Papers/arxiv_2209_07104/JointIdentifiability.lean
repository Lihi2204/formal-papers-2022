module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: He Kong, Salah Sukkarieh, Travis J.
   Arnold, Tianshi Chen, Biqiang Mu, and Wei Xing Zheng, "Identifiability Analysis of Noise
   Covariances for LTI Stochastic Systems with Unknown Inputs", arXiv:2209.07104,
   https://arxiv.org/abs/2209.07104. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.LinearAlgebra.Matrix.Rank
public import Papers.arxiv_2209_07104.Defs

import PaperLib.LinearAlgebra.KalmanObservability.RankSupport
import PaperLib.LinearAlgebra.Matrix.Kronecker
import Mathlib.Data.Matrix.ColumnRowPartitioned
import TauCeti.LinearAlgebra.Matrix.Rank

/-!
# Joint Noise-Covariance Identifiability (`arXiv:2209.07104`)

This module formalizes the joint noise-covariance identifiability analysis of the single-step
measurement-difference design matrix `designMat` from Section III.B of He Kong, Salah Sukkarieh,
Travis J. Arnold, Tianshi Chen, Biqiang Mu, and Wei Xing Zheng, *Identifiability Analysis of
Noise Covariances for LTI Stochastic Systems with Unknown Inputs* (`arXiv:2209.07104`,
`NCI_TAC_V3.tex`), proved under standard Lean axioms.

## Main declarations

- `prop2_joint_necessary`: full column rank of `designMat A G C K` implies full column rank of
  the stacked decoupling matrix `kmMatrix A C K` and of `K * C * G` (`\label{ALS_fullrank}` part
  (i)).
- `card_le_of_designMat_fullColRank` and `prop2_r_lowerbound_ceil`: algebraic and ceiling-form
  lower bounds on the decoupled measurement dimension `r`.
- `prop2_joint_iff_of_eq_dim`: exact equivalence for joint full column rank when `G = 1` and
  `p = n` (`\label{ALS_fullrank}` part (ii)).
- `prop2_isCaseD_of_fullColRank` and `prop2_eq_zero_of_fullColRank`: under the decoupling
  condition `K * decouplingMat A B C D = 0`, full column rank of `designMat A 1 C K` forces
  `IsCaseD A B C D` and vanishing unknown inputs `B = 0 ∧ D = 0` (`\label{ALS_fullrank}` part
  (iii)).
- `exists_jointIdentifiable_witness_fin_two`: concrete `Fin 2` non-vacuity witness showing joint
  satisfiability of admissibility, nontrivial decoupling `K ≠ 0`, `K * decouplingMat A B C D = 0`,
  and full column rank of `designMat`.
-/

public section

namespace Papers.arxiv_2209_07104

open Matrix
open scoped Kronecker

private theorem mul_vecMulVec_eq_zero_of_mulVec_eq_zero {m p : Type*} [Fintype p]
    (M : Matrix m p ℝ) {v : p → ℝ} (hv : M *ᵥ v = 0) :
    M * Matrix.vecMulVec v v = 0 := by
  ext i j
  simp only [Matrix.mul_apply, Matrix.vecMulVec_apply, Matrix.zero_apply]
  have hvi : (M *ᵥ v) i = 0 := congrFun hv i
  simp only [Matrix.mulVec, dotProduct] at hvi
  calc ∑ k : p, M i k * (v k * v j)
      = (∑ k : p, M i k * v k) * v j := by
          rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun k _ ↦ ?_
          ring
    _ = 0 := by rw [hvi, zero_mul]

private theorem eq_zero_of_mul_eq_zero_of_mulVec_injective {r p q : Type*} [Fintype p]
    {K : Matrix r p ℝ} (hK : Function.Injective K.mulVec) {M : Matrix p q ℝ}
    (hKM : K * M = 0) : M = 0 := by
  ext i j
  have hcol : K *ᵥ (fun a ↦ M a j) = K *ᵥ 0 := by
    rw [Matrix.mulVec_zero]
    ext a
    simpa [Matrix.mulVec, dotProduct, Matrix.mul_apply] using congrFun (congrFun hKM a) j
  exact congrFun (hK hcol) i

private theorem rank_eq_card_of_mul_rank_eq_sq {k r : ℕ} (hle : r ≤ k) (hsq : r * r = k * k) :
    r = k := by
  refine le_antisymm hle ?_
  by_contra! hlt
  nlinarith

/-- Necessary condition for joint noise-covariance identifiability: if `designMat A G C K` has
full column rank, then both
`kmMatrix A C K` and `K * C * G` have full column rank. Note that this algebraic rank implication
holds for arbitrary `C : Matrix p n ℝ` without requiring full column rank of `C`. -/
theorem prop2_joint_necessary {n g p r : Type*} [Fintype n] [DecidableEq n] [Fintype g]
    [Fintype p] [DecidableEq p] {A : Matrix n n ℝ} {G : Matrix n g ℝ} {C : Matrix p n ℝ}
    {K : Matrix r p ℝ}
    (hfull : (designMat A G C K).rank = Fintype.card ((g × g) ⊕ (p × p))) :
    (kmMatrix A C K).rank = Fintype.card p ∧ (K * C * G).rank = Fintype.card g := by
  have hinj : Function.Injective (designMat A G C K).mulVec :=
    (Matrix.rank_eq_card_iff_mulVec_injective (designMat A G C K)).mp hfull
  refine ⟨(Matrix.rank_eq_card_iff_mulVec_injective (kmMatrix A C K)).mpr ?_,
      (Matrix.rank_eq_card_iff_mulVec_injective (K * C * G)).mpr ?_⟩
  · intro h₁ h₂ hh
    let h : p → ℝ := h₁ - h₂
    have h0 : kmMatrix A C K *ᵥ h = 0 := by
      rw [Matrix.mulVec_sub, hh, sub_self]
    have hK : K *ᵥ h = 0 := by
      ext i
      simpa [kmMatrix_def, fromRows_mulVec] using congrFun h0 (Sum.inl i)
    have hKCAM : (K * C * A * leftPseudoInv C) *ᵥ h = 0 := by
      ext i
      simpa [kmMatrix_def, fromRows_mulVec] using congrFun h0 (Sum.inr i)
    let R : Matrix p p ℝ := Matrix.vecMulVec h h
    have hKR : K * R = 0 := mul_vecMulVec_eq_zero_of_mulVec_eq_zero K hK
    have hKCAMR : (K * C * A * leftPseudoInv C) * R = 0 :=
      mul_vecMulVec_eq_zero_of_mulVec_eq_zero _ hKCAM
    have hS0 : autoCovZero A G C K 0 R = 0 := by
      rw [autoCovZero_def, Matrix.mul_zero, Matrix.zero_mul, zero_add, hKR, Matrix.zero_mul,
        zero_add, hKCAMR, Matrix.zero_mul]
    have hS1 : autoCovOne A C K R = 0 := by
      rw [autoCovOne_def, Matrix.neg_mul, hKCAMR, neg_zero, Matrix.zero_mul]
    have hvec : designMat A G C K *ᵥ Sum.elim (0 : Matrix g g ℝ).vec R.vec =
        designMat A G C K *ᵥ 0 := by
      rw [designMat_mulVec_vec, hS0, hS1, Matrix.mulVec_zero]
      ext (i | i) <;> simp
    have h0vec : Sum.elim (0 : Matrix g g ℝ).vec R.vec = 0 := hinj hvec
    ext i
    have hii : h i * h i = 0 := by
      simpa [R, Matrix.vecMulVec_apply] using congrFun h0vec (Sum.inr (i, i))
    have hi : h i = 0 := mul_self_eq_zero.mp hii
    exact sub_eq_zero.mp hi
  · intro e₁ e₂ he
    let e : g → ℝ := e₁ - e₂
    have he0 : (K * C * G) *ᵥ e = 0 := by
      rw [Matrix.mulVec_sub, he, sub_self]
    let Q : Matrix g g ℝ := Matrix.vecMulVec e e
    have hKCGQ : (K * C * G) * Q = 0 := mul_vecMulVec_eq_zero_of_mulVec_eq_zero (K * C * G) he0
    have hS0 : autoCovZero A G C K Q 0 = 0 := by
      rw [autoCovZero_def, hKCGQ, Matrix.zero_mul, Matrix.mul_zero, Matrix.zero_mul,
        Matrix.mul_zero, Matrix.zero_mul, add_zero, add_zero]
    have hS1 : autoCovOne A C K 0 = 0 := by
      rw [autoCovOne_def, Matrix.mul_zero, Matrix.zero_mul]
    have hvec : designMat A G C K *ᵥ Sum.elim Q.vec (0 : Matrix p p ℝ).vec =
        designMat A G C K *ᵥ 0 := by
      rw [designMat_mulVec_vec, hS0, hS1, Matrix.mulVec_zero]
      ext (i | i) <;> simp
    have h0vec : Sum.elim Q.vec (0 : Matrix p p ℝ).vec = 0 := hinj hvec
    ext i
    have hii : e i * e i = 0 := by
      simpa [Q, Matrix.vecMulVec_apply] using congrFun h0vec (Sum.inl (i, i))
    have hi : e i = 0 := mul_self_eq_zero.mp hii
    exact sub_eq_zero.mp hi

/-- Natural-number dimension inequalities implied by full column rank of `designMat A G C K`:
`|p| ≤ 2 * |r|`, `|g| ≤ |r|`, and `|p| ^ 2 + |g| ^ 2 ≤ 2 * |r| ^ 2`. -/
theorem card_le_of_designMat_fullColRank {n g p r : Type*} [Fintype n] [DecidableEq n]
    [Fintype g] [Fintype p] [DecidableEq p] [Fintype r] {A : Matrix n n ℝ}
    {G : Matrix n g ℝ} {C : Matrix p n ℝ} {K : Matrix r p ℝ}
    (hfull : (designMat A G C K).rank = Fintype.card ((g × g) ⊕ (p × p))) :
    Fintype.card p ≤ 2 * Fintype.card r ∧ Fintype.card g ≤ Fintype.card r ∧
      Fintype.card p ^ 2 + Fintype.card g ^ 2 ≤ 2 * Fintype.card r ^ 2 := by
  obtain ⟨hkm, hkcg⟩ := prop2_joint_necessary hfull
  have hp : Fintype.card p ≤ 2 * Fintype.card r := by
    have hle := Matrix.rank_le_card_height (kmMatrix A C K)
    rw [hkm, Fintype.card_sum, ← two_mul] at hle
    exact hle
  have hg : Fintype.card g ≤ Fintype.card r := by
    have hle := Matrix.rank_le_card_height (K * C * G)
    rwa [hkcg] at hle
  have hpq : Fintype.card p ^ 2 + Fintype.card g ^ 2 ≤ 2 * Fintype.card r ^ 2 := by
    have hle := Matrix.rank_le_card_height (designMat A G C K)
    rw [hfull] at hle
    simp only [Fintype.card_sum, Fintype.card_prod, ← sq] at hle
    omega
  exact ⟨hp, hg, hpq⟩

/-- Ceiling-form lower bound on the decoupled output dimension `|r|`:
`max ⌈|p| / 2⌉₊ (max |g| ⌈√((|p| ^ 2 + |g| ^ 2) / 2)⌉₊) ≤ |r|`. -/
theorem prop2_r_lowerbound_ceil {n g p r : Type*} [Fintype n] [DecidableEq n] [Fintype g]
    [Fintype p] [DecidableEq p] [Fintype r] {A : Matrix n n ℝ} {G : Matrix n g ℝ}
    {C : Matrix p n ℝ} {K : Matrix r p ℝ}
    (hfull : (designMat A G C K).rank = Fintype.card ((g × g) ⊕ (p × p))) :
    max (Nat.ceil ((Fintype.card p : ℝ) / 2))
      (max (Fintype.card g)
        (Nat.ceil (Real.sqrt (((Fintype.card p : ℝ) ^ 2 + (Fintype.card g : ℝ) ^ 2) / 2)))) ≤
      Fintype.card r := by
  obtain ⟨hp, hg, hpq⟩ := card_le_of_designMat_fullColRank hfull
  refine max_le ?_ (max_le hg ?_)
  · rw [Nat.ceil_le]
    have hpR : (Fintype.card p : ℝ) ≤ 2 * (Fintype.card r : ℝ) := by exact_mod_cast hp
    linarith
  · rw [Nat.ceil_le, Real.sqrt_le_iff]
    refine ⟨Nat.cast_nonneg _, ?_⟩
    have hpqR :
        (Fintype.card p : ℝ) ^ 2 + (Fintype.card g : ℝ) ^ 2 ≤ 2 * (Fintype.card r : ℝ) ^ 2 := by
      exact_mod_cast hpq
    linarith

/-- Necessary and sufficient rank condition for joint identifiability in the square-process-noise
square-output case `G = 1` and `p = n`: `designMat A 1 C K` has full
column rank if and only if both `K` and `C * A * leftPseudoInv C` have full column rank `|n|`.
Notice that `(C * A * leftPseudoInv C).rank = |n|` automatically forces `C.rank = |n|`. -/
theorem prop2_joint_iff_of_eq_dim {n r : Type*} [Fintype n] [DecidableEq n]
    (A C : Matrix n n ℝ) (K : Matrix r n ℝ) :
    (designMat A (1 : Matrix n n ℝ) C K).rank = Fintype.card ((n × n) ⊕ (n × n)) ↔
      K.rank = Fintype.card n ∧ (C * A * leftPseudoInv C).rank = Fintype.card n := by
  let L : Matrix ((r × r) ⊕ (r × r)) ((n × n) ⊕ (n × n)) ℝ :=
    Matrix.fromBlocks (kronBar K) 0 0 (kronBar K)
  let R : Matrix ((n × n) ⊕ (n × n)) ((n × n) ⊕ (n × n)) ℝ :=
    Matrix.fromBlocks (calA₁ C (1 : Matrix n n ℝ)) (calA₂ A C) 0
      (-((1 : Matrix n n ℝ) ⊗ₖ (C * A * leftPseudoInv C)))
  have hLR : designMat A (1 : Matrix n n ℝ) C K = L * R := designMat_def A 1 C K
  constructor
  · intro hfull
    have hLinj : Function.Injective L.mulVec := Matrix.injective_mulVec_left_factor_eq hfull hLR
    have hKbarInj : Function.Injective (kronBar K).mulVec := by
      intro x₁ x₂ hx
      have hL : L *ᵥ Sum.elim x₁ 0 = L *ᵥ Sum.elim x₂ 0 := by
        simp [L, fromBlocks_mulVec, hx]
      have helim := hLinj hL
      ext i
      exact congrFun helim (Sum.inl i)
    have hKbarRank : (kronBar K).rank = Fintype.card (n × n) :=
      (Matrix.rank_eq_card_iff_mulVec_injective (kronBar K)).mpr hKbarInj
    rw [kronBar_def, Matrix.rank_kronecker, Fintype.card_prod] at hKbarRank
    have hK : K.rank = Fintype.card n :=
      rank_eq_card_of_mul_rank_eq_sq (Matrix.rank_le_card_width K) hKbarRank
    have hRsurj : Function.Surjective R.mulVec :=
      Matrix.surjective_mulVec_right_factor_eq hfull hLR
    have hB2surj : Function.Surjective
        (-((1 : Matrix n n ℝ) ⊗ₖ (C * A * leftPseudoInv C))).mulVec := by
      intro z
      obtain ⟨v, hv⟩ := hRsurj (Sum.elim 0 z)
      refine ⟨v ∘ Sum.inr, ?_⟩
      have hv' : v = Sum.elim (v ∘ Sum.inl) (v ∘ Sum.inr) := by
        ext (i | i) <;> rfl
      rw [hv', fromBlocks_mulVec] at hv
      have hinr := funext fun i ↦ congrFun hv (Sum.inr i)
      simpa [R] using hinr
    have hB2rank : (-((1 : Matrix n n ℝ) ⊗ₖ (C * A * leftPseudoInv C))).rank =
        Fintype.card (n × n) :=
      Matrix.mulVec_surjective_iff_rank_eq_card.mp hB2surj
    rw [Matrix.rank_neg, Matrix.rank_kronecker, Matrix.rank_one, Fintype.card_prod] at hB2rank
    have hCAM : (C * A * leftPseudoInv C).rank = Fintype.card n := by
      by_cases hn : Fintype.card n = 0
      · have hle := Matrix.rank_le_card_width (C * A * leftPseudoInv C)
        omega
      · exact Nat.mul_left_cancel (Nat.pos_of_ne_zero hn) hB2rank
    exact ⟨hK, hCAM⟩
  · rintro ⟨hK, hCAM⟩
    have hC : C.rank = Fintype.card n := by
      have hle₁ : (C * A * leftPseudoInv C).rank ≤ C.rank := by
        rw [Matrix.mul_assoc]
        exact Matrix.rank_mul_le_left C _
      have hle₂ : C.rank ≤ Fintype.card n := Matrix.rank_le_card_width C
      omega
    have hKInj : Function.Injective K.mulVec :=
      (Matrix.rank_eq_card_iff_mulVec_injective K).mp hK
    have hKbarInj : Function.Injective (kronBar K).mulVec := by
      rw [kronBar_def]
      exact Matrix.mulVec_kronecker_injective hKInj hKInj
    have hLinj : Function.Injective L.mulVec := by
      intro u₁ u₂ hu
      have hu₁ : u₁ = Sum.elim (u₁ ∘ Sum.inl) (u₁ ∘ Sum.inr) := by ext (i | i) <;> rfl
      have hu₂ : u₂ = Sum.elim (u₂ ∘ Sum.inl) (u₂ ∘ Sum.inr) := by ext (i | i) <;> rfl
      rw [hu₁, hu₂] at hu ⊢
      simp only [L, fromBlocks_mulVec, Matrix.zero_mulVec, add_zero, zero_add] at hu
      have hinl : u₁ ∘ Sum.inl = u₂ ∘ Sum.inl :=
        hKbarInj (funext fun i ↦ by simpa using congrFun hu (Sum.inl i))
      have hinr : u₁ ∘ Sum.inr = u₂ ∘ Sum.inr :=
        hKbarInj (funext fun i ↦ by simpa using congrFun hu (Sum.inr i))
      rw [hinl, hinr]
    have hCInj : Function.Injective C.mulVec :=
      (Matrix.rank_eq_card_iff_mulVec_injective C).mp hC
    have hA1Inj : Function.Injective (calA₁ C (1 : Matrix n n ℝ)).mulVec := by
      rw [calA₁_def, Matrix.mul_one]
      exact Matrix.mulVec_kronecker_injective hCInj hCInj
    have hCAMInj : Function.Injective (C * A * leftPseudoInv C).mulVec :=
      (Matrix.rank_eq_card_iff_mulVec_injective (C * A * leftPseudoInv C)).mp hCAM
    have h1Inj : Function.Injective (1 : Matrix n n ℝ).mulVec := fun x y hxy ↦ by
      simpa using hxy
    have hB2Inj : Function.Injective
        (-((1 : Matrix n n ℝ) ⊗ₖ (C * A * leftPseudoInv C))).mulVec := by
      intro x y hxy
      apply Matrix.mulVec_kronecker_injective h1Inj hCAMInj
      simpa [Matrix.neg_mulVec] using hxy
    have hRinj : Function.Injective R.mulVec := by
      intro u₁ u₂ hu
      have hu₁ : u₁ = Sum.elim (u₁ ∘ Sum.inl) (u₁ ∘ Sum.inr) := by ext (i | i) <;> rfl
      have hu₂ : u₂ = Sum.elim (u₂ ∘ Sum.inl) (u₂ ∘ Sum.inr) := by ext (i | i) <;> rfl
      rw [hu₁, hu₂] at hu ⊢
      simp only [R, fromBlocks_mulVec, Matrix.zero_mulVec, zero_add] at hu
      have hinr : u₁ ∘ Sum.inr = u₂ ∘ Sum.inr :=
        hB2Inj (funext fun i ↦ by simpa using congrFun hu (Sum.inr i))
      have hinl : u₁ ∘ Sum.inl = u₂ ∘ Sum.inl := by
        apply hA1Inj
        have htop := funext fun i ↦ congrFun hu (Sum.inl i)
        simp only [Sum.elim_inl] at htop
        rw [hinr] at htop
        exact add_right_cancel htop
      rw [hinl, hinr]
    refine (Matrix.rank_eq_card_iff_mulVec_injective (designMat A 1 C K)).mpr ?_
    rw [hLR]
    intro u₁ u₂ hu
    rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec] at hu
    exact hRinj (hLinj hu)

/-- Under the decoupling condition `K * decouplingMat A B C D = 0`
when `G = 1` and `p = n`, full column rank of `designMat A 1 C K` forces case (d) of
`\label{four_cases}`. -/
theorem prop2_isCaseD_of_fullColRank {n q r : Type*} [Fintype n] [DecidableEq n]
    {A C : Matrix n n ℝ} {B : Matrix n q ℝ} {D : Matrix n q ℝ} {K : Matrix r n ℝ}
    (hKH : K * decouplingMat A B C D = 0)
    (hfull : (designMat A (1 : Matrix n n ℝ) C K).rank = Fintype.card ((n × n) ⊕ (n × n))) :
    IsCaseD A B C D := by
  obtain ⟨hK, _⟩ := (prop2_joint_iff_of_eq_dim A C K).mp hfull
  have hKinj : Function.Injective K.mulVec :=
    (Matrix.rank_eq_card_iff_mulVec_injective K).mp hK
  obtain ⟨hKCB, hKD⟩ := mul_decouplingMat_eq_zero_iff.mp hKH
  have hD0 : D = 0 := eq_zero_of_mul_eq_zero_of_mulVec_injective hKinj hKD
  have hKCB0 : K * (C * B) = 0 := by simpa [hD0] using hKCB
  have hCB0 : C * B = 0 := eq_zero_of_mul_eq_zero_of_mulVec_injective hKinj hKCB0
  exact isCaseD_iff.mpr ⟨hCB0, hD0⟩

/-- Under the decoupling condition `K * decouplingMat A B C D = 0`
when `G = 1` and `p = n`, full column rank of `designMat A 1 C K` forces the unknown input
matrices to vanish: `B = 0 ∧ D = 0`. -/
theorem prop2_eq_zero_of_fullColRank {n q r : Type*} [Fintype n] [DecidableEq n]
    {A C : Matrix n n ℝ} {B : Matrix n q ℝ} {D : Matrix n q ℝ} {K : Matrix r n ℝ}
    (hKH : K * decouplingMat A B C D = 0)
    (hfull : (designMat A (1 : Matrix n n ℝ) C K).rank = Fintype.card ((n × n) ⊕ (n × n))) :
    B = 0 ∧ D = 0 := by
  obtain ⟨_, hCAM⟩ := (prop2_joint_iff_of_eq_dim A C K).mp hfull
  have hC : C.rank = Fintype.card n := by
    have hle₁ : (C * A * leftPseudoInv C).rank ≤ C.rank := by
      rw [Matrix.mul_assoc]
      exact Matrix.rank_mul_le_left C _
    have hle₂ : C.rank ≤ Fintype.card n := Matrix.rank_le_card_width C
    omega
  exact eq_zero_of_isCaseD hC (prop2_isCaseD_of_fullColRank hKH hfull)

/-- Concrete `Fin 2` non-vacuity witness showing joint satisfiability of plant admissibility,
nontrivial decoupling matrix `K ≠ 0`, `K * decouplingMat A B C D = 0`, and full column rank of
`designMat A G C K`. -/
theorem exists_jointIdentifiable_witness_fin_two :
    ∃ (A B G C D K : Matrix (Fin 2) (Fin 2) ℝ),
      IsAdmissiblePlant A G C ∧ K ≠ 0 ∧ K * decouplingMat A B C D = 0 ∧
        (designMat A G C K).rank = Fintype.card ((Fin 2 × Fin 2) ⊕ (Fin 2 × Fin 2)) := by
  refine ⟨1, 0, 1, 1, 0, 1, ?_, one_ne_zero, ?_, ?_⟩
  · refine isAdmissiblePlant_iff.mpr ⟨?_, le_rfl, Matrix.rank_one⟩
    exact isDetectable_of_rank_eq_card 1 Matrix.rank_one
  · exact mul_decouplingMat_eq_zero_iff.mpr ⟨by simp, by simp⟩
  · refine (prop2_joint_iff_of_eq_dim 1 1 1).mpr ⟨Matrix.rank_one, ?_⟩
    have hM1 : leftPseudoInv (1 : Matrix (Fin 2) (Fin 2) ℝ) = 1 := by
      simpa using leftPseudoInv_mul_self (C := (1 : Matrix (Fin 2) (Fin 2) ℝ)) Matrix.rank_one
    rw [Matrix.mul_one, hM1, Matrix.mul_one]
    exact Matrix.rank_one

end Papers.arxiv_2209_07104
