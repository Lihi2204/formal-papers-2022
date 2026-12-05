module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Eric R. Anschuetz, Andreas Bauer, Bobak T.
   Kiani, Seth Lloyd, "Efficient classical algorithms for simulating symmetric quantum systems",
   arXiv:2211.16998, https://arxiv.org/abs/2211.16998, DOI:
   https://doi.org/10.22331/q-2023-11-28-1189. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2211_16998.PauliAlgebra
public import Papers.arxiv_2211_16998.SymmetryTransform
public import TauCeti.LinearAlgebra.Matrix.Kronecker.Power
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Dicke States, Singlet States, and Clebsch–Gordan Schur Basis Vectors (Appendix A)

This module formalizes the foundational state constructions for Appendix A (`app:schur_basis`,
`main.tex:288-356`) of `arXiv:2211.16998` unconditionally under standard Lean axioms:

* **Degrees-of-freedom identity (Eq. (328))**:
  `∑ k ∈ Finset.range (n / 2 + 1), (2 * k + 1 + n - 2 * (n / 2)) ^ 2 = Nat.choose (n + 3) 3` and
  `∑ l1 : Fin (n / 2 + 1), (n - 2 * l1.1 + 1) ^ 2 = Nat.choose (n + 3) 3`.
* **Singlet state `|Ψ⟩` (Eq. (502)), Dicke states `|Σ_m^q⟩` (L493), and canonical Schur states**
  `canonicalSchurState n l1 q = |Ψ⟩^{⊗ λ₁} ⊗ |Σ_{n - 2λ₁}^q⟩` (Eq. (507)).
* **Explicit unitary Clebsch–Gordan Schur basis vectors**: Inductive construction of `schurVec`
  indexed by two-row Young diagrams `l1 : Fin (n / 2 + 1)`, internal weights
  `q : Fin (n - 2 * l1 + 1)`, and ballot paths (standard Young tableaux) `p : BallotPath n l1`,
  proving orthonormality, completeness (`card = 2^n`), and `cgPlus_dickeState`.
-/

public section

namespace Papers.arxiv_2211_16998

open scoped Matrix BigOperators InnerProductSpace Kronecker Nat
open Matrix

section DOFIdentity

/-- **Equation (328) of `main.tex`**: Sum of squared internal dimensions over two-row Young
diagrams equals the tetrahedral number `Nat.choose (n + 3) 3`. -/
theorem dof_eq_choose (n : ℕ) :
    ∑ k ∈ Finset.range (n / 2 + 1), (2 * k + 1 + n - 2 * (n / 2)) ^ 2 =
      Nat.choose (n + 3) 3 := by
  have hstep : ∀ m : ℕ,
      (∑ k ∈ Finset.range ((m + 2) / 2 + 1),
          (2 * k + 1 + (m + 2) - 2 * ((m + 2) / 2)) ^ 2) =
        (∑ k ∈ Finset.range (m / 2 + 1), (2 * k + 1 + m - 2 * (m / 2)) ^ 2) + (m + 3) ^ 2 := by
    intro m
    have hdiv : (m + 2) / 2 = m / 2 + 1 := by omega
    rw [hdiv, Finset.sum_range_succ]
    congr 1
    · refine Finset.sum_congr rfl fun k _ => ?_
      congr 1; omega
    · congr 1; omega
  have hchoose : ∀ m : ℕ, Nat.choose (m + 5) 3 = Nat.choose (m + 3) 3 + (m + 3) ^ 2 := by
    intro m
    have hmul : ∀ t : ℕ, 6 * Nat.choose (t + 3) 3 = (t + 3) * (t + 2) * (t + 1) := by
      intro t
      induction t with
      | zero => decide
      | succ k ih =>
        have hc2 : 2 * Nat.choose (k + 3) 2 = (k + 3) * (k + 2) := by
          rw [Nat.choose_two_right, Nat.mul_div_cancel' (Nat.even_mul_pred_self (k + 3)).two_dvd]
          have hsub : k + 3 - 1 = k + 2 := by omega
          rw [hsub]
        rw [show k + 1 + 3 = (k + 3) + 1 by omega, Nat.choose_succ_succ (k + 3) 2, mul_add]
        linarith
    have h1 := hmul (m + 2)
    rw [show m + 2 + 3 = m + 5 by omega] at h1
    have h2 := hmul m
    have h3 : (m + 5) * (m + 2 + 2) * (m + 2 + 1) =
        (m + 3) * (m + 2) * (m + 1) + 6 * (m + 3) ^ 2 := by ring
    omega
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    match n with
    | 0 => decide
    | 1 => decide
    | m + 2 =>
      rw [hstep m, ih m (by omega), show m + 2 + 3 = m + 5 by omega, hchoose m]

/-- Equivalent form of Eq. (328) indexed by second-row length `l1 : Fin (n / 2 + 1)`. -/
theorem sum_irrep_dim_sq (n : ℕ) :
    ∑ l1 : Fin (n / 2 + 1), (n - 2 * l1.1 + 1) ^ 2 = Nat.choose (n + 3) 3 := by
  rw [← dof_eq_choose n, Fin.sum_univ_eq_sum_range (fun l1 => (n - 2 * l1 + 1) ^ 2)]
  refine Finset.sum_bij (fun l1 _ => n / 2 - l1) ?_ ?_ ?_ ?_
  · intro l1 hl1; rw [Finset.mem_range] at hl1 ⊢; omega
  · intro a ha b hb hab; rw [Finset.mem_range] at ha hb; omega
  · intro k hk
    rw [Finset.mem_range] at hk
    exact ⟨n / 2 - k, Finset.mem_range.mpr (by omega), by omega⟩
  · intro l1 hl1
    rw [Finset.mem_range] at hl1
    congr 1; omega

end DOFIdentity

section SingletAndDickeStates

/-- Hamming weight (number of `true` bits) of a bitstring `s : Fin m → Bool`. -/
def hammingWeight {m : ℕ} (s : Fin m → Bool) : ℕ :=
  (Finset.univ.filter fun j : Fin m => s j = true).card

/-- Evaluation lemma for `hammingWeight`. -/
theorem hammingWeight_eq {m : ℕ} (s : Fin m → Bool) :
    hammingWeight s = (Finset.univ.filter fun j : Fin m => s j = true).card := by
  rfl

/-- Sum-of-indicators expression for `hammingWeight`. -/
theorem hammingWeight_eq_sum {m : ℕ} (s : Fin m → Bool) :
    hammingWeight s = ∑ j : Fin m, if s j = true then 1 else 0 := by
  rw [hammingWeight, ← Finset.sum_filter, Finset.sum_const, smul_eq_mul, mul_one]

/-- Splitting `hammingWeight` on `Fin (m + 1)` into `Fin.init` and `Fin.last`. -/
theorem hammingWeight_succ_last {m : ℕ} (s : Fin (m + 1) → Bool) :
    hammingWeight s = hammingWeight (Fin.init s) + if s (Fin.last m) = true then 1 else 0 := by
  rw [hammingWeight_eq_sum, hammingWeight_eq_sum, Fin.sum_univ_castSucc]
  rfl

/-- Hamming weight is at most `m`. -/
theorem hammingWeight_le {m : ℕ} (s : Fin m → Bool) : hammingWeight s ≤ m := by
  calc
    hammingWeight s ≤ (Finset.univ : Finset (Fin m)).card := Finset.card_filter_le _ _
    _ = m := by simp

/-- Permuting indices preserves `hammingWeight`. -/
theorem hammingWeight_comp_perm {m : ℕ} (s : Fin m → Bool) (π : Equiv.Perm (Fin m)) :
    hammingWeight (s ∘ π) = hammingWeight s := by
  rw [hammingWeight, hammingWeight]
  refine Finset.card_bij (fun j _ => π j) ?_ (fun _ _ _ _ h => π.injective h) ?_
  · intro j hj; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢; exact hj
  · intro j hj
    refine ⟨π.symm j, ?_, π.apply_symm_apply j⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
    simpa using hj

/-- The number of length-`m` bitstrings of Hamming weight `q` equals `Nat.choose m q`. -/
theorem card_bitstrings_with_weight (m q : ℕ) :
    (Finset.univ.filter fun s : Fin m → Bool => hammingWeight s = q).card = Nat.choose m q := by
  have hbij :
      (Finset.univ.filter fun s : Fin m → Bool => hammingWeight s = q).card =
        (Finset.powersetCard q (Finset.univ : Finset (Fin m))).card := by
    refine Finset.card_bij (fun s _ => Finset.univ.filter fun j : Fin m => s j = true) ?_ ?_ ?_
    · intro s hs
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hs
      rw [hammingWeight] at hs
      rw [Finset.mem_powersetCard]
      exact ⟨Finset.subset_univ _, hs⟩
    · intro s₁ _ s₂ _ heq
      ext j
      have hm := Finset.ext_iff.mp heq j
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hm
      cases h1 : s₁ j <;> cases h2 : s₂ j <;> simp_all
    · intro A hA
      rw [Finset.mem_powersetCard] at hA
      refine ⟨fun j => decide (j ∈ A), ?_, ?_⟩
      · simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        rw [hammingWeight]
        have hf : (Finset.univ.filter fun j : Fin m => decide (j ∈ A) = true) = A := by
          ext j; simp
        rw [hf, hA.2]
      · ext j; simp
  rw [hbij, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]

/-- Two bitstrings of the same Hamming weight lie in the same `S_m`-orbit. -/
theorem exists_perm_comp_eq_of_hammingWeight_eq {m : ℕ} {s t : Fin m → Bool}
    (h : hammingWeight s = hammingWeight t) :
    ∃ π : Equiv.Perm (Fin m), s ∘ π = t := by
  have hc_true :
      Fintype.card {j : Fin m // s j = true} = Fintype.card {j : Fin m // t j = true} := by
    simpa [hammingWeight, Fintype.card_subtype] using h
  have hc_false :
      Fintype.card {j : Fin m // s j = false} = Fintype.card {j : Fin m // t j = false} := by
    have hcomp_card : ∀ u : Fin m → Bool,
        Fintype.card {j : Fin m // u j = true} + Fintype.card {j : Fin m // u j = false} = m := by
      intro u
      have hpart := Fintype.card_subtype_compl (fun j : Fin m => u j = true)
      have hle : Fintype.card {j : Fin m // u j = true} ≤ m := by
        simpa [Fintype.card_fin] using Fintype.card_subtype_le (fun j : Fin m => u j = true)
      have heq : {j : Fin m // ¬(u j = true)} ≃ {j : Fin m // u j = false} :=
        Equiv.subtypeEquivRight fun j => by cases u j <;> simp
      rw [Fintype.card_congr heq, Fintype.card_fin] at hpart
      omega
    have hs := hcomp_card s
    have ht := hcomp_card t
    omega
  have e : ∀ b : Bool, {j : Fin m // t j = b} ≃ {j : Fin m // s j = b} := fun b =>
    match b with
    | true => Classical.choice (Fintype.card_eq.mp hc_true.symm)
    | false => Classical.choice (Fintype.card_eq.mp hc_false.symm)
  let et : Fin m ≃ Σ b : Bool, {j : Fin m // t j = b} :=
    { toFun := fun j => ⟨t j, j, rfl⟩
      invFun := fun x => x.2.1
      left_inv := fun _ => rfl
      right_inv := fun ⟨b, j, hj⟩ => by subst hj; rfl }
  let es : Fin m ≃ Σ b : Bool, {j : Fin m // s j = b} :=
    { toFun := fun j => ⟨s j, j, rfl⟩
      invFun := fun x => x.2.1
      left_inv := fun _ => rfl
      right_inv := fun ⟨b, j, hj⟩ => by subst hj; rfl }
  refine ⟨(et.trans (Equiv.sigmaCongrRight e)).trans es.symm, ?_⟩
  ext j
  exact (e (t j) ⟨j, rfl⟩).2

/-- The 2-qubit singlet state `|Ψ⟩ = (|01⟩ - |10⟩) / √2` (Eq. (502)). -/
noncomputable def singletState : EuclideanSpace ℂ (Bool × Bool) :=
  WithLp.toLp 2 fun ab : Bool × Bool =>
    match ab with
    | (false, true) => ((Real.sqrt 2 : ℂ))⁻¹
    | (true, false) => -((Real.sqrt 2 : ℂ))⁻¹
    | _ => 0

/-- Entry evaluation of `singletState`. -/
theorem singletState_apply (ab : Bool × Bool) :
    singletState.ofLp ab =
      match ab with
      | (false, true) => ((Real.sqrt 2 : ℂ))⁻¹
      | (true, false) => -((Real.sqrt 2 : ℂ))⁻¹
      | _ => 0 := by
  rfl

/-- `|Ψ⟩` is a unit vector. -/
theorem norm_singletState : ‖singletState‖ = 1 := by
  have hsq : ‖singletState‖ ^ 2 = 1 := by
    rw [EuclideanSpace.norm_sq_eq, Fintype.sum_prod_type]
    simp only [Fintype.sum_bool, singletState, norm_zero, norm_neg, norm_inv,
      Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _), inv_pow,
      Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
    norm_num
  nlinarith [norm_nonneg singletState]

/-- Entrywise determinant formula for a `2 × 2` matrix indexed by `Bool`. -/
theorem det_bool_matrix (M : Matrix Bool Bool ℂ) :
    M.det = M false false * M true true - M false true * M true false := by
  let e : Bool ≃ Fin 2 :=
    { toFun := fun b => if b then 1 else 0
      invFun := fun i => decide (i.1 = 1)
      left_inv := fun b => by cases b <;> rfl
      right_inv := fun i => by fin_cases i <;> rfl }
  rw [← Matrix.det_reindex_self e M, Matrix.det_fin_two]
  simp [Matrix.reindex_apply, Matrix.submatrix_apply, e]

/-- For any `2 × 2` matrix `M`, `(M ⊗ M) |Ψ⟩ = (det M) |Ψ⟩`. -/
theorem kronecker_singletState (M : Matrix Bool Bool ℂ) :
    (M ⊗ₖ M).toEuclideanLin singletState = M.det • singletState := by
  ext ⟨a, b⟩
  change ((M ⊗ₖ M) *ᵥ singletState.ofLp) (a, b) = M.det * singletState.ofLp (a, b)
  rw [Matrix.mulVec, dotProduct, Fintype.sum_prod_type, det_bool_matrix]
  cases a <;> cases b <;>
    simp [singletState, Matrix.kroneckerMap_apply] <;> ring

/-- Normalized Dicke state `|Σ_m^q⟩` on `m` qubits with Hamming weight `q` (`main.tex:493`). -/
noncomputable def dickeState (m : ℕ) (q : Fin (m + 1)) : EuclideanSpace ℂ (Fin m → Bool) :=
  WithLp.toLp 2 fun s : Fin m → Bool =>
    if hammingWeight s = q.1 then ((Real.sqrt (Nat.choose m q.1) : ℂ))⁻¹ else 0

/-- Entry evaluation of `dickeState`. -/
theorem dickeState_apply (m : ℕ) (q : Fin (m + 1)) (s : Fin m → Bool) :
    (dickeState m q).ofLp s =
      if hammingWeight s = q.1 then ((Real.sqrt (Nat.choose m q.1) : ℂ))⁻¹ else 0 := by
  rfl

/-- The Dicke states `{|Σ_m^q⟩}_{q=0}^m` are orthonormal. -/
theorem dickeState_orthonormal (m : ℕ) : Orthonormal ℂ (dickeState m) := by
  rw [orthonormal_iff_ite]
  intro q₁ q₂
  rw [PiLp.inner_apply]
  by_cases hq : q₁ = q₂
  · subst hq
    simp only [↓reduceIte, dickeState, RCLike.inner_apply]
    have hpos : (0 : ℝ) < Nat.choose m q₁.1 :=
      Nat.cast_pos.mpr (Nat.choose_pos (Nat.lt_succ_iff.mp q₁.2))
    have hterm : ∀ s : Fin m → Bool,
        (if hammingWeight s = q₁.1 then ((Real.sqrt (Nat.choose m q₁.1) : ℂ))⁻¹ else 0) *
          (starRingEnd ℂ)
            (if hammingWeight s = q₁.1 then ((Real.sqrt (Nat.choose m q₁.1) : ℂ))⁻¹ else 0) =
          if hammingWeight s = q₁.1 then ((Nat.choose m q₁.1 : ℂ))⁻¹ else 0 := by
      intro s
      split_ifs with h
      · have hstar : (starRingEnd ℂ) ((Real.sqrt (Nat.choose m q₁.1) : ℂ))⁻¹ =
            ((Real.sqrt (Nat.choose m q₁.1) : ℂ))⁻¹ := by
          simp
        rw [hstar, ← mul_inv, ← Complex.ofReal_mul, Real.mul_self_sqrt (le_of_lt hpos)]
        push_cast; rfl
      · simp
    simp_rw [hterm, ← Finset.sum_filter, Finset.sum_const, card_bitstrings_with_weight,
      nsmul_eq_mul]
    exact mul_inv_cancel₀ (by exact_mod_cast ne_of_gt hpos)
  · simp only [hq, ↓reduceIte]
    refine Finset.sum_eq_zero fun s _ => ?_
    have hne : q₁.1 ≠ q₂.1 := fun h => hq (Fin.ext h)
    by_cases h1 : hammingWeight s = q₁.1
    · rw [dickeState_apply, dickeState_apply]
      simp [h1, hne]
    · rw [dickeState_apply, dickeState_apply]
      simp [h1]

/-- Action of `permRep m π` on a vector `v : EuclideanSpace ℂ (Fin m → Bool)`. -/
theorem permRep_toEuclideanLin_apply {m : ℕ} (π : Equiv.Perm (Fin m))
    (v : EuclideanSpace ℂ (Fin m → Bool)) (x : Fin m → Bool) :
    ((permRep m π : Matrix (Fin m → Bool) (Fin m → Bool) ℂ).toEuclideanLin v).ofLp x =
      v.ofLp (x ∘ π) := by
  rw [permRep_coe]
  change (permMatrix m π *ᵥ v.ofLp) x = v.ofLp (x ∘ π)
  rw [Matrix.mulVec, dotProduct, Finset.sum_eq_single (x ∘ π)]
  · rw [permMatrix_apply]
    have hx : x = (x ∘ π) ∘ π.symm := by ext j; simp
    rw [ite_eq_left_of_eq_true _ _ (eq_true hx), one_mul]
  · intro y _ hy
    have hne : x ≠ y ∘ π.symm := by
      intro h; apply hy; ext j; exact (by simpa using congrFun h (π j) : x (π j) = y j).symm
    rw [permMatrix_apply, ite_eq_right_of_eq_false _ _ (eq_false hne), zero_mul]
  · intro h; exact (h (Finset.mem_univ _)).elim

/-- Every Dicke state `|Σ_m^q⟩` is permutation-invariant. -/
theorem permRep_dickeState (m : ℕ) (π : Equiv.Perm (Fin m)) (q : Fin (m + 1)) :
    (permRep m π : Matrix _ _ ℂ).toEuclideanLin (dickeState m q) = dickeState m q := by
  ext s
  rw [permRep_toEuclideanLin_apply]
  simp only [dickeState, hammingWeight_comp_perm]

/-- Every permutation-invariant `m`-qubit vector lies in the span of the Dicke states
`{|Σ_m^q⟩}`. -/
theorem dickeState_span_symmetric {m : ℕ} {v : EuclideanSpace ℂ (Fin m → Bool)}
    (hv : ∀ π : Equiv.Perm (Fin m), (permRep m π : Matrix _ _ ℂ).toEuclideanLin v = v) :
    v = ∑ q : Fin (m + 1), ⟪dickeState m q, v⟫_ℂ • dickeState m q := by
  have hconst :
      ∀ s t : Fin m → Bool, hammingWeight s = hammingWeight t → v.ofLp s = v.ofLp t := by
    intro s t hst
    obtain ⟨π, hπ⟩ := exists_perm_comp_eq_of_hammingWeight_eq hst
    have h2 := congrArg (fun w : EuclideanSpace ℂ (Fin m → Bool) => w.ofLp s) (hv π)
    rw [permRep_toEuclideanLin_apply, hπ] at h2
    exact h2.symm
  let repBit : Fin (m + 1) → (Fin m → Bool) := fun q j => decide (j.1 < q.1)
  have hrep_wt : ∀ q : Fin (m + 1), hammingWeight (repBit q) = q.1 := by
    intro q
    rw [hammingWeight]
    have hcard := Finset.card_bij (s := Finset.univ.filter fun j : Fin m => repBit q j = true)
      (t := (Finset.univ : Finset (Fin q.1)))
      (fun j hj => ⟨j.1, by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, repBit, decide_eq_true_eq] at hj
        exact hj⟩)
      (fun _ _ => Finset.mem_univ _)
      (fun j₁ _ j₂ _ h => Fin.ext (congrArg (Fin.val (n := q.1)) h))
      (fun k _ => ⟨⟨k.1, by omega⟩, by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, repBit, decide_eq_true_eq]
        exact k.2, Fin.ext rfl⟩)
    simpa [Fintype.card_fin] using hcard
  have hv_sum : v = ∑ q : Fin (m + 1),
      (v.ofLp (repBit q) * (Real.sqrt (Nat.choose m q.1) : ℂ)) • dickeState m q := by
    ext s
    rw [WithLp.ofLp_sum, Finset.sum_apply]
    let qs : Fin (m + 1) := ⟨hammingWeight s, Nat.lt_succ_of_le (hammingWeight_le s)⟩
    rw [Finset.sum_eq_single qs]
    · simp only [WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul, dickeState, qs, ↓reduceIte]
      have hpos : (Real.sqrt (Nat.choose m (hammingWeight s)) : ℂ) ≠ 0 := by
        have hp : 0 < Real.sqrt (Nat.choose m (hammingWeight s)) :=
          Real.sqrt_pos.mpr (Nat.cast_pos.mpr (Nat.choose_pos (hammingWeight_le s)))
        exact_mod_cast ne_of_gt hp
      rw [mul_assoc, mul_inv_cancel₀ hpos, mul_one]
      exact (hconst (repBit qs) s (hrep_wt qs)).symm
    · intro q _ hq
      have hne : hammingWeight s ≠ q.1 := fun h => hq (Fin.ext h.symm)
      simp [dickeState, hne]
    · intro h; exact (h (Finset.mem_univ _)).elim
  conv_lhs => rw [hv_sum]
  refine Finset.sum_congr rfl fun q _ => ?_
  congr 1
  conv_rhs => rw [hv_sum]
  rw [inner_sum, Finset.sum_eq_single q]
  · rw [inner_smul_right, orthonormal_iff_ite.mp (dickeState_orthonormal m) q q]
    simp
  · intro q' _ hq'
    rw [inner_smul_right, orthonormal_iff_ite.mp (dickeState_orthonormal m) q q']
    simp [Ne.symm hq']
  · intro h; exact (h (Finset.mem_univ _)).elim

/-- `M^{⊗ m}` commutes with qubit permutations `permRep m π`. -/
theorem permRep_commute_kroneckerPower (m : ℕ) (π : Equiv.Perm (Fin m)) (M : Matrix Bool Bool ℂ) :
    (permRep m π : Matrix (Fin m → Bool) (Fin m → Bool) ℂ) * Matrix.kroneckerPower (Fin m) M =
      Matrix.kroneckerPower (Fin m) M * (permRep m π : Matrix (Fin m → Bool) (Fin m → Bool) ℂ) := by
  have hunit : (permRep m π : Matrix (Fin m → Bool) (Fin m → Bool) ℂ)ᴴ *
      (permRep m π : Matrix (Fin m → Bool) (Fin m → Bool) ℂ) = 1 := by
    simpa [Matrix.star_eq_conjTranspose] using
      Matrix.mem_unitaryGroup_iff'.mp (permRep m π).property
  have hconj : (permRep m π : Matrix (Fin m → Bool) (Fin m → Bool) ℂ) *
      Matrix.kroneckerPower (Fin m) M *
      (permRep m π : Matrix (Fin m → Bool) (Fin m → Bool) ℂ)ᴴ =
      Matrix.kroneckerPower (Fin m) M := by
    ext y z
    rw [permRep_conj_apply, Matrix.kroneckerPower_apply, Matrix.kroneckerPower_apply]
    exact Fintype.prod_equiv π _ _ fun j => rfl
  calc
    (permRep m π : Matrix (Fin m → Bool) (Fin m → Bool) ℂ) * Matrix.kroneckerPower (Fin m) M
        = (permRep m π : Matrix (Fin m → Bool) (Fin m → Bool) ℂ) * Matrix.kroneckerPower (Fin m) M *
            ((permRep m π : Matrix (Fin m → Bool) (Fin m → Bool) ℂ)ᴴ *
              (permRep m π : Matrix (Fin m → Bool) (Fin m → Bool) ℂ)) := by
          rw [hunit, Matrix.mul_one]
    _ = ((permRep m π : Matrix (Fin m → Bool) (Fin m → Bool) ℂ) * Matrix.kroneckerPower (Fin m) M *
          (permRep m π : Matrix (Fin m → Bool) (Fin m → Bool) ℂ)ᴴ) *
          (permRep m π : Matrix (Fin m → Bool) (Fin m → Bool) ℂ) := by
          simp only [Matrix.mul_assoc]
    _ = Matrix.kroneckerPower (Fin m) M *
          (permRep m π : Matrix (Fin m → Bool) (Fin m → Bool) ℂ) := by rw [hconj]

/-- Reduced matrix `Sym^m(M)` of `M^{⊗ m}` acting on the `(m + 1)`-dimensional Dicke subspace. -/
noncomputable def symAction (m : ℕ) (M : Matrix Bool Bool ℂ) :
    Matrix (Fin (m + 1)) (Fin (m + 1)) ℂ :=
  Matrix.of fun q q' =>
    ⟪dickeState m q, (Matrix.kroneckerPower (Fin m) M).toEuclideanLin (dickeState m q')⟫_ℂ

/-- Entry formula for `symAction`. -/
theorem symAction_apply (m : ℕ) (M : Matrix Bool Bool ℂ) (q q' : Fin (m + 1)) :
    symAction m M q q' =
      ⟪dickeState m q, (Matrix.kroneckerPower (Fin m) M).toEuclideanLin (dickeState m q')⟫_ℂ := by
  rfl

/-- `M^{⊗ m}` preserves the Dicke subspace with matrix `symAction m M`. -/
theorem kroneckerPower_dickeState (m : ℕ) (M : Matrix Bool Bool ℂ) (q' : Fin (m + 1)) :
    (Matrix.kroneckerPower (Fin m) M).toEuclideanLin (dickeState m q') =
      ∑ q : Fin (m + 1), symAction m M q q' • dickeState m q := by
  refine dickeState_span_symmetric fun π => ?_
  rw [← toEuclideanLin_mul_apply, permRep_commute_kroneckerPower, toEuclideanLin_mul_apply,
    permRep_dickeState]

/-- Canonical Schur basis state `|λ, q_λ, p_{λ0}⟩ = |Ψ⟩^{⊗ λ₁} ⊗ |Σ_{n - 2λ₁}^{q_λ}⟩`
(Eq. (507) of `main.tex`). -/
noncomputable def canonicalSchurState (n : ℕ) (l1 : Fin (n / 2 + 1))
    (q : Fin (n - 2 * l1.1 + 1)) : EuclideanSpace ℂ (Fin n → Bool) :=
  WithLp.toLp 2 fun x : Fin n → Bool =>
    (∏ k : Fin l1.1, singletState.ofLp (x ⟨2 * k.1, by omega⟩, x ⟨2 * k.1 + 1, by omega⟩)) *
      (dickeState (n - 2 * l1.1) q).ofLp (fun j => x ⟨2 * l1.1 + j.1, by omega⟩)

/-- Entry evaluation of `canonicalSchurState`. -/
theorem canonicalSchurState_apply (n : ℕ) (l1 : Fin (n / 2 + 1))
    (q : Fin (n - 2 * l1.1 + 1)) (x : Fin n → Bool) :
    (canonicalSchurState n l1 q).ofLp x =
      (∏ k : Fin l1.1, singletState.ofLp (x ⟨2 * k.1, by omega⟩, x ⟨2 * k.1 + 1, by omega⟩)) *
        (dickeState (n - 2 * l1.1) q).ofLp (fun j => x ⟨2 * l1.1 + j.1, by omega⟩) := by
  rfl

end SingletAndDickeStates

section ClebschGordanSchurBasis

/-- Standard Young tableaux (ballot paths) of length `n` with `l1` down-steps (second-row length
`l1`, height `n - 2 * l1 ≥ 0`). -/
inductive BallotPath : ℕ → ℕ → Type
  | nil : BallotPath 0 0
  | up {n l1 : ℕ} (h : 2 * l1 ≤ n) : BallotPath n l1 → BallotPath (n + 1) l1
  | down {n l1 : ℕ} (h : 2 * l1 + 1 ≤ n) : BallotPath n l1 → BallotPath (n + 1) (l1 + 1)
  deriving DecidableEq

/-- Every `BallotPath n l1` satisfies `2 * l1 ≤ n`. -/
theorem BallotPath.two_mul_le : ∀ {n l1 : ℕ}, BallotPath n l1 → 2 * l1 ≤ n
  | _, _, .nil => le_rfl
  | _, _, .up h _ => by omega
  | _, _, .down h _ => by omega

/-- Helper recursion building `k` consecutive `(up, down)` singlet pairs (`length = 2 * k`). -/
@[expose] def singletBallotPath : (k : ℕ) → BallotPath (2 * k) k
  | 0 => .nil
  | k + 1 =>
    .down (n := 2 * k + 1) (l1 := k) (by omega)
      (.up (n := 2 * k) (l1 := k) (by omega) (singletBallotPath k))

/-- Base case of `singletBallotPath`. -/
theorem singletBallotPath_zero : singletBallotPath 0 = .nil := rfl

/-- Recursive step of `singletBallotPath`. -/
theorem singletBallotPath_succ (k : ℕ) :
    singletBallotPath (k + 1) =
      .down (n := 2 * k + 1) (l1 := k) (by omega)
        (.up (n := 2 * k) (l1 := k) (by omega) (singletBallotPath k)) := rfl

/-- Transport a `BallotPath` along an equality in the first index. -/
@[expose] def BallotPath.castLength {m n l1 : ℕ} (h : m = n) (p : BallotPath m l1) :
    BallotPath n l1 :=
  h ▸ p

/-- Transporting a `BallotPath` along `rfl` is the identity. -/
theorem BallotPath.castLength_rfl {n l1 : ℕ} (p : BallotPath n l1) :
    BallotPath.castLength rfl p = p := rfl

/-- Append `r` consecutive `up` steps to a ballot path. -/
@[expose] def appendUpBallotPath : ∀ {n l1 : ℕ} (_h : 2 * l1 ≤ n),
    BallotPath n l1 → (r : ℕ) → BallotPath (n + r) l1
  | _, _, _, p, 0 => p
  | n, l1, h, p, r + 1 =>
    .up (n := n + r) (l1 := l1) (by omega) (appendUpBallotPath h p r)

/-- Base case of `appendUpBallotPath`. -/
theorem appendUpBallotPath_zero {n l1 : ℕ} (h : 2 * l1 ≤ n) (p : BallotPath n l1) :
    appendUpBallotPath h p 0 = p := rfl

/-- Recursive step of `appendUpBallotPath`. -/
theorem appendUpBallotPath_succ {n l1 : ℕ} (h : 2 * l1 ≤ n) (p : BallotPath n l1) (r : ℕ) :
    appendUpBallotPath h p (r + 1) =
      .up (n := n + r) (l1 := l1) (by omega) (appendUpBallotPath h p r) := rfl

/-- Column-standard canonical ballot path `p_{λ0}` (`main.tex:344-356`): `l1` pairs of
`(up, down)` followed by `n - 2 * l1` steps of `up`. -/
@[expose] def canonicalBallotPath (n : ℕ) (l1 : Fin (n / 2 + 1)) : BallotPath n l1.1 :=
  BallotPath.castLength (by omega)
    (appendUpBallotPath (by omega) (singletBallotPath l1.1) (n - 2 * l1.1))

instance instNonemptyBallotPath (n : ℕ) (l1 : Fin (n / 2 + 1)) :
    Nonempty (BallotPath n l1.1) :=
  ⟨canonicalBallotPath n l1⟩

/-- `BallotPath 0 l1` is equivalent to `PLift (l1 = 0)`. -/
@[expose] def ballotPathZeroEquiv (l1 : ℕ) : BallotPath 0 l1 ≃ PLift (l1 = 0) where
  toFun
    | .nil => ⟨rfl⟩
  invFun
    | ⟨h⟩ => h.symm ▸ BallotPath.nil
  left_inv p := by cases p; rfl
  right_inv x := by rcases x with ⟨rfl⟩; rfl

/-- `BallotPath (n + 1) l1` decomposed cleanly into `up` and `down` branches. -/
@[expose] def ballotPathSuccFinEquiv (n : ℕ) :
    (l1 : ℕ) → BallotPath (n + 1) l1 ≃
      (Fin (if 2 * l1 ≤ n then 1 else 0) × BallotPath n l1) ⊕
      (Fin (if 1 ≤ l1 ∧ 2 * (l1 - 1) + 1 ≤ n then 1 else 0) × BallotPath n (l1 - 1))
  | 0 =>
    { toFun := fun p => match p with
        | .up _ p' => Sum.inl (⟨0, by simp⟩, p')
      invFun := fun x => match x with
        | Sum.inl (_, p') => .up (by omega) p'
        | Sum.inr (i, _) => False.elim (by have := i.2; simp at this)
      left_inv := fun p => by cases p with | up _ _ => rfl
      right_inv := fun x => by
        rcases x with ⟨i, p'⟩ | ⟨i, _⟩
        · have hi : i = ⟨0, by simp⟩ := Fin.ext (by have := i.2; simp at this; omega)
          subst hi; rfl
        · exact False.elim (by have := i.2; simp at this) }
  | l1' + 1 =>
    { toFun := fun p => match p with
        | .up h p' => Sum.inl (⟨0, by simp [h]⟩, p')
        | .down h p' =>
          have hlt : 2 * l1' < n := by omega
          Sum.inr (⟨0, by simp [hlt]⟩, p')
      invFun := fun x => match x with
        | Sum.inl (i, p') =>
          have h : 2 * (l1' + 1) ≤ n := by by_contra hc; have := i.2; simp [hc] at this
          .up h p'
        | Sum.inr (i, p') =>
          have h : 2 * l1' + 1 ≤ n := by
            by_contra hc
            have hnot : ¬(2 * l1' < n) := by omega
            have := i.2; simp [hnot] at this
          .down h p'
      left_inv := fun p => by
        cases p with
        | up _ _ => rfl
        | down _ _ => rfl
      right_inv := fun x => by
        rcases x with ⟨i, p'⟩ | ⟨i, p'⟩
        · have h : 2 * (l1' + 1) ≤ n := by by_contra hc; have := i.2; simp [hc] at this
          have hi : i = ⟨0, by simp [h]⟩ := Fin.ext (by have := i.2; simp [h] at this; omega)
          subst hi; rfl
        · have hlt : 2 * l1' < n := by
            by_contra hnot; have := i.2; simp [hnot] at this
          have hi : i = ⟨0, by simp [hlt]⟩ := Fin.ext (by have := i.2; simp [hlt] at this; omega)
          subst hi; rfl }

/-- `Fintype` instance on `BallotPath n l1` by recursion on `n`. -/
noncomputable instance instFintypeBallotPath : (n l1 : ℕ) → Fintype (BallotPath n l1)
  | 0, l1 => Fintype.ofEquiv (PLift (l1 = 0)) (ballotPathZeroEquiv l1).symm
  | n + 1, l1 =>
    let _ : Fintype (BallotPath n l1) := instFintypeBallotPath n l1
    let _ : Fintype (BallotPath n (l1 - 1)) := instFintypeBallotPath n (l1 - 1)
    Fintype.ofEquiv _ (ballotPathSuccFinEquiv n l1).symm

/-- Full Schur-basis index type `(λ₁, q, p)` on `n` qubits. -/
abbrev SchurIdx (n : ℕ) : Type :=
  Σ l1 : Fin (n / 2 + 1), Fin (n - 2 * l1.1 + 1) × BallotPath n l1.1

instance instNonemptySchurIdx (n : ℕ) : Nonempty (SchurIdx n) :=
  ⟨⟨⟨0, by omega⟩, ⟨0, by omega⟩, canonicalBallotPath n ⟨0, by omega⟩⟩⟩

/-- Inductive cardinality of `SchurIdx n` equals `2 ^ n`. -/
theorem card_schurIdx (n : ℕ) : Fintype.card (SchurIdx n) = 2 ^ n := by
  induction n with
  | zero =>
    have heq : SchurIdx 0 ≃ Unit :=
      { toFun := fun _ => ()
        invFun := fun _ => ⟨⟨0, by omega⟩, ⟨0, by omega⟩, .nil⟩
        left_inv := fun ⟨⟨l1, hl1⟩, ⟨q, hq⟩, p⟩ => by
          have hl : l1 = 0 := by omega
          subst hl
          have hq0 : q = 0 := by omega
          subst hq0
          cases p; rfl
        right_inv := fun _ => rfl }
    rw [Fintype.card_congr heq, Fintype.card_unit, pow_zero]
  | succ m ih =>
    let e : SchurIdx (m + 1) ≃
        Σ x : Σ l1 : Fin (m / 2 + 1), BallotPath m l1.1,
          Fin (m - 2 * x.1.1 + 2) ⊕ Fin (m - 2 * x.1.1) :=
      { toFun := fun ⟨l1, q, p⟩ =>
          match l1, q, p with
          | ⟨l1v, hl1⟩, q, .up h p' =>
            have h2 : 2 * l1v ≤ m := by dsimp at h; exact h
            have hle : l1v < m / 2 + 1 := by omega
            have hq : q.1 < m - 2 * l1v + 2 := by have := q.2; dsimp at this; omega
            ⟨⟨⟨l1v, hle⟩, p'⟩, Sum.inl ⟨q.1, hq⟩⟩
          | ⟨l1v + 1, hl1⟩, q, .down h p' =>
            have hle : l1v < m / 2 + 1 := by omega
            have hq : q.1 < m - 2 * l1v := by have := q.2; dsimp at this; omega
            ⟨⟨⟨l1v, hle⟩, p'⟩, Sum.inr ⟨q.1, hq⟩⟩
        invFun := fun ⟨⟨l1, p'⟩, s⟩ =>
          match s with
          | Sum.inl q =>
            have hl1 : l1.1 < (m + 1) / 2 + 1 := by have := l1.2; omega
            have h2 : 2 * l1.1 ≤ m := p'.two_mul_le
            have hq : q.1 < m + 1 - 2 * l1.1 + 1 := by have := q.2; dsimp at this; omega
            ⟨⟨l1.1, hl1⟩, ⟨q.1, hq⟩, .up h2 p'⟩
          | Sum.inr q =>
            have h2 : 2 * l1.1 + 1 ≤ m := by have := q.2; dsimp at this; omega
            have hl1 : l1.1 + 1 < (m + 1) / 2 + 1 := by omega
            have hq : q.1 < m + 1 - 2 * (l1.1 + 1) + 1 := by have := q.2; dsimp at this; omega
            ⟨⟨l1.1 + 1, hl1⟩, ⟨q.1, hq⟩, .down h2 p'⟩
        left_inv := fun ⟨⟨l1v, hl1⟩, q, p⟩ => by
          cases p with
          | up h p' => rfl
          | down h p' => rfl
        right_inv := fun ⟨⟨l1, p'⟩, s⟩ => by
          cases s with
          | inl q => rfl
          | inr q => rfl }
    rw [Fintype.card_congr e, Fintype.card_sigma]
    have hsum :
        (∑ x : Σ l1 : Fin (m / 2 + 1), BallotPath m l1.1,
            Fintype.card (Fin (m - 2 * x.1.1 + 2) ⊕ Fin (m - 2 * x.1.1))) =
          2 * Fintype.card (SchurIdx m) := by
      have hschur : Fintype.card (SchurIdx m) =
          ∑ x : Σ l1 : Fin (m / 2 + 1), BallotPath m l1.1, (m - 2 * x.1.1 + 1) := by
        let e2 : SchurIdx m ≃
            Σ x : Σ l1 : Fin (m / 2 + 1), BallotPath m l1.1, Fin (m - 2 * x.1.1 + 1) :=
          { toFun := fun ⟨l1, q, p⟩ => ⟨⟨l1, p⟩, q⟩
            invFun := fun ⟨⟨l1, p⟩, q⟩ => ⟨l1, q, p⟩
            left_inv := fun _ => rfl
            right_inv := fun _ => rfl }
        rw [Fintype.card_congr e2, Fintype.card_sigma]
        simp
      rw [hschur, Finset.mul_sum]
      refine Finset.sum_congr rfl fun x _ => ?_
      simp only [Fintype.card_sum, Fintype.card_fin]
      omega
    rw [hsum, ih, pow_succ']

/-- Clebsch–Gordan `up` coefficient (`V_m ⊗ ℂ² → V_{m+1}`):
`cgPlusCoeff m q r false = √((m + 1 - q)/(m + 1)) δ_{r, q}`,
`cgPlusCoeff m q r true  = √(q / (m + 1)) δ_{r + 1, q}`. -/
noncomputable def cgPlusCoeff (m : ℕ) (q : Fin (m + 2)) (r : Fin (m + 1)) (b : Bool) : ℝ :=
  match b with
  | false => if r.1 = q.1 then Real.sqrt (((m + 1 - q.1 : ℕ) : ℝ) / (m + 1 : ℝ)) else 0
  | true => if r.1 + 1 = q.1 then Real.sqrt ((q.1 : ℝ) / (m + 1 : ℝ)) else 0

/-- Evaluation of `cgPlusCoeff` at `false`. -/
theorem cgPlusCoeff_false (m : ℕ) (q : Fin (m + 2)) (r : Fin (m + 1)) :
    cgPlusCoeff m q r false =
      if r.1 = q.1 then Real.sqrt (((m + 1 - q.1 : ℕ) : ℝ) / (m + 1 : ℝ)) else 0 := by
  rfl

/-- Evaluation of `cgPlusCoeff` at `true`. -/
theorem cgPlusCoeff_true (m : ℕ) (q : Fin (m + 2)) (r : Fin (m + 1)) :
    cgPlusCoeff m q r true =
      if r.1 + 1 = q.1 then Real.sqrt ((q.1 : ℝ) / (m + 1 : ℝ)) else 0 := by
  rfl

/-- Clebsch–Gordan `down` coefficient (`V_m ⊗ ℂ² → V_{m-1}`):
`cgMinusCoeff m q r false = -√((q + 1)/(m + 1)) δ_{r, q + 1}`,
`cgMinusCoeff m q r true  =  √((m - q)/(m + 1)) δ_{r, q}`. -/
noncomputable def cgMinusCoeff (m : ℕ) (q : Fin m) (r : Fin (m + 1)) (b : Bool) : ℝ :=
  match b with
  | false => if r.1 = q.1 + 1 then -Real.sqrt (((q.1 + 1 : ℕ) : ℝ) / (m + 1 : ℝ)) else 0
  | true => if r.1 = q.1 then Real.sqrt (((m - q.1 : ℕ) : ℝ) / (m + 1 : ℝ)) else 0

/-- Evaluation of `cgMinusCoeff` at `false`. -/
theorem cgMinusCoeff_false (m : ℕ) (q : Fin m) (r : Fin (m + 1)) :
    cgMinusCoeff m q r false =
      if r.1 = q.1 + 1 then -Real.sqrt (((q.1 + 1 : ℕ) : ℝ) / (m + 1 : ℝ)) else 0 := by
  rfl

/-- Evaluation of `cgMinusCoeff` at `true`. -/
theorem cgMinusCoeff_true (m : ℕ) (q : Fin m) (r : Fin (m + 1)) :
    cgMinusCoeff m q r true =
      if r.1 = q.1 then Real.sqrt (((m - q.1 : ℕ) : ℝ) / (m + 1 : ℝ)) else 0 := by
  rfl

private theorem cgPlus_inner_cgPlus (m : ℕ) (q₁ q₂ : Fin (m + 2)) :
    ∑ r : Fin (m + 1), ∑ b : Bool, cgPlusCoeff m q₁ r b * cgPlusCoeff m q₂ r b =
      if q₁ = q₂ then 1 else 0 := by
  simp_rw [Fintype.sum_bool, cgPlusCoeff]
  by_cases hq : q₁ = q₂
  · subst hq
    simp only [↓reduceIte]
    have hfalse : (∑ r : Fin (m + 1),
        (if r.1 = q₁.1 then Real.sqrt (((m + 1 - q₁.1 : ℕ) : ℝ) / (m + 1 : ℝ)) else 0) *
        (if r.1 = q₁.1 then Real.sqrt (((m + 1 - q₁.1 : ℕ) : ℝ) / (m + 1 : ℝ)) else 0)) =
        ((m + 1 - q₁.1 : ℕ) : ℝ) / (m + 1 : ℝ) := by
      by_cases hle : q₁.1 ≤ m
      · rw [Finset.sum_eq_single (⟨q₁.1, by omega⟩ : Fin (m + 1))]
        · simp only [↓reduceIte]
          exact Real.mul_self_sqrt (by positivity)
        · intro r _ hr
          have hne : r.1 ≠ q₁.1 := fun h => hr (Fin.ext h)
          simp [hne]
        · intro h; exact (h (Finset.mem_univ _)).elim
      · have heq : q₁.1 = m + 1 := by omega
        simp [heq]
    have htrue : (∑ r : Fin (m + 1),
        (if r.1 + 1 = q₁.1 then Real.sqrt ((q₁.1 : ℝ) / (m + 1 : ℝ)) else 0) *
        (if r.1 + 1 = q₁.1 then Real.sqrt ((q₁.1 : ℝ) / (m + 1 : ℝ)) else 0)) =
        (q₁.1 : ℝ) / (m + 1 : ℝ) := by
      by_cases hpos : 1 ≤ q₁.1
      · rw [Finset.sum_eq_single (⟨q₁.1 - 1, by omega⟩ : Fin (m + 1))]
        · have h1 : q₁.1 - 1 + 1 = q₁.1 := by omega
          simp only [h1, ↓reduceIte]
          exact Real.mul_self_sqrt (by positivity)
        · intro r _ hr
          have hne : r.1 + 1 ≠ q₁.1 := fun h => hr (Fin.ext (by dsimp; omega))
          simp [hne]
        · intro h; exact (h (Finset.mem_univ _)).elim
      · have heq : q₁.1 = 0 := by omega
        simp [heq]
    rw [Finset.sum_add_distrib, htrue, hfalse, ← add_div]
    have hadd : (q₁.1 : ℝ) + ((m + 1 - q₁.1 : ℕ) : ℝ) = (m + 1 : ℝ) := by
      have hn : q₁.1 + (m + 1 - q₁.1) = m + 1 := by omega
      exact_mod_cast hn
    rw [hadd, div_self (by positivity)]
  · simp only [hq, ↓reduceIte]
    refine Finset.sum_eq_zero fun r _ => ?_
    have hne : q₁.1 ≠ q₂.1 := fun h => hq (Fin.ext h)
    have h1 : ¬(r.1 = q₁.1 ∧ r.1 = q₂.1) := by omega
    have h2 : ¬(r.1 + 1 = q₁.1 ∧ r.1 + 1 = q₂.1) := by omega
    split_ifs <;> simp_all

private theorem cgMinus_inner_cgMinus (m : ℕ) (q₁ q₂ : Fin m) :
    ∑ r : Fin (m + 1), ∑ b : Bool, cgMinusCoeff m q₁ r b * cgMinusCoeff m q₂ r b =
      if q₁ = q₂ then 1 else 0 := by
  simp_rw [Fintype.sum_bool, cgMinusCoeff]
  by_cases hq : q₁ = q₂
  · subst hq
    simp only [↓reduceIte]
    have hfalse : (∑ r : Fin (m + 1),
        (if r.1 = q₁.1 + 1 then -Real.sqrt (((q₁.1 + 1 : ℕ) : ℝ) / (m + 1 : ℝ)) else 0) *
        (if r.1 = q₁.1 + 1 then -Real.sqrt (((q₁.1 + 1 : ℕ) : ℝ) / (m + 1 : ℝ)) else 0)) =
        ((q₁.1 + 1 : ℕ) : ℝ) / (m + 1 : ℝ) := by
      rw [Finset.sum_eq_single (⟨q₁.1 + 1, by omega⟩ : Fin (m + 1))]
      · simp only [↓reduceIte, neg_mul_neg]
        exact Real.mul_self_sqrt (by positivity)
      · intro r _ hr
        have hne : r.1 ≠ q₁.1 + 1 := fun h => hr (Fin.ext h)
        simp [hne]
      · intro h; exact (h (Finset.mem_univ _)).elim
    have htrue : (∑ r : Fin (m + 1),
        (if r.1 = q₁.1 then Real.sqrt (((m - q₁.1 : ℕ) : ℝ) / (m + 1 : ℝ)) else 0) *
        (if r.1 = q₁.1 then Real.sqrt (((m - q₁.1 : ℕ) : ℝ) / (m + 1 : ℝ)) else 0)) =
        ((m - q₁.1 : ℕ) : ℝ) / (m + 1 : ℝ) := by
      rw [Finset.sum_eq_single (⟨q₁.1, by omega⟩ : Fin (m + 1))]
      · simp only [↓reduceIte]
        exact Real.mul_self_sqrt (by positivity)
      · intro r _ hr
        have hne : r.1 ≠ q₁.1 := fun h => hr (Fin.ext h)
        simp [hne]
      · intro h; exact (h (Finset.mem_univ _)).elim
    rw [Finset.sum_add_distrib, htrue, hfalse, ← add_div]
    have hadd : ((m - q₁.1 : ℕ) : ℝ) + ((q₁.1 + 1 : ℕ) : ℝ) = (m + 1 : ℝ) := by
      have hn : (m - q₁.1) + (q₁.1 + 1) = m + 1 := by omega
      exact_mod_cast hn
    rw [hadd, div_self (by positivity)]
  · simp only [hq, ↓reduceIte]
    refine Finset.sum_eq_zero fun r _ => ?_
    have hne : q₁.1 ≠ q₂.1 := fun h => hq (Fin.ext h)
    split_ifs <;> (try omega) <;> ring

private theorem cgPlus_inner_cgMinus (m : ℕ) (q₁ : Fin (m + 2)) (q₂ : Fin m) :
    ∑ r : Fin (m + 1), ∑ b : Bool, cgPlusCoeff m q₁ r b * cgMinusCoeff m q₂ r b = 0 := by
  simp_rw [Fintype.sum_bool, cgPlusCoeff, cgMinusCoeff]
  rw [Finset.sum_add_distrib]
  by_cases hq : q₁.1 = q₂.1 + 1
  · have htrue : (∑ r : Fin (m + 1),
        (if r.1 + 1 = q₁.1 then Real.sqrt ((q₁.1 : ℝ) / (m + 1 : ℝ)) else 0) *
        (if r.1 = q₂.1 then Real.sqrt (((m - q₂.1 : ℕ) : ℝ) / (m + 1 : ℝ)) else 0)) =
        Real.sqrt (((q₂.1 + 1 : ℕ) : ℝ) / (m + 1 : ℝ)) *
          Real.sqrt (((m - q₂.1 : ℕ) : ℝ) / (m + 1 : ℝ)) := by
      rw [Finset.sum_eq_single (⟨q₂.1, by omega⟩ : Fin (m + 1))]
      · simp [hq]
      · intro r _ hr; have hne : r.1 ≠ q₂.1 := fun h => hr (Fin.ext h); simp [hne]
      · intro h; exact (h (Finset.mem_univ _)).elim
    have hfalse : (∑ r : Fin (m + 1),
        (if r.1 = q₁.1 then Real.sqrt (((m + 1 - q₁.1 : ℕ) : ℝ) / (m + 1 : ℝ)) else 0) *
        (if r.1 = q₂.1 + 1 then -Real.sqrt (((q₂.1 + 1 : ℕ) : ℝ) / (m + 1 : ℝ)) else 0)) =
        -(Real.sqrt (((m - q₂.1 : ℕ) : ℝ) / (m + 1 : ℝ)) *
          Real.sqrt (((q₂.1 + 1 : ℕ) : ℝ) / (m + 1 : ℝ))) := by
      rw [Finset.sum_eq_single (⟨q₂.1 + 1, by omega⟩ : Fin (m + 1))]
      · simp [hq]
      · intro r _ hr; have hne : r.1 ≠ q₂.1 + 1 := fun h => hr (Fin.ext h); simp [hne]
      · intro h; exact (h (Finset.mem_univ _)).elim
    rw [htrue, hfalse]; ring
  · have h1 : (∑ r : Fin (m + 1),
        (if r.1 + 1 = q₁.1 then Real.sqrt ((q₁.1 : ℝ) / (m + 1 : ℝ)) else 0) *
        (if r.1 = q₂.1 then Real.sqrt (((m - q₂.1 : ℕ) : ℝ) / (m + 1 : ℝ)) else 0)) = 0 :=
      Finset.sum_eq_zero fun r _ => by split_ifs <;> (try omega) <;> ring
    have h2 : (∑ r : Fin (m + 1),
        (if r.1 = q₁.1 then Real.sqrt (((m + 1 - q₁.1 : ℕ) : ℝ) / (m + 1 : ℝ)) else 0) *
        (if r.1 = q₂.1 + 1 then -Real.sqrt (((q₂.1 + 1 : ℕ) : ℝ) / (m + 1 : ℝ)) else 0)) = 0 :=
      Finset.sum_eq_zero fun r _ => by split_ifs <;> (try omega) <;> ring
    rw [h1, h2, add_zero]

/-- Tensor product `v ⊗ |b⟩` appending a single qubit computational basis state `|b⟩` at position
`Fin.last n`. -/
def appendBit {n : ℕ} (v : EuclideanSpace ℂ (Fin n → Bool)) (b : Bool) :
    EuclideanSpace ℂ (Fin (n + 1) → Bool) :=
  WithLp.toLp 2 fun x : Fin (n + 1) → Bool =>
    if x (Fin.last n) = b then v.ofLp (Fin.init x) else 0

/-- Entry evaluation of `appendBit`. -/
theorem appendBit_apply {n : ℕ} (v : EuclideanSpace ℂ (Fin n → Bool)) (b : Bool)
    (x : Fin (n + 1) → Bool) :
    (appendBit v b).ofLp x = if x (Fin.last n) = b then v.ofLp (Fin.init x) else 0 := by
  rfl

/-- Inner product of appended states `⟨v ⊗ |b₁⟩, w ⊗ |b₂⟩⟩ = δ_{b₁,b₂} ⟨v, w⟩`. -/
theorem inner_appendBit {n : ℕ} (v w : EuclideanSpace ℂ (Fin n → Bool)) (b₁ b₂ : Bool) :
    ⟪appendBit v b₁, appendBit w b₂⟫_ℂ = (if b₁ = b₂ then 1 else 0) * ⟪v, w⟫_ℂ := by
  let e : (Fin (n + 1) → Bool) ≃ (Fin n → Bool) × Bool :=
    { toFun := fun x => (Fin.init x, x (Fin.last n))
      invFun := fun p => Fin.snoc p.1 p.2
      left_inv := fun x => by
        ext j
        refine Fin.lastCases ?_ ?_ j
        · simp [Fin.snoc_last]
        · intro i; simp [Fin.snoc_castSucc, Fin.init]
      right_inv := fun ⟨s, b⟩ => Prod.ext (by ext i; simp [Fin.init, Fin.snoc_castSucc])
        (by simp [Fin.snoc_last]) }
  rw [PiLp.inner_apply, PiLp.inner_apply]
  simp_rw [appendBit_apply]
  rw [Fintype.sum_equiv e
    (fun x : Fin (n + 1) → Bool =>
      ⟪(if x (Fin.last n) = b₁ then v.ofLp (Fin.init x) else 0 : ℂ),
        (if x (Fin.last n) = b₂ then w.ofLp (Fin.init x) else 0)⟫_ℂ)
    (fun p : (Fin n → Bool) × Bool =>
      ⟪(if p.2 = b₁ then v.ofLp p.1 else 0 : ℂ), (if p.2 = b₂ then w.ofLp p.1 else 0)⟫_ℂ)
    (fun _ => rfl)]
  rw [Fintype.sum_prod_type]
  by_cases hb : b₁ = b₂
  · subst hb
    simp only [↓reduceIte, one_mul]
    refine Finset.sum_congr rfl fun s _ => ?_
    rw [Finset.sum_eq_single b₁]
    · simp
    · intro b _ hb'; simp [hb']
    · intro h; exact (h (Finset.mem_univ _)).elim
  · simp only [hb, ↓reduceIte, zero_mul]
    refine Finset.sum_eq_zero fun s _ => Finset.sum_eq_zero fun b _ => ?_
    by_cases h1 : b = b₁
    · subst h1; simp [hb]
    · simp [h1]

/-- `M^{⊗ (n + 1)}` applied to `v ⊗ |b⟩` equals `∑ b', M b' b • ((M^{⊗ n} v) ⊗ |b'⟩)`. -/
theorem kroneckerPower_appendBit {n : ℕ} (M : Matrix Bool Bool ℂ)
    (v : EuclideanSpace ℂ (Fin n → Bool)) (b : Bool) :
    (Matrix.kroneckerPower (Fin (n + 1)) M).toEuclideanLin (appendBit v b) =
      ∑ b' : Bool, M b' b • appendBit ((Matrix.kroneckerPower (Fin n) M).toEuclideanLin v) b' := by
  ext x
  let e : (Fin (n + 1) → Bool) ≃ (Fin n → Bool) × Bool :=
    { toFun := fun y => (Fin.init y, y (Fin.last n))
      invFun := fun p => Fin.snoc p.1 p.2
      left_inv := fun y => by
        ext j; refine Fin.lastCases ?_ ?_ j
        · simp [Fin.snoc_last]
        · intro i; simp [Fin.snoc_castSucc, Fin.init]
      right_inv := fun ⟨s, c⟩ => Prod.ext (by ext i; simp [Fin.init, Fin.snoc_castSucc])
        (by simp [Fin.snoc_last]) }
  change (Matrix.kroneckerPower (Fin (n + 1)) M *ᵥ (appendBit v b).ofLp) x = _
  rw [Matrix.mulVec, dotProduct, WithLp.ofLp_sum, Finset.sum_apply]
  rw [Finset.sum_eq_single (x (Fin.last n))]
  · simp only [WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul, appendBit, ↓reduceIte]
    simp_rw [Matrix.kroneckerPower_apply]
    change _ = M (x (Fin.last n)) b * (Matrix.kroneckerPower (Fin n) M *ᵥ v.ofLp) (Fin.init x)
    rw [Fintype.sum_equiv e
      (fun y : Fin (n + 1) → Bool =>
        (∏ j : Fin (n + 1), M (x j) (y j)) *
          (if y (Fin.last n) = b then v.ofLp (Fin.init y) else 0))
      (fun p : (Fin n → Bool) × Bool =>
        ((∏ i : Fin n, M (Fin.init x i) (p.1 i)) * M (x (Fin.last n)) p.2) *
          (if p.2 = b then v.ofLp p.1 else 0))
      (fun y => by rw [Fin.prod_univ_castSucc]; rfl)]
    rw [Fintype.sum_prod_type]
    have hinner : ∀ s : Fin n → Bool,
        (∑ c : Bool, ((∏ i : Fin n, M (Fin.init x i) (s i)) * M (x (Fin.last n)) c) *
            (if c = b then v.ofLp s else 0)) =
          M (x (Fin.last n)) b * ((∏ i : Fin n, M (Fin.init x i) (s i)) * v.ofLp s) := by
      intro s
      rw [Finset.sum_eq_single b]
      · simp; ring
      · intro c _ hc; simp [hc]
      · intro h; exact (h (Finset.mem_univ _)).elim
    simp_rw [hinner, ← Finset.mul_sum]
    congr 1
    rw [Matrix.mulVec, dotProduct]
    refine Finset.sum_congr rfl fun s _ => by rw [Matrix.kroneckerPower_apply]
  · intro b' _ hb'
    simp [appendBit, Ne.symm hb']
  · intro h; exact (h (Finset.mem_univ _)).elim

/-- Explicit Clebsch–Gordan Schur basis vector `|λ, q, p⟩` defined inductively on the ballot path
`p : BallotPath n l1`. -/
noncomputable def schurVec : ∀ {n l1 : ℕ}, BallotPath n l1 → Fin (n - 2 * l1 + 1) →
    EuclideanSpace ℂ (Fin n → Bool)
  | 0, 0, .nil, _ => WithLp.toLp 2 (fun _ => 1)
  | n + 1, l1, .up h p', q =>
    ∑ r : Fin (n - 2 * l1 + 1), ∑ b : Bool,
      (cgPlusCoeff (n - 2 * l1) ⟨q.1, by omega⟩ r b : ℂ) • appendBit (schurVec p' r) b
  | n + 1, l1' + 1, .down h p', q =>
    ∑ r : Fin (n - 2 * l1' + 1), ∑ b : Bool,
      (cgMinusCoeff (n - 2 * l1') ⟨q.1, by omega⟩ r b : ℂ) • appendBit (schurVec p' r) b

/-- Equation lemma for `schurVec` on `.nil`. -/
theorem schurVec_nil (q : Fin (0 - 2 * 0 + 1)) :
    schurVec .nil q = WithLp.toLp 2 (fun _ => 1) := by
  rfl

/-- Equation lemma for `schurVec` on `.up`. -/
theorem schurVec_up {n l1 : ℕ} (h : 2 * l1 ≤ n) (p' : BallotPath n l1)
    (q : Fin (n + 1 - 2 * l1 + 1)) :
    schurVec (.up h p') q =
      ∑ r : Fin (n - 2 * l1 + 1), ∑ b : Bool,
        (cgPlusCoeff (n - 2 * l1) ⟨q.1, by omega⟩ r b : ℂ) • appendBit (schurVec p' r) b := by
  rfl

/-- Equation lemma for `schurVec` on `.down`. -/
theorem schurVec_down {n l1' : ℕ} (h : 2 * l1' + 1 ≤ n) (p' : BallotPath n l1')
    (q : Fin (n + 1 - 2 * (l1' + 1) + 1)) :
    schurVec (.down h p') q =
      ∑ r : Fin (n - 2 * l1' + 1), ∑ b : Bool,
        (cgMinusCoeff (n - 2 * l1') ⟨q.1, by omega⟩ r b : ℂ) • appendBit (schurVec p' r) b := by
  rfl

/-- Orthonormality of the Clebsch–Gordan Schur basis `{schurVec p q}` across all `(l1, q, p)`. -/
theorem schurVec_orthonormal (n : ℕ) :
    Orthonormal ℂ (fun x : SchurIdx n => schurVec x.2.2 x.2.1) := by
  rw [orthonormal_iff_ite]
  induction n with
  | zero =>
    rintro ⟨⟨l1, hl1⟩, ⟨q1, hq1⟩, p1⟩ ⟨⟨l2, hl2⟩, ⟨q2, hq2⟩, p2⟩
    have h1 : l1 = 0 := by omega
    have h2 : l2 = 0 := by omega
    subst h1; subst h2
    have h3 : q1 = 0 := by omega
    have h4 : q2 = 0 := by omega
    subst h3; subst h4
    cases p1; cases p2
    simp only [↓reduceIte, PiLp.inner_apply, schurVec, Fintype.sum_unique, RCLike.inner_apply,
      map_one, mul_one]
  | succ m ih =>
    rintro ⟨⟨l1, hl1⟩, q1, p1⟩ ⟨⟨l2, hl2⟩, q2, p2⟩
    have hstep : ∀ {k₁ k₂ : ℕ} (hk₁ : 2 * k₁ ≤ m) (hk₂ : 2 * k₂ ≤ m)
        (pa : BallotPath m k₁) (pb : BallotPath m k₂)
        (ca : Fin (m - 2 * k₁ + 1) → Bool → ℝ) (cb : Fin (m - 2 * k₂ + 1) → Bool → ℝ),
        ⟪∑ r₁ : Fin (m - 2 * k₁ + 1), ∑ b₁ : Bool,
            (ca r₁ b₁ : ℂ) • appendBit (schurVec pa r₁) b₁,
         ∑ r₂ : Fin (m - 2 * k₂ + 1), ∑ b₂ : Bool,
            (cb r₂ b₂ : ℂ) • appendBit (schurVec pb r₂) b₂⟫_ℂ =
        if hk : k₁ = k₂ then
          if pa = hk ▸ pb then
            ((∑ r : Fin (m - 2 * k₁ + 1), ∑ b : Bool, ca r b * cb (hk ▸ r) b : ℝ) : ℂ)
          else 0
        else 0 := by
      intro k₁ k₂ hk₁ hk₂ pa pb ca cb
      rw [sum_inner]
      simp_rw [sum_inner, inner_sum, inner_smul_left, inner_smul_right, inner_appendBit]
      have hconj : ∀ x : ℝ, (starRingEnd ℂ) (x : ℂ) = (x : ℂ) := fun x => Complex.conj_ofReal x
      simp_rw [hconj]
      by_cases hk : k₁ = k₂
      · subst hk
        simp only [↓reduceDIte]
        by_cases hp : pa = pb
        · subst hp
          simp only [↓reduceIte, Complex.ofReal_sum]
          refine Finset.sum_congr rfl fun r₁ _ => ?_
          refine Finset.sum_congr rfl fun b₁ _ => ?_
          rw [Finset.sum_eq_single r₁]
          · rw [Finset.sum_eq_single b₁]
            · have hih := ih ⟨⟨k₁, by omega⟩, r₁, pa⟩ ⟨⟨k₁, by omega⟩, r₁, pa⟩
              simp only [↓reduceIte] at hih
              simp only [hih, ↓reduceIte, mul_one, ← Complex.ofReal_mul]
            · intro b₂ _ hb₂; simp [Ne.symm hb₂]
            · intro h; exact (h (Finset.mem_univ _)).elim
          · intro r₂ _ hr₂
            refine Finset.sum_eq_zero fun b₂ _ => ?_
            have hih := ih ⟨⟨k₁, by omega⟩, r₁, pa⟩ ⟨⟨k₁, by omega⟩, r₂, pa⟩
            have hne : (⟨⟨k₁, by omega⟩, r₁, pa⟩ : SchurIdx m) ≠ ⟨⟨k₁, by omega⟩, r₂, pa⟩ := by
              intro h; exact hr₂ (by cases h; rfl)
            simp only [hne, ↓reduceIte] at hih
            simp [hih]
          · intro h; exact (h (Finset.mem_univ _)).elim
        · simp only [hp, ↓reduceIte]
          refine Finset.sum_eq_zero fun r₁ _ => Finset.sum_eq_zero fun b₁ _ =>
            Finset.sum_eq_zero fun r₂ _ => Finset.sum_eq_zero fun b₂ _ => ?_
          have hne : (⟨⟨k₁, by omega⟩, r₁, pa⟩ : SchurIdx m) ≠ ⟨⟨k₁, by omega⟩, r₂, pb⟩ := by
            intro h; exact hp (by cases h; rfl)
          have hih := ih ⟨⟨k₁, by omega⟩, r₁, pa⟩ ⟨⟨k₁, by omega⟩, r₂, pb⟩
          simp only [hne, ↓reduceIte] at hih
          simp [hih]
      · simp only [hk, ↓reduceDIte]
        refine Finset.sum_eq_zero fun r₁ _ => Finset.sum_eq_zero fun b₁ _ =>
          Finset.sum_eq_zero fun r₂ _ => Finset.sum_eq_zero fun b₂ _ => ?_
        have hne : (⟨⟨k₁, by omega⟩, r₁, pa⟩ : SchurIdx m) ≠ ⟨⟨k₂, by omega⟩, r₂, pb⟩ := by
          intro h
          have : (⟨k₁, by omega⟩ : Fin (m / 2 + 1)) = ⟨k₂, by omega⟩ := congrArg Sigma.fst h
          exact hk (congrArg Fin.val this)
        have hih := ih ⟨⟨k₁, by omega⟩, r₁, pa⟩ ⟨⟨k₂, by omega⟩, r₂, pb⟩
        simp only [hne, ↓reduceIte] at hih
        simp [hih]
    cases p1 with
    | up h1 p1' =>
      cases p2 with
      | up h2 p2' =>
        simp only [schurVec]
        rw [hstep h1 h2 p1' p2']
        by_cases hl : l1 = l2
        · subst hl
          simp only [↓reduceDIte]
          by_cases hp : p1' = p2'
          · subst hp
            simp only [↓reduceIte, cgPlus_inner_cgPlus]
            by_cases hq : q1 = q2
            · subst hq; simp
            · have hq1' : q1.1 < m - 2 * l1 + 2 := by have := q1.2; dsimp at this; omega
              have hq2' : q2.1 < m - 2 * l1 + 2 := by have := q2.2; dsimp at this; omega
              have hq' : (⟨q1.1, hq1'⟩ : Fin (m - 2 * l1 + 2)) ≠ ⟨q2.1, hq2'⟩ := by
                intro h; exact hq (Fin.ext (congrArg (Fin.val (n := m - 2 * l1 + 2)) h))
              have hne : (⟨⟨l1, hl1⟩, q1, .up h1 p1'⟩ : SchurIdx (m + 1)) ≠
                  ⟨⟨l1, hl2⟩, q2, .up h2 p1'⟩ := by
                intro h; exact hq (by cases h; rfl)
              simp [hq', hne]
          · have hne : (⟨⟨l1, hl1⟩, q1, .up h1 p1'⟩ : SchurIdx (m + 1)) ≠
                ⟨⟨l1, hl2⟩, q2, .up h2 p2'⟩ := by
              intro h; exact hp (by cases h; rfl)
            simp [hp, hne]
        · have hne : (⟨⟨l1, hl1⟩, q1, .up h1 p1'⟩ : SchurIdx (m + 1)) ≠
              ⟨⟨l2, hl2⟩, q2, .up h2 p2'⟩ := by
            intro h; exact hl (congrArg (fun z : SchurIdx (m + 1) => z.1.1) h)
          simp [hl, hne]
      | @down _ l2' h2 p2' =>
        simp only [schurVec]
        rw [hstep h1 (by omega) p1' p2']
        have hne : (⟨⟨l1, hl1⟩, q1, .up h1 p1'⟩ : SchurIdx (m + 1)) ≠
            ⟨⟨l2' + 1, hl2⟩, q2, .down h2 p2'⟩ := by
          intro h
          have hl : l1 = l2' + 1 := congrArg (fun z : SchurIdx (m + 1) => z.1.1) h
          subst hl; cases h
        simp only [hne, ↓reduceIte]
        by_cases hl : l1 = l2'
        · subst hl
          simp only [↓reduceDIte]
          by_cases hp : p1' = p2'
          · subst hp
            simp only [↓reduceIte]
            rw [cgPlus_inner_cgMinus]; simp
          · simp [hp]
        · simp [hl]
    | @down _ l1' h1 p1' =>
      cases p2 with
      | up h2 p2' =>
        simp only [schurVec]
        rw [hstep (by omega) h2 p1' p2']
        have hne : (⟨⟨l1' + 1, hl1⟩, q1, .down h1 p1'⟩ : SchurIdx (m + 1)) ≠
            ⟨⟨l2, hl2⟩, q2, .up h2 p2'⟩ := by
          intro h
          have hl : l1' + 1 = l2 := congrArg (fun z : SchurIdx (m + 1) => z.1.1) h
          subst hl; cases h
        simp only [hne, ↓reduceIte]
        by_cases hl : l1' = l2
        · subst hl
          simp only [↓reduceDIte]
          by_cases hp : p1' = p2'
          · subst hp
            simp only [↓reduceIte]
            have hq1' : q1.1 < m - 2 * l1' := by have := q1.2; dsimp at this; omega
            have hq2' : q2.1 < m - 2 * l1' + 2 := by have := q2.2; dsimp at this; omega
            have hcomm : (∑ r : Fin (m - 2 * l1' + 1), ∑ b : Bool,
                cgMinusCoeff (m - 2 * l1') ⟨q1.1, hq1'⟩ r b *
                  cgPlusCoeff (m - 2 * l1') ⟨q2.1, hq2'⟩ r b) = 0 := by
              simp_rw [mul_comm (cgMinusCoeff _ _ _ _)]
              exact cgPlus_inner_cgMinus _ _ _
            rw [hcomm]; simp
          · simp [hp]
        · simp [hl]
      | @down _ l2' h2 p2' =>
        simp only [schurVec]
        rw [hstep (by omega) (by omega) p1' p2']
        by_cases hl : l1' = l2'
        · subst hl
          simp only [↓reduceDIte]
          by_cases hp : p1' = p2'
          · subst hp
            simp only [↓reduceIte, cgMinus_inner_cgMinus]
            by_cases hq : q1 = q2
            · subst hq; simp
            · have hq1' : q1.1 < m - 2 * l1' := by have := q1.2; dsimp at this; omega
              have hq2' : q2.1 < m - 2 * l1' := by have := q2.2; dsimp at this; omega
              have hq' : (⟨q1.1, hq1'⟩ : Fin (m - 2 * l1')) ≠ ⟨q2.1, hq2'⟩ := by
                intro h; exact hq (Fin.ext (congrArg (Fin.val (n := m - 2 * l1')) h))
              have hne : (⟨⟨l1' + 1, hl1⟩, q1, .down h1 p1'⟩ : SchurIdx (m + 1)) ≠
                  ⟨⟨l1' + 1, hl2⟩, q2, .down h2 p1'⟩ := by
                intro h; exact hq (by cases h; rfl)
              simp [hq', hne]
          · have hne : (⟨⟨l1' + 1, hl1⟩, q1, .down h1 p1'⟩ : SchurIdx (m + 1)) ≠
                ⟨⟨l1' + 1, hl2⟩, q2, .down h2 p2'⟩ := by
              intro h; exact hp (by cases h; rfl)
            simp [hp, hne]
        · have hne : (⟨⟨l1' + 1, hl1⟩, q1, .down h1 p1'⟩ : SchurIdx (m + 1)) ≠
              ⟨⟨l2' + 1, hl2⟩, q2, .down h2 p2'⟩ := by
            intro h
            have h12 : l1' + 1 = l2' + 1 := congrArg (fun z : SchurIdx (m + 1) => z.1.1) h
            exact hl (by omega)
          simp [hl, hne]

/-- The Clebsch–Gordan Schur orthonormal basis of `EuclideanSpace ℂ (Fin n → Bool)`. -/
noncomputable def schurOrthonormalBasis (n : ℕ) :
    OrthonormalBasis (SchurIdx n) ℂ (EuclideanSpace ℂ (Fin n → Bool)) :=
  have hcard : Fintype.card (SchurIdx n) =
      Module.finrank ℂ (EuclideanSpace ℂ (Fin n → Bool)) := by
    rw [card_schurIdx, finrank_euclideanSpace, Fintype.card_fun, Fintype.card_bool,
      Fintype.card_fin]
  (basisOfOrthonormalOfCardEqFinrank (schurVec_orthonormal n) hcard).toOrthonormalBasis
    (by simpa [coe_basisOfOrthonormalOfCardEqFinrank] using schurVec_orthonormal n)

/-- Evaluation of `schurOrthonormalBasis n`. -/
theorem schurOrthonormalBasis_apply (n : ℕ) (x : SchurIdx n) :
    schurOrthonormalBasis n x = schurVec x.2.2 x.2.1 := by
  simp [schurOrthonormalBasis, coe_basisOfOrthonormalOfCardEqFinrank]

/-- Clebsch–Gordan `up` step applied to Dicke states reproduces `dickeState (m + 1)`. -/
theorem cgPlus_dickeState (m : ℕ) (q : Fin (m + 2)) :
    (∑ r : Fin (m + 1), ∑ b : Bool,
        (cgPlusCoeff m q r b : ℂ) • appendBit (dickeState m r) b) =
      dickeState (m + 1) q := by
  ext x
  rw [WithLp.ofLp_sum, Finset.sum_apply]
  have hwt : hammingWeight x =
      hammingWeight (Fin.init x) + if x (Fin.last m) = true then 1 else 0 :=
    hammingWeight_succ_last x
  cases hlast : x (Fin.last m)
  · simp only [hlast, Bool.false_eq_true, ↓reduceIte, add_zero] at hwt
    have hterm : ∀ r : Fin (m + 1),
        (∑ b : Bool, ((cgPlusCoeff m q r b : ℂ) • appendBit (dickeState m r) b)).ofLp x =
          (cgPlusCoeff m q r false : ℂ) * (dickeState m r).ofLp (Fin.init x) := by
      intro r
      rw [Fintype.sum_bool]
      simp [appendBit, hlast]
    simp_rw [hterm]
    by_cases hq : hammingWeight (Fin.init x) = q.1
    · have hle : q.1 ≤ m := by rw [← hq]; exact hammingWeight_le _
      rw [Finset.sum_eq_single (⟨q.1, by omega⟩ : Fin (m + 1))]
      · simp only [cgPlusCoeff, ↓reduceIte, dickeState, hq, hwt]
        have hpos1 : (0 : ℝ) < Nat.choose (m + 1) q.1 :=
          Nat.cast_pos.mpr (Nat.choose_pos (by omega))
        have hpos2 : (0 : ℝ) < Nat.choose m q.1 := Nat.cast_pos.mpr (Nat.choose_pos hle)
        have hid : (m + 1 - q.1) * Nat.choose (m + 1) q.1 = (m + 1) * Nat.choose m q.1 := by
          have hfac := Nat.choose_mul_factorial_mul_factorial hle
          have hfac2 := Nat.choose_mul_factorial_mul_factorial (show q.1 ≤ m + 1 by omega)
          have hsubf : (m + 1 - q.1)! = (m + 1 - q.1) * (m - q.1)! := by
            rw [show m + 1 - q.1 = (m - q.1) + 1 by omega, Nat.factorial_succ]
          have hmf : (m + 1)! = (m + 1) * m ! := Nat.factorial_succ m
          have hprod : ((m + 1 - q.1) * Nat.choose (m + 1) q.1) * (q.1 ! * (m - q.1)!) =
              ((m + 1) * Nat.choose m q.1) * (q.1 ! * (m - q.1)!) := by
            calc
              ((m + 1 - q.1) * Nat.choose (m + 1) q.1) * (q.1 ! * (m - q.1)!)
                  = Nat.choose (m + 1) q.1 * q.1 ! * ((m + 1 - q.1) * (m - q.1)!) := by ring
              _ = Nat.choose (m + 1) q.1 * q.1 ! * (m + 1 - q.1)! := by rw [← hsubf]
              _ = (m + 1)! := hfac2
              _ = (m + 1) * m ! := hmf
              _ = (m + 1) * (Nat.choose m q.1 * q.1 ! * (m - q.1)!) := by rw [← hfac]
              _ = ((m + 1) * Nat.choose m q.1) * (q.1 ! * (m - q.1)!) := by ring
          exact Nat.eq_of_mul_eq_mul_right
            (Nat.mul_pos (Nat.factorial_pos _) (Nat.factorial_pos _)) hprod
        have hreal : Real.sqrt (((m + 1 - q.1 : ℕ) : ℝ) / (m + 1 : ℝ)) *
            (Real.sqrt (Nat.choose m q.1))⁻¹ =
            (Real.sqrt (Nat.choose (m + 1) q.1))⁻¹ := by
          have hl_nn : 0 ≤ Real.sqrt (((m + 1 - q.1 : ℕ) : ℝ) / (m + 1 : ℝ)) *
              (Real.sqrt (Nat.choose m q.1))⁻¹ := by positivity
          have hr_nn : 0 ≤ (Real.sqrt (Nat.choose (m + 1) q.1))⁻¹ := by positivity
          have hsq : (Real.sqrt (((m + 1 - q.1 : ℕ) : ℝ) / (m + 1 : ℝ)) *
              (Real.sqrt (Nat.choose m q.1))⁻¹) ^ 2 =
              ((Real.sqrt (Nat.choose (m + 1) q.1))⁻¹) ^ 2 := by
            rw [mul_pow, inv_pow, inv_pow, Real.sq_sqrt (by positivity),
              Real.sq_sqrt (le_of_lt hpos2), Real.sq_sqrt (le_of_lt hpos1)]
            have hidR : ((m + 1 - q.1 : ℕ) : ℝ) * (Nat.choose (m + 1) q.1 : ℝ) =
                ((m + 1 : ℕ) : ℝ) * (Nat.choose m q.1 : ℝ) := by exact_mod_cast hid
            push_cast at hidR
            field_simp [ne_of_gt hpos1, ne_of_gt hpos2]
            linarith
          nlinarith
        exact_mod_cast hreal
      · intro r _ hr
        have hne : r.1 ≠ q.1 := fun h => hr (Fin.ext h)
        simp [cgPlusCoeff, hne]
      · intro h; exact (h (Finset.mem_univ _)).elim
    · simp only [dickeState, hwt, hq, ↓reduceIte]
      refine Finset.sum_eq_zero fun r _ => ?_
      by_cases hr : r.1 = q.1
      · have hne : hammingWeight (Fin.init x) ≠ r.1 := by omega
        simp [hne]
      · simp [cgPlusCoeff, hr]
  · simp only [hlast, ↓reduceIte] at hwt
    have hterm : ∀ r : Fin (m + 1),
        (∑ b : Bool, ((cgPlusCoeff m q r b : ℂ) • appendBit (dickeState m r) b)).ofLp x =
          (cgPlusCoeff m q r true : ℂ) * (dickeState m r).ofLp (Fin.init x) := by
      intro r
      rw [Fintype.sum_bool]
      simp [appendBit, hlast]
    simp_rw [hterm]
    by_cases hq : hammingWeight (Fin.init x) + 1 = q.1
    · have hge1 : 1 ≤ q.1 := by omega
      rw [Finset.sum_eq_single (⟨q.1 - 1, by omega⟩ : Fin (m + 1))]
      · have h1 : q.1 - 1 + 1 = q.1 := by omega
        have h2 : hammingWeight (Fin.init x) = q.1 - 1 := by omega
        simp only [cgPlusCoeff, h1, ↓reduceIte, dickeState, h2, hwt]
        have hpos1 : (0 : ℝ) < Nat.choose (m + 1) q.1 :=
          Nat.cast_pos.mpr (Nat.choose_pos (by omega))
        have hpos2 : (0 : ℝ) < Nat.choose m (q.1 - 1) :=
          Nat.cast_pos.mpr (Nat.choose_pos (by omega))
        have hid : q.1 * Nat.choose (m + 1) q.1 = (m + 1) * Nat.choose m (q.1 - 1) := by
          have h := Nat.add_one_mul_choose_eq m (q.1 - 1)
          rw [show q.1 - 1 + 1 = q.1 by omega] at h
          linarith
        have hreal : Real.sqrt ((q.1 : ℝ) / (m + 1 : ℝ)) *
            (Real.sqrt (Nat.choose m (q.1 - 1)))⁻¹ =
            (Real.sqrt (Nat.choose (m + 1) q.1))⁻¹ := by
          have hl_nn : 0 ≤ Real.sqrt ((q.1 : ℝ) / (m + 1 : ℝ)) *
              (Real.sqrt (Nat.choose m (q.1 - 1)))⁻¹ := by positivity
          have hr_nn : 0 ≤ (Real.sqrt (Nat.choose (m + 1) q.1))⁻¹ := by positivity
          have hsq : (Real.sqrt ((q.1 : ℝ) / (m + 1 : ℝ)) *
              (Real.sqrt (Nat.choose m (q.1 - 1)))⁻¹) ^ 2 =
              ((Real.sqrt (Nat.choose (m + 1) q.1))⁻¹) ^ 2 := by
            rw [mul_pow, inv_pow, inv_pow, Real.sq_sqrt (by positivity),
              Real.sq_sqrt (le_of_lt hpos2), Real.sq_sqrt (le_of_lt hpos1)]
            have hidR : (q.1 : ℝ) * (Nat.choose (m + 1) q.1 : ℝ) =
                ((m + 1 : ℕ) : ℝ) * (Nat.choose m (q.1 - 1) : ℝ) := by exact_mod_cast hid
            push_cast at hidR
            field_simp [ne_of_gt hpos1, ne_of_gt hpos2]
            linarith
          nlinarith
        exact_mod_cast hreal
      · intro r _ hr
        have hne : r.1 + 1 ≠ q.1 := fun h => hr (Fin.ext (by dsimp; omega))
        simp [cgPlusCoeff, hne]
      · intro h; exact (h (Finset.mem_univ _)).elim
    · simp only [dickeState, hwt, hq, ↓reduceIte]
      refine Finset.sum_eq_zero fun r _ => ?_
      by_cases hr : r.1 + 1 = q.1
      · have hne : hammingWeight (Fin.init x) ≠ r.1 := by omega
        simp [hne]
      · simp [cgPlusCoeff, hr]

end ClebschGordanSchurBasis

end Papers.arxiv_2211_16998
