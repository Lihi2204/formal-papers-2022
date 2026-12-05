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

public import Papers.arxiv_2211_16998.DickeStates
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import TauCeti.RepresentationTheory.Symmetric.TensorAction.Centralizer

/-!
# Explicit Qubit Schur Block-Diagonal Decomposition (Appendix A)

This module completes Appendix A (`app:schur_basis`, `main.tex:288-356`) of `arXiv:2211.16998`
unconditionally under standard Lean axioms on top of `DickeStates`:

* **Clebsch–Gordan intertwining (`cgPlus_intertwine`, `cgMinus_intertwine`)** and block-diagonal
  action of `M^{⊗ n}` on the full Clebsch–Gordan Schur basis `schurVec` (`kroneckerPower_schurVec`).
* **Canonical ballot path identification (`schurVec_canonicalBallotPath`)**:
  `schurVec (canonicalBallotPath n l1) q = canonicalSchurState n l1 q`.
* **Schur–Weyl commutant bridge via `TauCeti`**: Using
  `PiTensorProduct.mem_span_range_map_const_iff_forall_commute` and
  `Matrix.toMatrix_piTensorProductMap_mulVecLin`, every `A ∈ invariantSubalgebra (permRep n)` lies
  in the `ℂ`-span of `{M.kroneckerPower (Fin n)}`, yielding the explicit
  `qubitSchurBasis n : BlockDiagBasis (invariantSubalgebra (permRep n))` with `n_λ = ⌊n/2⌋ + 1`
  and `n_q = n + 1`.
-/

public section

namespace Papers.arxiv_2211_16998

open scoped Matrix BigOperators InnerProductSpace Kronecker Nat TensorProduct
open Matrix

section SchurBlockDiagonalization

/-- Auxiliary `m + 1`-qubit vector `|Σ_{m-1}^q⟩ ⊗ |Ψ⟩` for `1 ≤ m`. -/
private noncomputable def dickeSinglet (m : ℕ) (hm : 1 ≤ m) (q : Fin m) :
    EuclideanSpace ℂ (Fin (m + 1) → Bool) :=
  WithLp.toLp 2 fun x : Fin (m + 1) → Bool =>
    (dickeState (m - 1) ⟨q.1, by omega⟩).ofLp (fun j => x ⟨j.1, by omega⟩) *
      singletState.ofLp (x ⟨m - 1, by omega⟩, x ⟨m, by omega⟩)

/-- `M^{⊗ (m + 1)}` acts on `dickeSinglet m hm q'` via `(det M) • symAction (m - 1) M`. -/
private theorem kroneckerPower_dickeSinglet (m : ℕ) (hm : 1 ≤ m) (M : Matrix Bool Bool ℂ)
    (q' : Fin m) :
    (Matrix.kroneckerPower (Fin (m + 1)) M).toEuclideanLin (dickeSinglet m hm q') =
      ∑ q : Fin m, (M.det * symAction (m - 1) M ⟨q.1, by omega⟩ ⟨q'.1, by omega⟩) •
        dickeSinglet m hm q := by
  let e : (Fin (m + 1) → Bool) ≃ (Fin (m - 1) → Bool) × (Bool × Bool) :=
    { toFun := fun x => (fun j => x ⟨j.1, by omega⟩, (x ⟨m - 1, by omega⟩, x ⟨m, by omega⟩))
      invFun := fun p j =>
        if h1 : j.1 < m - 1 then p.1 ⟨j.1, h1⟩
        else if j.1 = m - 1 then p.2.1
        else p.2.2
      left_inv := fun x => by
        ext j
        dsimp only
        split_ifs with h1 h2
        · rfl
        · congr 1; exact Fin.ext h2.symm
        · congr 1; exact Fin.ext (by dsimp only; omega)
      right_inv := fun ⟨s, a, b⟩ => by
        refine Prod.ext ?_ (Prod.ext ?_ ?_)
        · ext j; simp [j.2]
        · simp
        · have h1 : ¬(m < m - 1) := by omega
          have h2 : m ≠ m - 1 := by omega
          simp [h1, h2] }
  have hprod : ∀ x y : Fin (m + 1) → Bool,
      (∏ j : Fin (m + 1), M (x j) (y j)) =
        (∏ j : Fin (m - 1), M ((e x).1 j) ((e y).1 j)) *
          (M (e x).2.1 (e y).2.1 * M (e x).2.2 (e y).2.2) := by
    intro x y
    rw [Fin.prod_univ_castSucc]
    have hsplit : (∏ i : Fin m, M (x i.castSucc) (y i.castSucc)) =
        (∏ j : Fin (m - 1), M (x ⟨j.1, by omega⟩) (y ⟨j.1, by omega⟩)) *
          M (x ⟨m - 1, by omega⟩) (y ⟨m - 1, by omega⟩) := by
      have hm_eq : m - 1 + 1 = m := by omega
      have h1 := Fintype.prod_equiv (finCongr hm_eq)
        (fun i : Fin (m - 1 + 1) => M (x ⟨i.1, by omega⟩) (y ⟨i.1, by omega⟩))
        (fun i : Fin m => M (x i.castSucc) (y i.castSucc))
        (fun i => rfl)
      rw [← h1, Fin.prod_univ_castSucc]
      rfl
    rw [hsplit, mul_assoc]; rfl
  ext x
  change (Matrix.kroneckerPower (Fin (m + 1)) M *ᵥ (dickeSinglet m hm q').ofLp) x = _
  rw [Matrix.mulVec, dotProduct, WithLp.ofLp_sum, Finset.sum_apply]
  have hLHS :
      (∑ y : Fin (m + 1) → Bool,
          Matrix.kroneckerPower (Fin (m + 1)) M x y * (dickeSinglet m hm q').ofLp y) =
        ((Matrix.kroneckerPower (Fin (m - 1)) M).toEuclideanLin
          (dickeState (m - 1) ⟨q'.1, by omega⟩)).ofLp (e x).1 *
        ((M ⊗ₖ M).toEuclideanLin singletState).ofLp (e x).2 := by
    simp_rw [Matrix.kroneckerPower_apply, hprod, dickeSinglet]
    rw [Fintype.sum_equiv e _ (fun p : (Fin (m - 1) → Bool) × (Bool × Bool) =>
      ((∏ j : Fin (m - 1), M ((e x).1 j) (p.1 j)) *
        (dickeState (m - 1) ⟨q'.1, by omega⟩).ofLp p.1) *
      ((M (e x).2.1 p.2.1 * M (e x).2.2 p.2.2) * singletState.ofLp p.2))
      (fun y => by simp only [e, Equiv.coe_fn_mk]; ring)]
    rw [Fintype.sum_prod_type]
    dsimp only
    rw [← Finset.sum_mul_sum]
    congr 1
    change _ = (Matrix.kroneckerPower (Fin (m - 1)) M *ᵥ
      (dickeState (m - 1) ⟨q'.1, by omega⟩).ofLp) _
    rw [Matrix.mulVec, dotProduct]
    refine Finset.sum_congr rfl fun s _ => by rw [Matrix.kroneckerPower_apply]
  rw [hLHS, kroneckerPower_dickeState, kronecker_singletState]
  simp only [WithLp.ofLp_sum, Finset.sum_apply, WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul,
    Finset.sum_mul, dickeSinglet]
  refine Fintype.sum_equiv (finCongr (by omega : m - 1 + 1 = m)) _ _ fun q => ?_
  dsimp [e]; ring

/-- Clebsch–Gordan `down` step equals the symmetrized `dickeSinglet` sum. -/
private theorem cgMinus_dickeState_eq_sym_dickeSinglet (m : ℕ) (hm : 1 ≤ m) (q : Fin m) :
    (∑ r : Fin (m + 1), ∑ b : Bool,
        (cgMinusCoeff m q r b : ℂ) • appendBit (dickeState m r) b) =
      ((Real.sqrt (2 / ((m : ℝ) * (m + 1))) : ℂ)) •
        ∑ k : Fin m,
          (permRep (m + 1) (Equiv.swap k.castSucc ⟨m - 1, by omega⟩) : Matrix _ _ ℂ).toEuclideanLin
            (dickeSinglet m hm q) := by
  ext x
  rw [WithLp.ofLp_sum, Finset.sum_apply, WithLp.ofLp_smul, Pi.smul_apply, WithLp.ofLp_sum,
    Finset.sum_apply, smul_eq_mul]
  let s : Fin m → Bool := Fin.init x
  have hperm_eval : ∀ k : Fin m,
      ((permRep (m + 1) (Equiv.swap k.castSucc ⟨m - 1, by omega⟩) : Matrix _ _ ℂ).toEuclideanLin
        (dickeSinglet m hm q)).ofLp x =
        (if (hammingWeight s - if s k = true then 1 else 0) = q.1 then
          ((Real.sqrt (Nat.choose (m - 1) q.1) : ℂ))⁻¹ else 0) *
        singletState.ofLp (s k, x (Fin.last m)) := by
    intro k
    rw [permRep_toEuclideanLin_apply, dickeSinglet]
    let σ := Equiv.swap (k.castSucc : Fin (m + 1)) ⟨m - 1, by omega⟩
    have hlast : (x ∘ σ) (Fin.last m) = x (Fin.last m) := by
      have h1 : (Fin.last m : Fin (m + 1)) ≠ k.castSucc := Fin.ne_of_gt k.isLt
      have h2 : (Fin.last m : Fin (m + 1)) ≠ ⟨m - 1, by omega⟩ :=
        Fin.ne_of_gt (show (⟨m - 1, by omega⟩ : Fin (m + 1)) < Fin.last m by
          simp [Fin.lt_def]; omega)
      simp [σ, Equiv.swap_apply_of_ne_of_ne h1 h2]
    have hm1 : (x ∘ σ) ⟨m - 1, by omega⟩ = s k := by
      simp [σ, s, Fin.init]
    have htail_wt :
        hammingWeight (fun j : Fin (m - 1) => (x ∘ σ) ⟨j.1, by omega⟩) =
          hammingWeight s - if s k = true then 1 else 0 := by
      have hfull : hammingWeight (fun j : Fin m => (x ∘ σ) j.castSucc) = hammingWeight s := by
        let σm : Equiv.Perm (Fin m) := Equiv.swap k ⟨m - 1, by omega⟩
        have hcomp : (fun j : Fin m => (x ∘ σ) j.castSucc) = s ∘ σm := by
          ext j
          by_cases hjk : j = k
          · subst hjk; simp [σ, σm, s, Fin.init]
          · by_cases hjm : j = ⟨m - 1, by omega⟩
            · subst hjm; simp [σ, σm, s, Fin.init]
            · have h1 : j.castSucc ≠ k.castSucc :=
                fun h => hjk (Fin.ext (congrArg (Fin.val (n := m + 1)) h))
              have h2 : j.castSucc ≠ ⟨m - 1, by omega⟩ :=
                fun h => hjm (Fin.ext (congrArg (Fin.val (n := m + 1)) h))
              simp [σ, σm, s, Fin.init, Equiv.swap_apply_of_ne_of_ne h1 h2,
                Equiv.swap_apply_of_ne_of_ne hjk hjm]
        rw [hcomp, hammingWeight_comp_perm]
      have hsplit : hammingWeight (fun j : Fin m => (x ∘ σ) j.castSucc) =
          hammingWeight (fun j : Fin (m - 1) => (x ∘ σ) ⟨j.1, by omega⟩) +
            if (x ∘ σ) ⟨m - 1, by omega⟩ = true then 1 else 0 := by
        let f : Fin m → Bool := fun j => (x ∘ σ) j.castSucc
        have hm_eq : m - 1 + 1 = m := by omega
        let g : Fin (m - 1 + 1) → Bool := fun j => f (finCongr hm_eq j)
        have hfg : hammingWeight f = hammingWeight g := by
          rw [hammingWeight_eq, hammingWeight_eq]
          exact Finset.card_bij (fun j _ => (finCongr hm_eq).symm j)
            (fun j hj => by
              simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
              simpa [g] using hj)
            (fun _ _ _ _ h => (finCongr hm_eq).symm.injective h)
            (fun j hj => ⟨finCongr hm_eq j, by
              simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
              exact hj, by simp⟩)
        rw [hfg, hammingWeight_succ_last]
        rfl
      rw [hm1] at hsplit
      omega
    change (dickeState (m - 1) ⟨q.1, by omega⟩).ofLp
        (fun j : Fin (m - 1) => (x ∘ σ) ⟨j.1, by omega⟩) *
        singletState.ofLp ((x ∘ σ) ⟨m - 1, by omega⟩, (x ∘ σ) ⟨m, by omega⟩) = _
    have hlast' : (⟨m, by omega⟩ : Fin (m + 1)) = Fin.last m := rfl
    rw [hlast', hlast, hm1, dickeState_apply, htail_wt]
  simp_rw [hperm_eval]
  cases hlast : x (Fin.last m)
  · have hLHS :
        (∑ r : Fin (m + 1),
            (∑ b : Bool, (cgMinusCoeff m q r b : ℂ) • appendBit (dickeState m r) b).ofLp x) =
          (cgMinusCoeff m q ⟨q.1 + 1, by omega⟩ false : ℂ) *
            (dickeState m ⟨q.1 + 1, by omega⟩).ofLp s := by
      have ht : ∀ r : Fin (m + 1),
          (∑ b : Bool, (cgMinusCoeff m q r b : ℂ) • appendBit (dickeState m r) b).ofLp x =
            (cgMinusCoeff m q r false : ℂ) * (dickeState m r).ofLp s := by
        intro r; rw [Fintype.sum_bool]
        simp [appendBit_apply, hlast, s]
      simp_rw [ht]
      rw [Finset.sum_eq_single (⟨q.1 + 1, by omega⟩ : Fin (m + 1))]
      · intro r _ hr
        have hne : r.1 ≠ q.1 + 1 := fun h => hr (Fin.ext h)
        simp [cgMinusCoeff_false, hne]
      · intro h; exact (h (Finset.mem_univ _)).elim
    have hRHS_sum :
        (∑ k : Fin m, (if hammingWeight s - (if s k = true then 1 else 0) = q.1 then
            ((Real.sqrt (Nat.choose (m - 1) q.1) : ℂ))⁻¹ else 0) *
            singletState.ofLp (s k, false)) =
          if hammingWeight s = q.1 + 1 then
            -((q.1 + 1 : ℂ) * ((Real.sqrt (Nat.choose (m - 1) q.1) : ℂ))⁻¹ *
              ((Real.sqrt 2 : ℂ))⁻¹)
          else 0 := by
      have hk : ∀ k : Fin m,
          (if hammingWeight s - (if s k = true then 1 else 0) = q.1 then
              ((Real.sqrt (Nat.choose (m - 1) q.1) : ℂ))⁻¹ else 0) *
            singletState.ofLp (s k, false) =
            if s k = true ∧ hammingWeight s = q.1 + 1 then
              -(((Real.sqrt (Nat.choose (m - 1) q.1) : ℂ))⁻¹ * ((Real.sqrt 2 : ℂ))⁻¹)
            else 0 := by
        intro k
        cases hsk : s k
        · simp [singletState_apply]
        · have hpos : 1 ≤ hammingWeight s := by
            rw [hammingWeight_eq]
            exact Finset.card_pos.mpr ⟨k, by simp [hsk]⟩
          by_cases hwt : hammingWeight s = q.1 + 1
          · simp [singletState_apply, hwt]
          · have hsub : hammingWeight s - 1 ≠ q.1 := by omega
            simp [singletState_apply, hwt, hsub]
      simp_rw [hk]
      by_cases hwt : hammingWeight s = q.1 + 1
      · simp only [hwt, and_true, ↓reduceIte, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
        rw [← hammingWeight_eq s, hwt]; push_cast; ring
      · simp [hwt]
    rw [hLHS, hRHS_sum]
    by_cases hwt : hammingWeight s = q.1 + 1
    · simp only [cgMinusCoeff_false, dickeState_apply, hwt, ↓reduceIte]
      have hpos1 : (0 : ℝ) < Nat.choose m (q.1 + 1) :=
        Nat.cast_pos.mpr (Nat.choose_pos (by omega))
      have hpos2 : (0 : ℝ) < Nat.choose (m - 1) q.1 :=
        Nat.cast_pos.mpr (Nat.choose_pos (by omega))
      have hid : (q.1 + 1) * Nat.choose m (q.1 + 1) = m * Nat.choose (m - 1) q.1 := by
        have h := Nat.add_one_mul_choose_eq (m - 1) q.1
        rw [show m - 1 + 1 = m by omega] at h
        linarith
      have hreal : Real.sqrt (((q.1 + 1 : ℕ) : ℝ) / (m + 1 : ℝ)) *
          (Real.sqrt (Nat.choose m (q.1 + 1)))⁻¹ =
          Real.sqrt (2 / ((m : ℝ) * (m + 1))) *
            (((q.1 + 1 : ℕ) : ℝ) * (Real.sqrt (Nat.choose (m - 1) q.1))⁻¹ * (Real.sqrt 2)⁻¹) := by
        have hl_nn : 0 ≤ Real.sqrt (((q.1 + 1 : ℕ) : ℝ) / (m + 1 : ℝ)) *
            (Real.sqrt (Nat.choose m (q.1 + 1)))⁻¹ := by positivity
        have hr_nn : 0 ≤ Real.sqrt (2 / ((m : ℝ) * (m + 1))) *
            (((q.1 + 1 : ℕ) : ℝ) * (Real.sqrt (Nat.choose (m - 1) q.1))⁻¹ *
              (Real.sqrt 2)⁻¹) := by
          positivity
        have hsq : (Real.sqrt (((q.1 + 1 : ℕ) : ℝ) / (m + 1 : ℝ)) *
            (Real.sqrt (Nat.choose m (q.1 + 1)))⁻¹) ^ 2 =
            (Real.sqrt (2 / ((m : ℝ) * (m + 1))) *
              (((q.1 + 1 : ℕ) : ℝ) * (Real.sqrt (Nat.choose (m - 1) q.1))⁻¹ *
                (Real.sqrt 2)⁻¹)) ^ 2 := by
          rw [mul_pow, mul_pow, mul_pow, mul_pow, inv_pow, inv_pow, inv_pow,
            Real.sq_sqrt (by positivity), Real.sq_sqrt (le_of_lt hpos1),
            Real.sq_sqrt (by positivity), Real.sq_sqrt (le_of_lt hpos2),
            Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
          have hidR : ((q.1 + 1 : ℕ) : ℝ) * (Nat.choose m (q.1 + 1) : ℝ) =
              (m : ℝ) * (Nat.choose (m - 1) q.1 : ℝ) := by exact_mod_cast hid
          have hmpos : (0 : ℝ) < m := Nat.cast_pos.mpr hm
          field_simp [ne_of_gt hpos1, ne_of_gt hpos2, ne_of_gt hmpos]
          nlinarith
        nlinarith
      have hC : (-(Real.sqrt (((q.1 + 1 : ℕ) : ℝ) / (m + 1 : ℝ)) *
          (Real.sqrt (Nat.choose m (q.1 + 1)))⁻¹) : ℂ) =
          -((Real.sqrt (2 / ((m : ℝ) * (m + 1))) *
            (((q.1 + 1 : ℕ) : ℝ) * (Real.sqrt (Nat.choose (m - 1) q.1))⁻¹ *
              (Real.sqrt 2)⁻¹)) : ℂ) := by
        exact_mod_cast congrArg Neg.neg hreal
      push_cast at hC ⊢
      linear_combination hC
    · simp [dickeState_apply, hwt]
  · have hLHS :
        (∑ r : Fin (m + 1),
            (∑ b : Bool, (cgMinusCoeff m q r b : ℂ) • appendBit (dickeState m r) b).ofLp x) =
          (cgMinusCoeff m q ⟨q.1, by omega⟩ true : ℂ) *
            (dickeState m ⟨q.1, by omega⟩).ofLp s := by
      have ht : ∀ r : Fin (m + 1),
          (∑ b : Bool, (cgMinusCoeff m q r b : ℂ) • appendBit (dickeState m r) b).ofLp x =
            (cgMinusCoeff m q r true : ℂ) * (dickeState m r).ofLp s := by
        intro r; rw [Fintype.sum_bool]
        simp [appendBit_apply, hlast, s]
      simp_rw [ht]
      rw [Finset.sum_eq_single (⟨q.1, by omega⟩ : Fin (m + 1))]
      · intro r _ hr
        have hne : r.1 ≠ q.1 := fun h => hr (Fin.ext h)
        simp [cgMinusCoeff_true, hne]
      · intro h; exact (h (Finset.mem_univ _)).elim
    have hRHS_sum :
        (∑ k : Fin m, (if hammingWeight s - (if s k = true then 1 else 0) = q.1 then
            ((Real.sqrt (Nat.choose (m - 1) q.1) : ℂ))⁻¹ else 0) *
            singletState.ofLp (s k, true)) =
          if hammingWeight s = q.1 then
            ((m - q.1 : ℕ) : ℂ) * ((Real.sqrt (Nat.choose (m - 1) q.1) : ℂ))⁻¹ *
              ((Real.sqrt 2 : ℂ))⁻¹
          else 0 := by
      have hk : ∀ k : Fin m,
          (if hammingWeight s - (if s k = true then 1 else 0) = q.1 then
              ((Real.sqrt (Nat.choose (m - 1) q.1) : ℂ))⁻¹ else 0) *
            singletState.ofLp (s k, true) =
            if s k = false ∧ hammingWeight s = q.1 then
              ((Real.sqrt (Nat.choose (m - 1) q.1) : ℂ))⁻¹ * ((Real.sqrt 2 : ℂ))⁻¹
            else 0 := by
        intro k
        cases hsk : s k
        · by_cases hwt : hammingWeight s = q.1 <;> simp [singletState_apply, hwt]
        · simp [singletState_apply]
      simp_rw [hk]
      by_cases hwt : hammingWeight s = q.1
      · simp only [hwt, and_true, ↓reduceIte, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
        have hcard_false : (Finset.univ.filter fun k : Fin m => s k = false).card = m - q.1 := by
          have hcomp := Finset.card_filter_add_card_filter_not (s := Finset.univ)
            (p := fun k : Fin m => s k = true)
          have heq : (Finset.univ.filter fun k : Fin m => ¬(s k = true)) =
              Finset.univ.filter fun k : Fin m => s k = false := by
            ext k; cases s k <;> simp
          rw [heq, Finset.card_univ, Fintype.card_fin, ← hammingWeight_eq s] at hcomp
          omega
        rw [hcard_false]; ring
      · simp [hwt]
    rw [hLHS, hRHS_sum]
    by_cases hwt : hammingWeight s = q.1
    · simp only [cgMinusCoeff_true, dickeState_apply, hwt, ↓reduceIte]
      have hpos1 : (0 : ℝ) < Nat.choose m q.1 := Nat.cast_pos.mpr (Nat.choose_pos (by omega))
      have hpos2 : (0 : ℝ) < Nat.choose (m - 1) q.1 :=
        Nat.cast_pos.mpr (Nat.choose_pos (by omega))
      have hid : (m - q.1) * Nat.choose m q.1 = m * Nat.choose (m - 1) q.1 := by
        have hfac1 := Nat.choose_mul_factorial_mul_factorial (show q.1 ≤ m by omega)
        have hfac2 := Nat.choose_mul_factorial_mul_factorial (show q.1 ≤ m - 1 by omega)
        have hsubf : (m - q.1)! = (m - q.1) * (m - 1 - q.1)! := by
          rw [show m - q.1 = (m - 1 - q.1) + 1 by omega, Nat.factorial_succ]
        have hmf : m ! = m * (m - 1)! := (Nat.mul_factorial_pred (by omega)).symm
        have hprod : ((m - q.1) * Nat.choose m q.1) * (q.1 ! * (m - 1 - q.1)!) =
            (m * Nat.choose (m - 1) q.1) * (q.1 ! * (m - 1 - q.1)!) := by
          calc
            ((m - q.1) * Nat.choose m q.1) * (q.1 ! * (m - 1 - q.1)!)
                = Nat.choose m q.1 * q.1 ! * ((m - q.1) * (m - 1 - q.1)!) := by ring
            _ = Nat.choose m q.1 * q.1 ! * (m - q.1)! := by rw [← hsubf]
            _ = m ! := hfac1
            _ = m * (m - 1)! := hmf
            _ = m * (Nat.choose (m - 1) q.1 * q.1 ! * (m - 1 - q.1)!) := by rw [← hfac2]
            _ = (m * Nat.choose (m - 1) q.1) * (q.1 ! * (m - 1 - q.1)!) := by ring
        exact Nat.eq_of_mul_eq_mul_right
          (Nat.mul_pos (Nat.factorial_pos _) (Nat.factorial_pos _)) hprod
      have hreal : Real.sqrt (((m - q.1 : ℕ) : ℝ) / (m + 1 : ℝ)) *
          (Real.sqrt (Nat.choose m q.1))⁻¹ =
          Real.sqrt (2 / ((m : ℝ) * (m + 1))) *
            (((m - q.1 : ℕ) : ℝ) * (Real.sqrt (Nat.choose (m - 1) q.1))⁻¹ * (Real.sqrt 2)⁻¹) := by
        have hl_nn : 0 ≤ Real.sqrt (((m - q.1 : ℕ) : ℝ) / (m + 1 : ℝ)) *
            (Real.sqrt (Nat.choose m q.1))⁻¹ := by positivity
        have hr_nn : 0 ≤ Real.sqrt (2 / ((m : ℝ) * (m + 1))) *
            (((m - q.1 : ℕ) : ℝ) * (Real.sqrt (Nat.choose (m - 1) q.1))⁻¹ *
              (Real.sqrt 2)⁻¹) := by
          positivity
        have hsq : (Real.sqrt (((m - q.1 : ℕ) : ℝ) / (m + 1 : ℝ)) *
            (Real.sqrt (Nat.choose m q.1))⁻¹) ^ 2 =
            (Real.sqrt (2 / ((m : ℝ) * (m + 1))) *
              (((m - q.1 : ℕ) : ℝ) * (Real.sqrt (Nat.choose (m - 1) q.1))⁻¹ *
                (Real.sqrt 2)⁻¹)) ^ 2 := by
          rw [mul_pow, mul_pow, mul_pow, mul_pow, inv_pow, inv_pow, inv_pow,
            Real.sq_sqrt (by positivity), Real.sq_sqrt (le_of_lt hpos1),
            Real.sq_sqrt (by positivity), Real.sq_sqrt (le_of_lt hpos2),
            Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
          have hidR : ((m - q.1 : ℕ) : ℝ) * (Nat.choose m q.1 : ℝ) =
              (m : ℝ) * (Nat.choose (m - 1) q.1 : ℝ) := by exact_mod_cast hid
          have hmpos : (0 : ℝ) < m := Nat.cast_pos.mpr hm
          field_simp [ne_of_gt hpos1, ne_of_gt hpos2, ne_of_gt hmpos]
          nlinarith
        nlinarith
      have hC : ((Real.sqrt (((m - q.1 : ℕ) : ℝ) / (m + 1 : ℝ)) *
          (Real.sqrt (Nat.choose m q.1))⁻¹ : ℝ) : ℂ) =
          ((Real.sqrt (2 / ((m : ℝ) * (m + 1))) *
            (((m - q.1 : ℕ) : ℝ) * (Real.sqrt (Nat.choose (m - 1) q.1))⁻¹ *
              (Real.sqrt 2)⁻¹) : ℝ) : ℂ) := by
        exact_mod_cast hreal
      push_cast at hC ⊢
      linear_combination hC
    · simp [dickeState_apply, hwt]

/-- Matrix intertwining identity for the Clebsch–Gordan `up` step. -/
private theorem cgPlus_intertwine (m : ℕ) (M : Matrix Bool Bool ℂ)
    (q' : Fin (m + 2)) (r : Fin (m + 1)) (b : Bool) :
    (∑ r' : Fin (m + 1), ∑ b' : Bool,
        symAction m M r r' * M b b' * (cgPlusCoeff m q' r' b' : ℂ)) =
      ∑ q : Fin (m + 2), (cgPlusCoeff m q r b : ℂ) * symAction (m + 1) M q q' := by
  have hvec :
      (Matrix.kroneckerPower (Fin (m + 1)) M).toEuclideanLin
        (∑ r' : Fin (m + 1), ∑ b' : Bool,
          (cgPlusCoeff m q' r' b' : ℂ) • appendBit (dickeState m r') b') =
      ∑ q : Fin (m + 2), symAction (m + 1) M q q' •
        (∑ r' : Fin (m + 1), ∑ b' : Bool,
          (cgPlusCoeff m q r' b' : ℂ) • appendBit (dickeState m r') b') := by
    rw [cgPlus_dickeState m q', kroneckerPower_dickeState]
    refine Finset.sum_congr rfl fun q _ => by rw [cgPlus_dickeState]
  have hinner := congrArg (fun v => ⟪appendBit (dickeState m r) b, v⟫_ℂ) hvec
  have hpair : ∀ (r₁ r₂ : Fin (m + 1)) (b₁ b₂ : Bool),
      ⟪appendBit (dickeState m r₁) b₁, appendBit (dickeState m r₂) b₂⟫_ℂ =
        if r₁ = r₂ ∧ b₁ = b₂ then 1 else 0 := by
    intro r₁ r₂ b₁ b₂
    rw [inner_appendBit, orthonormal_iff_ite.mp (dickeState_orthonormal m) r₁ r₂]
    by_cases hr : r₁ = r₂ <;> by_cases hb : b₁ = b₂ <;> simp [hr, hb]
  have hLHS :
      ⟪appendBit (dickeState m r) b,
        (Matrix.kroneckerPower (Fin (m + 1)) M).toEuclideanLin
          (∑ r' : Fin (m + 1), ∑ b' : Bool,
            (cgPlusCoeff m q' r' b' : ℂ) • appendBit (dickeState m r') b')⟫_ℂ =
      ∑ r' : Fin (m + 1), ∑ b' : Bool,
        symAction m M r r' * M b b' * (cgPlusCoeff m q' r' b' : ℂ) := by
    rw [map_sum, inner_sum]
    refine Finset.sum_congr rfl fun r' _ => ?_
    rw [map_sum, inner_sum]
    refine Finset.sum_congr rfl fun b' _ => ?_
    rw [map_smul, inner_smul_right, kroneckerPower_appendBit, inner_sum]
    rw [Finset.sum_eq_single b]
    · rw [inner_smul_right, kroneckerPower_dickeState, inner_appendBit]
      simp only [↓reduceIte, one_mul, inner_sum, inner_smul_right]
      rw [Finset.sum_eq_single r]
      · rw [orthonormal_iff_ite.mp (dickeState_orthonormal m) r r]; simp; ring
      · intro r'' _ hr''
        rw [orthonormal_iff_ite.mp (dickeState_orthonormal m) r r'']; simp [Ne.symm hr'']
      · intro h; exact (h (Finset.mem_univ _)).elim
    · intro b'' _ hb''
      rw [inner_smul_right, inner_appendBit]; simp [Ne.symm hb'']
    · intro h; exact (h (Finset.mem_univ _)).elim
  have hRHS :
      ⟪appendBit (dickeState m r) b,
        ∑ q : Fin (m + 2), symAction (m + 1) M q q' •
          (∑ r' : Fin (m + 1), ∑ b' : Bool,
            (cgPlusCoeff m q r' b' : ℂ) • appendBit (dickeState m r') b')⟫_ℂ =
      ∑ q : Fin (m + 2), (cgPlusCoeff m q r b : ℂ) * symAction (m + 1) M q q' := by
    rw [inner_sum]
    refine Finset.sum_congr rfl fun q _ => ?_
    rw [inner_smul_right, inner_sum, Finset.sum_eq_single r]
    · rw [inner_sum, Finset.sum_eq_single b]
      · rw [inner_smul_right, hpair]; simp; ring
      · intro b' _ hb'; rw [inner_smul_right, hpair]; simp [Ne.symm hb']
      · intro h; exact (h (Finset.mem_univ _)).elim
    · intro r' _ hr'
      rw [inner_sum]
      refine Finset.sum_eq_zero fun b' _ => ?_
      rw [inner_smul_right, hpair]; simp [Ne.symm hr']
    · intro h; exact (h (Finset.mem_univ _)).elim
  rw [hLHS, hRHS] at hinner
  exact hinner

/-- Matrix intertwining identity for the Clebsch–Gordan `down` step. -/
private theorem cgMinus_intertwine (m : ℕ) (hm : 1 ≤ m) (M : Matrix Bool Bool ℂ)
    (q' : Fin m) (r : Fin (m + 1)) (b : Bool) :
    (∑ r' : Fin (m + 1), ∑ b' : Bool,
        symAction m M r r' * M b b' * (cgMinusCoeff m q' r' b' : ℂ)) =
      ∑ q : Fin m, (cgMinusCoeff m q r b : ℂ) *
        (M.det * symAction (m - 1) M ⟨q.1, by omega⟩ ⟨q'.1, by omega⟩) := by
  have hvec :
      (Matrix.kroneckerPower (Fin (m + 1)) M).toEuclideanLin
        (∑ r' : Fin (m + 1), ∑ b' : Bool,
          (cgMinusCoeff m q' r' b' : ℂ) • appendBit (dickeState m r') b') =
      ∑ q : Fin m, (M.det * symAction (m - 1) M ⟨q.1, by omega⟩ ⟨q'.1, by omega⟩) •
        (∑ r' : Fin (m + 1), ∑ b' : Bool,
          (cgMinusCoeff m q r' b' : ℂ) • appendBit (dickeState m r') b') := by
    rw [cgMinus_dickeState_eq_sym_dickeSinglet m hm q', map_smul, map_sum]
    have hcomm : ∀ k : Fin m,
        (Matrix.kroneckerPower (Fin (m + 1)) M).toEuclideanLin
          ((permRep (m + 1) (Equiv.swap k.castSucc ⟨m - 1, by omega⟩) :
              Matrix _ _ ℂ).toEuclideanLin (dickeSinglet m hm q')) =
        ∑ q : Fin m, (M.det * symAction (m - 1) M ⟨q.1, by omega⟩ ⟨q'.1, by omega⟩) •
          ((permRep (m + 1) (Equiv.swap k.castSucc ⟨m - 1, by omega⟩) :
              Matrix _ _ ℂ).toEuclideanLin (dickeSinglet m hm q)) := by
      intro k
      rw [← toEuclideanLin_mul_apply, ← permRep_commute_kroneckerPower, toEuclideanLin_mul_apply,
        kroneckerPower_dickeSinglet, map_sum]
      refine Finset.sum_congr rfl fun q _ => by rw [map_smul]
    simp_rw [hcomm]
    rw [Finset.sum_comm, Finset.smul_sum]
    refine Finset.sum_congr rfl fun q _ => ?_
    rw [cgMinus_dickeState_eq_sym_dickeSinglet m hm q, ← Finset.smul_sum, smul_comm]
  have hinner := congrArg (fun v => ⟪appendBit (dickeState m r) b, v⟫_ℂ) hvec
  have hpair : ∀ (r₁ r₂ : Fin (m + 1)) (b₁ b₂ : Bool),
      ⟪appendBit (dickeState m r₁) b₁, appendBit (dickeState m r₂) b₂⟫_ℂ =
        if r₁ = r₂ ∧ b₁ = b₂ then 1 else 0 := by
    intro r₁ r₂ b₁ b₂
    rw [inner_appendBit, orthonormal_iff_ite.mp (dickeState_orthonormal m) r₁ r₂]
    by_cases hr : r₁ = r₂ <;> by_cases hb : b₁ = b₂ <;> simp [hr, hb]
  have hLHS :
      ⟪appendBit (dickeState m r) b,
        (Matrix.kroneckerPower (Fin (m + 1)) M).toEuclideanLin
          (∑ r' : Fin (m + 1), ∑ b' : Bool,
            (cgMinusCoeff m q' r' b' : ℂ) • appendBit (dickeState m r') b')⟫_ℂ =
      ∑ r' : Fin (m + 1), ∑ b' : Bool,
        symAction m M r r' * M b b' * (cgMinusCoeff m q' r' b' : ℂ) := by
    rw [map_sum, inner_sum]
    refine Finset.sum_congr rfl fun r' _ => ?_
    rw [map_sum, inner_sum]
    refine Finset.sum_congr rfl fun b' _ => ?_
    rw [map_smul, inner_smul_right, kroneckerPower_appendBit, inner_sum]
    rw [Finset.sum_eq_single b]
    · rw [inner_smul_right, kroneckerPower_dickeState, inner_appendBit]
      simp only [↓reduceIte, one_mul, inner_sum, inner_smul_right]
      rw [Finset.sum_eq_single r]
      · rw [orthonormal_iff_ite.mp (dickeState_orthonormal m) r r]; simp; ring
      · intro r'' _ hr''
        rw [orthonormal_iff_ite.mp (dickeState_orthonormal m) r r'']; simp [Ne.symm hr'']
      · intro h; exact (h (Finset.mem_univ _)).elim
    · intro b'' _ hb''
      rw [inner_smul_right, inner_appendBit]; simp [Ne.symm hb'']
    · intro h; exact (h (Finset.mem_univ _)).elim
  have hRHS :
      ⟪appendBit (dickeState m r) b,
        ∑ q : Fin m, (M.det * symAction (m - 1) M ⟨q.1, by omega⟩ ⟨q'.1, by omega⟩) •
          (∑ r' : Fin (m + 1), ∑ b' : Bool,
            (cgMinusCoeff m q r' b' : ℂ) • appendBit (dickeState m r') b')⟫_ℂ =
      ∑ q : Fin m, (cgMinusCoeff m q r b : ℂ) *
        (M.det * symAction (m - 1) M ⟨q.1, by omega⟩ ⟨q'.1, by omega⟩) := by
    rw [inner_sum]
    refine Finset.sum_congr rfl fun q _ => ?_
    rw [inner_smul_right, inner_sum, Finset.sum_eq_single r]
    · rw [inner_sum, Finset.sum_eq_single b]
      · rw [inner_smul_right, hpair]; simp; ring
      · intro b' _ hb'; rw [inner_smul_right, hpair]; simp [Ne.symm hb']
      · intro h; exact (h (Finset.mem_univ _)).elim
    · intro r' _ hr'
      rw [inner_sum]
      refine Finset.sum_eq_zero fun b' _ => ?_
      rw [inner_smul_right, hpair]; simp [Ne.symm hr']
    · intro h; exact (h (Finset.mem_univ _)).elim
  rw [hLHS, hRHS] at hinner
  exact hinner

/-- **Schur–Weyl action on the Clebsch–Gordan basis**: `M^{⊗ n}` acts block-diagonally on
`schurVec p q'` with block `(det M)^{λ₁} · Sym^{n - 2λ₁}(M)` independent of the ballot path `p`. -/
theorem kroneckerPower_schurVec {n l1 : ℕ} (p : BallotPath n l1) (M : Matrix Bool Bool ℂ)
    (q' : Fin (n - 2 * l1 + 1)) :
    (Matrix.kroneckerPower (Fin n) M).toEuclideanLin (schurVec p q') =
      ∑ q : Fin (n - 2 * l1 + 1),
        (M.det ^ l1 * symAction (n - 2 * l1) M q q') • schurVec p q := by
  induction p with
  | nil =>
    have hq0 : q' = ⟨0, by omega⟩ := Fin.ext (by omega)
    subst hq0
    ext x
    change (Matrix.kroneckerPower (Fin 0) M *ᵥ (schurVec .nil ⟨0, _⟩).ofLp) x = _
    rw [Matrix.mulVec, dotProduct, Fintype.sum_unique, Fin.sum_univ_one]
    simp [schurVec_nil, symAction_apply, dickeState_apply, hammingWeight_eq,
      Matrix.kroneckerPower_apply, PiLp.inner_apply, Matrix.mulVec, dotProduct]
  | @up n l1 h p' ih =>
    let m := n - 2 * l1
    have hmeq : n + 1 - 2 * l1 + 1 = m + 2 := by omega
    simp only [schurVec_up, map_sum, map_smul]
    simp_rw [kroneckerPower_appendBit, ih]
    have hswap :
        (∑ r' : Fin (m + 1), ∑ b' : Bool,
            (cgPlusCoeff m ⟨q'.1, by omega⟩ r' b' : ℂ) •
              ∑ b : Bool, M b b' •
                appendBit (∑ r : Fin (m + 1),
                  (M.det ^ l1 * symAction m M r r') • schurVec p' r) b) =
          ∑ r : Fin (m + 1), ∑ b : Bool,
            (M.det ^ l1 * ∑ r' : Fin (m + 1), ∑ b' : Bool,
                symAction m M r r' * M b b' * (cgPlusCoeff m ⟨q'.1, by omega⟩ r' b' : ℂ)) •
              appendBit (schurVec p' r) b := by
      have happ_sum : ∀ (f : Fin (m + 1) → EuclideanSpace ℂ (Fin n → Bool)) (b : Bool),
          appendBit (∑ r : Fin (m + 1), f r) b = ∑ r : Fin (m + 1), appendBit (f r) b := by
        intro f b; ext x; simp [appendBit_apply, WithLp.ofLp_sum, Finset.sum_apply]
      have happ_smul : ∀ (c : ℂ) (v : EuclideanSpace ℂ (Fin n → Bool)) (b : Bool),
          appendBit (c • v) b = c • appendBit v b := by
        intro c v b; ext x; simp [appendBit_apply]
      simp_rw [happ_sum, happ_smul, Finset.smul_sum, smul_smul]
      rw [Finset.sum_comm]
      conv_lhs =>
        arg 2; ext b'
        rw [Finset.sum_comm]
      rw [Finset.sum_comm]
      conv_lhs =>
        arg 2; ext b
        rw [Finset.sum_comm]
        arg 2; ext r'
        rw [Finset.sum_comm]
      conv_lhs =>
        arg 2; ext b
        rw [Finset.sum_comm]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun b _ => ?_
      rw [Finset.mul_sum, Finset.sum_smul]
      refine Finset.sum_congr rfl fun r' _ => ?_
      rw [Finset.mul_sum, Finset.sum_smul]
      refine Finset.sum_congr rfl fun b' _ => ?_
      congr 1; ring
    change (∑ r' : Fin (m + 1), ∑ b' : Bool,
            (cgPlusCoeff m ⟨q'.1, by omega⟩ r' b' : ℂ) •
              ∑ b : Bool, M b b' •
                appendBit (∑ r : Fin (m + 1),
                  (M.det ^ l1 * symAction m M r r') • schurVec p' r) b) = _
    rw [hswap]
    simp_rw [cgPlus_intertwine]
    have hRHS :
        (∑ q : Fin (n + 1 - 2 * l1 + 1),
            (M.det ^ l1 * symAction (n + 1 - 2 * l1) M q q') •
              ∑ r : Fin (m + 1), ∑ b : Bool,
                (cgPlusCoeff m ⟨q.1, by omega⟩ r b : ℂ) • appendBit (schurVec p' r) b) =
          ∑ r : Fin (m + 1), ∑ b : Bool,
            (M.det ^ l1 * ∑ q : Fin (m + 2),
                (cgPlusCoeff m q r b : ℂ) * symAction (m + 1) M q ⟨q'.1, by omega⟩) •
              appendBit (schurVec p' r) b := by
      simp_rw [Finset.smul_sum, smul_smul]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun r _ => ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun b _ => ?_
      rw [Finset.mul_sum, Finset.sum_smul]
      refine Fintype.sum_equiv (finCongr hmeq) _ _ fun q => ?_
      congr 1
      have hsym_congr : ∀ {a b : ℕ} (hab : a = b) (i₁ : Fin (a + 1)) (i₂ : Fin (b + 1))
          (j₁ : Fin (a + 1)) (j₂ : Fin (b + 1)), i₁.1 = i₂.1 → j₁.1 = j₂.1 →
          symAction a M i₁ j₁ = symAction b M i₂ j₂ := by
        rintro a b rfl i₁ i₂ j₁ j₂ hi hj
        rw [Fin.ext hi, Fin.ext hj]
      have hsym : symAction (n + 1 - 2 * l1) M q q' =
          symAction (m + 1) M (finCongr hmeq q) ⟨q'.1, by omega⟩ :=
        hsym_congr (by omega) q (finCongr hmeq q) q' ⟨q'.1, by omega⟩ rfl rfl
      have hq_eq : (⟨q.1, by omega⟩ : Fin (m + 2)) = finCongr hmeq q := Fin.ext rfl
      rw [hsym, hq_eq]; ring
    exact hRHS.symm
  | @down n l1' h p' ih =>
    let m := n - 2 * l1'
    have hm : 1 ≤ m := by omega
    have hmeq : n + 1 - 2 * (l1' + 1) + 1 = m := by omega
    simp only [schurVec_down, map_sum, map_smul]
    simp_rw [kroneckerPower_appendBit, ih]
    have hswap :
        (∑ r' : Fin (m + 1), ∑ b' : Bool,
            (cgMinusCoeff m ⟨q'.1, by omega⟩ r' b' : ℂ) •
              ∑ b : Bool, M b b' •
                appendBit (∑ r : Fin (m + 1),
                  (M.det ^ l1' * symAction m M r r') • schurVec p' r) b) =
          ∑ r : Fin (m + 1), ∑ b : Bool,
            (M.det ^ l1' * ∑ r' : Fin (m + 1), ∑ b' : Bool,
                symAction m M r r' * M b b' * (cgMinusCoeff m ⟨q'.1, by omega⟩ r' b' : ℂ)) •
              appendBit (schurVec p' r) b := by
      have happ_sum : ∀ (f : Fin (m + 1) → EuclideanSpace ℂ (Fin n → Bool)) (b : Bool),
          appendBit (∑ r : Fin (m + 1), f r) b = ∑ r : Fin (m + 1), appendBit (f r) b := by
        intro f b; ext x; simp [appendBit_apply, WithLp.ofLp_sum, Finset.sum_apply]
      have happ_smul : ∀ (c : ℂ) (v : EuclideanSpace ℂ (Fin n → Bool)) (b : Bool),
          appendBit (c • v) b = c • appendBit v b := by
        intro c v b; ext x; simp [appendBit_apply]
      simp_rw [happ_sum, happ_smul, Finset.smul_sum, smul_smul]
      rw [Finset.sum_comm]
      conv_lhs =>
        arg 2; ext b'
        rw [Finset.sum_comm]
      rw [Finset.sum_comm]
      conv_lhs =>
        arg 2; ext b
        rw [Finset.sum_comm]
        arg 2; ext r'
        rw [Finset.sum_comm]
      conv_lhs =>
        arg 2; ext b
        rw [Finset.sum_comm]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun b _ => ?_
      rw [Finset.mul_sum, Finset.sum_smul]
      refine Finset.sum_congr rfl fun r' _ => ?_
      rw [Finset.mul_sum, Finset.sum_smul]
      refine Finset.sum_congr rfl fun b' _ => ?_
      congr 1; ring
    change (∑ r' : Fin (m + 1), ∑ b' : Bool,
            (cgMinusCoeff m ⟨q'.1, by omega⟩ r' b' : ℂ) •
              ∑ b : Bool, M b b' •
                appendBit (∑ r : Fin (m + 1),
                  (M.det ^ l1' * symAction m M r r') • schurVec p' r) b) = _
    rw [hswap]
    simp_rw [cgMinus_intertwine m hm]
    have hRHS :
        (∑ q : Fin (n + 1 - 2 * (l1' + 1) + 1),
            (M.det ^ (l1' + 1) * symAction (n + 1 - 2 * (l1' + 1)) M q q') •
              ∑ r : Fin (m + 1), ∑ b : Bool,
                (cgMinusCoeff m ⟨q.1, by omega⟩ r b : ℂ) • appendBit (schurVec p' r) b) =
          ∑ r : Fin (m + 1), ∑ b : Bool,
            (M.det ^ l1' * ∑ q : Fin m,
                (cgMinusCoeff m q r b : ℂ) *
                  (M.det * symAction (m - 1) M ⟨q.1, by omega⟩ ⟨q'.1, by omega⟩)) •
              appendBit (schurVec p' r) b := by
      simp_rw [Finset.smul_sum, smul_smul]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun r _ => ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun b _ => ?_
      rw [Finset.mul_sum, Finset.sum_smul]
      refine Fintype.sum_equiv (finCongr hmeq) _ _ fun q => ?_
      congr 1
      have hsym_congr : ∀ {a b : ℕ} (hab : a = b) (i₁ : Fin (a + 1)) (i₂ : Fin (b + 1))
          (j₁ : Fin (a + 1)) (j₂ : Fin (b + 1)), i₁.1 = i₂.1 → j₁.1 = j₂.1 →
          symAction a M i₁ j₁ = symAction b M i₂ j₂ := by
        rintro a b rfl i₁ i₂ j₁ j₂ hi hj
        rw [Fin.ext hi, Fin.ext hj]
      have hsym : symAction (n + 1 - 2 * (l1' + 1)) M q q' =
          symAction (m - 1) M ⟨q.1, by omega⟩ ⟨q'.1, by omega⟩ :=
        hsym_congr (by omega) q ⟨q.1, by omega⟩ q' ⟨q'.1, by omega⟩ rfl rfl
      have hq_eq : (⟨q.1, by omega⟩ : Fin m) = finCongr hmeq q := Fin.ext rfl
      rw [hsym, hq_eq, pow_succ]
      dsimp only [finCongr, Equiv.coe_fn_mk, Fin.val_cast]
      ring
    exact hRHS.symm

/-- On the canonical ballot path `canonicalBallotPath n l1`, `schurVec` equals
`canonicalSchurState n l1 q` (`|Ψ⟩^{⊗ λ₁} ⊗ |Σ_{n - 2λ₁}^q⟩`). -/
theorem schurVec_canonicalBallotPath (n : ℕ) (l1 : Fin (n / 2 + 1))
    (q : Fin (n - 2 * l1.1 + 1)) :
    schurVec (canonicalBallotPath n l1) q = canonicalSchurState n l1 q := by
  have hsinglet : ∀ (k : ℕ) (q0 : Fin (2 * k - 2 * k + 1)),
      schurVec (singletBallotPath k) q0 =
        WithLp.toLp 2 (fun x : Fin (2 * k) → Bool =>
          ∏ j : Fin k, singletState.ofLp (x ⟨2 * j.1, by omega⟩, x ⟨2 * j.1 + 1, by omega⟩)) := by
    intro k
    induction k with
    | zero =>
      intro q0; ext x; simp [singletBallotPath_zero, schurVec_nil]
    | succ k ih =>
      intro q0
      have hq0 : q0.1 = 0 := by omega
      ext x
      simp only [singletBallotPath_succ, schurVec_down]
      simp only [WithLp.ofLp_sum, Finset.sum_apply, WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul]
      let e2 : Fin (2 * k + 1 - 2 * k + 1) ≃ Fin 2 := finCongr (by omega)
      rw [Fintype.sum_equiv e2 _
        (fun i : Fin 2 =>
          ∑ x_2 : Bool, (cgMinusCoeff (2 * k + 1 - 2 * k) ⟨q0.1, by omega⟩ (e2.symm i) x_2 : ℂ) *
            (appendBit (schurVec (BallotPath.up (n := 2 * k) (l1 := k) (by omega)
              (singletBallotPath k)) (e2.symm i)) x_2).ofLp x)
        (fun i => by simp [e2]), Fin.sum_univ_two]
      have he0 : e2.symm 0 = ⟨0, by omega⟩ := Fin.ext rfl
      have he1 : e2.symm 1 = ⟨1, by omega⟩ := Fin.ext rfl
      rw [he0, he1]
      simp only [Fintype.sum_bool, cgMinusCoeff_false, cgMinusCoeff_true, hq0, ↓reduceIte,
        zero_add, Nat.reduceEqDiff, appendBit_apply]
      have hup0 : (schurVec (BallotPath.up (n := 2 * k) (l1 := k) (by omega)
          (singletBallotPath k)) ⟨0, by omega⟩).ofLp (Fin.init x) =
          if x ⟨2 * k, by omega⟩ = false then
            ∏ j : Fin k, singletState.ofLp (x ⟨2 * j.1, by omega⟩, x ⟨2 * j.1 + 1, by omega⟩)
          else 0 := by
        rw [schurVec_up, WithLp.ofLp_sum, Finset.sum_apply,
          Finset.sum_eq_single (⟨0, by omega⟩ : Fin (2 * k - 2 * k + 1))]
        · rw [WithLp.ofLp_sum, Finset.sum_apply, Fintype.sum_bool]
          simp only [WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul, cgPlusCoeff_false,
            cgPlusCoeff_true, appendBit_apply, ih]
          have hlast : Fin.init x (Fin.last (2 * k)) = x ⟨2 * k, by omega⟩ := rfl
          rw [hlast]
          cases hx : x ⟨2 * k, by omega⟩ <;> simp [Fin.init]
        · intro c _ hc; exact (hc (Fin.ext (by dsimp only; omega))).elim
        · intro h; exact (h (Finset.mem_univ _)).elim
      have hup1 : (schurVec (BallotPath.up (n := 2 * k) (l1 := k) (by omega)
          (singletBallotPath k)) ⟨1, by omega⟩).ofLp (Fin.init x) =
          if x ⟨2 * k, by omega⟩ = true then
            ∏ j : Fin k, singletState.ofLp (x ⟨2 * j.1, by omega⟩, x ⟨2 * j.1 + 1, by omega⟩)
          else 0 := by
        rw [schurVec_up, WithLp.ofLp_sum, Finset.sum_apply,
          Finset.sum_eq_single (⟨0, by omega⟩ : Fin (2 * k - 2 * k + 1))]
        · rw [WithLp.ofLp_sum, Finset.sum_apply, Fintype.sum_bool]
          simp only [WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul, cgPlusCoeff_false,
            cgPlusCoeff_true, appendBit_apply, ih]
          have hlast : Fin.init x (Fin.last (2 * k)) = x ⟨2 * k, by omega⟩ := rfl
          rw [hlast]
          cases hx : x ⟨2 * k, by omega⟩ <;> simp [Fin.init]
        · intro c _ hc; exact (hc (Fin.ext (by dsimp only; omega))).elim
        · intro h; exact (h (Finset.mem_univ _)).elim
      have hlast2 : x (Fin.last (2 * k + 1)) = x ⟨2 * k + 1, by omega⟩ := rfl
      rw [Fin.prod_univ_castSucc, hlast2, hup0, hup1]
      have hsqrt : Real.sqrt ((2 : ℝ)⁻¹) = (Real.sqrt 2)⁻¹ := Real.sqrt_inv 2
      cases hx0 : x ⟨2 * k, by omega⟩ <;> cases hx1 : x ⟨2 * k + 1, by omega⟩ <;>
        simp [singletState_apply, hx0, hx1] <;>
        norm_num [hsqrt] <;> ring
  have happend : ∀ (k r : ℕ) (qr : Fin (2 * k + r - 2 * k + 1)),
      schurVec (appendUpBallotPath (n := 2 * k) (l1 := k) (by omega) (singletBallotPath k) r) qr =
        WithLp.toLp 2 (fun x : Fin (2 * k + r) → Bool =>
          (∏ j : Fin k, singletState.ofLp (x ⟨2 * j.1, by omega⟩, x ⟨2 * j.1 + 1, by omega⟩)) *
            (dickeState r ⟨qr.1, by omega⟩).ofLp (fun j => x ⟨2 * k + j.1, by omega⟩)) := by
    intro k r
    induction r with
    | zero =>
      intro qr
      have hqr : qr.1 = 0 := by omega
      ext x
      rw [appendUpBallotPath_zero, hsinglet k qr]
      simp [dickeState_apply, hammingWeight_eq, hqr]
    | succ r ih =>
      intro qr
      ext x
      simp only [appendUpBallotPath_succ, schurVec_up, WithLp.ofLp_sum, Finset.sum_apply,
        WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul]
      have hsplit_x : ∀ (q' : Fin (2 * k + r - 2 * k + 1)) (b : Bool),
          (appendBit (schurVec (appendUpBallotPath (n := 2 * k) (l1 := k) (by omega)
              (singletBallotPath k) r) q') b).ofLp x =
            (∏ j : Fin k, singletState.ofLp (x ⟨2 * j.1, by omega⟩, x ⟨2 * j.1 + 1, by omega⟩)) *
              (appendBit (dickeState r ⟨q'.1, by omega⟩) b).ofLp
                (fun j : Fin (r + 1) => x ⟨2 * k + j.1, by omega⟩) := by
        intro q' b
        rw [appendBit_apply, appendBit_apply, ih q']
        have hlast : x (Fin.last (2 * k + r)) = x ⟨2 * k + (Fin.last r).1, by omega⟩ := rfl
        rw [hlast]
        split_ifs
        · rfl
        · ring
      simp_rw [hsplit_x, ← mul_assoc, mul_comm _ (∏ j : Fin k, _), mul_assoc, ← Finset.mul_sum]
      congr 1
      have hcg := congrArg (fun v : EuclideanSpace ℂ (Fin (r + 1) → Bool) =>
        v.ofLp (fun j => x ⟨2 * k + j.1, by omega⟩)) (cgPlus_dickeState r ⟨qr.1, by omega⟩)
      rw [WithLp.ofLp_sum, Finset.sum_apply] at hcg
      rw [← hcg]
      have hcg_eq : ∀ {m₁ m₂ : ℕ} (hm : m₁ = m₂) (q₁ : Fin (m₁ + 2)) (c₁ : Fin (m₁ + 1)) (b : Bool),
          cgPlusCoeff m₁ q₁ c₁ b = cgPlusCoeff m₂ ⟨q₁.1, by omega⟩ ⟨c₁.1, by omega⟩ b := by
        rintro m₁ m₂ rfl q₁ c₁ b; rfl
      refine Fintype.sum_equiv (finCongr (by omega : 2 * k + r - 2 * k + 1 = r + 1))
        _ _ fun q' => ?_
      rw [WithLp.ofLp_sum, Finset.sum_apply]
      refine Finset.sum_congr rfl fun b _ => ?_
      simp only [WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul]
      rw [hcg_eq (by omega : 2 * k + r - 2 * k = r)]
      rfl
  have hd_congr : ∀ {m₁ m₂ : ℕ} (hm : m₁ = m₂) (q₁ : Fin (m₁ + 1)) (q₂ : Fin (m₂ + 1))
      (hq : q₁.1 = q₂.1) (y₁ : Fin m₁ → Bool) (y₂ : Fin m₂ → Bool)
      (hy : ∀ (i : ℕ) (h1 : i < m₁) (h2 : i < m₂), y₁ ⟨i, h1⟩ = y₂ ⟨i, h2⟩),
      (dickeState m₁ q₁).ofLp y₁ = (dickeState m₂ q₂).ofLp y₂ := by
    rintro m₁ m₂ rfl q₁ q₂ hq y₁ y₂ hy
    have hq' : q₁ = q₂ := Fin.ext hq
    have hy' : y₁ = y₂ := funext fun j => hy j.1 j.2 j.2
    rw [hq', hy']
  have hgen : ∀ (m : ℕ) (hm : 2 * l1.1 + (n - 2 * l1.1) = m) (qm : Fin (m - 2 * l1.1 + 1)),
      (schurVec (BallotPath.castLength hm
        (appendUpBallotPath (by omega) (singletBallotPath l1.1) (n - 2 * l1.1))) qm).ofLp =
        fun x => (∏ j : Fin l1.1,
            singletState.ofLp (x ⟨2 * j.1, by omega⟩, x ⟨2 * j.1 + 1, by omega⟩)) *
          (dickeState (m - 2 * l1.1) qm).ofLp (fun j => x ⟨2 * l1.1 + j.1, by omega⟩) := by
    intro m hm qm
    subst hm
    funext x
    rw [BallotPath.castLength_rfl,
      congrFun (congrArg WithLp.ofLp (happend l1.1 (n - 2 * l1.1) qm)) x]
    dsimp only
    congr 1
    exact hd_congr (by omega : n - 2 * l1.1 = 2 * l1.1 + (n - 2 * l1.1) - 2 * l1.1)
      ⟨qm.1, by omega⟩ qm rfl (fun j => x ⟨2 * l1.1 + j.1, by omega⟩)
      (fun j => x ⟨2 * l1.1 + j.1, by omega⟩) (fun _ _ _ => rfl)
  ext x
  rw [canonicalSchurState_apply]
  exact congrFun (hgen n (by omega) q) x

/-- **Schur–Weyl Commutant Theorem via `TauCeti`**: Every `S_n`-invariant `n`-qubit matrix lies in
the `ℂ`-span of `{Matrix.kroneckerPower (Fin n) M | M : Matrix Bool Bool ℂ}`. -/
theorem mem_span_kroneckerPower_of_mem_invariantSubalgebra {n : ℕ}
    (A : invariantSubalgebra (permRep n)) :
    (A : Matrix (Fin n → Bool) (Fin n → Bool) ℂ) ∈
      Submodule.span ℂ
        (Set.range fun M : Matrix Bool Bool ℂ => Matrix.kroneckerPower (Fin n) M) := by
  let bT : Module.Basis (Fin n → Bool) ℂ (⨂[ℂ] _ : Fin n, Bool → ℂ) :=
    Basis.piTensorProduct fun _ : Fin n => Pi.basisFun ℂ Bool
  let toMat : ((⨂[ℂ] _ : Fin n, Bool → ℂ) →ₗ[ℂ] (⨂[ℂ] _ : Fin n, Bool → ℂ)) ≃ₗ[ℂ]
      Matrix (Fin n → Bool) (Fin n → Bool) ℂ :=
    LinearMap.toMatrix bT bT
  let T : (⨂[ℂ] _ : Fin n, Bool → ℂ) →ₗ[ℂ] (⨂[ℂ] _ : Fin n, Bool → ℂ) :=
    toMat.symm (A : Matrix (Fin n → Bool) (Fin n → Bool) ℂ)
  have hperm_mat : ∀ σ : Equiv.Perm (Fin n),
      toMat (PiTensorProduct.reindexRepresentation ℂ (Bool → ℂ) (Fin n) σ) = permMatrix n σ := by
    intro σ
    ext g f
    rw [LinearMap.toMatrix_apply, PiTensorProduct.reindexRepresentation_apply]
    have hbf : bT f = PiTensorProduct.tprod ℂ fun i => Pi.single (f i) (1 : ℂ) := by
      simp [bT, Basis.piTensorProduct_apply, Pi.basisFun_apply]
    have hact : (PiTensorProduct.reindex ℂ (fun _ : Fin n => Bool → ℂ) σ) (bT f) =
        bT (f ∘ σ.symm) := by
      rw [hbf, PiTensorProduct.reindex_tprod]
      simp [bT, Basis.piTensorProduct_apply, Pi.basisFun_apply, Function.comp_apply]
    change bT.repr ((PiTensorProduct.reindex ℂ (fun _ : Fin n => Bool → ℂ) σ) (bT f)) g = _
    rw [hact, Module.Basis.repr_self, Finsupp.single_apply, permMatrix_apply]
    by_cases h : g = f ∘ σ.symm
    · rw [ite_eq_left_of_eq_true _ _ (eq_true h.symm), ite_eq_left_of_eq_true _ _ (eq_true h)]
    · rw [ite_eq_right_of_eq_false _ _ (eq_false (Ne.symm h)),
        ite_eq_right_of_eq_false _ _ (eq_false h)]
  have hcomm : ∀ σ : Equiv.Perm (Fin n),
      Commute T (PiTensorProduct.reindexRepresentation ℂ (Bool → ℂ) (Fin n) σ) := by
    intro σ
    rw [Commute, SemiconjBy]
    apply toMat.injective
    have hmul : ∀ U V : (⨂[ℂ] _ : Fin n, Bool → ℂ) →ₗ[ℂ] (⨂[ℂ] _ : Fin n, Bool → ℂ),
        toMat (U * V) = toMat U * toMat V := fun U V => LinearMap.toMatrix_mul bT U V
    rw [hmul, hmul, toMat.apply_symm_apply, hperm_mat σ, ← permRep_coe n σ]
    exact ((isInvariantOperator_iff_commute (permRep n) _).mp
      ((mem_invariantSubalgebra_iff (permRep n) _).mp A.property) σ).symm
  have hunit : IsUnit ((Fintype.card (Fin n))! : ℂ) := by
    rw [isUnit_iff_ne_zero]
    exact_mod_cast Nat.factorial_ne_zero (Fintype.card (Fin n))
  have hmemT : T ∈ Submodule.span ℂ
      (Set.range fun f : (Bool → ℂ) →ₗ[ℂ] (Bool → ℂ) =>
        PiTensorProduct.map fun _ : Fin n => f) :=
    (PiTensorProduct.mem_span_range_map_const_iff_forall_commute hunit T).mpr hcomm
  have himg := Submodule.apply_mem_span_image_of_mem_span toMat.toLinearMap hmemT
  have hT : toMat.toLinearMap T = (A : Matrix (Fin n → Bool) (Fin n → Bool) ℂ) :=
    toMat.apply_symm_apply _
  rw [hT] at himg
  refine Submodule.span_mono ?_ himg
  rintro _ ⟨_, ⟨f, rfl⟩, rfl⟩
  let M : Matrix Bool Bool ℂ := LinearMap.toMatrix' f
  refine ⟨M, ?_⟩
  have hf : M.mulVecLin = f := Matrix.toLin'_toMatrix' f
  rw [← hf]
  exact (Matrix.toMatrix_piTensorProductMap_mulVecLin (R := ℂ) (m := Bool) (κ := Fin n) M).symm

private theorem inner_toEuclideanLin_eq_of_mem_span {n : ℕ}
    (v₁ w₁ v₂ w₂ : EuclideanSpace ℂ (Fin n → Bool))
    {M : Matrix (Fin n → Bool) (Fin n → Bool) ℂ}
    (hM : M ∈ Submodule.span ℂ
      (Set.range fun N : Matrix Bool Bool ℂ => Matrix.kroneckerPower (Fin n) N))
    (hgen : ∀ N : Matrix Bool Bool ℂ,
      ⟪v₁, (Matrix.kroneckerPower (Fin n) N).toEuclideanLin w₁⟫_ℂ =
        ⟪v₂, (Matrix.kroneckerPower (Fin n) N).toEuclideanLin w₂⟫_ℂ) :
    ⟪v₁, M.toEuclideanLin w₁⟫_ℂ = ⟪v₂, M.toEuclideanLin w₂⟫_ℂ := by
  refine Submodule.span_induction ?_ ?_ ?_ ?_ hM
  · rintro _ ⟨N, rfl⟩; exact hgen N
  · simp only [map_zero, LinearMap.zero_apply, inner_zero_right]
  · intro M₁ M₂ _ _ ih₁ ih₂
    simp only [map_add, LinearMap.add_apply, inner_add_right, ih₁, ih₂]
  · intro c M₁ _ ih₁
    simp only [map_smul, LinearMap.smul_apply, inner_smul_right, ih₁]

private theorem inner_toEuclideanLin_eq_zero_of_mem_span {n : ℕ}
    (v w : EuclideanSpace ℂ (Fin n → Bool))
    {M : Matrix (Fin n → Bool) (Fin n → Bool) ℂ}
    (hM : M ∈ Submodule.span ℂ
      (Set.range fun N : Matrix Bool Bool ℂ => Matrix.kroneckerPower (Fin n) N))
    (hgen : ∀ N : Matrix Bool Bool ℂ,
      ⟪v, (Matrix.kroneckerPower (Fin n) N).toEuclideanLin w⟫_ℂ = 0) :
    ⟪v, M.toEuclideanLin w⟫_ℂ = 0 := by
  refine Submodule.span_induction ?_ ?_ ?_ ?_ hM
  · rintro _ ⟨N, rfl⟩; exact hgen N
  · rw [map_zero, LinearMap.zero_apply, inner_zero_right]
  · intro M₁ M₂ _ _ ih₁ ih₂
    rw [map_add, LinearMap.add_apply, inner_add_right, ih₁, ih₂, add_zero]
  · intro c M₁ _ ih₁
    rw [map_smul, LinearMap.smul_apply, inner_smul_right, ih₁, mul_zero]

private theorem qubitSchurBasis_matrix_elem_diag (n : ℕ) (A : invariantSubalgebra (permRep n))
    (l1 : Fin (n / 2 + 1)) (q q' : Fin (n - 2 * l1.1 + 1)) (p : BallotPath n l1.1) :
    ⟪schurOrthonormalBasis n ⟨l1, q, p⟩,
      (A : Matrix (Fin n → Bool) (Fin n → Bool) ℂ).toEuclideanLin
        (schurOrthonormalBasis n ⟨l1, q', p⟩)⟫_ℂ =
      ⟪canonicalSchurState n l1 q,
        (A : Matrix (Fin n → Bool) (Fin n → Bool) ℂ).toEuclideanLin
          (canonicalSchurState n l1 q')⟫_ℂ := by
  refine inner_toEuclideanLin_eq_of_mem_span _ _ _ _
    (mem_span_kroneckerPower_of_mem_invariantSubalgebra A) fun N => ?_
  rw [schurOrthonormalBasis_apply, schurOrthonormalBasis_apply, kroneckerPower_schurVec,
    inner_sum, Finset.sum_eq_single q]
  · rw [inner_smul_right,
      orthonormal_iff_ite.mp (schurVec_orthonormal n) ⟨l1, q, p⟩ ⟨l1, q, p⟩]
    simp only [↓reduceIte, mul_one]
    rw [← schurVec_canonicalBallotPath n l1 q, ← schurVec_canonicalBallotPath n l1 q',
      kroneckerPower_schurVec, inner_sum, Finset.sum_eq_single q]
    · rw [inner_smul_right, orthonormal_iff_ite.mp (schurVec_orthonormal n)
        ⟨l1, q, canonicalBallotPath n l1⟩ ⟨l1, q, canonicalBallotPath n l1⟩]
      simp
    · intro r _ hr
      rw [inner_smul_right, orthonormal_iff_ite.mp (schurVec_orthonormal n)
        ⟨l1, q, canonicalBallotPath n l1⟩ ⟨l1, r, canonicalBallotPath n l1⟩]
      have hne : (⟨l1, q, canonicalBallotPath n l1⟩ : SchurIdx n) ≠
          ⟨l1, r, canonicalBallotPath n l1⟩ := fun h => hr (by cases h; rfl)
      simp [hne]
    · intro h; exact (h (Finset.mem_univ _)).elim
  · intro r _ hr
    rw [inner_smul_right,
      orthonormal_iff_ite.mp (schurVec_orthonormal n) ⟨l1, q, p⟩ ⟨l1, r, p⟩]
    have hne : (⟨l1, q, p⟩ : SchurIdx n) ≠ ⟨l1, r, p⟩ := fun h => hr (by cases h; rfl)
    simp [hne]
  · intro h; exact (h (Finset.mem_univ _)).elim

private theorem qubitSchurBasis_matrix_elem_off_mult (n : ℕ) (A : invariantSubalgebra (permRep n))
    (l1 : Fin (n / 2 + 1)) (q q' : Fin (n - 2 * l1.1 + 1)) (p p' : BallotPath n l1.1)
    (hp : p ≠ p') :
    ⟪schurOrthonormalBasis n ⟨l1, q, p⟩,
      (A : Matrix (Fin n → Bool) (Fin n → Bool) ℂ).toEuclideanLin
        (schurOrthonormalBasis n ⟨l1, q', p'⟩)⟫_ℂ = 0 := by
  refine inner_toEuclideanLin_eq_zero_of_mem_span _ _
    (mem_span_kroneckerPower_of_mem_invariantSubalgebra A) fun N => ?_
  rw [schurOrthonormalBasis_apply, schurOrthonormalBasis_apply, kroneckerPower_schurVec,
    inner_sum]
  refine Finset.sum_eq_zero fun r _ => ?_
  rw [inner_smul_right,
    orthonormal_iff_ite.mp (schurVec_orthonormal n) ⟨l1, q, p⟩ ⟨l1, r, p'⟩]
  have hne : (⟨l1, q, p⟩ : SchurIdx n) ≠ ⟨l1, r, p'⟩ := fun h => hp (by cases h; rfl)
  simp [hne]

private theorem qubitSchurBasis_matrix_elem_off_irrep (n : ℕ) (A : invariantSubalgebra (permRep n))
    (l1 l1' : Fin (n / 2 + 1)) (q : Fin (n - 2 * l1.1 + 1)) (p : BallotPath n l1.1)
    (q' : Fin (n - 2 * l1'.1 + 1)) (p' : BallotPath n l1'.1) (hl : l1 ≠ l1') :
    ⟪schurOrthonormalBasis n ⟨l1, q, p⟩,
      (A : Matrix (Fin n → Bool) (Fin n → Bool) ℂ).toEuclideanLin
        (schurOrthonormalBasis n ⟨l1', q', p'⟩)⟫_ℂ = 0 := by
  refine inner_toEuclideanLin_eq_zero_of_mem_span _ _
    (mem_span_kroneckerPower_of_mem_invariantSubalgebra A) fun N => ?_
  rw [schurOrthonormalBasis_apply, schurOrthonormalBasis_apply, kroneckerPower_schurVec,
    inner_sum]
  refine Finset.sum_eq_zero fun r _ => ?_
  rw [inner_smul_right,
    orthonormal_iff_ite.mp (schurVec_orthonormal n) ⟨l1, q, p⟩ ⟨l1', r, p'⟩]
  have hne : (⟨l1, q, p⟩ : SchurIdx n) ≠ ⟨l1', r, p'⟩ :=
    fun h => hl (congrArg Sigma.fst h)
  simp [hne]

/-- **Explicit Qubit Schur Block-Diagonal Basis (`qubitSchurBasis n`)**: Constructive
`BlockDiagBasis (invariantSubalgebra (permRep n))` with `n_λ = ⌊n/2⌋ + 1` sectors, maximum
internal dimension `n_q = n + 1`, and canonical multiplicity slot `canonicalBallotPath n l1`
realizing `canonicalSchurState n l1 q = |Ψ⟩^{⊗ λ₁} ⊗ |Σ_{n - 2λ₁}^q⟩`. -/
@[expose] noncomputable def qubitSchurBasis (n : ℕ) :
    BlockDiagBasis (invariantSubalgebra (permRep n)) where
  Irrep := Fin (n / 2 + 1)
  Internal l1 := Fin (n - 2 * l1.1 + 1)
  Mult l1 := BallotPath n l1.1
  basis := schurOrthonormalBasis n
  block A l1 := Matrix.of fun q q' =>
    ⟪canonicalSchurState n l1 q, (A : Matrix _ _ ℂ).toEuclideanLin (canonicalSchurState n l1 q')⟫_ℂ
  matrix_elem A l1 l1' q p q' p' := by
    by_cases hl : l1 = l1'
    · subst hl
      simp only [↓reduceDIte]
      by_cases hp : p = p'
      · subst hp
        simp only [↓reduceIte, Matrix.of_apply]
        exact qubitSchurBasis_matrix_elem_diag n A l1 q q' p
      · simp only [hp, ↓reduceIte]
        exact qubitSchurBasis_matrix_elem_off_mult n A l1 q q' p p' hp
    · simp only [hl, ↓reduceDIte]
      exact qubitSchurBasis_matrix_elem_off_irrep n A l1 l1' q p q' p' hl

/-- Number of sectors of `qubitSchurBasis n` is `⌊n / 2⌋ + 1`. -/
theorem qubitSchurBasis_numIrreps (n : ℕ) :
    (qubitSchurBasis n).numIrreps = n / 2 + 1 := by
  rw [BlockDiagBasis.numIrreps_eq]
  change Fintype.card (Fin (n / 2 + 1)) = n / 2 + 1
  simp

/-- Maximum sector dimension of `qubitSchurBasis n` is `n + 1`. -/
theorem qubitSchurBasis_maxIrrepDim (n : ℕ) :
    (qubitSchurBasis n).maxIrrepDim = n + 1 := by
  rw [BlockDiagBasis.maxIrrepDim_eq]
  apply le_antisymm
  · refine Finset.sup_le fun l1 _ => ?_
    change Fintype.card (Fin (n - 2 * l1.1 + 1)) ≤ n + 1
    simp
  · let l0 : (qubitSchurBasis n).Irrep := (⟨0, by omega⟩ : Fin (n / 2 + 1))
    have hle := Finset.le_sup (f := fun l1 : (qubitSchurBasis n).Irrep =>
        Fintype.card ((qubitSchurBasis n).Internal l1)) (Finset.mem_univ l0)
    have hcard0 : Fintype.card ((qubitSchurBasis n).Internal l0) = n + 1 := by
      change Fintype.card (Fin (n - 2 * 0 + 1)) = n + 1
      simp
    rw [hcard0] at hle
    exact hle

/-- Block matrix entry of `qubitSchurBasis n` equals the canonical Schur inner product
`⟨λ, q, p_{λ0} | A | λ, q', p_{λ0}⟩`. -/
theorem qubitSchurBasis_block_apply {n : ℕ} (A : invariantSubalgebra (permRep n))
    (l1 : Fin (n / 2 + 1)) (q q' : Fin (n - 2 * l1.1 + 1)) :
    (qubitSchurBasis n).block A l1 q q' =
      ⟪canonicalSchurState n l1 q,
        (A : Matrix _ _ ℂ).toEuclideanLin (canonicalSchurState n l1 q')⟫_ℂ := by
  rfl

end SchurBlockDiagonalization

end Papers.arxiv_2211_16998
