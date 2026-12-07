module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xinying Li, Yun Shang, "Improvement of
   quantum walk-based search algorithms in single marked vertex graphs", arXiv:2209.04162v1,
   https://arxiv.org/abs/2209.04162. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2209_04162.PhaseEstimation

import CslibFrontier.Probability.MarkovChain.Spectral
import CslibFrontier.Probability.PMF.ToReal
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Data.Nat.Log
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Algorithm 1 and Theorem 1: Generalized Interpolated QPE Search

This module formalizes Section 3.1 (Algorithm 1, Theorem 1, `main.tex:283–482`) of Li & Shang
(`arXiv:2209.04162v1`):

- **Multi-register unitary implementation `alg1MultiRegUnitary`** using `r` fresh `τ`-qubit phase
  registers (`r * τ` ancillas, `r * (2^τ - 1)` controlled-`W` calls) and its equivalent
  intermediate-projection chain `qpeChainProj` (post-selected `τ`-ancilla variant), repairing the
  intermediate `Π_{0^τ}` insertion step at `main.tex:339`.
- **Theorem 1 (`theorem_1_qpe_search`, `theorem_1_qpe_search_postselect`,
  `theorem_1_qpe_search_of_ge_eleven`, `theorem_1_qpe_search_lazy`)**: unconditional search from
  `|π⟩` for ALL `π_g ∈ (0, 1)` and `r ≥ 11` achieving success probability `> 4 / 5` with
  `Θ(ε⁻¹ √HT)` controlled-`W` calls and `Θ(log(ε⁻¹) + log √HT)` ancilla qubits
  (`theorem_1_complexity_bounds`).
- **Small-`π_g` companions (`theorem_1_qpe_search_from_unmarked`,
  `theorem_1_qpe_search_with_step2`)**: keep Algorithm 1 Step 2 (`|π̄⟩`) verbatim whenever
  `π_g ≤ sin²(π / (2(r + 1)))`.
- **Counterexample (`counterexample_line339_shared_reg3`)**: exact rational counterexample
  on `k2Chain` (`Fin 2`, `s_1 = s_2 = 24 / 25`, `τ = 1`) proving `2696/10000 < 2837/10000` and
  refuting `main.tex:339` on a single unmeasured shared `Reg_3`.
-/

namespace Papers.arxiv_2209_04162

open Cslib.Probability Cslib.Quantum Matrix

public section

/-! ## Multi-register Algorithm 1 unitary & projection chain (Algorithm 1, `main.tex:287–348`) -/

section MultiRegAlgorithm1

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Lift `qpeUnitary W τ` to act on `(V × V)` and the `i`-th of `r` fresh `τ`-qubit phase
registers `Fin r → ZMod (2 ^ τ)`, leaving all registers `j ≠ i` untouched. -/
noncomputable def liftQPEAt (W : Matrix.unitaryGroup (V × V) ℂ) (τ r : ℕ) (i : Fin r) :
    Matrix.unitaryGroup ((V × V) × (Fin r → ZMod (2 ^ τ))) ℂ :=
  ⟨Matrix.of fun p q ↦
      if ∀ j : Fin r, j ≠ i → p.2 j = q.2 j then
        (qpeUnitary W τ : Matrix ((V × V) × ZMod (2 ^ τ)) ((V × V) × ZMod (2 ^ τ)) ℂ)
          (p.1, p.2 i) (q.1, q.2 i)
      else 0, by
    rw [Matrix.mem_unitaryGroup_iff]
    ext ⟨x, f⟩ ⟨y, g⟩
    rw [Matrix.mul_apply, Matrix.one_apply]
    simp only [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_apply, Matrix.of_apply]
    set Q : Matrix ((V × V) × ZMod (2 ^ τ)) ((V × V) × ZMod (2 ^ τ)) ℂ :=
      (qpeUnitary W τ : Matrix ((V × V) × ZMod (2 ^ τ)) ((V × V) × ZMod (2 ^ τ)) ℂ)
    by_cases hoff : ∀ j : Fin r, j ≠ i → f j = g j
    · have hsum : ∑ p : (V × V) × (Fin r → ZMod (2 ^ τ)),
          (if ∀ j, j ≠ i → f j = p.2 j then Q (x, f i) (p.1, p.2 i) else 0) *
          star (if ∀ j, j ≠ i → g j = p.2 j then Q (y, g i) (p.1, p.2 i) else 0) =
          ∑ p : (V × V) × ZMod (2 ^ τ), Q (x, f i) p * star (Q (y, g i) p) := by
        conv_lhs => rw [Fintype.sum_prod_type]
        conv_rhs => rw [Fintype.sum_prod_type]
        refine Finset.sum_congr rfl fun z _ ↦ ?_
        have hupd : ∑ h : Fin r → ZMod (2 ^ τ),
            (if ∀ j, j ≠ i → f j = h j then Q (x, f i) (z, h i) else 0) *
            star (if ∀ j, j ≠ i → g j = h j then Q (y, g i) (z, h i) else 0) =
            ∑ h ∈ Finset.univ.image (fun c : ZMod (2 ^ τ) ↦ Function.update f i c),
              (if ∀ j, j ≠ i → f j = h j then Q (x, f i) (z, h i) else 0) *
              star (if ∀ j, j ≠ i → g j = h j then Q (y, g i) (z, h i) else 0) := by
          symm
          refine Finset.sum_subset (Finset.subset_univ _) fun h _ hnot ↦ ?_
          have hne : ¬∀ j : Fin r, j ≠ i → f j = h j := by
            intro hall
            apply hnot
            rw [Finset.mem_image]
            refine ⟨h i, Finset.mem_univ _, ?_⟩
            ext j
            by_cases hji : j = i
            · subst hji; simp
            · rw [Function.update_of_ne hji]; exact hall j hji
          simp [hne]
        rw [hupd, Finset.sum_image]
        · refine Finset.sum_congr rfl fun c _ ↦ ?_
          have hf1 : ∀ j : Fin r, j ≠ i → f j = Function.update f i c j := fun j hji ↦ by
            rw [Function.update_of_ne hji]
          have hg1 : ∀ j : Fin r, j ≠ i → g j = Function.update f i c j := fun j hji ↦ by
            rw [Function.update_of_ne hji, ← hoff j hji]
          simp only [Function.update_self]
          split_ifs
          rfl
        · intro c₁ _ c₂ _ hEq
          have := congrFun hEq i
          simpa using this
      rw [hsum]
      have hU : Q * Qᴴ = 1 := by
        simpa only [Matrix.star_eq_conjTranspose] using
          Matrix.mem_unitaryGroup_iff.mp (qpeUnitary W τ).2
      have hentry := congrFun (congrFun hU (x, f i)) (y, g i)
      rw [Matrix.mul_apply, Matrix.one_apply] at hentry
      simp only [Matrix.conjTranspose_apply] at hentry
      rw [hentry]
      by_cases hxy : x = y
      · subst hxy
        by_cases hfi : f i = g i
        · have hfg : f = g := by
            ext j
            by_cases hji : j = i
            · subst hji; exact hfi
            · exact hoff j hji
          subst hfg; simp
        · have hfg : f ≠ g := fun h ↦ hfi (congrFun h i)
          simp [hfi, hfg]
      · simp [hxy]
    · have hfg : f ≠ g := fun h ↦ hoff (fun j _ ↦ congrFun h j)
      have hpair : (x, f) ≠ (y, g) := fun h ↦ hfg (congrArg Prod.snd h)
      simp only [hpair, ↓reduceIte]
      refine Finset.sum_eq_zero fun ⟨z, h⟩ _ ↦ ?_
      by_cases hf : ∀ j : Fin r, j ≠ i → f j = h j
      · have hg : ¬∀ j : Fin r, j ≠ i → g j = h j := fun hg ↦
          hoff fun j hji ↦ (hf j hji).trans (hg j hji).symm
        simp [hg]
      · simp [hf]⟩

/-- Entry formula for `liftQPEAt`. -/
theorem liftQPEAt_apply (W : Matrix.unitaryGroup (V × V) ℂ) (τ r : ℕ) (i : Fin r)
    (p q : (V × V) × (Fin r → ZMod (2 ^ τ))) :
    (liftQPEAt W τ r i : Matrix _ _ ℂ) p q =
      if ∀ j : Fin r, j ≠ i → p.2 j = q.2 j then
        (qpeUnitary W τ : Matrix ((V × V) × ZMod (2 ^ τ)) ((V × V) × ZMod (2 ^ τ)) ℂ)
          (p.1, p.2 i) (q.1, q.2 i)
      else 0 := by
  rfl

/-- Prefix product of the first `k ≤ r` steps of the multi-register Algorithm 1 unitary. -/
noncomputable def alg1PrefixUnitary (P : MarkovChain V) (g v₀ : V) {r : ℕ}
    (s : Fin r → Set.Icc (0 : ℝ) 1) (τ : ℕ) :
    ∀ k : ℕ, k ≤ r → Matrix.unitaryGroup ((V × V) × (Fin r → ZMod (2 ^ τ))) ℂ
  | 0, _ => 1
  | k + 1, hk =>
      liftQPEAt (walkOperator (interpolatedChain P {g} (s ⟨k, hk⟩)) v₀) τ r ⟨k, hk⟩ *
        alg1PrefixUnitary P g v₀ s τ k (Nat.le_of_succ_le hk)

/-- **Full multi-register Algorithm 1 unitary** (`r` steps on `r` fresh `τ`-qubit phase registers,
`r * τ` total phase ancillas and `r * (2^τ - 1)` controlled-`W` calls). -/
noncomputable def alg1MultiRegUnitary (P : MarkovChain V) (g v₀ : V) {r : ℕ}
    (s : Fin r → Set.Icc (0 : ℝ) 1) (τ : ℕ) :
    Matrix.unitaryGroup ((V × V) × (Fin r → ZMod (2 ^ τ))) ℂ :=
  alg1PrefixUnitary P g v₀ s τ r le_rfl

/-- Post-selected intermediate-projection QPE chain (`main.tex:339–346`):
`Ψ ↦ qpeWalkProj (W(s_{k-1})) τ ⋯ qpeWalkProj (W(s_0)) τ Ψ`. -/
noncomputable def qpeChainProj (P : MarkovChain V) (g v₀ : V) {r : ℕ}
    (s : Fin r → Set.Icc (0 : ℝ) 1) (τ : ℕ) :
    ∀ k : ℕ, k ≤ r → EuclideanSpace ℂ (V × V) → EuclideanSpace ℂ (V × V)
  | 0, _, Ψ => Ψ
  | k + 1, hk, Ψ =>
      qpeWalkProj (walkOperator (interpolatedChain P {g} (s ⟨k, hk⟩)) v₀) τ
        (qpeChainProj P g v₀ s τ k (Nat.le_of_succ_le hk) Ψ)

/-- Suffix of `qpeChainProj` from step `k` to `r`:
`qpeWalkProj (W(s_{r-1})) τ ∘ ⋯ ∘ qpeWalkProj (W(s_k)) τ`. -/
noncomputable def qpeSuffixProj (P : MarkovChain V) (g v₀ : V) {r : ℕ}
    (s : Fin r → Set.Icc (0 : ℝ) 1) (τ : ℕ) (k : ℕ) :
    ∀ m : ℕ, m ≤ r → EuclideanSpace ℂ (V × V) → EuclideanSpace ℂ (V × V)
  | 0, _, Ψ => Ψ
  | m + 1, hm, Ψ =>
      if k ≤ m then
        qpeWalkProj (walkOperator (interpolatedChain P {g} (s ⟨m, hm⟩)) v₀) τ
          (qpeSuffixProj P g v₀ s τ k m (Nat.le_of_succ_le hm) Ψ)
      else Ψ

/-- `qpeSuffixProj` is a contraction. -/
theorem norm_qpeSuffixProj_le (P : MarkovChain V) (g v₀ : V) {r : ℕ}
    (s : Fin r → Set.Icc (0 : ℝ) 1) (τ k m : ℕ) (hm : m ≤ r) (Ψ : EuclideanSpace ℂ (V × V)) :
    ‖qpeSuffixProj P g v₀ s τ k m hm Ψ‖ ≤ ‖Ψ‖ := by
  induction m with
  | zero => exact le_rfl
  | succ m ih =>
    unfold qpeSuffixProj
    split_ifs
    · exact (norm_qpeWalkProj_le _ _ _).trans (ih (Nat.le_of_succ_le hm))
    · exact le_rfl

/-- `qpeSuffixProj` is additive. -/
theorem qpeSuffixProj_add (P : MarkovChain V) (g v₀ : V) {r : ℕ}
    (s : Fin r → Set.Icc (0 : ℝ) 1) (τ k m : ℕ) (hm : m ≤ r)
    (Ψ Φ : EuclideanSpace ℂ (V × V)) :
    qpeSuffixProj P g v₀ s τ k m hm (Ψ + Φ) =
      qpeSuffixProj P g v₀ s τ k m hm Ψ + qpeSuffixProj P g v₀ s τ k m hm Φ := by
  induction m with
  | zero => rfl
  | succ m ih =>
    unfold qpeSuffixProj
    split_ifs
    · rw [ih (Nat.le_of_succ_le hm), qpeWalkProj_add]
    · rfl

/-- `qpeSuffixProj` is homogeneous. -/
theorem qpeSuffixProj_smul (P : MarkovChain V) (g v₀ : V) {r : ℕ}
    (s : Fin r → Set.Icc (0 : ℝ) 1) (τ k m : ℕ) (hm : m ≤ r)
    (c : ℂ) (Ψ : EuclideanSpace ℂ (V × V)) :
    qpeSuffixProj P g v₀ s τ k m hm (c • Ψ) = c • qpeSuffixProj P g v₀ s τ k m hm Ψ := by
  induction m with
  | zero => rfl
  | succ m ih =>
    unfold qpeSuffixProj
    split_ifs
    · rw [ih (Nat.le_of_succ_le hm), qpeWalkProj_smul]
    · rfl

/-- Splitting `qpeSuffixProj` at step `k < m`. -/
theorem qpeSuffixProj_split (P : MarkovChain V) (g v₀ : V) {r : ℕ}
    (s : Fin r → Set.Icc (0 : ℝ) 1) (τ k m : ℕ) (hk : k < m) (hm : m ≤ r)
    (Ψ : EuclideanSpace ℂ (V × V)) :
    qpeSuffixProj P g v₀ s τ k m hm Ψ =
      qpeSuffixProj P g v₀ s τ (k + 1) m hm
        (qpeWalkProj (walkOperator (interpolatedChain P {g} (s ⟨k, lt_of_lt_of_le hk hm⟩)) v₀) τ
          Ψ) := by
  induction m with
  | zero => omega
  | succ m ih =>
    unfold qpeSuffixProj
    by_cases hkm : k = m
    · subst hkm
      simp only [le_refl, ↓reduceIte, show ¬(k + 1 ≤ k) by omega]
      congr 1
      cases k with
      | zero => rfl
      | succ k' =>
        unfold qpeSuffixProj
        simp [show ¬(k' + 1 ≤ k') by omega]
    · have hklt : k < m := by omega
      have hk1 : k + 1 ≤ m := by omega
      simp only [hklt.le, hk1, ↓reduceIte]
      rw [ih hklt (Nat.le_of_succ_le hm)]

/-- `qpeSuffixProj` starting at `m = k` is the identity. -/
theorem qpeSuffixProj_self (P : MarkovChain V) (g v₀ : V) {r : ℕ}
    (s : Fin r → Set.Icc (0 : ℝ) 1) (τ k : ℕ) (hk : k ≤ r) (Ψ : EuclideanSpace ℂ (V × V)) :
    qpeSuffixProj P g v₀ s τ k k hk Ψ = Ψ := by
  cases k with
  | zero => rfl
  | succ k' =>
    unfold qpeSuffixProj
    simp [show ¬(k' + 1 ≤ k') by omega]

/-- `qpeSuffixProj` starting from `0` equals `qpeChainProj`. -/
theorem qpeSuffixProj_zero_eq_chain (P : MarkovChain V) (g v₀ : V) {r : ℕ}
    (s : Fin r → Set.Icc (0 : ℝ) 1) (τ m : ℕ) (hm : m ≤ r) (Ψ : EuclideanSpace ℂ (V × V)) :
    qpeSuffixProj P g v₀ s τ 0 m hm Ψ = qpeChainProj P g v₀ s τ m hm Ψ := by
  induction m with
  | zero => rfl
  | succ m ih =>
    unfold qpeSuffixProj qpeChainProj
    simp only [Nat.zero_le, ↓reduceIte]
    rw [ih (Nat.le_of_succ_le hm)]

/-- Inductive helper establishing both the untouched-register invariant and the `0^{rτ}` slice
equality for `alg1PrefixUnitary`. -/
private theorem extractAncilla_alg1PrefixUnitary_aux (P : MarkovChain V) (g v₀ : V) {r : ℕ}
    (s : Fin r → Set.Icc (0 : ℝ) 1) (τ k : ℕ) (hk : k ≤ r) (Ψ₀ : EuclideanSpace ℂ (V × V)) :
    (∀ x f, (∃ j : Fin r, k ≤ j.1 ∧ f j ≠ 0) →
      (applyMatrix (alg1PrefixUnitary P g v₀ s τ k hk : Matrix _ _ ℂ)
        (prodState Ψ₀ (ket (0 : Fin r → ZMod (2 ^ τ))))).ofLp (x, f) = 0) ∧
      extractAncilla (0 : Fin r → ZMod (2 ^ τ))
          (applyMatrix (alg1PrefixUnitary P g v₀ s τ k hk : Matrix _ _ ℂ)
            (prodState Ψ₀ (ket (0 : Fin r → ZMod (2 ^ τ))))) =
        qpeChainProj P g v₀ s τ k hk Ψ₀ := by
  induction k with
  | zero =>
    constructor
    · intro x f ⟨j, _, hfj⟩
      simp only [alg1PrefixUnitary, OneMemClass.coe_one, applyMatrix_one, prodState_apply,
        ket_apply]
      have hf0 : f ≠ 0 := fun h ↦ hfj (by simp [h])
      simp [hf0]
    · simp only [alg1PrefixUnitary, OneMemClass.coe_one, applyMatrix_one, qpeChainProj]
      rw [extractAncilla_prodState, ket_apply]
      simp only [↓reduceIte, one_smul]
  | succ k ih =>
    obtain ⟨hsupp, hextr⟩ := ih (Nat.le_of_succ_le hk)
    set Φ := applyMatrix (alg1PrefixUnitary P g v₀ s τ k (Nat.le_of_succ_le hk) : Matrix _ _ ℂ)
      (prodState Ψ₀ (ket (0 : Fin r → ZMod (2 ^ τ))))
    set W := walkOperator (interpolatedChain P {g} (s ⟨k, hk⟩)) v₀
    have hstep : applyMatrix (alg1PrefixUnitary P g v₀ s τ (k + 1) hk : Matrix _ _ ℂ)
        (prodState Ψ₀ (ket (0 : Fin r → ZMod (2 ^ τ)))) =
        applyMatrix (liftQPEAt W τ r ⟨k, hk⟩ : Matrix _ _ ℂ) Φ := by
      simp only [alg1PrefixUnitary, Submonoid.coe_mul, applyMatrix_mul]
      rfl
    rw [hstep]
    constructor
    · intro x f ⟨j, hjk, hfj⟩
      rw [applyMatrix_apply, Matrix.mulVec, dotProduct]
      refine Finset.sum_eq_zero fun ⟨y, h⟩ _ ↦ ?_
      rw [liftQPEAt_apply]
      by_cases hoff : ∀ j' : Fin r, j' ≠ ⟨k, hk⟩ → f j' = h j'
      · have hjne : j ≠ ⟨k, hk⟩ := fun heq ↦ by
          have hv : j.1 = k := congrArg Fin.val heq
          omega
        have hhj : h j ≠ 0 := by rwa [← hoff j hjne]
        rw [hsupp y h ⟨j, by omega, hhj⟩, mul_zero]
      · simp [hoff]
    · ext x
      rw [extractAncilla_apply, applyMatrix_apply, Matrix.mulVec, dotProduct, qpeChainProj,
        ← hextr, qpeWalkProj_apply, applyMatrix_apply, Matrix.mulVec, dotProduct]
      conv_lhs => rw [Fintype.sum_prod_type]
      conv_rhs => rw [Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun y _ ↦ ?_
      have hterm : ∀ h : Fin r → ZMod (2 ^ τ),
          (liftQPEAt W τ r ⟨k, hk⟩ : Matrix ((V × V) × (Fin r → ZMod (2 ^ τ)))
              ((V × V) × (Fin r → ZMod (2 ^ τ))) ℂ)
              (x, (0 : Fin r → ZMod (2 ^ τ))) (y, h) * Φ.ofLp (y, h) =
          if h = 0 then
            (qpeUnitary W τ : Matrix ((V × V) × ZMod (2 ^ τ)) ((V × V) × ZMod (2 ^ τ)) ℂ)
              (x, 0) (y, 0) * Φ.ofLp (y, 0)
          else 0 := by
        intro h
        by_cases hh0 : h = 0
        · subst hh0
          simp [liftQPEAt_apply]
        · simp only [hh0, ↓reduceIte, liftQPEAt_apply]
          by_cases hoff : ∀ j : Fin r, j ≠ ⟨k, hk⟩ → (0 : Fin r → ZMod (2 ^ τ)) j = h j
          · have hhk : h ⟨k, hk⟩ ≠ 0 := by
              intro h0
              apply hh0
              ext j
              by_cases hjk : j = ⟨k, hk⟩
              · subst hjk; exact h0
              · exact (hoff j hjk).symm
            rw [hsupp y h ⟨⟨k, hk⟩, le_rfl, hhk⟩, mul_zero]
          · simp only [hoff, ↓reduceIte, zero_mul]
      have hlhs : ∑ h : Fin r → ZMod (2 ^ τ),
          (liftQPEAt W τ r ⟨k, hk⟩ : Matrix ((V × V) × (Fin r → ZMod (2 ^ τ)))
              ((V × V) × (Fin r → ZMod (2 ^ τ))) ℂ)
              (x, (0 : Fin r → ZMod (2 ^ τ))) (y, h) * Φ.ofLp (y, h) =
          (qpeUnitary W τ : Matrix ((V × V) × ZMod (2 ^ τ)) ((V × V) × ZMod (2 ^ τ)) ℂ)
            (x, 0) (y, 0) * Φ.ofLp (y, 0) := by
        simp_rw [hterm]
        rw [Finset.sum_ite_eq']
        simp only [Finset.mem_univ, ↓reduceIte]
      have hrhs : ∑ c : ZMod (2 ^ τ),
          (qpeUnitary W τ : Matrix ((V × V) × ZMod (2 ^ τ)) ((V × V) × ZMod (2 ^ τ)) ℂ)
              (x, 0) (y, c) *
            (prodState (extractAncilla 0 Φ) (ket (0 : ZMod (2 ^ τ)))).ofLp (y, c) =
          (qpeUnitary W τ : Matrix ((V × V) × ZMod (2 ^ τ)) ((V × V) × ZMod (2 ^ τ)) ℂ)
            (x, 0) (y, 0) * Φ.ofLp (y, 0) := by
        have hterm2 : ∀ c : ZMod (2 ^ τ),
            (qpeUnitary W τ : Matrix ((V × V) × ZMod (2 ^ τ)) ((V × V) × ZMod (2 ^ τ)) ℂ)
                (x, 0) (y, c) *
              (prodState (extractAncilla 0 Φ) (ket (0 : ZMod (2 ^ τ)))).ofLp (y, c) =
            if c = 0 then
              (qpeUnitary W τ : Matrix ((V × V) × ZMod (2 ^ τ)) ((V × V) × ZMod (2 ^ τ)) ℂ)
                (x, 0) (y, 0) * Φ.ofLp (y, 0)
            else 0 := by
          intro c
          rw [prodState_apply, extractAncilla_apply, ket_apply]
          by_cases hc : c = 0
          · subst hc; simp
          · simp [hc]
        simp_rw [hterm2]
        rw [Finset.sum_ite_eq']
        simp only [Finset.mem_univ, ↓reduceIte]
      exact hlhs.trans hrhs.symm

/-- Exact equivalence between the all-zero phase-register slice of `alg1PrefixUnitary` and the
post-selected chain `qpeChainProj`. -/
theorem extractAncilla_alg1PrefixUnitary (P : MarkovChain V) (g v₀ : V) {r : ℕ}
    (s : Fin r → Set.Icc (0 : ℝ) 1) (τ k : ℕ) (hk : k ≤ r) (Ψ₀ : EuclideanSpace ℂ (V × V)) :
    extractAncilla (0 : Fin r → ZMod (2 ^ τ))
        (applyMatrix (alg1PrefixUnitary P g v₀ s τ k hk : Matrix _ _ ℂ)
          (prodState Ψ₀ (ket (0 : Fin r → ZMod (2 ^ τ))))) =
      qpeChainProj P g v₀ s τ k hk Ψ₀ :=
  (extractAncilla_alg1PrefixUnitary_aux P g v₀ s τ k hk Ψ₀).2

/-- **Core lower bound (Eq. (3), `main.tex:339–346`)**:
For any state `Ψ_out = alg1MultiRegUnitary P g v₀ s τ (Ψ₀ ⊗ |0^{rτ}⟩)`, the `Reg_1 = |g⟩`
measurement probability is at least `‖projFirst g (qpeChainProj P g v₀ s τ r le_rfl Ψ₀)‖^2`. -/
theorem norm_projFirst_qpeChainProj_le_alg1 (P : MarkovChain V) (g v₀ : V) {r : ℕ}
    (s : Fin r → Set.Icc (0 : ℝ) 1) (τ : ℕ) (Ψ₀ : EuclideanSpace ℂ (V × V)) :
    ‖projFirst g (qpeChainProj P g v₀ s τ r le_rfl Ψ₀)‖ ^ 2 ≤
      measureProb
        (applyMatrix (alg1MultiRegUnitary P g v₀ s τ : Matrix _ _ ℂ)
          (prodState Ψ₀ (ket (0 : Fin r → ZMod (2 ^ τ)))))
        (Finset.univ.filter fun p : (V × V) × (Fin r → ZMod (2 ^ τ)) ↦ p.1.1 = g) := by
  set Ψ_out := applyMatrix (alg1MultiRegUnitary P g v₀ s τ : Matrix _ _ ℂ)
    (prodState Ψ₀ (ket (0 : Fin r → ZMod (2 ^ τ))))
  have hextr := extractAncilla_alg1PrefixUnitary P g v₀ s τ r le_rfl Ψ₀
  rw [← hextr, norm_projFirst_sq_eq_measureProb, measureProb, measureProb]
  rw [Finset.sum_filter, Finset.sum_filter]
  conv_rhs => rw [Fintype.sum_prod_type]
  refine Finset.sum_le_sum fun p _ ↦ ?_
  by_cases hp : p.1 = g
  · simp only [hp, ↓reduceIte, extractAncilla_apply]
    exact Finset.single_le_sum (f := fun f : Fin r → ZMod (2 ^ τ) ↦ ‖Ψ_out.ofLp (p, f)‖ ^ 2)
      (fun f _ ↦ sq_nonneg ‖Ψ_out.ofLp (p, f)‖) (Finset.mem_univ (0 : Fin r → ZMod (2 ^ τ)))
  · simp [hp]

end MultiRegAlgorithm1

/-! ## Theorem 1: Generalized interpolated QPE search (`main.tex:283–482`) -/

section Theorem1

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Helper: every `1`-eigenvector of `D(P)` for an irreducible reversible Markov chain `P` is a
scalar multiple of `|π⟩`. -/
theorem discEigenvector_eq_smul_quantumStationary {P : MarkovChain V} {π : PMF V}
    (hirr : IsIrreducible P) (hrev : P.IsReversible π) {k : V} (h1 : discEigenvalue P k = 1) :
    ∃ c : ℂ, discEigenvector P k = c • quantumStationary π := by
  have hπ_pos : ∀ y : V, 0 < (π y).toReal := hirr.stationary_pos hrev.isStationary
  let v := (discriminantMatrix_isHermitian P).eigenvectorBasis k
  let f : V → ℝ := fun y ↦ v.ofLp y / Real.sqrt (π y).toReal
  have hquad_eq : ∑ x : V, (π x).toReal * f x ^ 2 = ∑ x : V, (π x).toReal * f x * P.stepOp f x := by
    have hvar : ∑ x : V, (π x).toReal * f x ^ 2 = ∑ x : V, v.ofLp x ^ 2 := by
      refine Finset.sum_congr rfl fun x _ ↦ ?_
      dsimp [f]; rw [div_pow, Real.sq_sqrt (hπ_pos x).le]; field_simp [(hπ_pos x).ne']
    have hquad : ∑ x : V, (π x).toReal * f x * P.stepOp f x = ∑ x : V, v.ofLp x ^ 2 := by
      have hstep : ∀ x : V, (π x).toReal * f x * P.stepOp f x =
          v.ofLp x * (discriminantMatrix P *ᵥ v.ofLp) x := by
        intro x
        rw [MarkovChain.stepOp_apply, Matrix.mulVec, dotProduct, Finset.mul_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun y _ ↦ ?_
        have hsqx : 0 < Real.sqrt (π x).toReal := Real.sqrt_pos.mpr (hπ_pos x)
        have hsqy : 0 < Real.sqrt (π y).toReal := Real.sqrt_pos.mpr (hπ_pos y)
        have hmul := discriminantMatrix_mul_sqrt_eq hrev x y
        have hfx : (π x).toReal * f x = Real.sqrt (π x).toReal * v.ofLp x := by
          dsimp [f]
          calc (π x).toReal * (v.ofLp x / Real.sqrt (π x).toReal)
              = (Real.sqrt (π x).toReal * Real.sqrt (π x).toReal) *
                  (v.ofLp x / Real.sqrt (π x).toReal) := by
                rw [Real.mul_self_sqrt (hπ_pos x).le]
            _ = Real.sqrt (π x).toReal * v.ofLp x := by field_simp [hsqx.ne']
        rw [hfx]; dsimp [f]
        calc Real.sqrt (π x).toReal * v.ofLp x *
                ((P x y).toReal * (v.ofLp y / Real.sqrt (π y).toReal))
            = v.ofLp x * ((Real.sqrt (π x).toReal * (P x y).toReal) /
                Real.sqrt (π y).toReal) * v.ofLp y := by ring
          _ = v.ofLp x * ((discriminantMatrix P x y * Real.sqrt (π y).toReal) /
                Real.sqrt (π y).toReal) * v.ofLp y := by rw [← hmul]
          _ = v.ofLp x * (discriminantMatrix P x y * v.ofLp y) := by field_simp [hsqy.ne']
      simp_rw [hstep]
      refine Finset.sum_congr rfl fun x _ ↦ ?_
      have hx := congrFun (discriminantMatrix_mulVec_eigenvectorBasis P k) x
      rw [Pi.smul_apply, smul_eq_mul, h1, one_mul] at hx
      rw [hx, sq]
    rw [hvar, hquad]
  have hstep_eq : ∀ x y : V, 0 < (P x y).toReal → f x = f y := by
    intro x y hxy
    have hnn : ∀ p : V × V, 0 ≤ (π p.1).toReal * (P p.1 p.2).toReal * (f p.1 - f p.2) ^ 2 :=
      fun p ↦ mul_nonneg (mul_nonneg (hπ_pos p.1).le ENNReal.toReal_nonneg) (sq_nonneg _)
    have hsum0 : ∑ p : V × V, (π p.1).toReal * (P p.1 p.2).toReal * (f p.1 - f p.2) ^ 2 = 0 := by
      rw [Fintype.sum_prod_type]
      dsimp only
      have hexp : ∑ a : V, ∑ b : V, (π a).toReal * (P a b).toReal * (f a - f b) ^ 2 =
          (∑ a : V, ∑ b : V, (π a).toReal * (P a b).toReal * f a ^ 2) +
          (∑ a : V, ∑ b : V, (π a).toReal * (P a b).toReal * f b ^ 2) -
          2 * ∑ a : V, ∑ b : V, (π a).toReal * (P a b).toReal * (f a * f b) := by
        simp_rw [show ∀ a b : V, (π a).toReal * (P a b).toReal * (f a - f b) ^ 2 =
            (π a).toReal * (P a b).toReal * f a ^ 2 + (π a).toReal * (P a b).toReal * f b ^ 2 -
              2 * ((π a).toReal * (P a b).toReal * (f a * f b)) from fun _ _ ↦ by ring]
        simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.mul_sum]
      have hs1 : ∑ a : V, ∑ b : V, (π a).toReal * (P a b).toReal * f a ^ 2 =
          ∑ a : V, (π a).toReal * f a ^ 2 := by
        refine Finset.sum_congr rfl fun a _ ↦ ?_
        have h : ∑ b : V, (π a).toReal * (P a b).toReal * f a ^ 2 =
            (π a).toReal * f a ^ 2 * ∑ b : V, (P a b).toReal := by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun b _ ↦ by ring
        rw [h, Cslib.Probability.PMF.sum_toReal (P a), mul_one]
      have hs2 : ∑ a : V, ∑ b : V, (π a).toReal * (P a b).toReal * f b ^ 2 =
          ∑ b : V, (π b).toReal * f b ^ 2 := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun b _ ↦ ?_
        have hrev_t : ∀ a : V, (π a).toReal * (P a b).toReal = (π b).toReal * (P b a).toReal := by
          intro a
          have h := congrArg ENNReal.toReal (hrev a b)
          rwa [ENNReal.toReal_mul, ENNReal.toReal_mul] at h
        simp_rw [hrev_t]
        have h : ∑ a : V, (π b).toReal * (P b a).toReal * f b ^ 2 =
            (π b).toReal * f b ^ 2 * ∑ a : V, (P b a).toReal := by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun a _ ↦ by ring
        rw [h, Cslib.Probability.PMF.sum_toReal (P b), mul_one]
      have hs3 : ∑ a : V, ∑ b : V, (π a).toReal * (P a b).toReal * (f a * f b) =
          ∑ a : V, (π a).toReal * f a * P.stepOp f a := by
        refine Finset.sum_congr rfl fun a _ ↦ ?_
        rw [MarkovChain.stepOp_apply, Finset.mul_sum]
        refine Finset.sum_congr rfl fun b _ ↦ by ring
      rw [hexp, hs1, hs2, hs3, hquad_eq]
      ring
    have h0 := (Finset.sum_eq_zero_iff_of_nonneg fun p _ ↦ hnn p).mp hsum0 (x, y)
      (Finset.mem_univ _)
    have hpos_coeff : 0 < (π x).toReal * (P x y).toReal := mul_pos (hπ_pos x) hxy
    have hsq0 : (f x - f y) ^ 2 = 0 := (mul_eq_zero.mp h0).resolve_left hpos_coeff.ne'
    linarith [sq_eq_zero_iff.mp hsq0]
  have hreach_eq : ∀ a b : V, Relation.ReflTransGen (fun u w ↦ P u w ≠ 0) a b → f a = f b := by
    intro a b hreach
    induction hreach with
    | refl => rfl
    | @tail u w _ hstep ih =>
      have hpos_s : 0 < (P u w).toReal := ENNReal.toReal_pos hstep ((P u).apply_ne_top w)
      exact ih.trans (hstep_eq u w hpos_s)
  refine ⟨(f k : ℂ), ?_⟩
  ext y
  rw [discEigenvector_apply, PiLp.smul_apply, smul_eq_mul, quantumStationary_apply]
  have hsqy : Real.sqrt (π y).toReal ≠ 0 := (Real.sqrt_pos.mpr (hπ_pos y)).ne'
  have hy := hreach_eq k y (hirr.reachable k y)
  have hreal : v.ofLp y = f k * Real.sqrt (π y).toReal := by
    rw [hy]; dsimp [f]; rw [div_mul_cancel₀ _ hsqy]
  exact_mod_cast hreal

/-- **General `r`-step QPE error telescopic bound (`main.tex:340–457`)**:
Given any increasing angle schedule `θ : ℕ → ℝ` with `0 ≤ θ 0 ≤ θ 1 ≤ ⋯ ≤ θ r < π/2`,
`θ (r + 1) = π/2`, parameters `s : Fin r → Set.Icc 0 1` realizing `interpAngle π g (s i) =
θ (i + 1)` with `s_i < 1`, and initial state `ψ₀ = cos(θ 0)|π̄⟩ + sin(θ 0)|g⟩`, the projected
chain `qpeChainProj` satisfies
`‖projFirst g (qpeChainProj ... (ψ₀ ⊗ |v₀⟩))‖ ≥ ∏ cos(θ(i+1) - θ(i)) - r π √(HT/2) / 2^τ`. -/
theorem norm_projFirst_qpeChainProj_ge [Nontrivial V]
    {P : MarkovChain V} {π : PMF V}
    (hirr : IsIrreducible P) (hrev : P.IsReversible π) (hpsd : IsPositiveSemidefinite P π)
    (g v₀ : V) (r : ℕ) (s : Fin r → Set.Icc (0 : ℝ) 1) (θ : ℕ → ℝ)
    (hs_lt : ∀ i : Fin r, (s i).1 < 1)
    (hθ_0 : 0 ≤ θ 0)
    (hθ_0_le : θ 0 ≤ Real.pi / 2)
    (hθ_mono : ∀ i : Fin r, θ i.1 ≤ θ (i.1 + 1))
    (hθ_pos : ∀ i : Fin r, 0 < θ (i.1 + 1))
    (hθ_lt : ∀ i : Fin r, θ (i.1 + 1) < Real.pi / 2)
    (hθ_last : θ (r + 1) = Real.pi / 2)
    (hθ_match : ∀ i : Fin r, interpAngle π g (s i) = θ (i.1 + 1))
    (τ : ℕ) :
    (∏ i : Fin (r + 1), Real.cos (θ (i.1 + 1) - θ i.1)) -
        (r : ℝ) * (Real.pi / ((2 ^ τ : ℕ) : ℝ) * Real.sqrt (maxHittingTime P π / 2)) ≤
      ‖projFirst g (qpeChainProj P g v₀ s τ r le_rfl
        (prodState ((Real.cos (θ 0) : ℂ) • unmarkedStationary π g +
          (Real.sin (θ 0) : ℂ) • ket g) (ket v₀)))‖ := by
  have hgpos : 0 < (π g).toReal := hirr.stationary_pos hrev.isStationary g
  have hglt : (π g).toReal < 1 := hirr.stationary_lt_one hrev.isStationary g
  let st : ℕ → EuclideanSpace ℂ V := fun j ↦
    (Real.cos (θ j) : ℂ) • unmarkedStationary π g + (Real.sin (θ j) : ℂ) • ket g
  have hst_eq : ∀ i : Fin r,
      ∃ hpos : 0 < interpNorm π {g} (s i),
        st (i.1 + 1) = quantumStationary (interpolatedStationary π {g} (s i) hpos) := by
    intro i
    have hpos : 0 < interpNorm π {g} (s i) := interpNorm_pos (Or.inl (hs_lt i))
    refine ⟨hpos, ?_⟩
    rw [quantumStationary_interpolated_eq_cos_sin hgpos hglt (s i) hpos, hθ_match i]
  have herr_step : ∀ i : Fin r,
      ‖qpeWalkProj (walkOperator (interpolatedChain P {g} (s i)) v₀) τ
          (prodState (st i.1 - (Real.cos (θ (i.1 + 1) - θ i.1) : ℂ) • st (i.1 + 1)) (ket v₀))‖ ≤
        Real.pi / ((2 ^ τ : ℕ) : ℝ) * Real.sqrt (maxHittingTime P π / 2) := by
    intro i
    set Ps := interpolatedChain P {g} (s i)
    obtain ⟨hpos, hst_i⟩ := hst_eq i
    set πs := interpolatedStationary π {g} (s i) hpos
    have hirrs : IsIrreducible Ps := hirr.interpolatedChain {g} (hs_lt i)
    have hrevs : Ps.IsReversible πs := isReversible_interpolatedChain hrev {g} (s i) hpos
    have hπs_pos : ∀ x : V, 0 < (πs x).toReal := hirrs.stationary_pos hrevs.isStationary
    have hpsds : IsPositiveSemidefinite Ps πs :=
      isPositiveSemidefinite_interpolatedChain hpsd {g} (s i) hpos
    set w := st i.1 - (Real.cos (θ (i.1 + 1) - θ i.1) : ℂ) • st (i.1 + 1)
    have hD_herm : ((discriminantMatrix Ps).map Complex.ofReal)ᴴ =
        (discriminantMatrix Ps).map Complex.ofReal := by
      ext x y
      simp only [Matrix.conjTranspose_apply, Matrix.map_apply, Complex.star_def,
        Complex.conj_ofReal, discriminantMatrix_apply, mul_comm]
    have horth_lt : ∀ k : V, discEigenvalue Ps k < 1 →
        inner ℂ (discEigenvector Ps k) (st (i.1 + 1)) = 0 := by
      intro k hlt
      rw [hst_i]
      have h1 : inner ℂ (discEigenvector Ps k)
          (applyMatrix ((discriminantMatrix Ps).map Complex.ofReal) (quantumStationary πs)) =
          inner ℂ (discEigenvector Ps k) (quantumStationary πs) := by
        congr 1; ext x; rw [applyMatrix_apply]
        exact congrFun (discriminantMatrix_complex_mulVec_quantumStationary hrevs) x
      rw [inner_applyMatrix, hD_herm, applyMatrix_discriminant_eigenvector,
        inner_smul_left, Complex.conj_ofReal] at h1
      have hdiff : ((discEigenvalue Ps k - 1 : ℝ) : ℂ) *
          inner ℂ (discEigenvector Ps k) (quantumStationary πs) = 0 := by
        push_cast; linear_combination h1
      exact (mul_eq_zero.mp hdiff).resolve_left
        (Complex.ofReal_ne_zero.mpr (sub_ne_zero.mpr hlt.ne))
    have hw_zero_one : ∀ k : V, ¬(discEigenvalue Ps k < 1) →
        inner ℂ (discEigenvector Ps k) w = 0 := by
      intro k hnot
      have h1 : discEigenvalue Ps k = 1 :=
        le_antisymm (abs_le.mp (abs_discEigenvalue_le_one Ps k)).2 (le_of_not_gt hnot)
      obtain ⟨c, hc⟩ := discEigenvector_eq_smul_quantumStationary hirrs hrevs h1
      rw [hc, ← hst_i, inner_smul_left]
      have horth_w : inner ℂ (st (i.1 + 1)) w = 0 := by
        dsimp [w]
        rw [inner_sub_right, ← Complex.coe_smul, inner_smul_right]
        dsimp [st]
        simp only [← Complex.coe_smul]
        rw [inner_angleState hglt, inner_angleState hglt, sub_self, Real.cos_zero,
          Complex.ofReal_one, mul_one, ← Real.cos_neg, neg_sub, sub_self]
      rw [horth_w, mul_zero]
    have hw_decomp : prodState w (ket v₀) =
        ∑ k ∈ Finset.univ.filter (fun k : V ↦ discEigenvalue Ps k < 1),
          inner ℂ (discEigenvector Ps k) (st i.1) •
            prodState (discEigenvector Ps k) (ket v₀) := by
      have hexp := eq_sum_inner_discEigenvector Ps w
      have hfilt : w = ∑ k ∈ Finset.univ.filter (fun k : V ↦ discEigenvalue Ps k < 1),
          inner ℂ (discEigenvector Ps k) (st i.1) • discEigenvector Ps k := by
        rw [hexp, Finset.sum_filter]
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        by_cases hlt : discEigenvalue Ps k < 1
        · simp only [hlt, ↓reduceIte]
          congr 1
          dsimp [w]
          rw [inner_sub_right, ← Complex.coe_smul, inner_smul_right, horth_lt k hlt, mul_zero,
            sub_zero]
        · simp only [hlt, ↓reduceIte, hw_zero_one k hlt, zero_smul]
      conv_lhs => rw [hfilt]
      ext ⟨x, y⟩
      simp only [prodState_apply, WithLp.ofLp_sum, Finset.sum_apply, PiLp.smul_apply,
        smul_eq_mul, Finset.sum_mul]
      refine Finset.sum_congr rfl fun k _ ↦ by ring
    rw [hw_decomp]
    have hsq : ‖qpeWalkProj (walkOperator Ps v₀) τ
        (∑ k ∈ Finset.univ.filter (fun k : V ↦ discEigenvalue Ps k < 1),
          inner ℂ (discEigenvector Ps k) (st i.1) •
            prodState (discEigenvector Ps k) (ket v₀))‖ ^ 2 ≤
        (Real.pi / ((2 ^ τ : ℕ) : ℝ) * Real.sqrt (maxHittingTime P π / 2)) ^ 2 := by
      rw [norm_sq_qpeWalkProj_nonfixed hrevs hπs_pos hpsds v₀ τ]
      have hterm_le : ∀ k ∈ Finset.univ.filter (fun k : V ↦ discEigenvalue Ps k < 1),
          ‖inner ℂ (discEigenvector Ps k) (st i.1)‖ ^ 2 *
              ‖qpeAmp τ (discEigenphase Ps k)‖ ^ 2 ≤
            (Real.pi ^ 2 / ((2 ^ τ : ℕ) : ℝ) ^ 2) *
              (‖inner ℂ (discEigenvector Ps k) (unmarkedStationary π g)‖ ^ 2 /
                discEigenphase Ps k ^ 2) := by
        intro k hk
        have hlt : discEigenvalue Ps k < 1 := (Finset.mem_filter.mp hk).2
        have hθ_i0 : 0 ≤ θ i.1 := by
          rcases i with ⟨idx, hidx⟩
          cases idx with
          | zero => exact hθ_0
          | succ m => exact (hθ_pos ⟨m, Nat.lt_of_succ_lt hidx⟩).le
        have hβ_le : ‖inner ℂ (discEigenvector Ps k) (st i.1)‖ ≤
            ‖inner ℂ (discEigenvector Ps k) (unmarkedStationary π g)‖ :=
          norm_inner_ortho_angle_le hθ_i0 (hθ_mono i) (hθ_pos i) (hθ_lt i).le (horth_lt k hlt)
        have hβ_sq : ‖inner ℂ (discEigenvector Ps k) (st i.1)‖ ^ 2 ≤
            ‖inner ℂ (discEigenvector Ps k) (unmarkedStationary π g)‖ ^ 2 :=
          pow_le_pow_left₀ (norm_nonneg _) hβ_le 2
        have hφ_mem := discEigenphase_mem_Icc hrevs hπs_pos hpsds k
        have hφ_pos : 0 < discEigenphase Ps k := by
          refine lt_of_le_of_ne hφ_mem.1 ?_
          intro h0
          have hcos := cos_discEigenphase Ps k
          rw [← h0, Real.cos_zero] at hcos
          linarith
        have hφ_abs_pos : 0 < |discEigenphase Ps k| := by rwa [abs_of_pos hφ_pos]
        have hφ_abs_le : |discEigenphase Ps k| ≤ Real.pi := by
          rw [abs_of_pos hφ_pos]; linarith [hφ_mem.2, Real.pi_pos]
        have hqpe_le := norm_qpeAmp_sq_le τ hφ_abs_pos hφ_abs_le
        calc ‖inner ℂ (discEigenvector Ps k) (st i.1)‖ ^ 2 *
              ‖qpeAmp τ (discEigenphase Ps k)‖ ^ 2
            ≤ ‖inner ℂ (discEigenvector Ps k) (unmarkedStationary π g)‖ ^ 2 *
                (Real.pi ^ 2 / (((2 ^ τ : ℕ) : ℝ) ^ 2 * discEigenphase Ps k ^ 2)) :=
              mul_le_mul hβ_sq hqpe_le (sq_nonneg _) (sq_nonneg _)
          _ = (Real.pi ^ 2 / ((2 ^ τ : ℕ) : ℝ) ^ 2) *
                (‖inner ℂ (discEigenvector Ps k) (unmarkedStationary π g)‖ ^ 2 /
                  discEigenphase Ps k ^ 2) := by ring
      calc ∑ k ∈ Finset.univ.filter (fun k : V ↦ discEigenvalue Ps k < 1),
              ‖inner ℂ (discEigenvector Ps k) (st i.1)‖ ^ 2 *
                ‖qpeAmp τ (discEigenphase Ps k)‖ ^ 2
          ≤ ∑ k ∈ Finset.univ.filter (fun k : V ↦ discEigenvalue Ps k < 1),
              (Real.pi ^ 2 / ((2 ^ τ : ℕ) : ℝ) ^ 2) *
                (‖inner ℂ (discEigenvector Ps k) (unmarkedStationary π g)‖ ^ 2 /
                  discEigenphase Ps k ^ 2) := Finset.sum_le_sum hterm_le
        _ = (Real.pi ^ 2 / ((2 ^ τ : ℕ) : ℝ) ^ 2) *
              ∑ k ∈ Finset.univ.filter (fun k : V ↦ discEigenvalue Ps k < 1),
                ‖inner ℂ (discEigenvector Ps k) (unmarkedStationary π g)‖ ^ 2 /
                  discEigenphase Ps k ^ 2 := (Finset.mul_sum _ _ _).symm
        _ ≤ (Real.pi ^ 2 / ((2 ^ τ : ℕ) : ℝ) ^ 2) * (interpHittingTime P π g (s i) / 2) := by
              refine mul_le_mul_of_nonneg_left ?_ (by positivity)
              linarith [two_mul_sum_div_eigenphase_sq_le_interpHittingTime P π g (s i)]
        _ ≤ (Real.pi ^ 2 / ((2 ^ τ : ℕ) : ℝ) ^ 2) * (maxHittingTime P π / 2) := by
              refine mul_le_mul_of_nonneg_left ?_ (by positivity)
              linarith [interpHittingTime_le_maxHittingTime hirr hrev g (s i)]
        _ = (Real.pi / ((2 ^ τ : ℕ) : ℝ) * Real.sqrt (maxHittingTime P π / 2)) ^ 2 := by
              rw [mul_pow, div_pow, Real.sq_sqrt (by linarith [one_le_maxHittingTime hirr hrev])]
    have hnn : 0 ≤ Real.pi / ((2 ^ τ : ℕ) : ℝ) * Real.sqrt (maxHittingTime P π / 2) := by
      positivity
    nlinarith [norm_nonneg (qpeWalkProj (walkOperator Ps v₀) τ
      (∑ k ∈ Finset.univ.filter (fun k : V ↦ discEigenvalue Ps k < 1),
        inner ℂ (discEigenvector Ps k) (st i.1) •
          prodState (discEigenvector Ps k) (ket v₀)))]
  set E : ℝ := Real.pi / ((2 ^ τ : ℕ) : ℝ) * Real.sqrt (maxHittingTime P π / 2)
  have hcos_nn : ∀ i : Fin (r + 1), 0 ≤ Real.cos (θ (i.1 + 1) - θ i.1) := by
    intro ⟨j, hj⟩
    have hj_le : θ j ≤ θ (j + 1) := by
      by_cases hjr : j < r
      · exact hθ_mono ⟨j, hjr⟩
      · have heq : j = r := by omega
        subst heq
        cases j with
        | zero => rw [hθ_last]; exact hθ_0_le
        | succ r' =>
          have hlt' : θ (r' + 1) < Real.pi / 2 := hθ_lt ⟨r', by omega⟩
          exact hlt'.le.trans hθ_last.ge
    have hdiff_le : θ (j + 1) - θ j ≤ Real.pi / 2 := by
      have htop : θ (j + 1) ≤ Real.pi / 2 := by
        by_cases hjr : j < r
        · exact (hθ_lt ⟨j, hjr⟩).le
        · have heq : j = r := by omega
          subst heq; exact hθ_last.le
      have hbot : 0 ≤ θ j := by
        cases j with
        | zero => exact hθ_0
        | succ m => exact (hθ_pos ⟨m, by omega⟩).le
      linarith
    exact Real.cos_nonneg_of_mem_Icc ⟨by linarith [Real.pi_pos], hdiff_le⟩
  have hteles : ∀ k : ℕ, (hk : k ≤ r) →
      (∏ j : Fin k, (Real.cos (θ (j.1 + 1) - θ j.1) : ℂ)) •
          qpeSuffixProj P g v₀ s τ k r le_rfl (prodState (st k) (ket v₀)) =
        qpeSuffixProj P g v₀ s τ 0 r le_rfl (prodState (st 0) (ket v₀)) -
          ∑ j : Fin k,
            (∏ m : Fin j.1, (Real.cos (θ (m.1 + 1) - θ m.1) : ℂ)) •
              qpeSuffixProj P g v₀ s τ j.1 r le_rfl
                (prodState (st j.1 - (Real.cos (θ (j.1 + 1) - θ j.1) : ℂ) • st (j.1 + 1))
                  (ket v₀)) := by
    intro k hk
    induction k with
    | zero => simp
    | succ k ih =>
      have hk_lt : k < r := hk
      have hk_le : k ≤ r := Nat.le_of_succ_le hk
      rw [Fin.prod_univ_castSucc, Fin.sum_univ_castSucc]
      simp only [Fin.val_castSucc, Fin.val_last]
      have hstep_fix :
          qpeSuffixProj P g v₀ s τ k r le_rfl (prodState (st (k + 1)) (ket v₀)) =
            qpeSuffixProj P g v₀ s τ (k + 1) r le_rfl (prodState (st (k + 1)) (ket v₀)) := by
        rw [qpeSuffixProj_split P g v₀ s τ k r hk_lt le_rfl]
        obtain ⟨hpos, hst_k⟩ := hst_eq ⟨k, hk_lt⟩
        have hrevs := isReversible_interpolatedChain hrev {g} (s ⟨k, hk_lt⟩) hpos
        rw [hst_k, qpeWalkProj_quantumStationary hrevs v₀ τ]
      have hdecomp : prodState (st k) (ket v₀) =
          (Real.cos (θ (k + 1) - θ k) : ℂ) • prodState (st (k + 1)) (ket v₀) +
            prodState (st k - (Real.cos (θ (k + 1) - θ k) : ℂ) • st (k + 1)) (ket v₀) := by
        rw [← prodState_smul_left, ← prodState_add_left, add_sub_cancel]
      have hsplit : qpeSuffixProj P g v₀ s τ k r le_rfl (prodState (st k) (ket v₀)) =
          (Real.cos (θ (k + 1) - θ k) : ℂ) •
              qpeSuffixProj P g v₀ s τ (k + 1) r le_rfl (prodState (st (k + 1)) (ket v₀)) +
            qpeSuffixProj P g v₀ s τ k r le_rfl
              (prodState (st k - (Real.cos (θ (k + 1) - θ k) : ℂ) • st (k + 1)) (ket v₀)) := by
        rw [hdecomp, qpeSuffixProj_add, qpeSuffixProj_smul, hstep_fix]
      have hih := ih hk_le
      rw [hsplit, smul_add, smul_smul] at hih
      rw [← sub_sub, ← hih, add_sub_cancel_right]
  have hfinal := hteles r le_rfl
  rw [qpeSuffixProj_zero_eq_chain, qpeSuffixProj_self] at hfinal
  set errSum := ∑ j : Fin r,
    (∏ m : Fin j.1, (Real.cos (θ (m.1 + 1) - θ m.1) : ℂ)) •
      qpeSuffixProj P g v₀ s τ j.1 r le_rfl
        (prodState (st j.1 - (Real.cos (θ (j.1 + 1) - θ j.1) : ℂ) • st (j.1 + 1)) (ket v₀))
  have herr_le : ‖errSum‖ ≤ (r : ℝ) * E := by
    calc ‖errSum‖
        ≤ ∑ j : Fin r,
            ‖(∏ m : Fin j.1, (Real.cos (θ (m.1 + 1) - θ m.1) : ℂ)) •
              qpeSuffixProj P g v₀ s τ j.1 r le_rfl
                (prodState (st j.1 - (Real.cos (θ (j.1 + 1) - θ j.1) : ℂ) • st (j.1 + 1))
                  (ket v₀))‖ := norm_sum_le _ _
      _ ≤ ∑ _j : Fin r, E := by
            refine Finset.sum_le_sum fun j _ ↦ ?_
            rw [norm_smul, norm_prod]
            have hprod_le : ∏ m : Fin j.1, ‖(Real.cos (θ (m.1 + 1) - θ m.1) : ℂ)‖ ≤ 1 := by
              refine Finset.prod_le_one₀ (fun _ _ ↦ norm_nonneg _) fun m _ ↦ ?_
              rw [Complex.norm_real, Real.norm_eq_abs]
              exact Real.abs_cos_le_one _
            have hsuf_le :
                ‖qpeSuffixProj P g v₀ s τ j.1 r le_rfl
                    (prodState (st j.1 - (Real.cos (θ (j.1 + 1) - θ j.1) : ℂ) • st (j.1 + 1))
                      (ket v₀))‖ ≤ E := by
              rw [qpeSuffixProj_split P g v₀ s τ j.1 r j.2 le_rfl]
              exact (norm_qpeSuffixProj_le P g v₀ s τ (j.1 + 1) r le_rfl _).trans (herr_step j)
            calc (∏ m : Fin j.1, ‖(Real.cos (θ (m.1 + 1) - θ m.1) : ℂ)‖) *
                    ‖qpeSuffixProj P g v₀ s τ j.1 r le_rfl _‖
                ≤ 1 * E := mul_le_mul hprod_le hsuf_le (norm_nonneg _) zero_le_one
              _ = E := one_mul E
      _ = (r : ℝ) * E := by simp
  have hmain_norm :
      ‖projFirst g ((∏ j : Fin r, (Real.cos (θ (j.1 + 1) - θ j.1) : ℂ)) •
          prodState (st r) (ket v₀))‖ =
        ∏ i : Fin (r + 1), Real.cos (θ (i.1 + 1) - θ i.1) := by
    rw [projFirst_smul, norm_smul, norm_projFirst_prodState, norm_ket, mul_one, norm_prod]
    have hstg : (st r).ofLp g = (Real.sin (θ r) : ℂ) := by
      dsimp [st]; simp [unmarkedStationary_apply, ket_apply]
    rw [hstg, Complex.norm_real, Real.norm_eq_abs]
    have hlast_cos : Real.cos (θ (r + 1) - θ r) = Real.sin (θ r) := by
      rw [hθ_last, Real.cos_pi_div_two_sub]
    rw [Fin.prod_univ_castSucc]
    simp only [Fin.val_castSucc, Fin.val_last, hlast_cos]
    have hsin_nn : 0 ≤ Real.sin (θ r) := by
      rw [← hlast_cos]; exact hcos_nn (Fin.last r)
    rw [abs_of_nonneg hsin_nn]
    congr 1
    refine Finset.prod_congr rfl fun j _ ↦ ?_
    rw [Complex.norm_real, Real.norm_eq_abs]
    exact abs_of_nonneg (hcos_nn j.castSucc)
  have hsplit_chain :
      qpeChainProj P g v₀ s τ r le_rfl (prodState (st 0) (ket v₀)) =
        (∏ j : Fin r, (Real.cos (θ (j.1 + 1) - θ j.1) : ℂ)) • prodState (st r) (ket v₀) +
          errSum := by
    rw [hfinal, sub_add_cancel]
  rw [hsplit_chain]
  have htri := norm_projFirst_sub_le g
    ((∏ j : Fin r, (Real.cos (θ (j.1 + 1) - θ j.1) : ℂ)) • prodState (st r) (ket v₀)) errSum
  rw [hmain_norm] at htri
  linarith

/-- Helper: `4/5 < (cos^{r+1}(π/(2(r+1))) - ε)^2` whenever
`ε < cos^{r+1}(π/(2(r+1))) - √(4/5)`. -/
private theorem qpe_four_fifths_lt_sq {r : ℕ} {ε : ℝ}
    (hεlt : ε < Real.cos (Real.pi / (2 * (r + 1 : ℕ))) ^ (r + 1) - Real.sqrt ((4 : ℝ) / 5)) :
    (4 : ℝ) / 5 < (Real.cos (Real.pi / (2 * (r + 1 : ℕ))) ^ (r + 1) - ε) ^ 2 := by
  have hamp_gt : Real.sqrt ((4 : ℝ) / 5) <
      Real.cos (Real.pi / (2 * (r + 1 : ℕ))) ^ (r + 1) - ε := by linarith
  have hsq := pow_lt_pow_left₀ hamp_gt (Real.sqrt_nonneg _) two_ne_zero
  rwa [Real.sq_sqrt (by norm_num)] at hsq

/-- Helper: QPE phase error bound `r * (π / 2^τ * √(HT / 2)) ≤ ε` from `Γ₁ ≤ 2^τ`. -/
private theorem qpe_search_err_le [Nontrivial V] {P : MarkovChain V} {π : PMF V}
    (hirr : IsIrreducible P) (hrev : P.IsReversible π) (r : ℕ) {ε : ℝ} (hεpos : 0 < ε)
    {τ : ℕ} (hτ : (r : ℝ) * Real.pi * Real.sqrt (maxHittingTime P π) / (Real.sqrt 2 * ε) ≤
      ((2 ^ τ : ℕ) : ℝ)) :
    (r : ℝ) * (Real.pi / ((2 ^ τ : ℕ) : ℝ) * Real.sqrt (maxHittingTime P π / 2)) ≤ ε := by
  have hHT_nn : 0 ≤ maxHittingTime P π := by linarith [one_le_maxHittingTime hirr hrev]
  rw [Real.sqrt_div hHT_nn]
  have h1 : (r : ℝ) * Real.pi * Real.sqrt (maxHittingTime P π) ≤
      ((2 ^ τ : ℕ) : ℝ) * (Real.sqrt 2 * ε) :=
    (div_le_iff₀ (by positivity)).mp hτ
  have h2 : (r : ℝ) * (Real.pi / ((2 ^ τ : ℕ) : ℝ) *
      (Real.sqrt (maxHittingTime P π) / Real.sqrt 2)) =
      ((r : ℝ) * Real.pi * Real.sqrt (maxHittingTime P π)) /
        (((2 ^ τ : ℕ) : ℝ) * Real.sqrt 2) := by ring
  rw [h2, div_le_iff₀ (by positivity)]
  linarith

/-- **Theorem 1 (`main.tex:283–294`) — Post-Selected Single-`Reg_3` Version from `|π⟩`**:
On the single-`τ`-ancilla post-selected chain `qpeChainProj` (which equals the `|0^{rτ}⟩` branch
of `alg1MultiRegUnitary` by `extractAncilla_alg1PrefixUnitary`), the unnormalized projected state
has `Reg_1 = |g⟩` weight at least `(cos^{r+1}(π/(2(r+1))) - ε)^2 > 4 / 5`. -/
theorem theorem_1_qpe_search_postselect [Nontrivial V]
    {P : MarkovChain V} {π : PMF V}
    (hirr : IsIrreducible P) (hrev : P.IsReversible π) (hpsd : IsPositiveSemidefinite P π)
    (g v₀ : V) (r : ℕ) {ε : ℝ} (hεpos : 0 < ε)
    (hεlt : ε < Real.cos (Real.pi / (2 * (r + 1 : ℕ))) ^ (r + 1) - Real.sqrt ((4 : ℝ) / 5))
    {τ : ℕ} (hτ : (r : ℝ) * Real.pi * Real.sqrt (maxHittingTime P π) / (Real.sqrt 2 * ε) ≤
      ((2 ^ τ : ℕ) : ℝ)) :
    let hgpos : 0 < (π g).toReal := hirr.stationary_pos hrev.isStationary g
    let hglt : (π g).toReal < 1 := hirr.stationary_lt_one hrev.isStationary g
    let s := repairedParam π g hgpos hglt r
    (4 : ℝ) / 5 < (Real.cos (Real.pi / (2 * (r + 1 : ℕ))) ^ (r + 1) - ε) ^ 2 ∧
      (Real.cos (Real.pi / (2 * (r + 1 : ℕ))) ^ (r + 1) - ε) ^ 2 ≤
        ‖projFirst g (qpeChainProj P g v₀ s τ r le_rfl
          (prodState (quantumStationary π) (ket v₀)))‖ ^ 2 := by
  intro hgpos hglt s
  refine ⟨qpe_four_fifths_lt_sq hεlt, ?_⟩
  have hθ_0 : 0 ≤ repairedAngle π g r 0 := by
    rw [repairedAngle_zero]; exact (arcsin_sqrt_pos hgpos).le
  have hθ_0_le : repairedAngle π g r 0 ≤ Real.pi / 2 := by
    rw [repairedAngle_zero]; exact (arcsin_sqrt_lt_pi_div_two hglt).le
  have hθ_mono : ∀ i : Fin r, repairedAngle π g r i.1 ≤ repairedAngle π g r (i.1 + 1) := fun i ↦
    (repairedAngle_strictMono hglt r (Nat.lt_succ_self i.1)).le
  have hθ_pos : ∀ i : Fin r, 0 < repairedAngle π g r (i.1 + 1) := fun i ↦
    lt_trans (arcsin_sqrt_pos hgpos) (repairedAngle_mem_Ioo hglt r i).1
  have hθ_lt : ∀ i : Fin r, repairedAngle π g r (i.1 + 1) < Real.pi / 2 := fun i ↦
    (repairedAngle_mem_Ioo hglt r i).2
  have hchain := norm_projFirst_qpeChainProj_ge hirr hrev hpsd g v₀ r s (repairedAngle π g r)
    (fun i ↦ repairedParam_lt_one hgpos hglt r i) hθ_0 hθ_0_le hθ_mono hθ_pos hθ_lt
    (repairedAngle_last π g r) (fun i ↦ interpAngle_repairedParam hgpos hglt r i) τ
  have hinit : ((Real.cos (repairedAngle π g r 0) : ℂ) • unmarkedStationary π g +
      (Real.sin (repairedAngle π g r 0) : ℂ) • ket g) = quantumStationary π := by
    rw [repairedAngle_zero, ← quantumStationary_eq_cos_sin hgpos hglt]
  rw [hinit] at hchain
  have hprod_ge := cos_pi_div_le_repaired_cos_prod hgpos hglt r
  have herr_le := qpe_search_err_le hirr hrev r hεpos hτ
  have hnorm_ge : Real.cos (Real.pi / (2 * (r + 1 : ℕ))) ^ (r + 1) - ε ≤
      ‖projFirst g (qpeChainProj P g v₀ s τ r le_rfl
        (prodState (quantumStationary π) (ket v₀)))‖ := by linarith
  have hamp_nn : 0 ≤ Real.cos (Real.pi / (2 * (r + 1 : ℕ))) ^ (r + 1) - ε := by
    linarith [Real.sqrt_nonneg ((4 : ℝ) / 5)]
  exact pow_le_pow_left₀ hamp_nn hnorm_ge 2

/-- **Theorem 1 (`main.tex:283–286`) — Unconditional QPE Search from `|π⟩`**:
For any irreducible, reversible, positive semidefinite Markov chain `P` on a nontrivial finite
vertex set `V` with stationary distribution `π`, any single marked vertex `g ∈ V`, any `r : ℕ`,
any error `0 < ε < cos^{r+1}(π/(2(r+1))) - √(4/5)` (which is nonempty for all `r ≥ 11` by
`sqrt_four_fifths_lt_cos_pow`), and any `τ : ℕ` with `Γ₁ := r π √(HT) / (√2 ε) ≤ 2^τ`:
the multi-register Algorithm 1 unitary `alg1MultiRegUnitary` acting on `|π⟩|v₀⟩|0^{rτ}⟩` measures
`g` in `Reg_1` with probability at least `(cos^{r+1}(π/(2(r+1))) - ε)^2 > 4 / 5`. -/
theorem theorem_1_qpe_search [Nontrivial V]
    {P : MarkovChain V} {π : PMF V}
    (hirr : IsIrreducible P) (hrev : P.IsReversible π) (hpsd : IsPositiveSemidefinite P π)
    (g v₀ : V) (r : ℕ) {ε : ℝ} (hεpos : 0 < ε)
    (hεlt : ε < Real.cos (Real.pi / (2 * (r + 1 : ℕ))) ^ (r + 1) - Real.sqrt ((4 : ℝ) / 5))
    {τ : ℕ} (hτ : (r : ℝ) * Real.pi * Real.sqrt (maxHittingTime P π) / (Real.sqrt 2 * ε) ≤
      ((2 ^ τ : ℕ) : ℝ)) :
    let hgpos : 0 < (π g).toReal := hirr.stationary_pos hrev.isStationary g
    let hglt : (π g).toReal < 1 := hirr.stationary_lt_one hrev.isStationary g
    let s := repairedParam π g hgpos hglt r
    let Ψ_out := applyMatrix (alg1MultiRegUnitary P g v₀ s τ : Matrix _ _ ℂ)
      (prodState (prodState (quantumStationary π) (ket v₀)) (ket (0 : Fin r → ZMod (2 ^ τ))))
    (4 : ℝ) / 5 < (Real.cos (Real.pi / (2 * (r + 1 : ℕ))) ^ (r + 1) - ε) ^ 2 ∧
      (Real.cos (Real.pi / (2 * (r + 1 : ℕ))) ^ (r + 1) - ε) ^ 2 ≤
        measureProb Ψ_out (Finset.univ.filter fun p ↦ p.1.1 = g) := by
  have hpost := theorem_1_qpe_search_postselect hirr hrev hpsd g v₀ r hεpos hεlt hτ
  exact ⟨hpost.1, hpost.2.trans (norm_projFirst_qpeChainProj_le_alg1 P g v₀ _ τ _)⟩

/-- **Theorem 1 via Lazy Walk `P.lazy` (`main.tex:138–140, 283–286`)**:
For any irreducible reversible Markov chain `P` (without requiring `IsPositiveSemidefinite P π`),
applying `theorem_1_qpe_search` to the lazy walk `P.lazy = (I + P) / 2` satisfies positivity
automatically (`isPositiveSemidefinite_lazy`) and measures `g` with probability `> 4 / 5`. -/
theorem theorem_1_qpe_search_lazy [Nontrivial V]
    {P : MarkovChain V} {π : PMF V}
    (hirr : IsIrreducible P) (hrev : P.IsReversible π)
    (g v₀ : V) (r : ℕ) {ε : ℝ} (hεpos : 0 < ε)
    (hεlt : ε < Real.cos (Real.pi / (2 * (r + 1 : ℕ))) ^ (r + 1) - Real.sqrt ((4 : ℝ) / 5))
    {τ : ℕ} (hτ : (r : ℝ) * Real.pi * Real.sqrt (maxHittingTime P.lazy π) / (Real.sqrt 2 * ε) ≤
      ((2 ^ τ : ℕ) : ℝ)) :
    let hgpos : 0 < (π g).toReal := hirr.stationary_pos hrev.isStationary g
    let hglt : (π g).toReal < 1 := hirr.stationary_lt_one hrev.isStationary g
    let s := repairedParam π g hgpos hglt r
    let Ψ_out := applyMatrix (alg1MultiRegUnitary P.lazy g v₀ s τ : Matrix _ _ ℂ)
      (prodState (prodState (quantumStationary π) (ket v₀)) (ket (0 : Fin r → ZMod (2 ^ τ))))
    (4 : ℝ) / 5 < (Real.cos (Real.pi / (2 * (r + 1 : ℕ))) ^ (r + 1) - ε) ^ 2 ∧
      (Real.cos (Real.pi / (2 * (r + 1 : ℕ))) ^ (r + 1) - ε) ^ 2 ≤
        measureProb Ψ_out (Finset.univ.filter fun p ↦ p.1.1 = g) :=
  theorem_1_qpe_search hirr.lazy hrev.lazy (isPositiveSemidefinite_lazy hrev.isStationary)
    g v₀ r hεpos hεlt hτ

/-- **Theorem 1 Complexity Bounds (`main.tex:285, 291, 294`)**:
Choosing `τ = Nat.clog 2 ⌈Γ₁⌉₊` satisfies `Γ₁ ≤ 2^τ` while using at most `2 * r * ⌈Γ₁⌉₊`
controlled-`W` calls (`= Θ(ε⁻¹ √HT)` for fixed `r`) and `r * Nat.clog 2 ⌈Γ₁⌉₊` ancilla qubits
(`= Θ(log(ε⁻¹) + log √HT)`). -/
theorem theorem_1_complexity_bounds (r : ℕ) {Γ₁ : ℝ} (hΓ : 1 ≤ Γ₁) :
    let τ := Nat.clog 2 ⌈Γ₁⌉₊
    Γ₁ ≤ ((2 ^ τ : ℕ) : ℝ) ∧
      r * qpeControlledCalls τ ≤ 2 * r * ⌈Γ₁⌉₊ ∧
      r * qpeAncillas τ = r * Nat.clog 2 ⌈Γ₁⌉₊ := by
  intro τ
  have hceil_pos : 1 ≤ ⌈Γ₁⌉₊ := Nat.one_le_iff_ne_zero.mpr (by
    intro h0
    have hle0 : Γ₁ ≤ 0 := Nat.ceil_eq_zero.mp h0
    linarith)
  have hle_pow : ⌈Γ₁⌉₊ ≤ 2 ^ τ := Nat.le_pow_clog (by norm_num) ⌈Γ₁⌉₊
  have hΓ_le : Γ₁ ≤ ((2 ^ τ : ℕ) : ℝ) :=
    (Nat.le_ceil Γ₁).trans (by exact_mod_cast hle_pow)
  have hpow_le : 2 ^ τ ≤ 2 * ⌈Γ₁⌉₊ := by
    by_cases h1 : ⌈Γ₁⌉₊ = 1
    · have hτ0 : τ = 0 := by dsimp [τ]; rw [h1, Nat.clog_one_right]
      rw [hτ0, h1]; norm_num
    · have h2 : 1 < ⌈Γ₁⌉₊ := lt_of_le_of_ne hceil_pos (Ne.symm h1)
      have hτpos : 0 < τ := Nat.clog_pos (by norm_num) h2
      have hlt : 2 ^ (τ - 1) < ⌈Γ₁⌉₊ := by
        have h := Nat.lt_clog_iff_pow_lt (by norm_num : 1 < 2) (x := ⌈Γ₁⌉₊) (y := τ - 1)
        exact h.mp (by omega)
      have hpow : 2 ^ τ = 2 * 2 ^ (τ - 1) := by
        conv_lhs => rw [← Nat.sub_add_cancel hτpos, pow_succ']
      omega
  refine ⟨hΓ_le, ?_, by rw [qpeAncillas_eq]⟩
  rw [qpeControlledCalls_eq]
  have hsub : 2 ^ τ - 1 ≤ 2 * ⌈Γ₁⌉₊ := by omega
  calc r * (2 ^ τ - 1) ≤ r * (2 * ⌈Γ₁⌉₊) := Nat.mul_le_mul_left r hsub
    _ = 2 * r * ⌈Γ₁⌉₊ := by ring

/-- Helper: `cos^{r+1}(π / (2(r+1))) ≤ 1`. -/
private theorem qpe_cos_pi_div_pow_le_one (r : ℕ) :
    Real.cos (Real.pi / (2 * (r + 1 : ℕ))) ^ (r + 1) ≤ 1 :=
  pow_le_one₀ (Real.cos_nonneg_of_mem_Icc
    ⟨le_trans (b := (0 : ℝ)) (by linarith [Real.pi_pos]) (by positivity), by
      have hr1 : (1 : ℝ) ≤ (r + 1 : ℕ) := by exact_mod_cast Nat.succ_pos r
      calc Real.pi / (2 * (r + 1 : ℕ)) = (Real.pi / 2) / (r + 1 : ℕ) := by ring
        _ ≤ (Real.pi / 2) / 1 := div_le_div_of_nonneg_left (by positivity) one_pos hr1
        _ = Real.pi / 2 := div_one _⟩) (Real.cos_le_one _)

/-- **Theorem 1 Existential Packaging for every `r ≥ 11`**:
For every `r ≥ 11`, there exists `ε > 0` and `τ = Nat.clog 2 ⌈Γ₁⌉₊` achieving success probability
strictly exceeding `4 / 5` from `|π⟩` with `≤ 2 r ⌈Γ₁⌉₊` controlled-`W` calls and `r τ` ancillas.
-/
theorem theorem_1_qpe_search_of_ge_eleven [Nontrivial V]
    {P : MarkovChain V} {π : PMF V}
    (hirr : IsIrreducible P) (hrev : P.IsReversible π) (hpsd : IsPositiveSemidefinite P π)
    (g v₀ : V) {r : ℕ} (hr : 11 ≤ r) :
    let hgpos : 0 < (π g).toReal := hirr.stationary_pos hrev.isStationary g
    let hglt : (π g).toReal < 1 := hirr.stationary_lt_one hrev.isStationary g
    let s := repairedParam π g hgpos hglt r
    ∃ ε > 0, ∃ τ : ℕ,
      let Γ₁ := (r : ℝ) * Real.pi * Real.sqrt (maxHittingTime P π) / (Real.sqrt 2 * ε)
      let Ψ_out := applyMatrix (alg1MultiRegUnitary P g v₀ s τ : Matrix _ _ ℂ)
        (prodState (prodState (quantumStationary π) (ket v₀)) (ket (0 : Fin r → ZMod (2 ^ τ))))
      (4 : ℝ) / 5 < measureProb Ψ_out (Finset.univ.filter fun p ↦ p.1.1 = g) ∧
        r * qpeControlledCalls τ ≤ 2 * r * ⌈Γ₁⌉₊ ∧
        r * qpeAncillas τ = r * Nat.clog 2 ⌈Γ₁⌉₊ := by
  intro hgpos hglt s
  have hgap : 0 < Real.cos (Real.pi / (2 * (r + 1 : ℕ))) ^ (r + 1) - Real.sqrt ((4 : ℝ) / 5) :=
    sub_pos.mpr (sqrt_four_fifths_lt_cos_pow hr)
  let ε : ℝ := (Real.cos (Real.pi / (2 * (r + 1 : ℕ))) ^ (r + 1) - Real.sqrt ((4 : ℝ) / 5)) / 2
  have hεpos : 0 < ε := half_pos hgap
  have hεlt : ε < Real.cos (Real.pi / (2 * (r + 1 : ℕ))) ^ (r + 1) - Real.sqrt ((4 : ℝ) / 5) := by
    dsimp [ε]; linarith
  let Γ₁ : ℝ := (r : ℝ) * Real.pi * Real.sqrt (maxHittingTime P π) / (Real.sqrt 2 * ε)
  have hΓ_ge_one : 1 ≤ Γ₁ := by
    dsimp [Γ₁]
    have hε_le_one : ε ≤ 1 := by
      dsimp [ε]
      linarith [qpe_cos_pi_div_pow_le_one r, Real.sqrt_nonneg ((4 : ℝ) / 5)]
    have hHT1 : 1 ≤ Real.sqrt (maxHittingTime P π) := by
      rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt (one_le_maxHittingTime hirr hrev)
    have hpi : 3 < Real.pi := by linarith [Real.pi_gt_d4]
    have hrt2 : Real.sqrt 2 < 2 := by
      rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2)]
      exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
    have hr11 : (11 : ℝ) ≤ r := by exact_mod_cast hr
    have h1 : (33 : ℝ) ≤ (r : ℝ) * Real.pi := by nlinarith
    have h2 : (33 : ℝ) ≤ (r : ℝ) * Real.pi * Real.sqrt (maxHittingTime P π) := by nlinarith
    rw [one_le_div (by positivity)]
    nlinarith
  obtain ⟨hτ, hcalls, hanc⟩ := theorem_1_complexity_bounds r hΓ_ge_one
  refine ⟨ε, hεpos, Nat.clog 2 ⌈Γ₁⌉₊, ?_, hcalls, hanc⟩
  obtain ⟨h1, h2⟩ := theorem_1_qpe_search hirr hrev hpsd g v₀ r hεpos hεlt hτ
  exact lt_of_lt_of_le h1 h2

/-- **Theorem 1 (`main.tex:283–286`) — Small-`π_g` Version from `|π̄⟩` (Algorithm 1 Step 2
verbatim)**:
When `π_g ≤ sin²(π / (2(r + 1)))`, the paper's uniform-from-`0` schedule `unmarkedParam` lies
in `[0, 1)` and running `alg1MultiRegUnitary` from `|π̄⟩|v₀⟩|0^{rτ}⟩` achieves success
probability `≥ (cos^{r+1}(π/(2(r+1))) - ε)^2 > 4 / 5`. -/
theorem theorem_1_qpe_search_from_unmarked [Nontrivial V]
    {P : MarkovChain V} {π : PMF V}
    (hirr : IsIrreducible P) (hrev : P.IsReversible π) (hpsd : IsPositiveSemidefinite P π)
    (g v₀ : V) (r : ℕ)
    (hsmall : (π g).toReal ≤ Real.sin (Real.pi / (2 * (r + 1 : ℕ))) ^ 2)
    {ε : ℝ} (hεpos : 0 < ε)
    (hεlt : ε < Real.cos (Real.pi / (2 * (r + 1 : ℕ))) ^ (r + 1) - Real.sqrt ((4 : ℝ) / 5))
    {τ : ℕ} (hτ : (r : ℝ) * Real.pi * Real.sqrt (maxHittingTime P π) / (Real.sqrt 2 * ε) ≤
      ((2 ^ τ : ℕ) : ℝ)) :
    let hgpos : 0 < (π g).toReal := hirr.stationary_pos hrev.isStationary g
    let hglt : (π g).toReal < 1 := hirr.stationary_lt_one hrev.isStationary g
    let s := unmarkedParam π g hgpos hglt hsmall
    let Ψ_out := applyMatrix (alg1MultiRegUnitary P g v₀ s τ : Matrix _ _ ℂ)
      (prodState (prodState (unmarkedStationary π g) (ket v₀)) (ket (0 : Fin r → ZMod (2 ^ τ))))
    (4 : ℝ) / 5 < (Real.cos (Real.pi / (2 * (r + 1 : ℕ))) ^ (r + 1) - ε) ^ 2 ∧
      (Real.cos (Real.pi / (2 * (r + 1 : ℕ))) ^ (r + 1) - ε) ^ 2 ≤
        measureProb Ψ_out (Finset.univ.filter fun p ↦ p.1.1 = g) := by
  intro hgpos hglt s Ψ_out
  refine ⟨qpe_four_fifths_lt_sq hεlt, ?_⟩
  have hθ_mono : ∀ i : Fin r, unmarkedAngle r i.1 ≤ unmarkedAngle r (i.1 + 1) := fun i ↦ by
    have h := unmarkedAngle_succ_sub r i.1
    linarith [show (0 : ℝ) < Real.pi / (2 * (r + 1 : ℕ)) by positivity]
  have hθ_pos : ∀ i : Fin r, 0 < unmarkedAngle r (i.1 + 1) := fun i ↦
    (arcsin_sqrt_pos hgpos).trans_le (unmarkedAngle_mem_Ico hsmall i).1
  have hθ_lt : ∀ i : Fin r, unmarkedAngle r (i.1 + 1) < Real.pi / 2 := fun i ↦
    (unmarkedAngle_mem_Ico hsmall i).2
  have hchain := norm_projFirst_qpeChainProj_ge hirr hrev hpsd g v₀ r s (unmarkedAngle r)
    (fun i ↦ unmarkedParam_lt_one hgpos hglt hsmall i) (by simp)
    (by rw [unmarkedAngle_zero]; positivity)
    hθ_mono hθ_pos hθ_lt
    (unmarkedAngle_last r) (fun i ↦ interpAngle_unmarkedParam hgpos hglt hsmall i) τ
  have hinit : ((Real.cos (unmarkedAngle r 0) : ℂ) • unmarkedStationary π g +
      (Real.sin (unmarkedAngle r 0) : ℂ) • ket g) = unmarkedStationary π g := by
    simp
  rw [hinit] at hchain
  have hprod_eq : ∏ i : Fin (r + 1), Real.cos (unmarkedAngle r (i.1 + 1) - unmarkedAngle r i.1) =
      Real.cos (Real.pi / (2 * (r + 1 : ℕ))) ^ (r + 1) := by
    simp_rw [unmarkedAngle_succ_sub]
    rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  rw [hprod_eq] at hchain
  have herr_le := qpe_search_err_le hirr hrev r hεpos hτ
  have hnorm_ge : Real.cos (Real.pi / (2 * (r + 1 : ℕ))) ^ (r + 1) - ε ≤
      ‖projFirst g (qpeChainProj P g v₀ s τ r le_rfl
        (prodState (unmarkedStationary π g) (ket v₀)))‖ := by linarith
  have hamp_nn : 0 ≤ Real.cos (Real.pi / (2 * (r + 1 : ℕ))) ^ (r + 1) - ε := by
    linarith [Real.sqrt_nonneg ((4 : ℝ) / 5)]
  exact (pow_le_pow_left₀ hamp_nn hnorm_ge 2).trans
    (norm_projFirst_qpeChainProj_le_alg1 P g v₀ s τ _)

/-- **Theorem 1 with Full Step-2 Two-Branch Accounting (`main.tex:290`)**:
When `π_g ≤ sin²(π / (2(r + 1)))`, measuring `Π_g` on `|π⟩` before running Algorithm 1 on
`|π̄⟩|v₀⟩|0^{rτ}⟩` yields total success probability `(π g).toReal + (1 - (π g).toReal) * p_unmarked`
strictly exceeding `4 / 5` (and at least `(cos^{r+1}(π/(2(r+1))) - ε)^2`). -/
theorem theorem_1_qpe_search_with_step2 [Nontrivial V]
    {P : MarkovChain V} {π : PMF V}
    (hirr : IsIrreducible P) (hrev : P.IsReversible π) (hpsd : IsPositiveSemidefinite P π)
    (g v₀ : V) (r : ℕ)
    (hsmall : (π g).toReal ≤ Real.sin (Real.pi / (2 * (r + 1 : ℕ))) ^ 2)
    {ε : ℝ} (hεpos : 0 < ε)
    (hεlt : ε < Real.cos (Real.pi / (2 * (r + 1 : ℕ))) ^ (r + 1) - Real.sqrt ((4 : ℝ) / 5))
    {τ : ℕ} (hτ : (r : ℝ) * Real.pi * Real.sqrt (maxHittingTime P π) / (Real.sqrt 2 * ε) ≤
      ((2 ^ τ : ℕ) : ℝ)) :
    let hgpos : 0 < (π g).toReal := hirr.stationary_pos hrev.isStationary g
    let hglt : (π g).toReal < 1 := hirr.stationary_lt_one hrev.isStationary g
    let s := unmarkedParam π g hgpos hglt hsmall
    let Ψ_out := applyMatrix (alg1MultiRegUnitary P g v₀ s τ : Matrix _ _ ℂ)
      (prodState (prodState (unmarkedStationary π g) (ket v₀)) (ket (0 : Fin r → ZMod (2 ^ τ))))
    let p_total := (π g).toReal + (1 - (π g).toReal) *
      measureProb Ψ_out (Finset.univ.filter fun p ↦ p.1.1 = g)
    (4 : ℝ) / 5 < p_total ∧
      (Real.cos (Real.pi / (2 * (r + 1 : ℕ))) ^ (r + 1) - ε) ^ 2 ≤ p_total := by
  intro hgpos hglt s Ψ_out p_total
  obtain ⟨hfour, hlb⟩ := theorem_1_qpe_search_from_unmarked hirr hrev hpsd g v₀ r hsmall
    hεpos hεlt hτ
  have h1m_pos : 0 < 1 - (π g).toReal := sub_pos.mpr hglt
  have hamp_nn : 0 ≤ Real.cos (Real.pi / (2 * (r + 1 : ℕ))) ^ (r + 1) - ε := by
    linarith [Real.sqrt_nonneg ((4 : ℝ) / 5)]
  have hamp_le : Real.cos (Real.pi / (2 * (r + 1 : ℕ))) ^ (r + 1) - ε ≤ 1 := by
    linarith [qpe_cos_pi_div_pow_le_one r]
  have hsq_le_one : (Real.cos (Real.pi / (2 * (r + 1 : ℕ))) ^ (r + 1) - ε) ^ 2 ≤ 1 := by nlinarith
  have hle_ptotal : (Real.cos (Real.pi / (2 * (r + 1 : ℕ))) ^ (r + 1) - ε) ^ 2 ≤ p_total := by
    have hmul := mul_le_mul_of_nonneg_left hlb h1m_pos.le
    dsimp [p_total]
    nlinarith
  exact ⟨lt_of_lt_of_le hfour hle_ptotal, hle_ptotal⟩

end Theorem1

/-! ## Counterexample to `main.tex:339` (shared unmeasured `Reg_3`) -/

section CounterexampleLine339

/-- Uniform symmetric 2-state Markov chain on `Fin 2` (`P(x, y) = 1/2`), used as a concrete
irreducible reversible PSD witness and counterexample carrier. -/
noncomputable def k2Chain : MarkovChain (Fin 2) where
  step _ := PMF.uniformOfFintype (Fin 2)

/-- Uniform stationary distribution `π(0) = π(1) = 1/2` on `Fin 2`. -/
noncomputable def k2Stationary : PMF (Fin 2) :=
  PMF.uniformOfFintype (Fin 2)

/-- Transition probability value of `k2Chain`. -/
theorem k2Chain_apply_toReal (x y : Fin 2) : (k2Chain x y).toReal = 1 / 2 := by
  change (PMF.uniformOfFintype (Fin 2) y).toReal = 1 / 2
  rw [PMF.uniformOfFintype_apply, Fintype.card_fin]
  norm_num

/-- Stationary probability value of `k2Stationary`. -/
theorem k2Stationary_apply_toReal (x : Fin 2) : (k2Stationary x).toReal = 1 / 2 := by
  change (PMF.uniformOfFintype (Fin 2) x).toReal = 1 / 2
  rw [PMF.uniformOfFintype_apply, Fintype.card_fin]
  norm_num

/-- `k2Chain` is irreducible, reversible, and positive semidefinite with respect to `k2Stationary`.
-/
theorem k2Chain_props :
    IsIrreducible k2Chain ∧ k2Chain.IsReversible k2Stationary ∧
      IsPositiveSemidefinite k2Chain k2Stationary := by
  have hirr : IsIrreducible k2Chain := isIrreducible_of_reachable fun x y ↦
    Relation.ReflTransGen.single (by
      change PMF.uniformOfFintype (Fin 2) y ≠ 0
      rw [PMF.uniformOfFintype_apply, Fintype.card_fin]; norm_num)
  have hrev : k2Chain.IsReversible k2Stationary := fun x y ↦ by
    change PMF.uniformOfFintype (Fin 2) x * PMF.uniformOfFintype (Fin 2) y =
      PMF.uniformOfFintype (Fin 2) y * PMF.uniformOfFintype (Fin 2) x
    rw [mul_comm]
  have hpsd : IsPositiveSemidefinite k2Chain k2Stationary :=
    isPositiveSemidefinite_of_nonneg fun f ↦ by
      have hstep : ∀ x : Fin 2, k2Chain.stepOp f x = (f 0 + f 1) / 2 := fun x ↦ by
        rw [MarkovChain.stepOp_apply, Fin.sum_univ_two, k2Chain_apply_toReal, k2Chain_apply_toReal]
        ring
      rw [Fin.sum_univ_two, k2Stationary_apply_toReal, k2Stationary_apply_toReal, hstep 0, hstep 1]
      have hsq : 0 ≤ (f 0 + f 1) ^ 2 / 4 := by positivity
      linarith
  exact ⟨hirr, hrev, hpsd⟩

/-- Exact rational entries of `walkOperator (interpolatedChain k2Chain {1} ⟨24/25, ...⟩) 0`. -/
private theorem k2_walkOperator_24_25 :
    let s : Set.Icc (0 : ℝ) 1 := ⟨24 / 25, by norm_num, by norm_num⟩
    let W := (walkOperator (interpolatedChain k2Chain {1} s) (0 : Fin 2) :
      Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ)
    (W (0, 0) (0, 0) = 1 / 2 ∧ W (0, 0) (0, 1) = -(1 / 2) ∧
      W (0, 0) (1, 0) = 1 / 10 ∧ W (0, 0) (1, 1) = -(7 / 10)) ∧
    (W (0, 1) (0, 0) = 1 / 2 ∧ W (0, 1) (0, 1) = -(1 / 2) ∧
      W (0, 1) (1, 0) = -(1 / 10) ∧ W (0, 1) (1, 1) = 7 / 10) ∧
    (W (1, 0) (0, 0) = 1 / 10 ∧ W (1, 0) (0, 1) = 1 / 10 ∧
      W (1, 0) (1, 0) = 49 / 50 ∧ W (1, 0) (1, 1) = 7 / 50) ∧
    (W (1, 1) (0, 0) = 7 / 10 ∧ W (1, 1) (0, 1) = 7 / 10 ∧
      W (1, 1) (1, 0) = -(7 / 50) ∧ W (1, 1) (1, 1) = -(1 / 50)) := by
  intro s W
  set Ps := interpolatedChain k2Chain {1} s
  have hP00 : (Ps 0 0).toReal = 1 / 2 := by
    rw [interpolatedChain_apply_of_not_mem k2Chain s (by decide), k2Chain_apply_toReal]
  have hP01 : (Ps 0 1).toReal = 1 / 2 := by
    rw [interpolatedChain_apply_of_not_mem k2Chain s (by decide), k2Chain_apply_toReal]
  have hP10 : (Ps 1 0).toReal = 1 / 50 := by
    rw [interpolatedChain_apply_toReal, absorbingChain_apply_of_mem k2Chain (by decide),
      k2Chain_apply_toReal]
    simp [s]
    norm_num
  have hP11 : (Ps 1 1).toReal = 49 / 50 := by
    rw [interpolatedChain_apply_toReal, absorbingChain_apply_of_mem k2Chain (by decide),
      k2Chain_apply_toReal]
    simp [s]
    norm_num
  have hH_fin2 : ∀ (u : Fin 2 → ℝ), (u 0 ^ 2 + u 1 ^ 2 = 1) → u 0 ≠ 1 →
      householderRealMatrix u 0 0 0 = u 0 ∧ householderRealMatrix u 0 0 1 = u 1 ∧
      householderRealMatrix u 0 1 0 = u 1 ∧ householderRealMatrix u 0 1 1 = -u 0 := by
    intro u hu hu0
    have h1u0 : 1 - u 0 ≠ 0 := sub_ne_zero.mpr hu0.symm
    refine ⟨?_, ?_, ?_, ?_⟩ <;>
      (rw [householderRealMatrix_apply_of_ne 0 hu0];
       simp only [↓reduceIte, show (0 : Fin 2) ≠ 1 by decide, show (1 : Fin 2) ≠ 0 by decide];
       field_simp [h1u0]; linarith)
  have hH0 := hH_fin2 (fun z ↦ Real.sqrt (Ps 0 z).toReal)
    (by rw [Real.sq_sqrt ENNReal.toReal_nonneg, Real.sq_sqrt ENNReal.toReal_nonneg, hP00, hP01]
        norm_num)
    (by rw [hP00]; intro h; have := congrArg (· ^ 2) h; rw [Real.sq_sqrt (by norm_num)] at this
        norm_num at this)
  have hH1 := hH_fin2 (fun z ↦ Real.sqrt (Ps 1 z).toReal)
    (by rw [Real.sq_sqrt ENNReal.toReal_nonneg, Real.sq_sqrt ENNReal.toReal_nonneg, hP10, hP11]
        norm_num)
    (by rw [hP10]; intro h; have := congrArg (· ^ 2) h; rw [Real.sq_sqrt (by norm_num)] at this
        norm_num at this)
  rw [hP00, hP01] at hH0
  rw [hP10, hP11] at hH1
  have hr00 : Real.sqrt (1 / 2 : ℝ) * Real.sqrt (1 / 2) = 1 / 2 := Real.mul_self_sqrt (by norm_num)
  have hr01 : Real.sqrt (1 / 2 : ℝ) * Real.sqrt (1 / 50) = 1 / 10 := by
    rw [← Real.sqrt_mul (by norm_num), show (1 / 2 : ℝ) * (1 / 50) = (1 / 10) ^ 2 by norm_num,
      Real.sqrt_sq (by norm_num)]
  have hr02 : Real.sqrt (1 / 2 : ℝ) * Real.sqrt (49 / 50) = 7 / 10 := by
    rw [← Real.sqrt_mul (by norm_num), show (1 / 2 : ℝ) * (49 / 50) = (7 / 10) ^ 2 by norm_num,
      Real.sqrt_sq (by norm_num)]
  have hr11 : Real.sqrt (1 / 50 : ℝ) * Real.sqrt (1 / 50) = 1 / 50 :=
    Real.mul_self_sqrt (by norm_num)
  have hr12 : Real.sqrt (1 / 50 : ℝ) * Real.sqrt (49 / 50) = 7 / 50 := by
    rw [← Real.sqrt_mul (by norm_num), show (1 / 50 : ℝ) * (49 / 50) = (7 / 50) ^ 2 by norm_num,
      Real.sqrt_sq (by norm_num)]
  have hr22 : Real.sqrt (49 / 50 : ℝ) * Real.sqrt (49 / 50) = 49 / 50 :=
    Real.mul_self_sqrt (by norm_num)
  refine ⟨⟨?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_⟩⟩ <;>
    (change (walkOperator Ps (0 : Fin 2) : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ)
        (_, _) (_, _) = _;
     rw [walkOperator_apply_eq];
     simp only [hH0, hH1, ↓reduceIte, show (1 : Fin 2) ≠ 0 by decide];
     norm_cast;
     simp only [mul_neg, neg_mul, neg_neg, mul_one, hr00, hr01, hr02, hr11, hr12, hr22,
       mul_comm (Real.sqrt (1 / 50 : ℝ)) (Real.sqrt (1 / 2 : ℝ)),
       mul_comm (Real.sqrt (49 / 50 : ℝ)) (Real.sqrt (1 / 2 : ℝ)),
       mul_comm (Real.sqrt (49 / 50 : ℝ)) (Real.sqrt (1 / 50 : ℝ))];
     norm_num)

/-- **Counterexample refuting `main.tex:339` on a single shared unmeasured `Reg_3`**:
On the uniform 2-state Markov chain `k2Chain` (`π_g = 1/2`, `g = 1`, `v₀ = 0`, irreducible,
reversible, PSD), with `r = 2`, `s_1 = s_2 = 24 / 25 ∈ (0, 1)`, and `τ = 1`, reusing a single
unmeasured `τ`-qubit register `Reg_3` yields
`‖|g⟩⟨g|_1 U_qee(s_2) U_qee(s_1) (|π̄⟩|v₀⟩|0⟩)‖² = 2696/10000 < 2837/10000`
(`= ‖|g⟩⟨g|_1 Π_0 U_qee(s_2) Π_0 U_qee(s_1) (|π̄⟩|v₀⟩|0⟩)‖²`). -/
theorem counterexample_line339_shared_reg3 :
    let s : Set.Icc (0 : ℝ) 1 := ⟨24 / 25, by norm_num, by norm_num⟩
    let U : Matrix ((Fin 2 × Fin 2) × ZMod (2 ^ 1)) ((Fin 2 × Fin 2) × ZMod (2 ^ 1)) ℂ :=
      (qpeUnitary (walkOperator (interpolatedChain k2Chain {1} s) (0 : Fin 2)) 1 :
        Matrix ((Fin 2 × Fin 2) × ZMod (2 ^ 1)) ((Fin 2 × Fin 2) × ZMod (2 ^ 1)) ℂ)
    let Ψ₀ : EuclideanSpace ℂ ((Fin 2 × Fin 2) × ZMod (2 ^ 1)) :=
      prodState (prodState (unmarkedStationary k2Stationary (1 : Fin 2)) (ket (0 : Fin 2)))
        (ket (0 : ZMod (2 ^ 1)))
    let Ψ_unproj := applyMatrix U (applyMatrix U Ψ₀)
    let Ψ_proj := projAncilla (0 : ZMod (2 ^ 1))
      (applyMatrix U (projAncilla (0 : ZMod (2 ^ 1)) (applyMatrix U Ψ₀)))
    measureProb Ψ_unproj (Finset.univ.filter fun p ↦ p.1.1 = 1) <
      measureProb Ψ_proj (Finset.univ.filter fun p ↦ p.1.1 = 1) := by
  intro s U Ψ₀ Ψ_unproj Ψ_proj
  set W : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ :=
    (walkOperator (interpolatedChain k2Chain {1} s) (0 : Fin 2) :
      Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ)
  have hU_entry : ∀ (x y : Fin 2 × Fin 2) (a b : ZMod (2 ^ 1)),
      U (x, a) (y, b) =
        if a = b then ((1 : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ) x y + W x y) / 2
        else ((1 : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ) x y - W x y) / 2 := by
    intro x y a b
    have hqft : ∀ (j k : ZMod (2 ^ 1)),
        (qft (2 ^ 1) : Matrix (ZMod (2 ^ 1)) (ZMod (2 ^ 1)) ℂ) j k =
          if j = 1 ∧ k = 1 then -((Real.sqrt 2 : ℂ)⁻¹) else ((Real.sqrt 2 : ℂ)⁻¹) := by
      intro j k
      rw [qft_apply_eq_exp]
      have hcard : ((2 ^ 1 : ℕ) : ℂ) = 2 := by norm_num
      have hrt : (Real.sqrt (2 ^ 1 : ℕ) : ℂ) = (Real.sqrt 2 : ℂ) := by norm_num
      have hval0 : (0 : ZMod (2 ^ 1)).val = 0 := rfl
      have hval1 : (1 : ZMod (2 ^ 1)).val = 1 := by decide
      have hne01 : (0 : ZMod (2 ^ 1)) ≠ 1 := by decide
      rw [hcard, hrt]
      rcases (by revert j; decide : j = 0 ∨ j = 1) with rfl | rfl <;>
        rcases (by revert k; decide : k = 0 ∨ k = 1) with rfl | rfl
      · simp only [hval0, Nat.cast_zero, mul_zero, zero_div, Complex.exp_zero, hne01, and_self,
          ↓reduceIte, one_div]
      · simp only [hval0, Nat.cast_zero, mul_zero, zero_mul, zero_div, Complex.exp_zero, hne01,
          false_and, ↓reduceIte, one_div]
      · simp only [hval0, Nat.cast_zero, mul_zero, zero_div, Complex.exp_zero, hne01, and_false,
          ↓reduceIte, one_div]
      · rw [hval1]
        have harg : (2 : ℂ) * Real.pi * Complex.I * (1 : ℕ) * (1 : ℕ) / 2 =
            Real.pi * Complex.I := by push_cast; ring
        rw [harg, Complex.exp_pi_mul_I]
        simp only [and_self, ↓reduceIte, div_eq_mul_inv, neg_one_mul]
    have hqft_inv : ∀ (j k : ZMod (2 ^ 1)),
        (((qft (2 ^ 1))⁻¹ : Matrix.unitaryGroup (ZMod (2 ^ 1)) ℂ) : Matrix _ _ ℂ) j k =
          if j = 1 ∧ k = 1 then -((Real.sqrt 2 : ℂ)⁻¹) else ((Real.sqrt 2 : ℂ)⁻¹) := by
      intro j k
      change star ((qft (2 ^ 1) : Matrix _ _ ℂ) k j) = _
      rw [hqft k j]
      have hconj_rt : star ((Real.sqrt 2 : ℂ)⁻¹) = (Real.sqrt 2 : ℂ)⁻¹ := by
        rw [star_inv₀, Complex.star_def, Complex.conj_ofReal]
      by_cases h : k = 1 ∧ j = 1
      · simp only [h.1, h.2, and_self, ↓reduceIte, star_neg, hconj_rt]
      · have h' : ¬(j = 1 ∧ k = 1) := fun ⟨hj, hk⟩ ↦ h ⟨hk, hj⟩
        simp only [h, h', ↓reduceIte, hconj_rt]
    have hsqrt2 : ((Real.sqrt 2 : ℂ)⁻¹) * ((Real.sqrt 2 : ℂ)⁻¹) = (2 : ℂ)⁻¹ := by
      simpa using Cslib.Quantum.sqrt_inv_mul_sqrt_inv 2
    have hzmod_cases : ∀ c : ZMod (2 ^ 1), c = 0 ∨ c = 1 := by decide
    have hzmod_sum : ∀ f : ZMod (2 ^ 1) → ℂ, ∑ m : ZMod (2 ^ 1), f m = f 0 + f 1 := fun f ↦ by
      rw [show (Finset.univ : Finset (ZMod (2 ^ 1))) = {0, 1} by decide,
        Finset.sum_pair (by decide)]
    have hstep1 : ∀ (z : Fin 2 × Fin 2) (m : ZMod (2 ^ 1)),
        ((kroneckerUnitary (1 : Matrix.unitaryGroup (Fin 2 × Fin 2) ℂ) (qft (2 ^ 1))⁻¹ *
          ctrlPow (walkOperator (interpolatedChain k2Chain {1} s) (0 : Fin 2)) (2 ^ 1) :
          Matrix.unitaryGroup ((Fin 2 × Fin 2) × ZMod (2 ^ 1)) ℂ) :
          Matrix ((Fin 2 × Fin 2) × ZMod (2 ^ 1)) ((Fin 2 × Fin 2) × ZMod (2 ^ 1)) ℂ)
          (x, a) (z, m) =
        (((qft (2 ^ 1))⁻¹ : Matrix.unitaryGroup (ZMod (2 ^ 1)) ℂ) :
            Matrix (ZMod (2 ^ 1)) (ZMod (2 ^ 1)) ℂ) a m *
          (W ^ m.val) x z := by
      intro z m
      rw [Submonoid.coe_mul, Matrix.mul_apply, Fintype.sum_prod_type]
      simp only [kroneckerUnitary_apply, OneMemClass.coe_one, ctrlPow_apply, Matrix.one_apply]
      have hx_term : ∀ u : Fin 2 × Fin 2,
          (∑ c : ZMod (2 ^ 1),
            (if x = u then (1 : ℂ) else 0) *
              (((qft (2 ^ 1))⁻¹ : Matrix.unitaryGroup (ZMod (2 ^ 1)) ℂ) :
                Matrix (ZMod (2 ^ 1)) (ZMod (2 ^ 1)) ℂ) a c *
              (if c = m then (W ^ c.val) u z else 0)) =
          if u = x then
            (((qft (2 ^ 1))⁻¹ : Matrix.unitaryGroup (ZMod (2 ^ 1)) ℂ) :
              Matrix (ZMod (2 ^ 1)) (ZMod (2 ^ 1)) ℂ) a m *
              (W ^ m.val) x z
          else 0 := by
        intro u
        by_cases hux : u = x
        · subst hux
          simp only [↓reduceIte, one_mul, mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ]
        · simp [hux, Ne.symm hux]
      rw [Finset.sum_congr rfl fun u _ ↦ hx_term u, Finset.sum_ite_eq']
      simp only [Finset.mem_univ, ↓reduceIte]
    have hstep2 : U (x, a) (y, b) =
        ∑ m : ZMod (2 ^ 1),
          (((qft (2 ^ 1))⁻¹ : Matrix.unitaryGroup (ZMod (2 ^ 1)) ℂ) :
              Matrix (ZMod (2 ^ 1)) (ZMod (2 ^ 1)) ℂ) a m *
            (W ^ m.val) x y *
            (qft (2 ^ 1) : Matrix (ZMod (2 ^ 1)) (ZMod (2 ^ 1)) ℂ) m b := by
      dsimp [U]; rw [qpeUnitary_eq, Submonoid.coe_mul, Matrix.mul_apply, Fintype.sum_prod_type]
      have hz_term : ∀ z : Fin 2 × Fin 2,
          (∑ m : ZMod (2 ^ 1),
            ((kroneckerUnitary (1 : Matrix.unitaryGroup (Fin 2 × Fin 2) ℂ) (qft (2 ^ 1))⁻¹ *
              ctrlPow (walkOperator (interpolatedChain k2Chain {1} s) (0 : Fin 2)) (2 ^ 1) :
              Matrix.unitaryGroup ((Fin 2 × Fin 2) × ZMod (2 ^ 1)) ℂ) :
              Matrix ((Fin 2 × Fin 2) × ZMod (2 ^ 1)) ((Fin 2 × Fin 2) × ZMod (2 ^ 1)) ℂ)
              (x, a) (z, m) *
            (kroneckerUnitary (1 : Matrix.unitaryGroup (Fin 2 × Fin 2) ℂ) (qft (2 ^ 1)) :
              Matrix ((Fin 2 × Fin 2) × ZMod (2 ^ 1)) ((Fin 2 × Fin 2) × ZMod (2 ^ 1)) ℂ)
              (z, m) (y, b)) =
          if z = y then
            ∑ m : ZMod (2 ^ 1),
              (((qft (2 ^ 1))⁻¹ : Matrix.unitaryGroup (ZMod (2 ^ 1)) ℂ) :
                  Matrix (ZMod (2 ^ 1)) (ZMod (2 ^ 1)) ℂ) a m *
                (W ^ m.val) x y *
                (qft (2 ^ 1) : Matrix (ZMod (2 ^ 1)) (ZMod (2 ^ 1)) ℂ) m b
          else 0 := by
        intro z
        by_cases hzy : z = y
        · subst hzy
          simp only [↓reduceIte]
          refine Finset.sum_congr rfl fun m _ ↦ ?_
          rw [hstep1 z m, kroneckerUnitary_apply, OneMemClass.coe_one, Matrix.one_apply]
          simp only [↓reduceIte, one_mul]
        · simp only [hzy, ↓reduceIte]
          refine Finset.sum_eq_zero fun m _ ↦ ?_
          rw [kroneckerUnitary_apply, OneMemClass.coe_one, Matrix.one_apply]
          simp only [hzy, ↓reduceIte, zero_mul, mul_zero]
      refine (Finset.sum_congr rfl fun z _ ↦ hz_term z).trans ?_
      rw [Finset.sum_ite_eq']
      simp only [Finset.mem_univ, ↓reduceIte]; rfl
    rw [hstep2, hzmod_sum]
    have hval0 : (0 : ZMod (2 ^ 1)).val = 0 := rfl
    have hval1 : (1 : ZMod (2 ^ 1)).val = 1 := by decide
    have hne01 : (0 : ZMod (2 ^ 1)) ≠ 1 := by decide
    have hne10 : (1 : ZMod (2 ^ 1)) ≠ 0 := by decide
    rw [hval0, hval1, pow_zero, pow_one (a := W), hqft_inv, hqft_inv, hqft, hqft]
    rcases hzmod_cases a with rfl | rfl <;> rcases hzmod_cases b with rfl | rfl <;>
      simp only [hne01, hne10, and_false, false_and, and_self, ↓reduceIte]
    · calc _ = ((1 : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ) x y + W x y) *
            ((Real.sqrt 2 : ℂ)⁻¹ * (Real.sqrt 2 : ℂ)⁻¹) := by ring
        _ = _ := by rw [hsqrt2]; ring
    · calc _ = ((1 : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ) x y - W x y) *
            ((Real.sqrt 2 : ℂ)⁻¹ * (Real.sqrt 2 : ℂ)⁻¹) := by ring
        _ = _ := by rw [hsqrt2]; ring
    · calc _ = ((1 : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ) x y - W x y) *
            ((Real.sqrt 2 : ℂ)⁻¹ * (Real.sqrt 2 : ℂ)⁻¹) := by ring
        _ = _ := by rw [hsqrt2]; ring
    · calc _ = ((1 : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ) x y + W x y) *
            ((Real.sqrt 2 : ℂ)⁻¹ * (Real.sqrt 2 : ℂ)⁻¹) := by ring
        _ = _ := by rw [hsqrt2]; ring
  have hΨ₀ : ∀ p : (Fin 2 × Fin 2) × ZMod (2 ^ 1),
      Ψ₀.ofLp p = if p = ((0, 0), 0) then 1 else 0 := by
    have hzmod_cases : ∀ c : ZMod (2 ^ 1), c = 0 ∨ c = 1 := by decide
    intro ⟨⟨a, b⟩, c⟩
    dsimp [Ψ₀]
    rw [prodState_apply, prodState_apply, unmarkedStationary_apply, ket_apply, ket_apply,
      k2Stationary_apply_toReal, k2Stationary_apply_toReal]
    fin_cases a <;> fin_cases b <;> rcases hzmod_cases c with rfl | rfl
    · simp only [Fin.zero_eta, Fin.isValue, show (0 : Fin 2) ≠ 1 by decide, ↓reduceIte, mul_one]
      norm_num
    all_goals simp [Fin.isValue]
  have hW := k2_walkOperator_24_25
  rcases hW with ⟨⟨h00_00, h00_01, h00_10, h00_11⟩, ⟨h01_00, h01_01, h01_10, h01_11⟩,
    ⟨h10_00, h10_01, h10_10, h10_11⟩, ⟨h11_00, h11_01, h11_10, h11_11⟩⟩
  have hUΨ₀ : ∀ (x : Fin 2 × Fin 2) (a : ZMod (2 ^ 1)),
      (applyMatrix U Ψ₀).ofLp (x, a) =
        if a = 0 then ((1 : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ) x (0, 0) + W x (0, 0)) / 2
        else ((1 : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ) x (0, 0) - W x (0, 0)) / 2 := by
    intro x a
    rw [applyMatrix_apply, Matrix.mulVec, dotProduct]
    have ht : ∀ p : (Fin 2 × Fin 2) × ZMod (2 ^ 1),
        U (x, a) p * Ψ₀.ofLp p = if p = ((0, 0), 0) then U (x, a) ((0, 0), 0) else 0 := by
      intro p; rw [hΨ₀ p]; split_ifs with hp
      · subst hp; ring
      · ring
    simp_rw [ht]
    rw [Finset.sum_ite_eq']
    simp only [Finset.mem_univ, ↓reduceIte]
    exact hU_entry x (0, 0) a 0
  have hz_c : ∀ g : ZMod (2 ^ 1) → ℂ, ∑ c : ZMod (2 ^ 1), g c = g 0 + g 1 := fun g ↦ by
    rw [show (Finset.univ : Finset (ZMod (2 ^ 1))) = {0, 1} by decide, Finset.sum_pair (by decide)]
  have hsum_all_real : ∀ f : (Fin 2 × Fin 2) × ZMod (2 ^ 1) → ℝ,
      ∑ p : (Fin 2 × Fin 2) × ZMod (2 ^ 1), f p =
        f ((0, 0), 0) + f ((0, 1), 0) + f ((1, 0), 0) + f ((1, 1), 0) +
        f ((0, 0), 1) + f ((0, 1), 1) + f ((1, 0), 1) + f ((1, 1), 1) := by
    intro f
    rw [Fintype.sum_prod_type, Fintype.sum_prod_type]
    have hz : ∀ g : ZMod (2 ^ 1) → ℝ, ∑ c : ZMod (2 ^ 1), g c = g 0 + g 1 := fun g ↦ by
      rw [show (Finset.univ : Finset (ZMod (2 ^ 1))) = {0, 1} by decide,
        Finset.sum_pair (by decide)]
    simp only [Fin.sum_univ_two, hz]; ring
  have hne10 : ((1, 0) : Fin 2 × Fin 2) ≠ (0, 0) ∧ ((1, 0) : Fin 2 × Fin 2) ≠ (0, 1) ∧
      ((1, 0) : Fin 2 × Fin 2) ≠ (1, 1) ∧ ((1, 1) : Fin 2 × Fin 2) ≠ (0, 0) ∧
      ((1, 1) : Fin 2 × Fin 2) ≠ (0, 1) ∧ ((1, 1) : Fin 2 × Fin 2) ≠ (1, 0) ∧
      ((0, 1) : Fin 2 × Fin 2) ≠ (0, 0) ∧ (1 : ZMod (2 ^ 1)) ≠ 0 ∧ (0 : ZMod (2 ^ 1)) ≠ 1 := by
    decide
  have hunproj : Ψ_unproj.ofLp ((1, 0), 0) = 37 / 250 ∧
      Ψ_unproj.ofLp ((1, 1), 0) = 42 / 125 ∧
      Ψ_unproj.ofLp ((1, 0), 1) = -(37 / 250) ∧
      Ψ_unproj.ofLp ((1, 1), 1) = -(42 / 125) := by
    refine ⟨?_, ?_, ?_, ?_⟩ <;>
      (dsimp only [Ψ_unproj]; rw [applyMatrix_apply, Matrix.mulVec, dotProduct,
        Fintype.sum_prod_type, Fintype.sum_prod_type];
       simp only [Fin.sum_univ_two, hz_c, hU_entry, hUΨ₀, ↓reduceIte, hne10, Matrix.one_apply,
         W, s, h00_00, h01_00, h10_00, h10_01, h10_10, h10_11, h11_00, h11_01, h11_10, h11_11];
       norm_num)
  have hproj : Ψ_proj.ofLp ((1, 0), 0) = 31 / 250 ∧
      Ψ_proj.ofLp ((1, 1), 0) = 259 / 500 ∧
      Ψ_proj.ofLp ((1, 0), 1) = 0 ∧
      Ψ_proj.ofLp ((1, 1), 1) = 0 := by
    refine ⟨?_, ?_, by simp [Ψ_proj], by simp [Ψ_proj]⟩ <;>
      (dsimp only [Ψ_proj]; rw [projAncilla_apply]; simp only [↓reduceIte];
       rw [applyMatrix_apply, Matrix.mulVec, dotProduct, Fintype.sum_prod_type,
         Fintype.sum_prod_type];
       simp only [Fin.sum_univ_two, hz_c, projAncilla_apply, hU_entry, hUΨ₀, ↓reduceIte, hne10,
         Matrix.one_apply, W, s, h00_00, h01_00, h10_00, h10_01, h10_10, h10_11, h11_00, h11_01,
         h11_10, h11_11];
       norm_num)
  unfold measureProb
  rw [Finset.sum_filter, Finset.sum_filter, hsum_all_real, hsum_all_real]
  simp only [show (0 : Fin 2) ≠ 1 by decide, ↓reduceIte, hunproj, hproj]
  norm_num

end CounterexampleLine339

end

end Papers.arxiv_2209_04162
