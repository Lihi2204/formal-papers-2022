module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jonas Jäger, Roman V. Krems, "Universal
   expressiveness of variational quantum classifiers and quantum kernels for support vector
   machines", arXiv:2207.05865v2, https://arxiv.org/abs/2207.05865v2, DOI:
   https://doi.org/10.1038/s41467-023-36144-5. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2207_05865.Defs
public import Papers.arxiv_2207_05865.Gadgets
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# `k`-Forrelation Fixed-Ansatz Parameterized Quantum Circuit

This module formalizes the fixed-ansatz implementation of the `k`-Forrelation feature map
from Jäger and Krems (`arXiv:2207.05865`, `main.tex:449-465`):

- **Data-encoded rotation angle** (`main.tex:457`): `ansatzAngle x J`, proved equal to `π` when
  `monomialSupport x = J` and `0` otherwise (`ansatzAngle_eq_ite`).
- **Symmetric multi-controlled phase-shift gate** (`main.tex:454`): `multiControlledPhase J lam`,
  satisfying `multiControlledPhase J 0 = 1` and `multiControlledPhase J π = U_{f_J}`, together
  with a note (`blochControlledRz_pi_ne_diagCZ`) documenting that the symmetric convention
  `R_Z(0) = I`, `R_Z(π) = Z` requires the phase-shift gate `P(λ) = diag(1, e^{iλ})` rather than
  the Bloch rotation `e^{-iλZ/2}`.
- **Exact circuit reproduction and polynomial gate count** (`main.tex:454-464`):
  `fixedAnsatzCircuit_eq_unitary`, `card_fixedAnsatzSubsets`, and `fixedAnsatz_gateCount_le`
  (`k * (C(n, 1) + C(n, 2) + C(n, 3)) ≤ k * n³`).
-/

public section

namespace Papers.arxiv_2207_05865

open Matrix Finset BigOperators

/-! ### Auxiliary `noncommProd` helpers -/

private theorem noncommProd_eq_one_of_eq_one {α M : Type*} [Monoid M]
    (S : Finset α) (f : α → M) (hc : (S : Set α).Pairwise (Function.onFun Commute f))
    (h1 : ∀ a ∈ S, f a = 1) : S.noncommProd f hc = 1 := by
  classical
  induction S using Finset.induction_on with
  | empty => exact Finset.noncommProd_empty f hc
  | @insert x s hx ih =>
    have hc' : (s : Set α).Pairwise (Function.onFun Commute f) :=
      hc.mono (by intro a ha; exact Finset.mem_insert_of_mem ha)
    rw [Finset.noncommProd_insert_of_notMem s x f hc hx,
      h1 x (mem_insert_self x s), one_mul,
      ih hc' (fun a ha => h1 a (mem_insert_of_mem ha))]

private theorem noncommProd_eq_single {α M : Type*} [Monoid M]
    (S : Finset α) (f : α → M) (hc : (S : Set α).Pairwise (Function.onFun Commute f))
    (a : α) (ha : a ∈ S) (h1 : ∀ b ∈ S, b ≠ a → f b = 1) :
    S.noncommProd f hc = f a := by
  classical
  induction S using Finset.induction_on with
  | empty => exact absurd ha (notMem_empty a)
  | @insert x s hx ih =>
    have hc' : (s : Set α).Pairwise (Function.onFun Commute f) :=
      hc.mono (by intro b hb; exact Finset.mem_insert_of_mem hb)
    rw [Finset.noncommProd_insert_of_notMem s x f hc hx]
    by_cases hxa : x = a
    · subst hxa
      rw [noncommProd_eq_one_of_eq_one s f hc' (fun b hb =>
        h1 b (mem_insert_of_mem hb) (fun h => hx (h ▸ hb))), mul_one]
    · have ha' : a ∈ s := by
        rcases Finset.mem_insert.mp ha with rfl | h
        · exact absurd rfl hxa
        · exact h
      rw [h1 x (mem_insert_self x s) hxa, one_mul,
        ih hc' ha' (fun b hb hba => h1 b (mem_insert_of_mem hb) hba)]

/-! ### `k`-Forrelation Fixed Ansatz (`main.tex:449-465`) -/

/-- Data-encoded rotation angle `λ(x, J) = π ∏_{j ∈ J} x_j ∏_{l ∉ J} (1 - x_l)`
(`main.tex:457`). -/
noncomputable def ansatzAngle {n : ℕ} (x : Fin n → Bool) (J : Finset (Fin n)) : ℝ :=
  Real.pi * (∏ j ∈ J, if x j then (1 : ℝ) else 0) *
    (∏ l ∈ Finset.univ \ J, if x l then (0 : ℝ) else 1)

/-- `ansatzAngle x J` equals `π` if `monomialSupport x = J` and `0` otherwise (`main.tex:459`). -/
theorem ansatzAngle_eq_ite {n : ℕ} (x : Fin n → Bool) (J : Finset (Fin n)) :
    ansatzAngle x J = if monomialSupport x = J then Real.pi else 0 := by
  unfold ansatzAngle
  by_cases hJ : monomialSupport x = J
  · rw [ite_eq_left hJ]
    have h1 : (∏ j ∈ J, if x j then (1 : ℝ) else 0) = 1 :=
      Finset.prod_eq_one fun j hj => by
        rw [← hJ, mem_monomialSupport_iff] at hj
        simp [hj]
    have h2 : (∏ l ∈ Finset.univ \ J, if x l then (0 : ℝ) else 1) = 1 :=
      Finset.prod_eq_one fun l hl => by
        have hnot : l ∉ monomialSupport x := by
          rw [hJ]; exact (Finset.mem_sdiff.mp hl).2
        rw [mem_monomialSupport_iff] at hnot
        have hfalse : x l = false := Bool.eq_false_iff.mpr hnot
        simp [hfalse]
    rw [h1, h2, mul_one, mul_one]
  · rw [ite_eq_right hJ]
    have hsym : (∃ j ∈ J, x j = false) ∨ (∃ l ∈ Finset.univ \ J, x l = true) := by
      by_contra h
      push Not at h
      apply hJ
      ext r
      rw [mem_monomialSupport_iff]
      constructor
      · intro hrt
        by_contra hrJ
        exact h.2 r (Finset.mem_sdiff.mpr ⟨mem_univ r, hrJ⟩) hrt
      · intro hrJ
        exact Bool.eq_true_of_not_eq_false (h.1 r hrJ)
    rcases hsym with ⟨j, hj, hxf⟩ | ⟨l, hl, hxt⟩
    · have h1 : (∏ r ∈ J, if x r then (1 : ℝ) else 0) = 0 :=
        Finset.prod_eq_zero hj (by simp [hxf])
      rw [h1, mul_zero, zero_mul]
    · have h2 : (∏ r ∈ Finset.univ \ J, if x r then (0 : ℝ) else 1) = 0 :=
        Finset.prod_eq_zero hl (by simp [hxt])
      rw [h2, mul_zero]

/-- Symmetric multi-controlled phase-shift gate `C^{|J|-1} P(λ)` acting on qubits `J` via
`|z⟩ ↦ e^{iλ} |z⟩` when `J` is nonempty and `z_j = 1` for all `j ∈ J`, and `|z⟩` otherwise
(`main.tex:454`). -/
noncomputable def multiControlledPhase {n : ℕ} (J : Finset (Fin n)) (lam : ℝ) :
    unitaryGroup (Fin n → Bool) ℂ :=
  ⟨Matrix.diagonal fun z =>
    if J.Nonempty ∧ ∀ j ∈ J, z j = true then Complex.exp (Complex.I * (lam : ℂ)) else 1, by
    rw [Matrix.mem_unitaryGroup_iff]
    ext y x
    rw [Matrix.mul_apply, Matrix.one_apply]
    simp only [Matrix.star_apply, Matrix.diagonal_apply, Complex.star_def]
    by_cases hyx : y = x
    · subst hyx
      rw [ite_eq_left rfl, Finset.sum_eq_single y]
      · simp only [↓reduceIte]
        split_ifs
        · rw [← Complex.exp_conj, map_mul, Complex.conj_I, Complex.conj_ofReal,
            ← Complex.exp_add]
          simp
        · simp
      · intro z _ hzy
        rw [ite_eq_right (Ne.symm hzy), zero_mul]
      · intro hy; exact absurd (mem_univ y) hy
    · rw [ite_eq_right hyx]
      refine sum_eq_zero fun z _ => ?_
      by_cases hyz : y = z
      · subst hyz; simp [Ne.symm hyx]
      · simp [hyz]⟩

theorem multiControlledPhase_apply {n : ℕ} (J : Finset (Fin n)) (lam : ℝ)
    (y x : Fin n → Bool) :
    (multiControlledPhase J lam : Matrix (Fin n → Bool) (Fin n → Bool) ℂ) y x =
      if y = x then
        (if J.Nonempty ∧ ∀ j ∈ J, y j = true then Complex.exp (Complex.I * (lam : ℂ)) else 1)
      else 0 := by
  simp [multiControlledPhase, Matrix.diagonal_apply]

theorem multiControlledPhase_zero {n : ℕ} (J : Finset (Fin n)) :
    multiControlledPhase J 0 = 1 := by
  apply Subtype.ext; ext y x
  rw [multiControlledPhase_apply]
  change _ = (1 : Matrix (Fin n → Bool) (Fin n → Bool) ℂ) y x
  rw [Matrix.one_apply]
  by_cases hyx : y = x
  · rw [ite_eq_left hyx, ite_eq_left hyx]
    split_ifs <;> simp
  · rw [ite_eq_right hyx, ite_eq_right hyx]

theorem multiControlledPhase_pi {n : ℕ} {J : Finset (Fin n)} (hJ : J.Nonempty) :
    multiControlledPhase J Real.pi =
      diagPhaseUnitary (monomialBoolFun (rowOfFinset J)) (monomialBoolFun_isSignValued _) := by
  apply Subtype.ext; ext y x
  rw [multiControlledPhase_apply, diagPhaseUnitary_apply]
  by_cases hyx : y = x
  · rw [ite_eq_left hyx, ite_eq_left hyx,
      monomialBoolFun_of_nonempty (by rwa [monomialSupport_rowOfFinset]),
      monomialSupport_rowOfFinset]
    by_cases hall : ∀ j ∈ J, y j = true
    · rw [ite_eq_left ⟨hJ, hall⟩, ite_eq_left hall, mul_comm, Complex.exp_pi_mul_I]
      norm_num
    · rw [ite_eq_right (fun h => hall h.2), ite_eq_right hall]
      norm_num
  · rw [ite_eq_right hyx, ite_eq_right hyx]

theorem multiControlledPhase_comm {n : ℕ} (J₁ J₂ : Finset (Fin n)) (lam₁ lam₂ : ℝ) :
    multiControlledPhase J₁ lam₁ * multiControlledPhase J₂ lam₂ =
      multiControlledPhase J₂ lam₂ * multiControlledPhase J₁ lam₁ := by
  apply Subtype.ext; ext y x
  simp only [Submonoid.coe_mul, multiControlledPhase, Matrix.diagonal_mul_diagonal]
  by_cases hyx : y = x
  · subst hyx; simp only [Matrix.diagonal_apply_eq]; ring
  · simp [Matrix.diagonal_apply_ne, hyx]

/-- **Phase-shift vs. Bloch `R_Z` note (`main.tex:454`)**: the controlled Bloch rotation
`diag(1, 1, e^{-iλ/2}, e^{iλ/2})` at `λ = π` has entry `-i ≠ 1` on `|10⟩` (hence is not `CZ`),
so the symmetric gate convention `R_Z(0) = I`, `R_Z(π) = Z` in `main.tex:454` refers to the
phase-shift gate `P(λ) = diag(1, e^{iλ})` formalized by `multiControlledPhase`. -/
theorem blochControlledRz_pi_ne_diagCZ :
    Complex.exp (-Complex.I * (Real.pi : ℂ) / 2) ≠ (1 : ℂ) := by
  have h : Complex.exp (-Complex.I * (Real.pi : ℂ) / 2) = -Complex.I := by
    have heq : -Complex.I * (Real.pi : ℂ) / 2 = -((Real.pi : ℂ) / 2 * Complex.I) := by ring
    rw [heq, Complex.exp_neg, Complex.exp_pi_div_two_mul_I]
    simp
  rw [h]
  intro heq
  have him := congrArg Complex.im heq
  norm_num at him

/-- All nonempty qubit subsets of size `1, 2, 3` in the fixed ansatz (`main.tex:454`). -/
def fixedAnsatzSubsets (n : ℕ) : Finset (Finset (Fin n)) :=
  Finset.univ.filter (fun J => 1 ≤ J.card ∧ J.card ≤ 3)

/-- Exact gate count per layer of the fixed ansatz: `C(n, 1) + C(n, 2) + C(n, 3)`
(`main.tex:454`). -/
theorem card_fixedAnsatzSubsets (n : ℕ) :
    (fixedAnsatzSubsets n).card = n.choose 1 + n.choose 2 + n.choose 3 := by
  have hunion :
      fixedAnsatzSubsets n =
        Finset.powersetCard 1 (Finset.univ : Finset (Fin n)) ∪
          Finset.powersetCard 2 (Finset.univ : Finset (Fin n)) ∪
          Finset.powersetCard 3 (Finset.univ : Finset (Fin n)) := by
    ext J
    simp only [fixedAnsatzSubsets, mem_filter, mem_univ, true_and, mem_union, mem_powersetCard,
      subset_univ, true_and]
    omega
  have hd12 :
      Disjoint (Finset.powersetCard 1 (Finset.univ : Finset (Fin n)))
        (Finset.powersetCard 2 (Finset.univ : Finset (Fin n))) :=
    Finset.disjoint_left.mpr fun J h1 h2 => by
      have c1 := (Finset.mem_powersetCard.mp h1).2
      have c2 := (Finset.mem_powersetCard.mp h2).2
      omega
  have hd12_3 :
      Disjoint
        (Finset.powersetCard 1 (Finset.univ : Finset (Fin n)) ∪
          Finset.powersetCard 2 (Finset.univ : Finset (Fin n)))
        (Finset.powersetCard 3 (Finset.univ : Finset (Fin n))) :=
    Finset.disjoint_left.mpr fun J h12 h3 => by
      have c3 := (Finset.mem_powersetCard.mp h3).2
      rcases Finset.mem_union.mp h12 with h1 | h2
      · have c1 := (Finset.mem_powersetCard.mp h1).2; omega
      · have c2 := (Finset.mem_powersetCard.mp h2).2; omega
  rw [hunion, Finset.card_union_of_disjoint hd12_3, Finset.card_union_of_disjoint hd12,
    Finset.card_powersetCard, Finset.card_powersetCard, Finset.card_powersetCard,
    Finset.card_univ, Fintype.card_fin]

/-- Polynomial gate-count bound: for `n ≥ 1`, each fixed-ansatz layer uses at most `n³` gates, so
`k` layers use `k * (C(n, 1) + C(n, 2) + C(n, 3)) ≤ k * n³` (`main.tex:462`). -/
theorem fixedAnsatz_gateCount_le (n k : ℕ) (hn : 1 ≤ n) :
    k * (fixedAnsatzSubsets n).card ≤ k * n ^ 3 := by
  apply Nat.mul_le_mul_left
  rw [card_fixedAnsatzSubsets]
  rcases lt_or_ge n 2 with hn1 | hn2
  · have h1 : n = 1 := by omega
    subst h1
    decide
  · have h1 : n.choose 1 = n := Nat.choose_one_right n
    have h2 : 2 * n.choose 2 ≤ n * n := by
      rw [Nat.choose_two_right]
      have hmul := Nat.div_mul_le_self (n * (n - 1)) 2
      have hsub : n * (n - 1) ≤ n * n := Nat.mul_le_mul_left n (Nat.sub_le n 1)
      omega
    have h3 : 6 * n.choose 3 ≤ n * n * n := by
      have hrec : n.choose 3 * 6 = n * (n - 1) * (n - 2) := by
        cases n with
        | zero => omega
        | succ a =>
          cases a with
          | zero => omega
          | succ b =>
            cases b with
            | zero => decide
            | succ c =>
              have h := Nat.descFactorial_eq_factorial_mul_choose (c + 3) 3
              simp [Nat.descFactorial_succ, Nat.factorial] at h ⊢
              linarith
      have hle1 : n * (n - 1) * (n - 2) ≤ n * n * n :=
        Nat.mul_le_mul (Nat.mul_le_mul_left n (Nat.sub_le n 1)) (Nat.sub_le n 2)
      omega
    have hcube : n ^ 3 = n * n * n := by ring
    have hsq : 2 * n ≤ n * n := Nat.mul_le_mul_right n hn2
    have hcb : 2 * (n * n) ≤ n * n * n := by
      rw [mul_comm 2]; exact Nat.mul_le_mul_left (n * n) hn2
    omega

/-- One layer of the fixed ansatz (`main.tex:454-459`): product of all
`C(n, 1) + C(n, 2) + C(n, 3)` commuting multi-controlled phase gates with data-encoded angles
`ansatzAngle x J`. -/
noncomputable def fixedAnsatzLayer {n : ℕ} (x : Fin n → Bool) :
    unitaryGroup (Fin n → Bool) ℂ :=
  Finset.noncommProd (fixedAnsatzSubsets n) (fun J => multiControlledPhase J (ansatzAngle x J))
    (fun J₁ _ J₂ _ _ => multiControlledPhase_comm J₁ J₂ _ _)

/-- **Exact faithfulness of the fixed ansatz layer (`main.tex:454-460`)**: for every row `x` with
Hamming weight `≤ 3`, `fixedAnsatzLayer x = diagPhaseUnitary (monomialBoolFun x) _`. -/
theorem fixedAnsatzLayer_eq_diagPhaseUnitary {n : ℕ} {x : Fin n → Bool}
    (hx : (monomialSupport x).card ≤ 3) :
    fixedAnsatzLayer x =
      diagPhaseUnitary (monomialBoolFun x) (monomialBoolFun_isSignValued x) := by
  unfold fixedAnsatzLayer
  by_cases hempty : monomialSupport x = ∅
  · have hall1 : ∀ J ∈ fixedAnsatzSubsets n, multiControlledPhase J (ansatzAngle x J) = 1 := by
      intro J hJ
      have hcard : 1 ≤ J.card := (Finset.mem_filter.mp hJ).2.1
      have hne : monomialSupport x ≠ J := by
        intro h; rw [hempty] at h; rw [← h] at hcard; simp at hcard
      rw [ansatzAngle_eq_ite, ite_eq_right hne, multiControlledPhase_zero]
    have hprod :
        Finset.noncommProd (fixedAnsatzSubsets n)
          (fun J => multiControlledPhase J (ansatzAngle x J))
          (fun J₁ _ J₂ _ _ => multiControlledPhase_comm J₁ J₂ _ _) = 1 :=
      noncommProd_eq_one_of_eq_one (fixedAnsatzSubsets n)
        (fun J => multiControlledPhase J (ansatzAngle x J)) _ hall1
    rw [hprod, ← diagPhaseUnitary_const_one]
    congr 1; funext z
    exact (monomialBoolFun_of_empty hempty z).symm
  · have hne : (monomialSupport x).Nonempty := Finset.nonempty_iff_ne_empty.mpr hempty
    have hmem : monomialSupport x ∈ fixedAnsatzSubsets n := by
      simp only [fixedAnsatzSubsets, mem_filter, mem_univ, true_and]
      exact ⟨Finset.card_pos.mpr hne, hx⟩
    have hprod :
        Finset.noncommProd (fixedAnsatzSubsets n)
          (fun J => multiControlledPhase J (ansatzAngle x J))
          (fun J₁ _ J₂ _ _ => multiControlledPhase_comm J₁ J₂ _ _) =
          multiControlledPhase (monomialSupport x) (ansatzAngle x (monomialSupport x)) :=
      noncommProd_eq_single (fixedAnsatzSubsets n)
        (fun J => multiControlledPhase J (ansatzAngle x J)) _ (monomialSupport x) hmem
        (fun J _ hJ => by
          rw [ansatzAngle_eq_ite, ite_eq_right hJ.symm, multiControlledPhase_zero])
    rw [hprod, ansatzAngle_eq_ite, ite_eq_left rfl, multiControlledPhase_pi hne]
    congr 1
    funext z
    have hrow : rowOfFinset (monomialSupport x) = x := by
      funext j
      rw [rowOfFinset_apply]
      by_cases hj : x j = true
      · simp [mem_monomialSupport_iff, hj]
      · have hfalse : x j = false := Bool.eq_false_iff.mpr hj
        simp [mem_monomialSupport_iff, hfalse]
    rw [hrow]

/-- Full `k`-layer fixed-ansatz quantum circuit implementing `U_{F(inst)}` using `k + 1` Hadamard
layers and `k * (C(n, 1) + C(n, 2) + C(n, 3))` parameterized gates (`main.tex:462`). -/
noncomputable def fixedAnsatzCircuit {n : ℕ} :
    ∀ {k : ℕ}, (Fin k → Fin n → Bool) → unitaryGroup (Fin n → Bool) ℂ
  | 0, _ => hadamardLayer n
  | _ + 1, bs =>
      hadamardLayer n * fixedAnsatzLayer (bs (Fin.last _)) *
        fixedAnsatzCircuit (fun i => bs i.castSucc)

/-- **Exact fixed-ansatz equivalence (`main.tex:451-464`)**: on every restricted
`MultiHotInstance`, the fixed-ansatz parameterized quantum circuit implements `inst.unitary`
identically. -/
theorem fixedAnsatzCircuit_eq_unitary (inst : MultiHotInstance) (hvalid : inst.IsValidRestricted) :
    fixedAnsatzCircuit inst.bits = inst.unitary := by
  rw [MultiHotInstance.unitary_eq]
  rw [MultiHotInstance.isValidRestricted_iff] at hvalid
  have hdeg : ∀ i : Fin inst.k, (monomialSupport (inst.bits i)).card ≤ 3 := hvalid.1
  have hgen : ∀ (m : ℕ) (bs : Fin m → Fin inst.n → Bool)
      (_ : ∀ i, (monomialSupport (bs i)).card ≤ 3),
      fixedAnsatzCircuit bs =
        forrelationUnitary (fun i => monomialBoolFun (bs i))
          (fun i => monomialBoolFun_isSignValued (bs i)) := by
    intro m
    induction m with
    | zero =>
      intro bs _
      rw [fixedAnsatzCircuit, forrelationUnitary_zero]
    | succ m ih =>
      intro bs hbs
      rw [fixedAnsatzCircuit, forrelationUnitary_succ,
        fixedAnsatzLayer_eq_diagPhaseUnitary (hbs (Fin.last m)),
        ih (fun i => bs i.castSucc) (fun i => hbs i.castSucc)]
  rw [hgen inst.k inst.bits hdeg]
  exact forrelationUnitary_congr_len rfl _ _ _ _
    (fun i => (MultiHotInstance.funcs_apply inst i).symm)

end Papers.arxiv_2207_05865
