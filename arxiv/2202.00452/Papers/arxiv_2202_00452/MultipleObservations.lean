module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Naoki Ide, Masayuki Ohzeki, "Sparse Signal
   Reconstruction with QUBO Formulation in l0-regularized Linear Regression", arXiv:2202.00452,
   https://arxiv.org/abs/2202.00452. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2202_00452.SingleObservation

import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Multiple-Observation Group-$\ell_0$ QUBO Formulation (Section II.C, Eqs. (12)–(16))

This module formalizes the multiple-observation binary group-$\ell_0$ QUBO reduction from
Section II.C (Eqs. (12)–(16)) of Naoki Ide and Masayuki Ohzeki, *"Sparse Signal Reconstruction
with QUBO Formulation in $l_0$-regularized Linear Regression"* (`arXiv:2202.00452`), under
standard Lean axioms:

* **Verified discrepancies in literal Eqs. (15) and (16)**:
  - `counterexample_literalGroupL0Formula`: refutes literal Eq. (15)
    $\sum_i (1 - \prod_l (1 - c_{i, l, K-1}))$ at both $B = 0$ and all-ones $B$.
  - `counterexample_literalGroupPenaltyObj`: shows literal Eq. (16) disagrees with $L(B)$ even
    at feasible auxiliaries and omits observation $l = L$ from its $C$-penalty sum.
* **Repaired group-$\ell_0$ binary identity and exact penalty reduction (repaired
  Eqs. (15)–(16))**: `rowL2L0Norm_eq_repairedGroupL0Formula`,
  `repairedGroupPenaltyObj_eq_groupL0Obj_of_constraints`, sharp lower bound
  `groupL0Obj_le_repairedGroupPenaltyObj` for $\lambda_c, \lambda_d \ge 1$, strict separation
  `groupL0Obj_lt_repairedGroupPenaltyObj_of_not_constraints` for $\lambda_c, \lambda_d > 1$, and
  global-minimizer equivalence `isMinOn_repairedGroupPenaltyObj_iff`.
* **Explicit QUBO matrix realization and Ising equivalence**: `groupQuboMatrix`, `groupQuboConst`,
  `repairedGroupPenaltyObj_eq_quboObj_add_const`, and `isMinOn_groupL0Obj_iff_ising`.
* **Non-degenerate witness**: `multipleObservation_witness` matching $L = 2, K = 4,
  \lambda_c = \lambda_d = 3/2$.
-/

public section

open scoped Matrix.Norms.Frobenius

namespace Papers.arxiv_2202_00452

/-! ### 1. Discrepancies in literal Eqs. (15) and (16) (Section II.C) -/

section LiteralCounterexamples

/-- **Counterexample to literal Eq. (15) (Section II.C, line 160)**: with
$c_{i, l, K-1} = \prod_{k=1}^K (1 - b_{i, l, k})$, the paper's literal formula
$\sum_{i=1}^M (1 - \prod_{l=1}^L (1 - c_{i, l, K-1}))$ evaluates to $1$ on $B = 0$ (where
$\|l_2(0)\|_0 = 0$) and to $0$ on all-ones $B$ (where $\|l_2(B w)\|_0 = 1$). -/
theorem counterexample_literalGroupL0Formula :
    let hK : 2 ≤ 2 := le_rfl
    let B0 : Fin 1 → Fin 2 → Fin 2 → ℝ := fun _ _ _ ↦ 0
    let B1 : Fin 1 → Fin 2 → Fin 2 → ℝ := fun _ _ _ ↦ 1
    IsBinaryTensor B0 ∧ IsBinaryTensor B1 ∧
    (rowL2L0Norm (tensorMulVec B0 (unsignedWeights 2)) : ℝ) = 0 ∧
    literalGroupL0Formula hK (canonicalGroupC hK B0) = 1 ∧
    (rowL2L0Norm (tensorMulVec B1 (unsignedWeights 2)) : ℝ) = 1 ∧
    literalGroupL0Formula hK (canonicalGroupC hK B1) = 0 := by
  intro hK B0 B1
  have hB0 : IsBinaryTensor B0 := isBinaryTensor_iff.mpr fun _ _ _ ↦ isBit_zero
  have hB1 : IsBinaryTensor B1 := isBinaryTensor_iff.mpr fun _ _ _ ↦ isBit_one
  have hz0 : tensorMulVec B0 (unsignedWeights 2) = 0 := by
    ext i l
    simp [tensorMulVec_apply, B0, dotProduct]
  have hr0 : (rowL2L0Norm (tensorMulVec B0 (unsignedWeights 2)) : ℝ) = 0 := by
    rw [hz0, rowL2L0Norm_eq_card_rowSupport]
    have hemp : rowSupport (0 : Matrix (Fin 1) (Fin 2) ℝ) = ∅ := by
      ext i; simp [mem_rowSupport_iff]
    simp [hemp]
  have hl0 : literalGroupL0Formula hK (canonicalGroupC hK B0) = 1 := by
    rw [literalGroupL0Formula_eq]
    simp [groupAuxCLast_eq, canonicalGroupC_apply, B0]
  have hr1 : (rowL2L0Norm (tensorMulVec B1 (unsignedWeights 2)) : ℝ) = 1 := by
    rw [rowL2L0Norm_eq_card_rowSupport]
    have huniv : rowSupport (tensorMulVec B1 (unsignedWeights 2)) = Finset.univ := by
      ext i
      simp only [mem_rowSupport_iff, Finset.mem_univ, iff_true]
      refine ⟨0, ?_⟩
      simp [tensorMulVec_apply, B1, dotProduct, unsignedWeights_apply, Fin.sum_univ_two]
      norm_num
    simp [huniv]
  have hl1 : literalGroupL0Formula hK (canonicalGroupC hK B1) = 0 := by
    rw [literalGroupL0Formula_eq]
    simp [groupAuxCLast_eq, canonicalGroupC_apply, B1]
  exact ⟨hB0, hB1, hr0, hl0, hr1, hl1⟩

/-- **Counterexample to literal Eq. (16) (Section II.C, line 166)**: even on $A = 1$, $X = 0$,
$B = 0$ with feasible $C = \text{canonicalGroupC } B$ and $D = 0$ (all penalty terms vanishing),
`literalGroupPenaltyObj` evaluates to $1 \neq 0 = \text{groupL0Obj}$, and moreover changing the
final observation $l = L - 1$ in $C$ does not affect the literal penalty sum. -/
theorem counterexample_literalGroupPenaltyObj :
    let hK : 2 ≤ 2 := le_rfl
    let hL : 2 ≤ 2 := le_rfl
    let A : Matrix (Fin 1) (Fin 1) ℝ := 1
    let X : Matrix (Fin 1) (Fin 2) ℝ := 0
    let B0 : Fin 1 → Fin 2 → Fin 2 → ℝ := fun _ _ _ ↦ 0
    let C0 := canonicalGroupC hK B0
    let D0 : Matrix (Fin 1) (Fin 1) ℝ := 0
    IsBinaryTensor B0 ∧ IsBinaryMat D0 ∧
    groupL0Obj A X (unsignedWeights 2) 1 B0 = 0 ∧
    literalGroupPenaltyObj hK hL A X (unsignedWeights 2) 1 (3 / 2) (3 / 2) B0 C0 D0 = 1 := by
  intro hK hL A X B0 C0 D0
  have hB0 : IsBinaryTensor B0 := isBinaryTensor_iff.mpr fun _ _ _ ↦ isBit_zero
  have hD0 : IsBinaryMat D0 := isBinaryMat_zero
  have hZ0 : tensorMulVec B0 (unsignedWeights 2) = 0 := by
    ext i l; simp [tensorMulVec_apply, B0, dotProduct]
  have hmap0 : (tensorMulVec B0 (unsignedWeights 2)).map (RCLike.ofReal (K := ℝ)) = 0 := by
    rw [hZ0]; ext _ _; simp
  have hr0 : rowL2L0Norm (tensorMulVec B0 (unsignedWeights 2)) = 0 := by
    rw [hZ0, rowL2L0Norm_eq_card_rowSupport]
    have hemp : rowSupport (0 : Matrix (Fin 1) (Fin 2) ℝ) = ∅ := by
      ext i; simp [mem_rowSupport_iff]
    simp [hemp]
  have hG : groupL0Obj A X (unsignedWeights 2) 1 B0 = 0 := by
    rw [groupL0Obj_eq, hmap0, hr0]
    simp [X]
  have hLval :
      literalGroupPenaltyObj hK hL A X (unsignedWeights 2) 1 (3 / 2) (3 / 2) B0 C0 D0 = 1 := by
    rw [literalGroupPenaltyObj_eq, hmap0]
    have hnorm0 : ‖X - A * (0 : Matrix (Fin 1) (Fin 2) ℝ)‖ = 0 := by simp [X]
    have hcv : groupAuxCVal hK B0 C0 0 0 0 = 1 := by
      rw [groupAuxCVal_of_eq_zero hK B0 C0 0 0 rfl]
      simp [B0]
    rw [hnorm0]
    simp [rosenbergPenalty_eq, groupAuxCLast_eq, canonicalGroupC_apply, B0, C0, D0, hcv]
    norm_num
  exact ⟨hB0, hD0, hG, hLval⟩

end LiteralCounterexamples

/-! ### 2. Repaired group-$\ell_0$ binary identity and exact penalty equivalence -/

section RepairedGroupPenalty

/-- `canonicalGroupC hK B` is binary whenever `B` is binary. -/
lemma canonicalGroupC_isBinaryTensor {M L K : ℕ} (hK : 2 ≤ K)
    {B : Fin M → Fin L → Fin K → ℝ} (hB : IsBinaryTensor B) :
    IsBinaryTensor (canonicalGroupC hK B) := by
  rw [isBinaryTensor_iff]
  intro i l k
  rw [canonicalGroupC_apply]
  exact isBit_prod Finset.univ fun j _ ↦ ((isBinaryTensor_iff.mp hB) i l ⟨j.1, by omega⟩).one_sub

/-- `groupAuxCVal` is binary whenever `B` and `C` are binary. -/
lemma groupAuxCVal_isBit {M L K : ℕ} (hK : 2 ≤ K)
    {B : Fin M → Fin L → Fin K → ℝ} {C : Fin M → Fin L → Fin (K - 1) → ℝ}
    (hB : IsBinaryTensor B) (hC : IsBinaryTensor C) (i : Fin M) (l : Fin L) (k : Fin K) :
    IsBit (groupAuxCVal hK B C i l k) := by
  by_cases hk : k.1 = 0
  · rw [groupAuxCVal_of_eq_zero hK B C i l hk]
    exact ((isBinaryTensor_iff.mp hB) i l ⟨0, by omega⟩).one_sub
  · rw [groupAuxCVal_of_ne_zero hK B C i l hk]
    exact (isBinaryTensor_iff.mp hC) i l ⟨k.1 - 1, by omega⟩

/-- `canonicalGroupC hK B` satisfies all $C$-constraints. -/
theorem canonicalGroupC_satisfiesGroupCConstraints {M L K : ℕ} (hK : 2 ≤ K)
    (B : Fin M → Fin L → Fin K → ℝ) :
    SatisfiesGroupCConstraints hK B (canonicalGroupC hK B) := by
  rw [satisfiesGroupCConstraints_iff]
  intro i l k
  rw [canonicalGroupC_apply, Fin.prod_univ_castSucc]
  by_cases hk : k.1 = 0
  · rw [groupAuxCVal_of_eq_zero hK B (canonicalGroupC hK B) i l hk]
    have hprod : ∏ j : Fin (k.1 + 1), (1 - B i l ⟨(Fin.castSucc j).1, by omega⟩) =
        1 - B i l ⟨0, by omega⟩ := by
      rw [Finset.prod_eq_single ⟨0, by omega⟩]
      · simp
      · intro j _ hjne; exfalso; exact hjne (Fin.ext (by omega))
      · intro hnot; exact absurd (Finset.mem_univ _) hnot
    rw [hprod]
    simp [Fin.val_last]
  · rw [groupAuxCVal_of_ne_zero hK B (canonicalGroupC hK B) i l hk, canonicalGroupC_apply]
    have hprod : ∏ j : Fin (k.1 + 1), (1 - B i l ⟨(Fin.castSucc j).1, by omega⟩) =
        ∏ j : Fin ((k.1 - 1) + 2), (1 - B i l ⟨j.1, by omega⟩) := by
      refine Finset.prod_bij (fun j _ ↦ ⟨j.1, by omega⟩) ?_ ?_ ?_ ?_
      · intro _ _; exact Finset.mem_univ _
      · intro j₁ _ j₂ _ h; exact Fin.ext (Fin.mk.inj h)
      · intro j _; exact ⟨⟨j.1, by omega⟩, Finset.mem_univ _, Fin.ext rfl⟩
      · intro j _; rfl
    rw [hprod]
    simp [Fin.val_last]

/-- Uniqueness of feasible $C$: if `SatisfiesGroupCConstraints hK B C`, then
$C = \text{canonicalGroupC } hK\, B$. -/
theorem groupCConstraints_unique {M L K : ℕ} (hK : 2 ≤ K)
    {B : Fin M → Fin L → Fin K → ℝ} {C : Fin M → Fin L → Fin (K - 1) → ℝ}
    (hcon : SatisfiesGroupCConstraints hK B C) :
    C = canonicalGroupC hK B := by
  ext i l k
  obtain ⟨m, hm⟩ := k
  induction m with
  | zero =>
    have hc := (satisfiesGroupCConstraints_iff hK).mp hcon i l ⟨0, hm⟩
    rw [hc, groupAuxCVal_zero, canonicalGroupC_apply, Fin.prod_univ_two]
    rfl
  | succ m ih =>
    have hc := (satisfiesGroupCConstraints_iff hK).mp hcon i l ⟨m + 1, hm⟩
    have hmprev : m < K - 1 := by omega
    have hval : groupAuxCVal hK B C i l ⟨m + 1, by omega⟩ = C i l ⟨m, hmprev⟩ :=
      groupAuxCVal_of_ne_zero hK B C i l (by simp)
    rw [hc, hval, ih hmprev, canonicalGroupC_apply, canonicalGroupC_apply]
    conv_rhs => rw [Fin.prod_univ_castSucc]
    rfl

/-- Under `SatisfiesGroupCConstraints hK B C`, the terminal auxiliary variable
$c_{i, l, K-1}$ equals $\prod_{k=1}^K (1 - b_{i, l, k})$. -/
theorem groupAuxCLast_eq_prod {M L K : ℕ} (hK : 2 ≤ K)
    {B : Fin M → Fin L → Fin K → ℝ} {C : Fin M → Fin L → Fin (K - 1) → ℝ}
    (hcon : SatisfiesGroupCConstraints hK B C) (i : Fin M) (l : Fin L) :
    groupAuxCLast hK C i l = ∏ k : Fin K, (1 - B i l k) := by
  rw [groupCConstraints_unique hK hcon, groupAuxCLast_eq, canonicalGroupC_apply]
  dsimp only
  refine Finset.prod_bij (fun j _ ↦ ⟨j.1, by omega⟩) ?_ ?_ ?_ ?_
  · intro _ _; exact Finset.mem_univ _
  · intro j₁ _ j₂ _ h; exact Fin.ext (Fin.mk.inj h)
  · intro k _; exact ⟨⟨k.1, by omega⟩, Finset.mem_univ _, Fin.ext rfl⟩
  · intro j _; rfl

/-- **Repaired Eq. (15) group-$\ell_0$ identity**: under `HasUniqueZeroRep w` and
`SatisfiesGroupCConstraints hK B C`,
$$\|l_2(B w)\|_0 = \sum_{i=1}^M \left(1 - \prod_{l=1}^L c_{i, l, K-1}\right).$$ -/
theorem rowL2L0Norm_eq_repairedGroupL0Formula {M L K : ℕ} (hK : 2 ≤ K)
    {w : Fin K → ℝ} (hw : HasUniqueZeroRep w)
    {B : Fin M → Fin L → Fin K → ℝ} {C : Fin M → Fin L → Fin (K - 1) → ℝ}
    (hB : IsBinaryTensor B) (hconC : SatisfiesGroupCConstraints hK B C) :
    (rowL2L0Norm (tensorMulVec B w) : ℝ) = repairedGroupL0Formula hK C := by
  classical
  rw [rowL2L0Norm_eq_card_rowSupport, repairedGroupL0Formula_eq]
  have hcard : (rowSupport (tensorMulVec B w)).card =
      ∑ i : Fin M, if i ∈ rowSupport (tensorMulVec B w) then (1 : ℕ) else 0 := by
    simp
  rw [hcard, Nat.cast_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hprod : ∏ l : Fin L, groupAuxCLast hK C i l =
      ∏ l : Fin L, ∏ k : Fin K, (1 - B i l k) :=
    Finset.prod_congr rfl fun l _ ↦ groupAuxCLast_eq_prod hK hconC i l
  rw [hprod]
  have hbitsL : ∀ l ∈ (Finset.univ : Finset (Fin L)), IsBit (∏ k : Fin K, (1 - B i l k)) :=
    fun l _ ↦ isBit_prod Finset.univ fun k _ ↦ ((isBinaryTensor_iff.mp hB) i l k).one_sub
  by_cases hi : i ∈ rowSupport (tensorMulVec B w)
  · simp only [hi, ↓reduceIte, Nat.cast_one]
    rw [mem_rowSupport_iff] at hi
    obtain ⟨l₀, hl₀⟩ := hi
    have hrow0 : B i l₀ ≠ 0 := by
      intro hz
      apply hl₀
      simp [tensorMulVec_apply, hz, dotProduct]
    have hinner0 : ∏ k : Fin K, (1 - B i l₀ k) = 0 := by
      have h1 := one_sub_prod_one_sub_eq_ite
        (isBinary_iff.mpr fun k ↦ (isBinaryTensor_iff.mp hB) i l₀ k)
      simp only [hrow0, ↓reduceIte] at h1
      linarith
    have hout0 : ∏ l : Fin L, ∏ k : Fin K, (1 - B i l k) = 0 :=
      Finset.prod_eq_zero (Finset.mem_univ l₀) hinner0
    rw [hout0, sub_zero]
  · simp only [hi, ↓reduceIte, Nat.cast_zero]
    rw [mem_rowSupport_iff] at hi
    push Not at hi
    have hall : ∀ l ∈ (Finset.univ : Finset (Fin L)), ∏ k : Fin K, (1 - B i l k) = 1 := by
      intro l _
      have hbl : IsBinary (B i l) := isBinary_iff.mpr fun k ↦ (isBinaryTensor_iff.mp hB) i l k
      have hbz : B i l = 0 :=
        ((hasUniqueZeroRep_iff.mp hw) (B i l) hbl).mp (by simpa [tensorMulVec_apply] using hi l)
      rw [hbz]
      simp
    rw [(prod_eq_one_iff_of_isBit Finset.univ hbitsL).mpr hall, sub_self]

/-- `canonicalGroupD hK hL C` is binary whenever `C` is binary. -/
lemma canonicalGroupD_isBinaryMat {M L K : ℕ} (hK : 2 ≤ K) (hL : 2 ≤ L)
    {C : Fin M → Fin L → Fin (K - 1) → ℝ} (hC : IsBinaryTensor C) :
    IsBinaryMat (canonicalGroupD hK hL C) := by
  rw [isBinaryMat_iff]
  intro i l
  rw [canonicalGroupD_apply]
  exact isBit_prod Finset.univ fun r _ ↦ groupAuxCLast_isBit hK hC i ⟨r.1, by omega⟩

/-- `groupAuxDVal` is binary whenever `C` and `D` are binary. -/
lemma groupAuxDVal_isBit {M L K : ℕ} (hK : 2 ≤ K) (hL : 2 ≤ L)
    {C : Fin M → Fin L → Fin (K - 1) → ℝ} {D : Matrix (Fin M) (Fin (L - 2)) ℝ}
    (hC : IsBinaryTensor C) (hD : IsBinaryMat D) (i : Fin M) (l : Fin (L - 1)) :
    IsBit (groupAuxDVal hK hL C D i l) := by
  by_cases hl : l.1 = 0
  · rw [groupAuxDVal_of_eq_zero hK hL C D i hl]
    exact groupAuxCLast_isBit hK hC i ⟨0, by omega⟩
  · rw [groupAuxDVal_of_ne_zero hK hL C D i hl]
    exact (isBinaryMat_iff.mp hD) i ⟨l.1 - 1, by omega⟩

/-- `canonicalGroupD hK hL C` satisfies all $D$-constraints. -/
theorem canonicalGroupD_satisfiesGroupDConstraints {M L K : ℕ} (hK : 2 ≤ K) (hL : 2 ≤ L)
    (C : Fin M → Fin L → Fin (K - 1) → ℝ) :
    SatisfiesGroupDConstraints hK hL C (canonicalGroupD hK hL C) := by
  rw [satisfiesGroupDConstraints_iff]
  intro i l
  rw [canonicalGroupD_apply, Fin.prod_univ_castSucc]
  by_cases hl : l.1 = 0
  · rw [groupAuxDVal_of_eq_zero hK hL C (canonicalGroupD hK hL C) i hl]
    have hprod : ∏ r : Fin (l.1 + 1), groupAuxCLast hK C i ⟨(Fin.castSucc r).1, by omega⟩ =
        groupAuxCLast hK C i ⟨0, by omega⟩ := by
      rw [Finset.prod_eq_single ⟨0, by omega⟩]
      · simp
      · intro r _ hrne; exfalso; exact hrne (Fin.ext (by omega))
      · intro hnot; exact absurd (Finset.mem_univ _) hnot
    rw [hprod]
    simp [Fin.val_last]
  · rw [groupAuxDVal_of_ne_zero hK hL C (canonicalGroupD hK hL C) i hl, canonicalGroupD_apply]
    have hprod : ∏ r : Fin (l.1 + 1), groupAuxCLast hK C i ⟨(Fin.castSucc r).1, by omega⟩ =
        ∏ r : Fin ((l.1 - 1) + 2), groupAuxCLast hK C i ⟨r.1, by omega⟩ := by
      refine Finset.prod_bij (fun r _ ↦ ⟨r.1, by omega⟩) ?_ ?_ ?_ ?_
      · intro _ _; exact Finset.mem_univ _
      · intro r₁ _ r₂ _ h; exact Fin.ext (Fin.mk.inj h)
      · intro r _; exact ⟨⟨r.1, by omega⟩, Finset.mem_univ _, Fin.ext rfl⟩
      · intro r _; rfl
    rw [hprod]
    simp [Fin.val_last]

/-- Uniqueness of feasible $D$: if `SatisfiesGroupDConstraints hK hL C D`, then
$D = \text{canonicalGroupD } hK\, hL\, C$. -/
theorem groupDConstraints_unique {M L K : ℕ} (hK : 2 ≤ K) (hL : 2 ≤ L)
    {C : Fin M → Fin L → Fin (K - 1) → ℝ} {D : Matrix (Fin M) (Fin (L - 2)) ℝ}
    (hconD : SatisfiesGroupDConstraints hK hL C D) :
    D = canonicalGroupD hK hL C := by
  ext i l
  obtain ⟨m, hm⟩ := l
  induction m with
  | zero =>
    have hd := (satisfiesGroupDConstraints_iff hK hL).mp hconD i ⟨0, hm⟩
    rw [hd, groupAuxDVal_zero, canonicalGroupD_apply, Fin.prod_univ_two]
    rfl
  | succ m ih =>
    have hd := (satisfiesGroupDConstraints_iff hK hL).mp hconD i ⟨m + 1, hm⟩
    have hmprev : m < L - 2 := by omega
    have hval : groupAuxDVal hK hL C D i ⟨m + 1, by omega⟩ = D i ⟨m, hmprev⟩ :=
      groupAuxDVal_of_ne_zero hK hL C D i (by simp)
    rw [hd, hval, ih hmprev, canonicalGroupD_apply, canonicalGroupD_apply]
    conv_rhs => rw [Fin.prod_univ_castSucc]
    rfl

/-- Under `SatisfiesGroupDConstraints hK hL C D`, the quadratic tail
$d_{i, L-2} c_{i, L, K-1}$ equals $\prod_{l=1}^L c_{i, l, K-1}$. -/
theorem groupAuxD_tail_eq_prod {M L K : ℕ} (hK : 2 ≤ K) (hL : 2 ≤ L)
    {C : Fin M → Fin L → Fin (K - 1) → ℝ} {D : Matrix (Fin M) (Fin (L - 2)) ℝ}
    (hconD : SatisfiesGroupDConstraints hK hL C D) (i : Fin M) :
    groupAuxDVal hK hL C D i ⟨L - 2, by omega⟩ * groupAuxCLast hK C i ⟨L - 1, by omega⟩ =
      ∏ l : Fin L, groupAuxCLast hK C i l := by
  rw [groupDConstraints_unique hK hL hconD]
  by_cases hL2 : L = 2
  · subst hL2
    rw [groupAuxDVal_zero, Fin.prod_univ_two]
    rfl
  · rw [groupAuxDVal_of_ne_zero hK hL C (canonicalGroupD hK hL C) i (by simp; omega),
      canonicalGroupD_apply]
    have hsplit : ∏ l : Fin L, groupAuxCLast hK C i l =
        (∏ r : Fin ((L - 2 - 1) + 2), groupAuxCLast hK C i ⟨r.1, by omega⟩) *
          groupAuxCLast hK C i ⟨L - 1, by omega⟩ := by
      have h1 : ∏ l : Fin L, groupAuxCLast hK C i l =
          ∏ l : Fin (((L - 2 - 1) + 2) + 1), groupAuxCLast hK C i ⟨l.1, by omega⟩ := by
        refine Finset.prod_bij (fun l _ ↦ ⟨l.1, by omega⟩) ?_ ?_ ?_ ?_
        · intro _ _; exact Finset.mem_univ _
        · intro l₁ _ l₂ _ h; exact Fin.ext (Fin.mk.inj h)
        · intro l _; exact ⟨⟨l.1, by omega⟩, Finset.mem_univ _, Fin.ext rfl⟩
        · intro l _; rfl
      rw [h1, Fin.prod_univ_castSucc]
      congr 1
      refine congrArg (fun j : Fin L ↦ groupAuxCLast hK C i j) (Fin.ext ?_)
      simp only [Fin.val_last]
      omega
    exact hsplit.symm

/-- On any feasible triple $(B, C, D)$ satisfying both the $C$- and $D$-constraints,
`repairedGroupPenaltyObj` equals `groupL0Obj` identically. -/
theorem repairedGroupPenaltyObj_eq_groupL0Obj_of_constraints {N M L K : ℕ} {𝕜 : Type*} [RCLike 𝕜]
    (hK : 2 ≤ K) (hL : 2 ≤ L)
    (A : Matrix (Fin N) (Fin M) 𝕜) (X : Matrix (Fin N) (Fin L) 𝕜) {w : Fin K → ℝ}
    (hw : HasUniqueZeroRep w) (γ₀ lamC lamD : ℝ)
    {B : Fin M → Fin L → Fin K → ℝ} {C : Fin M → Fin L → Fin (K - 1) → ℝ}
    {D : Matrix (Fin M) (Fin (L - 2)) ℝ}
    (hB : IsBinaryTensor B) (hconC : SatisfiesGroupCConstraints hK B C)
    (hconD : SatisfiesGroupDConstraints hK hL C D) :
    repairedGroupPenaltyObj hK hL A X w γ₀ lamC lamD B C D = groupL0Obj A X w γ₀ B := by
  have hC : IsBinaryTensor C :=
    groupCConstraints_unique hK hconC ▸ canonicalGroupC_isBinaryTensor hK hB
  have hD : IsBinaryMat D :=
    groupDConstraints_unique hK hL hconD ▸ canonicalGroupD_isBinaryMat hK hL hC
  rw [repairedGroupPenaltyObj_eq, groupL0Obj_eq,
    rowL2L0Norm_eq_repairedGroupL0Formula hK hw hB hconC, repairedGroupL0Formula_eq]
  congr 1
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [groupAuxD_tail_eq_prod hK hL hconD i]
  have hpenD : ∑ l : Fin (L - 2),
      lamC * rosenbergPenalty (groupAuxCLast hK C i ⟨l.1 + 1, by omega⟩)
        (groupAuxDVal hK hL C D i ⟨l.1, by omega⟩) (D i l) = 0 := by
    refine Finset.sum_eq_zero fun l _ ↦ ?_
    have h0 : rosenbergPenalty (groupAuxCLast hK C i ⟨l.1 + 1, by omega⟩)
        (groupAuxDVal hK hL C D i ⟨l.1, by omega⟩) (D i l) = 0 := by
      rw [rosenbergPenalty_eq_zero_iff
        (groupAuxCLast_isBit hK hC i ⟨l.1 + 1, by omega⟩)
        (groupAuxDVal_isBit hK hL hC hD i ⟨l.1, by omega⟩)
        ((isBinaryMat_iff.mp hD) i l), mul_comm]
      exact (satisfiesGroupDConstraints_iff hK hL).mp hconD i l
    rw [h0, mul_zero]
  have hpenC : ∑ l : Fin L, ∑ k : Fin (K - 1),
      lamD * rosenbergPenalty (1 - B i l ⟨k.1 + 1, by omega⟩)
        (groupAuxCVal hK B C i l ⟨k.1, by omega⟩) (C i l k) = 0 := by
    refine Finset.sum_eq_zero fun l _ ↦ Finset.sum_eq_zero fun k _ ↦ ?_
    have h0 : rosenbergPenalty (1 - B i l ⟨k.1 + 1, by omega⟩)
        (groupAuxCVal hK B C i l ⟨k.1, by omega⟩) (C i l k) = 0 := by
      rw [rosenbergPenalty_eq_zero_iff
        ((isBinaryTensor_iff.mp hB) i l ⟨k.1 + 1, by omega⟩).one_sub
        (groupAuxCVal_isBit hK hB hC i l ⟨k.1, by omega⟩)
        ((isBinaryTensor_iff.mp hC) i l k), mul_comm]
      exact (satisfiesGroupCConstraints_iff hK).mp hconC i l k
    rw [h0, mul_zero]
  rw [hpenD, hpenC, add_zero, add_zero]

private lemma group_row_penalty_nonneg {M L K : ℕ} (hK : 2 ≤ K) (hL : 2 ≤ L) (lamC lamD : ℝ)
    {B : Fin M → Fin L → Fin K → ℝ} {C : Fin M → Fin L → Fin (K - 1) → ℝ}
    {D : Matrix (Fin M) (Fin (L - 2)) ℝ}
    (hB : IsBinaryTensor B) (hC : IsBinaryTensor C) (hD : IsBinaryMat D)
    (hlamC : 0 ≤ lamC) (hlamD : 0 ≤ lamD) (i : Fin M) :
    (0 ≤ ∑ l : Fin (L - 2),
      lamC * rosenbergPenalty (groupAuxCLast hK C i ⟨l.1 + 1, by omega⟩)
        (groupAuxDVal hK hL C D i ⟨l.1, by omega⟩) (D i l)) ∧
    (0 ≤ ∑ l : Fin L, ∑ k : Fin (K - 1),
      lamD * rosenbergPenalty (1 - B i l ⟨k.1 + 1, by omega⟩)
        (groupAuxCVal hK B C i l ⟨k.1, by omega⟩) (C i l k)) :=
  ⟨Finset.sum_nonneg fun l _ ↦ mul_nonneg hlamC (rosenbergPenalty_nonneg
      (groupAuxCLast_isBit hK hC i ⟨l.1 + 1, by omega⟩)
      (groupAuxDVal_isBit hK hL hC hD i ⟨l.1, by omega⟩)
      ((isBinaryMat_iff.mp hD) i l)),
   Finset.sum_nonneg fun l _ ↦ Finset.sum_nonneg fun k _ ↦ mul_nonneg hlamD
      (rosenbergPenalty_nonneg
        ((isBinaryTensor_iff.mp hB) i l ⟨k.1 + 1, by omega⟩).one_sub
        (groupAuxCVal_isBit hK hB hC i l ⟨k.1, by omega⟩)
        ((isBinaryTensor_iff.mp hC) i l k))⟩

private lemma group_row_ge_of_violation {M L K : ℕ} (hK : 2 ≤ K) (hL : 2 ≤ L) (lamC lamD : ℝ)
    {B : Fin M → Fin L → Fin K → ℝ} {C : Fin M → Fin L → Fin (K - 1) → ℝ}
    {D : Matrix (Fin M) (Fin (L - 2)) ℝ}
    (hB : IsBinaryTensor B) (hC : IsBinaryTensor C) (hD : IsBinaryMat D)
    (hlamC0 : 0 ≤ lamC) (hlamD0 : 0 ≤ lamD) (i : Fin M)
    (hviol : (∃ l : Fin (L - 2), D i l ≠
        groupAuxDVal hK hL C D i ⟨l.1, by omega⟩ * groupAuxCLast hK C i ⟨l.1 + 1, by omega⟩) ∨
      (∃ (l : Fin L) (k : Fin (K - 1)), C i l k ≠
        groupAuxCVal hK B C i l ⟨k.1, by omega⟩ * (1 - B i l ⟨k.1 + 1, by omega⟩))) :
    min lamC lamD ≤
      (∑ l : Fin (L - 2),
        lamC * rosenbergPenalty (groupAuxCLast hK C i ⟨l.1 + 1, by omega⟩)
          (groupAuxDVal hK hL C D i ⟨l.1, by omega⟩) (D i l)) +
      ∑ l : Fin L, ∑ k : Fin (K - 1),
        lamD * rosenbergPenalty (1 - B i l ⟨k.1 + 1, by omega⟩)
          (groupAuxCVal hK B C i l ⟨k.1, by omega⟩) (C i l k) := by
  have hnn := group_row_penalty_nonneg hK hL lamC lamD hB hC hD hlamC0 hlamD0 i
  rcases hviol with ⟨l₀, hl₀⟩ | ⟨l₀, k₀, hk₀⟩
  · have hp1 : 1 ≤ rosenbergPenalty (groupAuxCLast hK C i ⟨l₀.1 + 1, by omega⟩)
        (groupAuxDVal hK hL C D i ⟨l₀.1, by omega⟩) (D i l₀) :=
      rosenbergPenalty_ge_one_of_ne
        (groupAuxCLast_isBit hK hC i ⟨l₀.1 + 1, by omega⟩)
        (groupAuxDVal_isBit hK hL hC hD i ⟨l₀.1, by omega⟩)
        ((isBinaryMat_iff.mp hD) i l₀) (by rw [mul_comm]; exact hl₀)
    have hDge : lamC ≤ ∑ l : Fin (L - 2),
        lamC * rosenbergPenalty (groupAuxCLast hK C i ⟨l.1 + 1, by omega⟩)
          (groupAuxDVal hK hL C D i ⟨l.1, by omega⟩) (D i l) :=
      (by nlinarith : lamC ≤ lamC * rosenbergPenalty _ _ _).trans
        (Finset.single_le_sum (fun l _ ↦ mul_nonneg hlamC0 (rosenbergPenalty_nonneg
          (groupAuxCLast_isBit hK hC i ⟨l.1 + 1, by omega⟩)
          (groupAuxDVal_isBit hK hL hC hD i ⟨l.1, by omega⟩)
          ((isBinaryMat_iff.mp hD) i l))) (Finset.mem_univ l₀))
    linarith [min_le_left lamC lamD]
  · have hp1 : 1 ≤ rosenbergPenalty (1 - B i l₀ ⟨k₀.1 + 1, by omega⟩)
        (groupAuxCVal hK B C i l₀ ⟨k₀.1, by omega⟩) (C i l₀ k₀) :=
      rosenbergPenalty_ge_one_of_ne
        ((isBinaryTensor_iff.mp hB) i l₀ ⟨k₀.1 + 1, by omega⟩).one_sub
        (groupAuxCVal_isBit hK hB hC i l₀ ⟨k₀.1, by omega⟩)
        ((isBinaryTensor_iff.mp hC) i l₀ k₀) (by rw [mul_comm]; exact hk₀)
    have hinner : lamD ≤ ∑ k : Fin (K - 1),
        lamD * rosenbergPenalty (1 - B i l₀ ⟨k.1 + 1, by omega⟩)
          (groupAuxCVal hK B C i l₀ ⟨k.1, by omega⟩) (C i l₀ k) :=
      (by nlinarith : lamD ≤ lamD * rosenbergPenalty _ _ _).trans
        (Finset.single_le_sum (fun k _ ↦ mul_nonneg hlamD0 (rosenbergPenalty_nonneg
          ((isBinaryTensor_iff.mp hB) i l₀ ⟨k.1 + 1, by omega⟩).one_sub
          (groupAuxCVal_isBit hK hB hC i l₀ ⟨k.1, by omega⟩)
          ((isBinaryTensor_iff.mp hC) i l₀ k))) (Finset.mem_univ k₀))
    have hCge : lamD ≤ ∑ l : Fin L, ∑ k : Fin (K - 1),
        lamD * rosenbergPenalty (1 - B i l ⟨k.1 + 1, by omega⟩)
          (groupAuxCVal hK B C i l ⟨k.1, by omega⟩) (C i l k) :=
      hinner.trans (Finset.single_le_sum (fun l _ ↦ Finset.sum_nonneg fun k _ ↦
        mul_nonneg hlamD0 (rosenbergPenalty_nonneg
          ((isBinaryTensor_iff.mp hB) i l ⟨k.1 + 1, by omega⟩).one_sub
          (groupAuxCVal_isBit hK hB hC i l ⟨k.1, by omega⟩)
          ((isBinaryTensor_iff.mp hC) i l k))) (Finset.mem_univ l₀))
    linarith [min_le_right lamC lamD]

private lemma group_row_penalty_ge_indicator {M L K : ℕ} (hK : 2 ≤ K) (hL : 2 ≤ L)
    {lamC lamD : ℝ}
    {B : Fin M → Fin L → Fin K → ℝ} {C : Fin M → Fin L → Fin (K - 1) → ℝ}
    {D : Matrix (Fin M) (Fin (L - 2)) ℝ}
    (hB : IsBinaryTensor B) (hC : IsBinaryTensor C) (hD : IsBinaryMat D)
    (hlamC : 1 ≤ lamC) (hlamD : 1 ≤ lamD) (i : Fin M) :
    1 - ∏ l : Fin L, groupAuxCLast hK (canonicalGroupC hK B) i l ≤
      1 - groupAuxDVal hK hL C D i ⟨L - 2, by omega⟩ * groupAuxCLast hK C i ⟨L - 1, by omega⟩ +
        (∑ l : Fin (L - 2),
          lamC * rosenbergPenalty (groupAuxCLast hK C i ⟨l.1 + 1, by omega⟩)
            (groupAuxDVal hK hL C D i ⟨l.1, by omega⟩) (D i l)) +
        ∑ l : Fin L, ∑ k : Fin (K - 1),
          lamD * rosenbergPenalty (1 - B i l ⟨k.1 + 1, by omega⟩)
            (groupAuxCVal hK B C i l ⟨k.1, by omega⟩) (C i l k) := by
  by_cases hrow : (∀ l : Fin (L - 2), D i l =
      groupAuxDVal hK hL C D i ⟨l.1, by omega⟩ * groupAuxCLast hK C i ⟨l.1 + 1, by omega⟩) ∧
      (∀ (l : Fin L) (k : Fin (K - 1)), C i l k =
        groupAuxCVal hK B C i l ⟨k.1, by omega⟩ * (1 - B i l ⟨k.1 + 1, by omega⟩))
  · classical
    let C' : Fin M → Fin L → Fin (K - 1) → ℝ :=
      fun r l k ↦ if r = i then C i l k else canonicalGroupC hK B r l k
    let D' : Matrix (Fin M) (Fin (L - 2)) ℝ :=
      Matrix.of fun r l ↦ if r = i then D i l else canonicalGroupD hK hL C' r l
    have hconC' : SatisfiesGroupCConstraints hK B C' := by
      rw [satisfiesGroupCConstraints_iff]
      intro r l k
      by_cases hri : r = i
      · subst hri
        have haux : groupAuxCVal hK B C' r l ⟨k.1, by omega⟩ =
            groupAuxCVal hK B C r l ⟨k.1, by omega⟩ := by
          by_cases hk0 : k.1 = 0
          · rw [groupAuxCVal_of_eq_zero hK B C' r l hk0, groupAuxCVal_of_eq_zero hK B C r l hk0]
          · rw [groupAuxCVal_of_ne_zero hK B C' r l hk0, groupAuxCVal_of_ne_zero hK B C r l hk0]
            simp [C']
        simpa [C', haux] using hrow.2 l k
      · have haux : groupAuxCVal hK B C' r l ⟨k.1, by omega⟩ =
            groupAuxCVal hK B (canonicalGroupC hK B) r l ⟨k.1, by omega⟩ := by
          by_cases hk0 : k.1 = 0
          · rw [groupAuxCVal_of_eq_zero hK B C' r l hk0,
              groupAuxCVal_of_eq_zero hK B (canonicalGroupC hK B) r l hk0]
          · rw [groupAuxCVal_of_ne_zero hK B C' r l hk0,
              groupAuxCVal_of_ne_zero hK B (canonicalGroupC hK B) r l hk0]
            simp [C', hri]
        simpa [C', hri, haux] using
          (satisfiesGroupCConstraints_iff hK).mp (canonicalGroupC_satisfiesGroupCConstraints hK B)
            r l k
    have hC'eq : C' = canonicalGroupC hK B := groupCConstraints_unique hK hconC'
    have hconD' : SatisfiesGroupDConstraints hK hL C' D' := by
      rw [satisfiesGroupDConstraints_iff]
      intro r l
      by_cases hri : r = i
      · subst hri
        have hlast : ∀ j : Fin L, groupAuxCLast hK C' r j = groupAuxCLast hK C r j := fun j ↦ by
          simp [groupAuxCLast_eq, C']
        have haux : groupAuxDVal hK hL C' D' r ⟨l.1, by omega⟩ =
            groupAuxDVal hK hL C D r ⟨l.1, by omega⟩ := by
          by_cases hl0 : l.1 = 0
          · rw [groupAuxDVal_of_eq_zero hK hL C' D' r hl0,
              groupAuxDVal_of_eq_zero hK hL C D r hl0, hlast]
          · rw [groupAuxDVal_of_ne_zero hK hL C' D' r hl0,
              groupAuxDVal_of_ne_zero hK hL C D r hl0]
            simp [D']
        simpa [D', haux, hlast] using hrow.1 l
      · have haux : groupAuxDVal hK hL C' D' r ⟨l.1, by omega⟩ =
            groupAuxDVal hK hL C' (canonicalGroupD hK hL C') r ⟨l.1, by omega⟩ := by
          by_cases hl0 : l.1 = 0
          · rw [groupAuxDVal_of_eq_zero hK hL C' D' r hl0,
              groupAuxDVal_of_eq_zero hK hL C' (canonicalGroupD hK hL C') r hl0]
          · rw [groupAuxDVal_of_ne_zero hK hL C' D' r hl0,
              groupAuxDVal_of_ne_zero hK hL C' (canonicalGroupD hK hL C') r hl0]
            simp [D', hri]
        simpa [D', hri, haux] using
          (satisfiesGroupDConstraints_iff hK hL).mp
            (canonicalGroupD_satisfiesGroupDConstraints hK hL C') r l
    have htail :
        groupAuxDVal hK hL C D i ⟨L - 2, by omega⟩ * groupAuxCLast hK C i ⟨L - 1, by omega⟩ =
        groupAuxDVal hK hL C' D' i ⟨L - 2, by omega⟩ *
          groupAuxCLast hK C' i ⟨L - 1, by omega⟩ := by
      have hlast : ∀ j : Fin L, groupAuxCLast hK C i j = groupAuxCLast hK C' i j := fun j ↦ by
        simp [groupAuxCLast_eq, C']
      rw [hlast]
      congr 1
      by_cases hL2 : L = 2
      · rw [groupAuxDVal_of_eq_zero hK hL C D i (by simp; omega),
          groupAuxDVal_of_eq_zero hK hL C' D' i (by simp; omega), hlast]
      · rw [groupAuxDVal_of_ne_zero hK hL C D i (by simp; omega),
          groupAuxDVal_of_ne_zero hK hL C' D' i (by simp; omega)]
        simp [D']
    rw [htail, groupAuxD_tail_eq_prod hK hL hconD' i, hC'eq]
    have hnn := group_row_penalty_nonneg hK hL lamC lamD hB hC hD (by linarith) (by linarith) i
    linarith
  · push Not at hrow
    have hviol : (∃ l : Fin (L - 2), D i l ≠
        groupAuxDVal hK hL C D i ⟨l.1, by omega⟩ * groupAuxCLast hK C i ⟨l.1 + 1, by omega⟩) ∨
      (∃ (l : Fin L) (k : Fin (K - 1)), C i l k ≠
        groupAuxCVal hK B C i l ⟨k.1, by omega⟩ * (1 - B i l ⟨k.1 + 1, by omega⟩)) := by
      by_cases hDall : ∀ l : Fin (L - 2), D i l =
          groupAuxDVal hK hL C D i ⟨l.1, by omega⟩ * groupAuxCLast hK C i ⟨l.1 + 1, by omega⟩
      · exact Or.inr (hrow hDall)
      · push Not at hDall; exact Or.inl hDall
    have hpen := group_row_ge_of_violation hK hL lamC lamD hB hC hD
      (by linarith) (by linarith) i hviol
    have hmin1 : 1 ≤ min lamC lamD := le_min hlamC hlamD
    have htail_nn : 0 ≤ 1 - groupAuxDVal hK hL C D i ⟨L - 2, by omega⟩ *
        groupAuxCLast hK C i ⟨L - 1, by omega⟩ := by
      have hbit := (groupAuxDVal_isBit hK hL hC hD i ⟨L - 2, by omega⟩).mul
        (groupAuxCLast_isBit hK hC i ⟨L - 1, by omega⟩)
      linarith [hbit.le_one]
    have hind_le : 1 - ∏ l : Fin L, groupAuxCLast hK (canonicalGroupC hK B) i l ≤ 1 := by
      have hbit := isBit_prod Finset.univ fun l (_ : l ∈ Finset.univ) ↦
        groupAuxCLast_isBit hK (canonicalGroupC_isBinaryTensor hK hB) i l
      linarith [hbit.nonneg]
    linarith

/-- **Sharp lower bound (repaired Eq. (16) for $\lambda_c, \lambda_d \ge 1$)**: whenever
$\lambda_c \ge 1$, $\lambda_d \ge 1$, and `HasUniqueZeroRep w`,
$L^{\mathrm{group}}(B) \le L_p^{\mathrm{rep}}(B, C, D)$ for all binary $(B, C, D)$. -/
theorem groupL0Obj_le_repairedGroupPenaltyObj {N M L K : ℕ} {𝕜 : Type*} [RCLike 𝕜]
    (hK : 2 ≤ K) (hL : 2 ≤ L)
    (A : Matrix (Fin N) (Fin M) 𝕜) (X : Matrix (Fin N) (Fin L) 𝕜) {w : Fin K → ℝ}
    (hw : HasUniqueZeroRep w) (γ₀ : ℝ) {lamC lamD : ℝ} (hlamC : 1 ≤ lamC) (hlamD : 1 ≤ lamD)
    {B : Fin M → Fin L → Fin K → ℝ} {C : Fin M → Fin L → Fin (K - 1) → ℝ}
    {D : Matrix (Fin M) (Fin (L - 2)) ℝ}
    (hB : IsBinaryTensor B) (hC : IsBinaryTensor C) (hD : IsBinaryMat D) :
    groupL0Obj A X w γ₀ B ≤ repairedGroupPenaltyObj hK hL A X w γ₀ lamC lamD B C D := by
  rw [groupL0Obj_eq, repairedGroupPenaltyObj_eq,
    rowL2L0Norm_eq_repairedGroupL0Formula hK hw hB
      (canonicalGroupC_satisfiesGroupCConstraints hK B),
    repairedGroupL0Formula_eq]
  have hsum := Finset.sum_le_sum (s := (Finset.univ : Finset (Fin M)))
    fun i _ ↦ group_row_penalty_ge_indicator hK hL hB hC hD hlamC hlamD i
  linarith

/-- **Strict penalty separation for $\lambda_c, \lambda_d > 1$**: any binary triple $(B, C, D)$
violating either the $C$- or $D$-constraints satisfies $L^{\mathrm{group}}(B) <
L_p^{\mathrm{rep}}(B, C, D)$ strictly. -/
theorem groupL0Obj_lt_repairedGroupPenaltyObj_of_not_constraints {N M L K : ℕ} {𝕜 : Type*}
    [RCLike 𝕜] (hK : 2 ≤ K) (hL : 2 ≤ L)
    (A : Matrix (Fin N) (Fin M) 𝕜) (X : Matrix (Fin N) (Fin L) 𝕜) {w : Fin K → ℝ}
    (hw : HasUniqueZeroRep w) (γ₀ : ℝ) {lamC lamD : ℝ} (hlamC : 1 < lamC) (hlamD : 1 < lamD)
    {B : Fin M → Fin L → Fin K → ℝ} {C : Fin M → Fin L → Fin (K - 1) → ℝ}
    {D : Matrix (Fin M) (Fin (L - 2)) ℝ}
    (hB : IsBinaryTensor B) (hC : IsBinaryTensor C) (hD : IsBinaryMat D)
    (hnot : ¬ (SatisfiesGroupCConstraints hK B C ∧ SatisfiesGroupDConstraints hK hL C D)) :
    groupL0Obj A X w γ₀ B < repairedGroupPenaltyObj hK hL A X w γ₀ lamC lamD B C D := by
  have hex : ∃ i : Fin M,
      (∃ l : Fin (L - 2), D i l ≠
        groupAuxDVal hK hL C D i ⟨l.1, by omega⟩ * groupAuxCLast hK C i ⟨l.1 + 1, by omega⟩) ∨
      (∃ (l : Fin L) (k : Fin (K - 1)), C i l k ≠
        groupAuxCVal hK B C i l ⟨k.1, by omega⟩ * (1 - B i l ⟨k.1 + 1, by omega⟩)) := by
    by_cases hCcon : SatisfiesGroupCConstraints hK B C
    · have hDnot : ¬ SatisfiesGroupDConstraints hK hL C D := fun hDcon ↦ hnot ⟨hCcon, hDcon⟩
      rw [satisfiesGroupDConstraints_iff] at hDnot
      push Not at hDnot
      obtain ⟨i, l, hl⟩ := hDnot
      exact ⟨i, Or.inl ⟨l, hl⟩⟩
    · rw [satisfiesGroupCConstraints_iff] at hCcon
      push Not at hCcon
      obtain ⟨i, l, k, hk⟩ := hCcon
      exact ⟨i, Or.inr ⟨l, k, hk⟩⟩
  obtain ⟨i₀, hi₀⟩ := hex
  rw [groupL0Obj_eq, repairedGroupPenaltyObj_eq,
    rowL2L0Norm_eq_repairedGroupL0Formula hK hw hB
      (canonicalGroupC_satisfiesGroupCConstraints hK B),
    repairedGroupL0Formula_eq]
  have hstrict :
      1 - ∏ l : Fin L, groupAuxCLast hK (canonicalGroupC hK B) i₀ l <
        1 - groupAuxDVal hK hL C D i₀ ⟨L - 2, by omega⟩ *
            groupAuxCLast hK C i₀ ⟨L - 1, by omega⟩ +
          (∑ l : Fin (L - 2),
            lamC * rosenbergPenalty (groupAuxCLast hK C i₀ ⟨l.1 + 1, by omega⟩)
              (groupAuxDVal hK hL C D i₀ ⟨l.1, by omega⟩) (D i₀ l)) +
          ∑ l : Fin L, ∑ k : Fin (K - 1),
            lamD * rosenbergPenalty (1 - B i₀ l ⟨k.1 + 1, by omega⟩)
              (groupAuxCVal hK B C i₀ l ⟨k.1, by omega⟩) (C i₀ l k) := by
    have hpen := group_row_ge_of_violation hK hL lamC lamD hB hC hD (by linarith) (by linarith)
      i₀ hi₀
    have hmin1 : 1 < min lamC lamD := lt_min hlamC hlamD
    have htail_nn : 0 ≤ 1 - groupAuxDVal hK hL C D i₀ ⟨L - 2, by omega⟩ *
        groupAuxCLast hK C i₀ ⟨L - 1, by omega⟩ := by
      have hbit := (groupAuxDVal_isBit hK hL hC hD i₀ ⟨L - 2, by omega⟩).mul
        (groupAuxCLast_isBit hK hC i₀ ⟨L - 1, by omega⟩)
      linarith [hbit.le_one]
    have hind_le : 1 - ∏ l : Fin L, groupAuxCLast hK (canonicalGroupC hK B) i₀ l ≤ 1 := by
      have hbit := isBit_prod Finset.univ fun l (_ : l ∈ Finset.univ) ↦
        groupAuxCLast_isBit hK (canonicalGroupC_isBinaryTensor hK hB) i₀ l
      linarith [hbit.nonneg]
    linarith
  have hsum := Finset.sum_lt_sum
    (fun (i : Fin M) _ ↦ group_row_penalty_ge_indicator hK hL hB hC hD
      (le_of_lt hlamC) (le_of_lt hlamD) i)
    ⟨i₀, Finset.mem_univ i₀, hstrict⟩
  linarith

/-- **Exact unconstrained-to-constrained minimizer equivalence (repaired Eq. (16),
$\lambda_c, \lambda_d > 1$)**: a binary triple $(B^*, C^*, D^*)$ minimizes
`repairedGroupPenaltyObj` if and only if $(C^*, D^*)$ satisfy both constraint chains and $B^*$
minimizes `groupL0Obj`. -/
theorem isMinOn_repairedGroupPenaltyObj_iff {N M L K : ℕ} {𝕜 : Type*} [RCLike 𝕜]
    (hK : 2 ≤ K) (hL : 2 ≤ L)
    (A : Matrix (Fin N) (Fin M) 𝕜) (X : Matrix (Fin N) (Fin L) 𝕜) {w : Fin K → ℝ}
    (hw : HasUniqueZeroRep w) (γ₀ : ℝ) {lamC lamD : ℝ} (hlamC : 1 < lamC) (hlamD : 1 < lamD)
    {BStar : Fin M → Fin L → Fin K → ℝ} {CStar : Fin M → Fin L → Fin (K - 1) → ℝ}
    {DStar : Matrix (Fin M) (Fin (L - 2)) ℝ}
    (hBStar : IsBinaryTensor BStar) (hCStar : IsBinaryTensor CStar) (hDStar : IsBinaryMat DStar) :
    IsMinOn (fun t : (Fin M → Fin L → Fin K → ℝ) × (Fin M → Fin L → Fin (K - 1) → ℝ) ×
        Matrix (Fin M) (Fin (L - 2)) ℝ ↦
        repairedGroupPenaltyObj hK hL A X w γ₀ lamC lamD t.1 t.2.1 t.2.2)
      {t | IsBinaryTensor t.1 ∧ IsBinaryTensor t.2.1 ∧ IsBinaryMat t.2.2}
      (BStar, CStar, DStar) ↔
      SatisfiesGroupCConstraints hK BStar CStar ∧
        SatisfiesGroupDConstraints hK hL CStar DStar ∧
        IsMinOn (groupL0Obj A X w γ₀) {B | IsBinaryTensor B} BStar := by
  rw [isMinOn_iff, isMinOn_iff]
  constructor
  · intro hmin
    have hcon : SatisfiesGroupCConstraints hK BStar CStar ∧
        SatisfiesGroupDConstraints hK hL CStar DStar := by
      by_contra hnot
      have hlt := groupL0Obj_lt_repairedGroupPenaltyObj_of_not_constraints hK hL A X hw γ₀
        hlamC hlamD hBStar hCStar hDStar hnot
      let C0 := canonicalGroupC hK BStar
      let D0 := canonicalGroupD hK hL C0
      have hC0 : IsBinaryTensor C0 := canonicalGroupC_isBinaryTensor hK hBStar
      have hD0 : IsBinaryMat D0 := canonicalGroupD_isBinaryMat hK hL hC0
      have hle := hmin (BStar, C0, D0) ⟨hBStar, hC0, hD0⟩
      have heq := repairedGroupPenaltyObj_eq_groupL0Obj_of_constraints hK hL A X hw γ₀ lamC lamD
        hBStar (canonicalGroupC_satisfiesGroupCConstraints hK BStar)
        (canonicalGroupD_satisfiesGroupDConstraints hK hL C0)
      linarith
    refine ⟨hcon.1, hcon.2, fun B hB ↦ ?_⟩
    let CB := canonicalGroupC hK B
    let DB := canonicalGroupD hK hL CB
    have hCB : IsBinaryTensor CB := canonicalGroupC_isBinaryTensor hK hB
    have hDB : IsBinaryMat DB := canonicalGroupD_isBinaryMat hK hL hCB
    have hle := hmin (B, CB, DB) ⟨hB, hCB, hDB⟩
    have heq1 := repairedGroupPenaltyObj_eq_groupL0Obj_of_constraints hK hL A X hw γ₀ lamC lamD
      hBStar hcon.1 hcon.2
    have heq2 := repairedGroupPenaltyObj_eq_groupL0Obj_of_constraints hK hL A X hw γ₀ lamC lamD
      hB (canonicalGroupC_satisfiesGroupCConstraints hK B)
      (canonicalGroupD_satisfiesGroupDConstraints hK hL CB)
    linarith
  · rintro ⟨hconC, hconD, hmin⟩ ⟨B, C, D⟩ ⟨hB, hC, hD⟩
    have heq := repairedGroupPenaltyObj_eq_groupL0Obj_of_constraints hK hL A X hw γ₀ lamC lamD
      hBStar hconC hconD
    have hle1 := hmin B hB
    have hle2 := groupL0Obj_le_repairedGroupPenaltyObj hK hL A X hw γ₀
      (le_of_lt hlamC) (le_of_lt hlamD) hB hC hD
    linarith

end RepairedGroupPenalty

/-! ### 3. Explicit QUBO matrix realization of repaired Eq. (16) and Ising equivalence -/

section GroupQuboRealization

/-- Binary-variable index type for multiple-observation QUBO (repaired Eq. (16)):
$B \in \{0, 1\}^{M \times L \times K}$, $C \in \{0, 1\}^{M \times L \times (K - 1)}$,
and $D \in \{0, 1\}^{M \times (L - 2)}$. -/
abbrev GroupIdx (M L K : ℕ) : Type :=
  (Fin M × Fin L × Fin K) ⊕ ((Fin M × Fin L × Fin (K - 1)) ⊕ (Fin M × Fin (L - 2)))

/-- Pack $(B, C, D)$ into a single vector on `GroupIdx M L K`. -/
def packGroup {M L K : ℕ} (B : Fin M → Fin L → Fin K → ℝ)
    (C : Fin M → Fin L → Fin (K - 1) → ℝ) (D : Matrix (Fin M) (Fin (L - 2)) ℝ) :
    GroupIdx M L K → ℝ :=
  Sum.elim (fun p ↦ B p.1 p.2.1 p.2.2)
    (Sum.elim (fun p ↦ C p.1 p.2.1 p.2.2) (fun p ↦ D p.1 p.2))

/-- Unpack a vector on `GroupIdx M L K` into $(B, C, D)$. -/
def unpackGroup {M L K : ℕ} (v : GroupIdx M L K → ℝ) :
    (Fin M → Fin L → Fin K → ℝ) × (Fin M → Fin L → Fin (K - 1) → ℝ) ×
      Matrix (Fin M) (Fin (L - 2)) ℝ :=
  (fun i l k ↦ v (Sum.inl (i, l, k)),
   fun i l k ↦ v (Sum.inr (Sum.inl (i, l, k))),
   Matrix.of fun i l ↦ v (Sum.inr (Sum.inr (i, l))))

/-- `packGroup` maps binary $(B, C, D)$ to a binary vector. -/
lemma isBinary_packGroup {M L K : ℕ} {B : Fin M → Fin L → Fin K → ℝ}
    {C : Fin M → Fin L → Fin (K - 1) → ℝ} {D : Matrix (Fin M) (Fin (L - 2)) ℝ}
    (hB : IsBinaryTensor B) (hC : IsBinaryTensor C) (hD : IsBinaryMat D) :
    IsBinary (packGroup B C D) := by
  rw [isBinary_iff]
  rintro (⟨i, l, k⟩ | (⟨i, l, k⟩ | ⟨i, l⟩))
  · exact (isBinaryTensor_iff.mp hB) i l k
  · exact (isBinaryTensor_iff.mp hC) i l k
  · exact (isBinaryMat_iff.mp hD) i l

/-- `unpackGroup` maps a binary vector to binary $(B, C, D)$. -/
lemma isBinary_unpackGroup {M L K : ℕ} {v : GroupIdx M L K → ℝ} (hv : IsBinary v) :
    IsBinaryTensor (unpackGroup v).1 ∧ IsBinaryTensor (unpackGroup v).2.1 ∧
      IsBinaryMat (unpackGroup v).2.2 :=
  ⟨isBinaryTensor_iff.mpr fun i l k ↦ (isBinary_iff.mp hv) (Sum.inl (i, l, k)),
   isBinaryTensor_iff.mpr fun i l k ↦ (isBinary_iff.mp hv) (Sum.inr (Sum.inl (i, l, k))),
   isBinaryMat_iff.mpr fun i l ↦ (isBinary_iff.mp hv) (Sum.inr (Sum.inr (i, l)))⟩

/-- `packGroup` is left-inverse to `unpackGroup`. -/
@[simp] lemma packGroup_unpackGroup {M L K : ℕ} (v : GroupIdx M L K → ℝ) :
    packGroup (unpackGroup v).1 (unpackGroup v).2.1 (unpackGroup v).2.2 = v := by
  ext (⟨i, l, k⟩ | (⟨i, l, k⟩ | ⟨i, l⟩)) <;> rfl

private lemma frobenius_norm_sq_eq_sum_vecL2Sq {N L : ℕ} {𝕜 : Type*} [RCLike 𝕜]
    (M : Matrix (Fin N) (Fin L) 𝕜) :
    ‖M‖ ^ 2 = ∑ l : Fin L, vecL2Sq (fun r : Fin N ↦ M r l) := by
  rw [Matrix.frobenius_norm_def]
  have hnn : 0 ≤ ∑ r : Fin N, ∑ l : Fin L, ‖M r l‖ ^ (2 : ℝ) :=
    Finset.sum_nonneg fun r _ ↦ Finset.sum_nonneg fun l _ ↦ by positivity
  have hsq : ((∑ r : Fin N, ∑ l : Fin L, ‖M r l‖ ^ (2 : ℝ)) ^ (1 / 2 : ℝ)) ^ (2 : ℕ) =
      ∑ r : Fin N, ∑ l : Fin L, ‖M r l‖ ^ 2 := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hnn]
    norm_num
  rw [hsq, Finset.sum_comm]
  refine Finset.sum_congr rfl fun l _ ↦ ?_
  rw [vecL2Sq_eq_sum]

private def groupAuxCAffine {M L K : ℕ} (hK : 2 ≤ K) (i : Fin M) (l : Fin L) (k : Fin K) :
    GroupIdx M L K × ℝ × ℝ :=
  if hk : k.1 = 0 then (Sum.inl (i, l, ⟨0, by omega⟩), 1, -1)
  else (Sum.inr (Sum.inl (i, l, ⟨k.1 - 1, by omega⟩)), 0, 1)

private lemma groupAuxCAffine_eval {M L K : ℕ} (hK : 2 ≤ K)
    (B : Fin M → Fin L → Fin K → ℝ) (C : Fin M → Fin L → Fin (K - 1) → ℝ)
    (D : Matrix (Fin M) (Fin (L - 2)) ℝ) (i : Fin M) (l : Fin L) (k : Fin K) :
    let a := groupAuxCAffine hK i l k
    a.2.1 + a.2.2 * packGroup B C D a.1 = groupAuxCVal hK B C i l k := by
  dsimp only [groupAuxCAffine]
  split_ifs with hk
  · rw [groupAuxCVal_of_eq_zero hK B C i l hk]
    simp [packGroup]; ring
  · rw [groupAuxCVal_of_ne_zero hK B C i l hk]
    simp [packGroup]

private def groupAuxDAffine {M L K : ℕ} (hK : 2 ≤ K) (hL : 2 ≤ L)
    (i : Fin M) (l : Fin (L - 1)) : GroupIdx M L K × ℝ × ℝ :=
  if hl : l.1 = 0 then (Sum.inr (Sum.inl (i, ⟨0, by omega⟩, ⟨K - 2, by omega⟩)), 0, 1)
  else (Sum.inr (Sum.inr (i, ⟨l.1 - 1, by omega⟩)), 0, 1)

private lemma groupAuxDAffine_eval {M L K : ℕ} (hK : 2 ≤ K) (hL : 2 ≤ L)
    (B : Fin M → Fin L → Fin K → ℝ) (C : Fin M → Fin L → Fin (K - 1) → ℝ)
    (D : Matrix (Fin M) (Fin (L - 2)) ℝ) (i : Fin M) (l : Fin (L - 1)) :
    let a := groupAuxDAffine hK hL i l
    a.2.1 + a.2.2 * packGroup B C D a.1 = groupAuxDVal hK hL C D i l := by
  dsimp only [groupAuxDAffine]
  split_ifs with hl
  · rw [groupAuxDVal_of_eq_zero hK hL C D i hl, groupAuxCLast_eq]
    simp [packGroup]
  · rw [groupAuxDVal_of_ne_zero hK hL C D i hl]
    simp [packGroup]

/-- Explicit real QUBO matrix $Q \in \mathbb{R}^{I \times I}$ ($I = \text{GroupIdx } M\, L\, K$)
realizing the repaired multiple-observation group-$\ell_0$ objective (Section II.C, Eq. (16)). -/
noncomputable def groupQuboMatrix {N M L K : ℕ} {𝕜 : Type*} [RCLike 𝕜] (hK : 2 ≤ K) (hL : 2 ≤ L)
    (A : Matrix (Fin N) (Fin M) 𝕜) (X : Matrix (Fin N) (Fin L) 𝕜) (w : Fin K → ℝ)
    (γ₀ lamC lamD : ℝ) : Matrix (GroupIdx M L K) (GroupIdx M L K) ℝ :=
  let qData : Matrix (GroupIdx M L K) (GroupIdx M L K) ℝ :=
    (1 / (2 * γ₀)) •
      ∑ l : Fin L,
        ((∑ i : Fin M, ∑ k : Fin K,
            Matrix.single (Sum.inl (i, l, k)) (Sum.inl (i, l, k))
              (-2 * w k * ∑ r : Fin N, RCLike.re (star (X r l) * A r i))) +
          ∑ i : Fin M, ∑ k : Fin K, ∑ j : Fin M, ∑ k' : Fin K,
            Matrix.single (Sum.inl (i, l, k)) (Sum.inl (j, l, k'))
              (w k * w k' * ∑ r : Fin N, RCLike.re (star (A r i) * A r j)))
  let qPen : Matrix (GroupIdx M L K) (GroupIdx M L K) ℝ :=
    ∑ i : Fin M,
      let tailD := groupAuxDAffine hK hL i ⟨L - 2, by omega⟩
      ((-1 : ℝ) • quboProdAffineMat tailD.1
            (Sum.inr (Sum.inl (i, ⟨L - 1, by omega⟩, ⟨K - 2, by omega⟩)))
            tailD.2.1 tailD.2.2 0 1 +
        ∑ l : Fin (L - 2),
          let prevD := groupAuxDAffine hK hL i ⟨l.1, by omega⟩
          lamC • quboRosenbergAffineMat
            (Sum.inr (Sum.inl (i, ⟨l.1 + 1, by omega⟩, ⟨K - 2, by omega⟩)))
            prevD.1 (Sum.inr (Sum.inr (i, l))) 0 1 prevD.2.1 prevD.2.2) +
      ∑ l : Fin L, ∑ k : Fin (K - 1),
        let prevC := groupAuxCAffine hK i l ⟨k.1, by omega⟩
        lamD • quboRosenbergAffineMat (Sum.inl (i, l, ⟨k.1 + 1, by omega⟩))
          prevC.1 (Sum.inr (Sum.inl (i, l, k))) 1 (-1) prevC.2.1 prevC.2.2
  qData + qPen

/-- Constant offset accompanying `groupQuboMatrix`. -/
noncomputable def groupQuboConst {N M L K : ℕ} {𝕜 : Type*} [RCLike 𝕜] (hK : 2 ≤ K)
    (X : Matrix (Fin N) (Fin L) 𝕜) (γ₀ lamD : ℝ) : ℝ :=
  (1 / (2 * γ₀)) * ‖X‖ ^ 2 +
    ∑ i : Fin M,
      (1 + ∑ l : Fin L, ∑ k : Fin (K - 1),
        lamD * (1 * (groupAuxCAffine hK i l ⟨k.1, by omega⟩).2.1))

/-- **Explicit QUBO realization of repaired Eq. (16) (Section II.C, line 174)**: for every binary
triple $(B, C, D)$, $L_p^{\mathrm{rep}}(B, C, D) = v^T Q v + c_0$ with
$v = \text{packGroup } B\, C\, D$, $Q = \text{groupQuboMatrix}$, and $c_0 = \text{groupQuboConst}$.
-/
theorem repairedGroupPenaltyObj_eq_quboObj_add_const {N M L K : ℕ} {𝕜 : Type*} [RCLike 𝕜]
    (hK : 2 ≤ K) (hL : 2 ≤ L)
    (A : Matrix (Fin N) (Fin M) 𝕜) (X : Matrix (Fin N) (Fin L) 𝕜) (w : Fin K → ℝ)
    (γ₀ lamC lamD : ℝ)
    {B : Fin M → Fin L → Fin K → ℝ} {C : Fin M → Fin L → Fin (K - 1) → ℝ}
    {D : Matrix (Fin M) (Fin (L - 2)) ℝ}
    (hB : IsBinaryTensor B) (hC : IsBinaryTensor C) (hD : IsBinaryMat D) :
    repairedGroupPenaltyObj hK hL A X w γ₀ lamC lamD B C D =
      quboObj (groupQuboMatrix hK hL A X w γ₀ lamC lamD) (packGroup B C D) +
        groupQuboConst (M := M) hK X γ₀ lamD := by
  have hv : IsBinary (packGroup B C D) := isBinary_packGroup hB hC hD
  rw [repairedGroupPenaltyObj_eq, groupQuboMatrix, groupQuboConst, quboObj_add, quboObj_smul]
  have hData :
      (1 / (2 * γ₀)) * ‖X - A * (tensorMulVec B w).map (RCLike.ofReal (K := 𝕜))‖ ^ 2 =
      (1 / (2 * γ₀)) *
        quboObj (∑ l : Fin L,
          ((∑ i : Fin M, ∑ k : Fin K,
              Matrix.single (Sum.inl (i, l, k)) (Sum.inl (i, l, k))
                (-2 * w k * ∑ r : Fin N, RCLike.re (star (X r l) * A r i))) +
            ∑ i : Fin M, ∑ k : Fin K, ∑ j : Fin M, ∑ k' : Fin K,
              Matrix.single (Sum.inl (i, l, k)) (Sum.inl (j, l, k'))
                (w k * w k' * ∑ r : Fin N, RCLike.re (star (A r i) * A r j))))
          (packGroup B C D) +
        (1 / (2 * γ₀)) * ‖X‖ ^ 2 := by
    rw [frobenius_norm_sq_eq_sum_vecL2Sq, frobenius_norm_sq_eq_sum_vecL2Sq, quboObj_sum,
      ← mul_add, ← Finset.sum_add_distrib]
    congr 1
    refine Finset.sum_congr rfl fun l _ ↦ ?_
    let Bl : Matrix (Fin M) (Fin K) ℝ := Matrix.of fun i k ↦ B i l k
    have hcol : (fun r : Fin N ↦ (X - A * (tensorMulVec B w).map (RCLike.ofReal (K := 𝕜))) r l) =
        (fun r ↦ X r l) - A.mulVec (fun i ↦ ((Bl.mulVec w) i : 𝕜)) := by
      ext r
      simp only [Matrix.sub_apply, Matrix.mul_apply, Matrix.map_apply, Pi.sub_apply,
        Matrix.mulVec, dotProduct, tensorMulVec_apply, Bl, Matrix.of_apply]
    rw [hcol, vecL2Sq_sub_mulVec_ofReal A (fun r ↦ X r l) w Bl, quboObj_add]
    simp_rw [quboObj_sum, quboObj_single_diag_of_isBinary _ _ hv, quboObj_single]
    simp only [packGroup, Sum.elim_inl, Bl, Matrix.of_apply]
    ring
  have hPen :
      ∑ i : Fin M,
        (1 - groupAuxDVal hK hL C D i ⟨L - 2, by omega⟩ *
            groupAuxCLast hK C i ⟨L - 1, by omega⟩ +
          (∑ l : Fin (L - 2),
            lamC * rosenbergPenalty (groupAuxCLast hK C i ⟨l.1 + 1, by omega⟩)
              (groupAuxDVal hK hL C D i ⟨l.1, by omega⟩) (D i l)) +
          ∑ l : Fin L, ∑ k : Fin (K - 1),
            lamD * rosenbergPenalty (1 - B i l ⟨k.1 + 1, by omega⟩)
              (groupAuxCVal hK B C i l ⟨k.1, by omega⟩) (C i l k)) =
      quboObj (∑ i : Fin M,
        (((-1 : ℝ) • quboProdAffineMat (groupAuxDAffine hK hL i ⟨L - 2, by omega⟩).1
              (Sum.inr (Sum.inl (i, ⟨L - 1, by omega⟩, ⟨K - 2, by omega⟩)))
              (groupAuxDAffine hK hL i ⟨L - 2, by omega⟩).2.1
              (groupAuxDAffine hK hL i ⟨L - 2, by omega⟩).2.2 0 1 +
          ∑ l : Fin (L - 2),
            lamC • quboRosenbergAffineMat
              (Sum.inr (Sum.inl (i, ⟨l.1 + 1, by omega⟩, ⟨K - 2, by omega⟩)))
              (groupAuxDAffine hK hL i ⟨l.1, by omega⟩).1 (Sum.inr (Sum.inr (i, l)))
              0 1 (groupAuxDAffine hK hL i ⟨l.1, by omega⟩).2.1
              (groupAuxDAffine hK hL i ⟨l.1, by omega⟩).2.2) +
          ∑ l : Fin L, ∑ k : Fin (K - 1),
            lamD • quboRosenbergAffineMat (Sum.inl (i, l, ⟨k.1 + 1, by omega⟩))
              (groupAuxCAffine hK i l ⟨k.1, by omega⟩).1 (Sum.inr (Sum.inl (i, l, k)))
              1 (-1) (groupAuxCAffine hK i l ⟨k.1, by omega⟩).2.1
              (groupAuxCAffine hK i l ⟨k.1, by omega⟩).2.2)) (packGroup B C D) +
      ∑ i : Fin M,
        (1 + ∑ l : Fin L, ∑ k : Fin (K - 1),
          lamD * (1 * (groupAuxCAffine hK i l ⟨k.1, by omega⟩).2.1)) := by
    rw [quboObj_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [quboObj_add, quboObj_add, quboObj_smul, quboObj_sum, quboObj_sum]
    have htail_eq :
        1 - groupAuxDVal hK hL C D i ⟨L - 2, by omega⟩ *
            groupAuxCLast hK C i ⟨L - 1, by omega⟩ =
        (-1 : ℝ) * quboObj (quboProdAffineMat (groupAuxDAffine hK hL i ⟨L - 2, by omega⟩).1
          (Sum.inr (Sum.inl (i, ⟨L - 1, by omega⟩, ⟨K - 2, by omega⟩)))
          (groupAuxDAffine hK hL i ⟨L - 2, by omega⟩).2.1
          (groupAuxDAffine hK hL i ⟨L - 2, by omega⟩).2.2 0 1) (packGroup B C D) + 1 := by
      have hdev := groupAuxDAffine_eval hK hL B C D i ⟨L - 2, by omega⟩
      have hq := quboObj_prodAffineMat (groupAuxDAffine hK hL i ⟨L - 2, by omega⟩).1
        (Sum.inr (Sum.inl (i, ⟨L - 1, by omega⟩, ⟨K - 2, by omega⟩)))
        (groupAuxDAffine hK hL i ⟨L - 2, by omega⟩).2.1
        (groupAuxDAffine hK hL i ⟨L - 2, by omega⟩).2.2 0 1 hv
      have hc : 0 + 1 * packGroup B C D
          (Sum.inr (Sum.inl (i, ⟨L - 1, by omega⟩, ⟨K - 2, by omega⟩))) =
          groupAuxCLast hK C i ⟨L - 1, by omega⟩ := by
        rw [groupAuxCLast_eq]; simp [packGroup]
      rw [← hdev, ← hc, ← hq]
      ring
    have hDsum :
        ∑ l : Fin (L - 2),
          lamC * rosenbergPenalty (groupAuxCLast hK C i ⟨l.1 + 1, by omega⟩)
            (groupAuxDVal hK hL C D i ⟨l.1, by omega⟩) (D i l) =
        ∑ l : Fin (L - 2), quboObj (lamC • quboRosenbergAffineMat
          (Sum.inr (Sum.inl (i, ⟨l.1 + 1, by omega⟩, ⟨K - 2, by omega⟩)))
          (groupAuxDAffine hK hL i ⟨l.1, by omega⟩).1 (Sum.inr (Sum.inr (i, l)))
          0 1 (groupAuxDAffine hK hL i ⟨l.1, by omega⟩).2.1
          (groupAuxDAffine hK hL i ⟨l.1, by omega⟩).2.2) (packGroup B C D) := by
      refine Finset.sum_congr rfl fun l _ ↦ ?_
      rw [quboObj_smul]
      have hdev := groupAuxDAffine_eval hK hL B C D i ⟨l.1, by omega⟩
      have hq := quboObj_rosenbergAffineMat
        (Sum.inr (Sum.inl (i, ⟨l.1 + 1, by omega⟩, ⟨K - 2, by omega⟩)))
        (groupAuxDAffine hK hL i ⟨l.1, by omega⟩).1 (Sum.inr (Sum.inr (i, l)))
        0 1 (groupAuxDAffine hK hL i ⟨l.1, by omega⟩).2.1
        (groupAuxDAffine hK hL i ⟨l.1, by omega⟩).2.2 hv
      have hc : 0 + 1 * packGroup B C D
          (Sum.inr (Sum.inl (i, ⟨l.1 + 1, by omega⟩, ⟨K - 2, by omega⟩))) =
          groupAuxCLast hK C i ⟨l.1 + 1, by omega⟩ := by
        rw [groupAuxCLast_eq]; simp [packGroup]
      have hd : packGroup B C D (Sum.inr (Sum.inr (i, l))) = D i l := rfl
      rw [← hdev, ← hc, ← hd, ← hq]
      ring
    have hCsum :
        ∑ l : Fin L, ∑ k : Fin (K - 1),
          lamD * rosenbergPenalty (1 - B i l ⟨k.1 + 1, by omega⟩)
            (groupAuxCVal hK B C i l ⟨k.1, by omega⟩) (C i l k) =
        (∑ l : Fin L, quboObj (∑ k : Fin (K - 1), lamD • quboRosenbergAffineMat
          (Sum.inl (i, l, ⟨k.1 + 1, by omega⟩))
          (groupAuxCAffine hK i l ⟨k.1, by omega⟩).1 (Sum.inr (Sum.inl (i, l, k)))
          1 (-1) (groupAuxCAffine hK i l ⟨k.1, by omega⟩).2.1
          (groupAuxCAffine hK i l ⟨k.1, by omega⟩).2.2) (packGroup B C D)) +
        ∑ l : Fin L, ∑ k : Fin (K - 1),
          lamD * (1 * (groupAuxCAffine hK i l ⟨k.1, by omega⟩).2.1) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun l _ ↦ ?_
      rw [quboObj_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [quboObj_smul]
      have hcev := groupAuxCAffine_eval hK B C D i l ⟨k.1, by omega⟩
      have hq := quboObj_rosenbergAffineMat (Sum.inl (i, l, ⟨k.1 + 1, by omega⟩))
        (groupAuxCAffine hK i l ⟨k.1, by omega⟩).1 (Sum.inr (Sum.inl (i, l, k)))
        1 (-1) (groupAuxCAffine hK i l ⟨k.1, by omega⟩).2.1
        (groupAuxCAffine hK i l ⟨k.1, by omega⟩).2.2 hv
      have hb : 1 + -1 * packGroup B C D (Sum.inl (i, l, ⟨k.1 + 1, by omega⟩)) =
          1 - B i l ⟨k.1 + 1, by omega⟩ := by simp [packGroup]; ring
      have hc : packGroup B C D (Sum.inr (Sum.inl (i, l, k))) = C i l k := rfl
      rw [← hcev, ← hb, ← hc, ← hq]
      ring
    linarith
  linarith

/-- **End-to-end equivalence from multiple-observation group-$\ell_0$ regression (Eq. (14)) to
the Ising Hamiltonian (Eq. (3))**: for $\lambda_c, \lambda_d > 1$, `HasUniqueZeroRep w`, and any
bijection `e : GroupIdx M L K ≃ Fin n`, a binary triple $(B^*, C^*, D^*)$ minimizes the Ising
Hamiltonian derived from `groupQuboMatrix` iff $(C^*, D^*)$ satisfy both constraint chains and
$B^*$ minimizes `groupL0Obj`. -/
theorem isMinOn_groupL0Obj_iff_ising {N M L K n : ℕ} {𝕜 : Type*} [RCLike 𝕜]
    (hK : 2 ≤ K) (hL : 2 ≤ L) (e : GroupIdx M L K ≃ Fin n)
    (A : Matrix (Fin N) (Fin M) 𝕜) (X : Matrix (Fin N) (Fin L) 𝕜) {w : Fin K → ℝ}
    (hw : HasUniqueZeroRep w) (γ₀ : ℝ) {lamC lamD : ℝ} (hlamC : 1 < lamC) (hlamD : 1 < lamD)
    {BStar : Fin M → Fin L → Fin K → ℝ} {CStar : Fin M → Fin L → Fin (K - 1) → ℝ}
    {DStar : Matrix (Fin M) (Fin (L - 2)) ℝ}
    (hBStar : IsBinaryTensor BStar) (hCStar : IsBinaryTensor CStar) (hDStar : IsBinaryMat DStar) :
    IsMinOn
      (isingObj
        (isingCouplingOfQubo (Matrix.reindex e e (groupQuboMatrix hK hL A X w γ₀ lamC lamD)))
        (isingFieldOfQubo (Matrix.reindex e e (groupQuboMatrix hK hL A X w γ₀ lamC lamD))))
      {s | IsSpin s} (spinOfBit (packGroup BStar CStar DStar ∘ e.symm)) ↔
      SatisfiesGroupCConstraints hK BStar CStar ∧
        SatisfiesGroupDConstraints hK hL CStar DStar ∧
        IsMinOn (groupL0Obj A X w γ₀) {B | IsBinaryTensor B} BStar := by
  have hvStar : IsBinary (packGroup BStar CStar DStar) := isBinary_packGroup hBStar hCStar hDStar
  rw [← isMinOn_quboObj_iff_isMinOn_isingObj_equiv e
        (groupQuboMatrix hK hL A X w γ₀ lamC lamD) hvStar,
    ← isMinOn_repairedGroupPenaltyObj_iff hK hL A X hw γ₀ hlamC hlamD hBStar hCStar hDStar,
    isMinOn_iff, isMinOn_iff]
  constructor
  · intro hmin ⟨B, C, D⟩ ⟨hB, hC, hD⟩
    have hle := hmin (packGroup B C D) (isBinary_packGroup hB hC hD)
    have h1 := repairedGroupPenaltyObj_eq_quboObj_add_const hK hL A X w γ₀ lamC lamD
      hBStar hCStar hDStar
    have h2 := repairedGroupPenaltyObj_eq_quboObj_add_const hK hL A X w γ₀ lamC lamD hB hC hD
    linarith
  · intro hmin v hv
    have hBCD := isBinary_unpackGroup hv
    have hle := hmin (unpackGroup v) hBCD
    have h1 := repairedGroupPenaltyObj_eq_quboObj_add_const hK hL A X w γ₀ lamC lamD
      hBStar hCStar hDStar
    have h2 := repairedGroupPenaltyObj_eq_quboObj_add_const hK hL A X w γ₀ lamC lamD
      hBCD.1 hBCD.2.1 hBCD.2.2
    rw [packGroup_unpackGroup] at h2
    linarith

end GroupQuboRealization

/-! ### 4. Non-degenerate witness for group-$\ell_0$ QUBO -/

section Witness

/-- Non-degenerate witness for `repairedGroupPenaltyObj` matching the paper's $L = 2, K = 4,
\lambda_c = \lambda_d = 1.5$ setting on $M = 2, N = 2$: verifies both constraint chains, QUBO
identity, and global minimality of a 1-row-sparse multiple-observation reconstruction. -/
theorem multipleObservation_witness :
    ∃ (A : Matrix (Fin 2) (Fin 2) ℝ) (X : Matrix (Fin 2) (Fin 2) ℝ)
      (BStar : Fin 2 → Fin 2 → Fin 4 → ℝ)
      (CStar : Fin 2 → Fin 2 → Fin 3 → ℝ)
      (DStar : Matrix (Fin 2) (Fin 0) ℝ),
      A ≠ 0 ∧
      IsBinaryTensor BStar ∧ IsBinaryTensor CStar ∧ IsBinaryMat DStar ∧
      rowL2L0Norm (tensorMulVec BStar (unsignedWeights 4)) = 1 ∧
      SatisfiesGroupCConstraints (by omega : 2 ≤ 4) BStar CStar ∧
      SatisfiesGroupDConstraints (by omega : 2 ≤ 4) (by omega : 2 ≤ 2) CStar DStar ∧
      repairedGroupPenaltyObj (by omega : 2 ≤ 4) (by omega : 2 ≤ 2) A X (unsignedWeights 4)
          (1 / 100) (3 / 2) (3 / 2) BStar CStar DStar =
        quboObj (groupQuboMatrix (by omega : 2 ≤ 4) (by omega : 2 ≤ 2) A X (unsignedWeights 4)
            (1 / 100) (3 / 2) (3 / 2)) (packGroup BStar CStar DStar) +
          groupQuboConst (M := 2) (by omega : 2 ≤ 4) X (1 / 100) (3 / 2) ∧
      IsMinOn (groupL0Obj A X (unsignedWeights 4) (1 / 100)) {B | IsBinaryTensor B} BStar := by
  let A : Matrix (Fin 2) (Fin 2) ℝ := 1
  let X : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of fun i _ ↦ if i = 0 then (2 : ℝ)⁻¹ else 0
  let BStar : Fin 2 → Fin 2 → Fin 4 → ℝ := fun i _ k ↦ if i = 0 ∧ k.1 = 0 then 1 else 0
  let CStar := canonicalGroupC (by omega : 2 ≤ 4) BStar
  let DStar := canonicalGroupD (by omega : 2 ≤ 4) (by omega : 2 ≤ 2) CStar
  have hAne : A ≠ 0 := one_ne_zero
  have hBStar : IsBinaryTensor BStar := isBinaryTensor_iff.mpr fun i l k ↦ by
    fin_cases i <;> fin_cases k <;> simp [BStar]
  have hCStar : IsBinaryTensor CStar := canonicalGroupC_isBinaryTensor (by omega) hBStar
  have hDStar : IsBinaryMat DStar := canonicalGroupD_isBinaryMat (by omega) (by omega) hCStar
  have hconC : SatisfiesGroupCConstraints (by omega : 2 ≤ 4) BStar CStar :=
    canonicalGroupC_satisfiesGroupCConstraints (by omega) BStar
  have hconD : SatisfiesGroupDConstraints (by omega : 2 ≤ 4) (by omega : 2 ≤ 2) CStar DStar :=
    canonicalGroupD_satisfiesGroupDConstraints (by omega) (by omega) CStar
  have hZStar : tensorMulVec BStar (unsignedWeights 4) = X := by
    ext i l
    fin_cases i <;> fin_cases l <;>
      simp [tensorMulVec_apply, BStar, X, dotProduct, unsignedWeights_apply]
  have hrStar : rowL2L0Norm (tensorMulVec BStar (unsignedWeights 4)) = 1 := by
    rw [hZStar, rowL2L0Norm_eq_card_rowSupport]
    have hs : rowSupport X = {0} := by
      ext i
      rw [mem_rowSupport_iff]
      fin_cases i
      · constructor
        · intro _; simp
        · intro _; exact ⟨0, by simp [X]⟩
      · simp [X]
    simp [hs]
  have hmin : IsMinOn (groupL0Obj A X (unsignedWeights 4) (1 / 100))
      {B | IsBinaryTensor B} BStar := by
    rw [isMinOn_iff]
    intro B _
    have hvalStar : groupL0Obj A X (unsignedWeights 4) (1 / 100) BStar = 1 := by
      rw [groupL0Obj_eq, hrStar, hZStar]
      have hmap : X.map (RCLike.ofReal (K := ℝ)) = X := by ext i l; simp
      rw [hmap]
      simp [A]
    rw [hvalStar, groupL0Obj_eq]
    by_cases h0 : rowL2L0Norm (tensorMulVec B (unsignedWeights 4)) = 0
    · have hZ0 : tensorMulVec B (unsignedWeights 4) = 0 := by
        rw [rowL2L0Norm_eq_card_rowSupport, Finset.card_eq_zero] at h0
        ext i l
        have hnot : i ∉ rowSupport (tensorMulVec B (unsignedWeights 4)) := by
          rw [h0]; exact Finset.notMem_empty i
        rw [mem_rowSupport_iff] at hnot
        push Not at hnot
        exact hnot l
      have hmap0 : (tensorMulVec B (unsignedWeights 4)).map (RCLike.ofReal (K := ℝ)) = 0 := by
        rw [hZ0]; ext _ _; simp
      rw [hmap0, h0, Matrix.mul_zero, sub_zero, frobenius_norm_sq_eq_sum_vecL2Sq]
      simp only [vecL2Sq_eq_sum, Nat.cast_zero, add_zero]
      simp [X]
      norm_num
    · have h1 : (1 : ℝ) ≤ (rowL2L0Norm (tensorMulVec B (unsignedWeights 4)) : ℝ) := by
        exact_mod_cast Nat.one_le_iff_ne_zero.mpr h0
      have hnn : 0 ≤ (1 / (2 * (1 / 100 : ℝ))) *
          ‖X - A * (tensorMulVec B (unsignedWeights 4)).map (RCLike.ofReal (K := ℝ))‖ ^ 2 :=
        mul_nonneg (by norm_num) (sq_nonneg _)
      linarith
  exact ⟨A, X, BStar, CStar, DStar, hAne, hBStar, hCStar, hDStar, hrStar, hconC, hconD,
    repairedGroupPenaltyObj_eq_quboObj_add_const (by omega) (by omega) A X (unsignedWeights 4)
      (1 / 100) (3 / 2) (3 / 2) hBStar hCStar hDStar, hmin⟩

end Witness

end Papers.arxiv_2202_00452
